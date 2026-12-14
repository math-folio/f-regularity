module

public import FRegularity.Construction.FRegPaperIntegralRank

/-!
# The exact split over the coefficient ring, in actual quotient pieces

For each cyclic direction the target is the image of the homogeneous
forms in the ring quotient by that direction's ideal power.  We identify
their finite product with the full tuple of adapted remainder coordinates.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FRegularity.PaperIntegral

open MvPolynomial

variable {A : Type*} [CommRing A]
local notation "S" => InterpolationPolynomialRing A

def cyclicMap (t : A) (n : ℕ) (i : Fin 3) : Source A n →ₗ[A] (S ⧸ interpolationIdeal t X i ^ n) :=
  (Ideal.Quotient.mkₐ A (interpolationIdeal t X i ^ n)).toLinearMap.comp
    (homogeneousSubmodule (Fin 3) A (4*n)).subtype

abbrev Target (t : A) (n : ℕ) := (i : Fin 3) → ↥(LinearMap.range (cyclicMap t n i))

def simultaneous (t : A) (n : ℕ) : Source A n →ₗ[A] Target t n :=
  LinearMap.pi fun i ↦ (cyclicMap t n i).rangeRestrict

theorem simultaneous_zero_iff (t : A) (n : ℕ) (f : Source A n) :
    simultaneous t n f = 0 ↔ f.val ∈ interpolationPiece t n := by
  rw [mem_interpolationPiece]
  refine ⟨fun h ↦ ⟨f.property, fun i ↦ ?_⟩, fun h ↦ ?_⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val (congrFun h i))
  · exact funext fun i ↦ Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (h.2 i))

theorem simultaneous_ker (t : A) (n : ℕ) :
    LinearMap.ker (simultaneous t n) = LinearMap.range (includePiece t n) := by
  ext f
  rw [LinearMap.mem_ker, simultaneous_zero_iff]
  constructor
  · intro hf
    exact ⟨⟨f.val,hf⟩,Subtype.ext rfl⟩
  · rintro ⟨g,rfl⟩
    exact g.property

variable [IsLocalRing A] {t : A}

omit [IsLocalRing A] in
private theorem cyclic_eq_of_coordinates (t : A) (n : ℕ) (i : Fin 3) (g f : Source A n)
    (h : ∀ r : InterpolationRemainderIndex n, r.val.1 = i →
        project t n g r = project t n f r) :
    cyclicMap t n i g = cyclicMap t n i f := by
  rw [← sub_eq_zero, ← map_sub]
  change Ideal.Quotient.mk (interpolationIdeal t X i ^ n) ((g-f : Source A n).val) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, interpolationIdeal_mem_iff_adapted]
  intro e he
  by_cases hdeg : e.degree = 4*n
  · let r : InterpolationRemainderIndex n := ⟨(i,e), hdeg, he⟩
    have hh : project t n (g-f) r = 0 := by
      rw [map_sub, Pi.sub_apply, h r rfl, sub_self]
    change interpolationRemainder t n ((g-f : Source A n).val) r = 0 at hh
    rw [interpolationRemainder_apply] at hh
    exact hh
  · by_contra! hnonzero
    apply hdeg
    rw [Finsupp.degree_eq_weight_one]
    exact interpolationDeform_homogeneous (-t) i (g-f : Source A n).property hnonzero

def tupleMap (t : A) (n : ℕ) : (InterpolationRemainderIndex n → A) →ₗ[A] Target t n :=
  (simultaneous t n).comp (interpolationRemainderSection t n)

theorem tupleMap_bijective (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    Function.Bijective (tupleMap t n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have hz := (simultaneous_zero_iff t n (interpolationRemainderSection t n v)).mp hv
    exact (project_section ht n v).symm.trans ((project_zero_iff t n _).mpr hz)
  · intro y
    choose f hf using fun i ↦ (y i).property
    let v : InterpolationRemainderIndex n → A := fun r ↦ project t n (f r.val.1) r
    refine ⟨v,funext fun i ↦ Subtype.ext ?_⟩
    exact (cyclic_eq_of_coordinates t n i (interpolationRemainderSection t n v) (f i) (by
      intro r hr
      rw [project_section ht]
      dsimp [v]
      rw [hr])).trans (hf i)

def tuples (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    (InterpolationRemainderIndex n → A) ≃ₗ[A] Target t n :=
  LinearEquiv.ofBijective _ (tupleMap_bijective ht n)

/-- An actual linear right inverse into degree 4n. -/
def sectionMap (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    Target t n →ₗ[A] Source A n :=
  (interpolationRemainderSection t n).comp (tuples ht n).symm.toLinearMap

theorem simultaneous_comp_section (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    (simultaneous t n).comp (sectionMap ht n) = LinearMap.id :=
  LinearMap.ext fun y ↦ (tuples ht n).apply_symm_apply y

/-- The degree-4n integral sequence of the paper, including numerical rank. -/
theorem integral_split (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    Function.Injective (includePiece t n) ∧
    LinearMap.ker (simultaneous t n) = LinearMap.range (includePiece t n) ∧
    (simultaneous t n).comp (sectionMap ht n) = LinearMap.id ∧
    Module.Finite A (interpolationPiece t n) ∧
    Module.Free A (interpolationPiece t n) ∧
    Module.finrank A (interpolationPiece t n) = (7*n^2+3*n+2)/2 := by
  exact ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun x : Source A n ↦ x.val) h),
    simultaneous_ker t n, simultaneous_comp_section ht n, integral_rank ht n⟩

end FRegularity.PaperIntegral

#print axioms FRegularity.PaperIntegral.integral_split
