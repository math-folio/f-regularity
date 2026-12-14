module

public import FRegularity.Interpolation.FInterpolationIntersection
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Integral simultaneous quotient splitting and the rank of Bₙ

The three displayed quotient spaces are the actual images of the degree
4n forms in the three ideal-power quotients.  The argument uses the
already constructed linear section in adapted coordinates over the
coefficient local ring, not a generic-rank count after passing to its
fraction field.  No domain assumption on the coefficient ring is needed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FRegularity.PaperIntegral

open MvPolynomial

private theorem coord_cases : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 :=
  by decide

/-- The number of forbidden coordinates at an exponent a of the first
variable is exactly 3(n-a), including all three residues modulo 3. -/
private def coordinateIndex (n : ℕ) :
    InterpolationRemainderIndex n → Fin 3 × (Σ a : Fin n, Fin (3 * (a.val + 1))) :=
  fun i ↦
    let d := i.1.1
    let e := i.1.2
    have h : e d + e (d+1) / 3 < n := i.2.2
    (d, ⟨⟨n - 1 - e d, by omega⟩, ⟨e (d+1), by dsimp; omega⟩⟩)

private theorem coordinateIndex_bijective (n : ℕ) : Function.Bijective (coordinateIndex n) := by
  constructor
  · rintro ⟨⟨i,e⟩,he,hfe⟩ ⟨⟨j,f⟩,hf,hff⟩ h
    have hij : i = j := congrArg Prod.fst h
    subst j
    have h₁ : n - 1 - e i = n - 1 - f i := congrArg (fun z ↦ z.2.1.val) h
    have h₂ : e (i+1) = f (i+1) := congrArg (fun z ↦ z.2.2.val) h
    change e.degree = 4*n at he
    change f.degree = 4*n at hf
    change e i + e (i+1) / 3 < n at hfe
    change f i + f (i+1) / 3 < n at hff
    rw [interpolationCyclicDegree _ i] at he hf
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change e = f
    ext d
    rcases coord_cases i d with rfl | rfl | rfl <;> omega
  · rintro ⟨i,⟨a,b⟩⟩
    let c := n - 1 - a.val
    let e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun j ↦ if j = i then c else if j = i+1 then b.val else 4*n - c - b.val)
    have h (j : Fin 3) :
        e j = if j = i then c else if j = i+1 then b.val else 4*n - c - b.val :=
      congrFun (Finsupp.coe_equivFunOnFinite_symm _) j
    have h₀ : e i = c := by simp [h]
    have h₁ : e (i+1) = b.val := by
      have hne : i+1 ≠ i := (by decide : ∀ j : Fin 3, j+1 ≠ j) i
      simp [h,hne]
    have h₂ : e (i+1+1) = 4*n-c-b.val := by
      have hne := (by decide : ∀ j : Fin 3, j+1+1 ≠ j ∧ j+1+1 ≠ j+1) i
      simp [h,hne.1,hne.2]
    have hd : e.degree = 4*n := by
      rw [interpolationCyclicDegree e i, h₀, h₁, h₂]
      dsimp [c]; omega
    have hf : e i + e (i+1) / 3 < n := by
      rw [h₀,h₁]
      dsimp [c]; omega
    refine ⟨⟨(i,e),hd,hf⟩, Prod.ext rfl ?_⟩
    let a' : Fin n := ⟨n-1-e i,by omega⟩
    have ha : a' = a := by
      apply Fin.ext
      change n-1-e i = a.val
      dsimp [c] at h₀
      omega
    let b' : Fin (3*(a'.val+1)) := ⟨e (i+1),by dsimp [a']; omega⟩
    change (⟨a',b'⟩ : Σ a : Fin n, Fin (3*(a.val+1))) = ⟨a,b⟩
    have hh : ∀ u v : Fin n, ∀ w : Fin (3*(u.val+1)), ∀ z : Fin (3*(v.val+1)),
        u = v → w.val = z.val →
          (⟨u,w⟩ : Σ a : Fin n, Fin (3*(a.val+1))) = ⟨v,z⟩ := by
      intro u v w z huv hw
      subst v
      exact congrArg (Sigma.mk u) (Fin.ext hw)
    exact hh a' a b' b ha h₁

theorem twice_card_remainders (n : ℕ) :
    2 * Fintype.card (InterpolationRemainderIndex n) = 9*n*(n+1) := by
  have hsum (m : ℕ) : 2*(∑ i : Fin m, 3*(i.val+1)) = 3*m*(m+1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith
  rw [Fintype.card_congr (Equiv.ofBijective _ (coordinateIndex_bijective n)),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  nlinarith [hsum n]

variable {A : Type*} [CommRing A]

private def homogeneousCoordinates (d : ℕ) :
    homogeneousSubmodule (Fin 3) A d ≃ₗ[A]
      ((Finset.univ : Finset (Fin 3)).finsuppAntidiag d → A) := by
  have hs : {e : Fin 3 →₀ ℕ | e.degree = d} =
      ((Finset.univ : Finset (Fin 3)).finsuppAntidiag d : Set (Fin 3 →₀ ℕ)) := by
    ext e
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported, hs]
  exact (AddMonoidAlgebra.supportedEquivFinsupp (R := A) (S := A) _).trans
    (Finsupp.linearEquivFunOnFinite A A _)

private theorem homogeneousRank [Nontrivial A] (d : ℕ) :
    Module.finrank A (homogeneousSubmodule (Fin 3) A d) = (d+2).choose 2 := by
  rw [(homogeneousCoordinates d (A := A)).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  rw [show 3+d-1=d+2 by omega]
  simpa only [show d+2-d=2 by omega] using
    (Nat.choose_symm (show d ≤ d+2 by omega)).symm

abbrev Source (A : Type*) [CommRing A] (n : ℕ) :=
  ↥(homogeneousSubmodule (Fin 3) A (4*n))

def project (t : A) (n : ℕ) : Source A n →ₗ[A] (InterpolationRemainderIndex n → A) :=
  (interpolationRemainder t n).comp (homogeneousSubmodule (Fin 3) A (4*n)).subtype

def includePiece (t : A) (n : ℕ) : interpolationPiece t n →ₗ[A] Source A n :=
  (interpolationPiece t n).subtype.codRestrict _
    (fun f ↦ (mem_interpolationPiece.mp f.property).1)

theorem project_zero_iff (t : A) (n : ℕ) (f : Source A n) :
    project t n f = 0 ↔ f.val ∈ interpolationPiece t n :=
  interpolationRemainder_eq_zero_iff f.property

variable [IsLocalRing A] {t : A}

theorem project_section (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ)
    (v : InterpolationRemainderIndex n → A) :
    project t n (interpolationRemainderSection t n v) = v :=
  interpolationRemainder_rightInverse ht n v

/-- The complementary projection to the integral intersection. -/
def retractPiece (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    Source A n →ₗ[A] interpolationPiece t n :=
  let π := project t n
  let s := interpolationRemainderSection t n
  ((homogeneousSubmodule (Fin 3) A (4*n)).subtype.comp
    (LinearMap.id - s.comp π)).codRestrict _ fun f ↦ by
      exact (project_zero_iff t n (f - s (π f))).mp (by
        rw [map_sub, project_section ht]
        exact sub_self _)

theorem retract_include (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    (retractPiece ht n).comp (includePiece t n) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change ((includePiece t n f - interpolationRemainderSection t n
    (project t n (includePiece t n f))) : Source A n).val = f.val
  rw [(project_zero_iff t n _).mpr f.property, map_zero, sub_zero]
  rfl

/-- The splitting preserves both actual maps, not only the two ranks. -/
def splitCoordinates (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    Source A n ≃ₗ[A] (interpolationPiece t n × (InterpolationRemainderIndex n → A)) where
  toFun f := (retractPiece ht n f, project t n f)
  invFun x := includePiece t n x.1 + interpolationRemainderSection t n x.2
  left_inv f := by
    change f - interpolationRemainderSection t n (project t n f) +
      interpolationRemainderSection t n (project t n f) = f
    exact sub_add_cancel _ _
  right_inv x := by
    have hj : project t n (includePiece t n x.1 + interpolationRemainderSection t n x.2) =
        x.2 := by
      rw [map_add,(project_zero_iff t n _).mpr x.1.property,project_section ht,zero_add]
    refine Prod.ext ?_ hj
    apply Subtype.ext
    change ((includePiece t n x.1 + interpolationRemainderSection t n x.2 -
      interpolationRemainderSection t n
        (project t n (includePiece t n x.1 + interpolationRemainderSection t n x.2))) :
          Source A n).val = x.1.val
    rw [hj, add_sub_cancel_right]
    rfl
  map_add' f g := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' a f := Prod.ext (map_smul _ _ _) (map_smul _ _ _)

private theorem twice_choose_two (d : ℕ) : 2*((d+2).choose 2) = (d+2)*(d+1) := by
  simpa only [Nat.choose_one_right, Nat.mul_comm 2 ((d+2).choose 2)] using
    (Nat.add_one_mul_choose_eq (d+1) 1).symm

/-- The rank and freeness hold over the local coefficient ring itself. -/
theorem integral_rank (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    Module.Finite A (interpolationPiece t n) ∧
    Module.Free A (interpolationPiece t n) ∧
    Module.finrank A (interpolationPiece t n) = (7*n^2+3*n+2)/2 := by
  classical
  let e := homogeneousCoordinates (A := A) (4*n)
  let : Module.Finite A (Source A n) := Module.Finite.equiv e.symm
  let : Module.Free A (Source A n) := Module.Free.of_equiv e.symm
  let : Module.Finite A (interpolationPiece t n) :=
    Module.Finite.of_surjective (retractPiece ht n) fun f ↦
      ⟨includePiece t n f,LinearMap.congr_fun (retract_include ht n) f⟩
  let : Module.Flat A (interpolationPiece t n) :=
    Module.Flat.of_retract (includePiece t n) (retractPiece ht n) (retract_include ht n)
  let : Module.Free A (interpolationPiece t n) := Module.free_of_flat_of_isLocalRing
  refine ⟨inferInstance, inferInstance, ?_⟩
  have h := (splitCoordinates ht n).finrank_eq
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h
  change Module.finrank A (homogeneousSubmodule (Fin 3) A (4*n)) = _ at h
  rw [homogeneousRank] at h
  have htwo : 2*Module.finrank A (interpolationPiece t n) = 7*n^2+3*n+2 := by
    nlinarith [twice_choose_two (4*n), twice_card_remainders n]
  omega

end FRegularity.PaperIntegral

#print axioms FRegularity.PaperIntegral.twice_card_remainders
#print axioms FRegularity.PaperIntegral.splitCoordinates
#print axioms FRegularity.PaperIntegral.integral_rank
