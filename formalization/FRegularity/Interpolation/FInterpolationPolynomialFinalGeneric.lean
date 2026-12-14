module

public import FRegularity.Interpolation.FInterpolationIntersectionBasis
public import Mathlib.RingTheory.MvPolynomial.Localization

/-! Coefficient localization of the graded interpolation algebra. -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

open MvPolynomial

variable {A : Type u} {K : Type v} [CommRing A] [CommRing K]

private theorem interpolationPiece_map (φ : A →+* K) {t : A} {n : ℕ}
    {f : InterpolationPolynomialRing A} (h : f ∈ interpolationPiece t n) :
    MvPolynomial.map φ f ∈ interpolationPiece (φ t) n := by
  rw [mem_interpolationPiece] at h ⊢
  refine ⟨h.1.map φ, fun d ↦ ?_⟩
  rw [interpolationIdeal_mem_iff_adapted]
  intro e he
  rw [← map_neg φ t, ← interpolationDeform_map, MvPolynomial.coeff_map,
    (interpolationIdeal_mem_iff_adapted _ _ _ _).mp (h.2 d) e he, map_zero]

private theorem interpolationPiece_of_map (φ : A →+* K) (hφ : Function.Injective φ)
    {t : A} {n : ℕ} {f : InterpolationPolynomialRing A}
    (h : MvPolynomial.map φ f ∈ interpolationPiece (φ t) n) :
    f ∈ interpolationPiece t n := by
  rw [mem_interpolationPiece] at h ⊢
  refine ⟨MvPolynomial.IsHomogeneous.of_map hφ h.1, fun d ↦ ?_⟩
  rw [interpolationIdeal_mem_iff_adapted]
  intro e he
  have hz := (interpolationIdeal_mem_iff_adapted _ _ _ _).mp (h.2 d) e he
  rw [← map_neg φ t, ← interpolationDeform_map, MvPolynomial.coeff_map, ← map_zero φ] at hz
  exact hφ hz

/-- The homomorphism on graded algebras induced by a coefficient homomorphism. -/
@[expose] noncomputable def interpolationBaseChange (φ : A →+* K) (t : A) :
    interpolationAlgebra t →+* interpolationAlgebra (φ t) :=
  ((MvPolynomial.map φ).comp (interpolationAlgebra t).val.toRingHom).codRestrict
    (interpolationAlgebra (φ t)) fun f ↦ by
      change MvPolynomial.map φ (f : InterpolationPolynomialRing A) ∈ interpolationAlgebra (φ t)
      refine Submodule.iSup_induction (interpolationPiece t)
        (motive := fun f ↦ MvPolynomial.map φ f ∈ interpolationAlgebra (φ t))
        f.property ?_ ?_ ?_
      · intro n f hf
        exact mem_interpolationAlgebra_of_piece (interpolationPiece_map φ hf)
      · rw [map_zero]
        exact (interpolationAlgebra (φ t)).zero_mem
      · intro f g hf hg
        rw [map_add]
        exact (interpolationAlgebra (φ t)).add_mem hf hg

theorem interpolationBaseChange_injective (φ : A →+* K) (hφ : Function.Injective φ) (t : A) :
    Function.Injective (interpolationBaseChange φ t) := by
  intro f g h
  apply Subtype.ext
  exact MvPolynomial.map_injective φ hφ (congrArg Subtype.val h)

/-- Coefficient constants commute with the induced map. -/
theorem interpolationBaseChange_algebraMap (φ : A →+* K) (t a : A) :
    interpolationBaseChange φ t (algebraMap A (interpolationAlgebra t) a) =
      algebraMap K (interpolationAlgebra (φ t)) (φ a) := by
  apply Subtype.ext
  change MvPolynomial.map φ (algebraMap A (InterpolationPolynomialRing A) a) =
    algebraMap K (InterpolationPolynomialRing K) (φ a)
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]

section Parameter

variable [Algebra A K] {t : A} [IsLocalization.Away t K]

private theorem interpolationPolynomial_clear_parameter (f : InterpolationPolynomialRing K) :
    ∃ (n : ℕ) (a : InterpolationPolynomialRing A),
      MvPolynomial.map (algebraMap A K) a = (MvPolynomial.C (algebraMap A K t)) ^ n * f := by
  let := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := A) (S := K)
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj
    ((Submonoid.powers t).map (MvPolynomial.C (σ := Fin 3))) f
  obtain ⟨d, hd, hs⟩ := s.property
  obtain ⟨n, hn⟩ := hd
  have hden : s.val = MvPolynomial.C (t ^ n) :=
    hs.symm.trans (congrArg MvPolynomial.C hn.symm)
  refine ⟨n, a, ?_⟩
  rw [hden, MvPolynomial.algebraMap_def, MvPolynomial.map_C, map_pow, map_pow, mul_comm] at h
  exact h.symm

/-- Clearing denominators in the coefficient localization preserves the graded
intersection, by reflection of the adapted coefficient conditions. -/
theorem interpolationAlgebra_clear_parameter (hφ : Function.Injective (algebraMap A K))
    (f : interpolationAlgebra (algebraMap A K t)) :
    ∃ (n : ℕ) (a : interpolationAlgebra t),
      interpolationBaseChange (algebraMap A K) t a =
        (algebraMap K (interpolationAlgebra (algebraMap A K t)) (algebraMap A K t)) ^ n * f := by
  let F := interpolationBaseChange (algebraMap A K) t
  let B := interpolationAlgebra (algebraMap A K t)
  let T := algebraMap K B (algebraMap A K t)
  let P (f : InterpolationPolynomialRing K) : Prop :=
    ∃ (n : ℕ) (a : interpolationAlgebra t), (F a : InterpolationPolynomialRing K) =
      (T : InterpolationPolynomialRing K) ^ n * f
  have hf : P f.val := by
    refine Submodule.iSup_induction (interpolationPiece (algebraMap A K t))
      (motive := P) f.property ?_ ?_ ?_
    · intro n f hf
      obtain ⟨m, a, ha⟩ := interpolationPolynomial_clear_parameter (t := t) f
      have hm : MvPolynomial.map (algebraMap A K) a ∈ interpolationPiece (algebraMap A K t) n := by
        rw [ha, mem_interpolationPiece]
        have h := mem_interpolationPiece.mp hf
        refine ⟨?_, fun d ↦ Ideal.mul_mem_left _ _ (h.2 d)⟩
        simpa only [zero_mul, zero_add] using
          ((MvPolynomial.isHomogeneous_C (Fin 3) (algebraMap A K t)).pow m).mul h.1
      have ha' := interpolationPiece_of_map (algebraMap A K) hφ hm
      exact ⟨m, ⟨a, mem_interpolationAlgebra_of_piece ha'⟩, ha⟩
    · use 0, 0
      simp
    · intro f g hf hg
      obtain ⟨m, a, ha⟩ := hf
      obtain ⟨n, b, hb⟩ := hg
      let s := algebraMap A (interpolationAlgebra t) t
      refine ⟨m + n, a * s ^ n + b * s ^ m, ?_⟩
      have hs : F s = T := interpolationBaseChange_algebraMap _ _ _
      change (↑(F (a * s ^ n + b * s ^ m)) : InterpolationPolynomialRing K) =
        (T : InterpolationPolynomialRing K) ^ (m + n) * (f + g)
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hs]
      push_cast
      rw [ha, hb, pow_add]
      ring
  obtain ⟨n, a, ha⟩ := hf
  exact ⟨n, a, Subtype.ext ha⟩

/-- Inverting the coefficient parameter on the graded algebra gives the
graded algebra over the coefficient localization. -/
theorem interpolationAlgebra_isLocalization (hφ : Function.Injective (algebraMap A K)) :
    letI : Algebra (interpolationAlgebra t) (interpolationAlgebra (algebraMap A K t)) :=
      (interpolationBaseChange (algebraMap A K) t).toAlgebra
    IsLocalization.Away (algebraMap A (interpolationAlgebra t) t)
      (interpolationAlgebra (algebraMap A K t)) := by
  let B := interpolationAlgebra t
  let B' := interpolationAlgebra (algebraMap A K t)
  let F := interpolationBaseChange (algebraMap A K) t
  let s : B := algebraMap A B t
  let : Algebra B B' := F.toAlgebra
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨n, hn⟩ := y.property
    change IsUnit (F y.val)
    rw [← hn, map_pow, show F s = algebraMap K B' (algebraMap A K t) from
      interpolationBaseChange_algebraMap _ _ _]
    exact ((IsLocalization.map_units K (⟨t, Submonoid.mem_powers t⟩ : Submonoid.powers t)).map
      (algebraMap K B')).pow n
  · intro f
    obtain ⟨n, a, ha⟩ := interpolationAlgebra_clear_parameter (t := t) hφ f
    refine ⟨⟨a, ⟨s ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change f * F (s ^ n) = F a
    rw [map_pow, interpolationBaseChange_algebraMap]
    exact (mul_comm _ _).trans ha.symm
  · intro a b h
    exact ⟨1, by simpa only [Submonoid.coe_one, one_mul] using
      interpolationBaseChange_injective (algebraMap A K) hφ t h⟩

end Parameter

end FRegularity
