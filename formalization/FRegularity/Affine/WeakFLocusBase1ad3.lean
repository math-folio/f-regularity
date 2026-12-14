module

public import FRegularity.Interpolation.FInterpolationPolynomialFinalGeneric
public import FRegularity.Interpolation.FInterpolationPolynomialFinalLocalization
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Arbitrary injective coefficient localizations of the interpolation algebra
and their vertex local rings. -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.WeakLocus

open MvPolynomial

variable {A K : Type} [CommRing A] [CommRing K]

-- Public versions of the two private coefficient tests in FInterpolationPolynomialFinalGeneric.
theorem pieceMap (φ : A →+* K) {t : A} {n : ℕ}
    {f : InterpolationPolynomialRing A} (h : f ∈ interpolationPiece t n) :
    MvPolynomial.map φ f ∈ interpolationPiece (φ t) n := by
  rw [mem_interpolationPiece] at h ⊢
  refine ⟨h.1.map φ, fun d ↦ ?_⟩
  rw [interpolationIdeal_mem_iff_adapted]
  intro e he
  rw [← map_neg φ t, ← interpolationDeform_map, MvPolynomial.coeff_map,
    (interpolationIdeal_mem_iff_adapted _ _ _ _).mp (h.2 d) e he, map_zero]

theorem pieceOfMap (φ : A →+* K) (hφ : Function.Injective φ)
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

variable [Algebra A K]

section Coefficients

variable (M : Submonoid A) [IsLocalization M K] (t : A)
  (hφ : Function.Injective (algebraMap A K))

include M hφ

/-- Each homogeneous element is the image of one of the same degree after
multiplication by a single coefficient denominator. -/
theorem clearPiece {n : ℕ} {f : InterpolationPolynomialRing K}
    (hf : f ∈ interpolationPiece (algebraMap A K t) n) :
    ∃ (s : M) (a : InterpolationPolynomialRing A), a ∈ interpolationPiece t n ∧
      MvPolynomial.map (algebraMap A K) a = MvPolynomial.C (algebraMap A K s.val) * f := by
  let := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := A) (S := K)
  obtain ⟨⟨a, _, s, hs, rfl⟩, h⟩ := IsLocalization.surj (M.map (MvPolynomial.C (σ := Fin 3))) f
  change f * MvPolynomial.map (algebraMap A K) (C s) = MvPolynomial.map (algebraMap A K) a at h
  rw [MvPolynomial.map_C, mul_comm] at h
  refine ⟨⟨s, hs⟩, a, pieceOfMap _ hφ ?_, h.symm⟩
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, h] using
    (interpolationPiece _ _).smul_mem (algebraMap A K s) hf

/-- Products of denominators clear finite sums of homogeneous elements. -/
theorem clearAlgebra (f : interpolationAlgebra (algebraMap A K t)) :
    ∃ (s : M) (a : interpolationAlgebra t), interpolationBaseChange (algebraMap A K) t a =
      algebraMap K (interpolationAlgebra (algebraMap A K t)) (algebraMap A K s.val) * f := by
  let P (g : InterpolationPolynomialRing K) : Prop :=
    ∃ (s : M) (a : interpolationAlgebra t),
      (interpolationBaseChange (algebraMap A K) t a : InterpolationPolynomialRing K) =
        MvPolynomial.C (algebraMap A K s.val) * g
  suffices P f.val from this.imp fun _ ha ↦ ha.imp fun _ h ↦ Subtype.ext h
  refine Submodule.iSup_induction (interpolationPiece (algebraMap A K t))
    (motive := P) f.property ?_ ?_ ?_
  · exact fun _ _ hg ↦ (clearPiece M t hφ hg).imp fun _ ⟨a, ha, eq⟩ ↦
      ⟨⟨a, mem_interpolationAlgebra_of_piece ha⟩, eq⟩
  · exact ⟨1, 0, by simp⟩
  · rintro x y ⟨s, a, ha⟩ ⟨r, b, hb⟩
    refine ⟨s * r, algebraMap A _ r.val * a + algebraMap A _ s.val * b, ?_⟩
    simp only [map_add, map_mul, interpolationBaseChange_algebraMap, Submonoid.coe_mul,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq,
      ha, hb]
    rw [mul_add, mul_assoc, mul_assoc, mul_left_comm]

/-- Localizing coefficients commutes with formation of the interpolation algebra. -/
theorem baseLocalization :
    letI : Algebra (interpolationAlgebra t) (interpolationAlgebra (algebraMap A K t)) :=
      (interpolationBaseChange (algebraMap A K) t).toAlgebra
    IsLocalization (M.map (algebraMap A (interpolationAlgebra t)))
      (interpolationAlgebra (algebraMap A K t)) := by
  let := (interpolationBaseChange (algebraMap A K) t).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, s, hs, rfl⟩
    exact (congrArg IsUnit (interpolationBaseChange_algebraMap (algebraMap A K) t s)).mpr
      ((IsLocalization.map_units K (⟨s, hs⟩ : M)).map (algebraMap K _))
  · intro f
    obtain ⟨s, a, ha⟩ := clearAlgebra M t hφ f
    exact ⟨⟨a, ⟨_, s.val, s.property, rfl⟩⟩,
      (mul_comm _ _).trans ((congrArg (· * f)
        (interpolationBaseChange_algebraMap (algebraMap A K) t s.val)).trans ha.symm)⟩
  · exact fun h ↦ ⟨1, by simpa only [Submonoid.coe_one, one_mul] using
      interpolationBaseChange_injective (algebraMap A K) hφ t h⟩

end Coefficients

variable [IsLocalRing K]

/-- The local ring at the vertex is the stalk at the contracted prime. -/
theorem vertexLocalization (M : Submonoid A) [IsLocalization M K] (t : A)
    (hφ : Function.Injective (algebraMap A K)) :
    letI : Algebra (interpolationAlgebra t) (interpolationAlgebra (algebraMap A K t)) :=
      (interpolationBaseChange (algebraMap A K) t).toAlgebra
    IsLocalization.AtPrime (InterpolationVertexRing (algebraMap A K t))
      ((interpolationVertex (algebraMap A K t)).comap (interpolationBaseChange (algebraMap A K) t)) := by
  let := (interpolationBaseChange (algebraMap A K) t).toAlgebra
  have := baseLocalization M t hφ
  exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (M.map (algebraMap A (interpolationAlgebra t))) _ (interpolationVertex (algebraMap A K t))

/-- Identify the stalk at the contracted vertex with the vertex local ring. -/
@[expose] noncomputable def vertexEquiv (M : Submonoid A) [IsLocalization M K] (t : A)
    (hφ : Function.Injective (algebraMap A K)) :
    Localization.AtPrime ((interpolationVertex (algebraMap A K t)).comap
      (interpolationBaseChange (algebraMap A K) t)) ≃+*
      InterpolationVertexRing (algebraMap A K t) := by
  letI := (interpolationBaseChange (algebraMap A K) t).toAlgebra
  letI := vertexLocalization M t hφ
  exact (IsLocalization.algEquiv
    ((interpolationVertex (algebraMap A K t)).comap
      (interpolationBaseChange (algebraMap A K) t)).primeCompl _ _).toRingEquiv

end FRegularity.WeakLocus
