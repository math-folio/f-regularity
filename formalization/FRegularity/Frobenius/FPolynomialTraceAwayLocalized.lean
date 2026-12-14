module

public import FRegularity.Frobenius.FPolynomialTraceAway
public import FRegularity.Frobenius.FPolynomialTrace
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Strong Frobenius regularity on the localized witness open set
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v w

/-- Transport the splitting formulation through a ring isomorphism. -/
theorem stronglyFRegular_of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {p : ℕ} [ExpChar R p] [ExpChar S p] (E : R ≃+* S) (hR : StronglyFRegular p R) :
    StronglyFRegular p S := by
  intro d hd
  have hd' : E.symm d ≠ 0 := fun h => hd (E.symm.map_eq_zero_iff.mp h)
  obtain ⟨e, he, φ, hφ, hsplit⟩ := hR (E.symm d) hd'
  refine ⟨e, he, E.toAddEquiv.toAddMonoidHom.comp
    (φ.comp E.symm.toAddEquiv.toAddMonoidHom), ?_, ?_⟩
  · intro r z
    change E (φ (E.symm (r ^ (p ^ e) * z))) = r * E (φ (E.symm z))
    rw [map_mul, map_pow, hφ (E.symm r) (E.symm z), smul_eq_mul, map_mul,
      RingEquiv.apply_symm_apply]
  · change E (φ (E.symm d)) = 1
    rw [hsplit, map_one]

/-- A finite-variable polynomial ring over the localization of
`(ZMod p)[X]` is strongly Frobenius regular. -/
theorem stronglyFRegular_mvPolynomial_of_polynomialLocalization
    {σ : Type v} [Finite σ] {p : ℕ} [Fact p.Prime]
    {A : Type u} [CommRing A] [ExpChar A p] [Algebra (Polynomial (ZMod p)) A]
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A] :
    StronglyFRegular p (MvPolynomial σ A) := by
  let P := MvPolynomial σ (Polynomial (ZMod p))
  let e : MvPolynomial (σ ⊕ PUnit.{1}) (ZMod p) ≃ₐ[ZMod p] P :=
    (MvPolynomial.sumAlgEquiv (ZMod p) σ PUnit.{1}).trans
      (MvPolynomial.mapAlgEquiv σ (MvPolynomial.uniqueAlgEquiv (ZMod p) PUnit.{1}))
  have hP : StronglyFRegular p P :=
    stronglyFRegular_of_ringEquiv e.toRingEquiv stronglyFRegular_mvPolynomial_zmod
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := Polynomial (ZMod p)) (S := A)
  exact stronglyFRegular_localization (M.map (MvPolynomial.C (σ := σ))) hP

variable {A : Type u} [CommRing A] [IsDomain A]

local notation "S" => InterpolationPolynomialRing A
local notation "B" => interpolationAlgebra

/-- Inverting the witness after any localization of the graded algebra is
another localization of the original witness open set. -/
theorem stronglyFRegular_localized_interpolationAway
    {p : ℕ} [ExpChar A p] (t : A) {R : Type v} [CommRing R] [Algebra (B t) R]
    (N : Submonoid (B t)) [IsLocalization N R]
    {L : Type w} [CommRing L] [Algebra R L] [ExpChar L p]
    [IsLocalization.Away (algebraMap (B t) R (interpolationWitness t)) L]
    (hS : StronglyFRegular p S) : StronglyFRegular p L := by
  let δ := interpolationWitness t
  let D := Submonoid.powers δ
  let T := Localization D
  let := ((algebraMap R L).comp (algebraMap (B t) R)).toAlgebra
  let : IsScalarTower (B t) R L := IsScalarTower.of_algebraMap_eq' rfl
  let U := Submonoid.powers (algebraMap (B t) R δ)
  let W := IsLocalization.localizationLocalizationSubmodule N U
  let : IsLocalization W L := IsLocalization.localization_localization_isLocalization N U L
  have hDW : D ≤ W := by
    rintro _ ⟨n, rfl⟩
    apply IsLocalization.mem_localizationLocalizationSubmodule.mpr
    exact ⟨⟨(algebraMap (B t) R δ) ^ n, ⟨n, rfl⟩⟩, 1, by simp⟩
  let := IsLocalization.localizationAlgebraOfSubmonoidLe T L D W hDW
  let := IsLocalization.localization_isScalarTower_of_submonoid_le T L D W hDW
  let : ExpChar (B t) p := (B t).val.toRingHom.expChar Subtype.val_injective p
  let : ExpChar T p := expChar_of_injective_algebraMap
    (IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors
      (interpolationWitness_ne_zero t))) p
  have hT : StronglyFRegular p T := stronglyFRegular_interpolationLocalizationAway t hS
  refine @stronglyFRegular_localization T L _ _ _ p _ ?_ ?_ _ hT
  swap
  exact IsLocalization.isLocalization_of_submonoid_le T L D W hDW

/-- The witness open set over the localized prime-field coefficient ring is
strongly Frobenius regular. -/
theorem stronglyFRegular_interpolationLocalizationAway_of_polynomialLocalization
    {p : ℕ} [Fact p.Prime] [ExpChar A p] [Algebra (Polynomial (ZMod p)) A]
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A]
    (t : A) {L : Type v} [CommRing L] [Algebra (B t) L] [ExpChar L p]
    [IsLocalization.Away (interpolationWitness t) L] :
    StronglyFRegular p L :=
  stronglyFRegular_interpolationLocalizationAway t
    (stronglyFRegular_mvPolynomial_of_polynomialLocalization M)

/-- The witness open set of any localization of the graded algebra over the
manuscript's coefficient ring is strongly Frobenius regular. -/
theorem stronglyFRegular_localized_interpolationAway_of_polynomialLocalization
    {p : ℕ} [Fact p.Prime] [ExpChar A p] [Algebra (Polynomial (ZMod p)) A]
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A]
    (t : A) {R : Type v} [CommRing R] [Algebra (B t) R]
    (N : Submonoid (B t)) [IsLocalization N R]
    {L : Type w} [CommRing L] [Algebra R L] [ExpChar L p]
    [IsLocalization.Away (algebraMap (B t) R (interpolationWitness t)) L] :
    StronglyFRegular p L :=
  stronglyFRegular_localized_interpolationAway (R := R) (L := L) t N
    (stronglyFRegular_mvPolynomial_of_polynomialLocalization M)

end FRegularity
