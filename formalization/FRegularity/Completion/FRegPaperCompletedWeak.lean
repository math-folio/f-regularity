module

public import FRegularity.Frobenius.FRegPaperTwistLocalization
public import FRegularity.TestIdeals.FRegPaperTraceFree
public import FRegularity.Completion.FRegPaperFrobeniusCompletion
public import FRegularity.Upstream.AdicNoetherian

/-!
# Weak F-regularity of the completion, conditional on analytic irreducibility

For the witness open in the interpolation construction, all Frobenius
twists are free. The same holds on the corresponding open of the completion
by Frobenius base change. Strong regularity there and the normalized maps
into parameter quotients yield weak regularity of the whole completion.
The domain condition on the completion is explicit; no preservation of
weak regularity under completion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity
universe u v w

section PolynomialOpen

variable {A : Type u} [CommRing A] [IsDomain A]

omit [IsDomain A] in
/-- Polynomial ring over the localization of a one-variable polynomial ring. -/
theorem free_twist_mvPolynomial_over_localization
    {σ : Type v} [Finite σ] {p : ℕ} [Fact p.Prime]
    [ExpChar A p] [Algebra (Polynomial (ZMod p)) A]
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A] (e : ℕ) :
    Module.Free (MvPolynomial σ A) (FrobeniusSpace p e (MvPolynomial σ A)) := by
  let P := MvPolynomial σ (Polynomial (ZMod p))
  let E : MvPolynomial (σ ⊕ PUnit.{1}) (ZMod p) ≃ₐ[ZMod p] P :=
    (MvPolynomial.sumAlgEquiv (ZMod p) σ PUnit.{1}).trans
      (MvPolynomial.mapAlgEquiv σ (MvPolynomial.uniqueAlgEquiv (ZMod p) PUnit.{1}))
  let : Module.Free P (FrobeniusSpace p e P) :=
    free_twist_ringEquiv E.toRingEquiv (free_twist_mvPolynomial_zmod e)
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := Polynomial (ZMod p)) (S := A)
  exact free_twist_localization (M.map (MvPolynomial.C (σ := σ))) p e

local notation "P" => InterpolationPolynomialRing A
local notation "B" => interpolationAlgebra

private theorem transfer_free {p : ℕ} [ExpChar A p] (e : ℕ) (t : A)
    {T : Type u} [CommRing T] [Algebra (B t) T] [ExpChar T p]
    [IsLocalization.Away (interpolationWitness t) T]
    {L : Type w} [CommRing L] [Algebra T L] [ExpChar L p]
    (W : Submonoid T) (hWL : IsLocalization W L)
    (hP : Module.Free P (FrobeniusSpace p e P)) : Module.Free L (FrobeniusSpace p e L) := by
  let := polynomialAlgebraOnInterpolationAway (L := T) t
  let := isLocalization_polynomialAway_interpolationAway (L := T) t
  let : Module.Free T (FrobeniusSpace p e T) :=
    free_twist_localization (Submonoid.powers (interpolationDelta : P)) p e
  exact free_twist_localization W p e

set_option backward.isDefEq.respectTransparency false in
/-- The monomial presentation of the witness open set transfers the free twists. -/
theorem free_twist_interpolation_open
    {p : ℕ} [ExpChar A p] (e : ℕ) (t : A)
    {R : Type v} [CommRing R] [Algebra (B t) R]
    (N : Submonoid (B t)) [IsLocalization N R]
    {L : Type w} [CommRing L] [Algebra R L] [ExpChar L p]
    [IsLocalization.Away (algebraMap (B t) R (interpolationWitness t)) L]
    (hP : Module.Free P (FrobeniusSpace p e P)) : Module.Free L (FrobeniusSpace p e L) := by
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
  let : IsLocalization.Away (interpolationWitness t) T := inferInstanceAs (IsLocalization D T)
  have hl := IsLocalization.isLocalization_of_submonoid_le T L D W hDW
  exact transfer_free (T := T) (L := L) e t _ hl hP

end PolynomialOpen

set_option backward.isDefEq.respectTransparency false in
/-- Actual uncompleted interpolation witness open. -/
theorem free_twist_interpolationWitnessLocalization (p : ℕ) [Fact p.Prime] (e : ℕ) :
    Module.Free (InterpolationWitnessLocalization p)
      (FrobeniusSpace p e (InterpolationWitnessLocalization p)) := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let L := InterpolationWitnessLocalization p
  let : IsLocalization.Away (algebraMap (interpolationAlgebra t) R (interpolationWitness t)) L :=
    inferInstanceAs (IsLocalization.Away (interpolationVertexWitness t) L)
  exact free_twist_interpolation_open (R := R) (L := L) e t (interpolationVertex t).primeCompl
    (free_twist_mvPolynomial_over_localization (interpolationCoefficientPrime p).primeCompl e)


open IsLocalRing

section GeneralCriterion

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {p : ℕ} [Fact p.Prime] [ExpChar R p] [ExpChar (LocalCompletion R) p]
  [IsDomain (LocalCompletion R)]

/-- A free-Frobenius principal open of the original ring provides a strongly
F-regular principal open in its completion when that completion is a domain. -/
theorem stronglyFRegular_completed_open {δ : R} (hδ : δ ≠ 0)
    (hf : (frobenius R p).Finite)
    (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away δ T] [ExpChar T p]
    (h : ∀ e : ℕ, Module.Free T (FrobeniusSpace p e T))
    (U : Type*) [CommRing U] [Algebra (LocalCompletion R) U]
    [IsLocalization.Away (algebraMap R (LocalCompletion R) δ) U] [ExpChar U p] :
    StronglyFRegular p U := by
  let S := LocalCompletion R
  let := faithfullyFlat_local_completion (R := R)
  have hδ' : algebraMap R S δ ≠ 0 :=
    fun hz => hδ (FaithfulSMul.algebraMap_injective R S (hz.trans (map_zero _).symm))
  have : IsDomain U := IsLocalization.isDomain_of_le_nonZeroDivisors U
    (powers_le_nonZeroDivisors_of_noZeroDivisors hδ')
  have : IsNoetherianRing U := IsLocalization.isNoetherianRing
    (Submonoid.powers (algebraMap R S δ)) U inferInstance
  exact stronglyFRegular_of_free_iterates fun e =>
    free_twist_away_completion (δ := δ) (maximalIdeal R) T U hf (h e)

/-- Transfer the normalized inverse-linear criterion to the completion. -/
theorem weaklyFRegular_completion_of_free_open {δ t : R} (hδ : δ ≠ 0)
    (ht : t ∈ maximalIdeal R) (hf : (frobenius R p).Finite)
    (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away δ T] [ExpChar T p]
    (h : ∀ e : ℕ, Module.Free T (FrobeniusSpace p e T))
    (happ : ∀ ℓ m : ℕ, 0 < ℓ → 0 < m → ∀ N : ℕ,
      ∃ e ≥ N, ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ m),
        IsFrobeniusInverseLinear p e φ ∧ φ (δ ^ ℓ) = 1) :
    WeaklyFRegular p (LocalCompletion R) := by
  let S := LocalCompletion R
  let f := algebraMap R S
  let := faithfullyFlat_local_completion (R := R)
  have hδ' : f δ ≠ 0 :=
    fun hz => hδ (FaithfulSMul.algebraMap_injective R S (hz.trans (map_zero _).symm))
  have ht' : f t ∈ maximalIdeal S :=
    AdicCompletion.maximalIdeal_eq_map.ge (Ideal.mem_map_of_mem f ht)
  let U := Localization.Away (f δ)
  let : ExpChar U p := expChar_of_injective_algebraMap
    (IsLocalization.injective U (powers_le_nonZeroDivisors_of_noZeroDivisors hδ')) p
  have hs := stronglyFRegular_completed_open hδ hf T h U
  have hfs : (frobenius S p).Finite := finite_frobenius_LocalCompletion p hf
  apply weaklyFRegular_of_approximations (δ := f δ) ht'
  · intro L z hz
    exact exists_pow_isTightClosureWitness (power_maps hfs hδ' hs) hz
  · intro ℓ m hℓ hm N
    obtain ⟨e,he,φ,hφ,h1⟩ := happ ℓ m hℓ hm N
    obtain ⟨ψ,hψ,h2⟩ := hφ.exists_completion_mod_pow (maximalIdeal R) h1
    rw [map_pow] at h2
    exact ⟨e,he,ψ,hψ,h2⟩

end GeneralCriterion

set_option backward.isDefEq.respectTransparency false in
/-- The witness open and approximation data are now concrete. Analytic
irreducibility remains an explicit hypothesis of this theorem. -/
theorem weaklyFRegular_interpolationVertexCompletion (p : ℕ) [Fact p.Prime]
    [IsDomain (InterpolationVertexCompletion p)] :
    WeaklyFRegular p (InterpolationVertexCompletion p) := by
  let a := interpolationCoefficientParameter p
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  apply weaklyFRegular_completion_of_free_open (R := InterpolationClosedRing p)
    (interpolationVertexWitness_ne_zero a) (interpolationVertexParameter_mem_maximalIdeal
      (interpolationCoefficientParameter_mem_maximalIdeal p))
    (finite_frobenius_interpolationVertexRing p) (InterpolationWitnessLocalization p)
    (free_twist_interpolationWitnessLocalization p)
  intro ℓ m hℓ _ N
  obtain ⟨E,hE⟩ := exists_interpolationVertex_approximations p (M := m) hℓ
  exact ⟨max N E, le_max_left _ _, hE _ (le_max_right _ _)⟩

end FRegularity
