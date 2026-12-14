module

public import FRegularity.Interpolation.FInterpolationPolynomialFinalLocalization
public import FRegularity.Interpolation.FInterpolationIntersectionSaturation
public import FRegularity.Foundations.FRegularCriterion
public import FRegularity.Frobenius.FPolynomialTraceAwayConcrete

/-! The approximation criterion for weak Frobenius regularity at the vertex. -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

/-- The vertex local ring of the manuscript in characteristic `p`. -/
noncomputable abbrev InterpolationClosedRing (p : ℕ) [Fact p.Prime] :=
  InterpolationVertexRing (interpolationCoefficientParameter p)

/-- The open localization of the vertex ring obtained by inverting the witness. -/
noncomputable abbrev InterpolationWitnessLocalization (p : ℕ) [Fact p.Prime] :=
  Localization.Away (interpolationVertexWitness (interpolationCoefficientParameter p))

noncomputable instance interpolationWitnessLocalization_commRing (p : ℕ) [Fact p.Prime] :
    CommRing (InterpolationWitnessLocalization p) :=
  @OreLocalization.instCommRing (InterpolationClosedRing p) inferInstance
    (Submonoid.powers (interpolationVertexWitness (interpolationCoefficientParameter p))) inferInstance

set_option backward.isDefEq.respectTransparency false in
instance interpolationWitnessLocalization_expChar (p : ℕ) [Fact p.Prime] :
    ExpChar (InterpolationWitnessLocalization p) p :=
  expChar_of_injective_algebraMap
    (IsLocalization.injective (R := InterpolationClosedRing p)
      (M := Submonoid.powers (interpolationVertexWitness (interpolationCoefficientParameter p)))
      (InterpolationWitnessLocalization p) (powers_le_nonZeroDivisors_of_noZeroDivisors
        (interpolationVertexWitness_ne_zero (interpolationCoefficientParameter p)))) p

theorem interpolationCoefficientParameter_ne_zero (p : ℕ) [Fact p.Prime] :
    interpolationCoefficientParameter p ≠ 0 := by
  intro h
  apply Polynomial.X_ne_zero (R := ZMod p)
  apply IsLocalization.injective (InterpolationCoefficientRing p)
    (Ideal.primeCompl_le_nonZeroDivisors (interpolationCoefficientPrime p))
  simpa only [map_zero, interpolationCoefficientParameter] using h

/-- For every fixed precision and witness power there are normalized maps at
all sufficiently large Frobenius exponents on the vertex ring itself. -/
theorem exists_interpolationVertex_approximations (p : ℕ) [Fact p.Prime] {ell M : ℕ}
    (hell : 0 < ell) :
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    ∃ E : ℕ, ∀ e ≥ E,
      ∃ ψ : R →+ InterpolationVertexQuotient t M,
        IsFrobeniusInverseLinear (R := R) (M := InterpolationVertexQuotient t M) p e ψ ∧
          ψ (interpolationVertexWitness t ^ ell) = 1 := by
  let t := interpolationCoefficientParameter p
  have ht := interpolationCoefficientParameter_mem_maximalIdeal p
  have ht0 := interpolationCoefficientParameter_ne_zero p
  have hg : InterpolationGluing t M := interpolationGluing ht M
  have hs : InterpolationSaturation t M :=
    interpolationSaturation (fun _ h ↦ (mul_eq_zero.mp h).resolve_left ht0) M
  obtain ⟨E, hE⟩ := exists_interpolation_quotient_projection_at_parameter p hell hg hs
  refine ⟨E, fun e he ↦ ?_⟩
  obtain ⟨φ, hφ, hw⟩ := hE e he 0 (Nat.pow_pos (Fact.out : p.Prime).pos)
  exact interpolationVertex_localize_approximation hφ (by simpa only [pow_zero, one_mul] using hw)

set_option backward.isDefEq.respectTransparency false in
/-- Weak Frobenius regularity at the vertex, from finiteness of Frobenius and
strong regularity on the open set where the witness is invertible. -/
theorem weaklyFRegular_interpolationClosedRing (p : ℕ) [Fact p.Prime]
    [IsNoetherianRing (InterpolationClosedRing p)]
    (hf : RingHom.Finite (A := InterpolationClosedRing p) (B := InterpolationClosedRing p)
      (frobenius (InterpolationClosedRing p) p))
    (hs : StronglyFRegular p (InterpolationWitnessLocalization p)) :
    WeaklyFRegular p (InterpolationClosedRing p) := by
  let t := interpolationCoefficientParameter p
  have ht := interpolationVertexParameter_mem_maximalIdeal
    (interpolationCoefficientParameter_mem_maximalIdeal p)
  have hd := interpolationVertexWitness_ne_zero t
  apply weaklyFRegular_of_approximations ht
  · intro L z hz
    exact exists_pow_isTightClosureWitness (power_maps hf hd hs) hz
  · intro ell M hell _ N
    obtain ⟨E, hE⟩ := exists_interpolationVertex_approximations p (M := M) hell
    exact ⟨max N E, le_max_left _ _, hE _ (le_max_right _ _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The concrete local ring of the manuscript is weakly Frobenius regular. -/
theorem interpolationClosedRing_weaklyFRegular (p : ℕ) [Fact p.Prime] :
    WeaklyFRegular p (InterpolationClosedRing p) := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  exact weaklyFRegular_interpolationClosedRing p (finite_frobenius_interpolationVertexRing p)
    (stronglyFRegular_interpolationVertexWitnessLocalization (L := InterpolationWitnessLocalization p) p)

end FRegularity
