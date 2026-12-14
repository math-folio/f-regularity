module

public import FRegularity.Interpolation.FInterpolationPolynomialFinal

/-!
# The exact weak-regularity reduction of the manuscript

Here E is an arbitrary nontrivial localization of the actual graded
algebra over the prime field. The bound is stated on q = pᵉ itself.
The second statement exposes the printed reduction from maps on the
graded algebra, before transporting them to the vertex localization.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperReduction

variable {p : ℕ} [Fact p.Prime]

local notation "B" => interpolationAlgebra (interpolationCoefficientParameter p)

set_option backward.isDefEq.respectTransparency false in
/-- The distinguished witness is a test multiplier for every tight-closure
membership in every localization E of the concrete graded algebra B. -/
theorem delta_power_witness_localization
    {E : Type} [CommRing E] [IsDomain E] [ExpChar E p] [Algebra B E]
    (M : Submonoid B) [IsLocalization M E] {I : Ideal E} {w : E}
    (hw : memTightClosure p I w) :
    ∃ ell : ℕ, 0 < ell ∧ ∃ q₀ : ℕ, ∀ e : ℕ, q₀ ≤ p^e →
      (algebraMap B E (interpolationWitness (interpolationCoefficientParameter p)))^ell * w^(p^e) ∈
        frobeniusPower p e I := by
  let t := interpolationCoefficientParameter p
  let δ := algebraMap B E (interpolationWitness t)
  let G := Localization.Away δ
  let : ExpChar B p :=
    (interpolationAlgebra t).val.toRingHom.expChar Subtype.val_injective p
  have hm : M ≤ nonZeroDivisors B := by
    intro x hx
    apply mem_nonZeroDivisors_of_ne_zero
    intro he
    have hu := IsLocalization.map_units E (⟨x, hx⟩ : M)
    change IsUnit (algebraMap B E x) at hu
    rw [he, map_zero] at hu
    exact not_isUnit_zero hu
  have hδ : δ ≠ 0 := by
    intro h
    exact interpolationWitness_ne_zero t
      (IsLocalization.injective E hm (h.trans (map_zero _).symm))
  let : ExpChar G p := expChar_of_injective_algebraMap (A := G)
    (IsLocalization.injective G (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)) p
  let := finiteType_interpolationAlgebra_at_parameter p
  have hA : (frobenius (InterpolationCoefficientRing p) p).Finite :=
    finite_frobenius_of_polynomialLocalization (interpolationCoefficientPrime p).primeCompl
  have hB : (frobenius B p).Finite := finite_frobenius_of_finiteType hA
  have hE : (frobenius E p).Finite := finite_frobenius_localization (A := E) M hB
  have hG : StronglyFRegular p G :=
    stronglyFRegular_localized_interpolationAway_of_polynomialLocalization (R := E) (L := G)
      (interpolationCoefficientPrime p).primeCompl t M
  obtain ⟨ell, hpos, N, hN⟩ :=
    exists_pow_isTightClosureWitness (power_maps hE hδ hG) hw
  refine ⟨ell, hpos, p^N, fun e he ↦ hN e ?_⟩
  exact (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp he

set_option backward.isDefEq.respectTransparency false in
/-- The precise pre-localization criterion used in the paper: a fresh
exponent may be chosen after the requested precision M. -/
theorem weaklyFRegular_of_graded_approximations
    (h : ∀ ell M : ℕ, 0 < ell → 0 < M → ∀ q₀ : ℕ,
      ∃ e : ℕ, q₀ ≤ p^e ∧
        ∃ φ : B →+ (B ⧸ interpolationAdicIdeal (interpolationCoefficientParameter p) M),
          IsFrobeniusInverseLinear p e φ ∧
          φ (interpolationWitness (interpolationCoefficientParameter p) ^ ell) = 1) :
    WeaklyFRegular p (InterpolationClosedRing p) := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let : IsNoetherianRing R := isNoetherianRing_interpolationVertexRing p
  have ht := interpolationVertexParameter_mem_maximalIdeal
    (interpolationCoefficientParameter_mem_maximalIdeal p)
  apply weaklyFRegular_of_approximations ht
  · intro I w hw
    exact exists_pow_isTightClosureWitness
      (power_maps (finite_frobenius_interpolationVertexRing p)
        (interpolationVertexWitness_ne_zero t)
        (stronglyFRegular_interpolationVertexWitnessLocalization (L := InterpolationWitnessLocalization p) p))
      hw
  · intro ell M hell hM N
    obtain ⟨e, he, φ, hφ, hval⟩ := h ell M hell hM (p^N)
    exact ⟨e, (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp he,
      interpolationVertex_localize_approximation hφ hval⟩

end FRegularity.PaperReduction

#print axioms FRegularity.PaperReduction.delta_power_witness_localization
#print axioms FRegularity.PaperReduction.weaklyFRegular_of_graded_approximations
