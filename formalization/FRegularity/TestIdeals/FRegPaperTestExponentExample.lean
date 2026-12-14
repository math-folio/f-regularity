module

public import FRegularity.TestIdeals.FRegPaperTestCoefficients

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

namespace FRegularity.PaperTests

private theorem parameter_power_fails_zero_generic {R : Type*} [CommRing R] [IsLocalRing R]
    {p : ℕ} [ExpChar R p] (hweak : WeaklyFRegular p R)
    {t : R} (hm : t∈IsLocalRing.maximalIdeal R) :
    ¬ IsTestExponent p 0 (t^p) (Ideal.span ({t} : Set R)) := by
  intro H
  let I : Ideal R := Ideal.span {t}
  have hIm : I≤IsLocalRing.maximalIdeal R := by
    apply Ideal.span_le.mpr
    intro x hx
    have heq := Set.mem_singleton_iff.mp hx
    exact heq.symm ▸ hm
  have hmem : t^p*1^(p^1)∈frobeniusPower p 1 I := by
    have hI : t∈I := Ideal.mem_span_singleton_self t
    have h := Ideal.mem_map_of_mem (iterateFrobenius R p 1) hI
    have he : (iterateFrobenius R p 1) t = t^p :=
      (iterateFrobenius_def (R := R) p 1 t).trans (by rw [pow_one])
    change t^p*1^(p^1)∈I.map (iterateFrobenius R p 1)
    rw [one_pow,mul_one, ← he]
    exact h
  have hOne := hIm (hweak I 1 (H 1 (by decide) 1 hmem))
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (by
    rw [Ideal.eq_top_iff_one]
    exact hOne)

/-- The manuscript's (d=t^p) example fails one test at exponent one
for the ideal ((t)); in particular (q_0=1) is not a common threshold. -/
theorem parameter_power_not_uniform_zero_testExponent (p : ℕ) [Fact p.Prime] :
    let t := interpolationVertexParameter (interpolationCoefficientParameter p)
    ¬ IsTestExponent p 0 (t^p) (Ideal.span ({t} : Set (InterpolationClosedRing p))) :=
  parameter_power_fails_zero_generic (R := InterpolationClosedRing p)
    (interpolationClosedRing_weaklyFRegular p)
    (interpolationVertexParameter_mem_maximalIdeal
      (interpolationCoefficientParameter_mem_maximalIdeal p))

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.parameter_power_not_uniform_zero_testExponent

