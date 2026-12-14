module

public import FRegularity.TestIdeals.FRegPaperTestCoefficients

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace FRegularity.PaperTests
open FRegularity.PaperAudit

/-- Every coefficient from the actual positive prime has a witness against
every individual Frobenius test for the specified ideal. -/
theorem positive_coefficients_fail_at_exponent (p e : ℕ) [Fact p.Prime]
    {d : InterpolationClosedRing p}
    (hd : d∈vertexLineIdeal (interpolationCoefficientParameter p)) :
    let t := interpolationCoefficientParameter p
    let I := interpolationVertexFiberIdeal t
    ∃ z : InterpolationClosedRing p,
      d*z^(p^e)∈frobeniusPower p e I ∧ ¬memTightClosure p I z := by
  let t := interpolationCoefficientParameter p
  let A := InterpolationCoefficientRing p
  let R := InterpolationClosedRing p
  let K := InterpolationCoefficientFractionField p
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  exact failed_at_exponent_of_cleared (R := R) (p := p) (e := e)
    (t := interpolationVertexParameter t) (x := interpolationVertexLargeGenerator t ^ 2)
    (interpolationClosedRing_weaklyFRegular p) (interpolationClosedRing_nonmem p)
    (vertex_p_pow_mem_clear (p := p) (e := e)
      (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p) (IsFractionRing.injective A K) hd)

private theorem criterion_positive_has_no_testExponent (p : ℕ) [Fact p.Prime]
    {d : InterpolationClosedRing p}
    (hd : d∈vertexLineIdeal (interpolationCoefficientParameter p)) (N : ℕ) :
    ¬ IsTestExponent p N d (interpolationVertexFiberIdeal (interpolationCoefficientParameter p)) := by
  intro h
  obtain ⟨z,hz,hn⟩ := positive_coefficients_fail_at_exponent p N hd
  exact hn (h N le_rfl z hz)

theorem fiberIdeal_testExponent_iff (p : ℕ) [Fact p.Prime]
    (d : InterpolationClosedRing p) :
    (∃ N : ℕ, IsTestExponent p N d
      (interpolationVertexFiberIdeal (interpolationCoefficientParameter p))) ↔
      d ∉ vertexLineIdeal (interpolationCoefficientParameter p) := by
  constructor
  · rintro ⟨N,h⟩ hd
    exact criterion_positive_has_no_testExponent p hd N h
  · intro hd
    obtain ⟨N,h⟩ := all_ideals_test_outside_positive p hd
    exact ⟨N,h (interpolationVertexFiberIdeal (interpolationCoefficientParameter p))⟩

theorem uniform_testExponent_iff (p : ℕ) [Fact p.Prime] (d : InterpolationClosedRing p) :
    (∃ N : ℕ, ∀ I : Ideal (InterpolationClosedRing p), IsTestExponent p N d I) ↔
      d ∉ vertexLineIdeal (interpolationCoefficientParameter p) := by
  constructor
  · rintro ⟨N,h⟩
    exact (fiberIdeal_testExponent_iff p d).mp
      ⟨N,h (interpolationVertexFiberIdeal (interpolationCoefficientParameter p))⟩
  · exact all_ideals_test_outside_positive p


end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.positive_coefficients_fail_at_exponent
#print axioms FRegularity.PaperTests.fiberIdeal_testExponent_iff
#print axioms FRegularity.PaperTests.uniform_testExponent_iff


