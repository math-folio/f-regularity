module

public import FRegularity.TestIdeals.FRegPaperTestCoefficients

/-!
# The paper's sharp stated sufficient test threshold

Given the order i of the nonzero coefficient of d modulo the positive
prime, the proof in the manuscript applies at *each* q=pᵉ with e≥1,
q>i. This supplements, rather than changes, the already checked uniform
existence theorem. It does not assert that this threshold is minimal.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperTests

open PaperAudit

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient d itself splits at the prescribed positive exponent
as soon as q exceeds the t-adic order of its residue modulo the line. -/
theorem splits_coefficient_at_q_of_residue (p : ℕ) [Fact p.Prime]
    {d : InterpolationClosedRing p} {i e : ℕ} (he : 0 < e) (hiq : i < p^e)
    (u : (InterpolationCoefficientRing p)ˣ)
    (hd : closedCoefficient p d = (u : InterpolationCoefficientRing p) *
      interpolationCoefficientParameter p ^ i) :
    ∃ φ : InterpolationClosedRing p →+ InterpolationClosedRing p,
      IsFrobeniusInverseLinear (R := InterpolationClosedRing p)
        (M := InterpolationClosedRing p) p e φ ∧ φ d = 1 := by
  let t := interpolationCoefficientParameter p
  let A := InterpolationCoefficientRing p
  let R := InterpolationClosedRing p
  let K := InterpolationCoefficientFractionField p
  let z := interpolationVertexParameter t
  let P := vertexLineIdeal t
  let f := closedCoefficient p
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  have hP : P ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (J := P) ((vertexLineIdeal_isPrime t).ne_top)
  have hPc : Compatible p P := fun e _ φ hφ w hw =>
    vertex_compatible (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p)
      (IsFractionRing.injective A K) hφ hw
  let v : Rˣ := Units.map (algebraMap A R) u
  have hres : d - (v:R)*z^i ∈ P := by
    change d - (v:R)*z^i ∈ vertexLineIdeal (interpolationCoefficientParameter p)
    rw [← closedCoefficient_ker p]
    change f (d - (v:R)*z^i)=0
    have hbase : f (v:R) = (u:A) := closedCoefficient_on_coefficient p _
    have hz : f z = t := closedCoefficient_parameter p
    rw [f.map_sub d ((v:R)*z^i), f.map_mul (v:R) (z^i),
      map_pow f z i, hbase, hz, hd, sub_self]
  obtain ⟨ψ,hψ,hψi⟩ := interpolationClosedRing_exact_traceSections p e i hiq
  have h1 : ψ (z^i) = 1 := by simpa using hψi i hiq
  exact splitting_of_unit_times_parameter hP hPc v he hres hψ h1

set_option backward.isDefEq.respectTransparency false in
/-- At every positive exponent with q>i, a single Frobenius membership test
with d proves actual ideal membership, uniformly in the ideal. -/
theorem all_ideals_test_at_q_above_order (p : ℕ) [Fact p.Prime]
    {d : InterpolationClosedRing p} {i e : ℕ} (he : 0 < e) (hiq : i < p^e)
    (u : (InterpolationCoefficientRing p)ˣ)
    (hd : closedCoefficient p d = (u : InterpolationCoefficientRing p) *
      interpolationCoefficientParameter p ^ i)
    (I : Ideal (InterpolationClosedRing p)) (z : InterpolationClosedRing p)
    (hz : d*z^(p^e) ∈ frobeniusPower p e I) : z ∈ I := by
  obtain ⟨φ,hφ,h1⟩ := splits_coefficient_at_q_of_residue p he hiq u hd
  exact membership_of_splitting hφ h1 hz

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.splits_coefficient_at_q_of_residue
#print axioms FRegularity.PaperTests.all_ideals_test_at_q_above_order
