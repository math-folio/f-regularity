module

public import FRegularity.TestIdeals.FRegPaperTestRank
public import FRegularity.TestIdeals.FRegPaperTestCoefficients
public import FRegularity.TestIdeals.FRegPaperTestCoefficientExpansion

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

namespace FRegularity.PaperTests
open FRegularity.PaperAudit

/-- Exactly (p^e) free direct-summand factors occur for the concrete
vertex ring, stated as attainment and the universal rank upper bound. -/
theorem closedRing_frobeniusQuotient_exact (p e : ℕ) [Fact p.Prime] (he : 0<e) :
    HasFrobeniusQuotient p e (InterpolationClosedRing p) (p^e) ∧
      ∀ a : ℕ, HasFrobeniusQuotient p e (InterpolationClosedRing p) a → a ≤ p^e := by
  let t := interpolationCoefficientParameter p
  let z := interpolationVertexParameter t
  let A := InterpolationCoefficientRing p
  let R := InterpolationClosedRing p
  let K := InterpolationCoefficientFractionField p
  let P := vertexLineIdeal t
  let C := closedCoefficient p
  let f := algebraMap A R
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  refine ⟨frobeniusQuotient_rank_at_least_of_sections (R := R) (p := p) e z
    (fun j hj => interpolationClosedRing_exact_traceSections p e j hj), ?_⟩
  intro a ha
  have hP : P≤IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (J := P) (vertexLineIdeal_isPrime t).ne_top
  have hc : Compatible (R := R) p P := fun e _ φ hφ w hw =>
    vertex_compatible (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p)
      (IsFractionRing.injective A K) hφ hw
  refine frobeniusQuotient_rank_le_of_generation he hP hc
    (fun j : Fin (p^e) => z^j.val) ?_ ha
  intro x
  obtain ⟨c,hc'⟩ := coefficientRing_frobenius_generate p e (C x)
  refine ⟨fun j => f (c j), ?_⟩
  change x - ∑ j, (f (c j))^(p^e)*z^j.val ∈ vertexLineIdeal (interpolationCoefficientParameter p)
  rw [← closedCoefficient_ker p]
  let w : R := ∑ j : Fin (p^e), (f (c j))^(p^e)*z^j.val
  change C (x-w)=0
  rw [C.map_sub x w, sub_eq_zero]
  calc
    C x = ∑ j, c j ^ (p^e) * t^j.val := hc'
    _ = ∑ j : Fin (p^e), C ((f (c j))^(p^e)*z^j.val) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [C.map_mul ((f (c j))^(p^e)) (z^j.val),
        map_pow C (f (c j)) (p^e), map_pow C z j.val,
        show C (f (c j))=c j from closedCoefficient_on_coefficient p (c j),
        show C z=t from closedCoefficient_parameter p]
    _ = C w := (map_sum C (fun j : Fin (p^e) => (f (c j))^(p^e)*z^j.val) Finset.univ).symm

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.closedRing_frobeniusQuotient_exact

