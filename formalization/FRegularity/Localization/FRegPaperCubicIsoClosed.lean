module
public import FRegularity.Localization.FRegPaperCubicIso
public import FRegularity.Construction.FRegPaperClosedFiberIndependence
public import FRegularity.Construction.FRegPaperClosedFiberSpan
public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
namespace FRegularity.PaperQuotientIso

-- Infer the dependent quotient representation directly from the checked
-- data, rather than choosing another quotient instance at the vertex.
set_option linter.defProp false in
/-- The marked cubic quotient at the actual closed vertex. -/
noncomputable def interpolation_closed_cubic_quotient (p : ℕ) [Fact p.Prime] :=
  cubic_quotient_iso_of_membership
    (A := InterpolationCoefficientRing p) (R := InterpolationClosedRing p)
    (interpolationVertexFiberIdeal (interpolationCoefficientParameter p))
    (interpolationVertexLargeGenerator (interpolationCoefficientParameter p))
    (PaperTests.closedRing_large_cube_mem p)
    (fun _ _ _ h ↦ PaperTests.closedRing_three_term_independence p h)
    (PaperTests.closedRing_three_term_spanning p)

set_option pp.funBinderTypes true in
#check interpolation_closed_cubic_quotient
#print axioms interpolation_closed_cubic_quotient

end FRegularity.PaperQuotientIso
