module

public import FRegularity.Completion.FRegPaperArtinTransfer
public import FRegularity.Localization.FRegPaperSection
public import FRegularity.Completion.FRegPaperCompletedDomain

/-!
# The actual Artinian counterexample

Source: [§10, prop:artin](../../../english/sec-completion.tex#L93).
-/

public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperArtin

section Actual

set_option maxHeartbeats 100000
variable (p : ℕ) [Fact p.Prime]
local notation "R" => InterpolationClosedRing p
local notation "t" => interpolationCoefficientParameter p
attribute [local instance] isNoetherianRing_interpolationVertexRing

/-- Proposition artin for the original L and the prescribed ζ, uniformly in
the prime. Here ζ is the class of the image of X² divided by τ. The completed example is an actual domain by
`isDomain_interpolationVertexCompletion_of_operators`. -/
theorem completedVertex_artinian_obstruction :
    CompletedArtinClaim («R» := R) p (interpolationVertexParameter t)
      (interpolationVertexLargeGenerator t ^ 2) (interpolationVertexFiberIdeal t) :=
  @completedClaim_of_inputs R inferInstance (isNoetherianRing_interpolationVertexRing p)
    inferInstance p inferInstance (interpolationVertexParameter t)
    (interpolationVertexLargeGenerator t ^ 2) (interpolationVertexWitness t)
    (interpolationVertexFiberIdeal t)
    (isDomain_interpolationVertexCompletion_of_operators p)
    (completedVertex_weaklyFRegular p)
    (interpolationVertexParameter_mem_maximalIdeal (interpolationCoefficientParameter_mem_maximalIdeal p))
    (PaperPrecision.closed_parameter_radical p)
    (PaperPrecision.closed_separation_exact p)
    (interpolationVertexWitness_ne_zero t)
    (fun e _ => interpolationClosedRing_pow_mul_mem_frobeniusPower p e)

end Actual

end FRegularity.PaperArtin
