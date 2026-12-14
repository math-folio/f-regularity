module

public import FRegularity.Completion.FRegPaperCompletedDomain
public import FRegularity.Affine.FRegPaperAffineDimension
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Dimension of the completed vertex

Flatness gives going-down. The closed fiber is a field, so the height
formula for local flat maps gives equality without a dimension assumption
on the completion.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity
open IsLocalRing

theorem localCompletion_dimension (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ringKrullDim (LocalCompletion R) = ringKrullDim R := by
  let := faithfullyFlat_local_completion (R := R)
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal R) (maximalIdeal (LocalCompletion R))
  have heq : maximalIdeal (LocalCompletion R) =
      (maximalIdeal R).map (algebraMap R (LocalCompletion R)) :=
    AdicCompletion.maximalIdeal_eq_map
  rw [← heq, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, h, maximalIdeal_height_eq_ringKrullDim]

theorem completedVertex_dimension (p : ℕ) [Fact p.Prime] :
    ringKrullDim (InterpolationVertexCompletion p) = 4 := by
  let : IsNoetherianRing (InterpolationClosedRing p) :=
    isNoetherianRing_interpolationVertexRing p
  exact (localCompletion_dimension (InterpolationClosedRing p)).trans
    (PaperSplinter.closed_dimension p)

end FRegularity
