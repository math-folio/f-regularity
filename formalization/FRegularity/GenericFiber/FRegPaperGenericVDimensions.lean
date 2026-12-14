module

public import FRegularity.GenericFiber.FRegPaperWeightedEdgeDimensions
import all FRegularity.GenericFiber.FRegPaperWeightedEdgeDimensions

/-! # The dimension of the generic-fiber space V(d,m) -/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace FRegularity.PaperGeneric

open MvPolynomial

variable {K : Type*} [Field K]

private theorem rank_nullity_of_surjective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] [Module.Finite K X] (f : X →ₗ[K] Y)
    (hf : Function.Surjective f) :
    Module.finrank K Y + Module.finrank K f.ker = Module.finrank K X := by
  let E := f.quotKerEquivOfSurjective hf
  rw [← E.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank f.ker

/-- The literal dimension formula for V(d,m), for every positive d and m≥0. -/
theorem finrank_genericFiberPiece {t : K} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Module.finrank K (genericFiberPiece t d m) = (d+2).choose 2 + 3*m*d := by
  induction m with
  | zero =>
    have h : genericFiberPiece t d 0 = homogeneousSubmodule (Fin 3) K d := by
      ext f
      simp [mem_genericFiberPiece]
    rw [h, finrank_homogeneousSubmodule_three K]
    simp
  | succ m ih =>
    let X := ↥(genericFiberPiece t d (m+1))
    let Y := ↥(WeightedEdgeSpace t d ((m+1:ℕ):ℤ))
    let f : X →ₗ[K] Y := weightedRestriction t d (m+1)
    have hf : Function.Surjective f := weightedRestriction_surjective ht hd (m+1)
    have hv := rank_nullity_of_surjective (X := X) (Y := Y) f hf
    have hKer : Module.finrank K f.ker = Module.finrank K (genericFiberPiece t d m) := by
      change Module.finrank K (LinearMap.ker (weightedRestriction t d (m+1))) = _
      exact (congrArg (fun N : Submodule K X ↦ Module.finrank K N) 
        (weightedRestriction_succ_ker ht d m)).trans
        (LinearEquiv.ofInjective (mulDelta t d m) (mulDelta_injective t d m)).finrank_eq.symm
    have hY : Module.finrank K Y = 3*d := finrank_weightedEdgeSpace t hd _
    calc
      _ = Module.finrank K Y + Module.finrank K f.ker := hv.symm
      _ = 3*d+((d+2).choose 2+3*m*d) := congrArg₂ (·+·) hY (hKer.trans ih)
      _ = _ := by ring

end FRegularity.PaperGeneric

#print axioms FRegularity.PaperGeneric.finrank_genericFiberPiece
