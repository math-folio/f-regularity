module

public import FRegularity.Affine.TightPlusEdges
public import FRegularity.Frobenius.FPolynomialTraceAway

/-! # An affine interpolation algebra over a domain with invertible parameter -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.TightPlus

open MvPolynomial

variable {K : Type} [CommRing K] [IsDomain K] {t : K}
local notation "S" => InterpolationPolynomialRing K

/-- The fixed witness works over the coefficient ring itself. -/
theorem tight (p : ℕ) [ExpChar K p] (ht : IsUnit t) :
    memTightClosure p (fiberIdeal t) (fiberLargeGenerator t 0 ^ 2) :=
  ⟨fiberDistinguishedWitness t, interpolationWitness_ne_zero t, 0, fun e _ ↦
    have step : FiberInductiveStep t (p^e) :=
      fun k _ _ hf ↦ fiber_inductiveStep_of_edge_decomposition ht
        (fiber_edge_decomposition ht (p := p) e 0) k hf
    have lift : FiberQuotientsLift t (p^e+1) (3*(p^e+1)+1) := by
      simpa only [Nat.add_comm 1] using fiberQuotientsLift ht (d := 1) Nat.one_pos (p^e+1)
    by
      simpa only [pow_mul] using fiber_witness_mem_frobeniusPower (p := p) (e := e) step lift
        (fiberQuotientsDivide ht (by omega))⟩

/-- Alternating corrections for the residual term when q = 1. -/
private theorem residual (ht : IsUnit t) (s : ℕ) {r : S}
    (hr : r ∈ genericFiberPiece t (s+3) (s+2)) :
    ∃ H : Fin 3 → S, (∀ i, H i ∈ interpolationPiece t (s+2)) ∧
      r = ∑ i, X i ^ 1 * H i :=
  let n := (s+1) + 3*(s+2)
  have h := mem_genericFiberPiece.mp hr
  have hd : r.IsHomogeneous (n+1+1) :=
    (show s+3+3*(s+2) = n+1+1 by unfold n; omega) ▸ h.1
  let ⟨g,hg,he⟩ := fiber_homogeneous_exists_coefficients (q := 1) (n := n+1) (by omega) hd
  let ⟨H,hH,hE⟩ := fiber_coefficients_mem_of_lift_divide
    (fiberQuotientsLift ht (Nat.succ_pos s) (s+2)) (fiberQuotientsDivide ht (by omega))
    h.2 hg he
  ⟨H, fun i ↦ mem_interpolationPiece.mpr
    ⟨(show n+1 = 4*(s+2) by unfold n; omega) ▸ (hH i).1, (hH i).2⟩, hE⟩

/-- One step of generation, including all degrees between consecutive Frobenius powers. -/
private theorem generate (p : ℕ) [ExpChar K p] (ht : IsUnit t)
    (D : Subalgebra K S) (one : interpolationPiece t 1 ≤ D.toSubmodule)
    (s : ℕ) (ih : interpolationPiece t (s+2) ≤ D.toSubmodule) :
    interpolationPiece t (s+3) ≤ D.toSubmodule :=
  fun f hf ↦
    have edges : FiberEdgeDecomposition t 1 s := fiber_edge_decomposition ht (p := p) 0 s
    have hin : f ∈ genericFiberPiece t (2*1+(1+s)) (1+2+s) := by
      simpa only [show 2*1+(1+s) = s+3 by omega, show 1+2+s = s+3 by omega,
        genericFiberPiece_diag] using hf
    let ⟨a,b,r,ha,hb,hr,he⟩ := fiber_inductiveStep_of_edge_decomposition ht edges s hin
    have ha' : a ∈ D := ih (by
      simpa only [show 1+(1+s) = s+2 by omega, show 2+s = s+2 by omega, genericFiberPiece_diag]
        using ha)
    have hb' : b ∈ D := ih (by
      simpa only [show 1+(1+s) = s+2 by omega, show 2+s = s+2 by omega, genericFiberPiece_diag]
        using hb)
    let ⟨H,hH,hE⟩ := residual ht s (r := r) (by
      simpa only [show 2*1+(1+s) = s+3 by omega, show 1+1+s = s+2 by omega] using hr)
    have hprod : interpolationDelta * r ∈ D :=
      have heq : interpolationDelta * r = ∑ i, fiberSmallPolynomial i * H i := by
        simp only [hE, Finset.mul_sum, fiberSmallPolynomial, pow_one, mul_assoc, mul_left_comm]
      heq.symm ▸ D.sum_mem fun i _ ↦ D.mul_mem (one (fiberSmallPolynomial_mem_piece t i)) (ih (hH i))
    he.symm ▸ D.add_mem (D.add_mem
      (D.mul_mem (D.pow_mem (one (fiberDifferenceOne_mem_piece t)) 1) ha')
      (D.mul_mem (D.pow_mem (one (fiberDifferenceTwo_mem_piece t)) 1) hb')) hprod

/-- The first three pieces suffice over a Noetherian coefficient domain. -/
theorem affine (p : ℕ) [ExpChar K p] [IsNoetherianRing K] (ht : IsUnit t) :
    Algebra.FiniteType K (interpolationAlgebra t) :=
  have fg (i : ℕ) : (interpolationPiece t i).FG :=
    (homogeneousSubmodule_fg (Fin 3) K (4*i)).of_le inf_le_left
  let ⟨g,hg⟩ := ((fg 0).sup (fg 1)).sup (fg 2)
  let D := Algebra.adjoin K (g : Set S)
  have h : interpolationPiece t 0 ⊔ interpolationPiece t 1 ⊔ interpolationPiece t 2 ≤
      D.toSubmodule :=
    le_trans (le_of_eq hg.symm) (Submodule.span_le.mpr Algebra.subset_adjoin)
  have h₀ := le_trans (le_trans le_sup_left le_sup_left) h
  have h₁ := le_trans (le_trans le_sup_right le_sup_left) h
  have h₂ := le_trans le_sup_right h
  have hi : ∀ n : ℕ, interpolationPiece t n ≤ D.toSubmodule
    | 0 => h₀
    | 1 => h₁
    | n+2 => Nat.rec (motive := fun m ↦ interpolationPiece t (m+2) ≤ D.toSubmodule)
        h₂ (generate p ht D h₁) n
  have hin (n : ℕ) : interpolationPiece t n ≤ (interpolationAlgebra t).toSubmodule :=
    fun _ ha ↦ mem_interpolationAlgebra_of_piece ha
  have hD : D ≤ interpolationAlgebra t := Algebra.adjoin_le fun _ hx ↦
    (show Submodule.span K (g : Set S) ≤ (interpolationAlgebra t).toSubmodule from
      le_trans (le_of_eq hg) (sup_le (sup_le (hin 0) (hin 1)) (hin 2))) (Submodule.subset_span hx)
  (Subalgebra.fg_iff_finiteType _).mp
    ⟨g, le_antisymm hD (show (⨆ n, interpolationPiece t n) ≤ D.toSubmodule from iSup_le hi)⟩

end FRegularity.TightPlus
