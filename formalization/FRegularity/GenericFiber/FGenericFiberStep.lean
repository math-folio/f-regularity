module

public import FRegularity.GenericFiber.FGenericFiberRestrictionKernel
public import FRegularity.GenericFiber.FGenericFiberWitness

/-!
# The residual term after lifting the edge coefficients in §5
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {K : Type u} [Field K]

local notation "S" => InterpolationPolynomialRing K
local notation "U[" t "]" => (fiberDifferenceOne t : S)
local notation "V[" t "]" => (fiberDifferenceTwo t : S)

/-- After lifting the coefficients `A` and `B` of the edge decomposition,
the vanishing of the residual restrictions gives the factor `Δ`. -/
theorem fiber_step_of_lifted_restrictions {t : K} (ht : t ≠ 0) {q k : ℕ} {f A B : S}
    (hf : f ∈ genericFiberPiece t (2*q+1) (q+2+k))
    (hA : A ∈ genericFiberPiece t (q+1) (2+k))
    (hB : B ∈ genericFiberPiece t (q+1) (2+k))
    (he : ∀ i, fiberErase i f = (fiberErase i U[t])^q * fiberErase i A +
      (fiberErase i V[t])^q * fiberErase i B) :
    ∃ r ∈ genericFiberPiece t (2*q+1) (q+1+k),
      f = U[t]^q * A + V[t]^q * B + interpolationDelta * r := by
  have hd : q+(q+1) = 2*q+1 := by omega
  have hm : q+(2+k) = q+2+k := by omega
  have hU : U[t]^q ∈ genericFiberPiece t q q := by
    rw [genericFiberPiece_diag]
    exact fiber_power_mem_piece (fiberDifferenceOne_mem_piece t) q
  have hV : V[t]^q ∈ genericFiberPiece t q q := by
    rw [genericFiberPiece_diag]
    exact fiber_power_mem_piece (fiberDifferenceTwo_mem_piece t) q
  have hUA : U[t]^q * A ∈ genericFiberPiece t (2*q+1) (q+2+k) := by
    simpa only [hd, hm] using genericFiberPiece_mul hU hA
  have hVB : V[t]^q * B ∈ genericFiberPiece t (2*q+1) (q+2+k) := by
    simpa only [hd, hm] using genericFiberPiece_mul hV hB
  let R := f - U[t]^q * A - V[t]^q * B
  have hR : R ∈ genericFiberPiece t (2*q+1) ((q+1+k)+1) := by
    have hsum := (genericFiberPiece t (2*q+1) (q+2+k)).sub_mem
      ((genericFiberPiece t (2*q+1) (q+2+k)).sub_mem hf hUA) hVB
    simpa only [show q+1+k+1 = q+2+k by omega] using hsum
  have hres (i : Fin 3) : fiberErase i R = 0 := by
    dsimp only [R]
    rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, he i, add_sub_cancel_left, sub_self]
  obtain ⟨r, hr, hreq⟩ := fiber_restrictions_kernel ht hR hres
  refine ⟨r, hr, ?_⟩
  dsimp only [R] at hreq
  linear_combination hreq

end FRegularity
