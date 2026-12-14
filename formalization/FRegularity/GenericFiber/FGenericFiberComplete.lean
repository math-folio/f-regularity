module

public import FRegularity.GenericFiber.FEdgeDecomposition

/-!
# Frobenius power containment over the generic fiber
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {K : Type u} [Field K] {p : ℕ} [ExpChar K p]

/-- The entire degree `2q+1` piece belongs to the Frobenius power of `I`. -/
theorem fiber_generic_piece_mem_frobeniusPower {t : K} (ht : t ≠ 0) (e : ℕ)
    {f : interpolationAlgebra t}
    (hf : (f : InterpolationPolynomialRing K) ∈ interpolationPiece t (2 * (p^e) + 1)) :
    f ∈ frobeniusPower p e (fiberIdeal t) := by
  refine fiber_piece_mem_frobeniusPower (fiber_inductiveStep_of_edge_decomposition ht
    (fiber_edge_decomposition ht (p := p) e)) ?_ ?_ hf
  · simpa only [Nat.add_comm 1] using fiberQuotientsLift ht (d := 1) Nat.one_pos (p^e+1)
  · exact fiberQuotientsDivide ht (by omega)

/-- The generic-fiber membership `δ X^(2q) ∈ I^[q]` for every `q = p^e`. -/
theorem fiber_generic_witness_mem_frobeniusPower {t : K} (ht : t ≠ 0) (e : ℕ) :
    fiberDistinguishedWitness t * fiberLargeGenerator t 0 ^ (2 * (p^e)) ∈
      frobeniusPower p e (fiberIdeal t) :=
  fiber_witness_mem_of_edge_decomposition ht (fiber_edge_decomposition ht (p := p) e)

/-- The witness in the form used by the Frobenius splitting obstruction. -/
theorem fiber_generic_witness_mul_square_pow_mem {t : K} (ht : t ≠ 0) (e : ℕ) :
    fiberDistinguishedWitness t * (fiberLargeGenerator t 0 ^ 2) ^ (p^e) ∈
      frobeniusPower p e (fiberIdeal t) := by
  simpa only [pow_mul] using fiber_generic_witness_mem_frobeniusPower (p := p) ht e

end FRegularity
