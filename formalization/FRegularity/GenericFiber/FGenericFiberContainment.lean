module

public import FRegularity.GenericFiber.FGenericFiberStep
public import FRegularity.GenericFiber.FGenericFiberSimultaneousLift

/-!
# The edge decomposition and the generic-fiber witness
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {K : Type u} [Field K]

local notation "S" => InterpolationPolynomialRing K
local notation "D[" t "," i "]" => interpolationDifference t (MvPolynomial.X : Fin 3 → S) i
local notation "U[" t "]" => (fiberDifferenceOne t : S)
local notation "V[" t "]" => (fiberDifferenceTwo t : S)

/-- The edge decomposition before lifting its two coefficient families. -/
@[expose] def FiberEdgeDecomposition (t : K) (q : ℕ) : Prop :=
  ∀ (k : ℕ) {f : S}, f ∈ genericFiberPiece t (2*q+1) (q+2+k) →
    ∃ a b : Fin 3 → S,
      (∀ i, (a i).IsHomogeneous (q+1)) ∧ (∀ i, (b i).IsHomogeneous (q+1)) ∧
      (∀ i, fiberErase i (a i) = a i) ∧ (∀ i, fiberErase i (b i) = b i) ∧
      (∀ i j, fiberErase i (D[t,j]^(2+k)*a j) = fiberErase j (D[t,i]^(2+k)*a i)) ∧
      (∀ i j, fiberErase i (D[t,j]^(2+k)*b j) = fiberErase j (D[t,i]^(2+k)*b i)) ∧
      ∀ i, fiberErase i f = (fiberErase i U[t])^q*(D[t,i]^(2+k)*a i) +
        (fiberErase i V[t])^q*(D[t,i]^(2+k)*b i)

/-- Surjectivity of the restriction map in §5 lifts both edge coefficient
families, and its kernel gives the next remainder. -/
theorem fiber_inductiveStep_of_edge_decomposition {t : K} (ht : t ≠ 0) {q : ℕ}
    (hdecomp : FiberEdgeDecomposition t q) : FiberInductiveStep t q := by
  intro k _ f hf
  obtain ⟨a, b, ha, hb, hae, hbe, hac, hbc, heq⟩ := hdecomp k hf
  obtain ⟨A, hA, hAeq⟩ := fiberRestrictionsSurjective ht (by omega) ha hae hac
  obtain ⟨B, hB, hBeq⟩ := fiberRestrictionsSurjective ht (by omega) hb hbe hbc
  have he (i : Fin 3) : fiberErase i f = (fiberErase i U[t])^q * fiberErase i A +
      (fiberErase i V[t])^q * fiberErase i B := by
    simpa only [hAeq i, hBeq i] using heq i
  obtain ⟨r, hr, hreq⟩ := fiber_step_of_lifted_restrictions ht hf hA hB he
  exact ⟨A, B, r, hA, hB, hr, hreq⟩

variable {p : ℕ} [ExpChar K p]

/-- Generic-fiber witness, using the edge decomposition in §5. -/
theorem fiber_witness_mem_of_edge_decomposition {t : K} (ht : t ≠ 0) {e : ℕ}
    (hdecomp : FiberEdgeDecomposition t (p^e)) :
    fiberDistinguishedWitness t * fiberLargeGenerator t 0 ^ (2*(p^e)) ∈
      frobeniusPower p e (fiberIdeal t) := by
  apply fiber_witness_mem_frobeniusPower (fiber_inductiveStep_of_edge_decomposition ht hdecomp)
  · simpa only [Nat.add_comm 1] using fiberQuotientsLift ht (d := 1) Nat.one_pos (p^e+1)
  · exact fiberQuotientsDivide ht (by omega)

end FRegularity
