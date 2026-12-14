module

public import FRegularity.GenericFiber.FGenericFiberLifting
public import FRegularity.GenericFiber.FGenericFiberGenerators
public import FRegularity.Foundations.FRegularWeak
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.CharP.Algebra


/-!
# Iterating the coefficient decomposition and obtaining the witness in §6
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open scoped BigOperators

universe u

variable {K : Type u} [CommRing K]

/-- The input from §5 needed for each nonfinal step of §6. -/
@[expose] def FiberInductiveStep (t : K) (q : ℕ) : Prop :=
  ∀ k < q, ∀ f : InterpolationPolynomialRing K, f ∈ genericFiberPiece t (2*q+1) (q+2+k) →
    ∃ a b r : InterpolationPolynomialRing K,
      a ∈ genericFiberPiece t (q+1) (2+k) ∧ b ∈ genericFiberPiece t (q+1) (2+k) ∧
        r ∈ genericFiberPiece t (2*q+1) (q+1+k) ∧
        f = (fiberDifferenceOne t : InterpolationPolynomialRing K) ^ q * a +
          (fiberDifferenceTwo t : InterpolationPolynomialRing K) ^ q * b + interpolationDelta * r

private theorem fiber_iterate_step {t : K} {q : ℕ} (hstep : FiberInductiveStep t q)
    (k : ℕ) (hk : k ≤ q) {f : InterpolationPolynomialRing K}
    (hf : f ∈ genericFiberPiece t (2*q+1) (q+1+k)) :
    ∃ a b r : InterpolationPolynomialRing K,
      a ∈ genericFiberPiece t (q+1) (q+1) ∧ b ∈ genericFiberPiece t (q+1) (q+1) ∧
        r ∈ genericFiberPiece t (2*q+1) (q+1) ∧
        interpolationDelta ^ (q-k) * f =
          (fiberDifferenceOne t : InterpolationPolynomialRing K) ^ q * a +
          (fiberDifferenceTwo t : InterpolationPolynomialRing K) ^ q * b + interpolationDelta ^ q * r := by
  induction k generalizing f with
  | zero =>
    exact ⟨0, 0, f, Submodule.zero_mem _, Submodule.zero_mem _, by simpa using hf, by simp⟩
  | succ k ih =>
    have hkq : k < q := by omega
    have hf' : f ∈ genericFiberPiece t (2*q+1) (q+2+k) := by
      simpa only [show q+2+k = q+1+(k+1) by omega, Nat.succ_eq_add_one] using hf
    obtain ⟨a, b, r, ha, hb, hr, heq⟩ := hstep k hkq f hf'
    obtain ⟨A, B, R, hA, hB, hR, hrec⟩ := ih (by omega) hr
    let D : InterpolationPolynomialRing K := interpolationDelta
    have hmem {v : InterpolationPolynomialRing K} (hv : v ∈ genericFiberPiece t (q+1) (2+k)) :
        D ^ (q - (k+1)) * v ∈ genericFiberPiece t (q+1) (q+1) := by
      have hidx : q - (k+1) + (2+k) = q+1 := by omega
      simpa only [zero_add, hidx] using genericFiberPiece_mul
        (genericFiberPiece_delta_pow t (q-(k+1))) hv
    refine ⟨D ^ (q-(k+1)) * a + A, D ^ (q-(k+1)) * b + B, R,
      Submodule.add_mem _ (hmem ha) hA, Submodule.add_mem _ (hmem hb) hB, hR, ?_⟩
    let U : InterpolationPolynomialRing K := fiberDifferenceOne t
    let V : InterpolationPolynomialRing K := fiberDifferenceTwo t
    change D ^ (q-(k+1)) * f = U ^ q * (D ^ (q-(k+1)) * a + A) +
      V ^ q * (D ^ (q-(k+1)) * b + B) + D ^ q * R
    have hp : D ^ (q-k) = D ^ (q-(k+1)) * D := by
      have hs : q-k = (q-(k+1)) + 1 := by omega
      rw [hs, pow_succ]
    calc
      D ^ (q-(k+1)) * f = U ^ q * (D ^ (q-(k+1)) * a) +
          V ^ q * (D ^ (q-(k+1)) * b) + D ^ (q-k) * r := by
        rw [heq, hp]
        change D ^ (q-(k+1)) * (U ^ q * a + V ^ q * b + D * r) = _
        ring
      _ = _ := by
        change D ^ (q-k) * r = U ^ q * A + V ^ q * B + D ^ q * R at hrec
        rw [hrec]
        ring

/-- The decomposition left after the `q` nonfinal stages of §6. -/
theorem fiber_iterate_decomposition {t : K} {q : ℕ} (hstep : FiberInductiveStep t q)
    {f : InterpolationPolynomialRing K} (hf : f ∈ interpolationPiece t (2*q+1)) :
    ∃ a b r : InterpolationPolynomialRing K,
      a ∈ interpolationPiece t (q+1) ∧ b ∈ interpolationPiece t (q+1) ∧
        r ∈ genericFiberPiece t (2*q+1) (q+1) ∧
        f = (fiberDifferenceOne t : InterpolationPolynomialRing K) ^ q * a +
          (fiberDifferenceTwo t : InterpolationPolynomialRing K) ^ q * b + interpolationDelta ^ q * r := by
  have hidx : q+1+q = 2*q+1 := by omega
  have hf' : f ∈ genericFiberPiece t (2*q+1) (q+1+q) := by
    simpa only [hidx, genericFiberPiece_diag] using hf
  simpa only [Nat.sub_self, pow_zero, one_mul, genericFiberPiece_diag] using
    fiber_iterate_step hstep q le_rfl hf'

section Characteristic

variable {p : ℕ} [ExpChar K p]

instance fiberAlgebra_expChar (t : K) : ExpChar (interpolationAlgebra t) p :=
  (interpolationAlgebra t).val.toRingHom.expChar Subtype.val_injective p

private theorem fiber_pow_mem {t : K} {g : interpolationAlgebra t} {e : ℕ}
    (hg : g ∈ fiberIdeal t) : g ^ (p ^ e) ∈ frobeniusPower p e (fiberIdeal t) := by
  exact Ideal.mem_map_of_mem (iterateFrobenius _ p e) hg

/-- The degree `2q+1` piece lies in the Frobenius power of the ideal of §1. -/
theorem fiber_piece_mem_frobeniusPower {t : K} {e : ℕ}
    (hstep : FiberInductiveStep t (p ^ e))
    (hlift : FiberQuotientsLift t (p^e+1) (3*(p^e+1)+1))
    (hdivide : FiberQuotientsDivide t (p^e+1) (p^e) (3*(p^e+1)+1))
    {f : interpolationAlgebra t}
    (hf : (f : InterpolationPolynomialRing K) ∈ interpolationPiece t (2*(p^e)+1)) :
    f ∈ frobeniusPower p e (fiberIdeal t) := by
  let q := p ^ e
  obtain ⟨a, b, r, ha, hb, hr, heq⟩ := fiber_iterate_decomposition hstep hf
  obtain ⟨H, hH, hReq⟩ := fiber_final_inclusion hlift hdivide hr
  let A : interpolationAlgebra t := ⟨a, mem_interpolationAlgebra_of_piece ha⟩
  let B : interpolationAlgebra t := ⟨b, mem_interpolationAlgebra_of_piece hb⟩
  let H' (i : Fin 3) : interpolationAlgebra t := ⟨H i, mem_interpolationAlgebra_of_piece
    (by simpa only [genericFiberPiece_diag] using hH i)⟩
  have hF : f = fiberDifferenceOne t ^ q * A + fiberDifferenceTwo t ^ q * B +
      ∑ i, fiberSmallGenerator t i ^ q * H' i := by
    let fval := (interpolationAlgebra t).val
    apply (show Function.Injective fval from Subtype.val_injective)
    simp only [map_add, map_mul, map_pow, map_sum]
    change (f : InterpolationPolynomialRing K) =
      (fiberDifferenceOne t : InterpolationPolynomialRing K) ^ q * a +
      (fiberDifferenceTwo t : InterpolationPolynomialRing K) ^ q * b +
        ∑ i, fiberSmallPolynomial i ^ q * H i
    rw [heq, hReq, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [fiberSmallPolynomial, mul_pow, mul_assoc, mul_left_comm, q]
  rw [hF]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.sum_mem _ fun i _ ↦ ?_)
  · exact Ideal.mul_mem_right _ _ (fiber_pow_mem (fiberDifferenceOne_mem_ideal t))
  · exact Ideal.mul_mem_right _ _ (fiber_pow_mem (fiberDifferenceTwo_mem_ideal t))
  · exact Ideal.mul_mem_right _ _ (fiber_pow_mem (fiberSmallGenerator_mem_ideal t i))

theorem fiber_power_mem_piece {t : K} {g : InterpolationPolynomialRing K}
    (hg : g ∈ interpolationPiece t 1) (q : ℕ) : g ^ q ∈ interpolationPiece t q := by
  rw [mem_interpolationPiece] at hg ⊢
  refine ⟨hg.1.pow q, fun i ↦ ?_⟩
  exact Ideal.pow_mem_pow (by simpa only [pow_one] using hg.2 i) q

/-- The witness membership `δ X^(2q) ∈ I^[q] C` in §6. It suffices to put
`a X^(2q)` in the degree `2q+1` piece and multiply by `b c`. -/
theorem fiber_witness_mem_frobeniusPower {t : K} {e : ℕ}
    (hstep : FiberInductiveStep t (p ^ e))
    (hlift : FiberQuotientsLift t (p^e+1) (3*(p^e+1)+1))
    (hdivide : FiberQuotientsDivide t (p^e+1) (p^e) (3*(p^e+1)+1)) :
    fiberDistinguishedWitness t * fiberLargeGenerator t 0 ^ (2*(p^e)) ∈
      frobeniusPower p e (fiberIdeal t) := by
  let q := p ^ e
  have hpiece : (fiberSmallGenerator t 0 * fiberLargeGenerator t 0 ^ (2*q) : interpolationAlgebra t).val ∈
      interpolationPiece t (2*q+1) := by
    have h := interpolationPiece_mul (fiberSmallPolynomial_mem_piece t 0)
      (fiber_power_mem_piece (fiberLargePolynomial_mem_piece t 0) (2*q))
    simpa only [Nat.add_comm, Subalgebra.coe_mul, Subalgebra.coe_pow,
      fiberSmallGenerator, fiberLargeGenerator] using h
  have hm := fiber_piece_mem_frobeniusPower hstep hlift hdivide hpiece
  rw [fiberDistinguishedWitness_eq]
  convert (frobeniusPower p e (fiberIdeal t)).mul_mem_left
    (fiberSmallGenerator t 1 * fiberSmallGenerator t 2) hm using 1
  ring

end Characteristic

end FRegularity
