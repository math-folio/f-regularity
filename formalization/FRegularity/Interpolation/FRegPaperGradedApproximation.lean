module

public import FRegularity.Localization.FRegPaperCutBounds
import all FRegularity.Localization.FRegPaperCutBounds

/-!
# The exact fixed-exponent graded approximation

The printed Proposition on normalized maps allows any feasible height.
Enlarging a feasible height to the maximal one preserves the cutoff and
lets us reuse the checked fixed-exponent trace construction without
changing the Frobenius exponent, precision, residue index, or target ring.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperPrecision

private theorem le_triangular (n : ℕ) : n ≤ triangular n := by
  induction n with
  | zero => simp
  | succ n ih => rw [triangular_succ]; omega

/-- A positive-precision feasible height is dominated by a maximal admissible
height, and the stronger cutoff inequality still holds there. -/
theorem exists_maximal_cut_of_feasible {ell q H M : ℕ} (hell : 0 < ell)
    (hq : 0 < q) (hM : 0 < M) (hfit : ell * (3 * triangular H + 4) ≤ q - 1)
    (hprec : M * q ≤ interpolationCutoff H) :
    ∃ K : ℕ, H ≤ K ∧ MaximalCut ell q K ∧ M * q ≤ interpolationCutoff K := by
  let P (K : ℕ) := ell * (3 * triangular K + 4) ≤ q - 1
  have hbound (K : ℕ) (hK : P K) : K ≤ q := by
    have hmul : 3 * triangular K + 4 ≤ ell * (3 * triangular K + 4) :=
      Nat.le_mul_of_pos_left _ hell
    have hK' := le_triangular K
    dsimp only [P] at hK
    omega
  have hH : 3 ≤ H := by
    by_contra! hn
    have hpos := Nat.mul_pos hM hq
    rw [interpolationCutoff, Nat.choose_eq_zero_of_lt hn, mul_zero] at hprec
    omega
  let K := Nat.findGreatest P q
  have hHK : H ≤ K := Nat.le_findGreatest (hbound H hfit) hfit
  refine ⟨K, hHK, ⟨hell, hH.trans hHK, Nat.findGreatest_spec (P := P) (hbound H hfit) hfit, ?_⟩, ?_⟩
  · exact fun K' hK' ↦ Nat.le_findGreatest (hbound K' hK') hK'
  · exact hprec.trans (Nat.mul_le_mul_left 3 (Nat.choose_le_choose 3 hHK))

/-- The manuscript's exact normalized map on B, not only its transport to
the vertex localization, for every admissible q, ℓ, H, M and j. -/
theorem graded_approximation_of_feasible_cut (p : ℕ) [Fact p.Prime]
    {ell H M e j : ℕ} (hell : 0 < ell) (hH : 0 < H) (hM : 0 < M)
    (hfit : ell * (3 * triangular H + 4) ≤ p ^ e - 1)
    (hprec : M * p ^ e ≤ interpolationCutoff H) (hj : j < p ^ e) :
    let t := interpolationCoefficientParameter p
    ∃ φ : interpolationAlgebra t →+ (interpolationAlgebra t ⧸ interpolationAdicIdeal t M),
      IsFrobeniusInverseLinear p e φ ∧
      φ ((algebraMap (InterpolationCoefficientRing p) (interpolationAlgebra t) t)^j *
        interpolationWitness t ^ ell) = 1 := by
  let t := interpolationCoefficientParameter p
  have ht := interpolationCoefficientParameter_mem_maximalIdeal p
  have ht0 := interpolationCoefficientParameter_ne_zero p
  have hg : InterpolationGluing t M := interpolationGluing ht M
  have hs : InterpolationSaturation t M :=
    interpolationSaturation (fun _ h ↦ (mul_eq_zero.mp h).resolve_left ht0) M
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨K, hHK, h, hk⟩ := exists_maximal_cut_of_feasible hell hq hM hfit hprec
  have _ := hH.trans_le hHK
  obtain ⟨trace, htrace⟩ := interpolationTrace_at_X p
  exact quotient_of_cut (Fact.out : p.Prime).one_lt ht trace htrace h hk hg hs j hj

end FRegularity.PaperPrecision

#print axioms FRegularity.PaperPrecision.exists_maximal_cut_of_feasible
#print axioms FRegularity.PaperPrecision.graded_approximation_of_feasible_cut
