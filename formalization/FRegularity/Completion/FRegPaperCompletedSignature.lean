module

public import FRegularity.Completion.FRegPaperCompletedFreeRank
public import FRegularity.TestIdeals.FRegPaperTestRankExact
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Exact splitting ranks and vanishing normalized splitting limit

Surjections onto finite free modules split. For the completed vertex
the maximum is attained and equals p^e in each positive exponent.
The resulting dimension-four normalized sequence tends to zero.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open PaperTests Filter
open scoped Topology

/-- Free rank encoded as the supremum of attainable finite free quotient ranks.
The theorems below include attainment and an upper bound, not just an sSup identity. -/
def splittingNumber (p e : ℕ) (R : Type*) [CommRing R] [ExpChar R p] : ℕ :=
  sSup {a : ℕ | HasFrobeniusQuotient p e R a}

theorem completedVertex_quotient_exact (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    HasFrobeniusQuotient p e (InterpolationVertexCompletion p) (p^e) ∧
      ∀ a : ℕ, HasFrobeniusQuotient p e (InterpolationVertexCompletion p) a → a ≤ p^e := by
  let R := InterpolationClosedRing p
  let : IsNoetherianRing R := isNoetherianRing_interpolationVertexRing p
  have ht (a : ℕ) : HasFrobeniusQuotient p e (InterpolationVertexCompletion p) a ↔
      HasFrobeniusQuotient p e R a :=
    quotient_iff (R := R) (finite_frobenius_interpolationVertexRing p) e a
  obtain ⟨hl,hu⟩ := closedRing_frobeniusQuotient_exact p e he
  exact ⟨(ht _).mpr hl, fun a ha => hu a ((ht _).mp ha)⟩

theorem completedVertex_splittingNumber (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    splittingNumber p e (InterpolationVertexCompletion p) = p^e := by
  obtain ⟨hl,hu⟩ := completedVertex_quotient_exact p e he
  apply IsGreatest.csSup_eq
  exact ⟨hl,fun {a} ha => hu a ha⟩

theorem closedVertex_splittingNumber (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    splittingNumber p e (InterpolationClosedRing p) = p^e := by
  obtain ⟨hl,hu⟩ := closedRing_frobeniusQuotient_exact p e he
  apply IsGreatest.csSup_eq
  exact ⟨hl,fun {a} ha => hu a ha⟩

section Limit

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] [Archimedean K]

theorem splitting_limit {p : ℕ} [Fact p.Prime] {a : ℕ → ℕ}
    (ha : ∀ e : ℕ, 0 < e → a e = p^e) :
    Tendsto (fun e => (a e : K) / ((p : K)^e)^4) atTop (𝓝 0) := by
  have hp : p.Prime := Fact.out
  have hg : Tendsto (fun e : ℕ => (p^e)^3) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun e => ?_) tendsto_id
    exact (Nat.lt_two_pow_self (n := e)).le.trans
      ((Nat.pow_le_pow_left hp.two_le e).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  have hinv : Tendsto (fun e : ℕ => (↑((p^e)^3) : K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg)
  apply hinv.congr'
  filter_upwards [eventually_gt_atTop 0] with e he
  have he' : (p : K)^e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [ha e he, Nat.cast_pow, Nat.cast_pow,
    eq_div_iff (pow_ne_zero 4 he'), show 4 = (3:ℕ) + 1 by rfl, pow_succ _ 3,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ he'), one_mul]

/-- The signature limit of the completed vertex, in particular for K = ℝ. -/
theorem completedVertex_signature_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (fun e => (splittingNumber p e (InterpolationVertexCompletion p) : K) /
      ((p : K)^e)^4) atTop (𝓝 0) :=
  splitting_limit K (fun e he => completedVertex_splittingNumber p e he)

theorem closedVertex_signature_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (fun e => (splittingNumber p e (InterpolationClosedRing p) : K) /
      ((p : K)^e)^4) atTop (𝓝 0) :=
  splitting_limit K (fun e he => closedVertex_splittingNumber p e he)

end Limit

theorem completedVertex_real_signature (p : ℕ) [Fact p.Prime] :
    Tendsto (fun e => (splittingNumber p e (InterpolationVertexCompletion p) : ℝ) /
      ((p : ℝ)^e)^4) atTop (𝓝 0) :=
  completedVertex_signature_zero ℝ p

theorem closedVertex_real_signature (p : ℕ) [Fact p.Prime] :
    Tendsto (fun e => (splittingNumber p e (InterpolationClosedRing p) : ℝ) /
      ((p : ℝ)^e)^4) atTop (𝓝 0) :=
  closedVertex_signature_zero ℝ p
section Numeric

open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {a u v : ℕ → ℕ} {m : ℕ}

/-- The uniform gap eventually dominates the free rank times **any**
fixed integer. This comparison is before dividing by q^4. -/
theorem rank_eventually_lt (ha : ∀ e : ℕ, 0 < e → a e = p^e)
    (hg : ∀ n : ℕ, (p^n)^4 + v (n+m) ≤ u (n+m)) (D : ℕ) :
    ∀ᶠ e in atTop, a e * D + v e < u e := by
  have hp : p.Prime := Fact.out
  filter_upwards [eventually_gt_atTop (p^m*D + m)] with e he
  let n := e - m
  have heq : n + m = e := by dsimp [n]; omega
  have hn : p^m*D < n := by dsimp [n]; omega
  have hb : n ≤ (p^n)^3 :=
    (Nat.lt_two_pow_self (n := n)).le.trans
      ((Nat.pow_le_pow_left hp.two_le n).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  rw [ha e (by omega), ← heq]
  apply lt_of_lt_of_le _ (hg n)
  apply Nat.add_lt_add_right
  rw [pow_add, mul_assoc, show 4 = (3:ℕ)+1 by rfl, pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (hn.trans_le hb) (pow_pos hp.pos _)

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem rank_eventually_lt_ratio (ha : ∀ e : ℕ, 0 < e → a e = p^e)
    (hg : ∀ n : ℕ, (p^n)^4 + v (n+m) ≤ u (n+m)) {D : ℕ} (hD : 0 < D) :
    ∀ᶠ e in atTop, (a e : K) < ((u e : K) - v e) / D := by
  filter_upwards [rank_eventually_lt ha hg D] with e he
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hD), lt_sub_iff_add_lt]
  exact_mod_cast he

/-- Positive lower bound for the normalized gap at every exponent ≥ m. -/
theorem tail_lower_bound (hg : ∀ n : ℕ, (p^n)^4 + v (n+m) ≤ u (n+m)) :
    ∀ e ≥ m, (1 : K) / ((p : K)^m)^4 ≤
      (u e : K) / ((p : K)^e)^4 - (v e : K) / ((p : K)^e)^4 := by
  intro e he
  let n := e - m
  have heq : n + m = e := Nat.sub_add_cancel he
  have hp : (0 : K) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn : 0 < ((p : K)^n)^4 := pow_pos (pow_pos hp _) _
  have hm : 0 < ((p : K)^m)^4 := pow_pos (pow_pos hp _) _
  rw [← heq, ← sub_div, pow_add, mul_pow]
  calc
    _ = ((p : K)^n)^4 / (((p : K)^n)^4 * ((p : K)^m)^4) := by
      rw [div_eq_div_iff hm.ne' (mul_pos hn hm).ne', one_mul]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (mul_pos hn hm).le
      rw [le_sub_iff_add_le]
      exact_mod_cast hg n

end Numeric

end FRegularity.PaperFree
