module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum

/-!
# Converting integral error bounds into the two square-root rates

The sequences take real values, but liminf is taken in the extended
reals so divergence to positive infinity is not given a spurious
finite value. In the local cohomology rate q^(3/2) is written q * √q.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperPrecision
open Filter
open scoped Topology

private theorem lower_of_error {u v : ℕ → ℝ} {L : ℝ}
    (hv : Tendsto v atTop (𝓝 0)) (hu : ∀ᶠ e in atTop, L ≤ u e + v e) :
    (L : EReal) ≤ liminf (fun e => (u e : EReal)) atTop := by
  rw [le_liminf_iff]
  intro y hy
  obtain ⟨x,hyx,hx⟩ := EReal.exists_between_coe_real hy
  have hx' := EReal.coe_lt_coe_iff.mp hx
  filter_upwards [hu, hv.eventually (gt_mem_nhds (sub_pos.mpr hx'))] with e he hsmall
  have hxu : x < u e := by
    by_contra! h
    exact (lt_of_le_of_lt (he.trans (add_le_add h le_rfl))
      (lt_sub_iff_add_lt'.mp hsmall)).false
  exact hyx.trans (EReal.coe_lt_coe hxu)

private theorem root_bound {q d a f C : ℝ} (hq : 0 < q) (hd : 0 < d)
    (ha : 0 < a) (hf : 0 ≤ f) (hC : 0 ≤ C)
    (h : 2 * q * d^2 ≤ 27 * (a*f + C*d)^2) :
    Real.sqrt (2/27) / a ≤ f / (d * Real.sqrt q) + (C/a) / Real.sqrt q := by
  have hs := Real.sqrt_pos.mpr hq
  have hbase : Real.sqrt (2/27) ≤ (a*f + C*d)/(d * Real.sqrt q) := by
    rw [Real.sqrt_le_left (div_nonneg (add_nonneg (mul_nonneg ha.le hf)
      (mul_nonneg hC hd.le)) (mul_pos hd hs).le), div_pow,
      div_le_div_iff₀ (by norm_num : (0:ℝ) < 27) (pow_pos (mul_pos hd hs) 2),
      mul_pow, Real.sq_sqrt hq.le, mul_comm _ (27:ℝ), mul_comm (d^2), ← mul_assoc]
    exact h
  have hc : C / Real.sqrt q = C*d/(d*Real.sqrt q) := by
    rw [mul_comm d (Real.sqrt q), mul_div_mul_right _ _ hd.ne']
  rw [div_le_iff₀ ha, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_mul_cancel₀ _ ha.ne', hc, ← add_div, mul_comm f a]
  exact hbase

variable {p : ℕ} [Fact p.Prime]

theorem liminf_of_integer_bound (f d : ℕ → ℕ) (hd : ∀ e, 0 < d e)
    {a C : ℕ} (ha : 0 < a)
    (h : ∀ᶠ e in atTop, 2 * p^e * (d e)^2 ≤ 27 * (a * f e + C * d e)^2) :
    ((Real.sqrt (2/27) / (a : ℝ) : ℝ) : EReal) ≤ liminf
      (fun e => (((f e : ℝ) / ((d e : ℝ) * Real.sqrt ((p : ℝ)^e))) : EReal)) atTop := by
  have hp : p.Prime := Fact.out
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq : Tendsto (fun e : ℕ => p^e) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun e => ?_) tendsto_id
    exact (Nat.lt_two_pow_self (n := e)).le.trans (Nat.pow_le_pow_left hp.two_le e)
  have hcast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun e : ℕ => Real.sqrt ((p : ℝ)^e)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (Real.tendsto_sqrt_atTop.comp (hcast.comp hq))
  refine lower_of_error (hroot.const_div_atTop ((C : ℝ) / a)) ?_
  filter_upwards [h] with e he
  exact root_bound (pow_pos hp' e) (Nat.cast_pos.mpr (hd e))
    (Nat.cast_pos.mpr ha) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast he)

theorem liminf_lc_of_cubic {f : ℕ → ℕ}
    (h : ∃ E : ℕ, ∀ e ≥ E, 2 * (p^e)^3 ≤ 27 * (f e + 4*p^e)^2) :
    ((Real.sqrt (2/27) : ℝ) : EReal) ≤ liminf
      (fun e => (((f e : ℝ) / ((p : ℝ)^e * Real.sqrt ((p : ℝ)^e))) : EReal)) atTop := by
  have hg : ∀ᶠ e in atTop, 2 * p^e * (p^e)^2 ≤ 27 * (1*f e + 4*p^e)^2 := by
    filter_upwards [eventually_atTop.2 h] with e he
    rw [one_mul, mul_assoc, ← pow_succ']
    exact he
  simpa only [Nat.cast_pow, Nat.cast_one, div_one] using
    (liminf_of_integer_bound (p := p) f (fun e => p^e)
      (fun e => pow_pos (Fact.out : p.Prime).pos e) (by decide : 0 < 1) hg)

theorem liminf_kernel_of_linear {f : ℕ → ℕ} {a C : ℕ} (ha : 0 < a)
    (h : ∃ E : ℕ, ∀ e ≥ E, 2 * p^e ≤ 27 * (a*f e + C)^2) :
    ((Real.sqrt (2/27) / (a : ℝ) : ℝ) : EReal) ≤ liminf
      (fun e => (((f e : ℝ) / Real.sqrt ((p : ℝ)^e)) : EReal)) atTop := by
  have hg : ∀ᶠ e in atTop, 2 * p^e * 1^2 ≤ 27 * (a*f e + C*1)^2 := by
    simpa only [one_pow, mul_one] using (eventually_atTop.2 h)
  simpa only [Nat.cast_one, one_mul] using
    (liminf_of_integer_bound (p := p) f (fun _ => 1)
      (fun _ => Nat.zero_lt_one) ha hg)

/-- Both constants in the stabilization bound at once.
The application takes f(e) = 1 + stableOffset(e) and P = (y₁ = t). -/
theorem liminf_kernel_constants {f : ℕ → ℕ} {c : ℕ} (hc : 0 < c) {P : Prop}
    (h : ∃ C E : ℕ, ∀ e ≥ E, 2 * p^e ≤ 27 * (4*c*f e + C)^2 ∧
      (P → 2 * p^e ≤ 27 * (f e + C)^2)) :
    let r := liminf (fun e => (((f e : ℝ) / Real.sqrt ((p : ℝ)^e)) : EReal)) atTop
    ((Real.sqrt (2/27) / (4*(c : ℝ)) : ℝ) : EReal) ≤ r ∧
      (P → ((Real.sqrt (2/27) : ℝ) : EReal) ≤ r) := by
  obtain ⟨C,E,hh⟩ := h
  constructor
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (liminf_kernel_of_linear (p := p) (f := f) (C := C) (a := 4*c)
        (Nat.mul_pos (by decide) hc) ⟨E, fun e he => (hh e he).1⟩)
  · intro hp
    have h' : ∀ e ≥ E, 2 * p^e ≤ 27 * (1*f e + C)^2 := by
      intro e he
      rw [one_mul]
      exact (hh e he).2 hp
    simpa only [Nat.cast_one, div_one] using
      (liminf_kernel_of_linear (p := p) (f := f) (C := C) (a := 1)
        (by decide) ⟨E,h'⟩)

end FRegularity.PaperPrecision

#print axioms FRegularity.PaperPrecision.liminf_of_integer_bound
#print axioms FRegularity.PaperPrecision.liminf_lc_of_cubic
#print axioms FRegularity.PaperPrecision.liminf_kernel_of_linear
#print axioms FRegularity.PaperPrecision.liminf_kernel_constants
