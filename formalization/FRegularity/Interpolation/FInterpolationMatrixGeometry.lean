module

public import FRegularity.Interpolation.FInterpolationWeights
public import Mathlib.Data.Fintype.Sigma

/-!
# The indices and lattice points of the interpolation system

The directions are cyclically ordered as `0, 1, 2`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

/-- A direction and a row index at most `T_(H-1)`. -/
abbrev InterpolationRow (H : ℕ) :=
  Fin 3 × Fin (triangular (H - 1) + 1)

/-- A row and an index within its block. -/
abbrev InterpolationSystemIndex (H : ℕ) :=
  Σ r : InterpolationRow H, Fin (3 * r.2.val + 1)

/-- The second coordinate of a selected point in the cyclic frame of its own row. -/
@[expose] def interpolationSelectedJ {H : ℕ} (a : InterpolationSystemIndex H) : ℤ :=
  -(a.1.2.val : ℤ) - interpolationRowLength a.1.2.val + a.2.val

/-- The lattice point selected by a column of the interpolation system. -/
@[expose] def interpolationPoint {H : ℕ} (a : InterpolationSystemIndex H) (d : Fin 3) : ℤ :=
  if d = a.1.1 then -(a.1.2.val : ℤ)
  else if d = a.1.1 + 1 then interpolationSelectedJ a
  else (a.1.2.val : ℤ) - interpolationSelectedJ a

/-- The weight assigned to a selected point. -/
@[expose] def interpolationSelectedWeight {H : ℕ} (a : InterpolationSystemIndex H) : ℤ :=
  interpolationWeight a.1.2.val (interpolationSelectedJ a)

private theorem direction_succ_ne : ∀ d : Fin 3, d + 1 ≠ d := by decide

private theorem direction_succ_succ_ne : ∀ d : Fin 3, d + 1 + 1 ≠ d := by decide

private theorem direction_other : ∀ d s : Fin 3, d ≠ s → d ≠ s + 1 → d + 1 = s := by decide

theorem interpolationPoint_own {H : ℕ} (a : InterpolationSystemIndex H) :
    interpolationPoint a a.1.1 = -(a.1.2.val : ℤ) := by simp [interpolationPoint]

theorem interpolationPoint_next {H : ℕ} (a : InterpolationSystemIndex H) :
    interpolationPoint a (a.1.1 + 1) = interpolationSelectedJ a := by
  simp [interpolationPoint, direction_succ_ne]

theorem interpolationPoint_last {H : ℕ} (a : InterpolationSystemIndex H) :
    interpolationPoint a (a.1.1 + 1 + 1) = (a.1.2.val : ℤ) - interpolationSelectedJ a := by
  simp [interpolationPoint, direction_succ_succ_ne, direction_succ_ne]

theorem interpolationSelectedJ_bounds {H : ℕ} (a : InterpolationSystemIndex H) :
    -(a.1.2.val : ℤ) - interpolationRowLength a.1.2.val ≤ interpolationSelectedJ a ∧
    interpolationSelectedJ a ≤ 2 * (a.1.2.val : ℤ) - interpolationRowLength a.1.2.val := by
  have hk := a.2.isLt
  simp only [interpolationSelectedJ]
  omega

theorem interpolationSelectedWeight_pos {H : ℕ} (a : InterpolationSystemIndex H) :
    0 < interpolationSelectedWeight a :=
  interpolation_weight_pos (interpolationSelectedJ_bounds a).2

/-- The exponent contributed to a row other than the one selecting the point
is nonnegative, and it is zero only for a strictly later row. -/
theorem interpolation_cross_row_compare {H m : ℕ} {a : InterpolationSystemIndex H} {d : Fin 3}
    (hd : d ≠ a.1.1) (ha : interpolationPoint a d = -(m : ℤ)) :
    0 ≤ interpolationSelectedWeight a + interpolationPoint a (d + 1) - interpolationD m ∧
    (interpolationSelectedWeight a + interpolationPoint a (d + 1) - interpolationD m = 0 →
      a.1.2.val < m) := by
  by_cases hd' : d = a.1.1 + 1
  · subst d
    rw [interpolationPoint_next] at ha
    have hlo := (interpolationSelectedJ_bounds a).1
    have hhi := (interpolationSelectedJ_bounds a).2
    have hk := interpolationRowLength_pos a.1.2.val
    have hm : m ≤ a.1.2.val + interpolationRowLength a.1.2.val := by omega
    have hnm : 0 < a.1.2.val ∨ 0 < m := by omega
    simpa [interpolationSelectedWeight, interpolationPoint_last, ha, sub_neg_eq_add] using
      interpolation_row_compare_y hm hnm
  · have hj : (a.1.2.val : ℤ) - interpolationSelectedJ a = -(m : ℤ) := by
      simpa only [interpolationPoint, ite_eq_right hd, ite_eq_right hd'] using ha
    rw [direction_other d a.1.1 hd hd', interpolationPoint_own]
    have hhi := (interpolationSelectedJ_bounds a).2
    have hm : m + interpolationRowLength a.1.2.val ≤ a.1.2.val := by omega
    have he : interpolationSelectedJ a = (a.1.2.val : ℤ) + m := by omega
    have hpos := interpolation_row_compare_z hm
    rw [interpolationSelectedWeight, he, ← sub_eq_add_neg]
    exact ⟨hpos.le, fun h ↦ (hpos.ne' h).elim⟩

theorem interpolationPoint_lower {H : ℕ} (hH : 3 ≤ H) (a : InterpolationSystemIndex H)
    (d : Fin 3) : -(triangular H : ℤ) ≤ interpolationPoint a d := by
  have hb := interpolationSelectedJ_bounds a
  obtain ⟨h₀, h₁, h₂⟩ := interpolation_coordinate_bounds hH
    (Nat.lt_succ_iff.mp a.1.2.isLt) hb.1 hb.2
  unfold interpolationPoint
  split
  · exact h₀
  · split
    · exact h₁
    · exact h₂

theorem interpolationPoint_ne_origin {H : ℕ} (a : InterpolationSystemIndex H) :
    interpolationPoint a ≠ fun _ ↦ 0 := by
  intro ha
  have h0 := (interpolationPoint_own a).symm.trans (congrFun ha a.1.1)
  have h1 := (interpolationPoint_next a).symm.trans (congrFun ha (a.1.1 + 1))
  have hhi := (interpolationSelectedJ_bounds a).2
  have hk := interpolationRowLength_pos a.1.2.val
  omega

/-- Distinct columns represent distinct lattice points. -/
theorem interpolationPoint_injective (H : ℕ) :
    Function.Injective (interpolationPoint (H := H)) := by
  intro a b hab
  by_cases hd : a.1.1 = b.1.1
  · have hn : a.1.2 = b.1.2 := by
      apply Fin.ext
      have h := congrFun hab a.1.1
      rw [interpolationPoint_own, hd, interpolationPoint_own] at h
      omega
    have hj : interpolationSelectedJ a = interpolationSelectedJ b := by
      have h := congrFun hab (a.1.1 + 1)
      rwa [interpolationPoint_next, hd, interpolationPoint_next] at h
    have hr : a.1 = b.1 := Prod.ext hd hn
    rcases a with ⟨r, i⟩
    rcases b with ⟨s, j⟩
    change r = s at hr
    subst s
    exact congrArg (Sigma.mk r) (Fin.ext (by simp only [interpolationSelectedJ] at hj; omega))
  · have h₁ := interpolation_cross_row_compare (a := a) (d := b.1.1) (Ne.symm hd)
      ((congrFun hab b.1.1).trans (interpolationPoint_own b))
    have h₂ := interpolation_cross_row_compare (a := b) (d := a.1.1) hd
      ((congrFun hab.symm a.1.1).trans (interpolationPoint_own a))
    have hj₁ := (congrFun hab (b.1.1 + 1)).trans (interpolationPoint_next b)
    have hj₂ := (congrFun hab.symm (a.1.1 + 1)).trans (interpolationPoint_next a)
    rw [hj₁, interpolationSelectedWeight, interpolationWeight] at h₁
    rw [hj₂, interpolationSelectedWeight, interpolationWeight] at h₂
    have hn₁ := h₁.2 (by have hp := h₁.1; have hq := h₂.1; omega)
    have hn₂ := h₂.2 (by have hp := h₁.1; have hq := h₂.1; omega)
    exact False.elim ((Nat.not_lt_of_ge hn₁.le) hn₂)

/-- Each power of `t` in a selected-point contribution to (5) has nonnegative exponent. -/
theorem interpolation_equation_weight_nonneg {H : ℕ} (r : InterpolationRow H)
    (a : InterpolationSystemIndex H) (ha : interpolationPoint a r.1 = -(r.2.val : ℤ)) :
    0 ≤ interpolationSelectedWeight a + interpolationPoint a (r.1 + 1) -
      interpolationD r.2.val := by
  by_cases hd : r.1 = a.1.1
  · rw [hd, interpolationPoint_own] at ha
    rw [hd, interpolationPoint_next]
    have hn : r.2.val = a.1.2.val := by omega
    rw [hn]
    simp [interpolationSelectedWeight, interpolationWeight]
  · exact (interpolation_cross_row_compare hd ha).1

end FRegularity
