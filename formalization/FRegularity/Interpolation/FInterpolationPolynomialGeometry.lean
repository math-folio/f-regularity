module

public import FRegularity.Interpolation.FInterpolationMatrixSystem
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-!
# The geometry of the interpolation sum

The extra source `none` is the origin, of weight zero and coefficient one.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open scoped BigOperators

/-- The origin and the selected columns of the interpolation system. -/
abbrev InterpolationSource (H : ℕ) := Option (InterpolationSystemIndex H)

/-- The coordinates of a summand of the interpolation polynomial. -/
@[expose] def interpolationSourcePoint {H : ℕ} : InterpolationSource H → Fin 3 → ℤ
  | none => fun _ ↦ 0
  | some a => interpolationPoint a

/-- The exponent of the parameter in a summand of the interpolation polynomial. -/
@[expose] def interpolationSourceWeight {H : ℕ} : InterpolationSource H → ℤ
  | none => 0
  | some a => interpolationSelectedWeight a

/-- An interpolation coefficient, with the origin normalized to one. -/
@[expose] def interpolationSourceCoefficient {A : Type u} [One A] {H : ℕ}
    (b : InterpolationSystemIndex H → A) : InterpolationSource H → A
  | none => 1
  | some a => b a

/-- The exponent of a cubed variable when the corresponding lattice coordinate is `i`. -/
@[expose] def interpolationPower (H : ℕ) (i : ℤ) : ℕ :=
  ((triangular H : ℤ) + i).toNat

theorem interpolationSourcePoint_lower {H : ℕ} (hH : 3 ≤ H)
    (a : InterpolationSource H) (d : Fin 3) :
    -(triangular H : ℤ) ≤ interpolationSourcePoint a d := by
  cases a with
  | none => exact neg_nonpos.mpr (Int.natCast_nonneg _)
  | some a => exact interpolationPoint_lower hH a d

theorem interpolationSourceWeight_nonneg {H : ℕ} (a : InterpolationSource H) :
    0 ≤ interpolationSourceWeight a := by
  cases a with
  | none => exact le_rfl
  | some a => exact (interpolationSelectedWeight_pos a).le

private theorem direction_cycle : ∀ d : Fin 3, d + 1 + 1 + 1 = d := by decide

private theorem direction_cases : ∀ d e : Fin 3, d = e ∨ d = e + 1 ∨ d = e + 1 + 1 :=
  by decide

theorem interpolationPoint_cyclic_sum {H : ℕ} (a : InterpolationSystemIndex H) (d : Fin 3) :
    interpolationPoint a d + interpolationPoint a (d + 1) +
      interpolationPoint a (d + 1 + 1) = 0 := by
  rcases direction_cases d a.1.1 with h | h | h
  · rw [h, interpolationPoint_own, interpolationPoint_next, interpolationPoint_last]
    omega
  · rw [h, direction_cycle, interpolationPoint_next, interpolationPoint_last, interpolationPoint_own]
    omega
  · rw [h, direction_cycle, interpolationPoint_last, interpolationPoint_own, interpolationPoint_next]
    omega

theorem interpolationSourcePoint_cyclic_sum {H : ℕ} (a : InterpolationSource H) (d : Fin 3) :
    interpolationSourcePoint a d + interpolationSourcePoint a (d + 1) +
      interpolationSourcePoint a (d + 1 + 1) = 0 := by
  cases a with
  | none => exact Int.zero_add _
  | some a => exact interpolationPoint_cyclic_sum a d

theorem interpolationSourcePoint_tail {H m : ℕ} (hH : 3 ≤ H)
    (a : InterpolationSource H) (d : Fin 3) (hm : triangular (H - 1) < m)
    (hd : interpolationSourcePoint a d = -(m : ℤ)) :
    (interpolationCutoff H : ℤ) ≤ interpolationSourceWeight a := by
  cases a with
  | none =>
      change (0 : ℤ) = -(m : ℤ) at hd
      omega
  | some a =>
      change interpolationPoint a d = -(m : ℤ) at hd
      change (interpolationCutoff H : ℤ) ≤ interpolationSelectedWeight a
      have ha := Nat.lt_succ_iff.mp a.1.2.isLt
      have hne : d ≠ a.1.1 := by
        intro h
        rw [h, interpolationPoint_own] at hd
        omega
      rcases direction_cases d a.1.1 with h | h | h
      · exact False.elim (hne h)
      · rw [h, interpolationPoint_next] at hd
        have hlow := (interpolationSelectedJ_bounds a).1
        have h' : m ≤ a.1.2.val + interpolationRowLength a.1.2.val := by omega
        simpa only [interpolationSelectedWeight, hd] using
          interpolation_weight_truncated_y hH ha hm h'
      · rw [h, interpolationPoint_last] at hd
        have hhigh := (interpolationSelectedJ_bounds a).2
        have h' : m + interpolationRowLength a.1.2.val ≤ a.1.2.val := by omega
        have hj : interpolationSelectedJ a = (a.1.2.val : ℤ) + m := by omega
        simpa only [interpolationSelectedWeight, hj] using
          interpolation_weight_truncated_z hH ha hm h'

private theorem rowLength_zero : interpolationRowLength 0 = 1 :=
  interpolationRowLength_unique (by decide) (by decide) (by decide)

theorem interpolationD_zero : interpolationD 0 = 0 := by
  simp [interpolationD, interpolationG, rowLength_zero, Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]

/-- The normalized exponent of (t) for a point in a row of the system is a natural number. -/
theorem interpolationSource_equation_weight_nonneg {H : ℕ} (r : InterpolationRow H)
    (a : InterpolationSource H) (ha : interpolationSourcePoint a r.1 = -(r.2.val : ℤ)) :
    0 ≤ interpolationSourceWeight a + interpolationSourcePoint a (r.1 + 1) -
      interpolationD r.2.val := by
  cases a with
  | some a => exact interpolation_equation_weight_nonneg r a ha
  | none =>
      change (0 : ℤ) = -(r.2.val : ℤ) at ha
      change (0 : ℤ) ≤ 0 + 0 - interpolationD r.2.val
      have h : r.2.val = 0 := by omega
      simp [h, interpolationD_zero]

end FRegularity
