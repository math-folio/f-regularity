module

public import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

/- Subtract one of the six exponent vectors of the special fiber. -/
set_option maxHeartbeats 1500000 in
theorem interpolation_subtract_six {x y z n : ℕ} (hd : x + y + z = 4 * (n+1))
    (h₁ : 3*x+y ≥ 3*(n+1)) (h₂ : 3*y+z ≥ 3*(n+1)) (h₃ : 3*z+x ≥ 3*(n+1)) :
    (1 ≤ x ∧ 3 ≤ z ∧ 3*z+x ≥ 3*n+10) ∨
    (1 ≤ y ∧ 3 ≤ x ∧ 3*x+y ≥ 3*n+10) ∨
    (1 ≤ z ∧ 3 ≤ y ∧ 3*y+z ≥ 3*n+10) ∨
    (2 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 3*x+y ≥ 3*n+7 ∧ 3*y+z ≥ 3*n+4 ∧ 3*z+x ≥ 3*n+5) ∨
    (1 ≤ x ∧ 2 ≤ y ∧ 1 ≤ z ∧ 3*x+y ≥ 3*n+5 ∧ 3*y+z ≥ 3*n+7 ∧ 3*z+x ≥ 3*n+4) ∨
    (1 ≤ x ∧ 1 ≤ y ∧ 2 ≤ z ∧ 3*x+y ≥ 3*n+4 ∧ 3*y+z ≥ 3*n+5 ∧ 3*z+x ≥ 3*n+7) :=
  if hn : n ≤ 1 then
    have hy : y ≤ 8 := by omega
    by interval_cases n <;> interval_cases y <;> omega
  else by omega

end FRegularity
