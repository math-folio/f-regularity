module

public import FRegularity.GenericFiber.FGenericFiberGenerators

/-!
# Degree-eight relations on the coordinate boundary
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial
open scoped BigOperators

universe u

variable {A : Type u} [CommRing A]

private def axis (i j : Fin 3) : A := if j = i then 1 else 0

private def edge (i j : Fin 3) : A := if j = i then 0 else 1

private theorem eval_axis_delta (i : Fin 3) :
    eval (axis (A := A) i) interpolationDelta = 0 := by
  fin_cases i <;> norm_num [axis, interpolationDelta, Fin.prod_univ_three]

private theorem eval_edge_delta (i : Fin 3) :
    eval (edge (A := A) i) interpolationDelta = 0 := by
  fin_cases i <;> norm_num [edge, interpolationDelta, Fin.prod_univ_three]

private theorem eval_axis_large (t : A) (i j : Fin 3) :
    eval (axis i) (fiberLargePolynomial t j) = if j = i then -t else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [axis, fiberLargePolynomial, Fin.add_def]

private theorem eval_edge_large (t : A) (i j : Fin 3) :
    eval (edge i) (fiberLargePolynomial t j) =
      if j = i then 0 else if j = i + 1 then t ^ 2 - t else 1 - t := by
  fin_cases i <;> fin_cases j <;> norm_num [edge, fiberLargePolynomial, Fin.add_def] <;> ring

private theorem eval_zero_of_delta_dvd {p : InterpolationPolynomialRing A} {point : Fin 3 → A}
    (hΔ : eval point interpolationDelta = 0) :
    interpolationDelta ∣ p → eval point p = 0 :=
  fun ⟨q, hq⟩ ↦ by simp [hq, hΔ]

/-- The six products of the large generators are independent modulo the coordinate boundary
if the parameter is distinct from zero and one. -/
theorem fiber_quadratic_coefficients_eq_zero [IsDomain A] (t : A)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (a b c d e f : A)
    (h : interpolationDelta ∣
      C a * fiberLargePolynomial t 0 ^ 2 + C b * fiberLargePolynomial t 1 ^ 2 +
      C c * fiberLargePolynomial t 2 ^ 2 +
      C d * (fiberLargePolynomial t 0 * fiberLargePolynomial t 1) +
      C e * (fiberLargePolynomial t 1 * fiberLargePolynomial t 2) +
      C f * (fiberLargePolynomial t 2 * fiberLargePolynomial t 0)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have haxis (i : Fin 3) := eval_zero_of_delta_dvd (eval_axis_delta i) h
  have ha : a = 0 := by simpa [eval_axis_large, ht] using haxis 0
  have hb : b = 0 := by simpa [eval_axis_large, ht] using haxis 1
  have hc : c = 0 := by simpa [eval_axis_large, ht] using haxis 2
  have hedge (i : Fin 3) := eval_zero_of_delta_dvd (eval_edge_delta i) h
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  have htt : t ^ 2 - t ≠ 0 := by
    simpa only [mul_sub, mul_one, pow_two] using mul_ne_zero ht (sub_ne_zero.mpr ht1)
  have hd : d = 0 := by
    simpa [eval_edge_large, ha, hb, hc, h1t, htt, Fin.add_def] using hedge 2
  have he : e = 0 := by
    simpa [eval_edge_large, ha, hb, hc, h1t, htt, Fin.add_def] using hedge 0
  have hf : f = 0 := by
    simpa [eval_edge_large, ha, hb, hc, h1t, htt, Fin.add_def] using hedge 1
  exact ⟨ha, hb, hc, hd, he, hf⟩

end FRegularity
