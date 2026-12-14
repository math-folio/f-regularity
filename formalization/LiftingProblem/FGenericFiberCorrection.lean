module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Alternating corrections to the three coefficients in §6
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

open scoped BigOperators

variable {S : Type u} [CommRing S]

/-- The action of the alternating matrix with upper entries `(a,b,c)` on `x`. -/
@[expose] def fiberCorrection (x m : Fin 3 → S) : Fin 3 → S :=
  ![m 0 * x 1 + m 1 * x 2, -m 0 * x 0 + m 2 * x 2, -m 1 * x 0 - m 2 * x 1]

/-- A correction changes none of the linear combination, in any characteristic. -/
theorem fiberCorrection_zero (x m : Fin 3 → S) :
    ∑ i, x i * fiberCorrection x m i = 0 := by
  simp [Fin.sum_univ_three, fiberCorrection]
  ring

theorem fiberCorrection_map {Q : Type v} [CommRing Q] (π : S →+* Q)
    (x m : Fin 3 → S) (i : Fin 3) :
    π (fiberCorrection x m i) = fiberCorrection (π ∘ x) (π ∘ m) i := by
  fin_cases i <;> simp [fiberCorrection, Function.comp_apply]

/-- The locally specified upper entries when coordinate `k` can be divided out. -/
@[expose] def fiberPivotEntries (k : Fin 3) (r : Fin 3 → S) : Fin 3 → S :=
  ![(if k = 1 then r 0 else 0) - (if k = 0 then r 1 else 0),
    (if k = 2 then r 0 else 0) - (if k = 0 then r 2 else 0),
    (if k = 2 then r 1 else 0) - (if k = 1 then r 2 else 0)]

theorem fiberPivotEntries_map {Q : Type v} [CommRing Q] (π : S →+* Q)
    (k : Fin 3) (r : Fin 3 → S) (i : Fin 3) :
    π (fiberPivotEntries k r i) = fiberPivotEntries k (π ∘ r) i := by
  fin_cases k <;> fin_cases i <;> simp [fiberPivotEntries, Function.comp_apply]

/-- Action of the locally specified matrix. -/
theorem fiberCorrection_pivot (x r : Fin 3 → S) (k i : Fin 3) :
    fiberCorrection x (fiberPivotEntries k r) i =
      x k * r i - if i = k then ∑ j, x j * r j else 0 := by
  fin_cases k <;> fin_cases i <;>
    simp [fiberCorrection, fiberPivotEntries, Fin.sum_univ_three] <;> ring

/-- A relation is alternating when one coordinate divides the coefficients
and its multiplication is injective on the resulting error term. -/
theorem fiberCorrection_of_relation (x h r : Fin 3 → S) (k : Fin 3)
    (hsum : ∑ i, x i * h i = 0)
    (hdiv : ∀ i, x k * r i = h i)
    (hcancel : x k * (∑ i, x i * r i) = 0 → ∑ i, x i * r i = 0) :
    ∀ i, fiberCorrection x (fiberPivotEntries k r) i = h i := by
  have hz : ∑ i, x i * r i = 0 := by
    apply hcancel
    simpa only [Finset.mul_sum, mul_left_comm (x k), hdiv] using hsum
  intro i
  simp [fiberCorrection_pivot, hz, hdiv]

/-- Changing the coefficients by the action of an alternating matrix
preserves the element they represent. -/
theorem fiberCorrection_sub (x h m : Fin 3 → S) :
    ∑ i, x i * (h i - fiberCorrection x m i) = ∑ i, x i * h i := by
  simp only [mul_sub, Finset.sum_sub_distrib, fiberCorrection_zero, sub_zero]

end FRegularity
