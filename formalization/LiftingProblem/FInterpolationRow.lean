module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Ring

/-!
# Divisibility of a homogeneous interpolation row

The binomial expansion in `Y - t Z` keeps the total degree in `Y` and `Z`
throughout. The coefficient at each order constrained by the row equations
vanishes after multiplying by the common power of the parameter.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace FRegularity

universe u v w

variable {A : Type u} {S : Type v} [CommRing A] [CommRing S] [Algebra A S]

private theorem interpolation_row_term_expansion (t c : A) (Y Z : S)
    {a b d w : ℕ} (hd : a + b = d) :
    algebraMap A S (t ^ w * c) * Y ^ a * Z ^ b =
      ∑ h ∈ Finset.range (d + 1),
        algebraMap A S ((a.choose h : A) * t ^ (w + (a - h)) * c) *
          (Y - algebraMap A S t * Z) ^ h * Z ^ (d - h) := by
  let V := Y - algebraMap A S t * Z
  have hY : Y = V + algebraMap A S t * Z := by simp [V]
  calc
    _ = ∑ h ∈ Finset.range (a + 1),
        algebraMap A S ((a.choose h : A) * t ^ (w + (a - h)) * c) * V ^ h * Z ^ (d - h) := by
      rw [hY, add_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hle : h ≤ a := by
        have := Finset.mem_range.mp hh
        omega
      have hZ : Z ^ (a - h) * Z ^ b = Z ^ (d - h) := by
        rw [← pow_add, show a - h + b = d - h by omega]
      rw [← hZ]
      simp only [map_mul, map_pow, map_natCast, mul_pow, pow_add]
      ring
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro h _ hh
      have hlt : a < h := by
        rw [Finset.mem_range] at hh
        omega
      simp [Nat.choose_eq_zero_of_lt hlt]

/-- The homogeneous row equations (5) imply divisibility by the `(k+1)`st power
of `Y - tZ`. The relation `w_i + a_i = C + e_i` encodes the nonnegative
coefficient exponent `e_i` in each row equation. -/
theorem interpolation_row_dvd_of_coeff_zero {ι : Type w} [Fintype ι]
    (t : A) (Y Z : S) (D k C : ℕ) (a b w e : ι → ℕ) (coeff : ι → A)
    (hdegree : ∀ i, a i + b i = D) (hshift : k ≤ C)
    (hw : ∀ i, w i + a i = C + e i)
    (hzero : ∀ h ≤ k, ∑ i, ((a i).choose h : A) * t ^ e i * coeff i = 0) :
    (Y - algebraMap A S t * Z) ^ (k + 1) ∣
      ∑ i, algebraMap A S (t ^ w i * coeff i) * Y ^ a i * Z ^ b i := by
  let V := Y - algebraMap A S t * Z
  let c (h : ℕ) := ∑ i, ((a i).choose h : A) * t ^ (w i + (a i - h)) * coeff i
  have hexpand : ∑ i, algebraMap A S (t ^ w i * coeff i) * Y ^ a i * Z ^ b i =
      ∑ h ∈ Finset.range (D + 1), algebraMap A S (c h) * V ^ h * Z ^ (D - h) := by
    calc
      _ = ∑ i, ∑ h ∈ Finset.range (D + 1),
          algebraMap A S (((a i).choose h : A) * t ^ (w i + (a i - h)) * coeff i) *
            V ^ h * Z ^ (D - h) :=
        Finset.sum_congr rfl fun i _ =>
          interpolation_row_term_expansion t (coeff i) Y Z (hdegree i)
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [c, map_sum, Finset.sum_mul]
  rw [hexpand]
  apply Finset.dvd_sum
  intro h _
  by_cases hle : h ≤ k
  · have hc : c h = t ^ (C - h) * (∑ i, ((a i).choose h : A) * t ^ e i * coeff i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : h ≤ a i
      · have he : w i + (a i - h) = C - h + e i := by
          have := hw i
          omega
        rw [he, pow_add]
        ring
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
    simp [hc, hzero h hle]
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _

/-- Restoring the fixed power of the first coordinate gives the required
ordinary ideal power for a row of index `n`. -/
theorem interpolation_row_mem_ideal_of_dvd {J : Ideal S} {x D f : S} {U n : ℕ}
    (hx : x ∈ J) (hD : D ∈ J) (hn : 3 * n ≤ U) (hf : D ^ (3 * n + 1) ∣ f) :
    x ^ (U - 3 * n) * f ∈ J ^ (U + 1) := by
  obtain ⟨g, rfl⟩ := hf
  have hdegree : (U - 3 * n) + (3 * n + 1) = U + 1 := by omega
  rw [← hdegree, pow_add, ← mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) (Ideal.pow_mem_pow hD _))

end FRegularity
