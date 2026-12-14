module

public import FRegularity.GenericFiber.FGenericFiberCoordinates
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Tactic.LinearCombination


/-!
# Cancellation by a coordinate in the ideal powers
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

private theorem fiber_pair_eq_sup {S : Type u} [CommRing S] (x d : S) :
    (Ideal.span {x,d} : Ideal S) = Ideal.span {x} ⊔ Ideal.span {d} := by
  rw [← Ideal.span_union]
  rfl

/-- A member of `(x,d)^(m+1)` splits into a multiple of `d^(m+1)` and `x`
times a member of `(x,d)^m`. -/
theorem fiber_pair_power_succ {S : Type u} [CommRing S] (x d : S) (m : ℕ) :
    (Ideal.span {x,d} : Ideal S) ^ (m + 1) =
      Ideal.span {d ^ (m + 1)} ⊔ Ideal.span {x} * (Ideal.span {x,d} : Ideal S) ^ m := by
  let X : Ideal S := Ideal.span {x}
  let D : Ideal S := Ideal.span {d}
  let J : Ideal S := Ideal.span {x,d}
  change J ^ (m+1) = Ideal.span {d ^ (m+1)} ⊔ X * J ^ m
  have hJ : J = X ⊔ D := fiber_pair_eq_sup x d
  have hD : D ≤ J := hJ.symm ▸ le_sup_right
  suffices J ^ (m+1) = D ^ (m+1) ⊔ X * J ^ m by
    simpa [D, Ideal.span_singleton_pow] using this
  have hpow (a : ℕ) : D ^ a ≤ J ^ a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_mono ih hD
  induction m with
  | zero => simpa [sup_comm] using hJ
  | succ m ih =>
    have hle : D ^ (m+1) * X ≤ X * J ^ (m+1) := by
      rw [mul_comm]
      exact Ideal.mul_mono le_rfl (hpow _)
    calc
      J ^ (m+1+1) = (D ^ (m+1) ⊔ X * J ^ m) * J := by rw [pow_succ, ih]
      _ = D ^ (m+1) * (X ⊔ D) ⊔ X * (J ^ m * J) := by rw [Ideal.sup_mul, mul_assoc, ← hJ]
      _ = (D ^ (m+1) * X ⊔ D ^ (m+1+1)) ⊔ X * J ^ (m+1) := by
        rw [Ideal.mul_sup, ← pow_succ, ← pow_succ]
      _ = _ := le_antisymm
        (sup_le (sup_le (hle.trans le_sup_right) le_sup_left) le_sup_right)
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)

variable {K : Type u} [Field K]

/-- Dividing an element of `J_i^(m+1)` by its distinguished variable lowers
its required order by one. -/
theorem fiber_divide_own {t : K} {i : Fin 3} {m : ℕ} {f : InterpolationPolynomialRing K}
    (hf : MvPolynomial.X i * f ∈ interpolationIdeal t MvPolynomial.X i ^ (m+1)) :
    f ∈ interpolationIdeal t MvPolynomial.X i ^ m := by
  let J : Ideal (InterpolationPolynomialRing K) := interpolationIdeal t MvPolynomial.X i
  let D : InterpolationPolynomialRing K := interpolationDifference t MvPolynomial.X i
  let x : InterpolationPolynomialRing K := MvPolynomial.X i
  have hsplit : J ^ (m+1) = Ideal.span {D ^ (m+1)} ⊔ Ideal.span {x} * J ^ m :=
    fiber_pair_power_succ _ _ _
  change x * f ∈ J ^ (m+1) at hf
  rw [hsplit, Submodule.mem_sup] at hf
  obtain ⟨A, hA, B, hB, h⟩ := hf
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hA
  obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.mp hB
  have hd : fiberErase i D = D := fiberErase_difference t i
  have he := congrArg (fiberErase i) h
  have ha : fiberErase i a = 0 := by
    simp only [map_add, map_mul, map_pow, x, fiberErase_X_same, zero_mul, add_zero, hd] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (fiberDifference_ne_zero t i))
  obtain ⟨a', rfl⟩ := fiberErase_eq_zero_iff.mp ha
  have hcancel : D^(m+1) * a' + b = f := by
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero i)
    linear_combination h
  rw [← hcancel]
  apply (J ^ m).add_mem _ hb
  apply Ideal.mul_mem_right
  apply Ideal.pow_le_pow_right (Nat.le_succ m)
  exact Ideal.pow_mem_pow (Ideal.subset_span (by simp [D])) _

/-- A coordinate distinct from `x_i` is injective modulo `J_i^m`
if setting it to zero leaves a nonzero cubic `D_i`. -/
theorem fiber_coordinate_cancel {t : K} {i j : Fin 3} {m : ℕ} {f : InterpolationPolynomialRing K}
    (hj : j ≠ i)
    (hdj : fiberErase (K := K) j (interpolationDifference t MvPolynomial.X i) ≠ 0)
    (hf : MvPolynomial.X j * f ∈ interpolationIdeal t MvPolynomial.X i ^ m) :
    f ∈ interpolationIdeal t MvPolynomial.X i ^ m := by
  let J : Ideal (InterpolationPolynomialRing K) := interpolationIdeal t MvPolynomial.X i
  let D : InterpolationPolynomialRing K := interpolationDifference t MvPolynomial.X i
  let x : InterpolationPolynomialRing K := MvPolynomial.X i
  let z : InterpolationPolynomialRing K := MvPolynomial.X j
  change z * f ∈ J ^ m at hf
  change f ∈ J ^ m
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hsplit : J ^ (m+1) = Ideal.span {D ^ (m+1)} ⊔ Ideal.span {x} * J ^ m :=
      fiber_pair_power_succ _ _ _
    rw [hsplit, Submodule.mem_sup] at hf
    obtain ⟨A, hA, B, hB, h⟩ := hf
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hA
    obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.mp hB
    have hd : fiberErase i D = D := fiberErase_difference t i
    have hz : fiberErase i z = z := fiberErase_X_ne hj
    have he := congrArg (fiberErase i) h
    simp only [map_add, map_mul, map_pow, x, fiberErase_X_same, zero_mul, add_zero, hd, hz] at he
    have hzd : ¬ z ∣ D^(m+1) := by
      intro hdvd
      have hc := fiberErase_eq_zero_iff.mpr hdvd
      rw [map_pow] at hc
      exact (pow_ne_zero _ hdj) hc
    have hzda : z ∣ D^(m+1) * fiberErase i a := he.symm ▸ dvd_mul_right z _
    obtain ⟨c, hc⟩ := ((MvPolynomial.prime_X (R := K) (i := j)).dvd_mul.mp hzda).resolve_left hzd
    have hfc : fiberErase i f = D^(m+1) * c := by
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero j)
      rw [← he, hc, mul_left_comm]
    have hxc : x ∣ f - D^(m+1) * c := by
      apply fiberErase_eq_zero_iff.mp
      have hs := congrArg (fiberErase i) hfc
      simpa only [map_sub, map_mul, map_pow, hd, fiberErase_idem, sub_eq_zero] using hs
    obtain ⟨g, hg⟩ := hxc
    have hf' : f = D^(m+1)*c + x*g := by linear_combination hg
    have hD : D^(m+1)*c ∈ J^(m+1) := Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      |> fun hm ↦ hsplit.symm ▸ hm
    have hg' : z * g ∈ J ^ m := by
      apply fiber_divide_own
      have hF : z*f ∈ J^(m+1) := by
        rw [← h]
        rw [hsplit]
        exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_mul.mpr ⟨b, hb, rfl⟩))
      have hzz := Ideal.sub_mem _ hF (Ideal.mul_mem_left _ z hD)
      rw [hf'] at hzz
      convert hzz using 1
      ring
    rw [hf', hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_mul.mpr ⟨g, ih hg', rfl⟩))

/-- Multiplication by the last variable is injective modulo `J_i^m`. -/
theorem fiber_last_cancel {t : K} {i : Fin 3} {m : ℕ} {f : InterpolationPolynomialRing K}
    (hf : MvPolynomial.X (i+1+1) * f ∈ interpolationIdeal t MvPolynomial.X i ^ m) :
    f ∈ interpolationIdeal t MvPolynomial.X i ^ m := by
  apply fiber_coordinate_cancel (fiber_last_ne_self i) _ hf
  rw [fiberErase_last_difference]
  exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)

/-- Multiplication by the next variable is injective when the parameter is nonzero. -/
theorem fiber_next_cancel {t : K} (ht : t ≠ 0) {i : Fin 3} {m : ℕ} {f : InterpolationPolynomialRing K}
    (hf : MvPolynomial.X (i+1) * f ∈ interpolationIdeal t MvPolynomial.X i ^ m) :
    f ∈ interpolationIdeal t MvPolynomial.X i ^ m := by
  apply fiber_coordinate_cancel (fiber_next_ne_self i) _ hf
  have hne : i+1+1 ≠ i+1 := (fiber_next_ne_last i).symm
  simp [interpolationDifference, MvPolynomial.algebraMap_eq, fiberErase_X_ne hne, ht,
    MvPolynomial.X_ne_zero]

end FRegularity
