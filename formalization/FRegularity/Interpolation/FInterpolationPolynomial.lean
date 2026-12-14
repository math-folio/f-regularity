module

public import FRegularity.Interpolation.FInterpolationPolynomialRow
public import Mathlib.RingTheory.Ideal.BigOperators

/-!
# The interpolation polynomial and its three ideal memberships
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

open scoped BigOperators

variable {A : Type u} {S : Type v} [CommRing A] [CommRing S] [Algebra A S]

/-- The polynomial obtained from the selected coefficients of the system. -/
@[expose] def interpolationPolynomial (t : A) {H : ℕ} (x : Fin 3 → S)
    (b : InterpolationSystemIndex H → A) : S :=
  ∑ a : InterpolationSource H, interpolationTerm t x b a

private theorem interpolationTerm_origin (t : A) (H : ℕ) (x : Fin 3 → S)
    (b : InterpolationSystemIndex H → A) :
    interpolationTerm t x b none = (∏ d : Fin 3, x d) ^ (3 * triangular H) := by
  simp only [interpolationTerm, interpolationSourceWeight, interpolationSourceCoefficient,
    interpolationSourcePoint, interpolationPower, Int.toNat_zero, add_zero, Int.toNat_natCast,
    pow_zero, mul_one, map_one, one_mul, ← pow_mul, Finset.prod_pow]

private theorem interpolationTerm_weight_mem (t : A) {H c : ℕ} (x : Fin 3 → S)
    (b : InterpolationSystemIndex H → A) (a : InterpolationSource H)
    (ha : (c : ℤ) ≤ interpolationSourceWeight a) :
    interpolationTerm t x b a ∈ Ideal.span {algebraMap A S t ^ c} := by
  have hp : c ≤ (interpolationSourceWeight a).toNat := by omega
  have hbase : (algebraMap A S t) ^ c ∈ Ideal.span {algebraMap A S t ^ c} :=
    Ideal.subset_span (by simp)
  have hpow := (Ideal.span ({algebraMap A S t ^ c} : Set S)).mem_of_dvd
    (pow_dvd_pow (algebraMap A S t) hp) hbase
  exact (by
    rw [interpolationTerm, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hpow))

/-- The only contribution modulo (t) is the origin term. -/
theorem interpolationPolynomial_mod_parameter (t : A) {H : ℕ} (x : Fin 3 → S)
    (b : InterpolationSystemIndex H → A) :
    interpolationPolynomial t x b - (∏ d : Fin 3, x d) ^ (3 * triangular H) ∈
      Ideal.span {algebraMap A S t} := by
  rw [interpolationPolynomial, Fintype.sum_option, interpolationTerm_origin, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun a _ ↦ ?_
  have hw := interpolationSelectedWeight_pos a
  have hm := interpolationTerm_weight_mem t x b (some a) (c := 1) (by
    change (1 : ℤ) ≤ interpolationSelectedWeight a
    omega)
  simpa only [pow_one] using hm

private def interpolationRowOf (H : ℕ) (i : ℤ) : Option (Fin (triangular (H - 1) + 1)) :=
  if hi : 0 ≤ -i ∧ (-i).toNat ≤ triangular (H - 1) then
    some ⟨(-i).toNat, Nat.lt_succ_iff.mpr hi.2⟩
  else none

private theorem interpolationRowOf_eq_some {H : ℕ} {i : ℤ}
    {n : Fin (triangular (H - 1) + 1)} :
    interpolationRowOf H i = some n ↔ i = -(n.val : ℤ) := by
  unfold interpolationRowOf
  split
  · rename_i hi
    rw [Option.some.injEq, Fin.ext_iff]
    change (-i).toNat = n.val ↔ i = -(n.val : ℤ)
    constructor
    · intro h
      have hcast := Int.toNat_of_nonneg hi.1
      rw [h] at hcast
      omega
    · intro h
      rw [h, neg_neg, Int.toNat_natCast]
  · rename_i hi
    constructor
    · intro h
      cases h
    · intro h
      have hn := Nat.lt_succ_iff.mp n.isLt
      exact False.elim (hi ⟨by omega, by omega⟩)

private theorem interpolationTerm_positive_mem (t : A) {H : ℕ} (x : Fin 3 → S)
    (b : InterpolationSystemIndex H → A) (a : InterpolationSource H) (d : Fin 3)
    (ha : 0 < interpolationSourcePoint a d) :
    interpolationTerm t x b a ∈ interpolationIdeal t x d ^ (3 * triangular H + 1) := by
  have hp : 3 * triangular H + 1 ≤ 3 * interpolationPower H (interpolationSourcePoint a d) := by
    unfold interpolationPower
    omega
  have hx : x d ∈ interpolationIdeal t x d := Ideal.subset_span (by simp)
  refine (interpolationIdeal t x d ^ (3 * triangular H + 1)).mem_of_dvd ?_
    (Ideal.pow_mem_pow hx _)
  unfold interpolationTerm
  apply dvd_mul_of_dvd_right
  exact (by
    apply dvd_trans _ (Finset.dvd_prod_of_mem
      (fun i : Fin 3 ↦ (x i ^ 3) ^ interpolationPower H (interpolationSourcePoint a i))
      (Finset.mem_univ d))
    rw [← pow_mul]
    exact pow_dvd_pow (x d) hp)

private theorem interpolationTerm_outside_rows (t : A) {H : ℕ} (hH : 3 ≤ H)
    (x : Fin 3 → S) (b : InterpolationSystemIndex H → A) (d : Fin 3)
    (a : InterpolationSource H) (ha : interpolationRowOf H (interpolationSourcePoint a d) = none) :
    interpolationTerm t x b a ∈ interpolationIdeal t x d ^ (3 * triangular H + 1) ⊔
      Ideal.span {algebraMap A S t ^ interpolationCutoff H} := by
  by_cases hp : 0 < interpolationSourcePoint a d
  · exact Ideal.mem_sup_left (interpolationTerm_positive_mem t x b a d hp)
  · let m := (-interpolationSourcePoint a d).toNat
    have hm : interpolationSourcePoint a d = -(m : ℤ) := by dsimp only [m]; omega
    have hlarge : triangular (H - 1) < m := by
      by_contra! h
      have hsome := (interpolationRowOf_eq_some (n := ⟨m, Nat.lt_succ_iff.mpr h⟩)).mpr hm
      rw [ha] at hsome
      contradiction
    exact Ideal.mem_sup_right
      (interpolationTerm_weight_mem t x b a (interpolationSourcePoint_tail hH a d hlarge hm))

/-- Every cyclic direction satisfies its ideal membership in (2). -/
theorem interpolationPolynomial_mem (t : A) {H : ℕ} (hH : 3 ≤ H) (x : Fin 3 → S)
    {b : InterpolationSystemIndex H → A} (hb : SatisfiesInterpolationEquations t b)
    (d : Fin 3) :
    interpolationPolynomial t x b ∈ interpolationIdeal t x d ^ (3 * triangular H + 1) ⊔
      Ideal.span {algebraMap A S t ^ interpolationCutoff H} := by
  let g (a : InterpolationSource H) := interpolationRowOf H (interpolationSourcePoint a d)
  rw [interpolationPolynomial, ← Fintype.sum_fiberwise g (interpolationTerm t x b),
    Fintype.sum_option]
  apply Ideal.add_mem
  · exact Ideal.sum_mem _ fun a _ ↦ interpolationTerm_outside_rows t hH x b d a.val a.property
  · apply Ideal.sum_mem
    intro n _
    let e : {a : InterpolationSource H // g a = some n} ≃ InterpolationRowSource H d n :=
      Equiv.subtypeEquivRight fun _ ↦ interpolationRowOf_eq_some
    rw [Fintype.sum_equiv e
      (fun a ↦ interpolationTerm t x b a.val)
      (fun a ↦ interpolationTerm t x b a.val) (fun _ ↦ rfl)]
    exact Ideal.mem_sup_left (interpolation_row_mem t hH x hb d n)

/-- Existence of (P_H) with the congruence and all three ideal memberships in (2). -/
theorem interpolation_exists_polynomial [IsLocalRing A] {H : ℕ} (hH : 3 ≤ H) {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) (x : Fin 3 → S) :
    ∃ P : S, P - (∏ d : Fin 3, x d) ^ (3 * triangular H) ∈ Ideal.span {algebraMap A S t} ∧
      ∀ d, P ∈ interpolationIdeal t x d ^ (3 * triangular H + 1) ⊔
        Ideal.span {algebraMap A S t ^ interpolationCutoff H} := by
  obtain ⟨b, hb⟩ := interpolation_solve_sources hH ht
  exact ⟨interpolationPolynomial t x b, interpolationPolynomial_mod_parameter t x b,
    interpolationPolynomial_mem t hH x hb⟩

end FRegularity
