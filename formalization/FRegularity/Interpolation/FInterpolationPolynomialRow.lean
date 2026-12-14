module

public import FRegularity.Interpolation.FInterpolationPolynomialGeometry
public import FRegularity.Interpolation.FInterpolationRow
public import Mathlib.Data.Fintype.BigOperators

/-!
# Divisibility of the sum over a single interpolation row
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

open scoped BigOperators

variable {A : Type u} {S : Type v} [CommRing A] [CommRing S] [Algebra A S]

/-- The cyclic cubic difference `D_x`, `D_y` or `D_z`. -/
@[expose] def interpolationDifference (t : A) (x : Fin 3 → S) (d : Fin 3) : S :=
  x (d + 1) ^ 3 - algebraMap A S t * x (d + 1 + 1) ^ 3

/-- The ideal `J_x`, `J_y` or `J_z` of the construction. -/
@[expose] def interpolationIdeal (t : A) (x : Fin 3 → S) (d : Fin 3) : Ideal S :=
  Ideal.span {x d, interpolationDifference t x d}

/-- A summand of the interpolation polynomial, including the fixed origin term. -/
@[expose] def interpolationTerm (t : A) {H : ℕ} (x : Fin 3 → S)
    (b : InterpolationSystemIndex H → A) (a : InterpolationSource H) : S :=
  algebraMap A S (t ^ (interpolationSourceWeight a).toNat * interpolationSourceCoefficient b a) *
    ∏ d : Fin 3, (x d ^ 3) ^ interpolationPower H (interpolationSourcePoint a d)

/-- The finite system (5), expressed over the unified index set of all summands. -/
@[expose] def SatisfiesInterpolationEquations (t : A) {H : ℕ}
    (b : InterpolationSystemIndex H → A) : Prop :=
  ∀ r : InterpolationSystemIndex H,
    ∑ a : InterpolationSource H,
      interpolationEquationTerm t H r (interpolationSourcePoint a) (interpolationSourceWeight a) *
        interpolationSourceCoefficient b a = 0

theorem interpolation_solve_sources [IsLocalRing A] {H : ℕ} (hH : 3 ≤ H) {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) :
    ∃ b : InterpolationSystemIndex H → A, SatisfiesInterpolationEquations t b := by
  obtain ⟨b, hb⟩ := interpolation_solve hH ht
  refine ⟨b, fun r ↦ ?_⟩
  simpa [Fintype.sum_option, interpolationSourcePoint, interpolationSourceWeight,
    interpolationSourceCoefficient] using hb r

theorem prod_fin_three_cyclic {M : Type*} [CommMonoid M] (f : Fin 3 → M) (d : Fin 3) :
    ∏ i, f i = f d * f (d + 1) * f (d + 1 + 1) := by
  rw [Fin.prod_univ_three]
  fin_cases d
  · rfl
  · change f 0 * f 1 * f 2 = f 1 * f 2 * f 0
    ac_rfl
  · change f 0 * f 1 * f 2 = f 2 * f 0 * f 1
    ac_rfl

/-- A finite negative row of the lattice, with the origin included at row zero. -/
abbrev InterpolationRowSource (H : ℕ) (d : Fin 3)
    (n : Fin (triangular (H - 1) + 1)) :=
  {a : InterpolationSource H // interpolationSourcePoint a d = -(n.val : ℤ)}

private def interpolationRowExponent {H : ℕ} (d : Fin 3)
    (n : Fin (triangular (H - 1) + 1)) (a : InterpolationSource H) : ℕ :=
  (interpolationSourceWeight a + interpolationSourcePoint a (d + 1) -
    interpolationD n.val).toNat

private theorem interpolation_coeff_zero (t : A) {H : ℕ}
    {b : InterpolationSystemIndex H → A} (hb : SatisfiesInterpolationEquations t b)
    (d : Fin 3) (n : Fin (triangular (H - 1) + 1)) {h : ℕ} (hh : h ≤ 3 * n.val) :
    ∑ a : InterpolationRowSource H d n,
      ((interpolationPower H (interpolationSourcePoint a.val (d + 1))).choose h : A) *
        t ^ interpolationRowExponent d n a.val * interpolationSourceCoefficient b a.val = 0 := by
  let r : InterpolationSystemIndex H := ⟨⟨d, n⟩, ⟨h, Nat.lt_succ_iff.mpr hh⟩⟩
  let f (a : InterpolationSource H) :=
    ((interpolationPower H (interpolationSourcePoint a (d + 1))).choose h : A) *
      t ^ interpolationRowExponent d n a * interpolationSourceCoefficient b a
  calc
    (∑ a : InterpolationRowSource H d n, f a.val) =
        ∑ a : InterpolationSource H,
          interpolationEquationTerm t H r (interpolationSourcePoint a) (interpolationSourceWeight a) *
            interpolationSourceCoefficient b a := by
      rw [← Finset.sum_subtype (Finset.univ.filter
        (fun a : InterpolationSource H ↦ interpolationSourcePoint a d = -(n.val : ℤ)))
        (fun _ ↦ by simp) f, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : interpolationSourcePoint a d = -(n.val : ℤ)
      · simp only [r, interpolationEquationTerm, f, interpolationPower,
          interpolationRowExponent, ite_eq_left ha]
      · simp only [r, interpolationEquationTerm, ite_eq_right ha, zero_mul]
    _ = 0 := hb r

/-- The row of index `n` is divisible by `x^(U-3*n) * D_x^(3*n+1)`
in its cyclic coordinates. -/
theorem interpolation_row_dvd (t : A) {H : ℕ} (hH : 3 ≤ H) (x : Fin 3 → S)
    {b : InterpolationSystemIndex H → A} (hb : SatisfiesInterpolationEquations t b)
    (d : Fin 3) (n : Fin (triangular (H - 1) + 1)) :
    x d ^ (3 * triangular H - 3 * n.val) * interpolationDifference t x d ^ (3 * n.val + 1) ∣
      ∑ a : InterpolationRowSource H d n, interpolationTerm t x b a.val := by
  let p (a : InterpolationRowSource H d n) :=
    interpolationPower H (interpolationSourcePoint a.val (d + 1))
  let q (a : InterpolationRowSource H d n) :=
    interpolationPower H (interpolationSourcePoint a.val (d + 1 + 1))
  let w (a : InterpolationRowSource H d n) := (interpolationSourceWeight a.val).toNat
  let c (a : InterpolationRowSource H d n) := interpolationSourceCoefficient b a.val
  let e (a : InterpolationRowSource H d n) := interpolationRowExponent d n a.val
  have hn := Nat.lt_succ_iff.mp n.isLt
  have hnL : n.val ≤ triangular H :=
    hn.trans (triangular_strictMono.monotone (Nat.sub_le H 1))
  have hdegree (a : InterpolationRowSource H d n) : p a + q a = 2 * triangular H + n.val := by
    have hY := interpolationSourcePoint_lower hH a.val (d + 1)
    have hZ := interpolationSourcePoint_lower hH a.val (d + 1 + 1)
    have hsum := interpolationSourcePoint_cyclic_sum a.val d
    have ha := a.property
    dsimp only [p, q, interpolationPower]
    omega
  have hw (a : InterpolationRowSource H d n) :
      w a + p a = triangular H + interpolationD n.val + e a := by
    have hY := interpolationSourcePoint_lower hH a.val (d + 1)
    have hW := interpolationSourceWeight_nonneg a.val
    have he := interpolationSource_equation_weight_nonneg (⟨d, n⟩ : InterpolationRow H) a.val a.property
    change 0 ≤ interpolationSourceWeight a.val + interpolationSourcePoint a.val (d + 1) -
      interpolationD n.val at he
    dsimp only [w, p, e, interpolationPower, interpolationRowExponent]
    omega
  have hdvd := interpolation_row_dvd_of_coeff_zero t (x (d + 1) ^ 3) (x (d + 1 + 1) ^ 3)
    (2 * triangular H + n.val) (3 * n.val) (triangular H + interpolationD n.val)
    p q w e c hdegree (interpolation_exponent_shift_nonneg hH hn le_rfl) hw
    (fun _ hh ↦ interpolation_coeff_zero t hb d n hh)
  have hpow (a : InterpolationRowSource H d n) :
      3 * interpolationPower H (interpolationSourcePoint a.val d) =
        3 * triangular H - 3 * n.val := by
    unfold interpolationPower
    rw [a.property]
    omega
  have hfactor : (∑ a : InterpolationRowSource H d n, interpolationTerm t x b a.val) =
      x d ^ (3 * triangular H - 3 * n.val) *
        ∑ a : InterpolationRowSource H d n,
          algebraMap A S (t ^ w a * c a) * (x (d + 1) ^ 3) ^ p a * (x (d + 1 + 1) ^ 3) ^ q a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold interpolationTerm
    rw [prod_fin_three_cyclic _ d, ← pow_mul (x d) 3, hpow a]
    dsimp only [w, c, p, q]
    ac_rfl
  rw [hfactor]
  exact mul_dvd_mul_left _ hdvd

/-- The sum over a finite negative row belongs to the required power of its cyclic ideal. -/
theorem interpolation_row_mem (t : A) {H : ℕ} (hH : 3 ≤ H) (x : Fin 3 → S)
    {b : InterpolationSystemIndex H → A} (hb : SatisfiesInterpolationEquations t b)
    (d : Fin 3) (n : Fin (triangular (H - 1) + 1)) :
    (∑ a : InterpolationRowSource H d n, interpolationTerm t x b a.val) ∈
      interpolationIdeal t x d ^ (3 * triangular H + 1) := by
  have hn : n.val ≤ triangular H :=
    (Nat.lt_succ_iff.mp n.isLt).trans (triangular_strictMono.monotone (Nat.sub_le H 1))
  have hx : x d ∈ interpolationIdeal t x d := Ideal.subset_span (by simp)
  have hD : interpolationDifference t x d ∈ interpolationIdeal t x d := Ideal.subset_span (by simp)
  apply Ideal.mem_of_dvd _ (interpolation_row_dvd t hH x hb d n)
  have hs : (3 * triangular H - 3 * n.val) + (3 * n.val + 1) = 3 * triangular H + 1 := by omega
  rw [← hs, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) (Ideal.pow_mem_pow hD _)

end FRegularity
