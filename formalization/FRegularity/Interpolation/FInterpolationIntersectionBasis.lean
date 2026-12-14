module

public import FRegularity.Interpolation.FInterpolationPolynomialGrading
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Coordinates adapted to a cyclic interpolation ideal

The change of coordinates replaces the factor `X (d + 1)^3` of each
monomial by the cyclic cubic difference. The exponent modulo three is unchanged.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open MvPolynomial

variable {A : Type u} [CommRing A]

local notation "S" => InterpolationPolynomialRing A
local notation "E" => Fin 3 →₀ ℕ
local notation "D[" t "," d "]" => interpolationDifference t (X : Fin 3 → S) d

private theorem next_ne : ∀ d : Fin 3, d + 1 ≠ d := by decide
private theorem last_ne : ∀ d : Fin 3, d + 1 + 1 ≠ d := by decide
private theorem last_ne_next : ∀ d : Fin 3, d + 1 + 1 ≠ d + 1 := by decide

/-- The degree is the sum of the exponents in cyclic order. -/
theorem interpolationCyclicDegree (e : E) (d : Fin 3) :
    e.degree = e d + e (d + 1) + e (d + 1 + 1) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  fin_cases d
  · rfl
  · change e 0 + e 1 + e 2 = e 1 + e 2 + e 0
    omega
  · change e 0 + e 1 + e 2 = e 2 + e 0 + e 1
    omega

private theorem cyclic_monomial (d : Fin 3) (e : E) :
    (monomial e (1 : A)) = X d ^ e d * X (d + 1) ^ e (d + 1) *
      X (d + 1 + 1) ^ e (d + 1 + 1) := by
  simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  apply congrArg (fun m : E ↦ monomial m (1 : A))
  ext i
  fin_cases d <;> fin_cases i <;> simp

private noncomputable def adaptedMonomial (t : A) (d : Fin 3) (e : E) : S :=
  X d ^ e d * X (d + 1) ^ (e (d + 1) % 3) *
    D[t, d] ^ (e (d + 1) / 3) * X (d + 1 + 1) ^ e (d + 1 + 1)

/-- Linear change from ordinary to adapted cyclic monomial coordinates. -/
noncomputable def interpolationDeform (t : A) (d : Fin 3) : S →ₗ[A] S :=
  (Finsupp.linearCombination A (adaptedMonomial t d)).comp
    (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap

private theorem deform_monomial (t : A) (d : Fin 3) (e : E) (a : A) :
    interpolationDeform t d (monomial e a) = a • adaptedMonomial t d e := by
  change Finsupp.linearCombination A (adaptedMonomial t d) (Finsupp.single e a) = _
  exact Finsupp.linearCombination_single A a e

private theorem deform_mul_own (t : A) (d : Fin 3) (f : S) :
    interpolationDeform t d (X d * f) = X d * interpolationDeform t d f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [← pow_one (X d), ← monomial_single_add, deform_monomial, deform_monomial, pow_one]
    simp only [adaptedMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (next_ne d), Finsupp.single_eq_of_ne (last_ne d), zero_add, Algebra.smul_def]
    ring
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]

private theorem deform_mul_last (t : A) (d : Fin 3) (f : S) :
    interpolationDeform t d (X (d + 1 + 1) * f) =
      X (d + 1 + 1) * interpolationDeform t d f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [← pow_one (X (d + 1 + 1)), ← monomial_single_add, deform_monomial, deform_monomial, pow_one]
    simp only [adaptedMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (last_ne d).symm, Finsupp.single_eq_of_ne (last_ne_next d).symm,
      zero_add, Algebra.smul_def]
    ring
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]

private theorem deform_mul_cube (t : A) (d : Fin 3) (f : S) :
    interpolationDeform t d (X (d + 1) ^ 3 * f) =
      D[t, d] * interpolationDeform t d f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, deform_monomial, deform_monomial]
    simp only [adaptedMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (next_ne d).symm, Finsupp.single_eq_of_ne (last_ne_next d),
      zero_add, Algebra.smul_def]
    rw [show (3 + e (d + 1)) % 3 = e (d + 1) % 3 by omega,
      show (3 + e (d + 1)) / 3 = e (d + 1) / 3 + 1 by omega, pow_succ]
    ring
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]

private theorem deform_mul_own_pow (t : A) (d : Fin 3) (j : ℕ) (f : S) :
    interpolationDeform t d (X d ^ j * f) = X d ^ j * interpolationDeform t d f := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, deform_mul_own, ih, ← mul_assoc]

private theorem deform_mul_last_pow (t : A) (d : Fin 3) (j : ℕ) (f : S) :
    interpolationDeform t d (X (d + 1 + 1) ^ j * f) =
      X (d + 1 + 1) ^ j * interpolationDeform t d f := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, deform_mul_last, ih, ← mul_assoc]

private theorem deform_mul_difference (s t : A) (d : Fin 3) (f : S) :
    interpolationDeform s d (D[t, d] * f) = D[(s + t), d] * interpolationDeform s d f := by
  simp only [interpolationDifference]
  rw [sub_mul, map_sub, deform_mul_cube, mul_assoc]
  rw [show algebraMap A S t * (X (d + 1 + 1) ^ 3 * f) =
    t • (X (d + 1 + 1) ^ 3 * f) by rw [Algebra.smul_def], LinearMap.map_smul, deform_mul_last_pow]
  simp only [interpolationDifference, map_add, Algebra.smul_def]
  ring

private theorem deform_mul_difference_pow (s t : A) (d : Fin 3) (j : ℕ) (f : S) :
    interpolationDeform s d (D[t, d] ^ j * f) = D[(s + t), d] ^ j * interpolationDeform s d f := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, deform_mul_difference, ih, ← mul_assoc, ← pow_succ']

private theorem deform_small (t : A) (d : Fin 3) (j : ℕ) (hj : j < 3) :
    interpolationDeform t d (X (d + 1) ^ j) = X (d + 1) ^ j := by
  rw [X_pow_eq_monomial, deform_monomial, one_smul]
  simp [adaptedMonomial, Finsupp.single_eq_of_ne (next_ne d).symm,
    Finsupp.single_eq_of_ne (last_ne_next d), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj,
    ← X_pow_eq_monomial]

private theorem deform_adapted (s t : A) (d : Fin 3) (e : E) :
    interpolationDeform s d (adaptedMonomial t d e) = adaptedMonomial (s + t) d e := by
  unfold adaptedMonomial
  rw [show X d ^ e d * X (d + 1) ^ (e (d + 1) % 3) * D[t, d] ^ (e (d + 1) / 3) *
      X (d + 1 + 1) ^ e (d + 1 + 1) =
    X d ^ e d * (X (d + 1 + 1) ^ e (d + 1 + 1) *
      (D[t, d] ^ (e (d + 1) / 3) * X (d + 1) ^ (e (d + 1) % 3))) by ac_rfl]
  rw [deform_mul_own_pow, deform_mul_last_pow, deform_mul_difference_pow,
    deform_small _ _ _ (Nat.mod_lt _ (by decide))]
  ac_rfl

private theorem adapted_zero (d : Fin 3) (e : E) :
    adaptedMonomial (0 : A) d e = monomial e 1 := by
  rw [adaptedMonomial, interpolationDifference, map_zero, zero_mul, sub_zero,
    ← pow_mul, mul_assoc (X d ^ e d), ← pow_add, Nat.mod_add_div, ← cyclic_monomial]

/-- The coordinate change at opposite parameters is inverse. -/
theorem interpolationDeform_neg_comp (t : A) (d : Fin 3) (f : S) :
    interpolationDeform (-t) d (interpolationDeform t d f) = f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [deform_monomial, LinearMap.map_smul, deform_adapted, neg_add_cancel, adapted_zero]
    rw [← map_smul, smul_eq_mul, mul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- The coordinate change preserves every homogeneous piece. -/
theorem interpolationDeform_homogeneous (t : A) (d : Fin 3) {f : S} {N : ℕ}
    (hf : f.IsHomogeneous N) : (interpolationDeform t d f).IsHomogeneous N := by
  rw [MvPolynomial.as_sum f, map_sum]
  apply (homogeneousSubmodule (Fin 3) A N).sum_mem
  intro e he
  rw [deform_monomial]
  apply (homogeneousSubmodule (Fin 3) A N).smul_mem
  have hD : (D[t, d]).IsHomogeneous 3 := by
    rw [interpolationDifference, MvPolynomial.algebraMap_eq]
    exact (isHomogeneous_X_pow _ _).sub ((isHomogeneous_X_pow _ _).C_mul _)
  have hsum := (show e.degree = N by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp he))
  rw [interpolationCyclicDegree e d] at hsum
  rw [mem_homogeneousSubmodule, adaptedMonomial]
  convert (((isHomogeneous_X_pow (R := A) d (e d)).mul
    (isHomogeneous_X_pow (d + 1) (e (d + 1) % 3))).mul
    (hD.pow (e (d + 1) / 3))).mul
    (isHomogeneous_X_pow (d + 1 + 1) (e (d + 1 + 1))) using 1
  omega

private theorem deform_map_monomial {B : Type*} [CommRing B] (φ : A →+* B)
    (t : A) (d : Fin 3) (e : E) (a : A) :
    MvPolynomial.map φ (interpolationDeform t d (monomial e a)) =
      interpolationDeform (φ t) d (monomial e (φ a)) := by
  simp only [deform_monomial, adaptedMonomial, interpolationDifference, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_mul, map_sub, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

/-- The cyclic coordinate change commutes with base change on coefficients. -/
theorem interpolationDeform_map {B : Type*} [CommRing B] (φ : A →+* B)
    (t : A) (d : Fin 3) (f : S) :
    MvPolynomial.map φ (interpolationDeform t d f) =
      interpolationDeform (φ t) d (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e a => simpa only [MvPolynomial.map_monomial] using deform_map_monomial φ t d e a
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- At parameter zero the cyclic change of monomial coordinates is the identity. -/
theorem interpolationDeform_zero (d : Fin 3) (f : S) :
    interpolationDeform 0 d f = f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [deform_monomial, adapted_zero, ← map_smul, smul_eq_mul, mul_one]
  | add p q hp hq => rw [map_add, hp, hq]

private def interpolationPowerGenerators (x y : S) (n : ℕ) : Set S :=
  {f | ∃ a b : ℕ, a + b = n ∧ x ^ a * y ^ b = f}

private theorem pow_le_span_generators (x y : S) (n : ℕ) :
    (Ideal.span {x, y}) ^ n ≤ Ideal.span (interpolationPowerGenerators x y n) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, 0, rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨g, hg, z, hz, rfl⟩ := Set.mem_mul.mp hf
    obtain ⟨a, b, hsum, rfl⟩ := hg
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact Ideal.subset_span ⟨a + 1, b, by omega, by rw [pow_succ]; ring⟩
    · exact Ideal.subset_span ⟨a, b + 1, by omega, by rw [pow_succ]; ring⟩

private theorem deform_mem_pow (s t : A) (d : Fin 3) {n : ℕ} {f : S}
    (hf : f ∈ interpolationIdeal t X d ^ n) :
    interpolationDeform s d f ∈ interpolationIdeal (s + t) X d ^ n := by
  have hf' := pow_le_span_generators (X d) D[t, d] n hf
  rw [← Ideal.submodule_span_eq] at hf'
  suffices h : ∀ q : S, interpolationDeform s d (q * f) ∈ interpolationIdeal (s + t) X d ^ n by
    simpa only [one_mul] using h 1
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf'
  · rintro _ ⟨a, b, rfl, rfl⟩ q
    rw [show q * (X d ^ a * D[t, d] ^ b) = X d ^ a * (D[t, d] ^ b * q) by ac_rfl,
      deform_mul_own_pow, deform_mul_difference_pow, ← mul_assoc, pow_add]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow ?_ a)
      (Ideal.pow_mem_pow ?_ b))
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  · intro q
    rw [mul_zero, map_zero]
    exact Submodule.zero_mem _
  · intro f g _ _ hf hg q
    rw [mul_add, map_add]
    exact Submodule.add_mem _ (hf q) (hg q)
  · intro a f _ hf q
    rw [smul_eq_mul, ← mul_assoc]
    exact hf (q * a)

private theorem mem_pow_at_zero {d : Fin 3} {n : ℕ} {f : S} :
    f ∈ interpolationIdeal (0 : A) X d ^ n ↔ ∀ e : E, e d + e (d + 1) / 3 < n → f.coeff e = 0 := by
  constructor
  · intro hf
    have hz : D[(0 : A), d] = X (d + 1) ^ 3 := by simp [interpolationDifference]
    have hs := pow_le_span_generators (X d) D[(0 : A), d] n hf
    rw [hz] at hs
    let U : Set E := {e | ∃ a b : ℕ, a + b = n ∧
      Finsupp.single d a + Finsupp.single (d + 1) (3 * b) = e}
    have hU : interpolationPowerGenerators (X d : S) (X (d + 1) ^ 3) n =
        (fun e : E ↦ monomial e (1 : A)) '' U := by
      ext f
      constructor
      · rintro ⟨a, b, hab, rfl⟩
        exact ⟨_, ⟨a, b, hab, rfl⟩, by rw [← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial,
          monomial_mul_monomial, one_mul]⟩
      · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
        exact ⟨a, b, hab, by rw [← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial,
          monomial_mul_monomial, one_mul]⟩
    rw [hU, MvPolynomial.mem_ideal_span_monomial_image] at hs
    intro e he
    by_contra! hx
    obtain ⟨_, ⟨a, b, hab, rfl⟩, h⟩ := hs e (MvPolynomial.mem_support_iff.mpr hx)
    have h1 := h d
    have h2 := h (d + 1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (next_ne d), Finsupp.single_eq_of_ne (next_ne d).symm,
      add_zero, zero_add] at h1 h2
    omega
  · intro hf
    rw [MvPolynomial.as_sum f]
    apply (interpolationIdeal (0 : A) X d ^ n).sum_mem
    intro e he
    have he' : n ≤ e d + e (d + 1) / 3 := by
      by_contra! hn
      exact (MvPolynomial.mem_support_iff.mp he) (hf e hn)
    have hm : (X d : S) ^ e d * X (d + 1) ^ (3 * (e (d + 1) / 3)) ∈
        interpolationIdeal (0 : A) X d ^ n := by
      apply Ideal.pow_le_pow_right he'
      rw [pow_add, pow_mul]
      refine Ideal.mul_mem_mul (Ideal.pow_mem_pow ?_ _) (Ideal.pow_mem_pow ?_ _)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp [interpolationDifference])
    have hfact : monomial e (f.coeff e) =
        (algebraMap A S (f.coeff e) * X (d + 1) ^ (e (d + 1) % 3) *
          X (d + 1 + 1) ^ e (d + 1 + 1)) *
          (X d ^ e d * X (d + 1) ^ (3 * (e (d + 1) / 3))) := by
      rw [show monomial e (f.coeff e) = f.coeff e • (monomial e (1 : A)) by
        rw [← map_smul, smul_eq_mul, mul_one], cyclic_monomial d, Algebra.smul_def]
      have hp : (X (d + 1) : S) ^ e (d + 1) =
          X (d + 1) ^ (e (d + 1) % 3) * X (d + 1) ^ (3 * (e (d + 1) / 3)) := by
        rw [← pow_add, Nat.mod_add_div]
      rw [hp]
      ac_rfl
    rw [hfact]
    exact Ideal.mul_mem_left _ _ hm

/-- A polynomial is in the cyclic ideal power exactly when all its forbidden
coefficients vanish in the adapted coordinates. -/
theorem interpolationIdeal_mem_iff_adapted (t : A) (d : Fin 3) (n : ℕ) (f : S) :
    f ∈ interpolationIdeal t X d ^ n ↔
      ∀ e : E, e d + e (d + 1) / 3 < n → (interpolationDeform (-t) d f).coeff e = 0 := by
  rw [← mem_pow_at_zero]
  constructor
  · intro hf
    simpa only [neg_add_cancel] using deform_mem_pow (-t) t d hf
  · intro hf
    have h := deform_mem_pow t 0 d hf
    have hinv := interpolationDeform_neg_comp (-t) d f
    rw [neg_neg] at hinv
    rwa [add_zero, hinv] at h

/-- A regular scalar can be cancelled in a cyclic ideal power. -/
theorem interpolationIdeal_cancel_smul {t c : A}
    (hc : ∀ a : A, c * a = 0 → a = 0) (d : Fin 3) (n : ℕ) (f : S)
    (hf : c • f ∈ interpolationIdeal t X d ^ n) :
    f ∈ interpolationIdeal t X d ^ n := by
  rw [interpolationIdeal_mem_iff_adapted] at hf ⊢
  intro e he
  apply hc
  simpa only [map_smul, coeff_smul, smul_eq_mul] using hf e he

end FRegularity
