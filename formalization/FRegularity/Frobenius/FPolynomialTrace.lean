module

public import FRegularity.Foundations.FRegularStrong
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Frobenius coefficient projections on polynomial rings

Over the prime field, the projection for a residue exponent `a` reads the
coefficient at `q • b + a` as the output coefficient at `b`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial

universe u

variable {σ : Type u} {p : ℕ} [Fact p.Prime]

private theorem exponentShift_injective (q : ℕ) (hq : 0 < q) (a : σ →₀ ℕ) :
    Function.Injective (fun b : σ →₀ ℕ => q • b + a) := by
  intro b c h
  exact Finsupp.ext fun i =>
    Nat.mul_left_cancel hq (congrArg (fun d : σ →₀ ℕ => d i) (add_right_cancel h))

/-- Read the coefficients of a polynomial with exponent in a fixed Frobenius
residue class, reducing each exponent by that residue and dividing by `p ^ e`. -/
noncomputable def polynomialFrobeniusProjection (e : ℕ) (a : σ →₀ ℕ) :
    MvPolynomial σ (ZMod p) →+ MvPolynomial σ (ZMod p) :=
  let coeffs : MvPolynomial σ (ZMod p) ≃+ ((σ →₀ ℕ) →₀ ZMod p) :=
    AddMonoidAlgebra.coeffAddEquiv
  coeffs.symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom
      (exponentShift_injective (p ^ e) (pow_pos (Fact.out : p.Prime).pos e) a)).comp
        coeffs.toAddMonoidHom)

@[simp]
theorem coeff_polynomialFrobeniusProjection (e : ℕ) (a b : σ →₀ ℕ)
    (f : MvPolynomial σ (ZMod p)) :
    (polynomialFrobeniusProjection (p := p) e a f).coeff b = f.coeff (p ^ e • b + a) :=
  by exact Finsupp.comapDomain_apply ..

private theorem nsmul_le_shift_iff {q : ℕ} {a b s : σ →₀ ℕ}
    (ha : ∀ i, a i < q) : q • s ≤ q • b + a ↔ s ≤ b := by
  constructor
  · intro h i
    by_contra! hi
    have hqi : q * s i ≤ q * b i + a i := h i
    have hmul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hmul
    exact (not_lt_of_ge (hmul.trans hqi)) (Nat.add_lt_add_left (ha i) _)
  · exact fun h i => (Nat.mul_le_mul_left q (h i)).trans (Nat.le_add_right ..)

/-- The selected residue coefficient is linear for the Frobenius scalar action. -/
theorem isFrobeniusInverseLinear_polynomialFrobeniusProjection
    (e : ℕ) (a : σ →₀ ℕ) (ha : ∀ i, a i < p ^ e) :
    IsFrobeniusInverseLinear p e (polynomialFrobeniusProjection (p := p) e a) := by
  intro r f
  induction r using MvPolynomial.induction_on' with
  | monomial s c =>
      rw [monomial_pow, ZMod.pow_card_pow, smul_eq_mul]
      apply MvPolynomial.ext
      intro b
      simp only [coeff_polynomialFrobeniusProjection, coeff_monomial_mul',
        nsmul_le_shift_iff ha]
      split_ifs with hs
      · rw [tsub_eq_of_eq_add (show p ^ e • b + a =
          (p ^ e • (b - s) + a) + p ^ e • s from
        calc
          _ = p ^ e • ((b - s) + s) + a :=
            congrArg (fun d => p ^ e • d + a) (tsub_add_cancel_of_le hs).symm
          _ = _ := by rw [nsmul_add, add_right_comm])]
      · rfl
  | add r₁ r₂ h₁ h₂ =>
      have hpow : (r₁ + r₂) ^ (p ^ e) = r₁ ^ (p ^ e) + r₂ ^ (p ^ e) :=
        (iterateFrobenius (MvPolynomial σ (ZMod p)) p e).map_add r₁ r₂
      rw [hpow, add_mul, map_add, h₁, h₂, add_smul]

/-- If the degrees in all variables are less than `p ^ e`, the projection
takes the single coefficient at the selected exponent and returns it as a constant. -/
theorem polynomialFrobeniusProjection_eq_C_of_degreeOf_lt
    (e : ℕ) (a : σ →₀ ℕ) {f : MvPolynomial σ (ZMod p)}
    (hf : ∀ i, f.degreeOf i < p ^ e) :
    polynomialFrobeniusProjection (p := p) e a f = C (f.coeff a) := by
  apply MvPolynomial.ext
  intro b
  rw [coeff_polynomialFrobeniusProjection]
  by_cases hb : b = 0
  · simp [hb]
  · rw [coeff_C_of_ne_zero hb]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact hb (Finsupp.ext h)
    have hmul : p ^ e ≤ p ^ e * b i := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (p ^ e) (Nat.one_le_of_lt (Nat.pos_of_ne_zero hi))
    have hq : p ^ e ≤ (p ^ e • b + a) i := hmul.trans (Nat.le_add_right ..)
    exact notMem_support_iff.mp (notMem_support_of_degreeOf_lt i ((hf i).trans_le hq))

/-- Finite-variable multivariate polynomial rings over the prime field are
strongly Frobenius regular by a normalized coefficient projection. -/
theorem stronglyFRegular_mvPolynomial_zmod [Finite σ] :
    StronglyFRegular p (MvPolynomial σ (ZMod p)) := by
  intro f hf
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero hf
  let := Fintype.ofFinite σ
  let D := Finset.univ.sup fun i : σ => f.degreeOf i
  let e := D + 1
  have he : e < p ^ e := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hD (i) : f.degreeOf i < p ^ e :=
    ((Finset.le_sup (f := fun i => f.degreeOf i) (Finset.mem_univ i)).trans
      (Nat.le_succ D)).trans_lt he
  let φ := polynomialFrobeniusProjection (p := p) e a
  have hφ := isFrobeniusInverseLinear_polynomialFrobeniusProjection e a
    (fun i => (monomial_le_degreeOf i (mem_support_iff.mpr ha)).trans_lt (hD i))
  refine ⟨e, Nat.succ_pos D, (AddMonoidHom.mulLeft (C (f.coeff a)⁻¹)).comp φ, ?_, ?_⟩
  · intro r h
    change C (f.coeff a)⁻¹ * φ (r ^ (p ^ e) * h) = r * (C (f.coeff a)⁻¹ * φ h)
    rw [hφ r h, smul_eq_mul, mul_left_comm]
  · change C (f.coeff a)⁻¹ * φ f = 1
    rw [polynomialFrobeniusProjection_eq_C_of_degreeOf_lt e a hD, ← map_mul,
      inv_mul_cancel₀ ha, map_one]

/-- The residue projection sends the corresponding basis monomial to its coefficient. -/
theorem polynomialFrobeniusProjection_monomial (e : ℕ) (a b : σ →₀ ℕ) (c : ZMod p) :
    polynomialFrobeniusProjection (p := p) e a (monomial (p ^ e • b + a) c) =
      monomial b c := by
  classical
  apply MvPolynomial.ext
  intro d
  simp only [coeff_polynomialFrobeniusProjection, coeff_monomial,
    (exponentShift_injective (p ^ e) (pow_pos (Fact.out : p.Prime).pos e) a).eq_iff]

/-- The projection evaluates to one on its own residue monomial and vanishes
on the other residue monomials. -/
theorem polynomialFrobeniusProjection_residue_monomial
    (e : ℕ) (a c : σ →₀ ℕ) (ha : ∀ i, a i < p ^ e) (hc : ∀ i, c i < p ^ e)
    [DecidableEq σ] :
    polynomialFrobeniusProjection (p := p) e c (monomial a 1) = if a = c then 1 else 0 := by
  by_cases h : a = c
  · subst c
    simpa only [nsmul_zero, zero_add, monomial_zero', C_1, ite_true] using
      polynomialFrobeniusProjection_monomial (p := p) e a 0 1
  · simp only [h, ↓reduceIte]
    apply MvPolynomial.ext
    intro b
    rw [coeff_polynomialFrobeniusProjection, coeff_monomial]
    have hne : a ≠ p ^ e • b + c := by
      intro heq
      apply h
      apply Finsupp.ext
      intro i
      have hi := congrArg (fun n : σ →₀ ℕ => n i % (p ^ e)) heq
      change a i % (p ^ e) = (p ^ e * b i + c i) % (p ^ e) at hi
      simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (ha i),
        Nat.mod_eq_of_lt (hc i)] using hi
    simp [hne]

/-- The residue exponent with entry `p ^ e - 1` in each variable. -/
noncomputable def frobeniusTopExponent [Finite σ] (p e : ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => p ^ e - 1)

@[simp]
theorem frobeniusTopExponent_apply [Finite σ] (p e : ℕ) (i : σ) :
    (frobeniusTopExponent p e : σ →₀ ℕ) i = p ^ e - 1 := by
  exact congrFun (Finsupp.coe_equivFunOnFinite_symm (fun _ : σ => p ^ e - 1)) i

/-- The trace selecting the monomial with maximal residue exponent in every variable. -/
noncomputable def polynomialFrobeniusTrace [Finite σ] (e : ℕ) :
    MvPolynomial σ (ZMod p) →+ MvPolynomial σ (ZMod p) :=
  polynomialFrobeniusProjection e (frobeniusTopExponent p e)

@[simp]
theorem coeff_polynomialFrobeniusTrace [Finite σ] (e : ℕ) (b : σ →₀ ℕ)
    (f : MvPolynomial σ (ZMod p)) :
    (polynomialFrobeniusTrace (p := p) e f).coeff b =
      f.coeff (p ^ e • b + frobeniusTopExponent p e) := by
  exact coeff_polynomialFrobeniusProjection e (frobeniusTopExponent p e) b f

/-- The top residue coefficient is linear for the Frobenius scalar action. -/
theorem isFrobeniusInverseLinear_polynomialFrobeniusTrace [Finite σ] (e : ℕ) :
    IsFrobeniusInverseLinear p e (polynomialFrobeniusTrace (p := p) (σ := σ) e) :=
  isFrobeniusInverseLinear_polynomialFrobeniusProjection e (frobeniusTopExponent p e)
    (fun i => by
      rw [frobeniusTopExponent_apply]
      exact Nat.sub_lt (pow_pos (Fact.out : p.Prime).pos e) Nat.one_pos)

/-- The trace sends the top residue monomial to one. -/
theorem polynomialFrobeniusTrace_topMonomial [Finite σ] (e : ℕ) :
    polynomialFrobeniusTrace (p := p) (σ := σ) e (monomial (frobeniusTopExponent p e) 1) =
      1 := by
  simpa only [nsmul_zero, zero_add, monomial_zero', C_1, polynomialFrobeniusTrace] using
    (polynomialFrobeniusProjection_monomial (p := p) e (frobeniusTopExponent p e : σ →₀ ℕ) 0 1)

/-- The product of all variables raised to the maximal residue exponent is
the top residue monomial defining the trace. -/
theorem polynomialFrobeniusTrace_prod_X [Fintype σ] (e : ℕ) :
    polynomialFrobeniusTrace (p := p) e
      ((∏ i : σ, X i : MvPolynomial σ (ZMod p)) ^ (p ^ e - 1)) = 1 := by
  classical
  rw [← Finset.prod_pow, prod_X_pow]
  have htop : Finsupp.indicator (Finset.univ : Finset σ) (fun _ _ => p ^ e - 1) =
      frobeniusTopExponent p e := by
    ext i
    simp [Finsupp.indicator]
  rw [htop, polynomialFrobeniusTrace_topMonomial]

end FRegularity
