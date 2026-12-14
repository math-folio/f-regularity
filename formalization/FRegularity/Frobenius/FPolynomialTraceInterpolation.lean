module

public import FRegularity.Interpolation.FInterpolationPolynomialTrace
public import FRegularity.Frobenius.FPolynomialTraceInterpolationCoefficients
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The localized trace required by the interpolation construction

For the three outer variables the trace selects the top residue exponents.
On the coefficients it applies the localized one-variable trace.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial

universe u

variable {A : Type u} [CommRing A] {p : ℕ} [ExpChar A p]

local notation "S" => InterpolationPolynomialRing A

/-- The top residue projection in the three outer variables, with the
specified Frobenius trace on the coefficient ring. -/
noncomputable def interpolationTraceFromCoefficients
    (p e : ℕ) [ExpChar A p] (ψ : A →+ A) : S →+ S :=
  polynomialProjectionWithCoefficients (p ^ e) (expChar_pow_pos A p e)
    (frobeniusTopExponent p e) ψ

private theorem interpolationTopExponent_degree (p e : ℕ) :
    (frobeniusTopExponent p e : Fin 3 →₀ ℕ).degree = 3 * (p ^ e - 1) := by
  rw [Finsupp.degree_eq_sum]
  simp

private theorem interpolationTraceFromCoefficients_homogeneous (e N : ℕ) (ψ : A →+ A)
    (f : S) (hf : f.IsHomogeneous (p ^ e * N + 3 * (p ^ e - 1))) :
    (interpolationTraceFromCoefficients p e ψ f).IsHomogeneous N := by
  intro b hb
  have hin : f.coeff (p ^ e • b + frobeniusTopExponent p e) ≠ 0 := by
    intro h
    apply hb
    simp only [interpolationTraceFromCoefficients,
      coeff_polynomialProjectionWithCoefficients, h, map_zero]
  have hdeg : (p ^ e • b + frobeniusTopExponent p e).degree = p ^ e * N + 3 * (p ^ e - 1) :=
    by_contradiction fun h => hin (hf.coeff_eq_zero h)
  rw [map_add, map_nsmul, interpolationTopExponent_degree] at hdeg
  change p ^ e * b.degree + 3 * (p ^ e - 1) = p ^ e * N + 3 * (p ^ e - 1) at hdeg
  change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) b = N
  rw [← Finsupp.degree_eq_weight_one]
  exact Nat.mul_left_cancel (expChar_pow_pos A p e) (Nat.add_right_cancel hdeg)

private theorem interpolationTraceFromCoefficients_top (e : ℕ) (t : A) (ψ : A →+ A)
    (hψ : ψ (t ^ (p ^ e - 1)) = 1) :
    interpolationTraceFromCoefficients p e ψ
      ((algebraMap A S t * interpolationDelta) ^ (p ^ e - 1)) = 1 := by
  have htop : Finsupp.indicator (Finset.univ : Finset (Fin 3)) (fun _ _ => p ^ e - 1) =
      frobeniusTopExponent p e := by
    ext i
    simp [Finsupp.indicator]
  rw [MvPolynomial.algebraMap_eq, mul_pow, ← map_pow, interpolationDelta,
    ← Finset.prod_pow, MvPolynomial.prod_X_pow, htop, C_mul_monomial, mul_one]
  unfold interpolationTraceFromCoefficients
  simpa only [nsmul_zero, zero_add, hψ, monomial_zero', C_1] using
    (polynomialProjectionWithCoefficients_monomial (p ^ e) (expChar_pow_pos A p e)
      (frobeniusTopExponent p e : Fin 3 →₀ ℕ) 0 ψ (t ^ (p ^ e - 1)))

/-- A coefficient trace normalized at the top power gives the trace used in
the three-variable homogeneous pieces. -/
theorem isInterpolationTrace_of_coefficientMap {e : ℕ} {t : A} {ψ : A →+ A}
    (hψ : IsFrobeniusInverseLinear p e ψ) (ht : ψ (t ^ (p ^ e - 1)) = 1) :
    IsInterpolationTrace p e t (interpolationTraceFromCoefficients p e ψ) :=
  ⟨isFrobeniusInverseLinear_polynomialProjectionWithCoefficients e (frobeniusTopExponent p e)
      (fun i => by
        rw [frobeniusTopExponent_apply]
        exact Nat.sub_lt (expChar_pow_pos A p e) Nat.one_pos) hψ,
    fun N f h => interpolationTraceFromCoefficients_homogeneous e N ψ f h,
    interpolationTraceFromCoefficients_top e t ψ ht⟩

variable [Fact p.Prime] [Algebra (Polynomial (ZMod p)) A]

/-- The concrete trace on the three-variable ring with coefficients in a
localization of the one-variable prime-field polynomial ring. -/
noncomputable def interpolationTracePolynomialLocalization
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A] (e : ℕ) : S →+ S :=
  interpolationTraceFromCoefficients p e (localizedUnivariateFrobeniusTrace A M e)

theorem isInterpolationTrace_polynomialLocalization
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A] (e : ℕ) :
    IsInterpolationTrace p e (algebraMap (Polynomial (ZMod p)) A Polynomial.X)
      (interpolationTracePolynomialLocalization M e) :=
  isInterpolationTrace_of_coefficientMap
    (isFrobeniusInverseLinear_localizedUnivariateFrobeniusTrace A M e)
    (localizedUnivariateFrobeniusTrace_X_pow A M e)

/-- At every Frobenius exponent there exists an interpolation trace over
the localized coefficient ring. -/
theorem interpolationTrace_of_polynomialLocalization
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A] (e : ℕ) :
    ∃ φ : S →+ S, IsInterpolationTrace p e (algebraMap (Polynomial (ZMod p)) A Polynomial.X) φ :=
  ⟨_, isInterpolationTrace_polynomialLocalization M e⟩

section AtX

variable (p : ℕ) [Fact p.Prime]

local notation "P" => (Ideal.span (Set.singleton (Polynomial.X : Polynomial (ZMod p))))
local instance : Ideal.IsPrime P := Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X
local notation "Aₓ" => Localization.AtPrime P
local notation "Sₓ" => InterpolationPolynomialRing Aₓ

/-- The concrete trace exists for the manuscript's coefficient ring
`(ZMod p)[X]_(X)`, with no separate characteristic assumption. -/
theorem interpolationTrace_at_X :
    ∃ trace : ℕ → Sₓ →+ Sₓ, ∀ e,
      IsInterpolationTrace p e (algebraMap (Polynomial (ZMod p)) Aₓ Polynomial.X) (trace e) := by
  let := expChar_of_injective_algebraMap
    (IsLocalization.injective Aₓ (Ideal.primeCompl_le_nonZeroDivisors P)) p
  exact ⟨interpolationTracePolynomialLocalization (Ideal.primeCompl P),
    isInterpolationTrace_polynomialLocalization (Ideal.primeCompl P)⟩

end AtX

end FRegularity
