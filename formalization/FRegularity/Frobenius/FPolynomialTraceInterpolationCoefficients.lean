module

public import FRegularity.Frobenius.FPolynomialTrace
public import FRegularity.Frobenius.FPolynomialTraceLocalization

/-!
# Frobenius projections with a coefficient-ring map

A projection can divide the exponent after removing its fixed residue, and
apply an inverse Frobenius-linear map to the corresponding coefficient.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial

universe u v

variable {σ : Type u} {A : Type v} [CommRing A]

private theorem projectionIndex_injective (q : ℕ) (hq : 0 < q) (a : σ →₀ ℕ) :
    Function.Injective (fun b : σ →₀ ℕ => q • b + a) := by
  intro b c h
  exact Finsupp.ext fun i =>
    Nat.mul_left_cancel hq (congrArg (fun d : σ →₀ ℕ => d i) (add_right_cancel h))

/-- Read the coefficient at exponent `q • b + a` through `ψ` as the output
coefficient at exponent `b`. -/
noncomputable def polynomialProjectionWithCoefficients
    (q : ℕ) (hq : 0 < q) (a : σ →₀ ℕ) (ψ : A →+ A) :
    MvPolynomial σ A →+ MvPolynomial σ A :=
  let coeffs : MvPolynomial σ A ≃+ ((σ →₀ ℕ) →₀ A) := AddMonoidAlgebra.coeffAddEquiv
  coeffs.symm.toAddMonoidHom.comp ((Finsupp.mapRange.addMonoidHom ψ).comp
    ((Finsupp.comapDomain.addMonoidHom (projectionIndex_injective q hq a)).comp
      coeffs.toAddMonoidHom))

@[simp]
theorem coeff_polynomialProjectionWithCoefficients (q : ℕ) (hq : 0 < q)
    (a b : σ →₀ ℕ) (ψ : A →+ A) (f : MvPolynomial σ A) :
    (polynomialProjectionWithCoefficients q hq a ψ f).coeff b =
      ψ (f.coeff (q • b + a)) := by
  exact congrArg ψ (Finsupp.comapDomain_apply ..)

private theorem projectionIndex_le_iff {q : ℕ} {a b s : σ →₀ ℕ}
    (ha : ∀ i, a i < q) : q • s ≤ q • b + a ↔ s ≤ b := by
  constructor
  · intro h i
    by_contra! hi
    have hqi : q * s i ≤ q * b i + a i := h i
    have hmul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hmul
    exact (not_lt_of_ge (hmul.trans hqi)) (Nat.add_lt_add_left (ha i) _)
  · exact fun h i => (Nat.mul_le_mul_left q (h i)).trans (Nat.le_add_right ..)

/-- The exponent projection is inverse Frobenius-linear whenever the
coefficient map is inverse Frobenius-linear. -/
theorem isFrobeniusInverseLinear_polynomialProjectionWithCoefficients
    {p : ℕ} [ExpChar A p] (e : ℕ) (a : σ →₀ ℕ) (ha : ∀ i, a i < p ^ e)
    {ψ : A →+ A} (hψ : IsFrobeniusInverseLinear p e ψ) :
    IsFrobeniusInverseLinear p e
      (polynomialProjectionWithCoefficients (p ^ e) (expChar_pow_pos A p e) a ψ) := by
  intro r f
  induction r using MvPolynomial.induction_on' with
  | monomial s c =>
      rw [monomial_pow, smul_eq_mul]
      apply MvPolynomial.ext
      intro b
      simp only [coeff_polynomialProjectionWithCoefficients, coeff_monomial_mul',
        projectionIndex_le_iff ha]
      split_ifs with hs
      · rw [tsub_eq_of_eq_add (show p ^ e • b + a =
          (p ^ e • (b - s) + a) + p ^ e • s from
          calc
            _ = p ^ e • ((b - s) + s) + a :=
              congrArg (fun d => p ^ e • d + a) (tsub_add_cancel_of_le hs).symm
            _ = _ := by rw [nsmul_add, add_right_comm])]
        exact hψ c _
      · exact map_zero ψ
  | add r₁ r₂ h₁ h₂ =>
      have hpow : (r₁ + r₂) ^ (p ^ e) = r₁ ^ (p ^ e) + r₂ ^ (p ^ e) :=
        (iterateFrobenius (MvPolynomial σ A) p e).map_add r₁ r₂
      rw [hpow, add_mul, map_add, h₁, h₂, add_smul]

/-- Evaluate the projection on a monomial in the selected residue class. -/
theorem polynomialProjectionWithCoefficients_monomial
    (q : ℕ) (hq : 0 < q) (a b : σ →₀ ℕ) (ψ : A →+ A) (c : A) :
    polynomialProjectionWithCoefficients q hq a ψ (monomial (q • b + a) c) =
      monomial b (ψ c) := by
  classical
  apply MvPolynomial.ext
  intro d
  simp only [coeff_polynomialProjectionWithCoefficients, coeff_monomial,
    (projectionIndex_injective q hq a).eq_iff, apply_ite ψ, map_zero]

section Univariate

variable {p : ℕ} [Fact p.Prime]

private noncomputable def univariateEquiv :
    MvPolynomial PUnit.{1} (ZMod p) ≃ₐ[ZMod p] Polynomial (ZMod p) :=
  MvPolynomial.uniqueAlgEquiv (ZMod p) PUnit.{1}

/-- The one-variable Frobenius trace expressed on ordinary polynomials. -/
noncomputable def univariateFrobeniusTrace (p : ℕ) [Fact p.Prime] (e : ℕ) :
    Polynomial (ZMod p) →+ Polynomial (ZMod p) :=
  (univariateEquiv (p := p)).toRingEquiv.toAddEquiv.toAddMonoidHom.comp
    ((polynomialFrobeniusTrace (σ := PUnit.{1}) e).comp
      (univariateEquiv (p := p)).symm.toRingEquiv.toAddEquiv.toAddMonoidHom)

theorem isFrobeniusInverseLinear_univariateFrobeniusTrace (e : ℕ) :
    IsFrobeniusInverseLinear p e (univariateFrobeniusTrace p e) := by
  intro r f
  let E := univariateEquiv (p := p)
  let T := polynomialFrobeniusTrace (σ := PUnit.{1}) (p := p) e
  change E (T (E.symm (r ^ (p ^ e) * f))) = r * E (T (E.symm f))
  have h := isFrobeniusInverseLinear_polynomialFrobeniusTrace (σ := PUnit.{1}) (p := p) e
  rw [map_mul E.symm, map_pow E.symm, h (E.symm r) (E.symm f), smul_eq_mul,
    map_mul, AlgEquiv.apply_symm_apply]

theorem univariateFrobeniusTrace_X_pow (e : ℕ) :
    univariateFrobeniusTrace p e (Polynomial.X ^ (p ^ e - 1)) = 1 := by
  let E := univariateEquiv (p := p)
  let T := polynomialFrobeniusTrace (σ := PUnit.{1}) (p := p) e
  change E (T (E.symm (Polynomial.X ^ (p ^ e - 1)))) = 1
  have hX : E (X PUnit.unit) = Polynomial.X := by
    change MvPolynomial.eval₂ Polynomial.C (fun _ : PUnit => Polynomial.X) (X PUnit.unit) = _
    exact MvPolynomial.eval₂_X _ _ _
  have h := polynomialFrobeniusTrace_prod_X (p := p) (σ := PUnit.{1}) e
  rw [Fintype.prod_unique] at h
  rw [map_pow, E.symm_apply_eq.mpr hX.symm, h, map_one]

variable (A) [Algebra (Polynomial (ZMod p)) A]
  (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A]

/-- The one-variable trace localized to the coefficient ring. -/
noncomputable def localizedUnivariateFrobeniusTrace (e : ℕ) : A →+ A :=
  localizeFrobeniusInverseLinear (S := A) (M := M)
    (isFrobeniusInverseLinear_univariateFrobeniusTrace (p := p) e)

theorem isFrobeniusInverseLinear_localizedUnivariateFrobeniusTrace (e : ℕ) :
    IsFrobeniusInverseLinear p e (localizedUnivariateFrobeniusTrace A M e) :=
  isFrobeniusInverseLinear_localize
    (isFrobeniusInverseLinear_univariateFrobeniusTrace (p := p) e)

theorem localizedUnivariateFrobeniusTrace_X_pow (e : ℕ) :
    localizedUnivariateFrobeniusTrace A M e
      (algebraMap (Polynomial (ZMod p)) A Polynomial.X ^ (p ^ e - 1)) = 1 := by
  rw [← map_pow, localizedUnivariateFrobeniusTrace,
    localizeFrobeniusInverseLinear_algebraMap, univariateFrobeniusTrace_X_pow, map_one]

end Univariate

end FRegularity
