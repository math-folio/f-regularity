module

public import FRegularity.Frobenius.FPolynomialTraceInterpolation
public import FRegularity.Frobenius.FPolynomialTraceAwayLocalized
public import Mathlib.FieldTheory.Perfect

/-!
# Interpolation over perfect fields

At a fixed Frobenius exponent, multiply the coefficient selected by the
projection by its inverse, then take its unique Frobenius root. This gives
both the splitting needed for strong F-regularity and the normalized trace
on the parameter ring.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.WeakLocus

open MvPolynomial

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

private theorem coefficientProjection {σ : Type} (e : ℕ) (a : σ →₀ ℕ) (ψ : k →+ k)
    (f : MvPolynomial σ k) (hD : ∀ i, f.degreeOf i < p ^ e) :
    polynomialProjectionWithCoefficients (p ^ e) (expChar_pow_pos k p e) a ψ f =
      C (ψ (f.coeff a)) :=
  MvPolynomial.ext _ _ fun b =>
    (coeff_polynomialProjectionWithCoefficients _ _ _ b _ _).trans <|
      (eq_or_ne b 0).elim (fun hb => by simp [hb]) (fun hb =>
        let ⟨i, hi⟩ := Finsupp.ne_iff.mp hb
        have hq : p ^ e ≤ (p ^ e • b + a) i :=
          (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)).trans (Nat.le_add_right ..)
        have hz := notMem_support_iff.mp (notMem_support_of_degreeOf_lt i ((hD i).trans_le hq))
        (congrArg ψ hz).trans ((map_zero ψ).trans (coeff_C_of_ne_zero hb _).symm))

variable [PerfectRing k p]

/-- A splitting can be chosen at a prescribed exponent once that power is larger
than every partial degree. -/
private theorem splitPolynomial {σ : Type} (e : ℕ) (f : MvPolynomial σ k)
    (hf : f ≠ 0) (hD : ∀ i, f.degreeOf i < p ^ e) :
    ∃ φ : MvPolynomial σ k →+ MvPolynomial σ k, IsFrobeniusInverseLinear p e φ ∧ φ f = 1 :=
  let ⟨a, ha⟩ := exists_coeff_ne_zero hf
  let E := iterateFrobeniusEquiv k p e
  let ψ := E.symm.toAddMonoidHom.comp (AddMonoidHom.mulLeft (f.coeff a)⁻¹)
  have hψ : IsFrobeniusInverseLinear p e ψ := fun r z =>
    show E.symm ((f.coeff a)⁻¹ * (E r * z)) = r * E.symm ((f.coeff a)⁻¹ * z) from by
      rw [mul_left_comm, map_mul, RingEquiv.symm_apply_apply]
  have hnorm : ψ (f.coeff a) = 1 :=
    (congrArg E.symm (inv_mul_cancel₀ ha)).trans (map_one E.symm)
  ⟨_, isFrobeniusInverseLinear_polynomialProjectionWithCoefficients e a
      (fun i => (monomial_le_degreeOf i (mem_support_iff.mpr ha)).trans_lt (hD i)) hψ,
    (coefficientProjection e a ψ f hD).trans ((congrArg C hnorm).trans (map_one C))⟩

private theorem perfectPolynomial {σ : Type} [Finite σ] :
    StronglyFRegular p (MvPolynomial σ k) :=
  fun f hf =>
    let := Fintype.ofFinite σ
    let D := Finset.univ.sup fun i : σ => f.degreeOf i
    have he : D + 1 < p ^ (D + 1) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    ⟨D + 1, Nat.succ_pos D, splitPolynomial (D + 1) f hf (fun i =>
      ((Finset.le_sup (f := fun i => f.degreeOf i) (Finset.mem_univ i)).trans
        (Nat.le_succ D)).trans_lt he)⟩

private theorem tracePolynomial (e : ℕ) :
    ∃ ψ : Polynomial k →+ Polynomial k,
      IsFrobeniusInverseLinear p e ψ ∧ ψ (Polynomial.X ^ (p ^ e - 1)) = 1 :=
  let E := uniqueAlgEquiv k PUnit.{1}
  have hX : E (X PUnit.unit) = Polynomial.X := MvPolynomial.eval₂_X _ _ _
  let ⟨φ, hφ, htop⟩ := splitPolynomial (p := p) e
    ((X PUnit.unit : MvPolynomial PUnit.{1} k) ^ (p ^ e - 1))
    (pow_ne_zero _ (X_ne_zero _)) (fun
      | .unit => (degreeOf_X_self_pow _ _).trans_lt
          (Nat.sub_lt (expChar_pow_pos k p e) Nat.one_pos))
  ⟨E.toRingEquiv.toAddMonoidHom.comp (φ.comp E.symm.toRingEquiv.toAddMonoidHom),
    fun r f => show E (φ (E.symm (r ^ (p ^ e) * f))) = r * E (φ (E.symm f)) from by
      rw [map_mul E.symm, map_pow E.symm, hφ (E.symm r) (E.symm f), smul_eq_mul,
        map_mul, AlgEquiv.apply_symm_apply],
    show E (φ (E.symm (Polynomial.X ^ (p ^ e - 1)))) = 1 from by
      rw [map_pow, E.symm_apply_eq.mpr hX.symm, htop, map_one]⟩

variable {A : Type} [CommRing A] [ExpChar A p] [Algebra (Polynomial k) A]

/-- The top residue trace exists after any localization of the parameter ring. -/
theorem perfectTrace (M : Submonoid (Polynomial k)) [IsLocalization M A] (e : ℕ) :
    ∃ φ : InterpolationPolynomialRing A →+ InterpolationPolynomialRing A,
      IsInterpolationTrace p e (algebraMap (Polynomial k) A Polynomial.X) φ :=
  let ⟨ψ, hψ, hX⟩ := tracePolynomial (k := k) (p := p) e
  ⟨_, isInterpolationTrace_of_coefficientMap
    (isFrobeniusInverseLinear_localize (S := A) (M := M) hψ) (by
      rw [← map_pow, localizeFrobeniusInverseLinear_algebraMap, hX, map_one])⟩

/-- The ambient polynomial ring is strongly F-regular over this localization. -/
theorem perfectStrong (M : Submonoid (Polynomial k)) [IsLocalization M A] :
    StronglyFRegular p (InterpolationPolynomialRing A) :=
  let E : MvPolynomial (Fin 3 ⊕ PUnit.{1}) k ≃ₐ[k] MvPolynomial (Fin 3) (Polynomial k) :=
    (sumAlgEquiv k (Fin 3) PUnit.{1}).trans
      (mapAlgEquiv (Fin 3) (uniqueAlgEquiv k PUnit.{1}))
  let := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := Polynomial k) (S := A)
  stronglyFRegular_localization (M.map (C (σ := Fin 3)))
    (stronglyFRegular_of_ringEquiv E.toRingEquiv perfectPolynomial)

end FRegularity.WeakLocus
