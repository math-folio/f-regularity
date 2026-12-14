module

public import FRegularity.Interpolation.FInterpolationPolynomialHomogeneous
public import FRegularity.Interpolation.FInterpolationValues

/-!
# The Frobenius multiplier from the interpolation polynomial

This connects (2) to the degree, precision and witness congruence of §4.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open scoped BigOperators

variable {A : Type u} [CommRing A]

/-- The product of the three polynomial variables. -/
@[expose] noncomputable def interpolationDelta : MvPolynomial (Fin 3) A :=
  ∏ d : Fin 3, MvPolynomial.X d

theorem interpolationDelta_mem_ideal (t : A) (d : Fin 3) :
    (interpolationDelta : MvPolynomial (Fin 3) A) ∈ interpolationIdeal t MvPolynomial.X d := by
  have h := Finset.dvd_prod_of_mem (MvPolynomial.X (R := A)) (Finset.mem_univ d)
  exact Ideal.mem_of_dvd _ h (Ideal.subset_span (by simp))

theorem interpolationDelta_homogeneous :
    (interpolationDelta : MvPolynomial (Fin 3) A).IsHomogeneous 3 := by
  simpa [interpolationDelta, Fin.sum_univ_three] using MvPolynomial.IsHomogeneous.prod
      (Finset.univ : Finset (Fin 3)) MvPolynomial.X (fun _ ↦ 1)
      (fun d _ ↦ MvPolynomial.isHomogeneous_X (R := A) d)

theorem interpolation_multiplier_homogeneous {P : MvPolynomial (Fin 3) A}
    {ell H q : ℕ} (hP : P.IsHomogeneous (9 * triangular H))
    (hfit : ell * (3 * triangular H + 4) ≤ q - 1) :
    (interpolationMultiplier P interpolationDelta ell (3 * triangular H) q).IsHomogeneous
      (3 * (q - 1) - 12 * ell) := by
  have hmul : ell * (3 * triangular H + 4) = (3 * triangular H) * ell + 4 * ell := by ring
  have hdeg :
      (9 * triangular H) * ell + 3 * (q - 1 - ell * (3 * triangular H + 4)) =
        3 * (q - 1) - 12 * ell := by
    have h : (9 * triangular H) * ell = 3 * ((3 * triangular H) * ell) := by ring
    omega
  rw [← hdeg, interpolationMultiplier]
  exact (hP.pow ell).mul (interpolationDelta_homogeneous.pow _)

/-- The precision and homogeneity of the multiplier at every sufficiently large `q`,
including the input congruence that normalizes every `j < q`. -/
theorem exists_interpolation_multiplier [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) {ell M : ℕ} (hell : 0 < ell) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∃ G : MvPolynomial (Fin 3) A,
      4 * ell < q ∧
      G.IsHomogeneous (3 * (q - 1) - 12 * ell) ∧
      (∀ d, G ∈ interpolationIdeal t MvPolynomial.X d ^ (q - 1 - 3 * ell) ⊔
        Ideal.span {algebraMap A (MvPolynomial (Fin 3) A) t ^ (M * q)}) ∧
      (∀ j < q,
        let tS := algebraMap A (MvPolynomial (Fin 3) A) t
        let K := Ideal.span {tS ^ q}
        Ideal.Quotient.mk K (tS ^ (q - 1 - j) * G * (tS ^ j * (interpolationDelta ^ 4) ^ ell)) =
          Ideal.Quotient.mk K ((tS * interpolationDelta) ^ (q - 1))) := by
  obtain ⟨Q, hQ⟩ := exists_interpolation_parameters (M := M) hell
  refine ⟨Q, fun q hq ↦ ?_⟩
  obtain ⟨H, hH, hfit, hprecision⟩ := hQ q hq
  obtain ⟨P, hPdeg, hPmod, hPmem⟩ := interpolation_exists_homogeneous_polynomial hH ht
  let U := 3 * triangular H
  let G := interpolationMultiplier P interpolationDelta ell U q
  have hell' : 4 * ell < q := by
    have h₁ : 4 * ell ≤ ell * (3 * triangular H + 4) := by
      simpa only [mul_comm 4 ell] using Nat.mul_le_mul_left ell (show 4 ≤ 3 * triangular H + 4 by omega)
    omega
  refine ⟨G, hell', interpolation_multiplier_homogeneous hPdeg hfit, ?_, ?_⟩
  · intro d
    exact interpolation_multiplier_mem (interpolationDelta_mem_ideal t d) (hPmem d) hfit hprecision
  · intro j hj
    exact interpolation_witness_input_mod_t_pow hfit hj (Ideal.Quotient.eq.mpr hPmod)

end FRegularity
