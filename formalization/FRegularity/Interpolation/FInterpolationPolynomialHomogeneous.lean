module

public import FRegularity.Interpolation.FInterpolationPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous interpolation polynomials in the three-variable polynomial ring
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open scoped BigOperators

variable {A : Type u} [CommRing A]

private theorem interpolationTerm_homogeneous (t : A) {H : ℕ} (hH : 3 ≤ H)
    (b : InterpolationSystemIndex H → A) (a : InterpolationSource H) :
    (interpolationTerm t MvPolynomial.X b a : MvPolynomial (Fin 3) A).IsHomogeneous
      (9 * triangular H) := by
  let k (d : Fin 3) := interpolationPower H (interpolationSourcePoint a d)
  have hdegree : (∑ d : Fin 3, 3 * k d) = 9 * triangular H := by
    rw [Fin.sum_univ_three]
    have hsum := interpolationSourcePoint_cyclic_sum a (0 : Fin 3)
    change interpolationSourcePoint a 0 + interpolationSourcePoint a 1 +
      interpolationSourcePoint a 2 = 0 at hsum
    have h₀ := interpolationSourcePoint_lower hH a 0
    have h₁ := interpolationSourcePoint_lower hH a 1
    have h₂ := interpolationSourcePoint_lower hH a 2
    dsimp only [k, interpolationPower]
    omega
  rw [interpolationTerm, MvPolynomial.algebraMap_eq, ← hdegree]
  exact (MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun d : Fin 3 ↦ (MvPolynomial.X d ^ 3) ^ k d)
    (fun d : Fin 3 ↦ 3 * k d)
    (fun d _ ↦ (MvPolynomial.isHomogeneous_X_pow d 3).pow (k d))).C_mul _

/-- The total degree of every summand is `3U`. -/
theorem interpolationPolynomial_homogeneous (t : A) {H : ℕ} (hH : 3 ≤ H)
    (b : InterpolationSystemIndex H → A) :
    (interpolationPolynomial t MvPolynomial.X b : MvPolynomial (Fin 3) A).IsHomogeneous
      (9 * triangular H) :=
  MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun a _ ↦ interpolationTerm_homogeneous t hH b a

/-- The homogeneous polynomial of (2), with its congruence and all three ideal conditions. -/
theorem interpolation_exists_homogeneous_polynomial [IsLocalRing A] {H : ℕ} (hH : 3 ≤ H)
    {t : A} (ht : t ∈ IsLocalRing.maximalIdeal A) :
    ∃ P : MvPolynomial (Fin 3) A, P.IsHomogeneous (9 * triangular H) ∧
      P - (∏ d : Fin 3, MvPolynomial.X d) ^ (3 * triangular H) ∈
        Ideal.span {algebraMap A (MvPolynomial (Fin 3) A) t} ∧
      ∀ d, P ∈ interpolationIdeal t MvPolynomial.X d ^ (3 * triangular H + 1) ⊔
        Ideal.span {algebraMap A (MvPolynomial (Fin 3) A) t ^ interpolationCutoff H} := by
  obtain ⟨b, hb⟩ := interpolation_solve_sources hH ht
  exact ⟨interpolationPolynomial t MvPolynomial.X b,
    interpolationPolynomial_homogeneous t hH b,
    interpolationPolynomial_mod_parameter t MvPolynomial.X b,
    interpolationPolynomial_mem t hH MvPolynomial.X hb⟩

end FRegularity
