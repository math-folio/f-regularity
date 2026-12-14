module

public import FRegularity.Interpolation.FInterpolationIntersection
public import FRegularity.Interpolation.FInterpolationPolynomialQuotient

/-!
# Saturation of the interpolation algebra for the parameter

Regular scalars cancel in each cyclic ideal power. Homogeneous decomposition
then gives cancellation in the graded subalgebra.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open MvPolynomial

variable {A : Type u} [CommRing A]

local notation "S" => InterpolationPolynomialRing A

private theorem algebra_homogeneousComponent {t : A} {f : S}
    (hf : f ∈ interpolationAlgebra t) (N : ℕ) :
    homogeneousComponent N f ∈ (if 4 ∣ N then interpolationPiece t (N / 4) else ⊥) := by
  classical
  let U := if 4 ∣ N then interpolationPiece t (N / 4) else ⊥
  have h : (⨆ n, interpolationPiece t n) ≤ U.comap (homogeneousComponent N) := by
    apply iSup_le
    intro n u hu
    change homogeneousComponent N u ∈ U
    rw [homogeneousComponent_of_mem (mem_interpolationPiece.mp hu).1]
    by_cases hN : N = 4 * n
    · subst N
      simpa [U] using hu
    · rw [ite_eq_right hN]
      exact Submodule.zero_mem _
  exact h hf

/-- Cancellation in the algebra for any regular coefficient in the base ring. -/
theorem interpolationAlgebra_cancel_smul {t c : A}
    (hc : ∀ a : A, c * a = 0 → a = 0) {f : S} (hf : c • f ∈ interpolationAlgebra t) :
    f ∈ interpolationAlgebra t := by
  rw [← MvPolynomial.sum_homogeneousComponent f]
  apply (interpolationAlgebra t).toSubmodule.sum_mem
  intro N _
  have hcomp := algebra_homogeneousComponent hf N
  rw [LinearMap.map_smul] at hcomp
  by_cases hN : 4 ∣ N
  · rw [ite_eq_left hN, mem_interpolationPiece] at hcomp
    obtain ⟨n, rfl⟩ := hN
    have hdiv : 4 * n / 4 = n := by omega
    rw [hdiv] at hcomp
    apply mem_interpolationAlgebra_of_piece (n := n)
    rw [mem_interpolationPiece]
    exact ⟨homogeneousComponent_isHomogeneous _ _, fun d ↦
      interpolationIdeal_cancel_smul hc d n _ (hcomp.2 d)⟩
  · rw [ite_eq_right hN, Submodule.mem_bot] at hcomp
    have hz : homogeneousComponent N f = 0 := by
      ext e
      apply hc
      simpa [coeff_smul] using congrArg (fun p : S ↦ p.coeff e) hcomp
    rw [hz]
    exact (interpolationAlgebra t).zero_mem

private theorem pow_mul_cancel_zero {t : A}
    (ht : ∀ a : A, t * a = 0 → a = 0) (M : ℕ) (a : A) (ha : t ^ M * a = 0) : a = 0 := by
  induction M with
  | zero => simpa using ha
  | succ M ih =>
    rw [pow_succ', mul_assoc] at ha
    exact ih (ht _ ha)

/-- The coefficient-thickening kernel on the graded algebra is its own
parameter power ideal, as required in Lemma 1. -/
theorem interpolationSaturation {t : A}
    (ht : ∀ a : A, t * a = 0 → a = 0) (M : ℕ) : InterpolationSaturation t M := by
  unfold InterpolationSaturation
  ext f
  change Ideal.Quotient.mk (interpolationParameterIdeal t M) (f : S) = 0 ↔ f ∈ _
  rw [Ideal.Quotient.eq_zero_iff_mem, interpolationParameterIdeal, interpolationAdicIdeal,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, hg⟩
    have hmem : (t ^ M) • g ∈ interpolationAlgebra t := by
      rw [Algebra.smul_def, map_pow, ← hg]
      exact f.property
    have hgB := interpolationAlgebra_cancel_smul (pow_mul_cancel_zero ht M) hmem
    refine ⟨⟨g, hgB⟩, Subtype.ext ?_⟩
    exact hg
  · rintro ⟨g, hg⟩
    exact ⟨g, congrArg Subtype.val hg⟩

end FRegularity
