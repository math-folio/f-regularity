module

public import FRegularity.Localization.FNonmembershipGrading
public import FRegularity.Interpolation.FInterpolationPolynomialFinal
import FRegularity.Construction.FSixGenerators
import Mathlib.RingTheory.Localization.Submodule

/-!
# Nonmembership after localization at the vertex
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial

universe u v

variable {A : Type u} [CommRing A] [IsDomain A]

/-- A nonzero scalar multiple of `X^2` survives modulo `I` in any localization
whose denominators have nonzero constant coefficient. -/
theorem fiber_coeff_mul_large_sq_not_mem_mapped_ideal
    (t : A) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hspan : interpolationPiece t 1 ≤ Submodule.span A
      (Set.range (fiberSmallPolynomial (K := A)) ∪ Set.range (fiberLargePolynomial t)))
    (M : Submonoid (interpolationAlgebra t)) (L : Type v) [CommRing L]
    [Algebra (interpolationAlgebra t) L] [IsLocalization M L]
    (hM : ∀ g ∈ M, constantCoeff (g : InterpolationPolynomialRing A) ≠ 0)
    (r : A) (hr : r ≠ 0) :
    algebraMap (interpolationAlgebra t) L
      (algebraMap A (interpolationAlgebra t) r * fiberLargeGenerator t 0 ^ 2) ∉
        Ideal.map (algebraMap (interpolationAlgebra t) L) (fiberIdeal t) := by
  intro h
  obtain ⟨g, hg, hgI⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M L _ _).mp h
  have h0 := fiber_constantCoeff_eq_zero_of_mul_large_sq_mem_ideal t ht ht1 hspan
    (g * algebraMap A (interpolationAlgebra t) r) (by simpa only [mul_assoc] using hgI)
  apply mul_ne_zero (hM g hg) hr
  change constantCoeff ((interpolationAlgebra t).val
    (g * algebraMap A (interpolationAlgebra t) r)) = 0 at h0
  rw [map_mul, map_mul] at h0
  have hr' : constantCoeff ((interpolationAlgebra t).val
      (algebraMap A (interpolationAlgebra t) r)) = r := by
    change constantCoeff (algebraMap A (InterpolationPolynomialRing A) r) = r
    simp
  rwa [hr'] at h0

/-- Every `t^j X^2` remains outside the extended ideal at the closed vertex. -/
theorem fiber_parameter_mul_large_sq_not_mem_mapped_ideal [IsNoetherianRing A] [IsLocalRing A]
    (t : A) (ht : t ≠ 0) (htm : t ∈ IsLocalRing.maximalIdeal A)
    (j : ℕ) :
    interpolationVertexParameter t ^ j *
      (algebraMap (interpolationAlgebra t) (InterpolationVertexRing t)
        (fiberLargeGenerator t 0)) ^ 2 ∉
      Ideal.map (algebraMap (interpolationAlgebra t) (InterpolationVertexRing t)) (fiberIdeal t) := by
  have ht1 : t ≠ 1 := fun h ↦ by simp [h] at htm
  have hM : ∀ g ∈ (interpolationVertex t).primeCompl,
      constantCoeff (g : InterpolationPolynomialRing A) ≠ 0 := by
    intro g hg hz
    apply hg
    change constantCoeff (g : InterpolationPolynomialRing A) ∈ IsLocalRing.maximalIdeal A
    simp [hz]
  simpa only [map_mul, map_pow, interpolationVertexParameter] using
    fiber_coeff_mul_large_sq_not_mem_mapped_ideal t ht ht1 (interpolationPiece_one_le_span ht htm)
      (interpolationVertex t).primeCompl (InterpolationVertexRing t) hM
      (t ^ j) (pow_ne_zero _ ht)

/-- The manuscript's `t^j X^2` nonmembership at the vertex in prime characteristic. -/
theorem fiber_closed_parameter_mul_large_sq_not_mem_mapped_ideal (p : ℕ) [Fact p.Prime] (j : ℕ) :
    let t := interpolationCoefficientParameter p
    let B := interpolationAlgebra t
    let R := InterpolationClosedRing p
    interpolationVertexParameter t ^ j * (algebraMap B R (fiberLargeGenerator t 0)) ^ 2 ∉
      Ideal.map (algebraMap B R) (fiberIdeal t) :=
  fiber_parameter_mul_large_sq_not_mem_mapped_ideal _
    (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) j

end FRegularity
