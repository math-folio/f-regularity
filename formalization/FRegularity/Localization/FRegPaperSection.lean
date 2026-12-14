module

public import FRegularity.Foundations.FRegularity
public import FRegularity.Construction.FSixGenerators
public import FRegularity.Localization.FRegPaperQuotient
public import FRegularity.Completion.FRegPaperCubicSection

/-! The radical of the original section and exact order of X² at the vertex. -/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperPrecision

open IsLocalRing

set_option backward.isDefEq.respectTransparency false in
/-- Specialization to the actual algebra before completion. -/
theorem vertex_section {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] {t : A} (ht : t ≠ 0)
    (hm : t ∈ maximalIdeal A) (hgen : maximalIdeal A = Ideal.span {t}) :
    maximalIdeal (InterpolationVertexRing t) ≤
        (interpolationVertexFiberIdeal t ⊔ Ideal.span {interpolationVertexParameter t}).radical ∧
    ∀ h : ℕ, interpolationVertexParameter t ^ h * interpolationVertexLargeGenerator t ^ 2 ∉
      interpolationVertexFiberIdeal t ⊔ (Ideal.span {interpolationVertexParameter t}) ^ (h + 1) := by
  have hM : ∀ u ∈ (interpolationVertex t).primeCompl,
      MvPolynomial.constantCoeff (u : InterpolationPolynomialRing A) ≠ 0 := by
    intro u hu hz
    apply hu
    change MvPolynomial.constantCoeff (u : InterpolationPolynomialRing A) ∈ maximalIdeal A
    simp [hz]
  have ht1 : t ≠ 1 := fun h1 => by simp [h1] at hm
  exact cubic_section (A := A) (B := interpolationAlgebra t) (R := InterpolationVertexRing t)
    (fiberIdeal t) (interpolationVertex t).primeCompl t ht hgen
    (interpolationVertexParameter_mem_maximalIdeal hm) (fiberLargeGenerator t 0)
    (PaperAudit.fiber_class_cube_zero t)
    (fiber_coeff_mul_large_sq_not_mem_mapped_ideal t ht ht1
      (interpolationPiece_one_le_span ht hm) (interpolationVertex t).primeCompl
      (InterpolationVertexRing t) hM)
    (PaperAudit.fiber_three_terms_of_six t (PaperAudit.six_gen_local ht hm))

theorem coefficient_maximalIdeal_eq (p : ℕ) [Fact p.Prime] :
    maximalIdeal (InterpolationCoefficientRing p) = Ideal.span {interpolationCoefficientParameter p} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  change (Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p)))).map
    (algebraMap (Polynomial (ZMod p)) (InterpolationCoefficientRing p)) = _
  rw [Ideal.map_span, Set.image_singleton]
  rfl

theorem closed_parameter_radical (p : ℕ) [Fact p.Prime] :
    let t := interpolationCoefficientParameter p
    maximalIdeal (InterpolationClosedRing p) ≤
      (interpolationVertexFiberIdeal t ⊔ Ideal.span {interpolationVertexParameter t}).radical :=
  (vertex_section (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (coefficient_maximalIdeal_eq p)).1

theorem closed_separation_exact (p : ℕ) [Fact p.Prime] :
    let t := interpolationCoefficientParameter p
    ∀ h : ℕ, interpolationVertexParameter t ^ h * interpolationVertexLargeGenerator t ^ 2 ∉
      interpolationVertexFiberIdeal t ⊔ (Ideal.span {interpolationVertexParameter t}) ^ (h + 1) :=
  (vertex_section (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (coefficient_maximalIdeal_eq p)).2

end FRegularity.PaperPrecision
