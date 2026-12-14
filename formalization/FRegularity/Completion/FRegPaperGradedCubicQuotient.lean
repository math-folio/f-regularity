module
public import FRegularity.Localization.FRegPaperCubicIso
public import FRegularity.Localization.FRegPaperQuotient
public import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericContainment
public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000
namespace FRegularity.PaperQuotientIso
/-- The marked cubic quotient at the original graded algebra, before any
localization of the coefficient ring or the vertex. -/
theorem interpolation_graded_cubic_quotient (p : ℕ) [Fact p.Prime] :
    let A := InterpolationCoefficientRing p
    let t := interpolationCoefficientParameter p
    ∃ e : (Polynomial A ⧸ cubicIdeal A) ≃ₐ[A] (interpolationAlgebra t ⧸ fiberIdeal t),
      e (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk (fiberIdeal t) (fiberLargeGenerator t 0) := by
  let A := InterpolationCoefficientRing p
  let t := interpolationCoefficientParameter p
  let B := interpolationAlgebra t
  let I := fiberIdeal t
  let q := Ideal.Quotient.mk I
  let x := q (fiberLargeGenerator t 0)
  have hg := PaperAudit.six_gen_local (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)
  have hreg (a : A) (h : algebraMap A (B ⧸ I) a * x^2 = 0) : a = 0 := by
    let s := algebraMap A B a
    have hs : s * (fiberLargeGenerator t 0)^2 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (s * (fiberLargeGenerator t 0)^2) = 0
      rw [map_mul,map_pow]
      have he : q s = algebraMap A (B ⧸ I) a :=
        (IsScalarTower.algebraMap_apply A B (B ⧸ I) a).symm
      rw [he]
      exact h
    have e := WeakLocus.multiplier (interpolationCoefficientParameter_ne_zero p) (RingHom.id A)
      Function.injective_id (interpolationCoefficientParameter_mem_maximalIdeal p) s hs
    have eq : WeakLocus.coeff t s = 0 := RingHom.mem_ker.mp e
    exact (WeakLocus.coeff_base t a).symm.trans eq
  have hnil : x^3 = 0 := PaperAudit.fiber_class_cube_zero t
  exact ⟨_, cubic_quotient_equiv_X x hnil (fun _ _ _ ↦ cubic_three_terms_unique x hnil hreg)
    (PaperAudit.fiber_three_terms_of_six t hg)⟩

#print axioms interpolation_graded_cubic_quotient

end FRegularity.PaperQuotientIso
