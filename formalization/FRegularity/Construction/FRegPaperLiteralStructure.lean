import FRegularity.Construction.FRegPaperFreeBasis
import FRegularity.Completion.FRegPaperGradedCubicQuotient
import FRegularity.Localization.FRegPaperCubicIsoClosed
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Exact coefficient independence and locality statements in §2 of the paper. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 120000
namespace FRegularity.PaperLiteralStructure

open scoped FRegularity.PaperFreeBasis

/-- The actual three large generators are algebraically independent over the
coefficient-local ring `𝔽_p[t]_(t)`, as in the structure proposition of §2. -/
theorem large_algebraicIndependent (p : ℕ) [Fact p.Prime] :
    AlgebraicIndependent (InterpolationCoefficientRing p)
      (fiberLargeGenerator (interpolationCoefficientParameter p)) := by
  let t := interpolationCoefficientParameter p
  let b := PaperFreeBasis.interpolationPaperBasis t
    (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)
  have hunit : b 0 = (1 : ↥(interpolationAlgebra t)) := by
    change PaperFreeBasis.interpolationPaperBasis t _ _ 0 = _
    rw [PaperFreeBasis.interpolationPaperBasis_apply]
    rfl
  change Function.Injective (MvPolynomial.aeval (fiberLargeGenerator t))
  intro f g h
  have heq : f • b 0 = g • b 0 := by
    simpa only [hunit, Algebra.smul_def, mul_one, PaperFreeBasis.qAlgebraMap] using h
  have hc := congrArg (fun z ↦ b.repr z 0) heq
  simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] using hc

/-- The exact unlocalized interpolation quotient `B/I` is a local ring.
The marked cubic presentations identify it with the corresponding proper
quotient of the local vertex ring `R`. -/
theorem graded_cubic_quotient_isLocalRing (p : ℕ) [Fact p.Prime] :
    IsLocalRing (interpolationAlgebra (interpolationCoefficientParameter p) ⧸
      fiberIdeal (interpolationCoefficientParameter p)) := by
  let A := InterpolationCoefficientRing p
  let t := interpolationCoefficientParameter p
  let B := ↥(interpolationAlgebra t)
  let I : Ideal B := fiberIdeal t
  let C₀ := PaperQuotientIso.cubicIdeal A
  let C := Polynomial A ⧸ C₀
  obtain ⟨eB, _⟩ := PaperQuotientIso.interpolation_graded_cubic_quotient p
  obtain ⟨eR, _⟩ := PaperQuotientIso.interpolation_closed_cubic_quotient p
  have heval : C₀ ≤ RingHom.ker (Polynomial.evalRingHom (0 : A)) := by
    apply Ideal.span_le.mpr
    intro y hy
    have hy' : y = (Polynomial.X : Polynomial A)^3 := hy
    apply RingHom.mem_ker.mpr
    simp [hy']
  have hC : C₀ ≠ ⊤ := by
    intro h
    rw [h] at heval
    exact (RingHom.ker_ne_top (Polynomial.evalRingHom (0 : A))) (top_unique heval)
  let : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr hC
  let : Nontrivial (B ⧸ I) := eB.injective.nontrivial
  let e := eR.symm.trans eB
  let q := Ideal.Quotient.mk (R := InterpolationClosedRing p)
    (interpolationVertexFiberIdeal (interpolationCoefficientParameter p))
  let f := e.toRingEquiv.toRingHom.comp q
  exact IsLocalRing.of_surjective' f (e.surjective.comp Ideal.Quotient.mk_surjective)

#print axioms large_algebraicIndependent
#print axioms graded_cubic_quotient_isLocalRing

end FRegularity.PaperLiteralStructure
