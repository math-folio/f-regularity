module

public import FRegularity.Construction.FRegPaperSpecialFiberStrong
import all FRegularity.Construction.FSixGenerators

/-! The integral six generators lift every admissible monomial at t=0. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace FRegularity.PaperSpecialFiber
open MvPolynomial

/-- The exact coefficient reduction of the lift is the specified monomial
with coefficient one. -/
theorem parameterReduction_lifts_monomial {A : Type*} [CommRing A]
    (t : A) (a : Fin 3 →₀ ℕ) (ha : GoodExponent a) :
    ∃ b : interpolationAlgebra t,
      MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t})) b.val = monomial a 1 := by
  obtain ⟨n,hd,hineq⟩ := ha
  obtain ⟨g,hg,hmap⟩ := lift_good t n (a 0) (a 1) (a 2)
    ((interpolationCyclicDegree a 0).symm.trans hd) (hineq 0) (hineq 1) (hineq 2)
  have hgb := mem_interpolationAlgebra_of_piece (interpolationSix_pow_le t n hg)
  refine ⟨⟨g,hgb⟩,hmap.trans ?_⟩
  symm
  simp only [X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  exact congrArg (fun m : Fin 3 →₀ ℕ ↦ monomial m (1 : A ⧸ Ideal.span {t}))
    (Finsupp.ext fun i ↦ by fin_cases i <;> simp)

end FRegularity.PaperSpecialFiber

#print axioms FRegularity.PaperSpecialFiber.parameterReduction_lifts_monomial
