import FRegularity.Localization.FRegPaperQuotient
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 220000

namespace FRegularity.PaperTorus
open MvPolynomial
noncomputable section
universe u
variable {A : Type u} [CommRing A] (t : A)
local notation "Bₚ" => interpolationAlgebra t
local notation "sₚ" => fiberSmallGenerator t

def torusDenominator : Bₚ := sₚ 0*sₚ 1*sₚ 2

theorem large_crossed (i : Fin 3) :
    sₚ (i+1)*sₚ (i+1+1)*fiberLargeGenerator t i =
      (sₚ (i+1+1))^3 - (algebraMap A Bₚ t)*(sₚ i)^3 +
        (algebraMap A Bₚ t)^2*(sₚ (i+1))^3 := by
  apply Subtype.ext
  change fiberSmallPolynomial (i+1)*fiberSmallPolynomial (i+1+1)*fiberLargePolynomial t i =
    (fiberSmallPolynomial (i+1+1))^3 - MvPolynomial.C t*(fiberSmallPolynomial i)^3 +
      (MvPolynomial.C t)^2*(fiberSmallPolynomial (i+1))^3
  fin_cases i <;>
    simp [fiberSmallPolynomial,fiberLargePolynomial,interpolationDelta,Fin.prod_univ_three] <;> ring

theorem torusDenominator_eq_witness : torusDenominator t = interpolationWitness t := by
  apply Subtype.ext
  change fiberSmallPolynomial 0 * fiberSmallPolynomial 1 * fiberSmallPolynomial 2 =
    (interpolationDelta (A := A))^4
  simp only [fiberSmallPolynomial,interpolationDelta,Fin.prod_univ_three]
  ring

#print axioms torusDenominator_eq_witness
#print axioms large_crossed
end
end FRegularity.PaperTorus
