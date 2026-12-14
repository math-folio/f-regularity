import FRegularity.Construction.FRegPaperPresentation
import FRegularity.Koszul.FRegPaperParameters

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 350000

namespace FRegularity.PaperPresentation
open MvPolynomial FRegularity.PaperFreeBasis
open scoped FRegularity.PaperFreeBasis
noncomputable section
variable {A : Type*} [CommRing A] [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
variable (t : A)
local notation "Qₚ" => MvPolynomial (Fin 3) A
local notation "Pₚ" => MvPolynomial (Fin 3) Qₚ
local notation "Fₚ" => MvPolynomial (Fin 3 ⊕ Fin 3) A
local notation "Bₚ" => interpolationAlgebra t
local notation "eₚ" => MvPolynomial.sumAlgEquiv A (Fin 3) (Fin 3)

/-- The exact presentation with all six indeterminates in one polynomial ring. -/
def sixVariableEval : Fₚ →+* Bₚ :=
  (presEval t).toRingHom.comp (eₚ).toRingHom

def sixVariableRelations : Fin 4 → Fₚ :=
  fun i ↦ (eₚ).symm (definingRelations t i)

def sixVariableIdeal : Ideal Fₚ := Ideal.span (Set.range (sixVariableRelations t))

theorem sixVariableEval_left (i : Fin 3) :
    sixVariableEval t (MvPolynomial.X (.inl i)) = fiberSmallGenerator t i := by
  change presEval t (eₚ (MvPolynomial.X (.inl i))) = _
  rw [MvPolynomial.sumAlgEquiv_X_inl,presEval_X]

theorem sixVariableEval_right (i : Fin 3) :
    sixVariableEval t (MvPolynomial.X (.inr i)) = fiberLargeGenerator t i := by
  change presEval t (eₚ (MvPolynomial.X (.inr i))) = _
  rw [MvPolynomial.sumAlgEquiv_X_inr]
  change presEval t (algebraMap Qₚ Pₚ (MvPolynomial.X i)) = _
  rw [AlgHom.commutes]
  exact PaperParameters.algebraMap_qvar t i

theorem map_sixVariableIdeal :
    (sixVariableIdeal t).map (eₚ).toRingHom = relationIdeal t := by
  rw [sixVariableIdeal,Ideal.map_span,← Set.range_comp,relationIdeal]
  congr 1
  ext i
  simp [Function.comp_apply, sixVariableRelations]

theorem ker_sixVariableEval_eq (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    RingHom.ker (sixVariableEval t) = sixVariableIdeal t := by
  rw [sixVariableEval,← RingHom.comap_ker,ker_presEval_eq t ht hm,← map_sixVariableIdeal t]
  let f : Fₚ →+* Pₚ := (eₚ).toRingHom
  change Ideal.comap f (Ideal.map f (sixVariableIdeal t)) = sixVariableIdeal t
  rw [Ideal.comap_map_of_surjective f (eₚ).surjective,← RingHom.ker_eq_comap_bot]
  rw [(RingHom.injective_iff_ker_eq_bot f).mp (eₚ).injective,sup_bot_eq]

def sixVariablePresentation (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    Fₚ ⧸ sixVariableIdeal t ≃+* Bₚ :=
  (Ideal.quotientEquiv (sixVariableIdeal t) (relationIdeal t) (eₚ).toRingEquiv
     (map_sixVariableIdeal t).symm).trans (exactPresentation t ht hm).toRingEquiv

#print axioms sixVariableEval_left
#print axioms sixVariableEval_right
#print axioms ker_sixVariableEval_eq
#print axioms sixVariablePresentation
end
end FRegularity.PaperPresentation
