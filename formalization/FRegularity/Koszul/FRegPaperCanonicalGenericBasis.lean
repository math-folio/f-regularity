import FRegularity.Construction.FRegPaperFreeBasis
import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericWitness
import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericField
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Module

set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000

namespace FRegularity.PaperCanonicalIdeal
open MvPolynomial FRegularity.PaperFreeBasis
open scoped FRegularity.PaperFreeBasis
noncomputable section
universe u
variable {A K : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
  [CommRing K] [Algebra A K]
variable (t : A) [IsLocalization.Away t K]
local notation "Q₀" => MvPolynomial (Fin 3) A
local notation "Q₁" => MvPolynomial (Fin 3) K
local notation "B₀" => interpolationAlgebra t
local notation "s₀" => algebraMap A K t
local notation "B₁" => interpolationAlgebra s₀
local notation "D₀" => Submonoid.map (MvPolynomial.C (σ := Fin 3)) (Submonoid.powers t)

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem q_baseChange_commutes :
    (interpolationBaseChange (algebraMap A K) t).comp (algebraMap Q₀ B₀) =
      (algebraMap Q₁ B₁).comp (algebraMap Q₀ Q₁) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,MvPolynomial.algebraMap_def,MvPolynomial.map_C]
    simp only [qAlgebraMap,MvPolynomial.aeval_C,interpolationBaseChange_algebraMap]
    exact (MvPolynomial.aeval_C _ _).symm
  · intro i
    simp only [RingHom.comp_apply,MvPolynomial.algebraMap_def,MvPolynomial.map_X]
    simp only [qAlgebraMap,MvPolynomial.aeval_X,interpolationBaseChange_large]
    exact (MvPolynomial.aeval_X _ _).symm

theorem q_image_denominators :
    Algebra.algebraMapSubmonoid B₀ D₀ = Submonoid.powers (algebraMap A B₀ t) := by
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
    refine ⟨n,?_⟩
    change (algebraMap A B₀ t)^n = algebraMap Q₀ B₀ (MvPolynomial.C (t^n))
    rw [qAlgebraMap,MvPolynomial.aeval_C,map_pow]
  · rintro ⟨n,rfl⟩
    refine ⟨MvPolynomial.C (t^n),⟨t^n,⟨n,rfl⟩,rfl⟩,?_⟩
    change algebraMap Q₀ B₀ (MvPolynomial.C (t^n)) = (algebraMap A B₀ t)^n
    rw [qAlgebraMap,MvPolynomial.aeval_C,map_pow]

/-- The same ordered rank-seven basis on the actual localized generic fibre. -/
theorem generic_basis_exists (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (hi : Function.Injective (algebraMap A K)) :
    ∃ e : Module.Basis (Fin 7) Q₁ B₁,
      ∀ i, e i = basisVals (fiberSmallGenerator s₀ 0) (fiberSmallGenerator s₀ 1)
        (fiberSmallGenerator s₀ 2) i := by
  let F := interpolationBaseChange (algebraMap A K) t
  letI hB : Algebra B₀ B₁ := F.toAlgebra
  letI hQ : Algebra Q₀ B₁ := (F.comp (algebraMap Q₀ B₀)).toAlgebra
  letI hSM : SMul B₀ B₁ := hB.toSMul
  letI : IsScalarTower Q₀ B₀ B₁ := @IsScalarTower.of_algebraMap_eq Q₀ B₀ B₁ _ _ _
    (qAction t) hB hQ (fun _ ↦ rfl)
  letI : IsScalarTower Q₀ Q₁ B₁ := IsScalarTower.of_algebraMap_eq fun a ↦
    DFunLike.congr_fun (q_baseChange_commutes (K := K) t) a
  let : IsLocalization D₀ Q₁ := MvPolynomial.isLocalization _ _
  let : IsLocalization (Algebra.algebraMapSubmonoid B₀ D₀) B₁ := by
    rw [q_image_denominators]
    exact interpolationAlgebra_isLocalization (t := t) hi
  let E := (interpolationPaperBasis t ht hm).localizationLocalization Q₁ D₀ B₁
  refine ⟨E,fun i ↦ ?_⟩
  rw [Module.Basis.localizationLocalization_apply,interpolationPaperBasis_apply]
  change F (basisVals (fiberSmallGenerator t 0) (fiberSmallGenerator t 1)
    (fiberSmallGenerator t 2) i) = _
  fin_cases i <;> simp [basisVals,F,interpolationBaseChange_small]

#print axioms q_baseChange_commutes
#print axioms generic_basis_exists
end
end FRegularity.PaperCanonicalIdeal
