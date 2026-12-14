import FRegularity.Koszul.FRegPaperCanonicalPairing
import FRegularity.Koszul.FRegPaperCanonicalGenericBasis

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000

namespace FRegularity.PaperCanonicalIdeal
open MvPolynomial FRegularity.PaperFreeBasis
open scoped FRegularity.PaperFreeBasis
noncomputable section
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
variable (t : A)
local notation "Qₚ" => MvPolynomial (Fin 3) A
local notation "Bₚ" => interpolationAlgebra t
local notation "aₚ" => fiberSmallGenerator t 0
local notation "bₚ" => fiberSmallGenerator t 1
local notation "cₚ" => fiberSmallGenerator t 2

theorem smallIdeal_fiber_generators :
    smallIdeal aₚ bₚ cₚ = Ideal.span (Set.range (fiberSmallGenerator t)) := by
  have h : (![aₚ,bₚ,cₚ] : Fin 3 → Bₚ) = fiberSmallGenerator t := by
    funext i
    fin_cases i <;> rfl
  rw [smallIdeal,h]

theorem explicitIdealDual_of_ambientBasis (heta : IsUnit (1+t^3))
    (E : Module.Basis (Fin 7) Qₚ Bₚ)
    (hE : ∀ i, E i = basisVals aₚ bₚ cₚ i) :
    Nonempty (PaperDual.IdealDual Qₚ Bₚ (Ideal.span (Set.range (fiberSmallGenerator t)))) := by
  rw [← smallIdeal_fiber_generators]
  obtain ⟨u,hu⟩ := heta
  let v : A := ↑u⁻¹
  have hv : v*(1+t^3) = 1 := by
    change (↑u⁻¹ : A)*(1+t^3) = 1
    rw [←hu,Units.inv_mul]
  have hv0 : v ≠ 0 := Units.ne_zero u⁻¹
  have h0 : E.coord 0 (1:Bₚ) = 1 := by
    have hh : E 0 = (1:Bₚ) := hE 0
    have he : E.coord 0 (E 0) = 1 := by simp [Module.Basis.coord_apply,Finsupp.single_apply]
    exact (congrArg (E.coord 0) hh.symm).trans he
  have h1 : E.coord 0 aₚ = 0 := by
    have hh : E 1 = aₚ := hE 1
    have he : E.coord 0 (E 1) = 0 := by simp [Module.Basis.coord_apply,Finsupp.single_apply]
    exact (congrArg (E.coord 0) hh.symm).trans he
  have h2 : E.coord 0 bₚ = 0 := by
    have hh : E 2 = bₚ := hE 2
    have he : E.coord 0 (E 2) = 0 := by simp [Module.Basis.coord_apply,Finsupp.single_apply]
    exact (congrArg (E.coord 0) hh.symm).trans he
  have h3 : E.coord 0 cₚ = 0 := by
    have hh : E 3 = cₚ := hE 3
    have he : E.coord 0 (E 3) = 0 := by simp [Module.Basis.coord_apply,Finsupp.single_apply]
    exact (congrArg (E.coord 0) hh.symm).trans he
  have hnonzero : E.coord 0 (aₚ*bₚ*cₚ) ≠ 0 := by
    rw [cubic_normal t v hv]
    simp only [map_add,map_smul,h0,h1,h2,h3,smul_eq_mul,mul_one,mul_zero,add_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.C_ne_zero.mpr
      (pow_ne_zero _ hv0)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)
  let V := idealBasisAux aₚ bₚ cₚ _ _ _ _ _ _
    (quadA_normal t v hv) (quadB_normal t v hv) (quadC_normal t v hv) E hE hnonzero
  have hV (i : Fin 7) : V i = idealVec aₚ bₚ cₚ i :=
    idealBasisAux_apply aₚ bₚ cₚ _ _ _ _ _ _
      (quadA_normal t v hv) (quadB_normal t v hv) (quadC_normal t v hv) E hE hnonzero i
  exact ⟨canonicalIdealDual_of_basis aₚ bₚ cₚ E V hE hV _ _ _ _ _ _
    (quadA_normal t v hv) (quadB_normal t v hv) (quadC_normal t v hv)⟩


theorem closedExplicitIdealDual (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    Nonempty (PaperDual.IdealDual Qₚ Bₚ (Ideal.span (Set.range (fiberSmallGenerator t)))) :=
  explicitIdealDual_of_ambientBasis t (eta_isUnit t hm)
    (interpolationPaperBasis t ht hm) (interpolationPaperBasis_apply t ht hm)

variable {K : Type u} [Field K] [Algebra A K] [IsLocalization.Away t K]
local notation "tₖ" => algebraMap A K t
local notation "Qₖ" => MvPolynomial (Fin 3) K
local notation "Bₖ" => interpolationAlgebra tₖ

theorem genericExplicitIdealDual (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (hi : Function.Injective (algebraMap A K)) :
    Nonempty (PaperDual.IdealDual Qₖ Bₖ (Ideal.span (Set.range (fiberSmallGenerator tₖ)))) := by
  obtain ⟨E,hE⟩ := generic_basis_exists (K := K) t ht hm hi
  have hη := (eta_isUnit t hm).map (algebraMap A K)
  simp only [map_add,map_one,map_pow] at hη
  exact explicitIdealDual_of_ambientBasis tₖ hη E hE

#print axioms explicitIdealDual_of_ambientBasis
#print axioms closedExplicitIdealDual
#print axioms genericExplicitIdealDual
end
end FRegularity.PaperCanonicalIdeal
