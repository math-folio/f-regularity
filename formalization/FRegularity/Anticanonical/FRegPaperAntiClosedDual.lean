import FRegularity.Anticanonical.FRegPaperAntiRelativeDual
import FRegularity.Completion.FRegPaperCompletedParameters
import FRegularity.Koszul.FRegPaperParameters
import FRegularity.Koszul.FRegPaperCanonicalApplication
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Algebra

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000
namespace FRegularity.PaperAnti
open PaperCompletedParameters PaperCM PaperParameters PaperPresentation
open PaperCanonicalIdeal PaperFreeBasis PaperDual IsLocalRing
open scoped FRegularity.PaperFreeBasis

theorem active_localization_regular {P : Type} [CommRing P] [IsNoetherianRing P]
    (I : Ideal P) [I.IsMaximal] (A : Type) [CommRing A] [Algebra P A]
    [IsLocalRing A] [IsLocalization.AtPrime A I] (hh : 4 ≤ I.height) (hg : I.spanFinrank ≤ 4) :
    IsRegularLocalRing A ∧ ringKrullDim A = 4 := by
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing I.primeCompl A inferInstance
  have h : (maximalIdeal A).spanFinrank ≤ 4 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I A]
    exact (Ideal.spanFinrank_map_le_of_fg _ I.fg_of_isNoetherianRing).trans hg
  have hu : ((maximalIdeal A).spanFinrank : WithBot ENat) ≤ 4 := by exact_mod_cast h
  have hl : (4 : WithBot ENat) ≤ ringKrullDim A := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height I A]
    simpa using WithBot.coe_le_coe.mpr hh
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hu.trans hl),
    ((ringKrullDim_le_spanFinrank_maximalIdeal A).trans hu).antisymm hl⟩

theorem action_from_localization {P B : Type} [CommRing P] [CommRing B] [Algebra P B]
    (I : Ideal P) [I.IsMaximal] (A R : Type) [CommRing A] [CommRing R]
    [Algebra P A] [Algebra B R] [IsLocalization.AtPrime A I]
    [IsLocalization (Algebra.algebraMapSubmonoid B I.primeCompl) R] :
    ∃ _ : Algebra P R, ∃ _ : Algebra A R, IsScalarTower P B R ∧ IsScalarTower P A R := by
  let F := (algebraMap B R).comp (algebraMap P B)
  have hu : ∀ s : I.primeCompl, IsUnit (F s.val) := by
    intro s
    let y : Algebra.algebraMapSubmonoid B I.primeCompl := ⟨_,s.val,s.property,rfl⟩
    exact IsLocalization.map_units R y
  let aP := F.toAlgebra
  let aA := (IsLocalization.lift (S := A) hu).toAlgebra
  let : Algebra P R := aP
  let : Algebra A R := aA
  refine ⟨aP,aA,IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,?_⟩
  exact IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq (S := A) hu r).symm

theorem localized_ambient_canonical {P B : Type} [CommRing P] [IsNoetherianRing P]
    [CommRing B] [Algebra P B] (I : Ideal P) [I.IsMaximal] (M : Ideal B) [M.IsMaximal]
    (R : Type) [CommRing R] [Algebra B R] [IsLocalization.AtPrime R M]
    (J : Ideal B) (e : Module.Basis (Fin 7) P B) (d : PaperDual.IdealDual P B J)
    (h : (I.map (algebraMap P B)).radical = M) (hh : 4 ≤ I.height) (hg : I.spanFinrank ≤ 4) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra P A) (_ : Algebra A R),
      IsLocalization I.primeCompl A ∧ IsRegularLocalRing A ∧ ringKrullDim A = 4 ∧
      Nonempty (Module.Basis (Fin 7) A R) ∧ Nonempty (PaperDual.IdealDual A R
        (J.map (algebraMap B R))) := by
  let : Module.Finite P B := Module.Finite.of_basis e
  let : IsLocalization (Algebra.algebraMapSubmonoid B I.primeCompl) R :=
    radical_localization I M h R
  let A := Localization.AtPrime I
  obtain ⟨u,v,h₁,h₂⟩ := action_from_localization (B := B) I A R
  have hreg := active_localization_regular I A hh hg
  exact ⟨A,inferInstance,inferInstance,v,inferInstance,hreg.1,hreg.2,
    ⟨e.localizationLocalization A I.primeCompl R⟩,
    localize_dual I.primeCompl A R J e d⟩

variable (p : ℕ) [Fact p.Prime]
local notation "A₀" => InterpolationCoefficientRing p
local notation "t₀" => interpolationCoefficientParameter p
local notation "P₀" => MvPolynomial (Fin 3) A₀
local notation "I₀" => Ideal.ofList (polynomialParameters t₀)
local notation "B₀" => interpolationAlgebra t₀
local notation "R₀" => InterpolationClosedRing p
local notation "M₀" => interpolationVertex t₀
local notation "J₀" => Ideal.span (Set.range (fiberSmallGenerator t₀))

local instance activeParameterMaximal : (I₀).IsMaximal := parameter_maximal p

theorem closed_relative_canonical :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra P₀ A) (_ : Algebra A R₀),
      IsLocalization (I₀).primeCompl A ∧ IsRegularLocalRing A ∧ ringKrullDim A = 4 ∧
      Nonempty (Module.Basis (Fin 7) A R₀) ∧
      Nonempty (PaperDual.IdealDual A R₀ ((J₀).map (@algebraMap B₀ R₀ _ _ OreLocalization.instAlgebra))) := by
  have ht := interpolationCoefficientParameter_ne_zero p
  have hm := interpolationCoefficientParameter_mem_maximalIdeal p
  obtain ⟨d⟩ := closedExplicitIdealDual t₀ ht hm
  exact @localized_ambient_canonical P₀ B₀ inferInstance inferInstance inferInstance (qAction t₀)
    I₀ (parameter_maximal p) M₀ (interpolationVertex_isMaximal t₀)
    R₀ inferInstance OreLocalization.instAlgebra (Localization.isLocalization (M := (M₀).primeCompl))
    J₀ (interpolationPaperBasis t₀ ht hm) d
    (parameterImage_radical t₀ ht hm (coefficientMaximal_eq_t p))
    (parameter_height p) (ofList_rank (polynomialParameters t₀))

end FRegularity.PaperAnti
