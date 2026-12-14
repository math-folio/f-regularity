import FRegularity.Koszul.FRegPaperParameterResidue
import FRegularity.Affine.TightPlusUnit
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The regular local coefficient base for the completed vertex

For any maximal ideal of a Noetherian ring, completion at that ideal
preserves its height by flatness and the closed fiber calculation. When
the number of given generators is no larger than this height, the
completion is regular local. Apply this to the polynomial parameter
subring with parameters t, X, Y, Z; no smoothness hypothesis on the
completed vertex itself is involved.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 420000

namespace FRegularity.PaperCompletedParameters
open IsLocalRing PaperPresentation PaperCM MvPolynomial

section General
variable {R : Type*} [CommRing R]

theorem ofList_rank (L : List R) : (Ideal.ofList L).spanFinrank ≤ L.length := by
  classical
  have h : {x : R | x ∈ L} = (L.toFinset : Set R) := by ext; simp
  unfold Ideal.ofList
  rw [h]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite L.toFinset.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact List.toFinset_card_le (l := L)

variable [IsNoetherianRing R] (I : Ideal R) [I.IsMaximal]

theorem local_of_maximal :
    IsLocalRing (AdicCompletion I R) := by
  have := AdicCompletion.isMaximal_map_of_le I I le_rfl I.fg_of_isNoetherianRing
  have := AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  exact isLocalRing_of_isAdicComplete_maximal (I.map (algebraMap R (AdicCompletion I R)))

theorem maximalIdeal_eq [IsLocalRing (AdicCompletion I R)] :
    maximalIdeal (AdicCompletion I R) = I.map (algebraMap R (AdicCompletion I R)) :=
  (IsLocalRing.eq_maximalIdeal
    (AdicCompletion.isMaximal_map_of_le I I le_rfl I.fg_of_isNoetherianRing)).symm

theorem dimension_of_maximal :
    ringKrullDim (AdicCompletion I R) = (I.height : WithBot ENat) := by
  let C := AdicCompletion I R
  let : IsLocalRing C := local_of_maximal I
  have hm : maximalIdeal C = I.map (algebraMap R C) := maximalIdeal_eq I
  have : (maximalIdeal C).LiesOver I :=
    ⟨Ideal.IsMaximal.eq_of_le (inferInstance : I.IsMaximal)
      (Ideal.IsPrime.ne_top (inferInstance : ((maximalIdeal C).under R).IsPrime))
      (Ideal.map_le_iff_le_comap.mp hm.ge)⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown I (maximalIdeal C)
  rw [← hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, h]

theorem regular_of_generators {n : ℕ} (ht : n ≤ I.height)
    (hg : I.spanFinrank ≤ n) :
    IsRegularLocalRing (AdicCompletion I R) ∧ ringKrullDim (AdicCompletion I R) = n := by
  let C := AdicCompletion I R
  let : IsLocalRing C := local_of_maximal I
  have he : (maximalIdeal C).spanFinrank ≤ n := by
    rw [maximalIdeal_eq I]
    exact (Ideal.spanFinrank_map_le_of_fg _ I.fg_of_isNoetherianRing).trans hg
  have hu : ((maximalIdeal C).spanFinrank : WithBot ENat) ≤ n := by exact_mod_cast he
  have hl : (n : WithBot ENat) ≤ ringKrullDim C := by
    rw [dimension_of_maximal I]
    simpa using (WithBot.coe_le_coe.mpr ht)
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le C (hu.trans hl),
    ((ringKrullDim_le_spanFinrank_maximalIdeal C).trans hu).antisymm hl⟩

end General

section CoordinateChain
variable {A : Type} [CommRing A] [IsDomain A]

private theorem constant_erase (i : Fin 3) (x : InterpolationPolynomialRing A) :
    MvPolynomial.constantCoeff (TightPlus.fiberErase i x) = MvPolynomial.constantCoeff x := by
  have h : MvPolynomial.constantCoeff.comp (TightPlus.fiberErase (K := A) i).toRingHom =
      MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro j
      by_cases h : j = i
      · simp [h]
      · simp [TightPlus.fiberErase_X_ne h]
  exact DFunLike.congr_fun h x

/-- The coordinate prime has height at least three, independently of
the coefficient dimension. -/
theorem constant_height :
    3 ≤ (RingHom.ker (constantCoeff : MvPolynomial (Fin 3) A →+* A)).height := by
  let f := (TightPlus.fiberErase (K := A) 0).toRingHom
  let g := (TightPlus.fiberErase 1).toRingHom.comp f
  let h := (constantCoeff : MvPolynomial (Fin 3) A →+* A)
  have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have hq : (RingHom.ker g).IsPrime := RingHom.ker_isPrime _
  have hr : (RingHom.ker h).IsPrime := RingHom.ker_isPrime _
  have h01 : (⊥ : Ideal (MvPolynomial (Fin 3) A)) < RingHom.ker f := by
    refine lt_of_le_not_ge bot_le fun h ↦ ?_
    have hx : X 0 ∈ RingHom.ker f := by
      change TightPlus.fiberErase (K := A) 0 (X 0) = 0
      simp
    exact X_ne_zero 0 ((Submodule.mem_bot _).mp (h hx))
  have h12 : RingHom.ker f < RingHom.ker g := by
    refine lt_of_le_not_ge ?_ fun h ↦ ?_
    · intro a ha
      change TightPlus.fiberErase 1 (f a) = 0
      rw [RingHom.mem_ker.mp ha,map_zero]
    · have hy : X 1 ∈ RingHom.ker g := by
        change TightPlus.fiberErase 1 (TightPlus.fiberErase (K := A) 0 (X 1)) = 0
        simp [TightPlus.fiberErase_X_ne (show (1 : Fin 3) ≠ 0 by decide)]
      have e := RingHom.mem_ker.mp (h hy)
      change TightPlus.fiberErase (K := A) 0 (X 1) = 0 at e
      rw [TightPlus.fiberErase_X_ne (show (1 : Fin 3) ≠ 0 by decide)] at e
      exact X_ne_zero 1 e
  have h23 : RingHom.ker g < RingHom.ker h := by
    refine lt_of_le_not_ge ?_ fun hu ↦ ?_
    · intro a ha
      have e := congrArg MvPolynomial.constantCoeff (RingHom.mem_ker.mp ha)
      change constantCoeff (TightPlus.fiberErase 1 (TightPlus.fiberErase 0 a)) =
        constantCoeff (0 : InterpolationPolynomialRing A) at e
      rw [constant_erase,constant_erase,map_zero] at e
      exact e
    · have hz : X 2 ∈ RingHom.ker h := by
        change constantCoeff (X (R := A) (2 : Fin 3)) = 0
        simp
      have e := RingHom.mem_ker.mp (hu hz)
      change TightPlus.fiberErase 1 (TightPlus.fiberErase (K := A) 0 (X 2)) = 0 at e
      rw [TightPlus.fiberErase_X_ne (show (2 : Fin 3) ≠ 0 by decide),
        TightPlus.fiberErase_X_ne (show (2 : Fin 3) ≠ 1 by decide)] at e
      exact X_ne_zero 2 e
  calc
    3 = (⊥ : Ideal (MvPolynomial (Fin 3) A)).height + 1 + 1 + 1 := by
      rw [Ideal.height_bot]; norm_num
    _ ≤ (RingHom.ker f).height + 1 + 1 := by
      gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime h01
    _ ≤ (RingHom.ker g).height + 1 := by
      gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime h12
    _ ≤ (RingHom.ker h).height := Ideal.height_add_one_le_of_lt_of_isPrime h23

end CoordinateChain

section Parameters

variable (p : ℕ) [Fact p.Prime]
local notation "A₀" => InterpolationCoefficientRing p
local notation "t₀" => interpolationCoefficientParameter p
local notation "P₀" => MvPolynomial (Fin 3) A₀
local notation "I₀" => Ideal.ofList (polynomialParameters t₀)
local notation "A₁" => AdicCompletion I₀ P₀

theorem parameter_maximal : (I₀).IsMaximal := by
  rw [← parameterAug_ker p]
  exact RingHom.ker_isMaximal_of_surjective _ (parameterAug_surjective p)

theorem parameter_height : 4 ≤ (I₀).height := by
  rw [← parameterAug_ker p]
  let h := (constantCoeff : P₀ →+* A₀)
  have hp : (RingHom.ker h).IsPrime := RingHom.ker_isPrime _
  have hq : (RingHom.ker (parameterAug p)).IsPrime := RingHom.ker_isPrime _
  have hk : RingHom.ker h < RingHom.ker (parameterAug p) := by
    refine lt_of_le_not_ge ?_ fun hu ↦ ?_
    · intro a ha
      change coefficientAug p (h a) = 0
      rw [RingHom.mem_ker.mp ha,map_zero]
    · have ht : C t₀ ∈ RingHom.ker (parameterAug p) := by
        rw [RingHom.mem_ker,parameterAug_constant,← RingHom.mem_ker,
          coefficientAug_ker,coefficientMaximal_eq_t]
        exact Ideal.subset_span (Set.mem_singleton _)
      have e := RingHom.mem_ker.mp (hu ht)
      change constantCoeff (C (σ := Fin 3) t₀) = 0 at e
      rw [constantCoeff_C] at e
      exact interpolationCoefficientParameter_ne_zero p e
  calc
    4 = (3 : ENat) + 1 := by norm_num
    _ ≤ (RingHom.ker h).height + 1 := by gcongr; exact constant_height
    _ ≤ _ := Ideal.height_add_one_le_of_lt_of_isPrime hk

theorem parameter_regular_dimension : IsRegularLocalRing A₁ ∧ ringKrullDim A₁ = 4 := by
  have : (I₀).IsMaximal := parameter_maximal p
  have ht : (↑(4 : ℕ) : ENat) ≤ (I₀).height := by simpa using parameter_height p
  have hg : (I₀).spanFinrank ≤ 4 := ofList_rank (polynomialParameters t₀)
  simpa using regular_of_generators I₀ ht hg

theorem parameter_regular : IsRegularLocalRing A₁ := (parameter_regular_dimension p).1

theorem parameter_dimension : ringKrullDim A₁ = 4 := (parameter_regular_dimension p).2

end Parameters
end FRegularity.PaperCompletedParameters
