import FRegularity.Completion.FRegPaperCompletedParameters
import FRegularity.Completion.FRegPaperGradedDomain
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# The four-variable formal power series base

The completed polynomial parameter subring is canonically isomorphic
to the formal power series ring in four variables over the prime field.
The equivalence sends the variables to t, X, Y, Z in that order. We
compare both completions in the same localization at the maximal ideal;
no structure theorem for complete local rings is needed.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 480000

namespace FRegularity.PaperSeriesBase
open IsLocalRing Excellence.DomainCompletion PaperPresentation MvPolynomial

section Completion
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem completion_at_prime_apply (I : Ideal R) [I.IsMaximal]
    [IsLocalization.AtPrime S I] [IsLocalRing S] (x : R) :
    completionLocalizationEquiv (B := S) I (algebraMap R (AdicCompletion I R) x) =
      algebraMap S (AdicCompletion (maximalIdeal S) S) (algebraMap R S x) :=
  completionMap_algebraMap I _ _ (comparison_max (B := S) I) x

theorem completion_of_disjoint_localization (M : Submonoid R) [IsLocalization M S]
    (I : Ideal R) [I.IsMaximal] (J : Ideal S) [J.IsMaximal]
    (hc : J.comap (algebraMap R S) = I) :
    ∃ e : AdicCompletion I R ≃+* AdicCompletion J S,
      ∀ x : R, e (algebraMap R (AdicCompletion I R) x) =
        algebraMap S (AdicCompletion J S) (algebraMap R S x) := by
  subst I
  let T := Localization.AtPrime J
  have : IsLocalization.AtPrime T (J.comap (algebraMap R S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T J
  let f := completionLocalizationEquiv (B := T) (J.comap (algebraMap R S))
  let g := completionLocalizationEquiv (B := T) J
  refine ⟨f.trans g.symm, fun x ↦ ?_⟩
  apply g.injective
  rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  dsimp only [f,g]
  rw [completion_at_prime_apply,completion_at_prime_apply]
  rw [IsScalarTower.algebraMap_apply R S T]

end Completion

section Variables
variable {k : Type} [Field k]

theorem variables_ker (σ : Type) :
    RingHom.ker (constantCoeff : MvPolynomial σ k →+* k) = idealOfVars σ k := by
  let J := idealOfVars σ k
  let q := Ideal.Quotient.mk J
  have he : (q.comp C).comp constantCoeff = q := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i
      have h : q (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self i))
      simp [h]
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [← he, RingHom.comp_apply, RingHom.mem_ker.mp hx,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (by simp)

theorem variables_maximal (σ : Type) : (idealOfVars σ k).IsMaximal := by
  rw [← variables_ker]
  exact RingHom.ker_isMaximal_of_surjective _ (fun a ↦ ⟨C a,by simp⟩)

noncomputable def splitT (k : Type) [Field k] :
    MvPolynomial (Fin 4) k ≃+* MvPolynomial (Fin 3) (Polynomial k) :=
  ((MvPolynomial.renameEquiv k (_root_.finSuccEquiv 3)).trans
    (MvPolynomial.optionEquivRight k (Fin 3))).toRingEquiv

theorem splitT_zero : splitT k (X 0) = C Polynomial.X := by
  simp [splitT]

theorem splitT_succ (i : Fin 3) : splitT k (X i.succ) = X i := by
  simp [splitT]

end Variables

section Coordinates

variable {k : Type} [Field k] (A : Type) [CommRing A] [Algebra (Polynomial k) A]
local notation "D₀" => MvPolynomial (Fin 4) k
local notation "D₁" => MvPolynomial (Fin 3) (Polynomial k)
local notation "P" => MvPolynomial (Fin 3) A
local notation "T" => algebraMap (Polynomial k) A Polynomial.X
local notation "V" => idealOfVars (Fin 4) k
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Invert any multiplicative set of univariate coefficient polynomials,
provided the four-variable origin survives as the chosen closed point. -/
theorem series_coordinates (M : Submonoid (Polynomial k)) [IsLocalization M A]
    (J : Ideal P) [J.IsMaximal] (h₀ : C T ∈ J) (h : ∀ i : Fin 3, X i ∈ J) :
    ∃ e : MvPowerSeries (Fin 4) k ≃+* AdicCompletion J P,
      e (MvPowerSeries.X 0) = algebraMap P (AdicCompletion J P) (C T) ∧
      (∀ i : Fin 3, e (MvPowerSeries.X i.succ) =
        algebraMap P (AdicCompletion J P) (X i)) ∧
      (∀ a : k, e (MvPowerSeries.C a) =
        algebraMap P (AdicCompletion J P) (C (algebraMap (Polynomial k) A (Polynomial.C a)))) := by
  let : Algebra D₀ P :=
    ((algebraMap D₁ P).comp (splitT k).toRingHom).toAlgebra
  let M' := M.map (C (σ := Fin 3))
  have : IsLocalization (M'.map (splitT k).symm) P :=
    IsLocalization.isLocalization_of_base_ringEquiv M' P (splitT k).symm
  have v₀ : algebraMap D₀ P (X 0) = C T := by
    change algebraMap D₁ P (splitT k (X 0)) = _
    rw [splitT_zero, MvPolynomial.algebraMap_def, MvPolynomial.map_C]
  have vi (i : Fin 3) : algebraMap D₀ P (X i.succ) = X i := by
    change algebraMap D₁ P (splitT k (X i.succ)) = _
    rw [splitT_succ, MvPolynomial.algebraMap_def, MvPolynomial.map_X]
  have vc (a : k) : algebraMap D₀ P (C a) = C (algebraMap (Polynomial k) A (Polynomial.C a)) := by
    change algebraMap D₁ P (splitT k (C a)) = _
    rw [MvPolynomial.algebraMap_def]
    simp [splitT]
  have hv : (V).IsMaximal := variables_maximal _
  have huv : V ≤ J.comap (algebraMap D₀ P) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change algebraMap D₀ P (X i) ∈ J
    cases i using Fin.cases with
    | zero => rw [v₀]; exact h₀
    | succ j => rw [vi]; exact h j
  have hc : J.comap (algebraMap D₀ P) = V :=
    (hv.eq_of_le (Ideal.IsPrime.ne_top (inferInstance : (J.comap (algebraMap D₀ P)).IsPrime))
      huv).symm
  obtain ⟨e,he⟩ := completion_of_disjoint_localization (M'.map (splitT k).symm) V J hc
  let f := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 4) k).toRingEquiv
  have hf (x : D₀) : f (x : MvPowerSeries (Fin 4) k) =
      algebraMap D₀ (AdicCompletion V D₀) x := MvPowerSeries.toAdicCompletion_coe x
  refine ⟨f.trans e,?_,?_,?_⟩
  · rw [RingEquiv.trans_apply,← MvPolynomial.coe_X,hf,he,v₀]
  · intro i; rw [RingEquiv.trans_apply,← MvPolynomial.coe_X,hf,he,vi]
  · intro a; rw [RingEquiv.trans_apply,← MvPolynomial.coe_C,hf,he,vc]

end Coordinates

section Parameters
variable (p : ℕ) [Fact p.Prime]
local notation "A₀" => InterpolationCoefficientRing p
local notation "t₀" => interpolationCoefficientParameter p
local notation "P₀" => MvPolynomial (Fin 3) A₀
local notation "I₀" => Ideal.ofList (PaperCM.polynomialParameters t₀)
local notation "A₁" => AdicCompletion I₀ P₀

/-- Literal coordinate-preserving identification of the parameter
completion with the four-variable formal power series base of §10. -/
theorem parameter_series :
    ∃ e : MvPowerSeries (Fin 4) (ZMod p) ≃+* A₁,
      e (MvPowerSeries.X 0) = AdicCompletion.of I₀ P₀ (C t₀) ∧
      (∀ i : Fin 3, e (MvPowerSeries.X i.succ) = AdicCompletion.of I₀ P₀ (X i)) ∧
      (∀ a : ZMod p, e (MvPowerSeries.C a) =
        AdicCompletion.of I₀ P₀ (C (algebraMap (Polynomial (ZMod p)) A₀ (Polynomial.C a)))) := by
  have : (I₀).IsMaximal := PaperCompletedParameters.parameter_maximal p
  have ht : C t₀ ∈ I₀ := Ideal.subset_span (by simp [PaperCM.polynomialParameters])
  have hx : ∀ i : Fin 3, X i ∈ I₀ := by
    intro i
    apply Ideal.subset_span
    fin_cases i <;> simp [PaperCM.polynomialParameters]
  exact series_coordinates A₀ (interpolationCoefficientPrime p).primeCompl I₀ ht hx

end Parameters

end FRegularity.PaperSeriesBase
