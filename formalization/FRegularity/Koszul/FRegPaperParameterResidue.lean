import FRegularity.Construction.FRegPaperPrimeResidue
import FRegularity.Construction.FRegPaperCM
import Mathlib.Tactic.FinCases

/-! The residue augmentation of the four-parameter polynomial subring. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FRegularity.PaperPresentation
open IsLocalRing MvPolynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]
local notation "Aₚ" => InterpolationCoefficientRing p
local notation "tₚ" => interpolationCoefficientParameter p
local notation "Qₚ" => MvPolynomial (Fin 3) Aₚ
local notation "Iₚ" => Ideal.span (Set.singleton tₚ)

noncomputable def coeffPrimeFieldMap : ZMod p →+* ResidueField Aₚ := by
  let _ : CharP Aₚ p := (expChar_prime_iff Aₚ (Fact.out : p.Prime)).mp inferInstance
  exact (residue Aₚ).comp (ZMod.castHom (dvd_refl p) Aₚ)

theorem coeffPrimeFieldMap_surjective : Function.Surjective (coeffPrimeFieldMap p) := by
  intro x
  obtain ⟨n,hn⟩ := (FRegularity.PaperFree.coefficient_prime_residue p).nat_surjective x
  exact ⟨n,(map_natCast (coeffPrimeFieldMap p) n).trans hn⟩

noncomputable def coefficientResidueEquiv : ResidueField Aₚ ≃+* ZMod p :=
  (RingEquiv.ofBijective (coeffPrimeFieldMap p) ⟨(coeffPrimeFieldMap p).injective,
    coeffPrimeFieldMap_surjective p⟩).symm

noncomputable def coefficientAug : Aₚ →+* ZMod p :=
  (coefficientResidueEquiv p).toRingHom.comp (residue Aₚ)

theorem coefficientAug_surjective : Function.Surjective (coefficientAug p) :=
  (coefficientResidueEquiv p).surjective.comp residue_surjective

theorem coefficientAug_ker : RingHom.ker (coefficientAug p) = maximalIdeal Aₚ := by
  ext a
  rw [RingHom.mem_ker,coefficientAug,RingHom.comp_apply]
  change (coefficientResidueEquiv p) (residue Aₚ a) = 0 ↔ _
  rw [← map_zero (coefficientResidueEquiv p), (coefficientResidueEquiv p).injective.eq_iff]
  exact residue_eq_zero_iff a

theorem coefficientMaximal_eq_t : maximalIdeal Aₚ = Ideal.span {tₚ} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (interpolationCoefficientPrime p) Aₚ]
  change (Ideal.span {Polynomial.X}).map (algebraMap (Polynomial (ZMod p)) Aₚ) = _
  rw [Ideal.map_span,Set.image_singleton]
  rfl

noncomputable def parameterAug : Qₚ →+* ZMod p :=
  (coefficientAug p).comp MvPolynomial.constantCoeff

theorem parameterAug_surjective : Function.Surjective (parameterAug p) := by
  intro k
  obtain ⟨a,rfl⟩ := coefficientAug_surjective p k
  exact ⟨MvPolynomial.C a, by simp [parameterAug]⟩

theorem parameterAug_constant (x : Aₚ) :
    parameterAug p (MvPolynomial.C x) = coefficientAug p x := by simp [parameterAug]

theorem parameterAug_variable (i : Fin 3) :
    parameterAug p (MvPolynomial.X i) = 0 := by simp [parameterAug]

theorem coeffReduce_firstCoeff_test {K σ : Type*} [CommRing K] (u : K)
    (f : MvPolynomial σ K) :
    (MvPolynomial.C (MvPolynomial.constantCoeff (PaperCM.coeffReduce u f)) :
      MvPolynomial σ (K ⧸ Ideal.span (Set.singleton u))) = 0 ↔
      MvPolynomial.constantCoeff f ∈ Ideal.span (Set.singleton u) := by
  rw [← map_zero MvPolynomial.C, (MvPolynomial.C_injective (σ := σ) _).eq_iff]
  change MvPolynomial.constantCoeff (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span (Set.singleton u))) f) = 0 ↔ _
  rw [MvPolynomial.constantCoeff_map,Ideal.Quotient.eq_zero_iff_mem]

set_option maxHeartbeats 1100000 in
theorem parameterAug_ker : RingHom.ker (parameterAug p) =
    Ideal.ofList (FRegularity.PaperCM.polynomialParameters tₚ) := by
  classical
  let S : Set (Fin 3) := Set.univ
  have hvars : (MvPolynomial.X '' S : Set Qₚ) = {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} := by
    ext x
    constructor
    · rintro ⟨i,_,rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨0,Set.mem_univ _,rfl⟩
      · exact ⟨1,Set.mem_univ _,rfl⟩
      · exact ⟨2,Set.mem_univ _,rfl⟩
  have hlist : Ideal.ofList (FRegularity.PaperCM.polynomialParameters tₚ) =
      Ideal.span (MvPolynomial.X '' S : Set Qₚ) ⊔ Ideal.span {MvPolynomial.C tₚ} := by
    rw [hvars]
    simp only [FRegularity.PaperCM.polynomialParameters,Ideal.ofList_cons,Ideal.ofList_nil,
      Ideal.span_insert,sup_bot_eq]
    ac_rfl
  rw [hlist,FRegularity.PaperCM.parameterIdeal_eq_ker tₚ S]
  let E := MvPolynomial (Fin 3) (Aₚ ⧸ Iₚ)
  have hs : (FRegularity.PaperCM.varsReduce tₚ S).toRingHom =
      (MvPolynomial.C : Aₚ ⧸ Iₚ →+* E).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [FRegularity.PaperCM.varsReduce]
    · intro i
      simp [FRegularity.PaperCM.varsReduce,S]
  rw [hs]
  ext q
  have hleft : q ∈ RingHom.ker (parameterAug p) ↔ MvPolynomial.constantCoeff q ∈ Iₚ := by
    rw [RingHom.mem_ker]
    change coefficientAug p (MvPolynomial.constantCoeff q) = 0 ↔ _
    rw [← RingHom.mem_ker,coefficientAug_ker,coefficientMaximal_eq_t]
    rfl
  rw [hleft,RingHom.mem_ker,RingHom.comp_apply,RingHom.comp_apply]
  exact (coeffReduce_firstCoeff_test tₚ q).symm

private noncomputable def quotientAugEquiv {V W : Type*} [CommRing V] [CommRing W]
    (f : V →+* W) (J : Ideal V) (hs : Function.Surjective f) (hk : RingHom.ker f = J) :
    V ⧸ J ≃+* W :=
  (Ideal.quotEquivOfEq hk.symm).trans (f.quotientKerEquivOfSurjective hs)

set_option maxHeartbeats 800000 in
noncomputable def parameterResidueEquiv :
    Qₚ ⧸ Ideal.ofList (PaperCM.polynomialParameters tₚ) ≃+* ZMod p :=
  quotientAugEquiv (parameterAug p) _ (parameterAug_surjective p) (parameterAug_ker p)

#print axioms parameterResidueEquiv

#print axioms coefficientAug_ker
#print axioms parameterAug_ker
end
end FRegularity.PaperPresentation
