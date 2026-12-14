import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import FRegularity.Construction.FRegPaperFreeBasis
import FRegularity.Affine.FRegPaperAffineDimension
import Mathlib.RingTheory.Regular.Flat
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! An explicit length-four regular sequence in the closed interpolation stalk.
Combined with its checked dimension four, this is the Cohen--Macaulay certificate. -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open MvPolynomial
namespace FRegularity.PaperCM

variable {A σ : Type*} [CommRing A]
variable (t : A)
local notation "Tₚ" => Ideal.span (Set.singleton t)
local notation "Pₚ" => MvPolynomial σ A
local notation "Eₚ" => MvPolynomial σ (A ⧸ Tₚ)

noncomputable def coeffReduce (t : A) : MvPolynomial σ A →+* MvPolynomial σ (A ⧸ Ideal.span (Set.singleton t)) :=
  MvPolynomial.map (Ideal.Quotient.mk _)

theorem coeffReduce_ker :
    RingHom.ker (coeffReduce t : Pₚ →+* Eₚ) = Ideal.span {MvPolynomial.C t} := by
  classical
  rw [← Set.image_singleton, ← Ideal.map_span]
  ext q
  rw [RingHom.mem_ker, MvPolynomial.mem_map_C_iff]
  change MvPolynomial.map (Ideal.Quotient.mk Tₚ) q = 0 ↔ _
  simp [MvPolynomial.eq_zero_iff, MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  rfl

noncomputable def varsReduce (S : Set σ) [DecidablePred (· ∈ S)] : Eₚ →ₐ[A ⧸ Tₚ] Eₚ :=
  MvPolynomial.aeval fun i ↦ if i ∈ Sᶜ then MvPolynomial.X i else 0

theorem parameterIdeal_eq_ker (S : Set σ) [DecidablePred (· ∈ S)] :
    Ideal.span (MvPolynomial.X '' S : Set Pₚ) ⊔ Ideal.span {MvPolynomial.C t} =
    RingHom.ker ((varsReduce t S).toRingHom.comp (coeffReduce t)) := by
  rw [← coeffReduce_ker]
  have hcomp : RingHom.ker ((varsReduce t S).toRingHom.comp (coeffReduce t)) =
      Ideal.comap (coeffReduce t) (RingHom.ker (varsReduce t S).toRingHom) := by
    ext q
    rfl
  rw [hcomp]
  have hm : Ideal.map (coeffReduce t : Pₚ →+* Eₚ) (Ideal.span (MvPolynomial.X '' S)) =
      RingHom.ker (varsReduce t S).toRingHom := by
    rw [Ideal.map_span, Set.image_image]
    change Ideal.span ((fun i : σ ↦ coeffReduce t (MvPolynomial.X i)) '' S) = _
    have hX : (fun i : σ ↦ coeffReduce t (MvPolynomial.X i)) = (MvPolynomial.X : σ → Eₚ) := by
      funext i
      exact MvPolynomial.map_X _ _
    rw [hX]
    exact MvPolynomial.span_X_image_eq_ker_aeval_ite_mem S
  rw [← hm, Ideal.comap_map_of_surjective (coeffReduce t)]
  · rw [RingHom.ker_eq_comap_bot]
  · exact MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective

theorem mul_var_mem_parameterIdeal (S : Set σ) [DecidablePred (· ∈ S)] {i : σ}
    (hi : i ∉ S) (q : Pₚ)
    (hq : MvPolynomial.X i * q ∈
      Ideal.span (MvPolynomial.X '' S : Set Pₚ) ⊔ Ideal.span {MvPolynomial.C t}) :
    q ∈ Ideal.span (MvPolynomial.X '' S : Set Pₚ) ⊔ Ideal.span {MvPolynomial.C t} := by
  rw [parameterIdeal_eq_ker] at hq ⊢
  let f := (varsReduce t S).toRingHom.comp (coeffReduce t)
  change f (MvPolynomial.X i * q) = 0 at hq
  change f q = 0
  have hi' : f (MvPolynomial.X i) = MvPolynomial.X i := by
    simp [f, varsReduce, coeffReduce, hi]
  rw [map_mul, hi', ← mul_zero (MvPolynomial.X i)] at hq
  exact (MvPolynomial.isRegular_X (n := i)).left hq

#print axioms coeffReduce_ker
#print axioms parameterIdeal_eq_ker
#print axioms mul_var_mem_parameterIdeal
end FRegularity.PaperCM

open scoped Pointwise
open RingTheory.Sequence

namespace FRegularity.PaperCM
open MvPolynomial
variable {A : Type*} [CommRing A] [IsDomain A]

noncomputable def polynomialParameters (t : A) : List (MvPolynomial (Fin 3) A) :=
  [MvPolynomial.C t, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

lemma polynomialParams_span (t : A) (n : ℕ) (hn : n < 3) :
    Ideal.ofList ((polynomialParameters t).take (n + 1)) =
      Ideal.span (MvPolynomial.X '' {i : Fin 3 | i.val < n}) ⊔ Ideal.span {MvPolynomial.C t} := by
  classical
  interval_cases n
  · simp [polynomialParameters, Ideal.ofList_singleton]
  · have h : ({i : Fin 3 | i.val < 1} : Set (Fin 3)) = {0} := by
      ext i
      fin_cases i <;> decide
    rw [h]
    simp [polynomialParameters, sup_comm]
  · have h : ({i : Fin 3 | i.val < 2} : Set (Fin 3)) = {0,1} := by
      ext i
      fin_cases i <;> decide
    rw [h]
    simp [polynomialParameters, Set.image_insert_eq, Ideal.span_insert, sup_comm, sup_left_comm, sup_assoc]

theorem polynomialParams_weaklyRegular (t : A) (ht : t ≠ 0) :
    IsWeaklyRegular (MvPolynomial (Fin 3) A) (polynomialParameters t) := by
  classical
  constructor
  intro i hi
  have hi' : i < 4 := hi
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro f hf
  have hEq (I : Ideal (MvPolynomial (Fin 3) A)) :
      I • (⊤ : Submodule (MvPolynomial (Fin 3) A) (MvPolynomial (Fin 3) A)) = I := by simp
  rw [hEq] at hf ⊢
  change (polynomialParameters t)[i] * f ∈ _ at hf
  interval_cases i
  · have hf0 : MvPolynomial.C t * f = 0 := by simpa [polynomialParameters] using hf
    have ht0 : (MvPolynomial.C t : MvPolynomial (Fin 3) A) ≠ 0 := by
      intro hh
      apply ht
      apply MvPolynomial.C_injective (σ := Fin 3)
      simpa using hh
    simp [(mul_eq_zero.mp hf0).resolve_left ht0]
  · have hh := polynomialParams_span t 0 (by decide)
    change (MvPolynomial.X 0 : MvPolynomial (Fin 3) A) * f ∈
      Ideal.ofList ((polynomialParameters t).take (0+1)) at hf
    change f ∈ Ideal.ofList ((polynomialParameters t).take (0+1))
    rw [hh] at hf ⊢
    exact mul_var_mem_parameterIdeal t {i' : Fin 3 | i'.val < 0} (i := 0)
      (by simp) f hf
  · have hh := polynomialParams_span t 1 (by decide)
    change (MvPolynomial.X 1 : MvPolynomial (Fin 3) A) * f ∈
      Ideal.ofList ((polynomialParameters t).take (1+1)) at hf
    change f ∈ Ideal.ofList ((polynomialParameters t).take (1+1))
    rw [hh] at hf ⊢
    exact mul_var_mem_parameterIdeal t {i' : Fin 3 | i'.val < 1} (i := 1)
      (by decide) f hf
  · have hh := polynomialParams_span t 2 (by decide)
    change (MvPolynomial.X 2 : MvPolynomial (Fin 3) A) * f ∈
      Ideal.ofList ((polynomialParameters t).take (2+1)) at hf
    change f ∈ Ideal.ofList ((polynomialParameters t).take (2+1))
    rw [hh] at hf ⊢
    exact mul_var_mem_parameterIdeal t {i' : Fin 3 | i'.val < 2} (i := 2)
      (by decide) f hf

#print axioms polynomialParams_weaklyRegular
end FRegularity.PaperCM



namespace FRegularity.PaperCM
open MvPolynomial

theorem large_mem_interpolationVertex {A : Type*} [CommRing A] [IsLocalRing A] (t : A)
    (i : Fin 3) : fiberLargeGenerator t i ∈ interpolationVertex t := by
  change MvPolynomial.constantCoeff (fiberLargePolynomial t i) ∈ IsLocalRing.maximalIdeal A
  simp [fiberLargePolynomial]

theorem coefficient_mem_interpolationVertex {A : Type*} [CommRing A] [IsLocalRing A]
    (t : A) (ht : t ∈ IsLocalRing.maximalIdeal A) :
    algebraMap A (interpolationAlgebra t) t ∈ interpolationVertex t := by
  change MvPolynomial.constantCoeff (algebraMap A (InterpolationPolynomialRing A) t) ∈
    IsLocalRing.maximalIdeal A
  simpa using ht

#print axioms large_mem_interpolationVertex
#print axioms coefficient_mem_interpolationVertex
end FRegularity.PaperCM

open RingTheory.Sequence
namespace FRegularity.PaperCM
open MvPolynomial
open scoped FRegularity.PaperFreeBasis

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
variable (t : A)

noncomputable def vertexParameterSequence (t : A) : List (InterpolationVertexRing t) :=
  let hAlg : Algebra (interpolationAlgebra t) (InterpolationVertexRing t) := OreLocalization.instAlgebra
  [algebraMap A (interpolationAlgebra t) t, fiberLargeGenerator t 0,
    fiberLargeGenerator t 1, fiberLargeGenerator t 2].map
      (@algebraMap (interpolationAlgebra t) (InterpolationVertexRing t) _ _ hAlg)

set_option backward.isDefEq.respectTransparency false in
theorem vertexParameterSequence_isRegular (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    RingTheory.Sequence.IsRegular (InterpolationVertexRing t) (vertexParameterSequence t) := by
  let _ : Module.Free (MvPolynomial (Fin 3) A) (interpolationAlgebra t) :=
    Module.Free.of_basis (FRegularity.PaperFreeBasis.interpolationPaperBasis t ht hm)
  let _ : Module.Flat (MvPolynomial (Fin 3) A) (interpolationAlgebra t) := Module.Flat.of_free
  have hQ := polynomialParams_weaklyRegular t ht
  have hB : IsWeaklyRegular (interpolationAlgebra t)
      ((polynomialParameters t).map (algebraMap (MvPolynomial (Fin 3) A) (interpolationAlgebra t))) := hQ.of_flat
  have hEq : (polynomialParameters t).map (algebraMap (MvPolynomial (Fin 3) A) (interpolationAlgebra t)) =
      [algebraMap A (interpolationAlgebra t) t, fiberLargeGenerator t 0, fiberLargeGenerator t 1, fiberLargeGenerator t 2] := by
    simp only [polynomialParameters, List.map_cons, List.map_nil, FRegularity.PaperFreeBasis.qAlgebraMap,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  have hVert (g : interpolationAlgebra t) (hg :
      g ∈ (polynomialParameters t).map (algebraMap (MvPolynomial (Fin 3) A) (interpolationAlgebra t))) :
      g ∈ interpolationVertex t := by
    rw [hEq] at hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact coefficient_mem_interpolationVertex t hm
    · exact large_mem_interpolationVertex t 0
    · exact large_mem_interpolationVertex t 1
    · exact large_mem_interpolationVertex t 2
  let hloc := Localization.isLocalization (M := (interpolationVertex t).primeCompl)
  let hAlg : Algebra (interpolationAlgebra t) (InterpolationVertexRing t) := OreLocalization.instAlgebra
  have hR := @IsWeaklyRegular.isRegular_of_isLocalization_of_mem
    (interpolationAlgebra t) (InterpolationVertexRing t) _ _ hAlg
    (interpolationVertex t) _ hloc _ hB hVert
  rw [hEq] at hR
  exact hR

theorem closed_parameter_certificate (p : ℕ) [Fact p.Prime] :
    ∃ rs : List (InterpolationClosedRing p), rs.length = 4 ∧
      RingTheory.Sequence.IsRegular (InterpolationClosedRing p) rs ∧
      ringKrullDim (InterpolationClosedRing p) = 4 :=
  ⟨vertexParameterSequence (interpolationCoefficientParameter p), rfl,
    vertexParameterSequence_isRegular _ (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p),
    FRegularity.PaperSplinter.closed_dimension p⟩

#print axioms vertexParameterSequence_isRegular
#print axioms closed_parameter_certificate
end FRegularity.PaperCM
