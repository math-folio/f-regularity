import FRegularity.Construction.FRegPaperCM
import FRegularity.Construction.FRegPaperPrimeResidue
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped BigOperators
namespace FRegularity.PaperParameters
open MvPolynomial
open scoped FRegularity.PaperFreeBasis
noncomputable section
variable {A : Type*} [CommRing A] [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
variable (t : A)
local notation "Bₚ" => interpolationAlgebra t
local notation "Qₚ" => MvPolynomial (Fin 3) A
local notation "sₚ" => fiberSmallGenerator t
local notation "Xₚ" => fiberLargeGenerator t

def bConst : Bₚ →+* A :=
  (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) A →+* A).comp (interpolationAlgebra t).val.toRingHom

@[simp] theorem bConst_algebraMap (a : A) : bConst t (algebraMap A Bₚ a) = a := by
  change MvPolynomial.constantCoeff (algebraMap A (MvPolynomial (Fin 3) A) a) = a
  simp

@[simp] theorem bConst_small (i : Fin 3) : bConst t (sₚ i) = 0 := by
  change MvPolynomial.constantCoeff (fiberSmallPolynomial (K := A) i) = 0
  simp [fiberSmallPolynomial]

@[simp] theorem bConst_large (i : Fin 3) : bConst t (Xₚ i) = 0 := by
  change MvPolynomial.constantCoeff (fiberLargePolynomial t i) = 0
  simp [fiberLargePolynomial]

theorem vertex_le_of_generators (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (hm' : IsLocalRing.maximalIdeal A = Ideal.span {t}) (J : Ideal Bₚ)
    (hpar : algebraMap A Bₚ t ∈ J) (hs : ∀ i, sₚ i ∈ J) (hX : ∀ i, Xₚ i ∈ J) :
    interpolationVertex t ≤ J := by
  intro x hx
  let f := Ideal.Quotient.mkₐ A J
  have hx₀ : x ∈ Algebra.adjoin A (PaperAudit.six t) := by
    rw [PaperAudit.six_gen_local ht hm]
    trivial
  have hφ : f x = algebraMap A (Bₚ ⧸ J) (bConst t x) := by
    refine Algebra.adjoin_induction (p := fun y _ ↦ f y = algebraMap A (Bₚ ⧸ J) (bConst t y)) ?_ ?_ ?_ ?_ hx₀
    · rintro y (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · simp [f,Ideal.Quotient.eq_zero_iff_mem.mpr (hs i)]
      · simp [f,Ideal.Quotient.eq_zero_iff_mem.mpr (hX i)]
    · intro a
      simp [f]
    · intro r u _ _ hr hu
      simp only [map_add,hr,hu]
    · intro r u _ _ hr hu
      simp only [map_mul,hr,hu]
  have hz : bConst t x ∈ Ideal.span {t} := by
    rw [← hm']
    exact hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f x = 0
  rw [hφ,hy,map_mul]
  have ht0 : algebraMap A (Bₚ ⧸ J) t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hpar
  rw [ht0,zero_mul]

def vertexGenerators : Fin 7 → Bₚ :=
  ![algebraMap A Bₚ t, sₚ 0, sₚ 1, sₚ 2, Xₚ 0, Xₚ 1, Xₚ 2]

theorem span_vertexGenerators (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (hm' : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    Ideal.span (Set.range (vertexGenerators t)) = interpolationVertex t := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro y ⟨i,rfl⟩
    change bConst t (vertexGenerators t i) ∈ IsLocalRing.maximalIdeal A
    fin_cases i <;> simp [vertexGenerators,hm]
  · apply vertex_le_of_generators t ht hm hm'
    · exact Ideal.subset_span ⟨0,rfl⟩
    · intro i
      fin_cases i
      · exact Ideal.subset_span ⟨1,rfl⟩
      · exact Ideal.subset_span ⟨2,rfl⟩
      · exact Ideal.subset_span ⟨3,rfl⟩
    · intro i
      fin_cases i
      · exact Ideal.subset_span ⟨4,rfl⟩
      · exact Ideal.subset_span ⟨5,rfl⟩
      · exact Ideal.subset_span ⟨6,rfl⟩

def parameterImage : Ideal Bₚ :=
  (Ideal.ofList (PaperCM.polynomialParameters t)).map (algebraMap Qₚ Bₚ)

theorem algebraMap_qvar (i : Fin 3) :
    algebraMap Qₚ Bₚ (MvPolynomial.X i) = Xₚ i := by simp [PaperFreeBasis.qAlgebraMap]

theorem algebraMap_qconst (a : A) :
    algebraMap Qₚ Bₚ (MvPolynomial.C a) = algebraMap A Bₚ a := by simp [PaperFreeBasis.qAlgebraMap]

theorem parameterImage_contains_t :
    algebraMap A Bₚ t ∈ parameterImage t := by
  rw [← algebraMap_qconst t]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp [PaperCM.polynomialParameters]))

theorem parameterImage_contains_large (i : Fin 3) : Xₚ i ∈ parameterImage t := by
  rw [← algebraMap_qvar t]
  apply Ideal.mem_map_of_mem _
  apply Ideal.subset_span
  fin_cases i <;> simp [PaperCM.polynomialParameters]

theorem parameterImage_le_vertex (hm : t ∈ IsLocalRing.maximalIdeal A) :
    parameterImage t ≤ interpolationVertex t := by
  rw [parameterImage,Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.mpr
  intro g hg
  change g ∈ PaperCM.polynomialParameters t at hg
  simp only [PaperCM.polynomialParameters,List.mem_cons,List.not_mem_nil,or_false] at hg
  change algebraMap Qₚ Bₚ g ∈ interpolationVertex t
  rcases hg with rfl | rfl | rfl | rfl
  · rw [algebraMap_qconst]
    exact PaperCM.coefficient_mem_interpolationVertex t hm
  · rw [algebraMap_qvar]
    exact PaperCM.large_mem_interpolationVertex t 0
  · rw [algebraMap_qvar]
    exact PaperCM.large_mem_interpolationVertex t 1
  · rw [algebraMap_qvar]
    exact PaperCM.large_mem_interpolationVertex t 2

theorem parameterImage_contains_small_sq (hm : t ∈ IsLocalRing.maximalIdeal A) (i : Fin 3) :
    (sₚ i)^2 ∈ parameterImage t := by
  let I := parameterImage t
  have hu := (PaperFreeBasis.eta_isUnit t hm).map (algebraMap A Bₚ)
  apply (I.unit_mul_mem_iff_mem hu).mp
  have hX := parameterImage_contains_large t
  fin_cases i
  · change algebraMap A Bₚ (1+t^3) * sₚ 0 ^ 2 ∈ I
    rw [← PaperFreeBasis.quadratic_A t]
    exact I.add_mem (I.mul_mem_right _ (hX 1)) (I.mul_mem_left _ (I.mul_mem_right _ (hX 2)))
  · change algebraMap A Bₚ (1+t^3) * sₚ 1 ^ 2 ∈ I
    rw [← PaperFreeBasis.quadratic_B t]
    exact I.add_mem (I.mul_mem_right _ (hX 2)) (I.mul_mem_left _ (I.mul_mem_right _ (hX 0)))
  · change algebraMap A Bₚ (1+t^3) * sₚ 2 ^ 2 ∈ I
    rw [← PaperFreeBasis.quadratic_C t]
    exact I.add_mem (I.mul_mem_right _ (hX 0)) (I.mul_mem_left _ (I.mul_mem_right _ (hX 1)))

theorem parameterImage_radical (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (hm' : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    (parameterImage t).radical = interpolationVertex t := by
  apply le_antisymm
  · exact (interpolationVertex_isMaximal t).isPrime.radical_le_iff.mpr
      (parameterImage_le_vertex t hm)
  · apply vertex_le_of_generators t ht hm hm'
    · exact Ideal.le_radical (parameterImage_contains_t t)
    · intro i
      exact ⟨2,parameterImage_contains_small_sq t hm i⟩
    · intro i
      exact Ideal.le_radical (parameterImage_contains_large t i)

#print axioms span_vertexGenerators
#print axioms parameterImage_radical
end
end FRegularity.PaperParameters
