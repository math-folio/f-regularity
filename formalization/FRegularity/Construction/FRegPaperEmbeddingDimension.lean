import FRegularity.Construction.FRegPaperPresentation
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import FRegularity.Construction.FRegPaperPrimeResidue
import Mathlib.Algebra.Polynomial.Monomial
import FRegularity.Construction.FRegPaperCM
import FRegularity.Koszul.FRegPaperParameterResidue
import FRegularity.Koszul.FRegPaperParameters

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open IsLocalRing
namespace FRegularity.PaperEmbeddingDimension
noncomputable section
variable {R k : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Field k]
variable {n : ℕ}
local notation "Vₚ" => (Fin n → k)
local notation "Eₚ" => TrivSqZeroExt k Vₚ

theorem spanFinrank_lower_of_firstJet (f : R →+* Eₚ)
    (hz : ∀ x ∈ maximalIdeal R, (f x).fst = 0)
    (hs : ∀ i : Fin n, ∃ x ∈ maximalIdeal R, (f x).snd = Pi.single i (1:k)) :
    n ≤ (maximalIdeal R).spanFinrank := by
  classical
  let I := maximalIdeal R
  let S : Set R := (I : Submodule R R).generators
  let d : R → Vₚ := fun x ↦ (f x).snd
  let W := Submodule.span k (d '' S)
  have hI : (I : Submodule R R).FG := I.fg_of_isNoetherianRing
  have hS : S.Finite := Submodule.FG.finite_generators hI
  have hspan : Submodule.span R S = I := Submodule.span_generators _
  have hW (x : R) (hx : x ∈ I) : d x ∈ W := by
    rw [← hspan] at hx
    refine Submodule.span_induction (p := fun y _ ↦ d y ∈ W) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span ⟨y,hy,rfl⟩
    · change (f 0).snd ∈ W
      simp
    · intro u v _ _ hu hv
      change (f (u+v)).snd ∈ W
      rw [map_add,TrivSqZeroExt.snd_add]
      exact W.add_mem hu hv
    · intro r y hy hWy
      have hyI : y ∈ I := hspan ▸ hy
      change (f (r • y)).snd ∈ W
      rw [smul_eq_mul,map_mul,TrivSqZeroExt.snd_mul,hz y hyI,MulOpposite.op_zero,zero_smul,add_zero]
      exact W.smul_mem _ hWy
  have htop : W = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun k (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    obtain ⟨x,hx,hxi⟩ := hs i
    change (Pi.basisFun k (Fin n) i) ∈ W
    rw [Pi.basisFun_apply, ← hxi]
    exact hW x hx
  have hcard := finrank_span_le_ncard (R := k) (d '' S) (hS.image d)
  change Module.finrank k W ≤ _ at hcard
  rw [htop,finrank_top] at hcard
  have hcard' : n ≤ (d '' S).ncard := by simpa [Module.finrank_pi] using hcard
  exact hcard'.trans ((Set.ncard_image_le hS).trans_eq (Submodule.FG.generators_ncard hI))

theorem spanFinrank_upper_of_generators (g : Fin n → R)
    (h : Ideal.span (Set.range g) = maximalIdeal R) :
    (maximalIdeal R).spanFinrank ≤ n := by
  rw [← h]
  apply (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range g)).trans
  have hq := Set.ncard_image_le (f := g) (Set.finite_univ : (Set.univ : Set (Fin n)).Finite)
  simpa only [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using hq

#print axioms spanFinrank_lower_of_firstJet

theorem embeddingDimension_of_firstJet_generators (f : R →+* Eₚ) (g : Fin n → R)
    (hspan : Ideal.span (Set.range g) = maximalIdeal R)
    (h0 : ∀ i, (f (g i)).fst = 0)
    (h1 : ∀ i, (f (g i)).snd = Pi.single i (1:k)) :
    Module.finrank (ResidueField R) (CotangentSpace R) = n := by
  rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  apply le_antisymm (spanFinrank_upper_of_generators g hspan)
  apply spanFinrank_lower_of_firstJet f
  · let f₀ : R →+* k := (TrivSqZeroExt.fstHom k k Vₚ).toRingHom.comp f
    have hk : maximalIdeal R ≤ RingHom.ker f₀ := by
      rw [← hspan]
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact RingHom.mem_ker.mpr (h0 i)
    intro x hx
    exact RingHom.mem_ker.mp (hk hx)
  · intro i
    have hg : g i ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (Set.mem_range_self i)
    exact ⟨g i,hg,h1 i⟩

#print axioms embeddingDimension_of_firstJet_generators

end
end FRegularity.PaperEmbeddingDimension


namespace FRegularity.PaperEmbeddingDimension
noncomputable section
variable (p : ℕ) [Fact p.Prime]
local notation "kₚ" => ZMod p
local notation "Aₚ" => InterpolationCoefficientRing p
local notation "tₚ" => interpolationCoefficientParameter p
local notation "Qₚ" => MvPolynomial (Fin 3) Aₚ
local notation "Vₚ" => (Fin 7 → kₚ)
local notation "Eₚ" => TrivSqZeroExt kₚ Vₚ

def jetCoord (i : Fin 7) : Eₚ := TrivSqZeroExt.inr (Pi.single i (1 : kₚ))
def smallIndex (i : Fin 3) : Fin 7 := ⟨i.val + 1, by omega⟩
def largeIndex (i : Fin 3) : Fin 7 := ⟨i.val + 4, by omega⟩

@[simp] theorem jetCoord_fst (i : Fin 7) : (jetCoord p i).fst = 0 := rfl
@[simp] theorem jetCoord_snd (i : Fin 7) : (jetCoord p i).snd = Pi.single i (1 : kₚ) := rfl
@[simp] theorem jetCoord_mul (i j : Fin 7) : jetCoord p i * jetCoord p j = 0 :=
  TrivSqZeroExt.inr_mul_inr kₚ _ _

def polyJet : Polynomial kₚ →+* Eₚ :=
  Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom kₚ Vₚ) (jetCoord p 0)

theorem polyJet_fst (u : Polynomial kₚ) : (polyJet p u).fst = u.eval 0 := by
  let f := (TrivSqZeroExt.fstHom kₚ kₚ Vₚ).toRingHom
  have hh : f.comp (polyJet p) = Polynomial.evalRingHom (0 : kₚ) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [f,polyJet]
    · simp [f,polyJet]
  exact DFunLike.congr_fun hh u

theorem polyJet_units (s : (interpolationCoefficientPrime p).primeCompl) :
    IsUnit (polyJet p s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,polyJet_fst,isUnit_iff_ne_zero]
  intro h
  apply s.2
  change (s : Polynomial kₚ) ∈ (Ideal.span {Polynomial.X})
  rw [Ideal.mem_span_singleton,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,h]

set_option backward.isDefEq.respectTransparency false in
def coefficientJet : Aₚ →+* Eₚ :=
  IsLocalization.lift (M := (interpolationCoefficientPrime p).primeCompl) (polyJet_units p)

theorem coefficientJet_parameter : coefficientJet p tₚ = jetCoord p 0 := by
  change coefficientJet p (algebraMap (Polynomial kₚ) Aₚ Polynomial.X) = _
  rw [coefficientJet,IsLocalization.lift_eq]
  simp [polyJet]

def qJet : Qₚ →+* Eₚ :=
  MvPolynomial.eval₂Hom (coefficientJet p) (fun i ↦ jetCoord p (largeIndex i))

theorem qJet_const (d : Aₚ) : qJet p (MvPolynomial.C d) = coefficientJet p d := by
  simp [qJet]

theorem qJet_var (i : Fin 3) :
    qJet p (MvPolynomial.X i) = jetCoord p (largeIndex i) := by simp [qJet]

#print axioms coefficientJet_parameter
#print axioms qJet_var
end
end FRegularity.PaperEmbeddingDimension

namespace FRegularity.PaperEmbeddingDimension
open IsLocalRing
noncomputable section
variable {A : Type*} [CommRing A] [IsLocalRing A] (t : A)
local notation "Bₚ" => interpolationAlgebra t
local notation "Vₚ" => InterpolationVertexRing t

def vertexLocalizationMap : Bₚ →+* Vₚ :=
  @algebraMap Bₚ Vₚ _ _ OreLocalization.instAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem map_vertex_eq_maximalIdeal :
    (interpolationVertex t).map (vertexLocalizationMap t) = maximalIdeal Vₚ := by
  let hLoc := Localization.isLocalization (M := (interpolationVertex t).primeCompl)
  let hAlg : Algebra Bₚ Vₚ := OreLocalization.instAlgebra
  exact @IsLocalization.AtPrime.map_eq_maximalIdeal Bₚ _ (interpolationVertex t) _ Vₚ _ hAlg hLoc _

#print axioms map_vertex_eq_maximalIdeal

variable {S : Type*} [CommRing S]

set_option backward.isDefEq.respectTransparency false in
def vertexLift (f : Bₚ →+* S) (h : ∀ x : (interpolationVertex t).primeCompl, IsUnit (f x)) :
    Vₚ →+* S :=
  letI : Algebra Bₚ Vₚ := OreLocalization.instAlgebra
  letI : IsLocalization (interpolationVertex t).primeCompl Vₚ :=
    Localization.isLocalization (M := (interpolationVertex t).primeCompl)
  IsLocalization.lift (M := (interpolationVertex t).primeCompl) (S := Vₚ) h

set_option backward.isDefEq.respectTransparency false in
theorem vertexLift_map (f : Bₚ →+* S)
    (h : ∀ x : (interpolationVertex t).primeCompl, IsUnit (f x)) (x : Bₚ) :
    vertexLift t f h (vertexLocalizationMap t x) = f x := by
  letI : Algebra Bₚ Vₚ := OreLocalization.instAlgebra
  letI : IsLocalization (interpolationVertex t).primeCompl Vₚ :=
    Localization.isLocalization (M := (interpolationVertex t).primeCompl)
  exact IsLocalization.lift_eq (S := Vₚ) h x

#print axioms vertexLift_map

end
end FRegularity.PaperEmbeddingDimension

namespace FRegularity.PaperEmbeddingDimension
open IsLocalRing MvPolynomial
open scoped FRegularity.PaperFreeBasis
noncomputable section
variable (p : ℕ) [Fact p.Prime]
local notation "kₚ" => ZMod p
local notation "Aₚ" => InterpolationCoefficientRing p
local notation "tₚ" => interpolationCoefficientParameter p
local notation "Qₚ" => MvPolynomial (Fin 3) Aₚ
local notation "Pₚ" => MvPolynomial (Fin 3) Qₚ
local notation "Bₚ" => interpolationAlgebra tₚ
local notation "Rₚ" => InterpolationClosedRing p
local notation "Vₚ" => (Fin 7 → kₚ)
local notation "Eₚ" => TrivSqZeroExt kₚ Vₚ
open FRegularity.PaperPresentation FRegularity.PaperParameters

def presJet : Pₚ →+* Eₚ :=
  MvPolynomial.eval₂Hom (qJet p) (fun i ↦ jetCoord p (smallIndex i))

@[simp] theorem presJet_const (x : Qₚ) : presJet p (MvPolynomial.C x) = qJet p x := by
  simp [presJet]

@[simp] theorem presJet_var (i : Fin 3) :
    presJet p (MvPolynomial.X i) = jetCoord p (smallIndex i) := by simp [presJet]

@[simp] theorem presJet_smul (q : Qₚ) (f : Pₚ) :
    presJet p (q • f) = qJet p q * presJet p f := by
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,presJet_const]

set_option maxHeartbeats 1000000 in
theorem presJet_relations (i : Fin 4) : presJet p (definingRelations tₚ i) = 0 := by
  fin_cases i <;> simp [definingRelations,relationTerms,presJet_smul,qJet_const,qJet_var,coefficientJet_parameter,pow_two]

theorem relationIdeal_le_kerPresJet : relationIdeal tₚ ≤ RingHom.ker (presJet p) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact RingHom.mem_ker.mpr (presJet_relations p i)

def quotientJet : Pₚ ⧸ relationIdeal tₚ →+* Eₚ :=
  Ideal.Quotient.lift (relationIdeal tₚ) (presJet p)
    (fun x hx ↦ RingHom.mem_ker.mp (relationIdeal_le_kerPresJet p hx))

def bJet : Bₚ →+* Eₚ :=
  (quotientJet p).comp ((exactPresentation tₚ (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)).symm.toRingHom)

theorem bJet_presEval (f : Pₚ) : bJet p (presEval tₚ f) = presJet p f := by
  let j := exactPresentation tₚ (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)
  have h : j (Ideal.Quotient.mk (relationIdeal tₚ) f) = presEval tₚ f := quotientEval_mk tₚ f
  change quotientJet p (j.symm (presEval tₚ f)) = presJet p f
  rw [← h,AlgEquiv.symm_apply_apply]
  rfl

theorem bJet_scalar (a : Aₚ) : bJet p (algebraMap Aₚ Bₚ a) = coefficientJet p a := by
  have h := bJet_presEval p (MvPolynomial.C (MvPolynomial.C a))
  simpa only [presEval,MvPolynomial.aeval_C,PaperFreeBasis.qAlgebraMap,presJet_const,qJet_const] using h

theorem bJet_small (i : Fin 3) : bJet p (fiberSmallGenerator tₚ i) = jetCoord p (smallIndex i) := by
  have h := bJet_presEval p (MvPolynomial.X i)
  simpa only [presEval,MvPolynomial.aeval_X,presJet_var] using h

theorem bJet_large (i : Fin 3) : bJet p (fiberLargeGenerator tₚ i) = jetCoord p (largeIndex i) := by
  have h := bJet_presEval p (MvPolynomial.C (MvPolynomial.X i))
  simpa only [presEval,MvPolynomial.aeval_C,PaperFreeBasis.qAlgebraMap,MvPolynomial.aeval_X,
    presJet_const,qJet_var] using h

theorem bJet_generator (i : Fin 7) : bJet p (vertexGenerators tₚ i) = jetCoord p i := by
  fin_cases i <;> simp [vertexGenerators,bJet_scalar,bJet_small,bJet_large,
    coefficientJet_parameter,smallIndex,largeIndex]

def bJetFirst : Bₚ →+* kₚ :=
  (TrivSqZeroExt.fstHom kₚ kₚ Vₚ).toRingHom.comp (bJet p)

theorem bJetFirst_ker : RingHom.ker (bJetFirst p) = interpolationVertex tₚ := by
  symm
  apply (interpolationVertex_isMaximal tₚ).eq_of_le (RingHom.ker_ne_top _)
  rw [← span_vertexGenerators tₚ (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (coefficientMaximal_eq_t p)]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply RingHom.mem_ker.mpr
  change (bJet p (vertexGenerators tₚ i)).fst = 0
  rw [bJet_generator,jetCoord_fst]

theorem bJet_units_atVertex (x : (interpolationVertex tₚ).primeCompl) : IsUnit (bJet p x) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
  intro hx
  change bJetFirst p x = 0 at hx
  have hmem : (x : Bₚ) ∈ RingHom.ker (bJetFirst p) := RingHom.mem_ker.mpr hx
  rw [bJetFirst_ker] at hmem
  exact x.2 hmem

set_option backward.isDefEq.respectTransparency false in
def rJet : Rₚ →+* Eₚ :=
  vertexLift tₚ (bJet p) (bJet_units_atVertex p)

set_option backward.isDefEq.respectTransparency false in
theorem rJet_of_vertex (x : Bₚ) : rJet p (vertexLocalizationMap tₚ x) = bJet p x := by
  exact vertexLift_map tₚ _ _ x

def rVertexGenerators (i : Fin 7) : Rₚ :=
  vertexLocalizationMap tₚ (vertexGenerators tₚ i)

set_option backward.isDefEq.respectTransparency false in
theorem span_rVertexGenerators : Ideal.span (Set.range (rVertexGenerators p)) = maximalIdeal Rₚ := by
  have h := congrArg (Ideal.map (vertexLocalizationMap tₚ))
    (span_vertexGenerators tₚ (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p) (coefficientMaximal_eq_t p))
  rw [map_vertex_eq_maximalIdeal,Ideal.map_span,← Set.range_comp] at h
  exact h

theorem rJet_generators (i : Fin 7) : rJet p (rVertexGenerators p i) = jetCoord p i := by
  exact (rJet_of_vertex p _).trans (bJet_generator p i)

/-- Exact embedding dimension of the closed local counterexample. -/
theorem closed_embeddingDimension :
    Module.finrank (ResidueField Rₚ) (CotangentSpace Rₚ) = 7 := by
  letI : IsNoetherianRing Rₚ := isNoetherianRing_interpolationVertexRing p
  apply embeddingDimension_of_firstJet_generators (R := Rₚ) (k := kₚ)
    (rJet p) (rVertexGenerators p) (span_rVertexGenerators p)
  · intro i
    rw [rJet_generators,jetCoord_fst]
  · intro i
    rw [rJet_generators,jetCoord_snd]

#print axioms bJet_generator
#print axioms closed_embeddingDimension
end
end FRegularity.PaperEmbeddingDimension