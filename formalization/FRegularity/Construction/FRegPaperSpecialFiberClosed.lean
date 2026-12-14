import FRegularity.Construction.FRegPaperSpecialFiberStrong
import FRegularity.Koszul.FRegPaperParameterResidue
import FRegularity.Completion.FRegPaperGradedDomain
import FRegularity.Frobenius.FPolynomialTraceAwayLocalized
import FRegularity.Foundations.FRegularity
import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericWitness
import FRegularity.Construction.FRegPaperSpecialFiberLift

/-!
# The actual closed special fibre is strongly F-regular

The maps are marked: the parameter is the image of the coefficient parameter
in the specified closed vertex. The graded reduction is the coefficient
augmentation, and the local quotient is its localization at the image of the
actual vertex denominators.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FRegularity.PaperSpecialFiber

open MvPolynomial
open scoped nonZeroDivisors
open PaperPresentation
open Excellence.DomainCompletion

variable (p : ℕ) [Fact p.Prime]
local notation "k" => ZMod p
local notation "A" => InterpolationCoefficientRing p
local notation "t" => interpolationCoefficientParameter p
local notation "B" => interpolationAlgebra t
local notation "R" => InterpolationClosedRing p
local notation "C₀" => SpecialGraded p
local notation "pA" => (Ideal.span {t} : Ideal A)
local notation "pB" => (Ideal.span {algebraMap A B t} : Ideal B)
local notation "τ" => interpolationVertexParameter t
local notation "pR" => (Ideal.span {τ} : Ideal R)

private theorem coefficientAug_ker_parameter :
    RingHom.ker (coefficientAug p) = pA :=
  (coefficientAug_ker p).trans (coefficientMaximal_eq_t p)

theorem coefficientAug_parameter : coefficientAug p t = 0 :=
  RingHom.mem_ker.mp ((coefficientAug_ker_parameter p).symm ▸
    (Ideal.subset_span (Set.mem_singleton t) : t ∈ pA))

private def quotientAug : (A ⧸ pA) →+* k :=
  Ideal.Quotient.lift pA (coefficientAug p) fun _a ha ↦
    RingHom.mem_ker.mp ((coefficientAug_ker_parameter p).symm ▸ ha)

private theorem quotientAug_comp :
    (quotientAug p).comp (Ideal.Quotient.mk pA) = coefficientAug p :=
  RingHom.ext fun _a ↦ rfl

private theorem quotientAug_injective : Function.Injective (quotientAug p) := by
  apply (RingHom.injective_iff_ker_eq_bot (quotientAug p)).mpr
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.mem_bot.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← coefficientAug_ker_parameter p,RingHom.mem_ker]
  exact (RingHom.congr_fun (quotientAug_comp p) b).symm.trans (RingHom.mem_ker.mp hx)

/-- The actual degree-preserving reduction of B, using the prime-field coefficient
augmentation. It is not a choice of an isomorphic abstract semigroup ring. -/
def gradedReduction : B →+* C₀ :=
  ((MvPolynomial.map (coefficientAug p)).comp (B).val.toRingHom).codRestrict C₀
    fun b ↦ by
      change (MvPolynomial.map (coefficientAug p)) b.val ∈ C₀
      have h := (interpolationBaseChange (coefficientAug p) t b).property
      change (MvPolynomial.map (coefficientAug p)) b.val ∈
        interpolationAlgebra (coefficientAug p t) at h
      rw [coefficientAug_parameter p] at h
      exact h

theorem gradedReduction_apply (b : B) :
    (gradedReduction p b).val = MvPolynomial.map (coefficientAug p) b.val := rfl

private theorem monomial_lift_coefficient {D L : Type*} [CommRing D] [CommRing L]
    {u : D} (F : D →+* L) (a : Fin 3 →₀ ℕ) (c : L) (v : D)
    (hv : F v = c) (g : interpolationAlgebra u)
    (hg : MvPolynomial.map F g.val = monomial a 1) :
    ∃ b : interpolationAlgebra u, MvPolynomial.map F b.val = monomial a c := by
  refine ⟨algebraMap D (interpolationAlgebra u) v * g,?_⟩
  change MvPolynomial.map F (MvPolynomial.C v * g.val) = monomial a c
  rw [(MvPolynomial.map F).map_mul,MvPolynomial.map_C,hv,hg,C_mul_monomial,mul_one]

private theorem monomial_lift_under_parameter {D L : Type*} [CommRing D] [CommRing L]
    {u : D} (F : D →+* L) (U : (D ⧸ Ideal.span {u}) →+* L)
    (hF : Function.Surjective F) (hU : U.comp (Ideal.Quotient.mk (Ideal.span {u})) = F)
    (a : Fin 3 →₀ ℕ) (ha : GoodExponent a) (c : L) :
    ∃ b : interpolationAlgebra u, MvPolynomial.map F b.val = monomial a c := by
  obtain ⟨g,hmap⟩ := parameterReduction_lifts_monomial u a ha
  have hg : MvPolynomial.map F g.val = monomial a (1:L) := by
    have hx := congrArg (MvPolynomial.map U) hmap
    rw [MvPolynomial.map_map,hU,MvPolynomial.map_monomial,map_one] at hx
    exact hx
  obtain ⟨b,hb⟩ := hF c
  exact monomial_lift_coefficient F a c b hb g hg

private theorem sum_monomial_lifts {D L : Type*} [CommRing D] [CommRing L]
    (f : D →+* MvPolynomial (Fin 3) L) (z : MvPolynomial (Fin 3) L)
    (h : ∀ a ∈ z.support, ∃ b, f b = monomial a (z.coeff a)) :
    ∃ b, f b = z := by
  classical
  let g (a : z.support) := (h a.val a.property).choose
  refine ⟨∑ a : z.support, g a, ?_⟩
  rw [map_sum f]
  calc
    _ = ∑ a : z.support, monomial a.val (z.coeff a.val) :=
      Finset.sum_congr rfl fun a _ ↦ (h a.val a.property).choose_spec
    _ = _ := by rw [Finset.sum_coe_sort z.support (fun a ↦ monomial a (z.coeff a)), ← as_sum]

theorem gradedReduction_surjective : Function.Surjective (gradedReduction p) := by
  intro z
  let F : B →+* MvPolynomial (Fin 3) k := (C₀).val.toRingHom.comp (gradedReduction p)
  have hF (a : Fin 3 →₀ ℕ) (ha : a ∈ z.val.support) :
      ∃ b : B, F b = monomial a (z.val.coeff a) :=
    monomial_lift_under_parameter (coefficientAug p) (quotientAug p)
      (coefficientAug_surjective p) (quotientAug_comp p) a
      ((mem_zero_iff_support z.val).mp z.property a (MvPolynomial.mem_support_iff.mp ha))
      (z.val.coeff a)
  obtain ⟨b,hb⟩ := sum_monomial_lifts F z.val hF
  exact ⟨b,Subtype.ext hb⟩

theorem gradedReduction_ker : RingHom.ker (gradedReduction p) = pB := by
  apply le_antisymm
  · intro b hb
    have hz : redPoly t b.val = 0 := by
      apply MvPolynomial.map_injective (quotientAug p) (quotientAug_injective p)
      rw [map_zero,redPoly,MvPolynomial.map_map,quotientAug_comp p]
      exact congrArg Subtype.val (RingHom.mem_ker.mp hb)
    simpa only [interpolationAdicIdeal,pow_one] using
      redPoly_ker (f := b) (interpolationCoefficientParameter_ne_zero p) hz
  · apply Ideal.span_le.mpr
    intro b hb
    have he : b = algebraMap A B t := (Set.mem_singleton_iff).mp hb
    subst b
    apply RingHom.mem_ker.mpr
    apply Subtype.ext
    change MvPolynomial.map (coefficientAug p) (MvPolynomial.C t) = 0
    rw [MvPolynomial.map_C,coefficientAug_parameter p,map_zero]

/-- The exact graded quotient by the coefficient parameter. -/
def gradedQuotientEquiv : (B ⧸ pB) ≃+* C₀ :=
  (Ideal.quotEquivOfEq (gradedReduction_ker p).symm).trans
    ((gradedReduction p).quotientKerEquivOfSurjective (gradedReduction_surjective p))

theorem gradedQuotientEquiv_mk (b : B) :
    gradedQuotientEquiv p (Ideal.Quotient.mk pB b) = gradedReduction p b := by
  rw [gradedQuotientEquiv,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

private abbrev VertexDenoms := (interpolationVertex t).primeCompl

/-- Precisely the image of the denominators inverted at the closed vertex. -/
abbrev SpecialDenoms : Submonoid C₀ :=
  (VertexDenoms p).map (gradedReduction p)

theorem gradedReduction_mem_vertex (b : B) :
    gradedReduction p b ∈ interpolationVertex (0:k) ↔ b ∈ interpolationVertex t := by
  change MvPolynomial.constantCoeff (gradedReduction p b).val ∈ IsLocalRing.maximalIdeal k ↔
    MvPolynomial.constantCoeff b.val ∈ IsLocalRing.maximalIdeal A
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, gradedReduction_apply,
    MvPolynomial.constantCoeff_map, ← RingHom.mem_ker, coefficientAug_ker]

/-- Reduction maps the original vertex's complement precisely onto the
complement of the positive-degree vertex of the zero-parameter algebra. -/
theorem specialDenoms_eq_vertex :
    SpecialDenoms p = (interpolationVertex (0:k)).primeCompl := by
  ext y
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact fun hy ↦ hb ((gradedReduction_mem_vertex p b).mp hy)
  · intro hy
    obtain ⟨b,rfl⟩ := gradedReduction_surjective p y
    exact ⟨b,fun hb ↦ hy ((gradedReduction_mem_vertex p b).mpr hb),rfl⟩

abbrev SpecialLocalized := Localization (SpecialDenoms p)

/-- In the target the localization is exactly at the zero-parameter vertex. -/
theorem specialLocalized_isLocalizationAtVertex :
    IsLocalization.AtPrime (SpecialLocalized p) (interpolationVertex (0:k)) := by
  change IsLocalization (interpolationVertex (0:k)).primeCompl (SpecialLocalized p)
  rw [← specialDenoms_eq_vertex p]
  infer_instance
private abbrev ringQuotient {S : Type*} [CommRing S] (J : Ideal S) := S ⧸ J
abbrev SpecialClosed := @ringQuotient R (inferInstance : CommRing R) pR

instance specialClosed_commRing : CommRing (SpecialClosed p) :=
  @Ideal.Quotient.commRing R (inferInstance : CommRing R) pR

private theorem parameterIdeal_le_vertex : pB ≤ interpolationVertex t :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (PaperCM.coefficient_mem_interpolationVertex t (interpolationCoefficientParameter_mem_maximalIdeal p)))

private theorem specialDenoms_le_nonZeroDivisors :
    SpecialDenoms p ≤ (↥C₀)⁰ := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro hz
  have hk : x ∈ RingHom.ker (gradedReduction p) := RingHom.mem_ker.mpr hz
  rw [gradedReduction_ker p] at hk
  exact hx (parameterIdeal_le_vertex p hk)

private theorem specialLocalized_injective :
    Function.Injective (algebraMap C₀ (SpecialLocalized p)) :=
  IsLocalization.injective (M := SpecialDenoms p) (SpecialLocalized p) (specialDenoms_le_nonZeroDivisors p)

instance specialLocalized_expChar : ExpChar (SpecialLocalized p) p :=
  expChar_of_injective_algebraMap (specialLocalized_injective p) p

/-- The map obtained by localizing the graded reduction along the exact
closed-vertex denominator set. -/
def closedReduction : R →+* SpecialLocalized p :=
  IsLocalization.map (S := R) (SpecialLocalized p) (gradedReduction p)
    (VertexDenoms p).le_comap_map

theorem closedReduction_on_algebraMap (b : B) :
    closedReduction p (algebraMap B R b) =
      algebraMap C₀ (SpecialLocalized p) (gradedReduction p b) :=
  IsLocalization.map_eq (S := R) (Q := SpecialLocalized p)
    (g := gradedReduction p) (VertexDenoms p).le_comap_map b

theorem closedReduction_surjective : Function.Surjective (closedReduction p) :=
  IsLocalization.map_surjective_of_surjective (VertexDenoms p) R (SpecialLocalized p)
    (g := gradedReduction p) (gradedReduction_surjective p)

theorem closedReduction_ker : RingHom.ker (closedReduction p) = pR := by
  let F := algebraMap B R
  have hcomp : (closedReduction p).comp F =
      (algebraMap C₀ (SpecialLocalized p)).comp (gradedReduction p) :=
    RingHom.ext (closedReduction_on_algebraMap p)
  calc
    _ = Ideal.map F (Ideal.comap F (RingHom.ker (closedReduction p))) :=
      (IsLocalization.map_under (VertexDenoms p) R (RingHom.ker (closedReduction p))).symm
    _ = pR := by
      rw [RingHom.comap_ker,hcomp,
        RingHom.ker_comp_of_injective (gradedReduction p) (specialLocalized_injective p),
        gradedReduction_ker p,Ideal.map_span,Set.image_singleton]
      rfl

private def equivFromExactKer {S L : Type*} [CommRing S] [CommRing L]
    (F : S →+* L) (I : Ideal S) (hker : RingHom.ker F = I) (hF : Function.Surjective F) :
    (S ⧸ I) ≃+* L :=
  (Ideal.quotEquivOfEq hker.symm).trans (F.quotientKerEquivOfSurjective hF)

private theorem equivFromExactKer_mk {S L : Type*} [CommRing S] [CommRing L]
    (F : S →+* L) (I : Ideal S) (hker : RingHom.ker F = I) (hF : Function.Surjective F)
    (x : S) : equivFromExactKer F I hker hF (Ideal.Quotient.mk I x) = F x := by
  rw [equivFromExactKer,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- The paper's literal R/tR, with the parameter in the original R,
identified with the localization of the graded special ring. -/
def closedSpecialFiberEquiv :=
  @equivFromExactKer R (SpecialLocalized p) (inferInstance : CommRing R)
    (inferInstance : CommRing (SpecialLocalized p)) (closedReduction p) pR
    (closedReduction_ker p) (closedReduction_surjective p)

/-- The canonical quotient map by the image of the coefficient parameter. -/
def closedQuotientMk :=
  @Ideal.Quotient.mk R (inferInstance : Ring R) pR inferInstance

set_option linter.defProp false in
def closedSpecialFiberEquiv_mk (r : R) :=
  @equivFromExactKer_mk R (SpecialLocalized p) (inferInstance : CommRing R)
    (inferInstance : CommRing (SpecialLocalized p)) (closedReduction p) pR
    (closedReduction_ker p) (closedReduction_surjective p) r

set_option linter.defProp false in
/-- The isomorphism agrees with coefficient reduction on actual elements
coming from B; this also marks the denominator map. -/
def closedSpecialFiberEquiv_on_algebraMap (b : B) :=
  (closedSpecialFiberEquiv_mk p (algebraMap B R b)).trans (closedReduction_on_algebraMap p b)

set_option maxHeartbeats 480000 in
instance specialClosed_expChar : ExpChar (SpecialClosed p) p :=
  (closedSpecialFiberEquiv p).toRingHom.expChar (closedSpecialFiberEquiv p).injective p

/-- The strong F-regularity assertion of the special-fibre remark, on the
actual local ring modulo its marked nonzero parameter, for every prime. -/
theorem stronglyFRegular_closedSpecialFiber :
    StronglyFRegular p (SpecialClosed p) :=
  stronglyFRegular_of_ringEquiv (closedSpecialFiberEquiv p).symm
    (stronglyFRegular_localization (SpecialDenoms p) (stronglyFRegular_specialGraded p))

/-- The degeneration has a regular special fibre in the strong Frobenius
sense although the original local ring fails the same condition. -/
theorem closedSpecialFiber_jump :
    StronglyFRegular p (SpecialClosed p) ∧ ¬ StronglyFRegular p R :=
  ⟨stronglyFRegular_closedSpecialFiber p,interpolationClosedRing_notStrong p⟩

end FRegularity.PaperSpecialFiber

#print axioms FRegularity.PaperSpecialFiber.gradedQuotientEquiv_mk
#print axioms FRegularity.PaperSpecialFiber.specialDenoms_eq_vertex
#print axioms FRegularity.PaperSpecialFiber.closedReduction_ker
#print axioms FRegularity.PaperSpecialFiber.closedSpecialFiberEquiv_mk
#print axioms FRegularity.PaperSpecialFiber.closedSpecialFiberEquiv_on_algebraMap
#print axioms FRegularity.PaperSpecialFiber.stronglyFRegular_closedSpecialFiber
#print axioms FRegularity.PaperSpecialFiber.closedSpecialFiber_jump
