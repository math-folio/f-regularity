import FRegularity.Construction.FRegPaperFreeBasis
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped BigOperators
namespace FRegularity.PaperPresentation
open MvPolynomial FRegularity.PaperFreeBasis
open scoped FRegularity.PaperFreeBasis
noncomputable section
section Generic
variable {Q D B : Type*} [CommRing Q] [CommRing D] [CommRing B] [Algebra Q D] [Algebra Q B]

theorem span_from_surjective_threeVars (g : Fin 3 → D)
    (hg : Function.Surjective (MvPolynomial.aeval g : MvPolynomial (Fin 3) Q →ₐ[Q] D))
    (hpow : ∀ i j k : ℕ, g 0 ^ i * g 1 ^ j * g 2 ^ k ∈ lowSpan (Q := Q) (g 0) (g 1) (g 2)) :
    lowSpan (Q := Q) (g 0) (g 1) (g 2) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨f,rfl⟩ := hg x
  induction f using MvPolynomial.induction_on' with
  | monomial d z =>
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, ← Algebra.smul_def]
    exact (lowSpan (Q := Q) (g 0) (g 1) (g 2)).smul_mem _ (hpow _ _ _)
  | add f g' hf hg' => rw [map_add]; exact (lowSpan (Q := Q) (g 0) (g 1) (g 2)).add_mem hf hg'

theorem bijective_of_spanning_image_basis {ι : Type*} [Fintype ι]
    (f : D →ₐ[Q] B) (v : ι → D) (w : ι → B) (hv : ∀ i, f (v i) = w i)
    (hs : Submodule.span Q (Set.range v) = ⊤)
    (hli : LinearIndependent Q w) (hspan : Submodule.span Q (Set.range w) = ⊤) :
    Function.Bijective f := by
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have hxm : x ∈ Submodule.span Q (Set.range v) := hs.symm ▸ Submodule.mem_top
    obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun Q).mp hxm
    have hg0 : Fintype.linearCombination Q w g = 0 := by
      rw [Fintype.linearCombination_apply]
      have hh := congrArg f hg
      simpa only [map_sum,map_smul,hv,hx] using hh
    have hg' : g = 0 := (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
      (hg0.trans (map_zero _).symm)
    rw [← hg,hg']
    simp
  · intro x
    have hxm : x ∈ Submodule.span Q (Set.range w) := hspan.symm ▸ Submodule.mem_top
    obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun Q).mp hxm
    refine ⟨∑ i, g i • v i,?_⟩
    simpa only [map_sum,map_smul,hv] using hg

end Generic

variable {A : Type*} [CommRing A]
variable (t : A)
local notation "Qₚ" => MvPolynomial (Fin 3) A
local notation "Pₚ" => MvPolynomial (Fin 3) Qₚ
local notation "Bₚ" => interpolationAlgebra t
local notation "aₚ" => (MvPolynomial.X 0 : Pₚ)
local notation "bₚ" => (MvPolynomial.X 1 : Pₚ)
local notation "cₚ" => (MvPolynomial.X 2 : Pₚ)
local notation "Xₚ" => (MvPolynomial.X 0 : Qₚ)
local notation "Yₚ" => (MvPolynomial.X 1 : Qₚ)
local notation "Zₚ" => (MvPolynomial.X 2 : Qₚ)
local notation "tᵩ" => (MvPolynomial.C t : Qₚ)
local notation "ηᵩ" => (MvPolynomial.C (1+t^3) : Qₚ)

section RelationTerms
variable {Q S T : Type*} [CommRing Q] [CommRing S] [CommRing T] [Algebra Q S] [Algebra Q T]

/-- Four homogeneous relations, with the large variables organized as scalars. -/
def relationTerms (x y z u e : Q) (a b c : S) : Fin 4 → S :=
  ![y • c + (u*z) • b - e • a^2,
    z • a + (u*x) • c - e • b^2,
    x • b + (u*y) • a - e • c^2,
    (x*y*z) • (1:S) + (u*x^2) • a +
      (u*y^2) • b + (u*z^2) • c - e^2 • (a*b*c)]

theorem map_relationTerms (f : S →ₐ[Q] T) (x y z u e : Q) (a b c : S) (i : Fin 4) :
    f (relationTerms x y z u e a b c i) = relationTerms x y z u e (f a) (f b) (f c) i := by
  fin_cases i <;> simp [relationTerms]
end RelationTerms

/-- The paper's three quadratics and cubic, in A[X,Y,Z][a,b,c]. -/
def definingRelations : Fin 4 → Pₚ :=
  relationTerms Xₚ Yₚ Zₚ tᵩ ηᵩ aₚ bₚ cₚ

def relationIdeal (t : A) : Ideal Pₚ := Ideal.span (Set.range (definingRelations t))
local notation "Dₚ" => Pₚ ⧸ relationIdeal t
def presEval : Pₚ →ₐ[Qₚ] Bₚ := MvPolynomial.aeval (fiberSmallGenerator t)

variable [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
open FRegularity.PaperFreeBasis

@[simp] theorem presEval_X (i : Fin 3) :
    presEval t (MvPolynomial.X i) = fiberSmallGenerator t i := MvPolynomial.aeval_X _ _

theorem relTerms_in_B (i : Fin 4) :
    relationTerms Xₚ Yₚ Zₚ tᵩ ηᵩ (fiberSmallGenerator t 0)
      (fiberSmallGenerator t 1) (fiberSmallGenerator t 2) i = 0 := by
  fin_cases i
  · change Yₚ • fiberSmallGenerator t 2 + (tᵩ*Zₚ) • fiberSmallGenerator t 1 -
       ηᵩ • (fiberSmallGenerator t 0)^2 = 0
    apply sub_eq_zero.mpr
    simp only [mul_smul,qsmul_const,qsmul_large]
    exact quadratic_A t
  · change Zₚ • fiberSmallGenerator t 0 + (tᵩ*Xₚ) • fiberSmallGenerator t 2 -
       ηᵩ • (fiberSmallGenerator t 1)^2 = 0
    apply sub_eq_zero.mpr
    simp only [mul_smul,qsmul_const,qsmul_large]
    exact quadratic_B t
  · change Xₚ • fiberSmallGenerator t 1 + (tᵩ*Yₚ) • fiberSmallGenerator t 0 -
       ηᵩ • (fiberSmallGenerator t 2)^2 = 0
    apply sub_eq_zero.mpr
    simp only [mul_smul,qsmul_const,qsmul_large]
    exact quadratic_C t
  · change (Xₚ*Yₚ*Zₚ) • (1:Bₚ) + (tᵩ*Xₚ^2) • fiberSmallGenerator t 0 +
       (tᵩ*Yₚ^2) • fiberSmallGenerator t 1 + (tᵩ*Zₚ^2) • fiberSmallGenerator t 2 -
       ηᵩ^2 • (fiberSmallGenerator t 0*fiberSmallGenerator t 1*fiberSmallGenerator t 2) = 0
    apply sub_eq_zero.mpr
    have h := PaperAudit.fiber_cubic t
    rw [map_pow] at h
    simpa only [pow_two,mul_smul,qsmul_const,qsmul_large,mul_add,mul_assoc,add_assoc,mul_one] using h

theorem presEval_relations (i : Fin 4) : presEval t (definingRelations t i) = 0 := by
  unfold definingRelations
  simpa only [map_relationTerms,presEval_X] using relTerms_in_B t i

theorem relationIdeal_le_kerEval :
    relationIdeal t ≤ RingHom.ker (presEval t).toRingHom := by
  apply Ideal.span_le.mpr
  rintro x ⟨i,rfl⟩
  exact RingHom.mem_ker.mpr (presEval_relations t i)

private def genericALift {U P S : Type*} [CommRing U] [CommRing P] [CommRing S]
    [Algebra U P] [Algebra U S] (I : Ideal P) (f : P →ₐ[U] S) (hf : I ≤ RingHom.ker f.toRingHom) :
    P ⧸ I →ₐ[U] S :=
  Ideal.Quotient.liftₐ I f (fun _ h ↦ RingHom.mem_ker.mp (hf h))

private theorem genericALift_mk {U P S : Type*} [CommRing U] [CommRing P] [CommRing S]
    [Algebra U P] [Algebra U S] (I : Ideal P) (f : P →ₐ[U] S)
    (hf : I ≤ RingHom.ker f.toRingHom) (w : P) :
    genericALift I f hf (Ideal.Quotient.mk I w) = f w := rfl

def quotientEval : Dₚ →ₐ[Qₚ] Bₚ :=
  genericALift (relationIdeal t) (presEval t) (relationIdeal_le_kerEval t)

theorem quotientEval_mk (w : Pₚ) :
    quotientEval t (Ideal.Quotient.mk (relationIdeal t) w) = presEval t w :=
  genericALift_mk (relationIdeal t) (presEval t) (relationIdeal_le_kerEval t) w

def quotientVar (i : Fin 3) : Dₚ :=
  Ideal.Quotient.mkₐ Qₚ (relationIdeal t) (MvPolynomial.X i)

theorem quotientEval_var (i : Fin 3) :
    quotientEval t (quotientVar t i) = fiberSmallGenerator t i := by
  rw [quotientVar,Ideal.Quotient.mkₐ_eq_mk,quotientEval_mk,presEval_X]

theorem quotientEval_basis (i : Fin 7) :
    quotientEval t (basisVals (quotientVar t 0) (quotientVar t 1) (quotientVar t 2) i) =
      basisVals (fiberSmallGenerator t 0) (fiberSmallGenerator t 1) (fiberSmallGenerator t 2) i := by
  fin_cases i <;> simp [basisVals,quotientEval_var]

#print axioms relationIdeal_le_kerEval
#print axioms quotientEval_basis

/-- The image of a displayed relation in the presented quotient is zero. -/
theorem quotient_relation_zero (i : Fin 4) :
    Ideal.Quotient.mkₐ Qₚ (relationIdeal t) (definingRelations t i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

local notation "αₚ" => quotientVar t 0
local notation "βₚ" => quotientVar t 1
local notation "γₚ" => quotientVar t 2

set_option backward.isDefEq.respectTransparency false in
theorem quotientQuadA :
    Yₚ • γₚ + (tᵩ*Zₚ) • βₚ = ηᵩ • αₚ^2 := by
  have h := quotient_relation_zero t 0
  change Ideal.Quotient.mkₐ Qₚ (relationIdeal t)
    (Yₚ • cₚ + (tᵩ*Zₚ) • bₚ - ηᵩ • aₚ^2) = 0 at h
  rw [map_sub,sub_eq_zero] at h
  simpa only [map_add,map_smul,map_pow,quotientVar] using h

set_option backward.isDefEq.respectTransparency false in
theorem quotientQuadB :
    Zₚ • αₚ + (tᵩ*Xₚ) • γₚ = ηᵩ • βₚ^2 := by
  have h := quotient_relation_zero t 1
  change Ideal.Quotient.mkₐ Qₚ (relationIdeal t)
    (Zₚ • aₚ + (tᵩ*Xₚ) • cₚ - ηᵩ • bₚ^2) = 0 at h
  rw [map_sub,sub_eq_zero] at h
  simpa only [map_add,map_smul,map_pow,quotientVar] using h

set_option backward.isDefEq.respectTransparency false in
theorem quotientQuadC :
    Xₚ • βₚ + (tᵩ*Yₚ) • αₚ = ηᵩ • γₚ^2 := by
  have h := quotient_relation_zero t 2
  change Ideal.Quotient.mkₐ Qₚ (relationIdeal t)
    (Xₚ • bₚ + (tᵩ*Yₚ) • aₚ - ηᵩ • cₚ^2) = 0 at h
  rw [map_sub,sub_eq_zero] at h
  simpa only [map_add,map_smul,map_pow,quotientVar] using h

set_option backward.isDefEq.respectTransparency false in
theorem quotientCubic :
    (Xₚ*Yₚ*Zₚ) • (1:Dₚ) + (tᵩ*Xₚ^2) • αₚ +
      (tᵩ*Yₚ^2) • βₚ + (tᵩ*Zₚ^2) • γₚ = ηᵩ^2 • (αₚ*βₚ*γₚ) := by
  have h := quotient_relation_zero t 3
  change Ideal.Quotient.mkₐ Qₚ (relationIdeal t)
    ((Xₚ*Yₚ*Zₚ) • (1:Pₚ) + (tᵩ*Xₚ^2) • aₚ +
      (tᵩ*Yₚ^2) • bₚ + (tᵩ*Zₚ^2) • cₚ - ηᵩ^2 • (aₚ*bₚ*cₚ)) = 0 at h
  rw [map_sub,sub_eq_zero] at h
  simpa only [map_add,map_smul,map_pow,map_mul,map_one,quotientVar] using h

private theorem inverse_smul {Q D : Type*} [CommRing Q] [AddCommMonoid D] [Module Q D]
    {d u : Q} (h : d*u=1) {r s : D} (hs : s = u • r) : r = d • s := by
  rw [hs,smul_smul,h,one_smul]

theorem quotient_powers_mem_lowSpan (hm : t ∈ IsLocalRing.maximalIdeal A) (i j k : ℕ) :
    αₚ^i*βₚ^j*γₚ^k ∈ lowSpan (Q := Qₚ) αₚ βₚ γₚ := by
  obtain ⟨e,he⟩ := eta_isUnit t hm
  let z : A := ↑e⁻¹
  have hz : z*(1+t^3) = 1 := by
    change (↑e⁻¹ : A)*(1+t^3) = 1
    rw [← he,Units.inv_mul]
  let v : Qₚ := MvPolynomial.C z
  have hv : v*ηᵩ = 1 := by rw [show v = MvPolynomial.C z from rfl,← map_mul,hz,map_one]
  have hv2 : v^2*ηᵩ^2 = 1 := by rw [← mul_pow,hv,one_pow]
  have ha : αₚ^2 = (v*Yₚ) • γₚ + (v*tᵩ*Zₚ) • βₚ := by
    simpa only [smul_add,smul_smul,mul_assoc] using inverse_smul (D := Dₚ) hv (quotientQuadA t)
  have hb : βₚ^2 = (v*Zₚ) • αₚ + (v*tᵩ*Xₚ) • γₚ := by
    simpa only [smul_add,smul_smul,mul_assoc] using inverse_smul (D := Dₚ) hv (quotientQuadB t)
  have hc : γₚ^2 = (v*Xₚ) • βₚ + (v*tᵩ*Yₚ) • αₚ := by
    simpa only [smul_add,smul_smul,mul_assoc] using inverse_smul (D := Dₚ) hv (quotientQuadC t)
  have hd : αₚ*βₚ*γₚ = (v^2*Xₚ*Yₚ*Zₚ) • (1:Dₚ) +
      (v^2*tᵩ*Xₚ^2) • αₚ + (v^2*tᵩ*Yₚ^2) • βₚ + (v^2*tᵩ*Zₚ^2) • γₚ := by
    simpa only [smul_add,smul_smul,mul_assoc] using inverse_smul (D := Dₚ) hv2 (quotientCubic t)
  exact powers_mem_lowSpan αₚ βₚ γₚ _ _ _ _ _ _ _ _ _ _ ha hb hc hd i j k

set_option maxHeartbeats 450000 in
theorem quotient_lowSpan (hm : t ∈ IsLocalRing.maximalIdeal A) :
    lowSpan (Q := Qₚ) αₚ βₚ γₚ = ⊤ := by
  have he : Ideal.Quotient.mkₐ Qₚ (relationIdeal t) = MvPolynomial.aeval (quotientVar t) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  apply span_from_surjective_threeVars (quotientVar t) _ (quotient_powers_mem_lowSpan t hm)
  rw [← he]
  exact Ideal.Quotient.mkₐ_surjective Qₚ (relationIdeal t)

theorem quotientEval_bijective (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    Function.Bijective (quotientEval t) :=
  bijective_of_spanning_image_basis _ _ _ (quotientEval_basis t)
    (quotient_lowSpan t hm) (actual_basisVals_linearIndependent t ht hm)
    (actual_lowSpan_eq_top t ht hm)

theorem ker_presEval_eq (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    RingHom.ker (presEval t).toRingHom = relationIdeal t := by
  apply le_antisymm _ (relationIdeal_le_kerEval t)
  intro f hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (quotientEval_bijective t ht hm).1
  rw [map_zero]
  exact RingHom.mem_ker.mp hf

def exactPresentation (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) : Dₚ ≃ₐ[Qₚ] Bₚ :=
  AlgEquiv.ofBijective _ (quotientEval_bijective t ht hm)

#print axioms quotientEval_bijective
#print axioms ker_presEval_eq
#print axioms exactPresentation

end
end FRegularity.PaperPresentation