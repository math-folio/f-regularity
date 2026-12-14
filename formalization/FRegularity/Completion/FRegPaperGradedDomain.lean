module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Algebra.Ring.Basic
public import FRegularity.Completion.FRegPaperCompletedWitness
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Filtration
public import FRegularity.Upstream.AdicNoetherian
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import FRegularity.Foundations.FRegPaperGBridge

/-!
# An independent graded proof that the completed interpolation ring is a domain

The cofinal filtrations and the graded ambient comparison identify the
kernel of the completed reduction map to a three-variable power-series
ring with the coefficient parameter ideal. This also embeds the completed
special fiber into that power-series ring. The regular-parameter lift uses
Krull intersection and the order of each nonzero element, not a domain
assumption on the completion. This proof does not use Frobenius splittings.
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option warningAsError true
open Ideal AdicCompletion

namespace FRegularity.Excellence.DomainCompletion
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
variable (f : R →+* S) (hf : I ≤ J.comap f)

include hf in
theorem pow_le_comap (n : ℕ) : I^n ≤ (J^n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hf) n

def quotientMap (n : ℕ) : R ⧸ I^n →+* S ⧸ J^n :=
  Ideal.quotientMap (J^n) f (pow_le_comap I J f hf n)

-- Unlike the Type 0 comparison in GBridge, this identity is needed at arbitrary universes.
private theorem eval_factorPow {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (evalₐ I n x) = evalₐ I m x := by
  have hh := x.prop h
  let g := (Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (I^m))).toAlgHom
  have w := congrArg g hh
  refine Eq.trans ?_ w
  change Ideal.Quotient.factor _ ((Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (I^n))) (x.val n)) = _
  generalize z : x.val n = y
  refine Quotient.inductionOn' y ?_
  intro r
  rfl

theorem quotientMaps_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow J h).comp
      ((quotientMap I J f hf n).comp (evalₐ I n).toRingHom) =
      (quotientMap I J f hf m).comp (evalₐ I m).toRingHom := by
  ext x
  change Ideal.Quotient.factorPow J h (quotientMap I J f hf n (evalₐ I n x)) =
    quotientMap I J f hf m (evalₐ I m x)
  have hh := eval_factorPow I h x
  rw [← hh]
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  rw [← ha]
  rfl

def completionMap : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J
    (fun n ↦ (quotientMap I J f hf n).comp (evalₐ I n).toRingHom)
    (fun h ↦ quotientMaps_compatible I J f hf h)


theorem eval_completionMap (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (completionMap I J f hf x) = quotientMap I J f hf n (evalₐ I n x) := by
  unfold completionMap
  exact AdicCompletion.evalₐ_liftRingHom J
    (fun n ↦ (quotientMap I J f hf n).comp (evalₐ I n).toRingHom)
    (fun h ↦ quotientMaps_compatible I J f hf h) n x

theorem completionMap_injective
    (cof : ∀ n, ∃ m ≥ n, (J^m).comap f ≤ I^n) :
    Function.Injective (completionMap I J f hf) := by
  apply (injective_iff_map_eq_zero (completionMap I J f hf)).mpr
  intro x hx
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨m,hm,hc⟩ := cof n
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I m x)
  have hval := congrArg (evalₐ J m) hx
  have hv : quotientMap I J f hf m (evalₐ I m x) = 0 := by
    exact (eval_completionMap I J f hf m x).symm.trans (hval.trans (_root_.map_zero _))
  rw [← hr] at hv
  change Ideal.Quotient.mk (J^m) (f r) = 0 at hv
  have hs : f r ∈ J^m := Ideal.Quotient.eq_zero_iff_mem.mp hv
  have hrn : r ∈ I^n := hc hs
  have he := eval_factorPow I hm x
  rw [← he, ← hr]
  change Ideal.Quotient.mk (I^n) r = (evalₐ I n) 0
  rw [_root_.map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hrn

theorem completionMap_algebraMap (a : R) :
    completionMap I J f hf (algebraMap R (AdicCompletion I R) a) =
      algebraMap S (AdicCompletion J S) (f a) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [eval_completionMap, AlgHom.commutes, AlgHom.commutes]
  rfl

section Kernel

variable [IsNoetherianRing R] [I.IsMaximal] (K : Ideal R)

theorem completionMap_ker_eq_of_cofinal_sup
    (hkI : K ≤ I) (hkf : K ≤ RingHom.ker f)
    (cof : ∀ n, ∃ m ≥ n, (J^m).comap f ≤ I^n ⊔ K) :
    RingHom.ker (completionMap I J f hf) = K.map (algebraMap R (AdicCompletion I R)) := by
  let T := AdicCompletion I R
  let a := algebraMap R T
  let L := K.map a
  let V := T ⧸ L
  let q := Ideal.Quotient.mk L
  let M := (I.map a).map q
  have : (I.map a).IsMaximal :=
    AdicCompletion.isMaximal_map_of_le I I le_rfl I.fg_of_isNoetherianRing
  have : IsAdicComplete (I.map a) T := AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  have : IsLocalRing T := isLocalRing_of_isAdicComplete_maximal (I.map a)
  have hmax : IsLocalRing.maximalIdeal T = I.map a :=
    (IsLocalRing.eq_maximalIdeal (show (I.map a).IsMaximal from inferInstance)).symm
  have hL : L ≤ IsLocalRing.maximalIdeal T := by
    rw [hmax]
    exact Ideal.map_mono hkI
  have : Nontrivial V := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal T).ne_top hL)
  have : IsLocalRing V := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hm : M ≠ ⊤ := by
    intro h
    have hq := congrArg (Ideal.comap q) h
    change (Ideal.map q (I.map a)).comap q = (⊤ : Ideal V).comap q at hq
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.mpr (Ideal.map_mono hkI), Ideal.comap_top] at hq
    exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top (hmax.trans hq)
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    have hx' : ∀ n : ℕ, q x ∈ M^n := by
      intro n
      obtain ⟨m,hmn,hc⟩ := cof n
      obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I m x)
      have hv : quotientMap I J f hf m (evalₐ I m x) = 0 := by
        rw [← eval_completionMap]
        rw [RingHom.mem_ker.mp hx, _root_.map_zero]
      rw [← hr] at hv
      change Ideal.Quotient.mk (J^m) (f r) = 0 at hv
      have hfr : f r ∈ J^m := Ideal.Quotient.eq_zero_iff_mem.mp hv
      have hrk : r ∈ I^n ⊔ K := hc (show r ∈ (J^m).comap f from hfr)
      have hcomp : evalₐ I n (a r) = evalₐ I n x := by
        have hh := eval_factorPow I hmn x
        rw [← hr] at hh
        exact hh
      have hsub : x - a r ∈ (I.map a)^n := by
        rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
          AdicCompletion.pow_smul_top_eq_ker_eval (I := I) I.fg_of_isNoetherianRing]
        change eval I R n (x-a r) = 0
        let e := Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (I^n))
        apply e.injective
        change (evalₐ I n) (x-a r) = e 0
        rw [map_sub, hcomp, sub_self, _root_.map_zero]
      have hsubq : q (x-a r) ∈ M^n := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hsub
      have hmap : ((I^n ⊔ K).map a).map q = M^n := by
        rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_sup, Ideal.map_pow]
        have hz : L.map q = ⊥ := Ideal.map_quotient_self L
        rw [show (Ideal.map a K).map q = L.map q from rfl, hz, sup_bot_eq]
      have hrq : q (a r) ∈ M^n := hmap ▸ Ideal.mem_map_of_mem q (Ideal.mem_map_of_mem a hrk)
      have hadd := Ideal.add_mem (M^n) hsubq hrq
      rw [← map_add, sub_add_cancel] at hadd
      exact hadd
    have hh : q x ∈ ⨅ n : ℕ, M^n := Ideal.mem_iInf.mpr hx'
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing M hm] at hh
    exact Ideal.mem_bot.mp hh
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change completionMap I J f hf (a r) = 0
    rw [completionMap_algebraMap, RingHom.mem_ker.mp (hkf hr), _root_.map_zero]
end Kernel

#print axioms completionMap_ker_eq_of_cofinal_sup
section MaxLocal
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable (P : Ideal A) [P.IsMaximal] [IsLocalization.AtPrime B P] [IsLocalRing B]

theorem comparison_max :
    P ≤ (IsLocalRing.maximalIdeal B).comap (algebraMap A B) :=
  Ideal.map_le_iff_le_comap.mp (IsLocalization.AtPrime.map_eq_maximalIdeal P B).le

private theorem equivQuot_factor {m n : ℕ} (h : m ≤ n) (z : A ⧸ P^n) :
    IsLocalization.AtPrime.equivQuotMaximalIdealPow P B m (Ideal.Quotient.factorPow P h z) =
      Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal B) h
        (IsLocalization.AtPrime.equivQuotMaximalIdealPow P B n z) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

private def localInvStep (n : ℕ) :
    AdicCompletion (IsLocalRing.maximalIdeal B) B →+* (A ⧸ P^n) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow P B n).symm.toRingHom.comp
    (evalₐ (IsLocalRing.maximalIdeal B) n).toRingHom

private theorem localInvStep_compat {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow P h).comp (localInvStep (B := B) P n) = localInvStep (B := B) P m := by
  apply RingHom.ext
  intro x
  apply (IsLocalization.AtPrime.equivQuotMaximalIdealPow P B m).injective
  change IsLocalization.AtPrime.equivQuotMaximalIdealPow P B m
      (Ideal.Quotient.factorPow P h ((IsLocalization.AtPrime.equivQuotMaximalIdealPow P B n).symm
        (evalₐ (IsLocalRing.maximalIdeal B) n x))) =
      IsLocalization.AtPrime.equivQuotMaximalIdealPow P B m
        ((IsLocalization.AtPrime.equivQuotMaximalIdealPow P B m).symm
          (evalₐ (IsLocalRing.maximalIdeal B) m x))
  rw [equivQuot_factor (P := P) (B := B), AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact eval_factorPow _ h x

private def localInv :
    AdicCompletion (IsLocalRing.maximalIdeal B) B →+* AdicCompletion P A :=
  AdicCompletion.liftRingHom P (localInvStep (B := B) P) (fun h ↦ localInvStep_compat (B := B) P h)

private theorem localInv_eval (n : ℕ) (x : AdicCompletion (IsLocalRing.maximalIdeal B) B) :
    evalₐ P n (localInv (B := B) P x) = localInvStep (B := B) P n x :=
  AdicCompletion.evalₐ_liftRingHom P (localInvStep (B := B) P) (fun h ↦ localInvStep_compat (B := B) P h) n x

theorem completionLocalization_bijective :
    Function.Bijective (completionMap P (IsLocalRing.maximalIdeal B) (algebraMap A B) (comparison_max (B := B) P)) := by
  constructor
  · apply completionMap_injective
    intro n
    exact ⟨n,le_rfl,(IsLocalization.AtPrime.under_maximalIdeal_pow P B n).le⟩
  · intro x
    refine ⟨localInv (B := B) P x,?_⟩
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [eval_completionMap, localInv_eval]
    have he : ∀ y : A ⧸ P^n,
      quotientMap P (IsLocalRing.maximalIdeal B) (algebraMap A B) (comparison_max (B := B) P) n y =
        IsLocalization.AtPrime.equivQuotMaximalIdealPow P B n y := by
      intro y
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      rfl
    rw [he]
    exact AlgEquiv.apply_symm_apply _ _

def completionLocalizationEquiv :
    AdicCompletion P A ≃+* AdicCompletion (IsLocalRing.maximalIdeal B) B :=
  RingEquiv.ofBijective _ (completionLocalization_bijective (B := B) P)

#print axioms completionLocalizationEquiv
end MaxLocal

#print axioms completionMap_injective
end
end FRegularity.Excellence.DomainCompletion
open Ideal
open scoped nonZeroDivisors
namespace FRegularity.Excellence.DomainCompletion
variable {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (t : S)

theorem exists_finite_t_order (hm : t ∈ IsLocalRing.maximalIdeal S) {a : S} (ha : a ≠ 0) :
    ∃ n : ℕ, ∃ a₀ : S, a = t^n*a₀ ∧ a₀ ∉ Ideal.span {t} := by
  classical
  let J : Ideal S := Ideal.span {t}
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))
  have hfind : ∃ n : ℕ, a ∉ J^n := by
    by_contra! h
    apply ha
    have ha' : a ∈ ⨅ n : ℕ, J^n := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing J hJ] at ha'
    exact Ideal.mem_bot.mp ha'
  let N := Nat.find hfind
  have hp : 0 < N := by
    by_contra! hn
    have hn' : N = 0 := Nat.eq_zero_of_le_zero hn
    have hh : a ∉ J^N := Nat.find_spec hfind
    rw [hn', pow_zero, Ideal.one_eq_top] at hh
    exact hh Submodule.mem_top
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel hp
  have hb : a ∈ J^(N-1) := not_not.mp (Nat.find_min hfind (Nat.sub_lt hp Nat.zero_lt_one))
  have ha₁ : a ∈ Ideal.span {t^(N-1)} := by
    simpa only [J, Ideal.span_singleton_pow] using hb
  obtain ⟨a₀,ha₀⟩ := Ideal.mem_span_singleton.mp ha₁
  refine ⟨N-1,a₀,ha₀,?_⟩
  intro hh
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hh
  have hx : t^(N-1)*a₀ ∈ J^N := by
    rw [hr,← mul_assoc,← pow_succ,hN]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton t)) N)
  have hy : a ∈ J^N := by simpa only [ha₀] using hx
  exact (show a ∉ J^N from Nat.find_spec hfind) hy

theorem isDomain_of_regular_parameter (hm : t ∈ IsLocalRing.maximalIdeal S) (ht : t ∈ S⁰)
    [IsDomain (S ⧸ Ideal.span {t})] : IsDomain S := by
  let J : Ideal S := Ideal.span {t}
  refine @NoZeroDivisors.to_isDomain S _ _ ⟨?_⟩
  intro a b hab
  by_contra! hz
  obtain ⟨m,a₀,ha,ha₀⟩ := exists_finite_t_order t hm hz.1
  obtain ⟨n,b₀,hb,hb₀⟩ := exists_finite_t_order t hm hz.2
  have hreg : t^(m+n) ∈ S⁰ := pow_mem ht _
  have hh : t^(m+n)*(a₀*b₀) = 0 := by
    rw [pow_add]
    calc _ = (t^m*a₀)*(t^n*b₀) := by ac_rfl
         _ = 0 := by rw [← ha, ← hb, hab]
  have hzero : a₀*b₀ = 0 := (mem_nonZeroDivisors_iff_left.mp hreg) _ hh
  have hprod : Ideal.Quotient.mk J a₀ * Ideal.Quotient.mk J b₀ = 0 := by
    rw [← map_mul,hzero,_root_.map_zero]
  rcases mul_eq_zero.mp hprod with h | h
  · exact ha₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · exact hb₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
#print axioms isDomain_of_regular_parameter
end FRegularity.Excellence.DomainCompletion
open Ideal MvPolynomial
namespace FRegularity.Excellence.DomainCompletion
noncomputable section
variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
variable {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
local notation "B" => interpolationAlgebra t
local notation "P" => InterpolationPolynomialRing A
local notation "m" => interpolationVertex t

def vertexPowImage (n : ℕ) : Submodule A P :=
  Submodule.map (interpolationAlgebra t).val.toLinearMap ((m ^ n).restrictScalars A)

theorem positive_piece_to_vertex {f : P} {d : ℕ} (hd : 0 < d)
    (hf : f ∈ interpolationPiece t d) :
    (⟨f, mem_interpolationAlgebra_of_piece hf⟩ : B) ∈ m := by
  have hh := (mem_interpolationPiece.mp hf).1
  have hc : f.coeff 0 = 0 := by
    by_contra hn
    have he := hh hn
    simp at he
    omega
  change f.constantCoeff ∈ IsLocalRing.maximalIdeal A
  rw [constantCoeff_eq, hc]
  exact (IsLocalRing.maximalIdeal A).zero_mem

theorem six_to_vertex : interpolationSix t ≤ vertexPowImage (t := t) 1 := by
  apply Submodule.span_le.mpr
  intro f hf
  have h : f ∈ interpolationPiece t 1 := by
    rcases hf with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact fiberSmallPolynomial_mem_piece t i
    · exact fiberLargePolynomial_mem_piece t i
  refine ⟨⟨f,mem_interpolationAlgebra_of_piece h⟩, ?_, rfl⟩
  change (⟨f,mem_interpolationAlgebra_of_piece h⟩ : B) ∈ m^1
  rw [pow_one]
  exact positive_piece_to_vertex (by decide) h

theorem vertexPowImage_mul (i j : ℕ) :
    vertexPowImage (t := t) i * vertexPowImage (t := t) j ≤ vertexPowImage (t := t) (i+j) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
  refine ⟨f*g, ?_, rfl⟩
  change f*g ∈ m^(i+j)
  rw [pow_add]
  exact Ideal.mul_mem_mul hf hg

include ht hm in
theorem piece_to_pow_vertex (n : ℕ) :
    interpolationPiece t n ≤ vertexPowImage (t := t) n := by
  rw [interpolationPiece_eq_six_pow ht hm]
  induction n with
  | zero =>
    rw [pow_zero]
    apply Submodule.one_le.mpr
    exact ⟨1, by simp, rfl⟩
  | succ n ih =>
    rw [pow_succ]
    exact Submodule.mul_le.mpr fun _ hf _ hg ↦
      vertexPowImage_mul n 1 (Submodule.mul_mem_mul (ih hf) (six_to_vertex hg))

theorem projection_mem_piece {f : P} (hf : f ∈ B) (d : ℕ) :
    homogeneousComponent d f ∈ (if 4 ∣ d then interpolationPiece t (d / 4) else ⊥) := by
  classical
  let U := if 4 ∣ d then interpolationPiece t (d / 4) else (⊥ : Submodule A P)
  have h : (⨆ n, interpolationPiece t n) ≤ U.comap (homogeneousComponent d) := by
    apply iSup_le
    intro n u hu
    change homogeneousComponent d u ∈ U
    rw [homogeneousComponent_of_mem (mem_interpolationPiece.mp hu).1]
    by_cases hd : d = 4 * n
    · subst d
      simpa [U] using hu
    · rw [ite_eq_right hd]
      exact Submodule.zero_mem _
  exact h hf

def redPoly (t : A) : P →+* MvPolynomial (Fin 3) (A ⧸ Ideal.span {t}) :=
  MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t}))

theorem redPoly_homogeneousComponent_zero {f : P} {d N : ℕ} (hd : d < N)
    (hf : redPoly t f ∈ idealOfVars (Fin 3) (A ⧸ Ideal.span {t}) ^ N) :
    redPoly t (homogeneousComponent d f) = 0 := by
  ext e
  have he : (redPoly t (homogeneousComponent d f)).coeff e =
      (Ideal.Quotient.mk (Ideal.span {t})) ((homogeneousComponent d f).coeff e) := coeff_map _ _ _
  rw [he, coeff_homogeneousComponent]
  by_cases h : e.degree = d
  · rw [ite_eq_left h]
    simpa [redPoly,coeff_map] using (mem_pow_idealOfVars_iff' N (redPoly t f)).mp hf e (h.symm ▸ hd)
  · simp [h]

include ht in
theorem redPoly_ker {f : B} (h : redPoly t f.val = 0) :
    f ∈ interpolationAdicIdeal t 1 := by
  have hS := interpolationSaturation (t := t) (fun _ h ↦ (mul_eq_zero.mp h).resolve_left ht) 1
  change RingHom.ker (interpolationReduction t 1) = _ at hS
  rw [← hS, RingHom.mem_ker]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change f.val ∈ interpolationParameterIdeal t 1
  have hh : f.val ∈ Ideal.map MvPolynomial.C (Ideal.span {t}) := by
    apply MvPolynomial.mem_map_C_iff.mpr
    intro e
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (coeff_map _ f.val e).symm.trans (by rw [show
      MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t})) f.val = 0 from h] ; simp)
  simpa only [interpolationParameterIdeal, pow_one, MvPolynomial.algebraMap_eq,
    Ideal.map_span, Set.image_singleton] using hh

include ht hm in
theorem graded_ambient_comparison (N : ℕ) (f : B)
    (hf : redPoly t f.val ∈ idealOfVars (Fin 3) (A ⧸ Ideal.span {t}) ^ (4*N)) :
    f ∈ m^N ⊔ interpolationAdicIdeal t 1 := by
  classical
  have hp (j : ℕ) : homogeneousComponent j f.val ∈ B := by
    have h := projection_mem_piece f.property j
    split_ifs at h with hd
    · exact mem_interpolationAlgebra_of_piece h
    · have hz : homogeneousComponent j f.val = 0 := by simpa using h
      rw [hz]
      exact (interpolationAlgebra t).zero_mem
  let g (j : ℕ) : B := ⟨homogeneousComponent j f.val, hp j⟩
  have he : ∑ j ∈ Finset.range (f.val.totalDegree + 1), g j = f := by
    apply Subtype.ext
    change (interpolationAlgebra t).val (∑ j ∈ Finset.range (f.val.totalDegree + 1), g j) = f.val
    rw [map_sum]
    exact sum_homogeneousComponent f.val
  rw [← he]
  apply Ideal.sum_mem
  intro j hj
  by_cases hj' : j < 4*N
  · exact (show interpolationAdicIdeal t 1 ≤ m^N ⊔ interpolationAdicIdeal t 1 from le_sup_right)
      (redPoly_ker ht (redPoly_homogeneousComponent_zero hj' hf))
  · have hh := projection_mem_piece f.property j
    split_ifs at hh with hd
    · obtain ⟨d, rfl⟩ := hd
      have hd : N ≤ d := by omega
      have hdiv : 4 * d / 4 = d := by omega
      rw [hdiv] at hh
      obtain ⟨z,hz,heq⟩ := piece_to_pow_vertex ht hm d hh
      have hzg : z = g (4*d) := Subtype.ext heq
      have hz' : z ∈ m^d := hz
      rw [hzg] at hz'
      exact (show m^N ≤ m^N ⊔ interpolationAdicIdeal t 1 from le_sup_left)
        (Ideal.pow_le_pow_right hd hz')
    · have hp0 : homogeneousComponent j f.val = 0 := by simpa using hh
      have hzero : g j = 0 := Subtype.ext hp0
      rw [hzero]
      exact Ideal.zero_mem _

#print axioms graded_ambient_comparison
end
end FRegularity.Excellence.DomainCompletion

namespace FRegularity.Excellence.DomainCompletion
noncomputable section
variable {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
variable {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
local notation "B" => interpolationAlgebra t
local notation "m" => interpolationVertex t
abbrev FiberCoeffs (t : A) := A ⧸ (Ideal.span ({t} : Set A))
abbrev FiberPoly (t : A) := MvPolynomial (Fin 3) (FiberCoeffs t)
abbrev fiberAug (t : A) : Ideal (FiberPoly t) :=
  MvPolynomial.idealOfVars (Fin 3) (FiberCoeffs t)
local notation "W" => FiberPoly t
local notation "j" => fiberAug t

def interpolationRed (t : A) : interpolationAlgebra t →+* MvPolynomial (Fin 3) (A ⧸ Ideal.span {t}) :=
  (redPoly t).comp (interpolationAlgebra t).val.toRingHom

theorem red_maps_vertex (hmax : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    m ≤ Ideal.comap (interpolationRed t) j := by
  intro b hb
  change (interpolationRed t b) ∈ j
  change (interpolationRed t b) ∈ MvPolynomial.idealOfVars (Fin 3) (FiberCoeffs t)
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 3) (FiberCoeffs t)),
    MvPolynomial.mem_pow_idealOfVars_iff']
  intro u hu
  have hz : u = 0 := (Finsupp.degree_eq_zero_iff u).mp (by omega)
  subst u
  change (redPoly t b.val).coeff 0 = 0
  rw [redPoly, MvPolynomial.coeff_map]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← hmax]
  exact hb

theorem red_kills_parameter :
    (Ideal.span {algebraMap A B t} : Ideal B) ≤ RingHom.ker (interpolationRed t) := by
  apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  change (interpolationRed t) (algebraMap A B t) = 0
  change redPoly t (algebraMap A (InterpolationPolynomialRing A) t) = 0
  rw [MvPolynomial.algebraMap_eq, redPoly, MvPolynomial.map_C,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t)), _root_.map_zero]


include ht hm in
set_option maxHeartbeats 1200000 in
theorem graded_completion_kernel
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    RingHom.ker (completionMap m j (interpolationRed t) (red_maps_vertex hmax)) =
      Ideal.span {algebraMap B (AdicCompletion m B) (algebraMap A B t)} := by
  have : Algebra.FiniteType A B := interpolationAlgebra_finiteType ht hm
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let U := AdicCompletion m B
  let i := algebraMap B U
  let b := algebraMap A B t
  let k := (Ideal.span {b} : Ideal B)
  have hk : k ≤ m := by
    apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change (MvPolynomial.constantCoeff (algebraMap A (InterpolationPolynomialRing A) t))
      ∈ IsLocalRing.maximalIdeal A
    simpa using hm
  rw [show Ideal.span {i b} = k.map i by
    change Ideal.span {i b} = (Ideal.span {b}).map i
    rw [Ideal.map_span,Set.image_singleton]]
  apply completionMap_ker_eq_of_cofinal_sup _ _ _ _ k hk red_kills_parameter
  intro N
  refine ⟨4*N, by omega,?_⟩
  intro x hx
  have hh : redPoly t x.val ∈ j^(4*N) := hx
  simpa only [interpolationAdicIdeal,pow_one,k,b] using graded_ambient_comparison ht hm N x hh

include ht hm in
theorem preLocalized_interpolationCompletion_fiber_embedding
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    let U := AdicCompletion m B
    let h := (Ideal.span {algebraMap B U (algebraMap A B t)} : Ideal U)
    ∃ e : (U ⧸ h) →+* MvPowerSeries (Fin 3) (FiberCoeffs t), Function.Injective e := by
  intro U h
  let f := completionMap m j (interpolationRed t) (red_maps_vertex hmax)
  have he : RingHom.ker f = h := graded_completion_kernel ht hm hmax
  let hh (x : U) (hx : x ∈ h) : f x = 0 := RingHom.mem_ker.mp (he.symm ▸ hx)
  let e := Ideal.Quotient.lift h f hh
  let E := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 3) (FiberCoeffs t)).symm
  exact ⟨E.toRingHom.comp e, E.injective.comp ((Ideal.injective_lift_iff hh).mpr he)⟩

include ht hm in
set_option maxHeartbeats 1200000 in
theorem preLocalized_interpolationCompletion_domain
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span {t}) :
    IsDomain (AdicCompletion m B) := by
  have : Algebra.FiniteType A B := interpolationAlgebra_finiteType ht hm
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : (Ideal.span {t} : Ideal A).IsMaximal := hmax ▸ IsLocalRing.maximalIdeal.isMaximal A
  let U := AdicCompletion m B
  let V := AdicCompletion j W
  let i := algebraMap B U
  let b := algebraMap A B t
  let k := (Ideal.span {b} : Ideal B)
  let k' := (Ideal.span {i b} : Ideal U)
  have hk : k ≤ m := by
    apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change (MvPolynomial.constantCoeff (algebraMap A (InterpolationPolynomialRing A) t))
      ∈ IsLocalRing.maximalIdeal A
    simpa using hm
  have : IsDomain (FiberCoeffs t) := Ideal.Quotient.isDomain _
  have : IsDomain (MvPowerSeries (Fin 3) (FiberCoeffs t)) := NoZeroDivisors.to_isDomain _
  have hV : IsDomain V :=
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 3) (FiberCoeffs t)).symm.toRingEquiv.toMulEquiv.isDomain _
  let f := completionMap m j (interpolationRed t) (red_maps_vertex hmax)
  have he : RingHom.ker f = k' := graded_completion_kernel ht hm hmax
  have : k'.IsPrime := he ▸ RingHom.ker_isPrime f
  have : (Ideal.map i m).IsMaximal :=
    AdicCompletion.isMaximal_map_of_le m m le_rfl (Ideal.fg_of_isNoetherianRing m)
  have : IsAdicComplete (Ideal.map i m) U := AdicCompletion.isAdicComplete_self m (Ideal.fg_of_isNoetherianRing m)
  have : IsLocalRing U := isLocalRing_of_isAdicComplete_maximal (Ideal.map i m)
  have hmb : i b ∈ IsLocalRing.maximalIdeal U := by
    rw [← IsLocalRing.eq_maximalIdeal (show (Ideal.map i m).IsMaximal from inferInstance)]
    exact Ideal.mem_map_of_mem i (hk (Ideal.subset_span (Set.mem_singleton b)))
  have hbr : b ∈ B⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hb
    apply ht
    apply MvPolynomial.C_injective (σ := Fin 3)
    have hc := congrArg Subtype.val hb
    simpa [b,MvPolynomial.algebraMap_eq] using hc
  exact isDomain_of_regular_parameter (i b) hmb (flat_map_regular hbr)

theorem interpolationCoefficient_maximal_eq_span (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal (InterpolationCoefficientRing p) =
      Ideal.span {interpolationCoefficientParameter p} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (interpolationCoefficientPrime p)
    (InterpolationCoefficientRing p)]
  change (Ideal.span {Polynomial.X}).map
    (algebraMap (Polynomial (ZMod p)) (InterpolationCoefficientRing p)) =
      Ideal.span {interpolationCoefficientParameter p}
  rw [Ideal.map_span, Set.image_singleton]
  rfl

end
end FRegularity.Excellence.DomainCompletion

namespace FRegularity
open Excellence.DomainCompletion
set_option maxHeartbeats 1200000 in
theorem isDomain_interpolationVertexCompletion_graded (p : ℕ) [Fact p.Prime] :
    IsDomain (InterpolationVertexCompletion p) := by
  let t := interpolationCoefficientParameter p
  let P := interpolationVertex t
  have : IsDomain (AdicCompletion P (interpolationAlgebra t)) :=
    preLocalized_interpolationCompletion_domain (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p) (interpolationCoefficient_maximal_eq_span p)
  exact (completionLocalizationEquiv (B := InterpolationClosedRing p) P).symm.toMulEquiv.isDomain _
#print axioms Excellence.DomainCompletion.graded_completion_kernel
#print axioms Excellence.DomainCompletion.preLocalized_interpolationCompletion_fiber_embedding
#print axioms isDomain_interpolationVertexCompletion_graded
end FRegularity
