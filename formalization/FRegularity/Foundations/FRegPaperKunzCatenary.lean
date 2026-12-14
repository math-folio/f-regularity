module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Regular.Free
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
public import FRegularity.Foundations.FExcellent

/-!
# Kunz's criterion, the J-2 property, and the affine catenary bridge

This module preserves the previously checked auxiliary proofs for the
F-regularity paper and places their former scratch dependencies under one
project import. No literature axiom is used by the audited declarations below.
-/

@[expose] public section
set_option warningAsError true

/- FRegIndependent -/
/-! Independent generators in the sense of Lech, expressed via the
coefficient of a single generator. Compare Stacks, Tags 0EBU, 0EC0. -/
noncomputable section
namespace FRegularity.Kunz
open Ideal
variable {R ι : Type} [CommRing R] [DecidableEq ι]

def terms (s : Finset ι) (x : ι → R) := Ideal.span (x '' (s : Set ι))

def Independent (s : Finset ι) (x : ι → R) :=
  ∀ i ∈ s, ∀ a : R, a * x i ∈ terms (s.erase i) x → a ∈ terms s x

variable {s t : Finset ι} {x y : ι → R} {i j : ι} {a b : R}

omit [DecidableEq ι] in
theorem terms_mem (h : i ∈ s) : x i ∈ terms s x :=
  Ideal.subset_span ⟨i,h,rfl⟩

omit [DecidableEq ι] in
theorem terms_le (h : t ⊆ s) : terms t x ≤ terms s x :=
  Ideal.span_le.mpr fun _ ⟨_,m,e⟩ ↦ e ▸ terms_mem (h m)

omit [DecidableEq ι] in
theorem terms_congr (h : ∀ u ∈ s, x u = y u) : terms s x = terms s y :=
  congrArg Ideal.span (Set.image_congr h)

theorem terms_part (h : i ∈ s) : terms s x = terms (s.erase i) x ⊔ Ideal.span {x i} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,m,rfl⟩
    by_cases w : j = i
    · subst j;exact (le_sup_right : Ideal.span {x i} ≤ _)
        (Ideal.subset_span (Set.mem_singleton _))
    exact (le_sup_left : terms (s.erase i) x ≤ _) (terms_mem (Finset.mem_erase.mpr ⟨w,m⟩))
  exact sup_le (terms_le (Finset.erase_subset _ _))
    ((Ideal.span_singleton_le_iff_mem _).mpr (terms_mem h))

theorem terms_decompose (h : i ∈ s) (w : a ∈ terms s x) :
    ∃ d : R, a - d * x i ∈ terms (s.erase i) x := by
  rw [terms_part h] at w
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp w
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hc
  exact ⟨d,by simpa only [mul_comm d,add_sub_cancel_right] using hb⟩

/-- Removing a factor of one generator preserves independence. -/
theorem Independent.shrink (hx : Independent s x) (hi : i ∈ s)
    (e : x i = y i * b) (same : ∀ k ≠ i, y k = x k) : Independent s y := by
  have t : terms (s.erase i) x = terms (s.erase i) y :=
    terms_congr fun u hu ↦ (same u (Finset.mem_erase.mp hu).1).symm
  have sub : terms s x ≤ terms s y := by
    rw [terms_part hi,t]
    exact sup_le (terms_le (Finset.erase_subset _ _))
      ((Ideal.span_singleton_le_iff_mem _).mpr (e.symm ▸ Ideal.mul_mem_right _ _ (terms_mem hi)))
  intro j hj a h
  by_cases u : j = i
  · subst j
    apply sub
    apply hx i hi a
    rw [t,e,← mul_assoc]
    exact Ideal.mul_mem_right _ _ h
  have ij : i ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm u,hi⟩
  have ji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨u,hj⟩
  obtain ⟨c,hc⟩ := terms_decompose ij h
  rw [same j u,Finset.erase_right_comm] at hc
  have z := terms_le (x := y) (Finset.erase_subset j (s.erase i)) hc
  have a' : c ∈ terms s x := by
    apply hx i hi
    rw [t,e,← mul_assoc]
    apply Ideal.mul_mem_right
    have hh := Ideal.mul_mem_left (terms (s.erase i) y) a (terms_mem (x := y) ji)
    rw [same j u] at hh
    exact (Submodule.sub_mem_iff_right _ hh).mp z
  obtain ⟨d,hd⟩ := terms_decompose hj a'
  have v : a - d * y i ∈ terms s x := by
    apply hx j hj
    rw [sub_mul,mul_right_comm d,← sub_add_sub_cancel (a*x j) (c*y i) _]
    apply Submodule.add_mem
    · have w : terms ((s.erase i).erase j) y = terms ((s.erase i).erase j) x :=
        terms_congr fun k hk ↦ same k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [w,Finset.erase_right_comm] at hc
      exact terms_le (Finset.erase_subset _ _) hc
    rw [← sub_mul]
    exact Ideal.mul_mem_right _ _ hd
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ d (terms_mem hi))).mp (sub v)

end FRegularity.Kunz
end

/- FRegLengthSplit -/
/-! The length calculation behind Kunz's theorem, without invoking
Hilbert-Samuel theory. Split off one factor from one generator. -/
noncomputable section
namespace FRegularity.Kunz
open Ideal LinearMap
variable {R : Type} [CommRing R] {a b : R}

def len (I : Ideal R) := Module.length R (R ⧸ I)
def plus (I : Ideal R) (a : R) : Ideal R := I ⊔ Ideal.span {a}
def mulMod (I : Ideal R) (a : R) : R →ₗ[R] R ⧸ I := I.mkQ.comp (mulRight R a)

theorem len_anti {I J : Ideal R} (e : I ≤ J) : len J ≤ len I :=
  Module.length_le_of_surjective (Submodule.factor e) (Submodule.factor_surjective e)

theorem plus_product (I : Ideal R) (a b : R) : plus I (a*b) ≤ plus I a :=
  sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton a)))) _

theorem plus_mem {I : Ideal R} {z : R} : z ∈ plus I a ↔ ∃ c : R, z - c*a ∈ I := by
  constructor
  · intro h
    obtain ⟨b,hb,d,hd,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hd
    exact ⟨c,by simpa only [mul_comm c,add_sub_cancel_right] using hb⟩
  rintro ⟨c,h⟩
  exact Submodule.mem_sup.mpr ⟨_,h,c*a,Ideal.mem_span_singleton.mpr
    (dvd_mul_left _ _),sub_add_cancel _ _⟩

theorem exact_length (I : Ideal R) (a b : R) :
    len (plus I (a*b)) = len (ker (mulMod (plus I (a*b)) a)) + len (plus I a) := by
  let J := plus I (a*b)
  let f := mulMod J a
  let h : J ≤ plus I a := plus_product I a b
  let g := Submodule.factor h
  have ex : Function.Exact f g := by
    intro x
    obtain ⟨y,rfl⟩ := J.mkQ_surjective x
    change (plus I a).mkQ y = 0 ↔ ∃ c, J.mkQ (c*a) = J.mkQ y
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · intro e
      obtain ⟨c,t⟩ := plus_mem.mp e
      exact ⟨c,Eq.symm (sub_eq_zero.mp (by
        rw [← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((le_sup_left : I ≤ J) t)))⟩
    rintro ⟨c,e⟩
    have t : y-c*a ∈ J := (Submodule.Quotient.mk_eq_zero _).mp
      (by change J.mkQ _ = _;rw [map_sub,e,sub_self])
    exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ c
      ((le_sup_right : Ideal.span {a} ≤ plus I a) (Ideal.subset_span (Set.mem_singleton _))))).mp
        (h t)
  have l := Module.length_eq_add_of_exact (ker g).subtype g
    (Submodule.subtype_injective _) (Submodule.factor_surjective h) (exact_subtype_ker_map g)
  rw [LinearMap.exact_iff.mp ex,← f.quotKerEquivRange.length_eq] at l
  exact l

theorem plus_le_ker (I : Ideal R) (a b : R) :
    plus I b ≤ ker (mulMod (plus I (a*b)) a) := by
  intro y e
  apply (Submodule.Quotient.mk_eq_zero (plus I (a*b))).mpr
  obtain ⟨c,u⟩ := plus_mem.mp e
  exact plus_mem.mpr ⟨c,by simpa [sub_mul,mul_assoc,mul_comm b a] using I.mul_mem_right a u⟩

theorem len_split_le (I : Ideal R) (a b : R) :
    len (plus I (a*b)) ≤ len (plus I b) + len (plus I a) := by
  rw [exact_length]
  exact add_le_add_left (len_anti (plus_le_ker I a b)) _

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {x : ι → R} {i : ι}

theorem Independent.len_split (u : Independent s x) (hi : i ∈ s) (e : x i = a*b) :
    len (terms s x) = len (plus (terms (s.erase i) x) b) +
      len (plus (terms (s.erase i) x) a) := by
  let I := terms (s.erase i) x
  have t : terms s x = plus I (a*b) := by rw [terms_part hi,e];rfl
  have w : ker (mulMod (plus I (a*b)) a) = plus I b := by
    refine le_antisymm (fun z h ↦ ?_) (plus_le_ker I a b)
    have l : z*a ∈ plus I (a*b) := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨c,hc⟩ := plus_mem.mp l
    have v : (z-c*b)*x i ∈ I := by
      rw [e,← mul_assoc,sub_mul,mul_assoc c,mul_comm b a]
      exact I.mul_mem_right _ hc
    have j := u i hi _ v
    rw [t,mul_comm] at j
    exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ c
      ((le_sup_right : Ideal.span {b} ≤ plus I b) (Ideal.subset_span (Set.mem_singleton _))))).mp
        (plus_product _ _ _ j)
  rw [t,exact_length,w]

end FRegularity.Kunz
end

/- FRegLengthPower -/
/-! Length of the quotient by powers. Upper bound without regularity;
equality if the powered list is independent in Lech's sense. -/
noncomputable section
namespace FRegularity.Kunz
open Ideal
open scoped ENat
variable {R ι : Type} [CommRing R] [DecidableEq ι]
  {s t : Finset ι} {x : ι → R} {i : ι} {q : ℕ}

theorem len_single_power (hi : i ∈ s) (hq : 0 < q) (y : ι → R)
    (e : y i = x i ^ q) (w : ∀ j ≠ i, y j = x j) :
    len (terms s y) ≤ q * len (terms s x) ∧
    (Independent s y → Independent s x ∧ len (terms s y) = q * len (terms s x)) := by
  induction q, hq using Nat.le_induction generalizing y with
  | base =>
    have : y = x := funext fun j ↦ by
      by_cases h : j = i
      · subst j;simpa only [pow_one] using e
      exact w j h
    subst y
    simp
  | succ n hn ih =>
    let z := Function.update x i (x i ^ n)
    have zi : z i = x i ^ n := Function.update_self _ _ _
    have zw : ∀ j ≠ i, z j = x j := fun _ h ↦ Function.update_of_ne h _ _
    have yw : ∀ j ≠ i, z j = y j := fun j h ↦ (zw j h).trans (w j h).symm
    have ey : y i = x i * z i := by rw [e,zi,pow_succ']
    have ez : terms s z = plus (terms (s.erase i) y) (z i) := by
      rw [terms_part hi,terms_congr (s := s.erase i) (x := z) (y := y)
        (fun _ hk ↦ yw _ (Finset.mem_erase.mp hk).1)]
      rfl
    have ex : terms s x = plus (terms (s.erase i) y) (x i) := by
      rw [terms_part hi,terms_congr (s := s.erase i) (x := x) (y := y)
        (fun _ hk ↦ (w _ (Finset.mem_erase.mp hk).1).symm)]
      rfl
    obtain ⟨l,u⟩ := ih z zi zw
    rw [Nat.cast_succ,add_mul,one_mul]
    constructor
    · refine le_trans ?_ (add_le_add_left l _)
      rw [terms_part hi,ey,ez,ex]
      exact len_split_le _ _ _
    intro hy
    obtain ⟨hx,v⟩ := u (hy.shrink hi (ey.trans (mul_comm _ _)) yw)
    exact ⟨hx,by rw [hy.len_split hi ey,←ez,←ex,v]⟩

def powerPart (x : ι → R) (t : Finset ι) (q : ℕ) (i : ι) :=
  if i ∈ t then x i ^ q else x i

theorem len_powerPart (x : ι → R) (ht : t ⊆ s) (hq : 0 < q) :
    len (terms s (powerPart x t q)) ≤ (q : ℕ∞) ^ t.card * len (terms s x) ∧
    (Independent s (powerPart x t q) →
      len (terms s (powerPart x t q)) = (q : ℕ∞) ^ t.card * len (terms s x)) := by
  induction t using Finset.induction_on with
  | empty =>
    have : powerPart x ∅ q = x := funext fun j ↦ by simp [powerPart]
    simp [this]
  | @insert i t hi ih =>
    obtain ⟨a,b⟩ := ih (fun j m ↦ ht (Finset.mem_insert_of_mem m))
    obtain ⟨l,v⟩ := len_single_power (x := powerPart x t q) (ht (Finset.mem_insert_self i t))
      hq (powerPart x (insert i t) q) (by simp [powerPart,hi])
      (by intro j hj;simp [powerPart,hj])
    rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact ⟨le_trans l (mul_le_mul_right a _),fun h ↦
      (v h).2.trans (congrArg ((q : ℕ∞) * ·) (b (v h).1))⟩

end FRegularity.Kunz
end

/- FRegDimensionBound -/
/-! The local dimension comparison in the flat-to-regular direction of Kunz. -/
noncomputable section
namespace FRegularity.Kunz
open Ideal IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R] {s : Finset R}

theorem terms_id : terms s id = Ideal.span (s : Set R) := by simp [terms]

theorem terms_minimal [IsLocalRing R] [DecidableEq R] (hs : terms s id = maximalIdeal R)
    (hc : s.card = (maximalIdeal R).spanFinrank) :
    Independent s id := by
  intro i hi a h
  rw [hs]
  by_contra na
  have u : id i ∈ terms (s.erase i) id :=
    (Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.mp na)).mp h
  have e : terms (s.erase i) id = maximalIdeal R := by
    rw [← hs,terms_part hi,sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr u)]
  rw [terms_id] at e
  have v := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (s.erase i).finite_toSet
  change (Ideal.span (↑(s.erase i) : Set R)).spanFinrank ≤ _ at v
  rw [e,←hc,Set.ncard_coe_finset] at v
  exact (Finset.card_erase_lt_of_mem hi).not_ge v

theorem finite_colength [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R)
    (h : maximalIdeal R ∈ I.minimalPrimes) : len I ≠ ⊤ := by
  have : IsArtinianRing (R ⧸ I) := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I h
  have : IsArtinian R (R ⧸ I) :=
    isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))
  exact Module.length_ne_top

theorem compare_exponents {q d n : ℕ} {l : ℕ∞} (hl : l ≠ ⊤) (h : l.toNat < q)
    (e : (q : ℕ∞) ^ n ≤ (q : ℕ∞) ^ d * l) : n ≤ d := by
  rw [← ENat.natCast_toNat hl,← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,Nat.cast_le] at e
  by_contra! t
  have hp : 0 < q := Nat.zero_lt_of_lt h
  have x : q^d*l.toNat < q^d*q := Nat.mul_lt_mul_of_pos_left h (pow_pos hp _)
  rw [← pow_succ] at x
  exact x.not_ge ((Nat.pow_le_pow_right hp t).trans e)

variable (p : ℕ) [ExpChar R p]

theorem terms_power (s : Finset R) [DecidableEq R] (e : ℕ) :
    terms s (powerPart id s (p ^ e)) = (terms s id).map (iterateFrobenius R p e) := by
  rw [terms_id,Ideal.map_span]
  exact terms_congr (x := powerPart id s (p ^ e)) (y := iterateFrobenius R p e)
    (fun i hi ↦ by simp [powerPart,hi,iterateFrobenius_def])

theorem regular_of_independent_powers [IsLocalRing R] [IsNoetherianRing R]
    [Fact p.Prime] [DecidableEq R]
    (h : ∀ (s : Finset R), Independent s id → ∀ e : ℕ, Independent s (powerPart id s (p^e))) :
    IsRegularLocalRing R := by
  obtain ⟨s,hc,hs⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  have u : terms s id = maximalIdeal R := terms_id.trans hs
  obtain ⟨t,ht,d⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal R)
  rw [← terms_id] at ht
  let e := (len (terms t id)).toNat
  have hq : e < p ^ e := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (Fact.out : Nat.Prime p).two_le e)
  have pos := expChar_pow_pos R p e
  have a := (len_powerPart id (Finset.Subset.refl s) pos).2 (h s (terms_minimal u hc) e)
  have b := (len_powerPart id (Finset.Subset.refl t) pos).1
  rw [terms_power,u] at a
  rw [terms_power] at b
  have z : Nontrivial (R ⧸ maximalIdeal R) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  have m : 1 ≤ len (maximalIdeal R) := Order.one_le_iff_pos.mpr Module.length_pos
  have eq : ((p ^ e : ℕ) : ℕ∞) ^ s.card ≤ ((p ^ e : ℕ) : ℕ∞) ^ t.card * len (terms t id) := by
    exact (le_mul_of_one_le_right zero_le m).trans (a.ge.trans
      ((len_anti (Ideal.map_mono ht.1.2)).trans b))
  have v := compare_exponents (finite_colength _ ht) hq eq
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hc,← maximalIdeal_height_eq_ringKrullDim,← d,WithBot.coe_natCast]
  exact Nat.cast_le.mpr v

end FRegularity.Kunz
end

/- FRegKunzForward -/
/-! Kunz's criterion, flat ⇒ regular. The local criterion does not require
F-finiteness. The equational criterion for flatness transports independence
even if the coefficient ring or its image has zero divisors. -/
noncomputable section
namespace FRegularity.Kunz
open Ideal
variable {R S ι : Type} [CommRing R] [CommRing S] [DecidableEq ι]

theorem Independent.flat {f : R →+* S} (hf : f.Flat) {s : Finset ι}
    {x : ι → R} (h : Independent s x) {y : ι → S} (ey : ∀ u ∈ s, y u = f (x u)) :
    Independent s y := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  intro i hi a ha
  rw [terms,Set.image_eq_range] at ha
  obtain ⟨d,hd⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  let U := ↥(s.erase i)
  let g : Option U → R := fun z ↦ z.elim (x i) (fun j ↦ x j)
  let b : Option U → S := fun z ↦ z.elim (-a) d
  have rel : ∑ j, g j • b j = 0 := by
    rw [Fintype.sum_option]
    change x i • (-a) + ∑ j : U, x j • d j = 0
    have t : ∀ j : U, x j • d j = d j * y j := by
      intro j
      rw [ey j (Finset.mem_erase.mp j.2).2,Algebra.smul_def,mul_comm]
      rfl
    simp_rw [t]
    have hd' : ∑ j : U, d j * y j = a * y i := hd
    rw [hd',ey i hi,Algebra.smul_def,mul_neg,mul_comm a]
    exact neg_add_cancel _
  obtain ⟨n,c,v,w,r⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero rel
  have hw : -a = ∑ j, c none j • v j := w none
  rw [← neg_mem_iff,hw]
  apply Ideal.sum_mem
  intro j _
  have z := r j
  rw [Fintype.sum_option,add_eq_zero_iff_eq_neg] at z
  have t : c none j ∈ terms s x := by
    apply h i hi
    rw [mul_comm]
    change g none * c none j ∈ _
    rw [z]
    apply Submodule.neg_mem
    exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (terms_mem (x := x) k.2)
  have e : (terms s x).map f = terms s y := by
    rw [terms,Ideal.map_span,Set.image_image]
    exact terms_congr (fun j hj ↦ (ey _ hj).symm)
  rw [Algebra.smul_def,← e]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f t)

variable {p : ℕ} [ExpChar R p]

theorem flat_iterate (hf : (frobenius R p).Flat) (e : ℕ) : (iterateFrobenius R p e).Flat := by
  induction e with
  | zero =>
    have w : iterateFrobenius R p 0 = RingHom.id R := by
      ext x
      simp
    rw [w]
    exact RingHom.Flat.id _
  | succ e ih =>
    have w : iterateFrobenius R p 1 = frobenius R p := by
      ext x
      simp [frobenius_def]
    rw [iterateFrobenius_add,w]
    exact hf.comp ih

theorem regular_of_flat_frobenius [IsLocalRing R] [IsNoetherianRing R] [Fact p.Prime]
    (hf : (frobenius R p).Flat) : IsRegularLocalRing R := by
  classical
  apply regular_of_independent_powers p
  intro s h e
  exact h.flat (flat_iterate hf e) (fun i hi ↦ by simp [powerPart,hi,iterateFrobenius_def])

end FRegularity.Kunz
end

/- FRegTwist -/
/-! The additive group of a ring with the scalar action restricted
along Frobenius. -/
noncomputable section
namespace FRegularity.Kunz
open Module LinearMap
open scoped Pointwise

def Twist (_p : ℕ) (R : Type) := R

namespace Twist
variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ}
instance (p : ℕ) : AddCommGroup (Twist p R) := inferInstanceAs (AddCommGroup R)

def push (p : ℕ) : R ≃+ Twist p R := AddEquiv.refl R

variable [ExpChar R p]

instance : Module R (Twist p R) := Module.compHom R (frobenius R p)

theorem smul_push (a b : R) : a • push p b = push p (a ^ p * b) := rfl

theorem finite_iff : Module.Finite R (Twist p R) ↔ (frobenius R p).Finite := Iff.rfl

theorem flat_iff : Module.Flat R (Twist p R) ↔ (frobenius R p).Flat := Iff.rfl

theorem finite_map [ExpChar S p] (f : R →+* S) (e : f.Finite)
    (h : (frobenius R p).Finite) : (frobenius S p).Finite := by
  have k : (frobenius S p).comp f = f.comp (frobenius R p) :=
    RingHom.ext fun x ↦ (f.map_frobenius p x).symm
  exact RingHom.Finite.of_comp_finite (k.symm ▸ (e.comp h))

theorem regular [IsDomain R] {x : R} (hx : x ≠ 0) : IsSMulRegular (Twist p R) x := by
  intro a b e
  obtain ⟨a,rfl⟩ := (push p).surjective a
  obtain ⟨b,rfl⟩ := (push p).surjective b
  change x • push p a = x • push p b at e
  rw [smul_push,smul_push] at e
  exact congrArg (push p) (mul_left_cancel₀ (pow_ne_zero p hx) ((push p).injective e))

def mult (x : R) : End R (Twist p R) where
  toFun v := push p (x*(push p).symm v)
  map_add' a b := by rw [map_add,mul_add,map_add]
  map_smul' a b := by
    obtain ⟨b,rfl⟩ := (push p).surjective b
    simp only [smul_push,AddEquiv.symm_apply_apply,RingHom.id_apply,mul_left_comm]

variable (p) (x : R)

abbrev Cut := QuotSMulTop x (Twist p R)
abbrev Residue (x : R) := R ⧸ Ideal.span {x}

def cut : R →+ Cut p x :=
  (Submodule.mkQ (x • (⊤ : Submodule R (Twist p R)))).toAddMonoidHom.comp
    (push p).toAddMonoidHom

theorem cut_surj : Function.Surjective (cut p x) :=
  (Submodule.mkQ_surjective _).comp (push p).surjective

theorem cut_zero (y : R) : cut p x y = 0 ↔ x^p ∣ y := by
  change Submodule.Quotient.mk (push p y) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨a,_,h⟩
    obtain ⟨a,rfl⟩ := (push p).surjective a
    exact ⟨a,((push p).injective h).symm⟩
  rintro ⟨b,rfl⟩
  exact ⟨push p b,trivial,rfl⟩

def shift : End (Residue x) (Cut p x) :=
  LinearMap.extendScalarsOfSurjective (R := R) Ideal.Quotient.mk_surjective
    (QuotSMulTop.map x (mult x))

theorem shift_cut (a : R) : shift p x (cut p x a) = cut p x (x*a) := rfl

theorem shift_power (a : R) (n : ℕ) :
    (shift p x ^ n) (cut p x a) = cut p x (x^n*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,shift_cut,pow_succ',mul_assoc]

end Twist
end FRegularity.Kunz
end

/- FRegDigits -/
/-! A linear base-p-digit argument, used with multiplication by a
parameter on the reduction modulo that parameter of the Frobenius module.
There is no commutativity assumption on endomorphisms beyond R-linearity. -/
noncomputable section
namespace FRegularity.Kunz
open LinearMap Module

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

def digits (f : End R M) (h : N →ₗ[R] M) (n : ℕ) : (Fin n → N) →ₗ[R] M :=
  ∑ i : Fin n, ((f ^ (i:ℕ)).comp h).comp (LinearMap.proj i)

theorem digits_apply (f : End R M) (h : N →ₗ[R] M) (n : ℕ) (v : Fin n → N) :
    digits f h n v = ∑ i : Fin n, (f ^ (i:ℕ)) (h (v i)) := by
  rw [digits,LinearMap.sum_apply]
  rfl

theorem digits_succ (f : End R M) (h : N →ₗ[R] M) (n : ℕ) (v : Fin (n+1) → N) :
    digits f h (n+1) v = h (v 0) + f (digits f h n (v ∘ Fin.succ)) := by
  rw [digits_apply,Fin.sum_univ_succ,digits_apply,map_sum]
  simp only [Fin.val_zero,pow_zero,one_apply_eq_self,Fin.val_succ,pow_succ',
    mul_apply_eq_comp,Function.comp_apply]

theorem free_of_digits [Free R N] (f : End R M) (g : M →ₗ[R] N) (p : ℕ)
    (sur : Function.Surjective g) (e : Function.Exact f g)
    (stop : ∀ z, (f ^ p) z = 0) (cancel : ∀ k < p, ∀ z, (f ^ k) z = 0 → g z = 0) :
    Free R M := by
  obtain ⟨h,hh⟩ := Module.projective_lifting_property g LinearMap.id sur
  have gh (y : N) : g (h y) = y := LinearMap.congr_fun hh y
  have gf (y : M) : g (f y) = 0 := (e _).mpr ⟨y,rfl⟩
  have exists_digits (n : ℕ) (x : M) : ∃ v y, x = digits f h n v + (f ^ n) y := by
    induction n generalizing x with
    | zero => exact ⟨0,x,by rw [map_zero,zero_add,pow_zero,one_apply_eq_self]⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := (e (x-h (g x))).mp (by rw [map_sub,gh,sub_self])
      obtain ⟨v,y,w⟩ := ih z
      refine ⟨Fin.cons (g x) v,y,?_⟩
      have c : Fin.cons (α := fun _ : Fin (n+1) ↦ N) (g x) v ∘ Fin.succ = v :=
        funext (Fin.cons_succ _ _)
      rw [digits_succ,c,Fin.cons_zero,add_assoc,pow_succ',mul_apply_eq_comp,← map_add,
        ← w,hz,add_sub_cancel]
  have uniq (n k : ℕ) (hk : k+n ≤ p) (v : Fin n → N) (z : (f^k) (digits f h n v) = 0) :
      v = 0 := by
    induction n generalizing k with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      have t := cancel k (by omega) _ z
      rw [digits_succ,map_add,gh,gf,add_zero] at t
      rw [digits_succ,t,map_zero,zero_add,← mul_apply_eq_comp,← pow_succ] at z
      have w := ih (k+1) (by omega) _ z
      funext i
      cases i using Fin.cases with
      | zero => exact t
      | succ j => exact congrFun w j
  refine Free.of_equiv (LinearEquiv.ofBijective (digits f h p) ⟨?_,?_⟩)
  · rw [← LinearMap.ker_eq_bot]
    exact eq_bot_iff.mpr fun v hv ↦ uniq p 0 (by omega) v (by
      rw [pow_zero,one_apply_eq_self]; exact hv)
  intro x
  obtain ⟨v,y,hy⟩ := exists_digits p x
  rw [stop,add_zero] at hy
  exact ⟨v,hy.symm⟩

end FRegularity.Kunz
end

/- FRegLift -/
/-! Lifting freeness of the Frobenius module across a regular element.
Reduction of the Frobenius module modulo x is the additive group R/(x^p).
Multiplication by x gives p layers, each a copy of the quotient's twist. -/
noncomputable section
namespace FRegularity.Kunz.Twist
open Module LinearMap IsLocalRing
open scoped Pointwise

variable {R : Type} [CommRing R] (p : ℕ) [ExpChar R p] (x : R) [ExpChar (Residue x) p]

def toResidue : Cut p x →ₗ[Residue x] Twist p (Residue x) := by
  let q := Ideal.Quotient.mk (Ideal.span {x})
  let : Module R (Twist p (Residue x)) :=
    Module.compHom (Twist p (Residue x)) (algebraMap R (Residue x))
  have : IsScalarTower R (Residue x) (Twist p (Residue x)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let g : Twist p R →ₗ[R] Twist p (Residue x) :=
    { toFun := fun y ↦ push p (q ((push p).symm y))
      map_add' := fun a b ↦ by rw [map_add,map_add,map_add]
      map_smul' := by
        intro a b
        obtain ⟨b,rfl⟩ := (push p).surjective b
        change push p (q ((push p).symm (a • push p b))) =
          q a • push p (q ((push p).symm (push p b)))
        rw [smul_push,smul_push,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,map_mul,map_pow] }
  apply LinearMap.extendScalarsOfSurjective (R := R) Ideal.Quotient.mk_surjective
  apply Submodule.liftQ _ g
  intro y hy
  obtain ⟨z,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  have w : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [LinearMap.mem_ker,map_smul]
  change q x • g z = 0
  rw [w,zero_smul]

theorem toResidue_cut (a : R) :
    toResidue p x (cut p x a) = push p (Ideal.Quotient.mk (Ideal.span {x}) a) := rfl

theorem residue_zero (a : R) :
    toResidue p x (cut p x a) = 0 ↔ x ∣ a := by
  rw [toResidue_cut,EmbeddingLike.map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

theorem free_cut [IsDomain R] (hx : x ≠ 0)
    [Free (Residue x) (Twist p (Residue x))] : Free (Residue x) (Cut p x) := by
  apply free_of_digits (shift p x) (toResidue p x) p
  · intro y
    obtain ⟨a,rfl⟩ := (push p).surjective y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨cut p x a,rfl⟩
  · intro y
    obtain ⟨a,rfl⟩ := cut_surj p x y
    rw [residue_zero]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨cut p x b,rfl⟩
    rintro ⟨b,h⟩
    obtain ⟨b,rfl⟩ := cut_surj p x b
    apply (residue_zero p x _).mp
    rw [← h,shift_cut]
    exact (residue_zero p x _).mpr (dvd_mul_right x b)
  · intro y
    obtain ⟨a,rfl⟩ := cut_surj p x y
    rw [shift_power,cut_zero]
    exact dvd_mul_right _ _
  intro k hk y e
  obtain ⟨a,rfl⟩ := cut_surj p x y
  rw [shift_power,cut_zero] at e
  rw [residue_zero]
  have h : x^k*x ∣ x^k*a := by
    rw [← pow_succ]
    exact dvd_trans (pow_dvd_pow _ hk) e
  exact (mul_dvd_mul_iff_left (pow_ne_zero k hx)).mp h

theorem free_lift [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (ff : (frobenius R p).Finite) (hx : x ≠ 0) (v : x ∈ maximalIdeal R)
    [Free (Residue x) (Twist p (Residue x))] : Free R (Twist p R) := by
  have : Module.Finite R (Twist p R) := finite_iff.mpr ff
  have := Module.finitePresentation_of_finite R (Twist p R)
  have mem : x ∈ Ring.jacobson R := (ringJacobson_eq_maximalIdeal R).symm ▸ v
  exact (Module.free_quotSMulTop_iff_free R (Twist p R) mem (regular hx)).mp (free_cut p x hx)

end FRegularity.Kunz.Twist
end

/- FRegParameter -/
/-! Cutting a regular local ring by a linear parameter. -/
noncomputable section
namespace FRegularity.Kunz
open IsLocalRing Ideal
open scoped ENat
variable {R : Type} [CommRing R] [IsRegularLocalRing R]

theorem regular_height (R : Type) [CommRing R] [IsRegularLocalRing R] :
    (maximalIdeal R).height = (maximalIdeal R).spanFinrank := by
  rw [← WithBot.coe_inj,maximalIdeal_height_eq_ringKrullDim,WithBot.coe_natCast,
      IsRegularLocalRing.spanFinrank_maximalIdeal]

theorem exists_linear_parameter (dpos : 0 < (maximalIdeal R).spanFinrank) :
    ∃ x : R, x ∈ maximalIdeal R ∧ x ∉ (maximalIdeal R)^2 ∧
      ∀ I ∈ minimalPrimes R, x ∉ I := by
  let m := maximalIdeal R
  have h : m ≠ m ^ 2 := by
    intro eq
    have z : m = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson m _ (IsNoetherian.noetherian _)
      · rw [smul_eq_mul,← pow_two]
        exact eq.le
      rw [ringJacobson_eq_maximalIdeal]
    exact dpos.ne' ((Submodule.spanFinrank_eq_zero_iff_eq_bot
      (IsNoetherian.noetherian m)).mpr z)
  have w : m ∉ minimalPrimes R := by
    rw [←Ideal.height_eq_zero_iff,regular_height]
    exact Nat.cast_ne_zero.mpr dpos.ne'
  have no : m ^ 2 ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top'
    (Ideal.pow_le_self (by decide : 2 ≠ 0))
  let S := insert (m^2) (minimalPrimes R)
  have avoid := Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite (M := m)
    ((minimalPrimes.finite_of_isNoetherianRing R).insert (m ^ 2))
    (m ^ 2) (m ^ 2) (fun _ hi n _ ↦ ((Set.mem_insert_iff.mp hi).resolve_left n).isPrime) no no
  have a : m ∉ S := fun hh ↦ w ((Set.mem_insert_iff.mp hh).resolve_left h)
  obtain ⟨x,hx,hy⟩ := Set.not_subset.mp (mt avoid.mp a)
  exact ⟨x,hx,fun e ↦ hy (Set.mem_iUnion₂.mpr ⟨_,Set.mem_insert _ _,e⟩),
    fun I hi e ↦ hy (Set.mem_iUnion₂.mpr ⟨I,Set.mem_insert_of_mem _ hi,e⟩)⟩

theorem strict_embedding_dimension {x : R} (hx : x ∈ maximalIdeal R)
    (hw : x ∉ (maximalIdeal R)^2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank < (maximalIdeal R).spanFinrank := by
  let S := R ⧸ Ideal.span {x}
  let f := algebraMap R S
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalHom f := IsLocalHom.of_surjective f sur
  let U := ((Submodule.comap (maximalIdeal R).subtype (RingHom.ker f)).map (toCotangentSpace R))
  have u : U ≠ ⊥ := by
    intro e
    have hmem : toCotangentSpace R ⟨x,hx⟩ ∈ U := by
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [e] at hmem
    exact hw (((maximalIdeal R).toCotangent_eq_zero ⟨x,hx⟩).mp hmem)
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr u
  have l := spanFinrank_maximalIdeal_add_finrank_eq_of_surjective sur
  exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Module.finrank_pos
    (R := IsLocalRing.ResidueField R) (M := U))) l

theorem regular_quotient_parameter {x : R} (hx : x ∈ maximalIdeal R)
    (hw : x ∉ (maximalIdeal R)^2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  have s := strict_embedding_dimension hx hw
  have v := Ideal.height_le_ringKrullDim_quotient_add_one hx
  rw [regular_height,← maximalIdeal_height_eq_ringKrullDim,
    ← WithBot.coe_one,← WithBot.coe_add,WithBot.coe_le_coe] at v
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← maximalIdeal_height_eq_ringKrullDim,← WithBot.coe_natCast,WithBot.coe_le_coe]
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp <|
    le_trans (by simpa only [Nat.cast_succ] using (Nat.cast_le (α := ℕ∞)).mpr s) v

theorem domain_of_quotient_parameter {x : R} (hx : x ∈ maximalIdeal R)
    (h : ∀ I ∈ minimalPrimes R, x ∉ I)
    (d : IsDomain (R ⧸ Ideal.span {x})) : IsDomain R := by
  have : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp d
  obtain ⟨P,hp,le⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {x}))
  have pm : P ∈ minimalPrimes R := hp
  have v : P ≤ Ideal.span {x} • P := by
    rw [smul_eq_mul]
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (le ha)
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton x))
      ((pm.isPrime.mem_or_mem ha).resolve_left (h P pm))
  have e := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {x}) P
    (IsNoetherian.noetherian _) v (by rw [ringJacobson_eq_maximalIdeal];exact
      (Ideal.span_singleton_le_iff_mem _).mpr hx)
  have bp : (⊥ : Ideal R).IsPrime := e ▸ pm.isPrime
  have : NoZeroDivisors R := ⟨fun {a b} z ↦ bp.mem_or_mem (x := a) (y := b) z⟩
  exact (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr ⟨this,inferInstance⟩

end FRegularity.Kunz
end

/- FRegKunzBackward -/
/-! In a regular F-finite local ring the Frobenius module is free.
Together with the forward direction this identifies the regular locus
with the free locus of a single finite module. -/
noncomputable section
namespace FRegularity.Kunz
open Ideal IsLocalRing

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

theorem expChar_target [ExpChar R p] [Nontrivial S] (f : R →+* S) : ExpChar S p := by
  have h := (expChar_prime_iff R (p := p) Fact.out).mp ‹ExpChar R p›
  have w : (p : S) = 0 := by rw [← map_natCast f,CharP.cast_eq_zero R p,map_zero]
  exact (expChar_prime_iff S Fact.out).mpr ((CharP.charP_iff_prime_eq_zero Fact.out).mpr w)

variable [ExpChar R p]

theorem domain_and_free [IsRegularLocalRing R] (ff : (frobenius R p).Finite) :
    IsDomain R ∧ Module.Free R (Twist p R) := by
  generalize u : (maximalIdeal R).spanFinrank = d
  induction d using Nat.strong_induction_on generalizing R with
  | ind d ih =>
    by_cases z : (maximalIdeal R).spanFinrank = 0
    · have b := (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp z
      let := (isField_iff_maximalIdeal_eq.mpr b).toField
      exact ⟨inferInstance,inferInstance⟩
    obtain ⟨x,hx,hw,v⟩ := exists_linear_parameter (Nat.pos_of_ne_zero z)
    let S := Twist.Residue x
    let q := Ideal.Quotient.mk (Ideal.span {x})
    have ns : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    have es : ExpChar S p := expChar_target q
    have ls : IsLocalRing S := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    have rs : IsRegularLocalRing S := regular_quotient_parameter hx hw
    have fs : (frobenius S p).Finite :=
      Twist.finite_map q (RingHom.Finite.of_surjective q Ideal.Quotient.mk_surjective) ff
    have lt : (maximalIdeal S).spanFinrank < d := (strict_embedding_dimension hx hw).trans_eq u
    obtain ⟨ds,fr⟩ := ih _ lt fs rfl
    have r := domain_of_quotient_parameter hx v ds
    have nz : x ≠ 0 := fun w ↦ hw (w ▸ Ideal.zero_mem _)
    exact ⟨r,Twist.free_lift p x ff nz hx⟩

theorem regular_iff_free_frobenius [IsNoetherianRing R] [IsLocalRing R]
    (ff : (frobenius R p).Finite) :
    IsRegularLocalRing R ↔ Module.Free R (Twist p R) := by
  constructor
  · intro h
    exact (domain_and_free ff).2
  intro h
  exact regular_of_flat_frobenius (p := p) (Twist.flat_iff.mp Module.Flat.of_free)

theorem regular_iff_flat_frobenius [IsNoetherianRing R] [IsLocalRing R]
    (ff : (frobenius R p).Finite) :
    IsRegularLocalRing R ↔ (frobenius R p).Flat := by
  refine ⟨fun h ↦ ?_,regular_of_flat_frobenius⟩
  have := (regular_iff_free_frobenius ff).mp h
  exact Twist.flat_iff.mp Module.Flat.of_free

end FRegularity.Kunz
end

/- FRegTwistLocalization -/
/-! Localization of the Frobenius module, including a check of both
denominator clearing and the equality test. -/
noncomputable section
namespace FRegularity.Kunz.Twist
open Module

variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ} [ExpChar R p]
  [ExpChar S p] [Algebra R S]

@[instance_reducible] def viaAlgebra (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [ExpChar S p] : Module R (Twist p S) :=
  Module.compHom (Twist p S) (algebraMap R S)

attribute [local instance 200] viaAlgebra

omit [ExpChar R p] in
theorem tower : IsScalarTower R S (Twist p S) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

attribute [local instance 200] tower

def inclusion (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [ExpChar R p] [ExpChar S p] : Twist p R →ₗ[R] Twist p S where
  toFun z := push p (algebraMap R S ((push p).symm z))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' r z := by
    obtain ⟨b,rfl⟩ := (push p).surjective z
    change push p (algebraMap R S ((push p).symm (r • push p b))) =
      algebraMap R S r • push p (algebraMap R S ((push p).symm (push p b)))
    rw [smul_push,smul_push,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,map_mul,map_pow]

theorem inclusion_push (r : R) :
    inclusion R S p (push p r) = push p (algebraMap R S r) := rfl

theorem localized (U : Submonoid R) [IsLocalization U S] :
    IsLocalizedModule U (inclusion R S p) where
  map_units s := (Module.End.isUnit_iff _).mpr (IsLocalization.map_units S s).smul_bijective
  surj y := by
    obtain ⟨b,rfl⟩ := (push p).surjective y
    obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj U b
    change b * algebraMap R S s.val = algebraMap R S a at h
    refine ⟨⟨push p (s.val ^ (p-1) * a),s⟩,?_⟩
    change algebraMap R S s.val • push p b = push p (algebraMap R S (s.val ^ (p-1) * a))
    rw [smul_push,map_mul (algebraMap R S),map_pow (algebraMap R S),← h,mul_comm b,← mul_assoc,
      ← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (expChar_ne_zero R p))]
  exists_of_eq := by
    intro a b e
    obtain ⟨a,rfl⟩ := (push p).surjective a
    obtain ⟨b,rfl⟩ := (push p).surjective b
    rw [inclusion_push,inclusion_push] at e
    obtain ⟨s,hs⟩ := IsLocalization.exists_of_eq (M := U) ((push p).injective e)
    refine ⟨s,?_⟩
    change s.val • push p a = s.val • push p b
    have c : (s.val ^ p) = s.val ^ (p-1) * s.val := by
      rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (expChar_ne_zero R p))]
    rw [smul_push,smul_push,c,mul_assoc,mul_assoc,hs]

theorem localized_finite (U : Submonoid R) [IsLocalization U S]
    (ff : (frobenius R p).Finite) : (frobenius S p).Finite := by
  have := finite_iff.mpr ff
  have := localized (S := S) (p := p) U
  exact finite_iff.mp (Module.Finite.of_isLocalizedModule U (inclusion R S p))

theorem localized_flat (U : Submonoid R) [IsLocalization U S]
    (ff : (frobenius R p).Flat) : (frobenius S p).Flat := by
  have := flat_iff.mpr ff
  have := localized (S := S) (p := p) U
  exact flat_iff.mp (Module.Flat.of_isLocalizedModule S U (inclusion R S p))

theorem free_locus (P : PrimeSpectrum R) [IsLocalization.AtPrime S P.asIdeal] :
    P ∈ Module.freeLocus R (Twist p R) ↔ Module.Free S (Twist p S) := by
  have := localized (S := S) (p := p) P.asIdeal.primeCompl
  exact Module.mem_freeLocus_of_isLocalization P S _ (inclusion R S p)

end FRegularity.Kunz.Twist
end

/- FRegIntegralDim -/
noncomputable section
namespace FRegularity.Excellence
open PrimeSpectrum
variable {R S : Type} [CommRing R] [CommRing S]

/-- Incomparability and going-up compare *all* finite prime chains,
    with no catenarity assumed on either side. -/
theorem integral_dimension (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun P Q h ↦ Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal)
        (J := Q.asIdeal) h)
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun c ↦ ?_
  obtain ⟨⟨Q,h,k⟩⟩ := Ideal.nonempty_primesOver (S := S) c.head.asIdeal
  obtain ⟨d,w,_,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp c Q
  exact le_iSup_of_le d (by rw [w])

end FRegularity.Excellence
end

/- FRegHeightOne -/
/-!
  A rank drop of exactly one at the first nonzero prime of an affine
  domain. Noether normalization and going down reduce this to a single
  irreducible equation in affine space. No excellence is assumed.
-/
noncomputable section
namespace FRegularity.Excellence
open PrimeSpectrum
variable {R S : Type} [CommRing R] [CommRing S]

def First (q : Ideal R) : Prop :=
  q ≠ ⊥ ∧ ∀ (p : Ideal R), p.IsPrime → p < q → p = ⊥

theorem First.under [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [Algebra.HasGoingDown R S] [FaithfulSMul R S] {q : Ideal S} [q.IsPrime] (h : First q) :
    First (q.under R) := by
  have bot : (⊥ : Ideal S).under R = ⊥ :=
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R S)
  refine ⟨?_,fun p hp u ↦ ?_⟩
  · have w := Ideal.IsIntegral.under_lt_under (R := R) (bot_lt_iff_ne_bot.mpr h.1)
    exact (bot ▸ w : ⊥ < q.under R).ne'
  obtain ⟨P,r,m,e⟩ := Ideal.exists_ideal_lt_liesOver_of_lt q u
  rw [e.over,h.2 P m r,bot]

theorem First.principal [IsDomain R] [UniqueFactorizationMonoid R]
    {q : Ideal R} [q.IsPrime] (h : First q) : ∃ x ≠ (0 : R), q = Ideal.span {x} := by
  obtain ⟨x,hx,p⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹_› h.1
  refine ⟨x,p.ne_zero,?_⟩
  have e : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime p.ne_zero).mpr p
  exact ((q.span_singleton_le_iff_mem.mpr hx).eq_or_lt.resolve_right
    (fun a ↦ p.ne_zero (Ideal.span_singleton_eq_bot.mp (h.2 _ e a)))).symm

variable (k : Type) [Field k]
abbrev Poly (k : Type) [Field k] (d : ℕ) := MvPolynomial (Fin d) k

theorem polynomial_max (d : ℕ) (P : Ideal (Poly k d)) [P.IsMaximal] : P.height = d := by
  induction d with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv k (Fin 0)
    have t : (P.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have u : P.map e = ⊥ := Ideal.eq_bot_of_prime _
    rw [← e.height_map P,u,Ideal.height_bot,Nat.cast_zero]
  | succ d ih =>
    let e := (MvPolynomial.finSuccEquiv k d).toRingEquiv
    let Q := P.map e
    let p := Q.under (Poly k d)
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    rw [← e.height_map P,Polynomial.height_eq_height_add_one p Q,ih p,Nat.cast_succ]

theorem polynomial_dimension (d : ℕ) : ringKrullDim (Poly k d) = d := by
  simp [Poly,ringKrullDim_eq_zero_of_field]

theorem polynomial_drop (d : ℕ) {q : Ideal (Poly k d)} [q.IsPrime] (h : First q) :
    ringKrullDim (Poly k d ⧸ q) + 1 = ringKrullDim (Poly k d) := by
  obtain ⟨x,hx,w⟩ := h.principal
  obtain ⟨P,hP,t⟩ := Ideal.exists_le_maximal q Ideal.IsPrime.ne_top'
  have e : x ∈ P := t (by rw [w];exact Ideal.subset_span (Set.mem_singleton x))
  rw [w]
  refine le_antisymm
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx)) ?_
  have z := Ideal.height_le_ringKrullDim_quotient_add_one e
  rw [polynomial_max] at z
  simpa only [polynomial_dimension, WithBot.coe_natCast] using z

theorem affine_drop [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {q : Ideal R} [q.IsPrime] (h : First q) :
    ringKrullDim (R ⧸ q) + 1 = ringKrullDim R := by
  obtain ⟨d,f,hf,u⟩ := exists_integral_inj_algHom_of_fg k R
  let := f.toRingHom.toAlgebra
  let : FaithfulSMul (Poly k d) R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  let : Algebra.IsIntegral (Poly k d) R := ⟨u⟩
  rw [integral_dimension (Poly k d) R,
    integral_dimension (Poly k d ⧸ q.under (Poly k d)) (R ⧸ q)]
  exact polynomial_drop k d (h.under (R := Poly k d))

end FRegularity.Excellence
end

/- FRegChainRank -/
/-! A decreasing natural rank suffices for the exact pair of chain
conditions in the repository's definition of catenarity. -/
noncomputable section
namespace FRegularity.Excellence
open PrimeSpectrum
variable {R S : Type} [CommRing R] [CommRing S]

def Ranked (R : Type) [CommRing R] : Prop :=
  ∃ d : PrimeSpectrum R → ℕ, StrictAnti d ∧ ∀ P Q, P ⋖ Q → d P = d Q + 1

abbrev Saturated (R : Type) [CommRing R] :=
  RelSeries {x : PrimeSpectrum R × PrimeSpectrum R | x.1 ⋖ x.2}

theorem length_le_rank (d : PrimeSpectrum R → ℕ) (h : StrictAnti d)
    (s : LTSeries (PrimeSpectrum R)) : s.length + d s.last ≤ d s.head := by
  induction s using RelSeries.inductionOn with
  | singleton x => simp
  | cons s x lt ih =>
    have hx : d s.head < d x := h lt
    rw [RelSeries.head_cons,RelSeries.last_cons,RelSeries.cons_length]
    omega

theorem length_eq_rank (d : PrimeSpectrum R → ℕ) (h : ∀ P Q, P ⋖ Q → d P = d Q + 1)
    (s : Saturated R) : s.length + d s.last = d s.head := by
  induction s using RelSeries.inductionOn with
  | singleton x => simp
  | cons s x lt ih =>
    have hx := h x s.head lt
    rw [RelSeries.head_cons,RelSeries.last_cons,RelSeries.cons_length]
    omega

theorem Ranked.localize (h : Ranked R) (M : Submonoid R) (S : Type)
    [CommRing S] [Algebra R S] [IsLocalization M S] : Ranked S := by
  obtain ⟨d,h,s⟩ := h
  let e := IsLocalization.primeSpectrumOrderIso M S
  refine ⟨fun p ↦ d (e p).val,fun _ _ l ↦ h (e.strictMono l),fun P Q c ↦ s _ _ ?_⟩
  refine ⟨e.strictMono c.1,fun T l r ↦ ?_⟩
  let t : {p : PrimeSpectrum R // Disjoint (M : Set R) (p.asIdeal : Set R)} :=
    ⟨T,(e Q).property.mono_right (show (T.asIdeal : Set R) ⊆ (e Q).val.asIdeal from r.le)⟩
  have ll : P < e.symm t := e.lt_iff_lt.mp (by rw [e.apply_symm_apply];exact l)
  have rr : e.symm t < Q := e.lt_iff_lt.mp (by rw [e.apply_symm_apply];exact r)
  exact c.2 ll rr

end FRegularity.Excellence
end

/- FRegAffineRank -/
/-!
  The rank function on Spec of a finite type algebra over any field
  is the dimension of the quotient by the point. It is not the
  height in the original, possibly non-equidimensional ring.
-/
noncomputable section
namespace FRegularity.Excellence
open PrimeSpectrum
variable {R : Type} [CommRing R] {P Q : PrimeSpectrum R}

theorem image_prime (h : P ≤ Q) :
    (Q.asIdeal.map (Ideal.Quotient.mk P.asIdeal)).IsPrime := by
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  exact h

theorem image_under (h : P ≤ Q) :
    Ideal.comap (Ideal.Quotient.mk P.asIdeal)
      (Q.asIdeal.map (Ideal.Quotient.mk P.asIdeal)) = Q.asIdeal := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot,Ideal.mk_ker,sup_eq_left.mpr h]

theorem image_ne_bot (h : P < Q) :
    Q.asIdeal.map (Ideal.Quotient.mk P.asIdeal) ≠ ⊥ := by
  intro w
  have z := image_under h.le
  rw [w,← RingHom.ker_eq_comap_bot,Ideal.mk_ker] at z
  exact h.ne (PrimeSpectrum.ext z)

theorem image_first (h : P ⋖ Q) : First (Q.asIdeal.map (Ideal.Quotient.mk P.asIdeal)) := by
  refine ⟨image_ne_bot h.1,fun q hq u ↦ ?_⟩
  let f := Ideal.Quotient.mk P.asIdeal
  have l := (Ideal.orderEmbeddingOfSurjective f Ideal.Quotient.mk_surjective).strictMono
  by_contra ne
  have a : P.asIdeal < Ideal.comap f q := by
    have t : Ideal.comap f ⊥ < Ideal.comap f q := l (bot_lt_iff_ne_bot.mpr ne)
    rwa [← RingHom.ker_eq_comap_bot,Ideal.mk_ker] at t
  have b : Ideal.comap f q < Q.asIdeal := by
    nth_rw 1 [← image_under h.1.le]
    exact l u
  exact h.2 (show P < (⟨Ideal.comap f q,inferInstance⟩ : PrimeSpectrum R) from a) b

theorem dimension_strict (h : P < Q) :
    ringKrullDim (R ⧸ Q.asIdeal) + 1 ≤ ringKrullDim (R ⧸ P.asIdeal) := by
  let J := Q.asIdeal.map (Ideal.Quotient.mk P.asIdeal)
  obtain ⟨x,hx,l⟩ := J.ne_bot_iff.mp (image_ne_bot h)
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE
    (show P.asIdeal ≤ Q.asIdeal from h.le))]
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero l) (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

variable (k : Type) [Field k] [Algebra k R]

theorem affine_dimension [Nontrivial R] [Algebra.FiniteType k R] :
    ∃ d : ℕ, ringKrullDim R = d := by
  obtain ⟨d,f,hf,u⟩ := exists_integral_inj_algHom_of_fg k R
  let := f.toRingHom.toAlgebra
  let : FaithfulSMul (Poly k d) R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  let : Algebra.IsIntegral (Poly k d) R := ⟨u⟩
  exact ⟨d,(integral_dimension (Poly k d) R).trans (polynomial_dimension k d)⟩

theorem affine_ranked [Algebra.FiniteType k R] : Ranked R := by
  choose d hd using fun P : PrimeSpectrum R ↦ affine_dimension (R := R ⧸ P.asIdeal) k
  refine ⟨d,fun P Q h ↦ ?_,fun P Q h ↦ ?_⟩
  · have t := dimension_strict h
    rw [hd Q,hd P,← Nat.cast_succ] at t
    exact Nat.lt_of_succ_le (Nat.cast_le.mp t)
  · have := image_prime h.1.le
    have t := (affine_drop k (image_first h)).symm
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE
      (show P.asIdeal ≤ Q.asIdeal from h.1.le)),hd P,hd Q,← Nat.cast_succ] at t
    exact Nat.cast_injective t

theorem essential_ranked [Algebra.EssFiniteType k R] : Ranked R := by
  obtain ⟨R₀,M,h,l⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k R).mp inferInstance
  exact (affine_ranked (R := R₀) k).localize M R

end FRegularity.Excellence
end

/- FRegUniversalChains -/
/-!
  Any finite type algebra over a localization of an affine algebra
  over a field is catenary. Both assertions use the exact relations
  in the original definition of WeakLocus.catenary.
-/
noncomputable section
namespace FRegularity.Excellence
open PrimeSpectrum
variable {R : Type} [CommRing R]

theorem Ranked.chains (h : Ranked R) :
    (∀ P Q : PrimeSpectrum R, P ≤ Q → ∃ n : ℕ,
      ∀ s : RelSeries {x : PrimeSpectrum R × PrimeSpectrum R | x.1 < x.2},
        s.head = P → s.last = Q → s.length ≤ n) ∧
    ∀ s t : RelSeries {x : PrimeSpectrum R × PrimeSpectrum R | x.1 ⋖ x.2},
      s.head = t.head → s.last = t.last → s.length = t.length := by
  obtain ⟨d,u,v⟩ := h
  constructor
  · intro P Q _
    refine ⟨d P,fun s w _ ↦ ?_⟩
    rw [← w]
    exact le_trans (Nat.le_add_right _ _) (length_le_rank d u s)
  intro s t a b
  have x := length_eq_rank d v s
  rw [a,b] at x
  exact Nat.add_right_cancel (x.trans (length_eq_rank d v t).symm)

theorem universal_ranked (k R : Type) [Field k] [CommRing R] [Algebra k R]
    [Algebra.EssFiniteType k R] (S : Type) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] : Ranked S := by
  let := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq' rfl
  have := Algebra.EssFiniteType.comp k R S
  exact essential_ranked k

theorem universal_stalk_ranked (k B : Type) [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (P : PrimeSpectrum B) (S : Type) [CommRing S]
    [Algebra (Localization.AtPrime P.asIdeal) S]
    [Algebra.FiniteType (Localization.AtPrime P.asIdeal) S] : Ranked S := by
  let R := Localization.AtPrime P.asIdeal
  have : Algebra.EssFiniteType B R := Algebra.EssFiniteType.of_isLocalization R P.asIdeal.primeCompl
  have := Algebra.EssFiniteType.comp k B R
  exact universal_ranked k R S

end FRegularity.Excellence
end

/- FRegCatenary -/
/-!
  Universal catenarity in the exact definition used by the original
  counterexample. No assertion about the regular locus or formal
  fibers is included at this stage.
-/
noncomputable section
namespace FRegularity.Excellence
open WeakLocus
variable {R : Type} [CommRing R]

theorem Ranked.catenary (h : Ranked R) : WeakLocus.catenary R := h.chains

def UniversalCatenary (R : Type) [CommRing R] : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra R S] [Algebra.FiniteType R S], WeakLocus.catenary S

theorem affine_stalk_catenary (k B : Type) [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (P : PrimeSpectrum B) :
    UniversalCatenary (Localization.AtPrime P.asIdeal) :=
  fun S _ _ _ ↦ (universal_stalk_ranked k B P S).catenary

theorem catenary_counterexample (p : ℕ) [Fact p.Prime] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R) (_ : ExpChar R p), CharP R p ∧ UniversalCatenary R ∧
      (frobenius R p).Finite ∧ JointFailure p R := by
  obtain ⟨B,_,_,_,P,dom,exp,ch,ff,h⟩ := affineStalkFailure p
  have := Algebra.FiniteType.isNoetherianRing (ZMod p) B
  exact ⟨_,inferInstance,dom,inferInstance,inferInstance,exp,ch,
    affine_stalk_catenary (ZMod p) B P,ff,h⟩

end FRegularity.Excellence
end

/- FRegJ2 -/
/-! J-2 for every Noetherian F-finite ring of prime characteristic,
applied to the same joint failure witness as in FExcellent. -/
noncomputable section
namespace FRegularity.Excellence
open Kunz

def J2 (R : Type) [CommRing R] : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra R S] [Algebra.FiniteType R S],
    IsOpen {P : PrimeSpectrum S | IsRegularLocalRing (Localization.AtPrime P.asIdeal)}

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ExpChar R p] [IsNoetherianRing R]

theorem regular_is_open (ff : (frobenius R p).Finite) :
    IsOpen {P : PrimeSpectrum R | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} := by
  have := Twist.finite_iff.mpr ff
  have := Module.finitePresentation_of_finite R (Twist p R)
  have w : {P : PrimeSpectrum R | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} =
      Module.freeLocus R (Twist p R) := by
    ext P
    let T := Localization.AtPrime P.asIdeal
    have : ExpChar T p := expChar_target (algebraMap R T)
    have f : (frobenius T p).Finite := Twist.localized_finite P.asIdeal.primeCompl ff
    exact (regular_iff_free_frobenius f).trans (Twist.free_locus (S := T) P).symm
  rw [w]
  exact Module.isOpen_freeLocus

theorem j2_of_finite_frobenius (ff : (frobenius R p).Finite) : J2 R := by
  intro S _ _ _
  have := Algebra.FiniteType.isNoetherianRing R S
  apply isOpen_iff_forall_mem_open.mpr
  intro P hp
  have := P.nontrivial
  have : ExpChar S p := expChar_target (algebraMap R S)
  exact ⟨_,Set.Subset.rfl,regular_is_open (finite_frobenius_of_finiteType ff),hp⟩

theorem regular_ring_of_flat_frobenius (ff : (frobenius R p).Flat) : IsRegularRing R where
  isRegularLocalRing_localization P := by
    intro
    let S := Localization.AtPrime P
    have : ExpChar S p := expChar_target (algebraMap R S)
    exact regular_of_flat_frobenius (p := p) (Twist.localized_flat P.primeCompl ff)

theorem j2_catenary_counterexample (p : ℕ) [Fact p.Prime] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R) (_ : ExpChar R p), CharP R p ∧ J2 R ∧ UniversalCatenary R ∧
      (frobenius R p).Finite ∧ JointFailure p R := by
  obtain ⟨R,cr,dom,noeth,loc,exp,ch,cat,ff,h⟩ := catenary_counterexample p
  exact ⟨R,cr,dom,noeth,loc,exp,ch,j2_of_finite_frobenius ff,cat,ff,h⟩

end FRegularity.Excellence
end

#print axioms FRegularity.Kunz.regular_iff_flat_frobenius
#print axioms FRegularity.Excellence.regular_ring_of_flat_frobenius
#print axioms FRegularity.Excellence.j2_of_finite_frobenius
#print axioms FRegularity.Excellence.affine_stalk_catenary
#print axioms FRegularity.Excellence.j2_catenary_counterexample
