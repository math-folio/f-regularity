module

public import FRegularity.Localization.FRegPaperLocalize
public import FRegularity.Foundations.FRegularStrong
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Principal-cover gluing of tight closure in domains

The argument permits an exponent-dependent parameter denominator after each
Frobenius test, but the product of the finitely many witnesses is fixed.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperEpstein

variable {R : Type*} [CommRing R] [IsDomain R]
variable {p : ℕ} [ExpChar R p]

/-- Finitely many compatible cleared tests glue to a fixed global witness. -/
theorem memTightClosure_of_finite_principal_clearing
    {ι : Type*} [Fintype ι] (f : ι → R)
    (hcover : Ideal.span (Set.range f) = ⊤) {I : Ideal R} {x : R}
    (h : ∀ i, ∃ c : R, c ≠ 0 ∧ ∃ N : ℕ, ∀ e ≥ N, ∃ n : ℕ,
      (f i)^n * c * x^(p^e) ∈ frobeniusPower p e I) :
    memTightClosure p I x := by
  classical
  choose c hc N hN using h
  let d : R := ∏ i, c i
  let M : ℕ := Finset.univ.sup N
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i
  refine ⟨d,hd,M,?_⟩
  intro e he
  let K := frobeniusPower p e I
  let z : R := d * x^(p^e)
  have hpow (i : ι) : ∃ n : ℕ, (f i)^n * z ∈ K := by
    have hi : N i ≤ M := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨n,hn⟩ := hN i e (hi.trans he)
    refine ⟨n,?_⟩
    let b : R := ∏ j ∈ Finset.univ.erase i, c j
    have hbd : b * c i = d := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    have hprod : (f i)^n * z = b * ((f i)^n * c i * x^(p^e)) := by
      unfold z
      rw [← hbd]
      ring
    rw [hprod]
    exact K.mul_mem_left _ hn
  choose n hn using hpow
  let J := Ideal.span (Set.range (fun i ↦ (f i)^(n i)))
  have hJ : Ideal.span (Set.range f) ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_radical_iff.mpr ⟨n i, Ideal.subset_span (Set.mem_range_self i)⟩
  have htop : J = ⊤ :=
    (Ideal.radical_eq_top (I := J)).mp (top_unique (hcover ▸ hJ))
  have hcolon : J ≤ K.colon ({z} : Set R) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_colon_singleton.mpr (by simpa only [smul_eq_mul] using hn i)
  have hOne : (1 : R) ∈ J := by simp [htop]
  have hz := Submodule.mem_colon_singleton.mp (hcolon hOne)
  simpa only [smul_eq_mul, one_mul, z, K] using hz

omit [IsDomain R] in
/-- Multiply a localized witness by its denominator and test with its
nonzero numerator, before clearing each Frobenius denominator separately. -/
theorem principal_tight_closure_clears
    {S : Type*} [CommRing S] [Algebra R S] [ExpChar S p]
    {t : R} [IsLocalization.Away t S]
    {I : Ideal R} {x : R}
    (h : memTightClosure p (I.map (algebraMap R S)) (algebraMap R S x)) :
    ∃ c : R, c ≠ 0 ∧ ∃ N : ℕ, ∀ e ≥ N, ∃ n : ℕ,
      t^n * c * x^(p^e) ∈ frobeniusPower p e I := by
  let f := algebraMap R S
  let M := Submonoid.powers t
  obtain ⟨d,hd,N,hN⟩ := h
  obtain ⟨⟨c,s⟩,hs⟩ := IsLocalization.surj M d
  change d * f s.val = f c at hs
  have hu : IsUnit (f s.val) := IsLocalization.map_units S s
  have hc : c ≠ 0 := by
    intro he
    apply hd
    apply hu.mul_right_cancel
    rw [zero_mul, hs, he, map_zero]
  refine ⟨c,hc,N,?_⟩
  intro e he
  apply (algebraMap_mul_pow_mem_frobeniusPower_iff
    (S := S) (t := t) (p := p) (I := I) (δ := c) (x := x) (e := e)).mp
  change f c * (f x)^(p^e) ∈ frobeniusPower p e (I.map f)
  rw [← hs, mul_comm d (f s.val), mul_assoc]
  exact (frobeniusPower p e (I.map f)).mul_mem_left _ (hN e he)

#print axioms memTightClosure_of_finite_principal_clearing
#print axioms principal_tight_closure_clears


/-- Ordinary tight-closure membership in the actual principal localization. -/
@[expose] noncomputable def onPrincipal (t : R) (ht : t ≠ 0) (I : Ideal R) (x : R) :
    Prop :=
  let S := Localization.Away t
  letI : ExpChar S p := expChar_of_injective_algebraMap
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors ht)) p
  memTightClosure p (I.map (algebraMap R S)) (algebraMap R S x)

theorem onPrincipal_of_memTightClosure {t : R} (ht : t ≠ 0)
    {I : Ideal R} {x : R} (h : memTightClosure p I x) :
    onPrincipal (p := p) t ht I x := by
  let S := Localization.Away t
  let f := algebraMap R S
  have hi : Function.Injective f := IsLocalization.injective S
    (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  let : ExpChar S p := expChar_of_injective_algebraMap hi p
  change memTightClosure p (I.map f) (f x)
  exact map_memTightClosure_paper f hi h

theorem memTightClosure_iff_finite_principal
    {ι : Type*} [Fintype ι] (f : ι → R) (hn : ∀ i, f i ≠ 0)
    (hcover : Ideal.span (Set.range f) = ⊤) (I : Ideal R) (x : R) :
    memTightClosure p I x ↔ ∀ i, onPrincipal (p := p) (f i) (hn i) I x := by
  refine ⟨fun h i ↦ onPrincipal_of_memTightClosure (hn i) h,?_⟩
  intro h
  apply memTightClosure_of_finite_principal_clearing f hcover
  intro i
  let S := Localization.Away (f i)
  let g := algebraMap R S
  have hi : Function.Injective g := IsLocalization.injective S
    (powers_le_nonZeroDivisors_of_noZeroDivisors (hn i))
  let : ExpChar S p := expChar_of_injective_algebraMap hi p
  have hk := h i
  change memTightClosure p (I.map g) (g x) at hk
  exact principal_tight_closure_clears (t := f i) hk

/-- The same criterion for a literal covering of the spectrum by basic opens. -/
theorem memTightClosure_iff_finite_basicOpen
    {ι : Type*} [Fintype ι] (f : ι → R) (hn : ∀ i, f i ≠ 0)
    (hcover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤) (I : Ideal R) (x : R) :
    memTightClosure p I x ↔ ∀ i, onPrincipal (p := p) (f i) (hn i) I x :=
  memTightClosure_iff_finite_principal f hn
    (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp hcover) I x

/-- A section lies locally in tight closure using a finite nonempty-basic-open
cover. This is an affine membership predicate, not a definition of a sheaf. -/
@[expose] def finitePrincipalLocallyTight (I : Ideal R) (x : R) : Prop :=
  ∃ (n : ℕ) (f : Fin n → R) (hn : ∀ i, f i ≠ 0),
    (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤ ∧
      ∀ i, onPrincipal (p := p) (f i) (hn i) I x

theorem memTightClosure_iff_finitePrincipalLocallyTight (I : Ideal R) (x : R) :
    memTightClosure p I x ↔ finitePrincipalLocallyTight (p := p) I x := by
  constructor
  · intro h
    let f : Fin 1 → R := fun _ ↦ 1
    have hn (i : Fin 1) : f i ≠ 0 := one_ne_zero
    have hgen : Ideal.span (Set.range f) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0,rfl⟩
    exact ⟨1,f,hn,PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hgen,
      fun i ↦ onPrincipal_of_memTightClosure (hn i) h⟩
  · rintro ⟨n,f,hn,hc,h⟩
    exact (memTightClosure_iff_finite_basicOpen f hn hc I x).mpr h

#print axioms onPrincipal_of_memTightClosure
#print axioms memTightClosure_iff_finite_principal
#print axioms memTightClosure_iff_finite_basicOpen
#print axioms memTightClosure_iff_finitePrincipalLocallyTight


/-- All nonempty basic opens on which the section passes the ordinary
localized tight-closure test. This is a set of generators, not a sheaf. -/
@[expose] def principalTightGenerators (I : Ideal R) (x : R) : Set R :=
  {t | ∃ ht : t ≠ 0, onPrincipal (p := p) t ht I x}

/-- An arbitrary cover by good basic opens has a finite subcover, witnessed
here by the finite list of generators occurring in an expression for 1. -/
theorem memTightClosure_iff_span_principalTightGenerators (I : Ideal R) (x : R) :
    memTightClosure p I x ↔ Ideal.span (principalTightGenerators (p := p) I x) = ⊤ := by
  classical
  constructor
  · intro h
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨one_ne_zero,onPrincipal_of_memTightClosure one_ne_zero h⟩
  · intro h
    obtain ⟨s,hs,hspan⟩ := (Ideal.span_eq_top_iff_finite _).mp h
    let f : s → R := fun i ↦ i.val
    have ht (i : s) : ∃ hn : f i ≠ 0, onPrincipal (p := p) (f i) hn I x := hs i.prop
    choose hn hlocal using ht
    have hrange : Set.range f = (s : Set R) := by
      ext a
      constructor
      · rintro ⟨i,rfl⟩
        exact i.prop
      · intro ha
        exact ⟨⟨a,ha⟩,rfl⟩
    have hcover : Ideal.span (Set.range f) = ⊤ := hrange.symm ▸ hspan
    exact (memTightClosure_iff_finite_principal f hn hcover I x).mpr hlocal

/-- The affine local-membership predicate stated as a literal covering of
the prime spectrum by all of the good basic opens. -/
theorem memTightClosure_iff_cover_by_principalTightGenerators (I : Ideal R) (x : R) :
    memTightClosure p I x ↔
      (⨆ t ∈ principalTightGenerators (p := p) I x, PrimeSpectrum.basicOpen t) = ⊤ :=
  (memTightClosure_iff_span_principalTightGenerators I x).trans
    PrimeSpectrum.iSup_basicOpen_eq_top_iff'.symm

#print axioms memTightClosure_iff_span_principalTightGenerators
#print axioms memTightClosure_iff_cover_by_principalTightGenerators

end FRegularity.PaperEpstein
