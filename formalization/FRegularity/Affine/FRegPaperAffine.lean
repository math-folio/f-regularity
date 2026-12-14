module
public import FRegularity.Affine.WeakFLocus1ad3
public import FRegularity.Localization.TightSingle
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite extensions and the two affine closure failures

Section 11 of the F-regularity manuscript.  The finite-extension definition
of plus closure is used throughout; its extension universe is unrestricted.
The geometric input uses the previously verified weak locus at the origin
and the uniform tight-closure witness on the principal open set.
-/

public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperAffine
open scoped nonZeroDivisors

universe u v
variable {R : Type u} [CommRing R] [IsDomain R]
  {S : Type v} [CommRing S] [Algebra R S]

/-- Clear one common denominator on a finite module generating set.
No separability hypothesis is involved. -/
theorem finite_form [IsDomain S] [Module.Finite R S]
    (hi : Function.Injective (algebraMap R S)) :
    ∃ f : S →ₗ[R] R, f 1 ≠ 0 := by
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hi
  let := FractionRing.liftAlgebra R (FractionRing S)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (FractionRing R)
    (one_ne_zero : (1 : FractionRing S) ≠ 0)
  let f : S →ₗ[R] FractionRing R := (φ.restrictScalars R).comp
    (IsScalarTower.toAlgHom R S (FractionRing S)).toLinearMap
  have hf : f 1 = 1 := by
    change φ (algebraMap S (FractionRing S) 1) = 1
    rwa [map_one]
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s f
  let g := (c : R) • f
  let a := Algebra.linearMap R (FractionRing R)
  have ha : Function.Injective a := IsFractionRing.injective R _
  have hall : LinearMap.range g ≤ LinearMap.range a :=
    LinearMap.range_le_iff_comap.mpr
      (top_unique (hs ▸ Submodule.span_le.mpr (fun m hm ↦ hc m hm)))
  let ψ := (LinearEquiv.ofInjective a ha).symm.toLinearMap.comp (g.codRestrict _
    (fun m ↦ hall ⟨m,rfl⟩))
  have hp : a (ψ 1) = g 1 := congrArg Subtype.val
    ((LinearEquiv.ofInjective a ha).apply_symm_apply ⟨g 1,hall ⟨1,rfl⟩⟩)
  have eq : ψ 1 = c.val := ha (hp.trans (by
    change c.val • f 1 = algebraMap R (FractionRing R) c.val
    rw [hf, Algebra.smul_def, mul_one]))
  exact ⟨ψ, eq.symm ▸ nonZeroDivisors.coe_ne_zero c⟩

omit [IsDomain R] in
/-- Projection of an extended ideal along any scalar-linear form. -/
theorem apply_mem_of_map {I : Ideal R} {y : S} (hy : y ∈ I.map (algebraMap R S))
    (f : S →ₗ[R] R) : f y ∈ I := by
  have h : y ∈ I • (⊤ : Submodule R S) := by
    rw [Ideal.smul_top_eq_map]
    exact hy
  exact Submodule.smul_induction_on (p := fun z ↦ f z ∈ I) h
    (fun r hr z _ ↦ (map_smul f r z).symm ▸ I.mul_mem_right (f z) hr)
    (fun x y hx hy ↦ (map_add f x y).symm ▸ I.add_mem hx hy)

/-- Finite extension contraction gives an all-exponents tight-closure witness. -/
theorem finite_tight [IsDomain S] [Module.Finite R S] (p : ℕ) [ExpChar R p]
    (hi : Function.Injective (algebraMap R S)) {I : Ideal R} {x : R}
    (hx : algebraMap R S x ∈ I.map (algebraMap R S)) :
    ∃ c : R, c ≠ 0 ∧ ∀ e : ℕ, c * x ^ (p^e) ∈ frobeniusPower p e I := by
  let : ExpChar S p := expChar_of_injective_algebraMap hi p
  obtain ⟨f,hf⟩ := finite_form hi
  refine ⟨f 1,hf,fun e ↦ ?_⟩
  have h : algebraMap R S (x ^ (p^e)) ∈
      (frobeniusPower p e I).map (algebraMap R S) := by
    rw [frobeniusPower, Ideal.map_map, RingHom.iterateFrobenius_comm, ← Ideal.map_map, map_pow]
    exact Ideal.mem_map_of_mem (iterateFrobenius S p e) hx
  have he : f (algebraMap R S (x ^ (p^e))) = f 1 * x ^ (p^e) := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_one]
  exact he ▸ apply_mem_of_map h f

/-- Plus closure as contraction from a module-finite domain extension.
The extension universe can be chosen independently of the base. -/
@[expose] def InPlus (I : Ideal R) (x : R) : Prop :=
  ∃ (T : Type v) (_ : CommRing T) (_ : IsDomain T) (_ : Algebra R T),
    Module.Finite R T ∧ Function.Injective (algebraMap R T) ∧
      algebraMap R T x ∈ I.map (algebraMap R T)

theorem plus_tight (p : ℕ) [ExpChar R p] {I : Ideal R} {x : R}
    (hx : InPlus.{u,v} I x) : memTightClosure p I x := by
  obtain ⟨T,_,_,_,_,hi,hx⟩ := hx
  obtain ⟨c,hc,h⟩ := finite_tight p hi hx
  exact ⟨c,hc,0,fun e _ ↦ h e⟩

section Localized
variable (M : Submonoid R) [IsLocalization M S]

omit [IsDomain R] in
/-- One denominator makes all entries of a finite family integral over R. -/
theorem integral_denominator {T : Type*} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] {α : Type*} [Fintype α] (u : α → T)
    (hu : ∀ i, IsIntegral S (u i)) :
    ∃ c : M, ∀ i, IsIntegral R (c.val • u i) := by
  classical
  choose m hm using fun i ↦
    IsIntegral.exists_multiple_integral_of_isLocalization M (u i) (hu i)
  refine ⟨∏ i, m i, fun i ↦ ?_⟩
  obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hb, Submonoid.coe_mul, mul_comm, mul_smul]
  exact (hm i).smul b.val

universe w

omit [IsDomain R] in
/-- Descent of plus closure along an injective localization:
the finite algebra downstairs is generated just by the cleared coefficients. -/
theorem plus_descent (hi : Function.Injective (algebraMap R S))
    {I : Ideal R} {x : R}
    (hx : InPlus.{v,w} (I.map (algebraMap R S)) (algebraMap R S x)) :
    ∃ c : M, InPlus.{u,w} I (c.val * x) := by
  classical
  obtain ⟨T,_,_,_,_,hT,hx⟩ := hx
  let : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hRT : Function.Injective (algebraMap R T) := hT.comp hi
  rw [Ideal.map_map] at hx
  change algebraMap R T x ∈ Submodule.span T (algebraMap R T '' (I : Set R)) at hx
  obtain ⟨s,hs,hx⟩ := Submodule.mem_span_finite_of_mem_span hx
  choose r hr he using fun i : s ↦ hs i.property
  have hspan : algebraMap R T x ∈ Ideal.span (Set.range fun i : s ↦ algebraMap R T (r i)) :=
    by
      have hsub : (s : Set T) ⊆ Set.range fun i : s ↦ algebraMap R T (r i) :=
        fun y hy ↦ ⟨⟨y,hy⟩,he ⟨y,hy⟩⟩
      exact Submodule.span_mono hsub hx
  obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hspan
  obtain ⟨c,hc⟩ := integral_denominator (S := S) M u
    (fun i ↦ Algebra.IsIntegral.isIntegral (u i))
  let z (i : s) := c.val • u i
  let D := Algebra.adjoin R (Set.range z)
  let y (i : s) : D := ⟨z i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hfin : Module.Finite R D := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range z) (by rintro _ ⟨i,rfl⟩; exact hc i)
  have hinj : Function.Injective (algebraMap R D) :=
    fun a b h ↦ hRT (congrArg (fun d : D ↦ d.val) h)
  refine ⟨c,D,inferInstance,inferInstance,inferInstance,hfin,hinj,?_⟩
  have eq : algebraMap R D (c.val * x) = ∑ i, y i * algebraMap R D (r i) := by
    apply Subtype.ext
    change algebraMap R T (c.val * x) = D.val (∑ i, y i * algebraMap R D (r i))
    rw [map_sum,map_mul,← hu,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = z i * algebraMap R T (r i)
    rw [show z i = c.val • u i from rfl, Algebra.smul_def, mul_assoc]
  rw [eq]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hr i))

end Localized

section Stalk

open WeakLocus

variable {A : Type} [CommRing A] [IsDomain A] {p : ℕ} [ExpChar A p]

/-- The denominator obstruction tested at just one good stalk. -/
theorem no_tight_multiplier {I : Ideal A} {P Q : PrimeSpectrum A} {x : A}
    (hPQ : P ≤ Q) (hQ : Q ∈ locus p A)
    (hP : ∀ g : A, g * x ∈ I → g ∈ P.asIdeal)
    {s : A} (hs : s ∉ P.asIdeal) : ¬ memTightClosure p I (s*x) := by
  let B := Localization.AtPrime Q.asIdeal
  have hi : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)
  let : ExpChar B p := expChar_of_injective_algebraMap hi p
  intro hx
  have hw : WeaklyFRegular p B := hQ
  have h := hw _ _ (mapTight (algebraMap A B) hi hx)
  obtain ⟨g,hg,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    Q.asIdeal.primeCompl B I (s*x)).mp h
  rw [← mul_assoc] at he
  exact (P.isPrime.mem_or_mem (hP _ he)).elim (fun h ↦ hg (hPQ h)) hs

/-- The actual affine family: no multiplier outside the generic point of
the vertex line carries X² into the tight closure before localization. -/
theorem vertex_obstruction (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] :
    let t := (Polynomial.X : Polynomial k)
    let C := interpolationAlgebra t
    letI : ExpChar C p := C.val.toRingHom.expChar Subtype.val_injective p
    ∀ s : C, s ∉ (line t).asIdeal →
      ¬ memTightClosure p (fiberIdeal t) (s * fiberLargeGenerator t 0 ^ 2) := by
  let D := Localization.AtPrime (zeroIdeal k)
  let : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (zeroIdeal k).primeCompl D inferInstance
  intro t C s hs
  exact no_tight_multiplier (line_le_origin k) (origin_mem k p)
    (multiplier Polynomial.X_ne_zero _ (inject k) (parameter_mem k)) hs

end Stalk

section Affine
universe w
open WeakLocus

/-- The same element separates plus from tight, and separates the two orders
of tight closure and localization. Both algebras are of finite type over k. -/
@[expose] def AffineSeparation (k : Type) [Field k] (p : ℕ) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra k C) (_ : ExpChar C p),
    CharP C p ∧ Algebra.FiniteType k C ∧
    ∃ (t x : C) (I : Ideal C), t ≠ 0 ∧
      (∀ n : ℕ, t^n*x ∉ tightIdeal p I) ∧
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra C D) (_ : Algebra k D)
      (_ : IsScalarTower k C D) (_ : IsLocalization.Away t D) (_ : ExpChar D p),
      CharP D p ∧ Algebra.FiniteType k D ∧
      let f := algebraMap C D
      let J := I.map f
      f x ∈ tightIdeal p J ∧ ¬ InPlus.{0,w} J (f x) ∧
      f x ∉ (tightIdeal p I).map f ∧ (tightIdeal p I).map f < tightIdeal p J

set_option maxHeartbeats 800000 in
/-- Section 11 over an arbitrary perfect field of prime characteristic. -/
theorem affine_separation (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] : AffineSeparation.{w} k p := by
  let A := Polynomial k
  let t := (Polynomial.X : A)
  have ht : t ≠ 0 := Polynomial.X_ne_zero
  let C := interpolationAlgebra t
  let s := algebraMap A C t
  let x := fiberLargeGenerator t 0 ^ 2
  let I := fiberIdeal t
  let : ExpChar C p := C.val.toRingHom.expChar Subtype.val_injective p
  have hC : Algebra.FiniteType k C :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (globalFiniteType k p)
  have hs : s ∉ (line t).asIdeal := parameter_out ht
  have hs₀ : s ≠ 0 := fun h ↦ hs (h.symm ▸ (line t).asIdeal.zero_mem)
  have hno : ∀ n : ℕ, s^n*x ∉ tightIdeal p I := fun n ↦
    vertex_obstruction k p (s^n) (show s^n ∈ (line t).asIdeal.primeCompl from
      (line t).asIdeal.primeCompl.pow_mem hs n)
  let K := Localization.Away t
  let a := algebraMap A K
  have ha : Function.Injective a :=
    IsLocalization.injective K (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  let : IsDomain K := IsLocalization.Away.isDomain K ht
  let : ExpChar K p := expChar_of_injective_algebraMap ha p
  let D := interpolationAlgebra (a t)
  let F := interpolationBaseChange a t
  let : Algebra C D := F.toAlgebra
  let : IsLocalization.Away s D := interpolationAlgebra_isLocalization (K := K) (t := t) ha
  let : Algebra k D := Algebra.compHom D (algebraMap k C)
  let : IsScalarTower k C D := IsScalarTower.of_compHom k C D
  let : ExpChar D p := D.val.toRingHom.expChar Subtype.val_injective p
  let : Algebra.FinitePresentation C D := IsLocalization.Away.finitePresentation s
  have hD : Algebra.FiniteType k D :=
    Algebra.FiniteType.trans hC (inferInstance : Algebra.FiniteType C D)
  have hi : Function.Injective (algebraMap C D) :=
    IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors hs₀)
  have hm : memTightClosure p (I.map F) (F x) := by
    simpa only [I, x, F, interpolationBaseChange_ideal, map_pow, interpolationBaseChange_large]
      using TightPlus.tight (K := K) p (IsLocalization.Away.algebraMap_isUnit t)
  have hnon : algebraMap C D x ∉ (tightIdeal p I).map (algebraMap C D) := by
    intro h
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers s) D (tightIdeal p I) x).mp h
    exact hno n hn
  have hplus : ¬ InPlus.{0,w} (I.map (algebraMap C D)) (algebraMap C D x) := by
    intro h
    obtain ⟨⟨_,⟨n,rfl⟩⟩,hn⟩ := plus_descent (Submonoid.powers s) hi h
    exact hno n (plus_tight p hn)
  exact ⟨C,inferInstance,inferInstance,inferInstance,inferInstance,
    (expChar_prime_iff C (Fact.out : p.Prime)).mp inferInstance,hC,
    s,x,I,hs₀,hno,D,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,
    (expChar_prime_iff D (Fact.out : p.Prime)).mp inferInstance,hD,hm,hplus,hnon,
    lt_of_le_not_ge (map_tightIdeal_le p hs₀ I) (fun h ↦ hnon (h hm))⟩

/-- In particular this works over the finite prime field, for every prime. -/
theorem brenner83 (p : ℕ) [Fact p.Prime] : AffineSeparation.{w} (ZMod p) p :=
  affine_separation (ZMod p) p

end Affine

end FRegularity.PaperAffine
