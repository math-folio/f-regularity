module

public import FRegularity.Affine.TightPlusAffine
public import FRegularity.Affine.TightPlusIntegral
public import FRegularity.Foundations.FRegularity
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# A finite type counterexample to Brenner's Problem 8.3

Use the interpolation algebra over the Laurent polynomial ring, then test
nonmembership on the principal open of the local interpolation example.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

namespace FRegularity.TightPlus

private theorem injective_lift {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] (s : A) [IsLocalization.Away s B] (g : B →+* C) (h : A →+* C)
    (hi : Function.Injective h) (he : ∀ a, g (algebraMap A B a) = h a) :
    Function.Injective g :=
  (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers s) g).mpr fun a b ↦
    ⟨congrArg g, fun eq ↦ congrArg (algebraMap A B) (hi ((he a).symm.trans (eq.trans (he b))))⟩

private theorem base_change {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    (φ : A →+* B) (hi : Function.Injective φ) (t : A)
    (h : memPlus (fiberIdeal t) (fiberLargeGenerator t 0 ^ 2)) :
    memPlus (fiberIdeal (φ t)) (fiberLargeGenerator (φ t) 0 ^ 2) := by
  simpa only [interpolationBaseChange_ideal, map_pow, interpolationBaseChange_large] using
    map_plus (interpolationBaseChange φ t) (interpolationBaseChange_injective φ hi t) h

set_option backward.isDefEq.respectTransparency false in
private theorem generic_not_plus {A K : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field K] [Algebra A K] {t : A} [IsLocalization.Away t K]
    (T : Type) [CommRing T] [Algebra (InterpolationVertexRing t) T]
    [IsLocalization.Away (interpolationVertexParameter t) T]
    (hi : Function.Injective (algebraMap A K)) (ht : t ≠ 0)
    {p : ℕ} [ExpChar (InterpolationVertexRing t) p]
    (hw : WeaklyFRegular p (InterpolationVertexRing t))
    (hn : ∀ n : ℕ, interpolationVertexParameter t ^ n * interpolationVertexLargeGenerator t ^ 2 ∉
      interpolationVertexFiberIdeal t) :
    ¬ memPlus (fiberIdeal (algebraMap A K t)) (fiberLargeGenerator (algebraMap A K t) 0 ^ 2) :=
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (algebraMap A K t)
  let F := interpolationBaseChange (algebraMap A K) t
  letI : Algebra B C := F.toAlgebra
  letI : IsLocalization.Away (algebraMap A B t) C := interpolationAlgebra_isLocalization hi
  let R := InterpolationVertexRing t
  let f := interpolationVertexParameter t
  have hf := interpolationVertexParameter_ne_zero ht
  have hinj := IsLocalization.injective (M := Submonoid.powers f) T
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers f) T (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  let L : C →+* T := interpolationGenericFiberToVertexAway (t := t) hi
  let j := (algebraMap R T).comp (algebraMap B R)
  have hj : Function.Injective j := fun _ _ hh ↦ IsLocalization.injective R
    (Ideal.primeCompl_le_nonZeroDivisors (interpolationVertex t)) (hinj hh)
  have he (x : B) : L (F x) = j x := interpolationGenericFiberToVertexAway_apply hi x
  have hL := injective_lift (algebraMap A B t) L j hj he
  have hI : (fiberIdeal (algebraMap A K t)).map L =
      (interpolationVertexFiberIdeal t).map (algebraMap R T) := by
    rw [← interpolationBaseChange_ideal (algebraMap A K) t, Ideal.map_map,
      interpolationVertexFiberIdeal, Ideal.map_map, show L.comp F = j from RingHom.ext he]
  have hx : L (fiberLargeGenerator (algebraMap A K t) 0 ^ 2) =
      algebraMap R T (interpolationVertexLargeGenerator t ^ 2) := by
    rw [← interpolationBaseChange_large (algebraMap A K) t, map_pow, he, map_pow]
    rfl
  fun h ↦ not_plus (T := T) hw hf hn (by simpa only [hI,hx] using map_plus L hL h)

variable (p : ℕ) [Fact p.Prime]

set_option backward.isDefEq.respectTransparency false in
theorem field_obstruction :
    ¬ memPlus (fiberIdeal (interpolationGenericParameter p))
      (fiberLargeGenerator (interpolationGenericParameter p) 0 ^ 2) :=
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  let R := InterpolationVertexRing t
  let T := InterpolationParameterLocalization p
  letI : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  letI : Algebra R T := inferInstanceAs (Algebra R (Localization.Away (interpolationVertexParameter t)))
  letI : IsLocalization.Away (interpolationVertexParameter t) T :=
    inferInstanceAs (IsLocalization.Away (interpolationVertexParameter t)
      (Localization.Away (interpolationVertexParameter t)))
  generic_not_plus (t := t) (p := p) T (IsFractionRing.injective A K)
    (interpolationCoefficientParameter_ne_zero p) (interpolationClosedRing_weaklyFRegular p)
    (interpolationClosedRing_nonmem p)

/-- Work over the actual Laurent ring, keeping all non-monomial denominators out. -/
theorem laurent_obstruction :
    let P := Polynomial (ZMod p)
    let X : P := Polynomial.X
    let W := Localization.Away X
    let u := algebraMap P W X
    ¬ memPlus (fiberIdeal u) (fiberLargeGenerator u 0 ^ 2) :=
  let P := Polynomial (ZMod p)
  let X : P := Polynomial.X
  let W := Localization.Away X
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let g := (algebraMap A K).comp (algebraMap P A)
  have hi : Function.Injective g := (IsFractionRing.injective A K).comp
    (IsLocalization.injective A
      (Ideal.primeCompl_le_nonZeroDivisors (interpolationCoefficientPrime p)))
  have hu : IsUnit (g X) := isUnit_iff_ne_zero.mpr (interpolationGenericParameter_ne_zero p)
  let φ : W →+* K := IsLocalization.Away.lift X hu
  have he (a : P) : φ (algebraMap P W a) = g a := IsLocalization.Away.lift_eq X hu a
  have hφ := injective_lift X φ g hi he
  letI : IsDomain W := IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers X) W (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  have he' : φ (algebraMap P W X) = interpolationGenericParameter p := he X
  fun h ↦ field_obstruction p (Eq.mp (congrArg
    (fun v : K ↦ memPlus (fiberIdeal v) (fiberLargeGenerator v 0 ^ 2)) he')
    (base_change φ hφ (algebraMap P W X) h))

/-- The conclusion includes the prime-field finite type and the actual
contraction from the absolute integral closure. -/
@[expose] def Counterexample (p : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsNoetherianRing A)
    (_ : ExpChar A p), CharP A p ∧ (∃ φ : ZMod p →+* A, φ.FiniteType) ∧
    ∃ (J : Ideal A) (x : A), memTightClosure p J x ∧ ¬ memPlus J x ∧
      let B := integralClosure A (AlgebraicClosure (FractionRing A))
      algebraMap A B x ∉ J.map (algebraMap A B)

private theorem realize {K : Type} [CommRing K] [IsDomain K] [ExpChar K p]
    (φ : ZMod p →+* K) (hφ : φ.FiniteType) {u : K} (hu : IsUnit u)
    (hn : ¬ memPlus (fiberIdeal u) (fiberLargeGenerator u 0 ^ 2)) :
    Counterexample p :=
  let A := interpolationAlgebra u
  letI := φ.toAlgebra
  letI : Algebra.FiniteType (ZMod p) K := hφ
  letI := Algebra.FiniteType.isNoetherianRing (ZMod p) K
  letI := affine p hu
  have ha : (algebraMap K A).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  ⟨A,inferInstance,inferInstance,Algebra.FiniteType.isNoetherianRing K A,inferInstance,
   (expChar_prime_iff A (Fact.out : p.Prime)).mp inferInstance,
   ⟨_,ha.comp hφ⟩,fiberIdeal u,fiberLargeGenerator u 0 ^ 2,tight p hu,hn,
   fun h ↦ hn (plus_iff_absolute.mpr h)⟩

/-- Brenner, Problem 8.3, in every prime characteristic. -/
theorem counterexample : Counterexample p :=
  let P := Polynomial (ZMod p)
  let X : P := Polynomial.X
  let W := Localization.Away X
  have hi := IsLocalization.injective (M := Submonoid.powers X) W
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  letI : IsDomain W := IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers X) W (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  letI : ExpChar W p := expChar_of_injective_algebraMap hi p
  have a : (algebraMap (ZMod p) P).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have b : (algebraMap P W).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  realize p _ (b.comp a) (IsLocalization.Away.algebraMap_isUnit X) (laurent_obstruction p)

end FRegularity.TightPlus
