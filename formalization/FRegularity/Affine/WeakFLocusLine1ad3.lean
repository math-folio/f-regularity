module

public import FRegularity.Foundations.FRegularity
public import FRegularity.Affine.TightPlusAffine
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.RingTheory.Jacobson.Polynomial

/-!
# Weak F-regularity on the parameter line

A single ideal and a single element work at every point on the punctured
line, including closed points. All local rings here are domains.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.WeakLocus

open PrimeSpectrum

section Locus

variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ} [ExpChar R p] [ExpChar S p]

/-- An injective homomorphism preserves a tight closure witness in a domain. -/
theorem mapTight (f : R →+* S) (hf : Function.Injective f) {I : Ideal R} {x : R}
    (hx : memTightClosure p I x) : memTightClosure p (I.map f) (f x) :=
  let ⟨d, hd, n, hn⟩ := hx
  ⟨f d, fun h ↦ hd (hf (h.trans (map_zero f).symm)), n, fun e he ↦
    have eq : (frobeniusPower p e I).map f = frobeniusPower p e (I.map f) :=
      (Ideal.map_map _ _).trans ((congrArg I.map (f.iterateFrobenius_comm p e)).trans
        (Ideal.map_map _ _).symm)
    show f d * f x ^ (p ^ e) ∈ frobeniusPower p e (I.map f) from by
      simpa only [eq, map_mul, map_pow] using Ideal.mem_map_of_mem f (hn e he)⟩

theorem ofEquiv (E : R ≃+* S) (h : WeaklyFRegular p S) : WeaklyFRegular p R :=
  fun _ _ hx ↦
    let ⟨_, hy, he⟩ := (Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective).mp
      (h _ _ (mapTight E.toRingHom E.injective hx))
    E.injective he ▸ hy

end Locus

/-- The weakly F-regular locus on the spectrum of a domain. -/
@[expose] def locus (p : ℕ) (R : Type) [CommRing R] [IsDomain R] [ExpChar R p] :
    Set (PrimeSpectrum R) :=
  {Q | letI : ExpChar (Localization.AtPrime Q.asIdeal) p :=
         expChar_of_injective_algebraMap (IsLocalization.injective _
           (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)) p
       WeaklyFRegular p (Localization.AtPrime Q.asIdeal)}

/-- Restriction to closed points with the subspace topology. -/
@[expose] def closedLocus (p : ℕ) (R : Type) [CommRing R] [IsDomain R] [ExpChar R p] :
    Set (closedPoints (PrimeSpectrum R)) :=
  Subtype.val ⁻¹' locus p R

/-- An open neighborhood of the special point meets the punctured line
in a closed point. This second step uses the Jacobson hypothesis. -/
theorem bothNotOpen {R : Type} [CommRing R] [IsJacobsonRing R]
    {W : Set (PrimeSpectrum R)} {P m : PrimeSpectrum R} {t : R}
    (hPm : P ≤ m) (hm : IsClosed {m}) (ht : t ∉ P.asIdeal) (hw : m ∈ W)
    (hbad : ∀ Q : PrimeSpectrum R, P ≤ Q → t ∉ Q.asIdeal → Q ∉ W) :
    ¬ IsOpen W ∧ ¬ IsOpen ((Subtype.val : closedPoints (PrimeSpectrum R) → _) ⁻¹' W) :=
  have hspec := (le_iff_specializes P m).mp hPm
  ⟨fun h ↦ hbad P le_rfl ht (hspec.mem_open h hw),
   fun h ↦
    let ⟨U, hU, hu⟩ := isOpen_induced_iff.mp h
    have hUm : (⟨m, hm⟩ : closedPoints (PrimeSpectrum R)) ∈ Subtype.val ⁻¹' U :=
      (Set.ext_iff.mp hu _).mpr hw
    let V := U ∩ (basicOpen t : Set (PrimeSpectrum R))
    let Z := zeroLocus (P.asIdeal : Set R)
    have hP : P ∈ V ∩ Z :=
      ⟨⟨hspec.mem_open hU hUm, ht⟩, Set.Subset.rfl⟩
    let ⟨Q, ⟨⟨hQU, htQ⟩, hPQ⟩, hQ⟩ := jacobsonSpace_iff_locallyClosed.mp
      (inferInstance : JacobsonSpace (PrimeSpectrum R)) (V ∩ Z) ⟨P, hP⟩
      ⟨V, Z, hU.inter (basicOpen t).isOpen, isClosed_zeroLocus _, rfl⟩
    hbad Q hPQ htQ ((Set.ext_iff.mp hu ⟨Q, hQ⟩).mp hQU)⟩

/-- A single tight closure membership after inverting t suffices for
membership at every point of D(t). The nonmembership is tested before
localization on all multipliers outside the prime. -/
theorem notMem_of_away {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {p : ℕ} [ExpChar R p] [ExpChar S p] [Algebra R S] {t x : R} [IsLocalization.Away t S]
    {I : Ideal R} (h : memTightClosure p (I.map (algebraMap R S)) (algebraMap R S x))
    (Q : PrimeSpectrum R) (ht : t ∉ Q.asIdeal) (hn : ∀ g : R, g * x ∈ I → g ∈ Q.asIdeal) :
    Q ∉ locus p R :=
  let T := Localization.AtPrime Q.asIdeal
  let f := algebraMap R T
  let hf : Function.Injective f :=
    IsLocalization.injective T (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)
  letI : ExpChar T p := expChar_of_injective_algebraMap hf p
  have hu (y : Submonoid.powers t) : IsUnit (f y) :=
    IsLocalization.map_units T
      (⟨y, (Submonoid.powers_le.mpr (show t ∈ Q.asIdeal.primeCompl from ht)) y.property⟩ :
        Q.asIdeal.primeCompl)
  let L : S →+* T := IsLocalization.lift (g := f) hu
  have he (a : R) : L (algebraMap R S a) = f a :=
    IsLocalization.lift_eq (S := S) (g := f) hu a
  have hL : L.comp (algebraMap R S) = f := RingHom.ext he
  have hi : Function.Injective L :=
    (IsLocalization.lift_injective_iff (S := S) (g := f) hu).mpr fun a b ↦
      ⟨fun e ↦ (he a).symm.trans ((congrArg L e).trans (he b)),
       fun e ↦ congrArg (algebraMap R S) (hf e)⟩
  have htight : memTightClosure p (I.map f) (f x) := by
    simpa only [Ideal.map_map, hL, he x] using mapTight L hi h
  fun (hw : WeaklyFRegular p T) ↦
    let ⟨g, hg, hgI⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      Q.asIdeal.primeCompl T I x).mp (hw _ _ htight)
    hg (hn g hgI)

section Line

variable {A : Type} [CommRing A]

/-- Retraction onto the base of the family. -/
@[expose] noncomputable def coeff (t : A) : interpolationAlgebra t →+* A :=
  MvPolynomial.constantCoeff.comp (interpolationAlgebra t).val.toRingHom

theorem coeff_base (t r : A) :
    coeff t (algebraMap A (interpolationAlgebra t) r) = r :=
  show MvPolynomial.constantCoeff (algebraMap A (InterpolationPolynomialRing A) r) = r from
    MvPolynomial.constantCoeff_C (Fin 3) r

variable [IsDomain A]

/-- The generic point of the section of vertices. -/
@[expose] noncomputable def line (t : A) : PrimeSpectrum (interpolationAlgebra t) :=
  ⟨RingHom.ker (coeff t), RingHom.ker_isPrime _⟩

theorem parameter_out {t : A} (ht : t ≠ 0) :
    algebraMap A (interpolationAlgebra t) t ∉ (line t).asIdeal :=
  fun h ↦ ht ((coeff_base t t).symm.trans (RingHom.mem_ker.mp h))

/-- Nonmembership is controlled by the constant coefficient, tested after
embedding the coefficient ring into a local ring at the zero of t. -/
theorem multiplier {D : Type} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D]
    {t : A} (ht : t ≠ 0) (f : A →+* D) (hi : Function.Injective f)
    (hf : f t ∈ IsLocalRing.maximalIdeal D)
    (g : interpolationAlgebra t)
    (hg : g * fiberLargeGenerator t 0 ^ 2 ∈ fiberIdeal t) : g ∈ (line t).asIdeal :=
  let F := interpolationBaseChange f t
  have hf0 : f t ≠ 0 := fun h ↦ ht (hi (h.trans (map_zero f).symm))
  have hf1 : f t ≠ 1 := fun h ↦ by simp [h] at hf
  have hm : F g * fiberLargeGenerator (f t) 0 ^ 2 ∈ fiberIdeal (f t) := by
    simpa only [F, map_mul, map_pow, interpolationBaseChange_large, interpolationBaseChange_ideal]
      using Ideal.mem_map_of_mem F hg
  have hz := fiber_constantCoeff_eq_zero_of_mul_large_sq_mem_ideal (f t) hf0 hf1
    (interpolationPiece_one_le_span hf0 hf) (F g) hm
  RingHom.mem_ker.mpr (hi ((MvPolynomial.constantCoeff_map f g.val).symm.trans
    (hz.trans (map_zero f).symm)))

theorem punctured {p : ℕ} [ExpChar A p]
    {D : Type} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D]
    {t : A} [ExpChar (interpolationAlgebra t) p] (ht : t ≠ 0)
    (f : A →+* D) (hi : Function.Injective f) (hf : f t ∈ IsLocalRing.maximalIdeal D)
    (Q : PrimeSpectrum (interpolationAlgebra t))
    (hQ : line t ≤ Q) (htQ : algebraMap A (interpolationAlgebra t) t ∉ Q.asIdeal) :
    Q ∉ locus p (interpolationAlgebra t) :=
  let K := Localization.Away t
  let a := algebraMap A K
  have ha : Function.Injective a :=
    IsLocalization.injective K (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  letI : IsDomain K := IsLocalization.isDomain_of_le_nonZeroDivisors K
    (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  letI : ExpChar K p := expChar_of_injective_algebraMap ha p
  let B := interpolationAlgebra t
  let S := interpolationAlgebra (a t)
  let F := interpolationBaseChange a t
  letI : Algebra B S := F.toAlgebra
  letI : IsLocalization.Away (algebraMap A B t) S :=
    interpolationAlgebra_isLocalization (K := K) (t := t) ha
  letI : ExpChar S p := S.val.toRingHom.expChar Subtype.val_injective p
  have hm : memTightClosure p ((fiberIdeal t).map F) (F (fiberLargeGenerator t 0 ^ 2)) := by
    simpa only [F, interpolationBaseChange_ideal, map_pow, interpolationBaseChange_large]
      using TightPlus.tight (K := K) p (IsLocalization.Away.algebraMap_isUnit t)
  notMem_of_away (S := S) (x := fiberLargeGenerator t 0 ^ 2) (I := fiberIdeal t)
    hm Q htQ (fun g hg ↦ hQ (multiplier ht f hi hf g hg))

end Line
end FRegularity.WeakLocus
