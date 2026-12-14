module

public import FRegularity.Foundations.FEssentialType
public import FRegularity.Foundations.FPurity
public import FRegularity.Localization.FNonmembership
public import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericContainment

/-!
# Weak F-regularity does not imply strong F-regularity

The same local domain and ideal give a failure of localization at one element.
The non-purity assertion tests the actual tensor of the map sending 1 to F_*^e δ.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FRegularity


/-- Both failures are detected by the same element tested against the same ideal. -/
@[expose] def WitnessFailure {R : Type} [CommRing R] (p : ℕ) [ExpChar R p]
    (t δ x : R) (I : Ideal R) : Prop :=
  (∀ e : ℕ, ¬ Function.Injective ((frobeniusTestMap p e δ).lTensor (R ⧸ I))) ∧
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (_ : IsLocalization.Away t T)
      (_ : ExpChar T p), ¬ WeaklyFRegular p T ∧
      memTightClosure p (I.map (algebraMap R T)) (algebraMap R T x) ∧
      algebraMap R T x ∉ I.map (algebraMap R T)

private theorem realize_failures {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [ExpChar R p]
    {t δ x : R} {I : Ideal R} (ht : t ≠ 0) (hδ : δ ≠ 0) (hn : ∀ n : ℕ, t^n*x ∉ I)
    (hm : ∀ e : ℕ, ∃ n : ℕ, t^n * δ * x^(p^e) ∈ frobeniusPower p e I) :
    WitnessFailure p t δ x I :=
  let T := Localization.Away t
  letI : ExpChar T p := expChar_of_injective_algebraMap
    (IsLocalization.injective (R := R) (M := Submonoid.powers t) T
      (powers_le_nonZeroDivisors_of_noZeroDivisors ht)) p
  have hmem := tightClosureWitness_away_of_pow_mul_mem_frobeniusPower (S := T)
    ht hδ hn (fun e _ ↦ hm e)
  ⟨fun e ↦ noninjective_frobenius_tensor hn (hm e),
    T, inferInstance, inferInstance, inferInstance, inferInstance,
    fun h ↦ hmem.2 (h _ _ hmem.1), hmem⟩

variable (p : ℕ) [Fact p.Prime]

set_option backward.isDefEq.respectTransparency false in
theorem interpolationClosedRing_nonmem (n : ℕ) :
    let t := interpolationCoefficientParameter p
    interpolationVertexParameter t ^ n * (interpolationVertexLargeGenerator t ^ 2) ∉
      interpolationVertexFiberIdeal t :=
  fiber_closed_parameter_mul_large_sq_not_mem_mapped_ideal p n

set_option backward.isDefEq.respectTransparency false in
theorem interpolationClosedRing_notStrong :
    ¬ StronglyFRegular p (InterpolationClosedRing p) :=
  not_stronglyFRegular_of_pow_mul_mem_frobeniusPower
    (interpolationVertexWitness_ne_zero (interpolationCoefficientParameter p))
    (interpolationClosedRing_nonmem p)
    (fun e _ ↦ interpolationClosedRing_pow_mul_mem_frobeniusPower p e)


set_option backward.isDefEq.respectTransparency false in
theorem interpolationClosedRing_failures :
    let t := interpolationCoefficientParameter p
    WitnessFailure p (interpolationVertexParameter t) (interpolationVertexWitness t)
      (interpolationVertexLargeGenerator t ^ 2) (interpolationVertexFiberIdeal t) :=
  realize_failures (R := InterpolationClosedRing p) (p := p)
    (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p))
    (interpolationVertexWitness_ne_zero (interpolationCoefficientParameter p))
    (interpolationClosedRing_nonmem p) (interpolationClosedRing_pow_mul_mem_frobeniusPower p)

set_option backward.isDefEq.respectTransparency false in
/-- In each prime characteristic the same local domain witnesses failure of the
weak-implies-strong conjecture and failure of weak regularity under localization. -/
theorem counterexample :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R) (_ : ExpChar R p), CharP R p ∧
      (∃ f : ZMod p →+* R, f.EssFiniteType) ∧ (frobenius R p).Finite ∧
      (∀ (I : Ideal R) (z : R), memTightClosure p I z ↔ z ∈ I) ∧
      WeaklyFRegular p R ∧ ¬ StronglyFRegular p R ∧
      ∃ (t δ x : R) (I : Ideal R), t ≠ 0 ∧ δ ≠ 0 ∧
        (∀ e : ℕ, ¬ Function.Injective ((frobeniusTestMap p e δ).lTensor (R ⧸ I))) ∧
        ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (_ : IsLocalization.Away t T)
          (_ : ExpChar T p), ¬ WeaklyFRegular p T ∧
          memTightClosure p (I.map (algebraMap R T)) (algebraMap R T x) ∧
          algebraMap R T x ∉ I.map (algebraMap R T) :=
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  have hw := interpolationClosedRing_weaklyFRegular p
  ⟨R, inferInstance, inferInstance, isNoetherianRing_interpolationVertexRing p, inferInstance,
    inferInstance, (expChar_prime_iff R (Fact.out : p.Prime)).mp inferInstance,
    interpolationClosedRing_essFiniteType p, finite_frobenius_interpolationVertexRing p,
    fun _ _ ↦ memTightClosure_iff_mem hw, hw, interpolationClosedRing_notStrong p,
    interpolationVertexParameter t, interpolationVertexWitness t, interpolationVertexLargeGenerator t ^ 2,
    interpolationVertexFiberIdeal t,
    interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p),
    interpolationVertexWitness_ne_zero t, interpolationClosedRing_failures p⟩

end FRegularity
