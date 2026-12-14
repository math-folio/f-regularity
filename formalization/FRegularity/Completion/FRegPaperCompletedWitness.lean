module

public import FRegularity.Foundations.FRegularity
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.Localization
public import FRegularity.Completion.FRegPaperFrobeniusCompletion

/-!
# The explicit failure on the completed interpolation vertex

The obstruction to a Frobenius splitting, the cyclic test for non-purity,
and the failure after inverting the parameter can all be transported along
a faithfully flat map from a domain. This proof does not use analytic
normality or an assertion that tight closure commutes with completion.
We use the existing domain-style definitions `StronglyFRegular` and
`memTightClosure`; the multiplier here comes from a nonzero element of
the original domain, so remains regular under flat extension.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity

open scoped nonZeroDivisors

theorem flat_map_regular {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] {x : A} (h : x ∈ A⁰) : algebraMap A B x ∈ B⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) h
  simpa only [Algebra.smul_def, mul_zero] using hy

/-- Denominator and multiplier are nonzerodivisors. This extra information
matters before analytic normality has been established. -/
def RegularObstruction {S : Type} [CommRing S] (p : ℕ) [ExpChar S p]
    (t δ w : S) (I : Ideal S) : Prop :=
  t ∈ S⁰ ∧ δ ∈ S⁰ ∧ δ ≠ 0 ∧ (∀ i : ℕ, t ^ i * w ∉ I) ∧
    ∀ e : ℕ, ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I

section Consequences

variable {S : Type} [CommRing S] {p : ℕ} [ExpChar S p] {t δ w : S} {I : Ideal S}

/-- The fixed regular multiplier obstructs every splitting, including for e=0. -/
theorem RegularObstruction.no_normalized_map (h : RegularObstruction p t δ w I)
    (e : ℕ) {φ : S →+ S} (hφ : IsFrobeniusInverseLinear p e φ) : φ δ ≠ 1 :=
  no_splitting_of_pow_mul_mem_frobeniusPower h.2.2.2.1 (h.2.2.2.2 e) hφ

theorem RegularObstruction.not_strong (h : RegularObstruction p t δ w I) :
    ¬ StronglyFRegular p S := by
  intro hs
  obtain ⟨e,_,φ,hφ,hval⟩ := hs δ h.2.2.1
  exact h.no_normalized_map e hφ hval

/-- After inverting t the *same* multiplier, not just some nonzero element,
is regular and gives the tight closure equations at every exponent. -/
theorem RegularObstruction.away (h : RegularObstruction p t δ w I)
    (U : Type) [CommRing U] [Algebra S U] [IsLocalization.Away t U] [ExpChar U p] :
    let g := algebraMap S U
    g δ ∈ U⁰ ∧ g δ ≠ 0 ∧ (∀ e : ℕ, g δ * (g w) ^ (p ^ e) ∈ frobeniusPower p e (I.map g)) ∧
      g w ∉ I.map g := by
  have hu : Module.Flat S U := IsLocalization.flat U (Submonoid.powers t)
  have hinj := IsLocalization.injective U (Submonoid.powers_le.mpr h.1)
  refine ⟨flat_map_regular h.2.1, fun hz => h.2.2.1 (hinj (hz.trans (map_zero _).symm)),
    fun e => (algebraMap_mul_pow_mem_frobeniusPower_iff (t := t)).mpr (h.2.2.2.2 e), ?_⟩
  intro hw
  obtain ⟨_,⟨n,rfl⟩,hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers t) U I w).mp hw
  exact h.2.2.2.1 n hn

theorem RegularObstruction.failures (h : RegularObstruction p t δ w I) :
    WitnessFailure p t δ w I := by
  let U := Localization.Away t
  let : ExpChar U p := expChar_of_injective_algebraMap
    (IsLocalization.injective U (Submonoid.powers_le.mpr h.1)) p
  obtain ⟨_,hne,heq,hout⟩ := h.away U
  have hmem : memTightClosure p (I.map (algebraMap S U)) (algebraMap S U w) :=
    ⟨_,hne,0,fun e _ => heq e⟩
  exact ⟨fun e => noninjective_frobenius_tensor h.2.2.2.1 (h.2.2.2.2 e),
    U, inferInstance, inferInstance, inferInstance, inferInstance, fun hs => hout (hs _ _ hmem),
    hmem, hout⟩

end Consequences

section Transport

variable {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [ExpChar R p]

/-- Transport the concrete obstruction, without supposing a domain target. -/
theorem regularObstruction_of_faithfullyFlat (S : Type) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [ExpChar S p]
    {t δ w : R} {I : Ideal R} (ht : t ≠ 0) (hδ : δ ≠ 0)
    (hw : ∀ i : ℕ, t ^ i * w ∉ I)
    (hm : ∀ e : ℕ, ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I) :
    let f := algebraMap R S
    RegularObstruction p (f t) (f δ) (f w) (I.map f) := by
  let f := algebraMap R S
  have hf := FaithfulSMul.algebraMap_injective R S
  refine ⟨flat_map_regular (mem_nonZeroDivisors_iff_ne_zero.mpr ht),
    flat_map_regular (mem_nonZeroDivisors_iff_ne_zero.mpr hδ),
    fun hz => hδ (hf (hz.trans (map_zero _).symm)), ?_, ?_⟩
  · intro n
    rw [← map_pow, ← map_mul, ← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat]
    exact hw n
  · intro e
    obtain ⟨n,hn⟩ := hm e
    have hmap : (frobeniusPower p e I).map f = frobeniusPower p e (I.map f) := by
      rw [frobeniusPower, Ideal.map_map, f.iterateFrobenius_comm p e, frobeniusPower,
        Ideal.map_map]
    exact ⟨n, by rw [← hmap, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
                 exact Ideal.mem_map_of_mem f hn⟩

end Transport

/-- Write the completion map with its local base ring explicit. -/
abbrev localCompletionMap (R : Type) [CommRing R] [IsLocalRing R] :
    R →+* LocalCompletion R := algebraMap R (LocalCompletion R)

set_option backward.isDefEq.respectTransparency false in
/-- The actual images of the parameter, δ, X² and the fibre ideal. -/
theorem completedVertex_regularObstruction (p : ℕ) [Fact p.Prime] :
    let a := interpolationCoefficientParameter p
    let f := localCompletionMap (InterpolationClosedRing p)
    RegularObstruction p (f (interpolationVertexParameter a)) (f (interpolationVertexWitness a))
      (f (interpolationVertexLargeGenerator a ^ 2)) ((interpolationVertexFiberIdeal a).map f) := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  let := faithfullyFlat_interpolationVertexCompletion p
  exact regularObstruction_of_faithfullyFlat (R := InterpolationClosedRing p)
    (p := p) (InterpolationVertexCompletion p)
    (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p))
    (interpolationVertexWitness_ne_zero (interpolationCoefficientParameter p))
    (interpolationClosedRing_nonmem p) (interpolationClosedRing_pow_mul_mem_frobeniusPower p)

set_option backward.isDefEq.respectTransparency false in
theorem completedVertex_failures (p : ℕ) [Fact p.Prime] :
    let a := interpolationCoefficientParameter p
    let f := localCompletionMap (InterpolationClosedRing p)
    WitnessFailure p (f (interpolationVertexParameter a)) (f (interpolationVertexWitness a))
      (f (interpolationVertexLargeGenerator a ^ 2)) ((interpolationVertexFiberIdeal a).map f) ∧
      ¬ StronglyFRegular p (InterpolationVertexCompletion p) :=
  ⟨(completedVertex_regularObstruction p).failures, (completedVertex_regularObstruction p).not_strong⟩

end FRegularity
