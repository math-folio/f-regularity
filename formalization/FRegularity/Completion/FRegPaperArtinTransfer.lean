module

public import FRegularity.Completion.FRegPaperArtinCore
public import FRegularity.Completion.FRegPaperCompletion

/-!
# Passing the Artinian obstruction to the genuine completion of a ring

Source: [§10, prop:artin](../../../english/sec-completion.tex#L93).
Here L is the extension of the original fiber ideal, not a larger ideal.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperArtin

variable {R : Type*} [CommRing R]

section Application

open IsLocalRing PaperCompletion

variable [IsNoetherianRing R] [IsLocalRing R]

/-- The exact module and element in the LS obstruction. -/
@[expose] def HasArtinObstruction (T : Type*) [CommRing T] (p : ℕ) [ExpChar T p]
    (L : Ideal T) (τ w : T) : Prop :=
  let M := Poles L τ
  let ζ := w • point L τ 1
  IsArtinian T M ∧ (∀ x : M, ZeroFinitistic T p x ↔ x = 0) ∧
    ζ ≠ 0 ∧ ZeroTight T p ζ

private theorem obstruction_of_separation {p : ℕ} [ExpChar R p] {t w δ : R} {I : Ideal R}
    (hweak : WeaklyFRegular p R)
    (ht : t ∈ maximalIdeal R)
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hs : ∀ n : ℕ, t ^ n * w ∉ I ⊔ (Ideal.span {t}) ^ (n + 1))
    (hδ : δ ≠ 0)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I) :
    HasArtinObstruction R p I t w := by
  have hI : I ≠ ⊤ := by
    intro h
    apply hs 0
    rw [h, top_sup_eq]
    exact Submodule.mem_top
  refine ⟨poles_isArtinian hI ht hr, finitistic_iff_zero hweak,
    ?_, point_tight hδ hc 1⟩
  intro hz
  obtain ⟨a, ha⟩ := cleared_of_point_zero I t 1 hz
  exact hs a ha

/-- The localization quotient in the completed ring: this uses neither the
power-series classification of T/L nor a presentation of its Matlis dual. -/
theorem artin_hat {p : ℕ} [ExpChar R p] {t w δ : R} {I : Ideal R}
    (hweak : letI := hat_expChar (R := R) p; WeaklyFRegular p (Hat R))
    (ht : t ∈ maximalIdeal R)
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hs : ∀ n : ℕ, t ^ n * w ∉ I ⊔ (Ideal.span {t}) ^ (n + 1))
    (hδ : δ ≠ 0)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I) :
    letI := hat_expChar (R := R) p
    let T := Hat R
    let f := algebraMap R T
    let L := I.map f
    HasArtinObstruction T p L (f t) (f w) := by
  let := hat_expChar (R := R) p
  let := hat_flat (R := R)
  let T := Hat R
  let f := algebraMap R T
  have hw (n : ℕ) : t ^ n * w ∉ I := fun h => hs n (Ideal.mem_sup_left h)
  obtain ⟨hd, _, hc'⟩ := witnesses_hat hδ hw hc
  have ht' : f t ∈ maximalIdeal T :=
    AdicCompletion.maximalIdeal_eq_map.ge (Ideal.mem_map_of_mem f ht)
  refine obstruction_of_separation (I := I.map f) (w := f w) (δ := f δ)
    hweak ht' (parameter_hat hr) ?_ hd hc'
  intro a ha
  apply hs a
  apply (mem_map_iff (R := R) (S := T) _ _).mp
  rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_mul, map_pow]
  exact ha

/-- Package the domain and Artinian conclusions at the same parameters. -/
@[expose] def CompletedArtinClaim (p : ℕ) [ExpChar R p] (t w : R) (I : Ideal R) : Prop :=
  letI := hat_expChar (R := R) p
  let T := Hat R
  let f := algebraMap R T
  IsDomain T ∧ HasArtinObstruction T p (I.map f) (f t) (f w)

theorem completedClaim_of_inputs {p : ℕ} [ExpChar R p] {t w δ : R} {I : Ideal R}
    (hdom : IsDomain (Hat R))
    (hweak : letI := hat_expChar (R := R) p; WeaklyFRegular p (Hat R))
    (ht : t ∈ maximalIdeal R)
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hs : ∀ n : ℕ, t ^ n * w ∉ I ⊔ (Ideal.span {t}) ^ (n + 1))
    (hδ : δ ≠ 0)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I) :
    CompletedArtinClaim p t w I :=
  ⟨hdom, artin_hat hweak ht hr hs hδ hc⟩

end Application

end FRegularity.PaperArtin
