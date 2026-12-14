module

public import FRegularity.Localization.FRegPaperCutBounds

/-!
# Quantitative lower bounds for the stabilization stage of the Koszul kernels

Source: [cor:kernel-rate](../../../english/sec-completion.tex#L204).
The conditional hypothesis is the ordinary injective stage presentation,
not a Frobenius-twisted presentation or a uniform stabilization bound.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperPrecision


section GenericBounds

open PaperCompletion

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {p : ℕ} [Fact p.Prime] [ExpChar R p] {δ t w : R} {I : Ideal R}

private def NormalizationSchema (p : ℕ) (δ t : R) : Prop :=
  ∀ {e H M : ℕ}, MaximalCut 1 (p ^ e) H → M * p ^ e ≤ interpolationCutoff H →
  ∀ {j : ℕ}, j < p ^ e → ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
    IsFrobeniusInverseLinear p e φ ∧ φ (t ^ j * δ ^ 1) = 1

end GenericBounds

section GenericKernel
open PaperCompletion
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {p : ℕ} [ExpChar R p] [Fact p.Prime] {I : Ideal R} {t δ w : R}
local notation "T" => Hat R

/-- Squared lower bounds on kₑ = rₑ − 1. For q = p^e sufficiently large,
√(2q/27) ≤ 4c rₑ + C, improved to √(2q/27) ≤ rₑ + C if the first
parameter is t. The ordinary injective stage presentation is explicit. -/
@[expose] def KernelTarget (p : ℕ) [ExpChar R p] (t : R) : Prop :=
  ∀ {U : Type u} [AddCommGroup U] [Module T U]
    [Module.Injective T U]
    {J : Ideal T} {x y z v : T}
    (_hJ : J ≠ ⊥) (_hr : (parameters x y z v 1).radical = IsLocalRing.maximalIdeal T)
    (_D : StagePresentation J (parameters x y z v) (x * y * z * v) U)
    {c : ℕ} (_ht : (algebraMap R T t) ^ c ∈ parameters x y z v 1),
    letI := hat_expChar (R := R) p
    ∃ C E : ℕ, ∀ e ≥ E,
      let k := stableOffset (R := T) p e J (parameters_step x y z v)
      2 * p ^ e ≤ 27 * (4 * c * (k + 1) + C) ^ 2 ∧
      (x = algebraMap R T t → 2 * p ^ e ≤ 27 * (k + 1 + C) ^ 2)

private theorem generic_kernel_rate (hδ : δ ≠ 0) (hw : ∀ n : ℕ, t ^ n * w ∉ I)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I)
    (happ : NormalizationSchema p δ t) :
    KernelTarget p t := by
  intro U _ _ _ J x y z v hJ hr D c ht
  let := hat_expChar (R := R) p
  obtain ⟨a, ha⟩ := kernel_rate_hat (R := R) (p := p)
    (I := I) (t := t) (δ := δ) (w := w) hδ hw hc hJ hr D ht
  obtain ⟨E, hE⟩ := exists_maximal_cut (ell := 1) (by decide) a
  refine ⟨a + 4, E + 1, fun e he => ?_⟩
  obtain ⟨H, hH, hM⟩ := hE (p ^ e)
    ((show E ≤ e by omega).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
  let M := interpolationCutoff H / (p ^ e)
  obtain ⟨φ, hφ, hφδ⟩ := happ hH (Nat.div_mul_le_self _ _)
    (show 0 < p ^ e from hH.q_pos)
  have hd : φ δ = 1 := by simpa only [pow_zero, one_mul, pow_one] using hφδ
  obtain ⟨h₁, h₂⟩ := ha e (by omega) M hM φ hφ hd
  have hsq : 2 * p ^ e ≤ 27 * (M + 4) ^ 2 := by
    simpa only [M, one_pow, mul_one] using hH.precision_bounds.2
  constructor
  · apply hsq.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have hle (k : ℕ) : c * (4 * k + 1) ≤ 4 * c * (k + 1) := by
      rw [Nat.mul_comm 4 c, mul_assoc]
      exact Nat.mul_le_mul_left c (by omega)
    exact (show M + 4 ≤ c * (4 * stableOffset (R := T) p e J (parameters_step x y z v) + 1) +
      (a + 4) by omega).trans (Nat.add_le_add_right (hle _) _)
  · intro hx
    have hh := h₂ hx
    exact hsq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end GenericKernel

open PaperCompletion

attribute [local instance] isNoetherianRing_interpolationVertexRing

variable (p : ℕ) [Fact p.Prime]
local notation "R" => InterpolationClosedRing p
local notation "t" => interpolationCoefficientParameter p
set_option maxHeartbeats 100000

/-- The actual completed vertex has the numerical stabilization bounds. -/
theorem vertex_kernel_rate :
    KernelTarget («R» := R) p (interpolationVertexParameter t) :=
  @generic_kernel_rate R inferInstance (isNoetherianRing_interpolationVertexRing p)
    inferInstance p inferInstance inferInstance
    (interpolationVertexFiberIdeal t) (interpolationVertexParameter t)
    (interpolationVertexWitness t) (interpolationVertexLargeGenerator t ^ 2)
    (interpolationVertexWitness_ne_zero t)
    (fun n => interpolationClosedRing_nonmem p n)
    (fun e _ => interpolationClosedRing_pow_mul_mem_frobeniusPower p e)
    (fun {_ _ _} hh hp {_} hj => vertex_approximation_of_cut hh hp hj)

end FRegularity.PaperPrecision
