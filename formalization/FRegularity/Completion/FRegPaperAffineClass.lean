module

public import FRegularity.Localization.FRegPaperAffineLeast
public import FRegularity.Localization.FRegPaperSection

/-!
# The distinguished local-cohomology class and the affine denominator

Source: [the proof of §10, thm:lc](../../../english/sec-completion.tex#L58).
The least t-exponent of the class ξ_e itself, not just a lower bound
for the entire local cohomology module, is the affine s_q.
-/

public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperPrecision
open PaperCompletion IsLocalRing

section Completed

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {p : ℕ} [ExpChar R p] {I : Ideal R} {t δ w : R} {e s : ℕ}
local notation "T" => Hat R

/-- Membership, exact least annihilating exponent, and comparison
with the annihilation exponent of the entire H⁰. -/
@[expose] def ClassExponent (p : ℕ) [ExpChar R p] (e s : ℕ)
    (I : Ideal R) (t δ w : R) : Prop :=
  letI := hat_expChar (R := R) p
  let f := algebraMap R T
  let K := frobeniusPower p e (I.map f)
  let ξ := Ideal.Quotient.mk K (f δ * (f w) ^ (p ^ e))
  ξ ∈ hZero (maximalIdeal T) (T ⧸ K) ∧
    IsLeast {n : ℕ | (f t) ^ n • ξ = 0} s ∧ s ≤ hatIndex p e I

theorem classExponent_of_vertex (ht : t ∈ maximalIdeal R)
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hs : IsLeast {n : ℕ | t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I} s) :
    ClassExponent p e s I t δ w := by
  let := hat_expChar (R := R) p
  let f := algebraMap R T
  let K := frobeniusPower p e (I.map f)
  let z := f δ * (f w) ^ (p ^ e)
  have hc : (f t) ^ s * z ∈ K := by
    rw [show z = f δ * (f w) ^ (p ^ e) from rfl, ← mul_assoc]
    exact (cleared_hat_iff p e s I t δ w).mpr hs.1
  have hh (n : ℕ) : (f t) ^ n • Ideal.Quotient.mk K z = 0 ↔
      t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, show z = f δ * (f w) ^ (p ^ e) from rfl, ← mul_assoc]
    exact cleared_hat_iff p e n I t δ w
  exact ⟨quotient_mem_hZero (parameter_frobenius p e (parameter_hat hr)) ⟨s,hc⟩,
    ⟨(hh s).mpr hs.1, fun n hn => hs.2 ((hh n).mp hn)⟩,
    hs.2 (hatIndex_clears ht hr ⟨s,hs.1⟩)⟩

end Completed

section Actual

variable (p : ℕ) [Fact p.Prime]
local notation "t₀" => interpolationCoefficientParameter p
local notation "R₀" => InterpolationClosedRing p

/-- The equality of the least t-exponent of ξ_e and the least clearing
exponent s_q in B, at every e including zero. In particular λ_e ≥ s_q. -/
theorem affineLeast_completedClass (e : ℕ) :
    @ClassExponent R₀ inferInstance inferInstance (isNoetherianRing_interpolationVertexRing p)
      p inferInstance e (affineLeast p e) (interpolationVertexFiberIdeal t₀)
      (interpolationVertexParameter t₀) (interpolationVertexWitness t₀)
      (interpolationVertexLargeGenerator t₀ ^ 2) :=
  @classExponent_of_vertex R₀ inferInstance inferInstance
    (isNoetherianRing_interpolationVertexRing p) p inferInstance
    (interpolationVertexFiberIdeal t₀) (interpolationVertexParameter t₀)
    (interpolationVertexWitness t₀) (interpolationVertexLargeGenerator t₀ ^ 2)
    e (affineLeast p e)
    (interpolationVertexParameter_mem_maximalIdeal
      (interpolationCoefficientParameter_mem_maximalIdeal p))
    (closed_parameter_radical p) (affineLeast_vertex p e)

end Actual

end FRegularity.PaperPrecision
