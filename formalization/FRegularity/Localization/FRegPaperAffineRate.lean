module

public import FRegularity.Localization.FRegPaperVertexRate

/-!
# Sharp affine denominator lower bounds

Source: [prop:denominator](../../../english/generic.tex#L249).
We prove the stronger non-asymptotic version with an explicit error 4q.
The squared expression 2q³ ≤ 27(n+4q)² says n ≥ √(2/27) q^(3/2) − 4q.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 100000

namespace FRegularity.PaperPrecision

open PaperCompletion

private theorem mapped_affine_clearing {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {p e n : ℕ} [ExpChar A p] [ExpChar B p] {I : Ideal A} {t δ X : A}
    (h : t ^ n * δ * X ^ (2 * p ^ e) ∈ frobeniusPower p e I) :
    f t ^ n * f δ * (f X ^ 2) ^ (p ^ e) ∈ frobeniusPower p e (I.map f) := by
  rw [← map_frobeniusPower, ← pow_mul, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  exact Ideal.mem_map_of_mem f h

private theorem lower_rate_comap {A R : Type*} [CommRing A] [CommRing R]
    {p : ℕ} [ExpChar A p] [ExpChar R p] {X d τ : A} {K : Ideal A} (f : A →+* R)
    (hl : ∃ E : ℕ, ∀ e ≥ E, ∀ n : ℕ,
      f τ ^ n * f d * (f X ^ 2) ^ (p ^ e) ∈ frobeniusPower p e (K.map f) →
      2 * (p ^ e) ^ 3 ≤ 27 * (n + 4 * p ^ e) ^ 2) :
    ∃ E : ℕ, ∀ e ≥ E, ∀ n : ℕ, τ ^ n * d * X ^ (2 * p ^ e) ∈ frobeniusPower p e K →
      2 * (p ^ e) ^ 3 ≤ 27 * (n + 4 * p ^ e) ^ 2 := by
  obtain ⟨E, hE⟩ := hl
  exact ⟨E, fun e he n hn => hE e he n (mapped_affine_clearing f hn)⟩

variable (p : ℕ) [Fact p.Prime]
local notation "t" => interpolationCoefficientParameter p
local notation "A" => InterpolationCoefficientRing p
local notation "B" => interpolationAlgebra t
local notation "R" => InterpolationClosedRing p

/-- The same conclusion inside the affine interpolation algebra B. -/
theorem affine_denominator_rate :
    ∃ E : ℕ, ∀ e ≥ E, ∀ n : ℕ,
      (algebraMap A B t) ^ n * fiberDistinguishedWitness t *
        fiberLargeGenerator t 0 ^ (2 * p ^ e) ∈ frobeniusPower p e (fiberIdeal t) →
      2 * (p ^ e) ^ 3 ≤ 27 * (n + 4 * p ^ e) ^ 2 :=
  @lower_rate_comap B R inferInstance inferInstance p inferInstance inferInstance
    (fiberLargeGenerator t 0) (fiberDistinguishedWitness t) (algebraMap A B t) (fiberIdeal t)
    (algebraMap B R) (vertex_denominator_rate p)

end FRegularity.PaperPrecision
