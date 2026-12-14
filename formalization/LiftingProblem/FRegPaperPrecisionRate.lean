module

public import LiftingProblem.FRegPaperVertexRate

/-!
# Sharp denominator and completed H⁰ lower bounds

Source: [prop:denominator](../../papers/f-regularity/f-regularity.tex)
and [thm:lc](../../papers/f-regularity/sec-completion.tex).
We prove the stronger non-asymptotic version with an explicit error 4q.
The squared expression 2q³ ≤ 27(n+4q)² says n ≥ √(2/27) q^(3/2) − 4q.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 100000

namespace FRegularity.PaperPrecision

open PaperCompletion

private theorem generic_superlinear {p : ℕ} [Fact p.Prime] {f : ℕ → ℕ}
    (hl : ∃ C E : ℕ, ∀ e ≥ E, 2 * (p ^ e) ^ 3 ≤ 27 * (f e + C * p ^ e) ^ 2) (b : ℕ) :
    ∃ E : ℕ, ∀ e ≥ E, b * p ^ e < f e := by
  obtain ⟨C, E, h⟩ := hl
  refine ⟨max E (27 * (b + C) ^ 2), fun e he => ?_⟩
  have hq : e < p ^ e := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hs : 27 * (b + C) ^ 2 < p ^ e :=
    lt_of_le_of_lt ((le_max_right _ _).trans he) hq
  by_contra! hle
  have hsum : f e + C * p ^ e ≤ (b + C) * p ^ e := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right hle _
  have hh : 2 * p ^ e * (p ^ e) ^ 2 ≤ 27 * (b + C) ^ 2 * (p ^ e) ^ 2 := by
    calc
      _ = 2 * (p ^ e) ^ 3 := by ring
      _ ≤ _ := h e ((le_max_left _ _).trans he)
      _ ≤ 27 * ((b + C) * p ^ e) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 2)
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right hh (pow_pos (pow_pos (Fact.out : p.Prime).pos e) 2)
  omega

section Generic

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {p : ℕ} [ExpChar R p]
    {I : Ideal R} {t δ w : R}

/-- Extension to the completed H⁰ bound is lossless. -/
private theorem index_of_denominators
    (ht : t ∈ IsLocalRing.maximalIdeal R)
    (hr : IsLocalRing.maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hc : ∀ e : ℕ, ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I)
    (hl : ∃ E : ℕ, ∀ e ≥ E, ∀ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I →
      2 * (p ^ e) ^ 3 ≤ 27 * (n + 4 * p ^ e) ^ 2) :
    ∃ E : ℕ, ∀ e ≥ E, 2 * (p ^ e) ^ 3 ≤ 27 * (hatIndex p e I + 4 * p ^ e) ^ 2 := by
  obtain ⟨E, hE⟩ := hl
  exact ⟨E, fun e he => hE e he _ (hatIndex_clears ht hr (hc e))⟩

end Generic

variable (p : ℕ) [Fact p.Prime]
local notation "R" => InterpolationClosedRing p
local notation "t" => interpolationCoefficientParameter p
attribute [local instance] isNoetherianRing_interpolationVertexRing

/-- The lower bound on the least exponent killing H⁰ of the actual
completed quotient by the Frobenius powers of the original section ideal. -/
theorem vertex_hatIndex_rate :
    ∃ E : ℕ, ∀ e ≥ E, 2 * (p ^ e) ^ 3 ≤
      27 * (hatIndex («R» := R) p e (interpolationVertexFiberIdeal t) + 4 * p ^ e) ^ 2 :=
  @index_of_denominators R inferInstance (isNoetherianRing_interpolationVertexRing p)
    inferInstance p inferInstance (interpolationVertexFiberIdeal t) (interpolationVertexParameter t)
    (interpolationVertexWitness t) (interpolationVertexLargeGenerator t ^ 2)
    (interpolationVertexParameter_mem_maximalIdeal (interpolationCoefficientParameter_mem_maximalIdeal p))
    (closed_parameter_radical p) (interpolationClosedRing_pow_mul_mem_frobeniusPower p)
    (vertex_denominator_rate p)

/-- No linear bound works even eventually. -/
theorem vertex_hatIndex_superlinear (b : ℕ) :
    ∃ E : ℕ, ∀ e ≥ E,
      b * p ^ e < hatIndex («R» := R) p e (interpolationVertexFiberIdeal t) :=
  generic_superlinear (p := p)
    (f := fun e => hatIndex («R» := R) p e (interpolationVertexFiberIdeal t))
    ⟨4, vertex_hatIndex_rate p⟩ b

end FRegularity.PaperPrecision
