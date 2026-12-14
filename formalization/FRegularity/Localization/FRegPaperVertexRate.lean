module

public import FRegularity.Localization.FRegPaperSection
public import FRegularity.Localization.FRegPaperCutBounds

/-!
# Sharp denominator lower bounds at the vertex

Source: [prop:denominator](../../../english/generic.tex#L249)
(with applications to §10).
We prove the stronger non-asymptotic version with an explicit error 4q.
The squared expression 2q³ ≤ 27(n+4q)² says n ≥ √(2/27) q^(3/2) − 4q.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 80000

namespace FRegularity.PaperPrecision

open PaperCompletion

private theorem precise_denominator {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]
    {e n H ell : ℕ} {I : Ideal R} {t δ w : R}
    (hsep : ∀ h : ℕ, t ^ h * w ∉ I ⊔ (Ideal.span {t}) ^ (h + 1))
    (hH : MaximalCut ell (p ^ e) H)
    (hnorm : ∀ j < p ^ e, ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^
        (interpolationCutoff H / p ^ e)), IsFrobeniusInverseLinear p e φ ∧ φ (t ^ j * δ) = 1)
    (hn : t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I) :
    interpolationCutoff H / p ^ e * p ^ e ≤ n ∧ interpolationCutoff H < n + p ^ e ∧
    2 * (p ^ e) ^ 3 ≤ 27 * ell ^ 3 * (n + 4 * p ^ e) ^ 2 := by
  let q := p ^ e
  let M := interpolationCutoff H / q
  have hsep' (h : ℕ) (hi : t ^ h * w ∈ I ⊔ (Ideal.span {t}) ^ M) : M ≤ h + 0 := by
    rw [Nat.add_zero]
    by_contra! hlt
    apply hsep h
    exact (sup_le_sup (le_refl I) (Ideal.pow_le_pow_right hlt)) hi
  have hle : M * q ≤ n := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      denominator_bound_of_normalization (B := 0) hsep' hnorm hn
  have hu : interpolationCutoff H < q * (M + 1) := Nat.lt_mul_div_succ _ hH.q_pos
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q M] at hu
  have hsq : interpolationCutoff H < n + q := hu.trans_le (Nat.add_le_add_right hle _)
  refine ⟨hle, hsq, hH.cutoff_bounds.2.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show interpolationCutoff H + 3 * q ≤ n + 4 * q by omega) _)

/-- Exact floor and additive-error lower bounds, for any feasible maximal H,
with any multiplier power ℓ. No unspecified linear loss remains. -/
theorem vertex_fixed_denominator {p : ℕ} [Fact p.Prime] {e n H ell : ℕ}
    (hH : MaximalCut ell (p ^ e) H) :
    let t := interpolationCoefficientParameter p
    interpolationVertexParameter t ^ n * interpolationVertexWitness t ^ ell *
      (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) ∈
        frobeniusPower p e (interpolationVertexFiberIdeal t) →
    interpolationCutoff H / p ^ e * p ^ e ≤ n ∧ interpolationCutoff H < n + p ^ e ∧
    2 * (p ^ e) ^ 3 ≤ 27 * ell ^ 3 * (n + 4 * p ^ e) ^ 2 := by
  intro t hn
  refine precise_denominator (R := InterpolationClosedRing p) (p := p)
    (I := interpolationVertexFiberIdeal t) (t := interpolationVertexParameter t)
    (δ := interpolationVertexWitness t ^ ell) (w := interpolationVertexLargeGenerator t ^ 2)
    (closed_separation_exact p) hH ?_ hn
  exact fun _ hj => vertex_approximation_of_cut hH (Nat.div_mul_le_self _ _) hj

/-- With the paper's multiplier (ℓ=1), the additive error is at most 4q. -/
theorem vertex_denominator_rate (p : ℕ) [Fact p.Prime] :
    let t := interpolationCoefficientParameter p
    ∃ E : ℕ, ∀ e ≥ E, ∀ n : ℕ,
      interpolationVertexParameter t ^ n * interpolationVertexWitness t *
          (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) ∈
        frobeniusPower p e (interpolationVertexFiberIdeal t) →
      2 * (p ^ e) ^ 3 ≤ 27 * (n + 4 * p ^ e) ^ 2 := by
  obtain ⟨E, hE⟩ := exists_maximal_cut (ell := 1) (by decide) 1
  refine ⟨E, fun e he n hn => ?_⟩
  obtain ⟨H, hH, _⟩ := hE (p ^ e) (he.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
  have h := vertex_fixed_denominator (p := p) (e := e) (n := n) hH
  simp only [one_pow, mul_one, pow_one] at h
  exact (h hn).2.2

end FRegularity.PaperPrecision
