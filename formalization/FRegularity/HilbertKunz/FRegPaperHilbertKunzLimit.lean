module

public import FRegularity.HilbertKunz.FRegPaperPolstraTucker
public import FRegularity.HilbertKunz.FRegPaperHilbertKunzRecurrence

/-!
# Hilbert--Kunz limits and the exact Polstra--Tucker obstruction

A four-dimensional colength recurrence with one fixed error constant
suffices for convergence. We prove this directly by taking a supremum
of eventual lower bounds, not by assuming any limit exists.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open Filter IsLocalRing
open scoped Topology

private theorem normalize {x y A B C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : y * (x * A) ≤ y * B + x * (C * y^4)) :
    A / y^4 - C / y ≤ B / (x*y^4) := by
  have h4 := pow_pos hy 4
  rw [le_div_iff₀ (mul_pos hx h4), mul_comm x, ← mul_assoc, sub_mul,
    div_mul_cancel₀ _ h4.ne', mul_comm _ x, mul_sub, sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ hy
  rw [mul_add, mul_left_comm y x (C/y*y^4), ← mul_assoc y (C/y), mul_div_cancel₀ _ hy.ne']
  exact h

/-- The integer inequality compares all pairs of exponents and the
additive normalized error is D/p^e independent of n. -/
theorem limit_of_recurrence {p : ℕ} [Fact p.Prime] (H : ℕ → ℕ)
    (hr : ∃ D : ℕ, ∀ e : ℕ, H e ≤ D * (p^e)^4 ∧
      ∀ n : ℕ, p^e * ((p^n)^4 * H e) ≤ p^e * H (n+e) + (p^n)^4 * (D * (p^e)^4)) :
    ∃ L : ℝ, Tendsto (fun e => (H e : ℝ) / ((p : ℝ)^e)^4) atTop (𝓝 L) := by
  obtain ⟨D,hD⟩ := hr
  have hp : p.Prime := Fact.out
  have hq (e : ℕ) : 0 < (p : ℝ)^e := pow_pos (Nat.cast_pos.mpr hp.pos) e
  let b (e : ℕ) := (H e : ℝ) / ((p : ℝ)^e)^4
  let c (e : ℕ) := b e - (D : ℝ) / (p : ℝ)^e
  have hbounded : BddAbove (Set.range c) := by
    refine ⟨(D : ℝ), ?_⟩
    rintro _ ⟨e,rfl⟩
    refine le_trans (sub_le_self (b e) (div_nonneg (Nat.cast_nonneg D) (hq e).le)) ?_
    exact (div_le_iff₀ (pow_pos (hq e) 4)).mpr (by exact_mod_cast (hD e).1)
  have hlower (e n : ℕ) : c e ≤ b (n+e) := by
    dsimp only [c, b]
    rw [pow_add, mul_pow]
    apply normalize (pow_pos (hq n) 4) (hq e)
    exact_mod_cast (hD e).2 n
  let L := sSup (Set.range c)
  refine ⟨L, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨_,⟨e,rfl⟩,he⟩ := exists_lt_of_lt_csSup (Set.range_nonempty c) hx
    filter_upwards [eventually_ge_atTop e] with j hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact he.trans_le (hlower e n)
  · intro x hx
    have hqNat : Tendsto (fun e : ℕ => p^e) atTop atTop := by
      refine tendsto_atTop_mono (f := id) (fun e => ?_) tendsto_id
      exact (Nat.lt_two_pow_self (n := e)).le.trans (Nat.pow_le_pow_left hp.two_le e)
    have hcast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hq' : Tendsto (fun e : ℕ => (p : ℝ)^e) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_pow] using (hcast.comp hqNat)
    have hsmall := hq'.const_div_atTop (D : ℝ)
    filter_upwards [hsmall.eventually (gt_mem_nhds (sub_pos.mpr hx))] with e he
    have hc : b e - (D : ℝ)/(p : ℝ)^e ≤ L := le_csSup hbounded (Set.mem_range_self e)
    exact lt_of_le_of_lt (sub_le_iff_le_add.mp hc) (lt_sub_iff_add_lt'.mp he)

/-- The dimension-four Hilbert--Kunz multiplicity. Every use for a
finite-colength ideal below is backed by a genuine real limit. -/
def hkMultiplicity (p : ℕ) {R : Type*} [CommRing R] [ExpChar R p] (U : Ideal R) : ℝ :=
  limUnder atTop (hkSequence ℝ p U)

/-- The dimension-four signature normalization for a perfect residue field. -/
def signatureFour (p : ℕ) (R : Type*) [CommRing R] [ExpChar R p] : ℝ :=
  limUnder atTop (fun e => (splittingNumber p e R : ℝ) / ((p : ℝ)^e)^4)

section Actual

variable (p : ℕ) [Fact p.Prime]
local instance : IsNoetherianRing (InterpolationClosedRing p) :=
  isNoetherianRing_interpolationVertexRing p

variable {U V : Ideal (InterpolationVertexCompletion p)}

/-- Every ideal containing a power of the maximal ideal has a
convergent sequence of normalized Frobenius colengths. -/
theorem completedVertex_hk_limit (hU : maximalIdeal (InterpolationVertexCompletion p) ≤ U.radical) :
    Tendsto (hkSequence ℝ p U) atTop (𝓝 (hkMultiplicity p U)) :=
  tendsto_nhds_limUnder (limit_of_recurrence (p := p)
    (fun e => (frobeniusColength p U e).toNat) (completedVertex_recurrence p hU))

theorem completedVertex_signatureFour : signatureFour p (InterpolationVertexCompletion p) = 0 :=
  (completedVertex_real_signature p).limUnder_eq

/-- Strict positivity of the difference for every pair, with neither
limit assumed. -/
theorem completedVertex_hk_gap (hU : maximalIdeal (InterpolationVertexCompletion p) ≤ U.radical) (hUV : U < V) :
    0 < hkMultiplicity p U - hkMultiplicity p V :=
  completedVertex_PT72_of_limits p ℝ hU hUV (completedVertex_hk_limit p hU)
    (completedVertex_hk_limit p (hU.trans (Ideal.radical_mono hUV.le)))

theorem completedVertex_PT72 (hU : maximalIdeal (InterpolationVertexCompletion p) ≤ U.radical) (hUV : U < V) :
    signatureFour p (InterpolationVertexCompletion p) < hkMultiplicity p U - hkMultiplicity p V := by
  rw [completedVertex_signatureFour]
  exact completedVertex_hk_gap p hU hUV

/-- Both equalities fail, even allowing V to be the whole ring, and
even if the finite-exponent identity is asked only for all e > 0. -/
theorem completedVertex_no_PT_pair :
    ¬ ∃ U V : Ideal (InterpolationVertexCompletion p), maximalIdeal (InterpolationVertexCompletion p) ≤ U.radical ∧ U < V ∧
      (signatureFour p (InterpolationVertexCompletion p) = hkMultiplicity p U - hkMultiplicity p V ∨
       ∀ e : ℕ, 0 < e → (splittingNumber p e (InterpolationVertexCompletion p) : ℝ) =
        (((frobeniusColength p U e).toNat : ℝ) - (frobeniusColength p V e).toNat) /
        (relativeLength U V).toNat) := by
  rintro ⟨U,V,hU,hUV,h⟩
  rcases h with h | h
  · exact (completedVertex_PT72 p hU hUV).ne h
  · obtain ⟨e,he,hpos⟩ :=
      ((completedVertex_real_PT73 p hU hUV).and (eventually_gt_atTop 0)).exists
    exact he.ne (h e hpos)

end Actual
end FRegularity.PaperFree
