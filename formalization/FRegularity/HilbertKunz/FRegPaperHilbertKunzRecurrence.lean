module

public import FRegularity.HilbertKunz.FRegPaperFrameEstimate
public import FRegularity.HilbertKunz.FRegPaperHilbertKunzBounds
public import FRegularity.Completion.FRegPaperCompletedFrames
public import FRegularity.Affine.FRegPaperAffineDimension
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# A uniform all-exponent comparison for Hilbert--Kunz colengths

We choose a four-generator parameter ideal downstairs by Krull height,
then extend it to the completion. The fixed multiplier in the dual frames
permits an error term independent of the second Frobenius exponent.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem parameters_of_dimension (hd : ringKrullDim R = 4) :
    ∃ s : Finset R, ParametersFour s := by
  obtain ⟨s,hm,hc⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  refine ⟨s,?_,hm.le,?_⟩
  · have h : ((s.card : ℕ∞) : WithBot ℕ∞) = 4 := by
      rw [hc, maximalIdeal_height_eq_ringKrullDim, hd]
    apply (Nat.cast_le (α := ℕ∞)).mp
    apply WithBot.coe_le_coe.mp
    rw [h]
    norm_num
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro J ⟨hJ,hp⟩
    exact hm.2 ⟨hp,hJ⟩ (le_maximalIdeal hp.ne_top)

theorem parameters_for_completion (hd : ringKrullDim R = 4) :
    ∃ s : Finset (LocalCompletion R), ParametersFour s := by
  classical
  obtain ⟨s,hc,hm,hr⟩ := parameters_of_dimension hd
  let f := algebraMap R (LocalCompletion R)
  refine ⟨s.image f, (Finset.card_image_le.trans hc), ?_⟩
  have heq : maximalIdeal (LocalCompletion R) = Ideal.map f (maximalIdeal R) :=
    AdicCompletion.maximalIdeal_eq_map
  rw [Finset.coe_image, ← Ideal.map_span, heq]
  exact ⟨Ideal.map_mono hm, (Ideal.map_mono hr).trans (Ideal.map_radical_le f)⟩

variable {p : ℕ} [Fact p.Prime] [ExpChar R p]

theorem framed_recurrence [IsDomain R] (hr : PrimeResidue R)
    (hF : ∃ d : R, d ≠ 0 ∧ ∀ e : ℕ, Frame p e ((p ^ e) ^ 4) d)
    (hs : ∃ s : Finset R, ParametersFour s)
    {U : Ideal R} (hU : maximalIdeal R ≤ U.radical) :
    ∃ D : ℕ, ∀ e : ℕ, (frobeniusColength p U e).toNat ≤ D * (p^e)^4 ∧
      ∀ n : ℕ, p^e * ((p^n)^4 * (frobeniusColength p U e).toNat) ≤
        p^e * (frobeniusColength p U (n+e)).toNat + (p^n)^4 * (D * (p^e)^4) := by
  obtain ⟨d,hd,hF⟩ := hF
  obtain ⟨s,hs⟩ := hs
  obtain ⟨D,hD⟩ := hs.bound (p := p) hr hd hU
  have hfin := hr.frobeniusColength_finite (p := p) hU
  refine ⟨D,fun e => ⟨?_,fun n => ?_⟩⟩
  · apply (Nat.cast_le (α := ℕ∞)).mp
    rw [ENat.natCast_toNat (hfin e)]
    exact (hD e).1
  · have hstep : (↑((p^n)^4) : ℕ∞) * frobeniusColength p U e ≤
        frobeniusColength p U (n+e) +
        ↑((p^n)^4) * colength (frobeniusPower p e U ⊔ Ideal.span {d}) := by
      have heq : frobeniusPower p n (frobeniusPower p e U) = frobeniusPower p (n+e) U := by
        simp only [frobeniusPower, Ideal.map_map, ← iterateFrobenius_add]
      have h := (hF n).step hr (frobeniusPower p e U)
      rw [heq] at h
      exact h
    have hh := mul_le_mul_right hstep (↑(p^e) : ℕ∞)
    rw [mul_add, mul_left_comm (↑(p^e) : ℕ∞) (↑((p^n)^4) : ℕ∞)
      (colength _)] at hh
    apply (Nat.cast_le (α := ℕ∞)).mp
    simp only [Nat.cast_mul, Nat.cast_add, ENat.natCast_toNat (hfin e),
      ENat.natCast_toNat (hfin (n+e))]
    have hd' := (hD e).2
    rw [Nat.cast_mul] at hd'
    exact hh.trans (add_le_add le_rfl (mul_le_mul_right hd' _))

section Actual
variable (p : ℕ) [Fact p.Prime]
local instance : IsNoetherianRing (InterpolationClosedRing p) :=
  isNoetherianRing_interpolationVertexRing p

theorem completedVertex_recurrence {U : Ideal (InterpolationVertexCompletion p)}
    (hU : maximalIdeal _ ≤ U.radical) :
    ∃ D : ℕ, ∀ e : ℕ, (frobeniusColength p U e).toNat ≤ D * (p^e)^4 ∧
      ∀ n : ℕ, p^e * ((p^n)^4 * (frobeniusColength p U e).toNat) ≤
        p^e * (frobeniusColength p U (n+e)).toNat + (p^n)^4 * (D * (p^e)^4) := by
  let := isDomain_interpolationVertexCompletion_of_operators p
  exact framed_recurrence (completedVertex_prime_residue p) (completedVertex_frames p)
    (parameters_for_completion (PaperSplinter.closed_dimension p)) hU

end Actual
end FRegularity.PaperFree
