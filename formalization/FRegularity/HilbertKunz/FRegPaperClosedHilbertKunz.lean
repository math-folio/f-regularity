module

public import FRegularity.HilbertKunz.FRegPaperHilbertKunzLimit

/-!
# Hilbert–Kunz limits and strict relative gaps at the actual vertex R

The limits and strict positivity here concern R itself, not only its
completion. They are deduced directly from the checked Frobenius frames
and weak regularity. This module does not assert the infimum of the
relative gaps; that requires a sequence of pairs or an additional theorem.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FRegularity.PaperFree

open Filter IsLocalRing
open scoped Topology

section Generic

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
variable {p : ℕ} [Fact p.Prime] [ExpChar R p]
variable {U V : Ideal R}

private theorem hkLimitOfFrames (hr : PrimeResidue R)
    (hF : ∃ d : R, d ≠ 0 ∧ ∀ e : ℕ, Frame p e ((p^e)^4) d)
    (hs : ∃ s : Finset R, ParametersFour s)
    (hU : maximalIdeal R ≤ U.radical) :
    Tendsto (hkSequence ℝ p U) atTop (𝓝 (hkMultiplicity p U)) :=
  tendsto_nhds_limUnder (limit_of_recurrence (p := p)
    (fun e ↦ (frobeniusColength p U e).toNat) (framed_recurrence hr hF hs hU))

omit [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] in
private theorem hkPositiveOfGrowth {m : ℕ}
    (hm : ∀ n : ℕ, (p^n)^4 + (frobeniusColength p V (n+m)).toNat ≤
      (frobeniusColength p U (n+m)).toNat)
    (hU : Tendsto (hkSequence ℝ p U) atTop (𝓝 (hkMultiplicity p U)))
    (hV : Tendsto (hkSequence ℝ p V) atTop (𝓝 (hkMultiplicity p V))) :
    0 < hkMultiplicity p U - hkMultiplicity p V := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hBound : ∀ᶠ e in atTop, (1 : ℝ) / ((p : ℝ)^m)^4 ≤
      hkSequence ℝ p U e - hkSequence ℝ p V e :=
    eventually_atTop.2 ⟨m, tail_lower_bound ℝ
      (u := fun e ↦ (frobeniusColength p U e).toNat)
      (v := fun e ↦ (frobeniusColength p V e).toNat) hm⟩
  exact lt_of_lt_of_le (div_pos one_pos (pow_pos (pow_pos hp _) _))
    (ge_of_tendsto (hU.sub hV) hBound)

/-- The concrete verification is separated from the normalized limit algebra.
The fields refer to the actual normalized colengths and finite quotient lengths. -/
structure HKData (R : Type*) [CommRing R] [IsLocalRing R] (p : ℕ) [ExpChar R p] : Prop where
  limit (U : Ideal R) :
    maximalIdeal R ≤ U.radical →
      Tendsto (hkSequence ℝ p U) atTop (𝓝 (hkMultiplicity p U))
  finitePair (U V : Ideal R) :
    maximalIdeal R ≤ U.radical → U < V →
      (relativeLength U V ≠ ⊤ ∧ 0 < (relativeLength U V).toNat) ∧
        ∀ e : ℕ, frobeniusColength p U e ≠ ⊤ ∧ frobeniusColength p V e ≠ ⊤
  pairGrowth (U V : Ideal R) :
    maximalIdeal R ≤ U.radical → U < V →
      ∃ m : ℕ, ∀ n : ℕ, (p^n)^4 + (frobeniusColength p V (n+m)).toNat ≤
        (frobeniusColength p U (n+m)).toNat
  gap (U V : Ideal R) :
    maximalIdeal R ≤ U.radical → U < V → 0 < hkMultiplicity p U - hkMultiplicity p V
  relativeGap (U V : Ideal R) :
    maximalIdeal R ≤ U.radical → U < V →
      0 < (hkMultiplicity p U - hkMultiplicity p V) / (relativeLength U V).toNat
  strictSignature (U V : Ideal R) :
    maximalIdeal R ≤ U.radical → U < V → signatureFour p R = 0 →
      signatureFour p R < (hkMultiplicity p U - hkMultiplicity p V) / (relativeLength U V).toNat

private theorem hkDataOfFrames (hr : PrimeResidue R) (hw : WeaklyFRegular p R)
    (hF : ∃ d : R, d ≠ 0 ∧ ∀ e : ℕ, Frame p e ((p^e)^4) d)
    (hd : ringKrullDim R = 4) : HKData R p := by
  have hlim (I : Ideal R) (hI : maximalIdeal R ≤ I.radical) :
      Tendsto (hkSequence ℝ p I) atTop (𝓝 (hkMultiplicity p I)) :=
    hkLimitOfFrames hr hF (parameters_of_dimension hd) hI
  have hfin (I J : Ideal R) (hI : maximalIdeal R ≤ I.radical) (hIJ : I < J) :
      (relativeLength I J ≠ ⊤ ∧ 0 < (relativeLength I J).toNat) ∧
        ∀ e : ℕ, frobeniusColength p I e ≠ ⊤ ∧ frobeniusColength p J e ≠ ⊤ := by
    have hfl := hr.finite_colength (p := p) hI
    exact ⟨⟨relativeLength_finite hfl hIJ.le, relativeLength_toNat_pos hfl hIJ⟩,
      fun e ↦ ⟨hr.frobeniusColength_finite hI e,
        hr.frobeniusColength_finite (hI.trans (Ideal.radical_mono hIJ.le)) e⟩⟩
  have hgrow (I J : Ideal R) (hI : maximalIdeal R ≤ I.radical) (hIJ : I < J) :
      ∃ m : ℕ, ∀ n : ℕ, (p^n)^4 + (frobeniusColength p J (n+m)).toNat ≤
        (frobeniusColength p I (n+m)).toNat :=
    frame_growth_nat hr hw hF hI hIJ
  have hgap (I J : Ideal R) (hI : maximalIdeal R ≤ I.radical) (hIJ : I < J) :
      0 < hkMultiplicity p I - hkMultiplicity p J := by
    obtain ⟨m,hm⟩ := hgrow I J hI hIJ
    exact hkPositiveOfGrowth hm (hlim I hI) (hlim J (hI.trans (Ideal.radical_mono hIJ.le)))
  have hratio (I J : Ideal R) (hI : maximalIdeal R ≤ I.radical) (hIJ : I < J) :
      0 < (hkMultiplicity p I - hkMultiplicity p J) / (relativeLength I J).toNat :=
    div_pos (hgap I J hI hIJ) (Nat.cast_pos.mpr (hfin I J hI hIJ).1.2)
  refine ⟨hlim,hfin,hgrow,hgap,hratio,?_⟩
  intro I J hI hIJ hz
  rw [hz]
  exact hratio I J hI hIJ

end Generic

variable (p : ℕ) [Fact p.Prime]

local instance : IsNoetherianRing (InterpolationClosedRing p) :=
  isNoetherianRing_interpolationVertexRing p

variable {U V : Ideal (InterpolationClosedRing p)}

/-- One fixed nonzero coefficient gives q^4 dual Frobenius pairs on R. -/
theorem closedVertex_frames_exact :
    ∃ d : InterpolationClosedRing p, d ≠ 0 ∧
      ∀ e : ℕ, Frame p e ((p^e)^4) d := by
  obtain ⟨d,hd,hF⟩ := closedVertex_one_frame p
  refine ⟨d^2,pow_ne_zero _ hd,fun e ↦ ?_⟩
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact hF.iterate (Fact.out : p.Prime).two_le e

/-- Generic estimates applied to the actual, explicitly constructed ring. -/
theorem closedVertex_hk_data : HKData (InterpolationClosedRing p) p :=
  @hkDataOfFrames (InterpolationClosedRing p) inferInstance inferInstance
    (isNoetherianRing_interpolationVertexRing p) inferInstance p inferInstance inferInstance
    (closedVertex_prime_residue p) (interpolationClosedRing_weaklyFRegular p)
    (closedVertex_frames_exact p) (PaperSplinter.closed_dimension p)

/-- Every term normalized in the paper is genuinely a finite colength,
and the denominator for a proper pair is a positive finite length. -/
theorem closedVertex_hk_pair_finite
    (hU : maximalIdeal (InterpolationClosedRing p) ≤ U.radical) (hUV : U < V) :
    (relativeLength (R := InterpolationClosedRing p) U V ≠ ⊤ ∧ 0 < (relativeLength (R := InterpolationClosedRing p) U V).toNat) ∧
    ∀ e : ℕ, frobeniusColength (R := InterpolationClosedRing p) p U e ≠ ⊤ ∧ frobeniusColength (R := InterpolationClosedRing p) p V e ≠ ⊤ :=
  (closedVertex_hk_data p).finitePair U V hU hUV

/-- An actual real Hilbert–Kunz limit for each finite-colength ideal of R. -/
theorem closedVertex_hk_limit (hU : maximalIdeal (InterpolationClosedRing p) ≤ U.radical) :
    Tendsto (hkSequence (R := InterpolationClosedRing p) ℝ p U) atTop (𝓝 (hkMultiplicity p (R := InterpolationClosedRing p) U)) :=
  (closedVertex_hk_data p).limit U hU

/-- Eventual unnormalized gap for any fixed proper inclusion in R. -/
theorem closedVertex_hk_pair_growth
    (hU : maximalIdeal (InterpolationClosedRing p) ≤ U.radical) (hUV : U < V) :
    ∃ m : ℕ, ∀ n : ℕ, (p^n)^4 + (frobeniusColength (R := InterpolationClosedRing p) p V (n+m)).toNat ≤
      (frobeniusColength (R := InterpolationClosedRing p) p U (n+m)).toNat :=
  (closedVertex_hk_data p).pairGrowth U V hU hUV

/-- Every fixed proper finite-colength pair has a strictly positive
Hilbert–Kunz difference on the original local ring. -/
theorem closedVertex_hk_gap
    (hU : maximalIdeal (InterpolationClosedRing p) ≤ U.radical) (hUV : U < V) :
    0 < hkMultiplicity p (R := InterpolationClosedRing p) U - hkMultiplicity p (R := InterpolationClosedRing p) V :=
  (closedVertex_hk_data p).gap U V hU hUV

/-- The literal normalized relative difference is positive. -/
theorem closedVertex_hk_relative_gap
    (hU : maximalIdeal (InterpolationClosedRing p) ≤ U.radical) (hUV : U < V) :
    0 < (hkMultiplicity p (R := InterpolationClosedRing p) U - hkMultiplicity p (R := InterpolationClosedRing p) V) / (relativeLength (R := InterpolationClosedRing p) U V).toNat :=
  (closedVertex_hk_data p).relativeGap U V hU hUV

/-- The actual dimension-four signature of R is zero. -/
theorem closedVertex_signatureFour : signatureFour p (InterpolationClosedRing p) = 0 :=
  (closedVertex_real_signature p).limUnder_eq

/-- No single proper finite-colength pair attains the signature of R. -/
theorem closedVertex_hk_relative_gap_strictly_above_signature
    (hU : maximalIdeal (InterpolationClosedRing p) ≤ U.radical) (hUV : U < V) :
    signatureFour p (InterpolationClosedRing p) <
      (hkMultiplicity p (R := InterpolationClosedRing p) U - hkMultiplicity p (R := InterpolationClosedRing p) V) / (relativeLength (R := InterpolationClosedRing p) U V).toNat :=
  (closedVertex_hk_data p).strictSignature U V hU hUV (closedVertex_signatureFour p)

end FRegularity.PaperFree

#print axioms FRegularity.PaperFree.closedVertex_hk_limit
#print axioms FRegularity.PaperFree.closedVertex_hk_gap
#print axioms FRegularity.PaperFree.closedVertex_hk_relative_gap
#print axioms FRegularity.PaperFree.closedVertex_hk_relative_gap_strictly_above_signature
