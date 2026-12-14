module

public import FRegularity.HilbertKunz.FRegPaperHilbertKunzGrowth
public import FRegularity.Completion.FRegPaperCompletedSignature
public import FRegularity.Completion.FRegPaperCompletedFrames

/-!
# Relative lengths and the two Polstra--Tucker obstructions at the completed vertex

We prove the exact finite-exponent inequality eventually, and a uniform
normalized positive lower bound with no appeal to existence of the individual
limits. We also record the immediate strict inequality for any two such limits.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open IsLocalRing

variable {R : Type*} [CommRing R]

/-- For U ≤ V, the denominator ℓ(V/U). -/
def relativeLength (U V : Ideal R) : ℕ∞ :=
  Module.length R (↥V ⧸ Submodule.comap V.subtype U)

theorem relativeLength_pos {U V : Ideal R} (hUV : U < V) :
    0 < relativeLength U V := by
  obtain ⟨x,hx,hout⟩ := IsConcreteLE.exists_of_lt hUV
  apply Module.length_pos_iff.mpr
  apply Submodule.Quotient.nontrivial_iff.mpr
  intro h
  have hh : (⟨x,hx⟩ : V) ∈ Submodule.comap V.subtype U := h ▸ Submodule.mem_top
  exact hout hh

theorem length_eq_relative_add {U V : Ideal R} (hUV : U ≤ V) :
    Module.length R (R ⧸ U) = relativeLength U V + Module.length R (R ⧸ V) := by
  let π := (Ideal.Quotient.mkₐ R U).toLinearMap.comp V.subtype
  let ρ := (Ideal.Quotient.factorₐ R hUV).toLinearMap
  have hπ : π.ker = Submodule.comap V.subtype U := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hρ : ρ.ker = π.range := by
    ext y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.factor hUV (Ideal.Quotient.mk U a) = 0 ↔ _
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha
      exact ⟨⟨a,ha⟩,rfl⟩
    · rintro ⟨b,hb⟩
      have hb' : Ideal.Quotient.mk V b.val = Ideal.Quotient.mk V a :=
        congrArg (Ideal.Quotient.factor hUV) hb
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        (hb'.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr b.property))
  have hs : Function.Surjective ρ := Ideal.Quotient.factor_surjective hUV
  have h := Module.length_eq_add_of_exact ρ.ker.subtype ρ
    ρ.ker.subtype_injective hs (LinearMap.exact_subtype_ker_map ρ)
  have hlen := π.quotKerEquivRange.length_eq
  rw [hπ] at hlen
  rw [hρ, ← hlen] at h
  exact h

theorem relativeLength_finite {U V : Ideal R} (hU : Module.length R (R ⧸ U) ≠ ⊤)
    (hUV : U ≤ V) : relativeLength U V ≠ ⊤ := by
  rw [length_eq_relative_add hUV] at hU
  exact fun h => hU (by rw [h, top_add])

/-- A proper inclusion from a finite-colength ideal gives a positive
integer denominator, not the default value of toNat on infinity. -/
theorem relativeLength_toNat_pos {U V : Ideal R} (hU : Module.length R (R ⧸ U) ≠ ⊤)
    (hUV : U < V) : 0 < (relativeLength U V).toNat :=
  ENat.toNat_pos (relativeLength_pos hUV).ne' (relativeLength_finite hU hUV.le)

/-- Dimension-four normalized Hilbert--Kunz terms. The total definition
is used only with the separate finite-colength certificates below. -/
def hkSequence (K : Type*) [Field K] (p : ℕ) [ExpChar R p] (U : Ideal R)
    (e : ℕ) : K := ((frobeniusColength p U e).toNat : K) / ((p : K)^e)^4

section Actual

open Filter
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
local instance : IsNoetherianRing (InterpolationClosedRing p) :=
  isNoetherianRing_interpolationVertexRing p

variable {U V : Ideal (InterpolationVertexCompletion p)}

/-- The denominator and every numerator term are finite. -/
theorem completedVertex_PT_finite (hU : maximalIdeal _ ≤ U.radical) (hUV : U < V) :
    (relativeLength U V ≠ ⊤ ∧ 0 < (relativeLength U V).toNat) ∧
    ∀ e : ℕ, frobeniusColength p U e ≠ ⊤ ∧ frobeniusColength p V e ≠ ⊤ := by
  have hr := completedVertex_prime_residue p
  have hfin := hr.finite_colength (p := p) hU
  exact ⟨⟨relativeLength_finite hfin hUV.le, relativeLength_toNat_pos hfin hUV⟩,
    fun e => ⟨hr.frobeniusColength_finite hU e,
      hr.frobeniusColength_finite (hU.trans (Ideal.radical_mono hUV.le)) e⟩⟩

theorem completedVertex_pair_growth (hU : maximalIdeal _ ≤ U.radical) (hUV : U < V) :
    ∃ m : ℕ, ∀ n : ℕ, (p ^ n) ^ 4 + (frobeniusColength p V (n+m)).toNat ≤
      (frobeniusColength p U (n+m)).toNat :=
  frame_growth_nat (completedVertex_prime_residue p)
    (completedVertex_weaklyFRegular p) (completedVertex_frames p) hU hUV

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Question 7.3: for every fixed pair the requested equality actually
fails strictly at all sufficiently large exponents. -/
theorem completedVertex_PT73 (hU : maximalIdeal _ ≤ U.radical) (hUV : U < V) :
    ∀ᶠ e in atTop, (splittingNumber p e (InterpolationVertexCompletion p) : K) <
      (((frobeniusColength p U e).toNat : K) - (frobeniusColength p V e).toNat) /
        (relativeLength U V).toNat := by
  obtain ⟨m,hm⟩ := completedVertex_pair_growth p hU hUV
  exact rank_eventually_lt_ratio K
    (u := fun e => (frobeniusColength p U e).toNat)
    (v := fun e => (frobeniusColength p V e).toNat)
    (fun e he => completedVertex_splittingNumber p e he) hm
    (completedVertex_PT_finite p hU hUV).1.2

/-- A uniform strict lower bound. This does not postulate existence
of either limit. -/
theorem completedVertex_PT72_lower (hU : maximalIdeal _ ≤ U.radical) (hUV : U < V) :
    ∃ c : K, 0 < c ∧ ∀ᶠ e in atTop, c ≤ hkSequence K p U e - hkSequence K p V e := by
  obtain ⟨m,hm⟩ := completedVertex_pair_growth p hU hUV
  have hp : (0 : K) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact ⟨(1 : K) / ((p : K)^m)^4, div_pos one_pos (pow_pos (pow_pos hp _) _),
    eventually_atTop.2 ⟨m, tail_lower_bound K
      (u := fun e => (frobeniusColength p U e).toNat)
      (v := fun e => (frobeniusColength p V e).toNat) hm⟩⟩

variable [TopologicalSpace K] [OrderTopology K] [IsTopologicalAddGroup K]

theorem completedVertex_PT72_of_limits (hU : maximalIdeal _ ≤ U.radical) (hUV : U < V)
    {u v : K} (hu : Tendsto (hkSequence K p U) atTop (𝓝 u))
    (hv : Tendsto (hkSequence K p V) atTop (𝓝 v)) : 0 < u - v := by
  obtain ⟨c,hc,hb⟩ := completedVertex_PT72_lower p K hU hUV
  exact lt_of_lt_of_le hc (ge_of_tendsto (hu.sub hv) hb)

/-- Literal real-valued comparison, without clearing the denominator. -/
theorem completedVertex_real_PT73 (hU : maximalIdeal _ ≤ U.radical) (hUV : U < V) :
    ∀ᶠ e in atTop, (splittingNumber p e (InterpolationVertexCompletion p) : ℝ) <
      (((frobeniusColength p U e).toNat : ℝ) - (frobeniusColength p V e).toNat) /
        (relativeLength U V).toNat :=
  completedVertex_PT73 p ℝ hU hUV

end Actual
end FRegularity.PaperFree
