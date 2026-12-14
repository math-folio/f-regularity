module

public import FRegularity.HilbertKunz.FRegPaperRatioBound

/-!
# The length-one refinement of the Hilbert--Kunz infimum

Source: [the proof of §9, cor:signature](../../../english/sec-tests.tex#L158).
The fixed pairs already have small *unnormalized* differences. Refining
their lower endpoints by x·m gives length one, still with both endpoints
proper, avoiding a general existence theorem for such pairs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open Filter IsLocalRing
open scoped Topology

variable {R : Type*} [CommRing R] [IsLocalRing R]

def refinedLower (U : Ideal R) (x : R) : Ideal R :=
  U ⊔ Ideal.span {x} * maximalIdeal R

def lengthOneRatios (p : ℕ) (R : Type*) [CommRing R] [IsLocalRing R] [ExpChar R p] : Set ℝ :=
  {d | ∃ U V : Ideal R, U.radical = maximalIdeal R ∧ V.radical = maximalIdeal R ∧
    U < V ∧ relativeLength U V = 1 ∧ d = hkRatio p U V}

/-- A cyclic strict pair has a canonical length-one refinement
with the same upper endpoint. -/
theorem refined_cover {U : Ideal R} {x : R} (h : U < U ⊔ Ideal.span {x}) :
    refinedLower U x < U ⊔ Ideal.span {x} ∧
    relativeLength (refinedLower U x) (U ⊔ Ideal.span {x}) = 1 := by
  let L := refinedLower U x
  let V := U ⊔ Ideal.span {x}
  have hL : L < V := by
    refine lt_of_le_not_ge (sup_le le_sup_left ?_) ?_
    · intro y hy
      obtain ⟨r,_,rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r,rfl⟩)
    · intro hle
      have hx : x ∉ U := fun hx => h.not_ge
        (sup_le le_rfl ((Ideal.span_singleton_le_iff_mem U).mpr hx))
      have hxL : x ∈ L := hle (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hxL
      obtain ⟨r,hr,rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
      have hu := isUnit_one_sub_self_of_mem_nonunits r hr
      have heq : x * (1-r) = a := by
        rw [mul_sub, mul_one, sub_eq_iff_eq_add]
        exact he.symm
      apply hx
      exact (U.unit_mul_mem_iff_mem hu).mp (by rw [mul_comm, heq]; exact ha)
  refine ⟨hL, Module.length_eq_one_iff.mpr
    ((covBy_iff_quot_is_simple hL.le).mp ⟨hL, ?_⟩)⟩
  intro K hLK hKV
  obtain ⟨y,hy,hout⟩ := IsConcreteLE.exists_of_lt hLK
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hKV.le hy)
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hu : IsUnit r := notMem_maximalIdeal.mp fun hr => hout
    (Submodule.mem_sup.mpr ⟨a,ha,x*r,Ideal.mem_span_singleton_mul.mpr ⟨r,hr,rfl⟩,rfl⟩)
  have hUK : U ≤ K := le_sup_left.trans hLK.le
  have hxK : x ∈ K := by
    apply (Ideal.unit_mul_mem_iff_mem K hu).mp
    rw [mul_comm]
    exact (K.add_mem_iff_right (hUK ha)).mp hy
  exact hKV.not_ge (sup_le hUK ((Ideal.span_singleton_le_iff_mem K).mpr hxK))

variable {p : ℕ} [ExpChar R p] [Fact p.Prime]

/-- The same small-gap estimate can be restricted to length-one
pairs, without admitting the unit ideal. -/
theorem ExplicitPairs.length_one [IsNoetherianRing R] {I : Ideal R} {t w : R} {a : ℕ → ℕ}
    (h : ExplicitPairs p I t w a) (hR : PrimeResidue R)
    (hl : ∀ U : Ideal R, maximalIdeal R ≤ U.radical →
      Tendsto (hkSequence ℝ p U) atTop (𝓝 (hkMultiplicity p U))) :
    ∃ D : ℕ, ∀ f : ℕ, ∃ d ∈ lengthOneRatios p R, d ≤ (D : ℝ)/(p : ℝ)^f := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D, fun f => ?_⟩
  obtain ⟨hU,hV,hUV,hq,_⟩ := hD f
  let U := gapLower I t (a f + 1)
  let V := gapUpper I t w (a f + 1)
  let x := t^(a f+1)*w
  let K := refinedLower U x
  obtain ⟨hKV,h1⟩ := refined_cover (U := U) (x := x) hUV
  have hUK : U ≤ K := le_sup_left
  have hK : K.radical = maximalIdeal R :=
    ((Ideal.radical_mono hKV.le).trans hV.le).antisymm (hU.ge.trans (Ideal.radical_mono hUK))
  refine ⟨hkRatio p K V, ⟨K,V,hK,hV,hKV,h1,rfl⟩,?_⟩
  change relativeLength K V = 1 at h1
  rw [hkRatio,h1,ENat.toNat_one,Nat.cast_one,div_one]
  apply le_of_tendsto ((hl K hK.ge).sub (hl V hV.ge))
  filter_upwards [eventually_ge_atTop f] with e he
  refine le_trans (sub_le_sub ?_ le_rfl) (hq e he)
  have hle : frobeniusColength p K e ≤ frobeniusColength p U e :=
    colength_anti (Ideal.map_mono hUK)
  unfold hkSequence
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (ENat.toNat_le_toNat hle (hR.frobeniusColength_finite hU.ge e)))
    (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)

/-- The greatest lower bound of length-one ratios is zero, and
the infimum is not attained. -/
theorem length_one_infimum
    (h : ∃ D : ℕ, ∀ f : ℕ, ∃ d ∈ lengthOneRatios p R, d ≤ (D : ℝ)/(p : ℝ)^f)
    (hpos : ∀ U V : Ideal R, U.radical = maximalIdeal R → V.radical = maximalIdeal R →
      U < V → 0 < hkRatio p U V) :
    IsGLB (lengthOneRatios p R) 0 ∧ sInf (lengthOneRatios p R) = 0 ∧
      0 ∉ lengthOneRatios p R := by
  obtain ⟨D,hD⟩ := h
  have hp : ∀ d ∈ lengthOneRatios p R, 0 < d := by
    rintro _ ⟨U,V,hU,hV,hUV,_,rfl⟩
    exact hpos U V hU hV hUV
  have hpow : Tendsto (fun e : ℕ => p^e) atTop atTop := by
    exact tendsto_atTop_mono (f := id)
      (fun e => (Nat.lt_pow_self (n := e) (Fact.out : p.Prime).one_lt).le) tendsto_id
  have hcast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun e : ℕ => (p : ℝ)^e) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using (hcast.comp hpow)
  have hg : IsGLB (lengthOneRatios p R) 0 := by
    refine ⟨fun d hd => (hp d hd).le, fun z hz => ?_⟩
    apply ge_of_tendsto (hq.const_div_atTop (D : ℝ))
    exact Eventually.of_forall fun f => by
      obtain ⟨d,hd,hb⟩ := hD f
      exact (hz hd).trans hb
  obtain ⟨d,hd,_⟩ := hD 0
  exact ⟨hg, hg.csInf_eq ⟨d,hd⟩, fun hn => (lt_irrefl (0 : ℝ)) (hp 0 hn)⟩

end FRegularity.PaperFree
