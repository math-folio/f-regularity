module

public import FRegularity.HilbertKunz.FRegPaperHilbertKunzLimit

/-!
# Explicit small relative Hilbert--Kunz gaps

Source: [§9, cor:signature](../../../english/sec-tests.tex#L158).
Instead of invoking a general infimum theorem, we use the pair
U = I + (t^(s+1)), V = U + (t^s w) for a clearing exponent s at q₀.
At q = q₀ q' the cyclic difference is killed by (I + (t))^[q] and
by δ^q'. Thus a cubic estimate for a single fixed nonzero δ suffices.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree

open Filter IsLocalRing
open scoped Topology

variable {R : Type*} [CommRing R] {I : Ideal R} {t w δ : R}

def gapLower (I : Ideal R) (t : R) (s : ℕ) : Ideal R := I ⊔ Ideal.span {t^(s+1)}

def gapUpper (I : Ideal R) (t w : R) (s : ℕ) : Ideal R := gapLower I t s ⊔ Ideal.span {t^s*w}

def hkRatio (p : ℕ) [ExpChar R p] (U V : Ideal R) : ℝ :=
  (hkMultiplicity p U - hkMultiplicity p V) / (relativeLength U V).toNat

def hkRatios (p : ℕ) (R : Type*) [CommRing R] [ExpChar R p] [IsLocalRing R] : Set ℝ :=
  {d | ∃ U V : Ideal R, U.radical = maximalIdeal R ∧ V.radical = maximalIdeal R ∧
    U < V ∧ d = hkRatio p U V}

/-- One extra power on the clearing exponent makes both ideals proper
without a separate hypothesis about w. -/
theorem gap_pair [IsLocalRing R] (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hsep : ∀ n : ℕ, t^n*w ∉ I ⊔ Ideal.span {t} ^ (n+1)) (s : ℕ) :
    (gapLower I t (s+1)).radical = maximalIdeal R ∧
    (gapUpper I t w (s+1)).radical = maximalIdeal R ∧
    gapLower I t (s+1) < gapUpper I t w (s+1) := by
  let W := I ⊔ Ideal.span {t}
  let U := gapLower I t (s+1)
  let V := gapUpper I t w (s+1)
  have hw : W ≠ ⊤ := by
    intro h
    apply hsep 0
    rw [pow_one, show I ⊔ Ideal.span {t} = ⊤ from h]
    exact Submodule.mem_top
  have hu : U < V := by
    refine lt_of_le_not_ge le_sup_left (fun hh => hsep (s+1) ?_)
    rw [Ideal.span_singleton_pow]
    exact hh (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hv : V ≤ W := by
    refine sup_le (sup_le le_sup_left ?_) ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _)
        _ (by omega))
    · rw [Ideal.span_singleton_le_iff_mem]
      apply Submodule.mem_sup_right
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _)
        _ (by omega))
  have hru : maximalIdeal R ≤ U.radical := by
    refine hr.trans (Ideal.radical_le_radical_iff.mpr (sup_le
      (le_sup_left.trans Ideal.le_radical) ?_))
    rw [Ideal.span_singleton_le_iff_mem]
    exact ⟨s+1+1, Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)⟩
  have hrv : V.radical ≤ maximalIdeal R :=
    (maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr (hv.trans (le_maximalIdeal hw))
  have i := Ideal.radical_mono hu.le
  exact ⟨(i.trans hrv).antisymm hru, hrv.antisymm (hru.trans i), hu⟩

variable {p : ℕ} [ExpChar R p]

private theorem power_join (p : ℕ) [ExpChar R p] (e : ℕ) (I : Ideal R) (z : R) :
    frobeniusPower p e (I ⊔ Ideal.span {z}) =
      frobeniusPower p e I ⊔ Ideal.span {z ^ (p^e)} := by
  rw [frobeniusPower, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  rfl

variable [Fact p.Prime] {s f : ℕ}

/-- After applying the n-th Frobenius, δ^(p^n) annihilates the
distinguished generator of the relative quotient. -/
theorem powered_clearing
    (h : t^s * δ * w^(p^f) ∈ frobeniusPower p f I) (n : ℕ) :
    (t^s * w)^(p^(n+f)) * δ^(p^n) ∈ frobeniusPower p (n+f) I := by
  have hp : 1 ≤ p^f := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' hp
  have ht : (t^s)^(p^f) = (t^s)^i * t^s := by rw [hi, pow_succ]
  have hw : (t^s*w)^(p^f)*δ ∈ frobeniusPower p f I := by
    rw [mul_pow, mul_right_comm _ (w^(p^f)) δ, ht, mul_assoc, mul_assoc]
    exact Ideal.mul_mem_left _ _ (by rwa [← mul_assoc])
  have hh := Ideal.mem_map_of_mem (iterateFrobenius R p n) hw
  change ((t^s*w)^(p^f)*δ)^(p^n) ∈ frobeniusPower p n (frobeniusPower p f I) at hh
  have he : frobeniusPower p n (frobeniusPower p f I) = frobeniusPower p (n+f) I := by
    simp only [frobeniusPower, Ideal.map_map, ← iterateFrobenius_add]
  rwa [he, mul_pow, ← pow_mul, mul_comm (p^f), ← pow_add] at hh

/-- The relative colength at Frobenius exponent n+f is controlled
by a power of a single fixed hypersurface, at the smaller exponent n. -/
theorem gap_colength
    (h : t^s * δ * w^(p^f) ∈ frobeniusPower p f I) (n : ℕ) :
    ∃ K : Ideal R,
      frobeniusColength p (gapLower I t s) (n+f) =
        colength K + frobeniusColength p (gapUpper I t w s) (n+f) ∧
      colength K ≤ (↑(p^n) : ℕ∞) *
        colength (frobeniusPower p (n+f) (I ⊔ Ideal.span {t}) ⊔ Ideal.span {δ}) := by
  let U := gapLower I t s
  let J := frobeniusPower p (n+f) U
  let Q := frobeniusPower p (n+f) (I ⊔ Ideal.span {t})
  let x := t^s*w
  obtain ⟨K,hK,he⟩ := colength_step J (x^(p^(n+f)))
  have hIJ : frobeniusPower p (n+f) I ≤ J := Ideal.map_mono (show I ≤ U from le_sup_left)
  have hle : Q ⊔ Ideal.span {δ^(p^n)} ≤ K := by
    refine sup_le ?_ ?_
    · rw [show Q = _ from power_join p (n+f) I t]
      refine sup_le (fun a ha => (hK a).mpr (J.mul_mem_left _ (hIJ ha))) ?_
      rw [Ideal.span_singleton_le_iff_mem, hK, ← mul_pow]
      have hx : x*t ∈ U := by
        rw [show x = t^s*w from rfl, mul_right_comm, ← pow_succ]
        exact Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      exact Ideal.mem_map_of_mem (iterateFrobenius R p (n+f)) hx
    · rw [Ideal.span_singleton_le_iff_mem, hK]
      exact hIJ (powered_clearing h n)
  refine ⟨K, ?_, (colength_anti hle).trans (colength_singleton_pow Q δ (p^n))⟩
  change colength J = colength K + colength (frobeniusPower p (n+f) (U ⊔ Ideal.span {x}))
  rw [power_join]
  exact he

/-- An integer bound, without subtracting possibly infinite lengths. -/
theorem gap_finite_bound {D : ℕ} (h :
    t^s * δ * w^(p^f) ∈ frobeniusPower p f I) (n : ℕ)
    (hc : (↑(p^(n+f)) : ℕ∞) *
        colength (frobeniusPower p (n+f) (I ⊔ Ideal.span {t}) ⊔ Ideal.span {δ}) ≤
        (↑(D * (p^(n+f))^4) : ℕ∞)) :
    (↑(p^f) : ℕ∞) * frobeniusColength p (gapLower I t s) (n+f) ≤
      (↑(D * (p^(n+f))^4) : ℕ∞) +
      (↑(p^f) : ℕ∞) * frobeniusColength p (gapUpper I t w s) (n+f) := by
  obtain ⟨K,hK,hq⟩ := gap_colength h n
  rw [hK, mul_add]
  apply add_le_add_left
  refine (mul_le_mul_right hq _).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul, mul_comm (p^f), ← pow_add]
  exact hc

private theorem normalized_gap_bound {A B D x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x*A ≤ D*y^4 + x*B) : A/y^4 - B/y^4 ≤ D/x := by
  rwa [← sub_div, div_le_div_iff₀ (pow_pos hy 4) hx, mul_comm _ x, mul_sub,
    sub_le_iff_le_add]

/-- At all exponents e ≥ f the dimension-four normalized difference
is at most D/p^f. Both colengths are finite even though all intermediate
algebraic inequalities above were valid in ℕ∞. -/
theorem gap_sequence_bound {D : ℕ}
    (h : t^s * δ * w^(p^f) ∈ frobeniusPower p f I)
    (hc : ∀ e : ℕ, (↑(p^e) : ℕ∞) *
        colength (frobeniusPower p e (I ⊔ Ideal.span {t}) ⊔ Ideal.span {δ}) ≤
        (↑(D * (p^e)^4) : ℕ∞))
    (e : ℕ) (he : f ≤ e)
    (hu : frobeniusColength p (gapLower I t s) e ≠ ⊤)
    (hv : frobeniusColength p (gapUpper I t w s) e ≠ ⊤) :
    hkSequence ℝ p (gapLower I t s) e - hkSequence ℝ p (gapUpper I t w s) e ≤
      (D : ℝ) / (p : ℝ)^f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  have hbound := gap_finite_bound h n (hc (n+f))
  rw [← ENat.natCast_toNat hu, ← ENat.natCast_toNat hv] at hbound
  have hnat : p^f * (frobeniusColength p (gapLower I t s) (n+f)).toNat ≤
      D * (p^(n+f))^4 + p^f * (frobeniusColength p (gapUpper I t w s) (n+f)).toNat := by
    exact_mod_cast hbound
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold hkSequence
  apply normalized_gap_bound (pow_pos hp f) (pow_pos hp (n+f))
  exact_mod_cast hnat

section Limit

variable [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]

/-- Uniform D, independent of the initial Frobenius exponent f and
of the chosen clearing exponent. We use one extra power of t so
that V stays proper, even at f = 0. -/
def ExplicitPairs (p : ℕ) [ExpChar R p] (I : Ideal R) (t w : R) (s : ℕ → ℕ) : Prop :=
  ∃ D : ℕ, ∀ f : ℕ,
    let U := gapLower I t (s f + 1)
    let V := gapUpper I t w (s f + 1)
    U.radical = maximalIdeal R ∧ V.radical = maximalIdeal R ∧ U < V ∧
    (∀ e ≥ f, hkSequence ℝ p U e - hkSequence ℝ p V e ≤ (D : ℝ) / (p : ℝ)^f) ∧
    hkMultiplicity p U - hkMultiplicity p V ≤ (D : ℝ) / (p : ℝ)^f ∧
    hkRatio p U V ≤ (D : ℝ) / (p : ℝ)^f

/-- The only analytic input is convergence for ideals with maximal
radical. The estimate does not use a general infimum formula. -/
theorem explicit_pairs (hR : PrimeResidue R) (hdim : ringKrullDim R = 4)
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hsep : ∀ n : ℕ, t^n*w ∉ I ⊔ Ideal.span {t} ^ (n+1))
    (hd : δ ≠ 0) {a : ℕ → ℕ}
    (ha : ∀ f : ℕ, t^(a f) * δ * w^(p^f) ∈ frobeniusPower p f I)
    (hl : ∀ U : Ideal R, maximalIdeal R ≤ U.radical →
      Tendsto (hkSequence ℝ p U) atTop (𝓝 (hkMultiplicity p U))) :
    ExplicitPairs p I t w a := by
  obtain ⟨b,hb⟩ := parameters_of_dimension hdim
  obtain ⟨D,hD⟩ := hb.bound (p := p) hR hd hr
  refine ⟨D, fun f => ?_⟩
  obtain ⟨hu,hv,huv⟩ := gap_pair hr hsep (a f)
  let U := gapLower I t (a f+1)
  let V := gapUpper I t w (a f+1)
  have hs : t^(a f+1) * δ * w^(p^f) ∈ frobeniusPower p f I := by
    simpa only [pow_succ', mul_assoc] using (frobeniusPower p f I).mul_mem_left t (ha f)
  have hq : ∀ e ≥ f, hkSequence ℝ p U e - hkSequence ℝ p V e ≤ (D : ℝ) / (p : ℝ)^f :=
    fun e he => gap_sequence_bound hs (fun e => (hD e).2) e he
      (hR.frobeniusColength_finite hu.ge e) (hR.frobeniusColength_finite hv.ge e)
  have hgap : hkMultiplicity p U - hkMultiplicity p V ≤ (D : ℝ)/(p : ℝ)^f :=
    le_of_tendsto ((hl U hu.ge).sub (hl V hv.ge))
      ((eventually_ge_atTop f).mono (fun e he => hq e he))
  refine ⟨hu,hv,huv,hq,hgap,?_⟩
  have hlen : (1 : ℝ) ≤ (relativeLength U V).toNat := by
    exact_mod_cast (show 1 ≤ (relativeLength U V).toNat from
      relativeLength_toNat_pos (hR.finite_colength (p := p) hu.ge) huv)
  unfold hkRatio
  refine (div_le_iff₀ (zero_lt_one.trans_le hlen)).mpr (hgap.trans ?_)
  exact le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) (pow_nonneg
    (Nat.cast_nonneg _) _)) hlen

end Limit

section Infimum

variable [IsLocalRing R]

/-- Exact nonattainment and a sequence exhibiting the infimum.
Both endpoints of every pair are required to have maximal radical;
in particular the second endpoint cannot be the unit ideal. -/
theorem ExplicitPairs.infimum {a : ℕ → ℕ} (h : ExplicitPairs p I t w a)
    (hpos : ∀ U V : Ideal R, U.radical = maximalIdeal R → V.radical = maximalIdeal R →
      U < V → 0 < hkRatio p U V) :
    Tendsto (fun f => hkRatio p (gapLower I t (a f + 1)) (gapUpper I t w (a f + 1)))
      atTop (𝓝 0) ∧
    IsGLB (hkRatios p R) 0 ∧ sInf (hkRatios p R) = 0 ∧ 0 ∉ hkRatios p R := by
  obtain ⟨D,hD⟩ := h
  let d := fun f => hkRatio p (gapLower I t (a f + 1)) (gapUpper I t w (a f + 1))
  have hm (f : ℕ) : d f ∈ hkRatios p R := by
    obtain ⟨hu,hv,huv,_⟩ := hD f
    exact ⟨_,_,hu,hv,huv,rfl⟩
  have hp : ∀ x ∈ hkRatios p R, 0 < x := by
    rintro _ ⟨U,V,hU,hV,hUV,rfl⟩
    exact hpos U V hU hV hUV
  have hpow : Tendsto (fun e : ℕ => p^e) atTop atTop := by
    exact tendsto_atTop_mono (f := id)
      (fun e => (Nat.lt_pow_self (n := e) (Fact.out : p.Prime).one_lt).le) tendsto_id
  have hcast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun e : ℕ => (p : ℝ)^e) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using (hcast.comp hpow)
  have hl : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hq.const_div_atTop (D : ℝ))
      (fun f => (hp _ (hm f)).le) (fun f => (hD f).2.2.2.2.2)
  have hg : IsGLB (hkRatios p R) 0 :=
    ⟨fun x hx => (hp x hx).le,
      fun z hz => ge_of_tendsto hl (Eventually.of_forall fun f => hz (hm f))⟩
  exact ⟨hl, hg, hg.csInf_eq ⟨d 0, hm 0⟩, fun hn => (lt_irrefl (0 : ℝ)) (hp 0 hn)⟩

end Infimum

end FRegularity.PaperFree
