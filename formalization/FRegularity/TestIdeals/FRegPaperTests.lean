module

public import FRegularity.Foundations.FRegularity
public import Mathlib.RingTheory.Ideal.Colon

/-! Ideal-theoretic consequences of the concrete weak F-regularity example. -/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

namespace FRegularity.PaperTests

universe u
variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p]

/-- The intersection of `(I:I*)` over all ideals, as in the manuscript. -/
@[expose] def finitisticTestIdeal (p : ℕ) (R : Type u) [CommRing R] [ExpChar R p] : Ideal R :=
  ⨅ I : Ideal R, I.colon {z : R | memTightClosure p I z}

/-- Membership in the intersection of colon ideals is the expected test property. -/
theorem mem_finitisticTestIdeal {d : R} :
    d ∈ finitisticTestIdeal p R ↔
      ∀ (I : Ideal R) (z : R), memTightClosure p I z → d * z ∈ I := by
  simp only [finitisticTestIdeal, Ideal.mem_iInf, Submodule.mem_colon, Set.mem_ofPred_eq,
    smul_eq_mul]

/-- The finitistic test ideal is the unit ideal exactly in the weakly regular case. -/
theorem finitisticTestIdeal_eq_top_iff :
    finitisticTestIdeal p R = ⊤ ↔ WeaklyFRegular p R := by
  rw [Ideal.eq_top_iff_one, mem_finitisticTestIdeal]
  simp only [one_mul, WeaklyFRegular]

/-- Universal compatibility for all positive Frobenius exponents. -/
@[expose] def Compatible (p : ℕ) (H : Ideal R) : Prop :=
  ∀ e : ℕ, 0 < e → ∀ φ : R →+ R, IsFrobeniusInverseLinear p e φ → ∀ x ∈ H, φ x ∈ H

/-- The intersection of all nonzero universally compatible ideals.  To identify it
with the manuscript's big test ideal, one proves that this intersection is nonzero. -/
@[expose] def bigTestIntersection (p : ℕ) (R : Type u) [CommRing R] [ExpChar R p] : Ideal R :=
  sInf {H : Ideal R | H ≠ ⊥ ∧ Compatible p H}

theorem bigTestIntersection_le {H : Ideal R} (h0 : H ≠ ⊥) (hH : Compatible p H) :
    bigTestIntersection p R ≤ H :=
  sInf_le ⟨h0, hH⟩

theorem compatible_bigTestIntersection :
    Compatible p (bigTestIntersection p R) := by
  intro e he φ hφ x hx
  rw [bigTestIntersection, Ideal.mem_sInf] at hx ⊢
  intro H hH
  exact hH.2 e he φ hφ x (hx hH)

theorem bigTestIntersection_eq_of_least {H : Ideal R} (h0 : H ≠ ⊥)
    (hH : Compatible p H) (least : ∀ J : Ideal R, J ≠ ⊥ → Compatible p J → H ≤ J) :
    bigTestIntersection p R = H := by
  apply le_antisymm (bigTestIntersection_le h0 hH)
  exact le_sInf fun J hJ => least J hJ.1 hJ.2

omit [ExpChar R p] in
/-- Composition adds Frobenius exponents. -/
theorem inverseLinear_comp {e f : ℕ} {θ ψ : R →+ R}
    (hθ : IsFrobeniusInverseLinear p e θ) (hψ : IsFrobeniusInverseLinear p f ψ) :
    IsFrobeniusInverseLinear p (e + f) (ψ.comp θ) := by
  intro a x
  change ψ (θ (a ^ (p ^ (e + f)) * x)) = a • ψ (θ x)
  rw [pow_add, mul_comm (p^e) (p^f), pow_mul, hθ, smul_eq_mul, hψ]

/-- The compatible hull of a coefficient, discarding finitely many exponents. -/
@[expose] def coefficientHull (p N : ℕ) (d : R) : Ideal R :=
  Ideal.span {x : R | ∃ e ≥ N, ∃ φ : R →+ R, IsFrobeniusInverseLinear p e φ ∧
    ∃ a : R, x = φ (d * a)}

omit [ExpChar R p] in
/-- Every such hull is compatible, because the cut-off is stable under adding exponents. -/
theorem compatible_coefficientHull (N : ℕ) (d : R) :
    Compatible p (coefficientHull p N d) := by
  intro f hf ψ hψ x hx
  have hh : ∀ b : R, ψ (b * x) ∈ coefficientHull p N d :=
    Submodule.span_induction
      (s := {x : R | ∃ e ≥ N, ∃ φ : R →+ R, IsFrobeniusInverseLinear p e φ ∧
        ∃ a : R, x = φ (d * a)})
      (p := fun y _ => ∀ b : R, ψ (b * y) ∈ coefficientHull p N d)
      (by
        rintro y ⟨e, he, φ, hφ, a, rfl⟩ b
        apply Ideal.subset_span
        refine ⟨e+f, he.trans (Nat.le_add_right e f), ψ.comp φ,
          inverseLinear_comp hφ hψ, b^(p^e)*a, ?_⟩
        change ψ (b * φ (d*a)) = ψ (φ (d*(b^(p^e)*a)))
        rw [show d * (b^(p^e)*a) = b^(p^e)*(d*a) by ac_rfl, hφ, smul_eq_mul])
      (by simp)
      (by intro a b _ _ ha hb c; simpa only [mul_add, map_add] using
            (coefficientHull p N d).add_mem (ha c) (hb c))
      (by intro a b _ hb c; simpa only [smul_eq_mul, mul_assoc] using hb (c*a)) hx
  simpa only [one_mul] using hh 1

/-- Every coefficient hull associated to a witness is contained in the relevant colon ideal. -/
theorem coefficientHull_le_colon {N : ℕ} {I : Ideal R} {z d : R}
    (h : ∀ e ≥ N, d * z ^ (p ^ e) ∈ frobeniusPower p e I) :
    coefficientHull p N d ≤ I.colon ({z} : Set R) := by
  apply Ideal.span_le.mpr
  rintro y ⟨e, he, φ, hφ, a, rfl⟩
  apply Submodule.mem_colon_singleton.mpr
  rw [smul_eq_mul, mul_comm]
  have hm : z^(p^e) * (d*a) ∈ frobeniusPower p e I := by
    rw [show z^(p^e) * (d*a) = a*(d*z^(p^e)) by ac_rfl]
    exact Ideal.mul_mem_left _ _ (h e he)
  have hi : φ (z^(p^e) * (d*a)) ∈ I := by
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using
      mem_map_of_mem_frobeniusPower hφ hm
  rwa [hφ, smul_eq_mul] at hi

/-- Nonzero coefficient hulls are sufficient for the general inclusion of the
big test ideal in the finitistic test ideal.  This lemma does not assert that an
arbitrary domain has such hulls. -/
theorem bigTestIntersection_le_finitisticTestIdeal
    (hnz : ∀ N : ℕ, ∀ d : R, d ≠ 0 → coefficientHull p N d ≠ ⊥) :
    bigTestIntersection p R ≤ finitisticTestIdeal p R := by
  intro a ha
  rw [mem_finitisticTestIdeal]
  rintro I z ⟨d, hd, N, h⟩
  have ha' := bigTestIntersection_le (hnz N d hd) (compatible_coefficientHull N d) ha
  have hc := coefficientHull_le_colon h ha'
  simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using hc

/-- A normalized single Frobenius map gives a test at that exponent for every ideal. -/
theorem membership_of_splitting {e : ℕ} {d z : R} {I : Ideal R}
    {φ : R →+ R} (hφ : IsFrobeniusInverseLinear p e φ) (h1 : φ d = 1)
    (hm : d * z ^ (p ^ e) ∈ frobeniusPower p e I) : z ∈ I := by
  have h : φ (d * z ^ (p ^ e)) ∈ I := by
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using
      mem_map_of_mem_frobeniusPower hφ hm
  rw [mul_comm d, hφ, h1, smul_eq_mul, mul_one] at h
  exact h

/-- When powers of a parameter have trace sections, every compatible ideal
is saturated for that parameter. -/
theorem mem_of_pow_mul_mem_of_traceSections {H : Ideal R} {t z : R} (Hc : Compatible p H)
    (sectionAt : ∀ e : ℕ, 0 < e → ∀ i < p^e, ∃ ψ : R →+ R,
      IsFrobeniusInverseLinear p e ψ ∧ ψ (t^i) = 1)
    {N e : ℕ} (he : 0 < e) (hNe : N < p^e) (h : t^N*z ∈ H) :
    z ∈ H := by
  obtain ⟨ψ, hψ, h1⟩ := sectionAt e he N hNe
  have hm : z ^ (p^e) * t^N ∈ H := by
    rw [← Nat.sub_add_cancel (Nat.one_le_of_lt (expChar_pow_pos R p e)), pow_succ]
    rw [show z ^ (p ^ e - 1) * z * t ^ N = z ^ (p ^ e - 1) * (t^N*z) by ac_rfl]
    exact H.mul_mem_left _ h
  have hmem := Hc e he ψ hψ _ hm
  rwa [hψ, h1, smul_eq_mul, mul_one] at hmem


/-- Written with exponent thresholds, the paper's test-exponent property. -/
@[expose] def IsTestExponent (p N : ℕ) [ExpChar R p] (d : R) (I : Ideal R) : Prop :=
  ∀ e ≥ N, ∀ z : R, d * z ^ (p^e) ∈ frobeniusPower p e I → memTightClosure p I z

/-- A cleared localization witness yields failure at every individual exponent. -/
theorem failed_at_exponent_of_cleared [IsDomain R] {I : Ideal R} {t d x : R} {e : ℕ}
    (hw : WeaklyFRegular p R) (hn : ∀ n : ℕ, t^n*x ∉ I)
    (hm : ∃ n : ℕ, t^n*d*x^(p^e) ∈ frobeniusPower p e I) :
    ∃ z : R, d*z^(p^e) ∈ frobeniusPower p e I ∧ ¬ memTightClosure p I z := by
  obtain ⟨n, h⟩ := hm
  refine ⟨t^n*x, ?_, fun ht => hn n (hw I _ ht)⟩
  have hle : n ≤ n * p^e := Nat.le_mul_of_pos_right n (expChar_pow_pos R p e)
  have hp : t^(n*p^e) = t^(n*p^e-n)*t^n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [mul_pow, ← pow_mul, hp]
  have heq : d * (t ^ (n * p ^ e - n) * t ^ n * x ^ p ^ e) =
      t ^ (n * p ^ e - n) * (t ^ n * d * x ^ p ^ e) := by ac_rfl
  rw [heq]
  exact Ideal.mul_mem_left _ _ h

theorem closedRing_finitisticTestIdeal_eq_top (p : ℕ) [Fact p.Prime] :
    finitisticTestIdeal p (InterpolationClosedRing p) = ⊤ :=
  finitisticTestIdeal_eq_top_iff.mpr (interpolationClosedRing_weaklyFRegular p)

set_option backward.isDefEq.respectTransparency false in
theorem closedRing_parameterLocalization_finitisticTestIdeal_ne_top (p : ℕ) [Fact p.Prime] :
    finitisticTestIdeal p (InterpolationParameterLocalization p) ≠ ⊤ := by
  rw [ne_eq, finitisticTestIdeal_eq_top_iff]
  let t := interpolationCoefficientParameter p
  exact not_weaklyFRegular_away_of_pow_mul_mem_frobeniusPower
    (R := InterpolationClosedRing p) (p := p) (S := InterpolationParameterLocalization p)
    (t := interpolationVertexParameter t) (δ := interpolationVertexWitness t)
    (x := interpolationVertexLargeGenerator t ^ 2) (I := interpolationVertexFiberIdeal t)
    (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p))
    (interpolationVertexWitness_ne_zero t)
    (interpolationClosedRing_nonmem p) (fun e _ => interpolationClosedRing_pow_mul_mem_frobeniusPower p e)

theorem closedRing_finitisticTestIdeal_does_not_localize (p : ℕ) [Fact p.Prime] :
    (finitisticTestIdeal p (InterpolationClosedRing p)).map
        (algebraMap (InterpolationClosedRing p) (InterpolationParameterLocalization p)) ≠
        finitisticTestIdeal p (InterpolationParameterLocalization p) := by
  rw [closedRing_finitisticTestIdeal_eq_top, Ideal.map_top]
  exact Ne.symm (closedRing_parameterLocalization_finitisticTestIdeal_ne_top p)

set_option backward.isDefEq.respectTransparency false in
theorem closedRing_delta_fails_at_each_exponent (p : ℕ) [Fact p.Prime] (e : ℕ) :
    let t := interpolationCoefficientParameter p
    ∃ z : InterpolationClosedRing p,
      interpolationVertexWitness t*z^(p^e) ∈ frobeniusPower p e (interpolationVertexFiberIdeal t) ∧
      ¬ memTightClosure p (interpolationVertexFiberIdeal t) z :=
  failed_at_exponent_of_cleared (interpolationClosedRing_weaklyFRegular p)
    (interpolationClosedRing_nonmem p) (interpolationClosedRing_pow_mul_mem_frobeniusPower p e)

theorem closedRing_delta_has_no_testExponent (p : ℕ) [Fact p.Prime] (N : ℕ) :
    let t := interpolationCoefficientParameter p
    ¬ IsTestExponent p N (interpolationVertexWitness t) (interpolationVertexFiberIdeal t) := by
  dsimp only
  intro test
  obtain ⟨z, hm, hn⟩ := closedRing_delta_fails_at_each_exponent p N
  exact hn (test N le_rfl z hm)



section AllExponents

/-- The eventual-witness definition agrees with the convention quantifying
over every Frobenius exponent in a domain. -/
theorem memTightClosure_iff_all_exponents [IsDomain R] {I : Ideal R} {z : R} :
    memTightClosure p I z ↔
      ∃ d : R, d ≠ 0 ∧ ∀ e : ℕ, d*z^(p^e) ∈ frobeniusPower p e I := by
  constructor
  · rintro ⟨d, hd, N, h⟩
    by_cases hI : I = ⊥
    · subst I
      have hzero : d * z ^ (p^N) = 0 := by
        simpa [frobeniusPower] using h N le_rfl
      have hz : z = 0 := by
        by_contra hne
        exact (mul_ne_zero hd (pow_ne_zero _ hne)) hzero
      refine ⟨1, one_ne_zero, ?_⟩
      intro e
      simp [hz, zero_pow (expChar_pow_pos R p e).ne']
    · obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
      refine ⟨d*a^(p^N), mul_ne_zero hd (pow_ne_zero _ ha0), ?_⟩
      intro e
      by_cases he : N≤e
      · rw [show d * a^(p^N) * z^(p^e) = a^(p^N)*(d*z^(p^e)) by ac_rfl]
        exact Ideal.mul_mem_left _ _ (h e he)
      · have hp : 0 < p := by simpa only [pow_one] using expChar_pow_pos R p 1
        have hle : p^e ≤ p^N := Nat.pow_le_pow_right hp (Nat.le_of_lt (lt_of_not_ge he))
        have hpow : a^(p^N) = a^(p^e)*a^(p^N-p^e) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        have ha' : a^(p^e) ∈ frobeniusPower p e I := by
          simpa only [frobeniusPower, iterateFrobenius_def] using
            Ideal.mem_map_of_mem (iterateFrobenius R p e) ha
        rw [hpow, show d*(a^(p^e)*a^(p^N-p^e))*z^(p^e) =
            (d*a^(p^N-p^e)*z^(p^e))*a^(p^e) by ac_rfl]
        exact Ideal.mul_mem_left _ _ ha'
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, 0, fun e _ => h e⟩

end AllExponents

section ClearedWitnessIdeal
universe v
variable {S : Type v} [CommRing S] [Algebra R S] [ExpChar S p] {t : R}
  [IsLocalization.Away t S]

/-- The coefficients that annihilate the Frobenius powers of a single witness
modulo the extended ideal, including exponent zero. -/
@[expose] def clearedWitnessIdeal (p : ℕ) [ExpChar S p] (I : Ideal R) (x : R) : Ideal R :=
  (⨅ e : ℕ, (frobeniusPower p e (I.map (algebraMap R S))).colon
    ({(algebraMap R S x)^(p^e)} : Set S)).comap (algebraMap R S)

theorem mem_clearedWitnessIdeal {I : Ideal R} {x d : R} :
    d ∈ clearedWitnessIdeal (S := S) p I x ↔
    ∀ e : ℕ, ∃ n : ℕ, t^n*d*x^(p^e) ∈ frobeniusPower p e I := by
  change algebraMap R S d ∈ (⨅ e : ℕ, (frobeniusPower p e (I.map (algebraMap R S))).colon
    ({(algebraMap R S x)^(p^e)} : Set S)) ↔ _
  simp only [Ideal.mem_iInf, Submodule.mem_colon_singleton, smul_eq_mul]
  exact forall_congr' fun e => algebraMap_mul_pow_mem_frobeniusPower_iff (t := t) (e := e)

theorem compatible_clearedWitnessIdeal {t : R} [IsLocalization.Away t S] {I : Ideal R} {x : R} :
    Compatible p (clearedWitnessIdeal (S := S) p I x) := by
  intro e he φ hφ d hd
  rw [mem_clearedWitnessIdeal (t := t)] at hd ⊢
  intro f
  obtain ⟨n, hn⟩ := hd (e+f)
  refine ⟨n, ?_⟩
  have hle : n ≤ n*p^e := Nat.le_mul_of_pos_right n (expChar_pow_pos R p e)
  have ht : t^(n*p^e) = t^(n*p^e-n)*t^n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hb : (t^n*x^(p^f))^(p^e)*d ∈ frobeniusPower p (e+f) I := by
    have hmatch : (t^n*x^(p^f))^(p^e)*d =
        t^(n*p^e-n)*(t^n*d*x^(p^(e+f))) := by
      rw [mul_pow, ← pow_mul t, ← pow_mul x, ← pow_add, Nat.add_comm f e, ht]
      ac_rfl
    rw [hmatch]
    exact Ideal.mul_mem_left _ _ hn
  have hF : frobeniusPower p e (frobeniusPower p f I) = frobeniusPower p (e+f) I := by
    simp only [frobeniusPower, Ideal.map_map, ← iterateFrobenius_add]
  have hc : φ ((t^n*x^(p^f))^(p^e)*d) ∈ frobeniusPower p f I := by
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using
      mem_map_of_mem_frobeniusPower hφ (hF.symm ▸ hb)
  rw [hφ, smul_eq_mul] at hc
  rw [show t^n*φ d*x^(p^f) = (t^n*x^(p^f))*φ d by ac_rfl]
  exact hc

theorem clearedWitnessIdeal_ne_top {I : Ideal R} {x : R} (hn : ∀ n : ℕ, t^n*x ∉ I) :
    clearedWitnessIdeal (S := S) p I x ≠ ⊤ := by
  intro hi
  have hone : (1:R) ∈ clearedWitnessIdeal (S := S) p I x := hi.symm ▸ trivial
  obtain ⟨n, h⟩ := (mem_clearedWitnessIdeal (S := S) (t := t)).mp hone 0
  exact hn n (by simpa only [pow_zero, pow_one, mul_one, frobeniusPower,
    iterateFrobenius_zero, Ideal.map_id] using h)

end ClearedWitnessIdeal

/-- A concrete nonzero proper universally compatible ideal, obtained from
the exact same Frobenius-power obstruction as the main theorem.  Identification
of this ideal with the positive-degree ideal is a separate assertion. -/
theorem closedRing_exists_nonzero_proper_compatible (p : ℕ) [Fact p.Prime] :
    ∃ H : Ideal (InterpolationClosedRing p), H ≠ ⊥ ∧ H ≠ ⊤ ∧ Compatible (R := InterpolationClosedRing p) p H := by
  let t := interpolationCoefficientParameter p
  let S := InterpolationParameterLocalization p
  let I := interpolationVertexFiberIdeal t
  let x := interpolationVertexLargeGenerator t ^ 2
  let H := clearedWitnessIdeal (S := S) p I x
  have hm : interpolationVertexWitness t ∈ H :=
    (mem_clearedWitnessIdeal (S := S) (t := interpolationVertexParameter t)).mpr
      (interpolationClosedRing_pow_mul_mem_frobeniusPower p)
  refine ⟨H, (Submodule.ne_bot_iff H).mpr
      ⟨_, hm, interpolationVertexWitness_ne_zero t⟩, ?_, ?_⟩
  · exact clearedWitnessIdeal_ne_top (S := S) (p := p) (t := interpolationVertexParameter t)
      (interpolationClosedRing_nonmem p)
  · exact compatible_clearedWitnessIdeal (S := S) (p := p) (t := interpolationVertexParameter t)

theorem closedRing_bigTestIntersection_ne_finitistic (p : ℕ) [Fact p.Prime] :
    bigTestIntersection p (InterpolationClosedRing p) ≠
      finitisticTestIdeal p (InterpolationClosedRing p) := by
  rw [closedRing_finitisticTestIdeal_eq_top]
  obtain ⟨H, h0, h1, hc⟩ := closedRing_exists_nonzero_proper_compatible p
  exact ne_top_of_le_ne_top h1 (bigTestIntersection_le h0 hc)

section ExactTraces

open MvPolynomial


private noncomputable abbrev paperUnivEquiv (p : ℕ) :
    MvPolynomial PUnit.{1} (ZMod p) ≃ₐ[ZMod p] Polynomial (ZMod p) :=
  MvPolynomial.uniqueAlgEquiv (ZMod p) PUnit.{1}

private noncomputable def paperUnivariateTrace (p e : ℕ) [Fact p.Prime] :
    Polynomial (ZMod p) →+ Polynomial (ZMod p) :=
  (paperUnivEquiv p).toRingEquiv.toAddEquiv.toAddMonoidHom.comp
    ((polynomialFrobeniusTrace (σ := PUnit.{1}) e).comp
      (paperUnivEquiv p).symm.toRingEquiv.toAddEquiv.toAddMonoidHom)

private theorem paperUnivariateTrace_inverseLinear (p e : ℕ) [Fact p.Prime] :
    IsFrobeniusInverseLinear p e (paperUnivariateTrace p e) := by
  intro r f
  let E := paperUnivEquiv p
  let T := polynomialFrobeniusTrace (σ := PUnit.{1}) (p := p) e
  change E (T (E.symm (r ^ (p ^ e) * f))) = r * E (T (E.symm f))
  have h := isFrobeniusInverseLinear_polynomialFrobeniusTrace (σ := PUnit.{1}) (p := p) e
  rw [map_mul E.symm, map_pow E.symm, h (E.symm r) (E.symm f), smul_eq_mul,
    map_mul, AlgEquiv.apply_symm_apply]

private theorem univariateTrace_pow_lt_twice (p e m : ℕ) [Fact p.Prime]
    (hm : m < 2*(p^e)-1) :
    paperUnivariateTrace p e (Polynomial.X^m) =
      if m = p^e-1 then 1 else 0 := by
  classical
  let E := paperUnivEquiv p
  let T := polynomialFrobeniusTrace (σ := PUnit.{1}) (p := p) e
  change E (T (E.symm (Polynomial.X ^ m))) = _
  have hX : E (X PUnit.unit) = Polynomial.X := by
    change MvPolynomial.eval₂ Polynomial.C (fun _ : PUnit => Polynomial.X) (X PUnit.unit) = _
    exact MvPolynomial.eval₂_X _ _ _
  rw [map_pow, E.symm_apply_eq.mpr hX.symm, MvPolynomial.X_pow_eq_monomial]
  by_cases heq : m = p^e-1
  · rw [ite_eq_left heq, heq]
    have ht : Finsupp.single PUnit.unit (p^e-1) =
        (frobeniusTopExponent p e : PUnit.{1} →₀ ℕ) := by
      apply Finsupp.ext
      intro k
      cases k
      simp
    rw [ht, show T (monomial (frobeniusTopExponent p e) 1) = 1 from
      polynomialFrobeniusTrace_topMonomial e, map_one]
  rw [ite_eq_right heq]
  have hz : T (monomial (Finsupp.single PUnit.unit m) (1 : ZMod p)) = 0 := by
    apply MvPolynomial.eq_zero_iff.mpr
    intro b
    simp only [T, coeff_polynomialFrobeniusTrace, coeff_monomial]
    apply ite_eq_right
    intro h
    have hv := congrArg (fun a : PUnit.{1} →₀ ℕ => a PUnit.unit) h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      frobeniusTopExponent_apply, Finsupp.single_eq_same] at hv
    by_cases hb : b PUnit.unit = 0
    · exact heq (by simpa [hb] using hv)
    · have hq := Nat.le_mul_of_pos_right (p^e) (Nat.pos_of_ne_zero hb)
      omega
  rw [hz, map_zero]

private noncomputable def paperCoefficientTrace (p e : ℕ) [Fact p.Prime] :
    InterpolationCoefficientRing p →+ InterpolationCoefficientRing p :=
  localizeFrobeniusInverseLinear (S := InterpolationCoefficientRing p)
    (M := (interpolationCoefficientPrime p).primeCompl) (paperUnivariateTrace_inverseLinear p e)

private theorem closedCoefficientTrace_pow_lt_twice (p e m : ℕ) [Fact p.Prime]
    (hm : m < 2*(p^e)-1) :
    paperCoefficientTrace p e ((interpolationCoefficientParameter p)^m) =
      if m = p^e-1 then 1 else 0 := by
  change localizeFrobeniusInverseLinear (S := InterpolationCoefficientRing p)
    (M := (interpolationCoefficientPrime p).primeCompl) (paperUnivariateTrace_inverseLinear p e)
    ((algebraMap (Polynomial (ZMod p)) (InterpolationCoefficientRing p) Polynomial.X)^m) = _
  rw [← map_pow, localizeFrobeniusInverseLinear_algebraMap, univariateTrace_pow_lt_twice p e m hm]
  split <;> simp

private noncomputable def paperPolynomialTrace (p e : ℕ) [Fact p.Prime] :
    InterpolationPolynomialRing (InterpolationCoefficientRing p) →+
      InterpolationPolynomialRing (InterpolationCoefficientRing p) :=
  polynomialProjectionWithCoefficients (p^e) (Nat.pow_pos (Fact.out : p.Prime).pos)
    (frobeniusTopExponent p e) (paperCoefficientTrace p e)

private theorem paperPolynomialTrace_inverseLinear (p e : ℕ) [Fact p.Prime] :
    IsFrobeniusInverseLinear p e (paperPolynomialTrace p e) :=
  isFrobeniusInverseLinear_polynomialProjectionWithCoefficients e (frobeniusTopExponent p e)
    (fun i => by rw [frobeniusTopExponent_apply]
                 exact Nat.sub_lt (Nat.pow_pos (Fact.out : p.Prime).pos) Nat.one_pos)
    (isFrobeniusInverseLinear_localize (paperUnivariateTrace_inverseLinear p e))

private theorem paperPolynomialTrace_homogeneous (p e N : ℕ) [Fact p.Prime]
    (f : InterpolationPolynomialRing (InterpolationCoefficientRing p))
    (hf : f.IsHomogeneous (p^e*N+3*(p^e-1))) :
    (paperPolynomialTrace p e f).IsHomogeneous N := by
  intro b hb
  have hin : f.coeff (p^e • b + frobeniusTopExponent p e) ≠ 0 := by
    intro h
    apply hb
    simp only [paperPolynomialTrace, coeff_polynomialProjectionWithCoefficients, h, map_zero]
  have hdeg : (p ^ e • b + frobeniusTopExponent p e : Fin 3 →₀ ℕ).degree =
      p^e*N+3*(p^e-1) := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf hin
  have htop : (frobeniusTopExponent p e : Fin 3 →₀ ℕ).degree = 3*(p^e-1) := by
    rw [Finsupp.degree_eq_sum]
    simp
  rw [map_add, map_nsmul, htop] at hdeg
  change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) b = N
  rw [← Finsupp.degree_eq_weight_one]
  exact Nat.mul_left_cancel (Nat.pow_pos (Fact.out : p.Prime).pos)
    (Nat.add_right_cancel hdeg)

private theorem closedPolynomialTrace_basis (p e i j : ℕ) [Fact p.Prime]
    (hi : i < p^e) (hj : j < p^e) :
    let A := InterpolationCoefficientRing p
    let T : InterpolationPolynomialRing A := algebraMap A _ (interpolationCoefficientParameter p)
    paperPolynomialTrace p e (T ^ (p^e-1-j+i) * interpolationDelta ^ (p^e-1)) =
      if i=j then 1 else 0 := by
  dsimp only
  let A := InterpolationCoefficientRing p
  let S := InterpolationPolynomialRing A
  let psi := paperCoefficientTrace p e
  have htop : Finsupp.indicator (Finset.univ : Finset (Fin 3)) (fun _ _ => p^e-1) =
      frobeniusTopExponent p e := by
    ext k
    simp [Finsupp.indicator]
  rw [MvPolynomial.algebraMap_eq, ← map_pow, interpolationDelta, ← Finset.prod_pow,
    MvPolynomial.prod_X_pow, htop, C_mul_monomial, mul_one]
  have h := polynomialProjectionWithCoefficients_monomial (p^e)
    (Nat.pow_pos (Fact.out : p.Prime).pos)
    (frobeniusTopExponent p e : Fin 3 →₀ ℕ) 0 psi
    ((interpolationCoefficientParameter p)^(p^e-1-j+i))
  simp only [nsmul_zero, zero_add, monomial_zero'] at h
  change polynomialProjectionWithCoefficients (p^e) _
    (frobeniusTopExponent p e) psi (monomial (frobeniusTopExponent p e)
      (interpolationCoefficientParameter p ^ (p^e-1-j+i))) = _
  rw [h]
  have hm : p^e-1-j+i < 2*(p^e)-1 := by omega
  change C (paperCoefficientTrace p e ((interpolationCoefficientParameter p)^(p^e-1-j+i))) = _
  rw [closedCoefficientTrace_pow_lt_twice p e _ hm]
  have hiff : p^e-1-j+i = p^e-1 ↔ i=j := by omega
  by_cases heq : i=j
  · rw [ite_eq_left heq, ite_eq_left (hiff.mpr heq), map_one]
  · rw [ite_eq_right heq, ite_eq_right (fun h => heq (hiff.mp h)), map_zero]

/-- Exact trace sections first on the graded algebra. In contrast with the
adic approximations, only the coefficient basis vectors (not powers of the
distinguished witness) are normalized. -/
theorem interpolationAlgebra_exact_traceSections (p e j : ℕ) [Fact p.Prime]
    (hj : j < p^e) :
    let A := InterpolationCoefficientRing p
    let t := interpolationCoefficientParameter p
    let B := interpolationAlgebra t
    ∃ φ : B →+ B, IsFrobeniusInverseLinear p e φ ∧
      ∀ i < p^e, φ ((algebraMap A B t)^i) = if i=j then 1 else 0 := by
  let A := InterpolationCoefficientRing p
  let t := interpolationCoefficientParameter p
  let S := InterpolationPolynomialRing A
  let T : S := algebraMap A S t
  let q := p^e
  let B := interpolationAlgebra t
  let tr : S →+ S := paperPolynomialTrace p e
  have htrLin : IsFrobeniusInverseLinear p e tr := paperPolynomialTrace_inverseLinear p e
  let g : S := T^(q-1-j) * interpolationDelta^(q-1)
  let D : S →ₗ[A] S := interpolationDegreeGate q 0
  let F : S →+ S := (tr.comp (AddMonoidHom.mulLeft g)).comp D.toAddMonoidHom
  have hT : T.IsHomogeneous 0 := by
    change (algebraMap A (MvPolynomial (Fin 3) A) t).IsHomogeneous 0
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.isHomogeneous_C (σ := Fin 3) t
  have hFg : g.IsHomogeneous (3*(q-1)) := by
    simpa only [g, zero_mul, zero_add] using
      (hT.pow (q-1-j)).mul (interpolationDelta_homogeneous.pow (q-1))
  have hgJ (d : Fin 3) : g ∈ interpolationIdeal t MvPolynomial.X d ^ (q-1) :=
    Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (interpolationDelta_mem_ideal t d) _)
  have hm : ∀ {y : S}, y ∈ B → F y ∈ B := by
    intro y hy
    refine Submodule.iSup_induction (interpolationPiece t)
      (motive := fun y => F y ∈ B) hy ?_ ?_ ?_
    · intro n y hy
      change tr (g * D y) ∈ B
      by_cases hn : n%q=0
      · have hh : D y = y := by
          simpa [D, hn] using (interpolationDegreeGate_homogeneous (q := q) (ell := 0)
            (mem_interpolationPiece.mp hy).1)
        rw [hh]
        have heq : n = q*(n/q) := by
          simpa only [hn, zero_add] using (Nat.mod_add_div n q).symm
        refine mem_interpolationAlgebra_of_piece (n := n/q) (mem_interpolationPiece.mpr ⟨?_, ?_⟩)
        · apply paperPolynomialTrace_homogeneous
          have ht := hFg.mul (mem_interpolationPiece.mp hy).1
          have hdeg : q*(4*(n/q))+3*(q-1) = 3*(q-1)+4*n := by
            calc
              _ = 3*(q-1)+4*(q*(n/q)) := by ring
              _ = _ := by rw [← heq]
          change (g*y).IsHomogeneous (q*(4*(n/q))+3*(q-1))
          rw [hdeg]
          exact ht
        · intro d
          let J : Ideal S := interpolationIdeal t (MvPolynomial.X : Fin 3 → S) d
          have hhJ : g * y ∈ J^(q*(n/q)+q-1) := by
            have hid : q*(n/q)+q-1=n+(q-1) := by
              rw [← heq]
              omega
            rw [hid, add_comm n, pow_add]
            exact Ideal.mul_mem_mul (hgJ d) ((mem_interpolationPiece.mp hy).2 d)
          have hin := span_pair_pow_le_frobeniusPower (p := p) (Fact.out : p.Prime).pos
            (MvPolynomial.X d : S) (interpolationDifference t MvPolynomial.X d) e (n/q) hhJ
          rw [interpolationIdeal]
          simpa only [Algebra.algebraMap_self, Ideal.map_id] using
            mem_map_of_mem_frobeniusPower htrLin hin
      · have hh : D y = 0 := by
          simpa [D, hn] using (interpolationDegreeGate_homogeneous (q := q) (ell := 0)
            (mem_interpolationPiece.mp hy).1)
        rw [hh, mul_zero, map_zero]
        exact B.zero_mem
    · rw [map_zero]
      exact B.zero_mem
    · intro y z hy hz
      rw [map_add]
      exact B.add_mem hy hz
  let Φ : B →+ B := {
    toFun := fun y => ⟨F y, hm y.property⟩
    map_zero' := Subtype.ext (map_zero F)
    map_add' := fun y z => Subtype.ext (map_add F _ _) }
  refine ⟨Φ, ?_, ?_⟩
  · intro r y
    apply Subtype.ext
    change tr (g * D ((r : S) ^ q * (y : S))) = (r : S) * tr (g * D (y : S))
    rw [show D ((r : S)^q * (y : S)) = (r : S)^q*D (y:S) from
      interpolationDegreeGate_mul_frobenius (p := p) (Fact.out : p.Prime).pos
        0 e r.property y.property]
    rw [show g * ((r : S)^q*D (y:S)) = (r:S)^q*(g*D (y:S)) by ac_rfl,
      htrLin, smul_eq_mul]
  · intro i hi
    apply Subtype.ext
    have hD : D (T ^ i) = T ^ i := by
      have hH : (T^i).IsHomogeneous (4*0) := by simpa using hT.pow i
      simpa [D] using (interpolationDegreeGate_homogeneous (q := q) (ell := 0) hH)
    change tr (g * D (T^i)) = _
    rw [hD, show g*T^i = T^(q-1-j+i)*interpolationDelta^(q-1) by
      dsimp only [g]
      rw [pow_add]
      ac_rfl, closedPolynomialTrace_basis p e i j hi hj]
    split <;> rfl

/-- Exact trace sections on the closed vertex local ring. -/
theorem interpolationClosedRing_exact_traceSections (p e j : ℕ) [Fact p.Prime]
    (hj : j<p^e) :
    let t := interpolationCoefficientParameter p
    ∃ φ : InterpolationClosedRing p →+ InterpolationClosedRing p,
      IsFrobeniusInverseLinear (R := InterpolationClosedRing p)
        (M := InterpolationClosedRing p) p e φ ∧
      ∀ i<p^e, φ (interpolationVertexParameter t ^ i) = if i=j then 1 else 0 := by
  let A := InterpolationCoefficientRing p
  let t := interpolationCoefficientParameter p
  let B := interpolationAlgebra t
  let R := InterpolationClosedRing p
  let : ExpChar B p := B.val.toRingHom.expChar Subtype.val_injective p
  obtain ⟨φ,hφ,hw⟩ := interpolationAlgebra_exact_traceSections p e j hj
  refine ⟨localizeFrobeniusInverseLinear (S := R) (M := (interpolationVertex t).primeCompl) hφ,
    isFrobeniusInverseLinear_localize hφ, ?_⟩
  intro i hi
  change localizeFrobeniusInverseLinear (S := R) (M := (interpolationVertex t).primeCompl) hφ
    (algebraMap B R (algebraMap A B t)^i) = _
  rw [← map_pow, localizeFrobeniusInverseLinear_algebraMap hφ, hw i hi]
  split <;> simp

end ExactTraces

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.closedRing_finitisticTestIdeal_does_not_localize
#print axioms FRegularity.PaperTests.closedRing_delta_has_no_testExponent
#print axioms FRegularity.PaperTests.closedRing_exists_nonzero_proper_compatible
#print axioms FRegularity.PaperTests.closedRing_bigTestIntersection_ne_finitistic
#print axioms FRegularity.PaperTests.interpolationClosedRing_exact_traceSections
#print axioms FRegularity.PaperTests.memTightClosure_iff_all_exponents

