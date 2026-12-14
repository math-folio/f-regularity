module

public import FRegularity.TestIdeals.FRegPaperTests

/-! Further ideal-theoretic reductions for the exact test-ideal identities. -/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

namespace FRegularity.PaperTests

universe u
variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p]
section CompatibleLocalization
universe v w
variable {S : Type v} [CommRing S] [Algebra R S]
variable (M : Submonoid R) [IsLocalization M S]

omit [ExpChar R p] in
/-- A common denominator for all values of a map from a finite module. -/
theorem clear_linear_at_monoid (hi : Function.Injective (algebraMap R S))
    {V : Type w} [AddCommGroup V] [Module R V] [Module.Finite R V] (φ : V →ₗ[R] S) :
    ∃ (c : M) (ψ : V →ₗ[R] R),
      ∀ x, algebraMap R S (ψ x) = algebraMap R S (c:R) * φ x := by
  classical
  let f := algebraMap R S
  have denom (m : V) : ∃ c : M, ∃ a : R, f a = f (c:R) * φ m := by
    obtain ⟨⟨a,c⟩,hc⟩ := IsLocalization.surj M (φ m)
    exact ⟨c,a,hc.symm.trans (mul_comm _ _)⟩
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := V)
  let s (m : V) : M := (denom m).choose
  let c : M := ∏ m ∈ t, s m
  let g := (c:R) • φ
  have gen (m : V) (hm : m ∈ t) : ∃ a, f a = g m := by
    obtain ⟨a, ha⟩ := (denom m).choose_spec
    let k : M := ∏ x ∈ t.erase m, s x
    have hc : k * s m = c := Finset.prod_erase_mul t s hm
    refine ⟨(k:R)*a, ?_⟩
    change f ((k:R)*a) = (c:R) • φ m
    rw [map_mul, ha]
    change f (k:R) * (f (s m:R) * φ m) = (c:R) • φ m
    rw [← mul_assoc, ← map_mul]
    change f ((k * s m : M) : R) * φ m = (c:R) • φ m
    rw [hc, Algebra.smul_def]
  let a := Algebra.linearMap R S
  have hall : LinearMap.range g ≤ LinearMap.range a :=
    LinearMap.range_le_iff_comap.mpr (top_unique (ht ▸ Submodule.span_le.mpr (fun m hm => gen m hm)))
  let ψ := (LinearEquiv.ofInjective a hi).symm.toLinearMap.comp
    (g.codRestrict _ (fun m => hall ⟨m,rfl⟩))
  refine ⟨c,ψ,fun x => ?_⟩
  have hp : f (ψ x) = g x := congrArg Subtype.val
    ((LinearEquiv.ofInjective a hi).apply_symm_apply ⟨g x, hall ⟨x,rfl⟩⟩)
  exact hp.trans (Algebra.smul_def _ _)

/-- For finite Frobenius, compatibility passes to arbitrary localizations
whose map is injective. -/
theorem compatible_map_localization (N : Submonoid R) [IsLocalization N S] [ExpChar S p]
    (hi : Function.Injective (algebraMap R S)) (hf : (frobenius R p).Finite)
    {H : Ideal R} (hH : Compatible p H) :
    Compatible p (H.map (algebraMap R S)) := by
  intro e he φ hφ z hz
  let f := algebraMap R S
  have hval (r a : R) : φ (f (r^(p^e)*a)) = r • φ (f a) := by
    rw [map_mul, map_pow, hφ]
    exact (Algebra.smul_def r (φ (f a))).symm
  let L : FrobeniusSpace p e R →ₗ[R] S :=
    { toFun := fun z => φ (f z)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r a => hval r a }
  let : Module.Finite R (FrobeniusSpace p e R) := finite_iterate hf e
  obtain ⟨c,L',hL'⟩ := clear_linear_at_monoid N hi L
  let ψ := L'.toAddMonoidHom.comp (pushF p e)
  have hψ : IsFrobeniusInverseLinear p e ψ := by
    intro a b
    change L' (pushF p e (a^(p^e)*b)) = a • L' (pushF p e b)
    rw [pushF_smul,map_smul]
  obtain ⟨⟨a,s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff N S).mp hz
  let q := p^e
  let r := (s:R)^(q-1) * (a:R)
  have hr : r∈H := H.mul_mem_left _ a.property
  have hfraction : f r = (f (s:R))^q*z := by
    change f ((s:R)^(q-1)*(a:R)) = _
    rw [map_mul, map_pow, ← hs, mul_comm z, ← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_of_lt (expChar_pow_pos R p e))]
  have hcalc : f (ψ r) = f (c:R) * (f (s:R)*φ z) := by
    change f (L' (pushF p e r)) = _
    exact (hL' (pushF p e r)).trans (by
      change f (c:R) * φ (f r) = _
      rw [hfraction, hφ, smul_eq_mul])
  apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S s)).mp
  apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S c)).mp
  exact hcalc ▸ Ideal.mem_map_of_mem f (hH e he ψ hψ r hr)

end CompatibleLocalization

section OneElement

omit [ExpChar R p] in
/-- An approximate unit detected modulo a proper compatible ideal in a local ring
can be turned into an exact coefficient splitting without changing the exponent. -/
theorem splitting_of_unit_times_parameter [IsLocalRing R] {P : Ideal R}
    (hP : P ≤ IsLocalRing.maximalIdeal R) (hc : Compatible p P)
    {t d : R} (u : Rˣ) {i e : ℕ} (he : 0 < e)
    (hd : d - (u:R)*t^i ∈ P)
    {ψ : R →+ R} (hψ : IsFrobeniusInverseLinear p e ψ) (h1 : ψ (t^i)=1) :
    ∃ φ : R →+ R, IsFrobeniusInverseLinear p e φ ∧ φ d=1 := by
  let a : R := ((u⁻¹ : Rˣ) : R)
  have ha : a * d - t^i ∈ P := by
    have hh : a * (d - (u:R)*t^i) = a*d-t^i := by
      rw [mul_sub, ← mul_assoc]
      simp [a]
    rw [← hh]
    exact P.mul_mem_left a hd
  have hb : ψ (a*d) - 1 ∈ IsLocalRing.maximalIdeal R := by
    rw [← h1, ← map_sub]
    exact hP (hc e he ψ hψ _ ha)
  have hu : IsUnit (ψ (a*d)) := by
    have hz := (IsLocalRing.residue_eq_zero_iff _).mpr hb
    rw [map_sub, map_one, sub_eq_zero] at hz
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hz.trans_ne one_ne_zero)
  obtain ⟨v,hv⟩ := hu
  let b : R := ((v⁻¹ : Rˣ) : R)
  let φ := (AddMonoidHom.mulLeft b).comp (ψ.comp (AddMonoidHom.mulLeft a))
  refine ⟨φ, ?_, ?_⟩
  · intro r z
    change b * ψ (a * (r^(p^e)*z)) = r * (b*ψ (a*z))
    rw [show a*(r^(p^e)*z)=r^(p^e)*(a*z) by ac_rfl, hψ, smul_eq_mul]
    ac_rfl
  · change b * ψ (a*d) = 1
    rw [← hv]
    simp [b]

/-- The residue condition gives a single exponent bound valid for all ideals. -/
theorem all_ideals_test_of_unit_times_parameter [IsLocalRing R] {P : Ideal R}
    (hp : 1<p) (hP : P ≤ IsLocalRing.maximalIdeal R) (hc : Compatible p P)
    {t d : R} (u : Rˣ) {i : ℕ} (hd : d - (u:R)*t^i ∈ P)
    (traceAt : ∀ e : ℕ, i<p^e → ∃ ψ : R →+ R,
      IsFrobeniusInverseLinear p e ψ ∧ ψ (t^i) = 1) :
    ∀ e ≥ i+1, ∀ (I : Ideal R) (z : R),
      d*z^(p^e) ∈ frobeniusPower p e I → z ∈ I := by
  intro e he I z hz
  have hei : i<e := lt_of_lt_of_le (Nat.lt_succ_self i) he
  obtain ⟨ψ,hψ,h1⟩ := traceAt e (hei.trans (Nat.lt_pow_self hp))
  obtain ⟨φ,hφ,h1'⟩ := splitting_of_unit_times_parameter hP hc u
    (Nat.zero_lt_of_lt hei) hd hψ h1
  exact membership_of_splitting hφ h1' hz

end OneElement

/-- A normalized Frobenius section exhibits the original coefficient as
a nonzero member of every cofinal compatible coefficient hull. -/
theorem coefficientHull_nonzero_of_splitOne
    (splitOne : ∀ e : ℕ, ∃ ψ : R →+ R, IsFrobeniusInverseLinear p e ψ ∧ ψ 1=1)
    (N : ℕ) {d : R} (hd : d ≠ 0) :
    coefficientHull p N d ≠ ⊥ := by
  obtain ⟨ψ,hψ,h1⟩ := splitOne N
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨d, Ideal.subset_span ?_, hd⟩
  refine ⟨N, le_rfl, ψ, hψ, d^(p^N-1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_of_lt (expChar_pow_pos R p N))]
  have hpd : ψ (d^(p^N)) = d := by
    simpa only [mul_one, h1, smul_eq_mul] using hψ d 1
  rw [hpd]

theorem closedRing_coefficientHull_nonzero (p : ℕ) [Fact p.Prime]
    (N : ℕ) {d : InterpolationClosedRing p} (hd : d ≠ 0) :
    coefficientHull p N d ≠ ⊥ := by
  refine coefficientHull_nonzero_of_splitOne ?_ N hd
  intro e
  have hp : 0 < p^e := Nat.pow_pos (Fact.out : p.Prime).pos
  obtain ⟨ψ,hψ,h1⟩ := interpolationClosedRing_exact_traceSections p e 0 hp
  exact ⟨ψ,hψ,by simpa using h1 0 hp⟩

omit [ExpChar R p] in
/-- Exact Frobenius splittings at every positive exponent imply every
compatible ideal is radical. -/
theorem compatible_radical_eq {H : Ideal R} (hH : Compatible p H) (hp : 1<p)
    (splitOne : ∀ e : ℕ, 0 < e → ∃ ψ : R →+ R, IsFrobeniusInverseLinear p e ψ ∧ ψ 1 = 1) :
    H.radical = H := by
  apply le_antisymm ?_ Ideal.le_radical
  intro x hx
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hx
  let e := n+1
  obtain ⟨ψ,hψ,h1⟩ := splitOne e (Nat.succ_pos n)
  have hle : n ≤ p^e := (Nat.le_succ n).trans (Nat.lt_pow_self hp).le
  have hm : x^(p^e)∈H := by
    rw [← Nat.sub_add_cancel hle, pow_add]
    exact H.mul_mem_left _ hn
  have hh := hH e (Nat.succ_pos n) ψ hψ _ hm
  have hs : ψ (x^(p^e)) = x := by simpa only [mul_one, smul_eq_mul, h1] using hψ x 1
  rwa [hs] at hh


/-- A verified least compatible ideal and an opposite tight-closure witness in
a colon suffice to identify the finitistic test ideal exactly. -/
theorem finitisticTestIdeal_eq_of_colon {P I : Ideal R} {z : R}
    (hbig : bigTestIntersection p R = P)
    (nonzero : ∀ N : ℕ, ∀ d : R, d ≠ 0 → coefficientHull p N d ≠ ⊥)
    (hz : memTightClosure p I z) (hcolon : I.colon ({z} : Set R) = P) :
    finitisticTestIdeal p R = P := by
  apply le_antisymm ?_ (hbig ▸ bigTestIntersection_le_finitisticTestIdeal nonzero)
  intro d hd
  have hh := mem_finitisticTestIdeal.mp hd I z hz
  rw [← hcolon]
  exact Submodule.mem_colon_singleton.mpr hh

/-- Coefficients in the all-exponent cleared witness ideal fail the test
exponent property whenever the base ring is weakly regular. -/
theorem not_testExponent_of_mem_clearedWitnessIdeal [IsDomain R]
    {S : Type u} [CommRing S] [Algebra R S] [ExpChar S p] {t : R}
    [IsLocalization.Away t S] {I : Ideal R} {x d : R}
    (hw : WeaklyFRegular p R) (hn : ∀ n : ℕ, t^n*x ∉ I)
    (hd : d ∈ clearedWitnessIdeal (S := S) p I x) (N : ℕ) :
    ¬ IsTestExponent p N d I := by
  intro ht
  have hmm := (mem_clearedWitnessIdeal (S := S) (t := t)).mp hd N
  obtain ⟨z,hz,hbad⟩ := failed_at_exponent_of_cleared hw hn hmm
  exact hbad (ht N le_rfl z hz)

/-- The exact trace sections exhibit the Frobenius space as containing a free
direct summand of rank `p^e`.  The upper bound is a separate assertion. -/
theorem split_frobeniusSpace_of_traceSections (e : ℕ) (t : R)
    (sect : ∀ j<p^e, ∃ ψ : R →+ R, IsFrobeniusInverseLinear p e ψ ∧
      ∀ i<p^e, ψ (t^i) = if i=j then 1 else 0) :
    ∃ F : FrobeniusSpace p e R →ₗ[R] (Fin (p^e) → R),
    ∃ G : (Fin (p^e) → R) →ₗ[R] FrobeniusSpace p e R, F.comp G = LinearMap.id := by
  classical
  let ψ (j : Fin (p^e)) : R →+ R := (sect j j.isLt).choose
  have hψ (j : Fin (p^e)) := (sect j j.isLt).choose_spec.1
  have hb (j : Fin (p^e)) (i : ℕ) (hi : i<p^e) :=
    (sect j j.isLt).choose_spec.2 i hi
  let φ (j : Fin (p^e)) : FrobeniusSpace p e R →ₗ[R] R :=
    { toFun := fun x => ψ j x
      map_add' := fun _ _ => map_add (ψ j) _ _
      map_smul' := fun r x => hψ j r x }
  let F : FrobeniusSpace p e R →ₗ[R] (Fin (p^e) → R) := LinearMap.pi φ
  let G : (Fin (p^e) → R) →ₗ[R] FrobeniusSpace p e R :=
    ∑ j : Fin (p^e), (frobeniusTestMap p e (t^j.val)).comp (LinearMap.proj j)
  refine ⟨F,G,?_⟩
  apply LinearMap.ext
  intro v
  funext j
  have hG (a : Fin (p^e) → R) : G a =
      pushF p e (∑ i : Fin (p^e), a i ^ (p^e) * t^i.val) := by
    simp [G, LinearMap.sum_apply, frobeniusTestMap_apply, map_sum]
  change φ j (G v) = v j
  rw [hG]
  change ψ j (∑ i : Fin (p^e), v i ^ (p^e) * t^i.val) = v j
  rw [map_sum]
  have heval (i : Fin (p^e)) : ψ j (v i ^ (p^e) * t^i.val) = v i * ψ j (t^i.val) :=
    hψ j (v i) (t^i.val)
  simp_rw [heval]
  rw [Finset.sum_eq_single j]
  · rw [hb j j.val j.isLt, ite_eq_left rfl, mul_one]
  · intro i _ hij
    rw [hb j i.val i.isLt, ite_eq_right (fun he => hij (Fin.ext he)), mul_zero]
  · simp


omit [ExpChar R p] in
/-- Universal compatibility also accommodates exponent zero: such a
coefficient map is multiplication by its value at one. -/
theorem compatible_apply_any {H : Ideal R} (hH : Compatible p H)
    (e : ℕ) (φ : R →+ R) (hφ : IsFrobeniusInverseLinear p e φ)
    {x : R} (hx : x∈H) : φ x∈H := by
  cases e with
  | zero =>
      have he : φ x=x*φ 1 := by
        simpa only [pow_zero, pow_one, mul_one, smul_eq_mul] using hφ x 1
      rw [he]
      exact H.mul_mem_right _ hx
  | succ e => exact hH (e+1) (Nat.succ_pos e) φ hφ x hx

section DistinguishedCoefficient
universe v
variable {S : Type v} [CommRing S] [Algebra R S]
/-- For any localization, a compatible ideal containing a nonzero element
contains the image of a distinguished element whenever a base-ring
coefficient map sends every nonzero element to some power of it. -/
theorem compatible_contains_distinguished_localization
    (M : Submonoid R) [IsLocalization M S] (hp : 1<p) {δ : R}
    (splitOne : ∀ e : ℕ, 0<e → ∃ ψ : R →+ R,
      IsFrobeniusInverseLinear p e ψ ∧ ψ 1=1)
    (powerMaps : ∀ d : R, d≠0 → ∃ n e : ℕ, ∃ φ : R →+ R,
      IsFrobeniusInverseLinear p e φ ∧ φ d=δ^n)
    {H : Ideal S} (h0 : H≠⊥) (hH : Compatible p H) :
    algebraMap R S δ ∈ H := by
  let f := algebraMap R S
  obtain ⟨z,hz,hz0⟩ := (Submodule.ne_bot_iff H).mp h0
  obtain ⟨a,s,heq⟩ := IsLocalization.exists_mk'_eq M z
  have ha : a≠0 := IsLocalization.ne_zero_of_mk'_ne_zero (heq.symm ▸ hz0)
  have haf : f a∈H := by
    change algebraMap R S a ∈ H
    rw [← IsLocalization.mk'_spec' S a s, heq]
    exact H.mul_mem_left _ hz
  obtain ⟨n,e,φ,hφ,hev⟩ := powerMaps a ha
  let τ := localizeFrobeniusInverseLinear (S := S) (M := M) hφ
  have hτ := isFrobeniusInverseLinear_localize (S := S) (M := M) hφ
  have h1 := compatible_apply_any hH e τ hτ haf
  change localizeFrobeniusInverseLinear (S := S) (M := M) hφ (f a) ∈ H at h1
  rw [localizeFrobeniusInverseLinear_algebraMap, hev, map_pow] at h1
  have hr := compatible_radical_eq hH hp (fun e he => by
    obtain ⟨ψ,hψ,hψ1⟩ := splitOne e he
    refine ⟨localizeFrobeniusInverseLinear (S := S) (M := M) hψ,
      isFrobeniusInverseLinear_localize (S := S) (M := M) hψ, ?_⟩
    simpa only [map_one, hψ1] using
      (localizeFrobeniusInverseLinear_algebraMap (S := S) (M := M) hψ (1:R)))
  rw [← hr]
  exact Ideal.mem_radical_iff.mpr ⟨n,h1⟩

end DistinguishedCoefficient

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.compatible_map_localization
#print axioms FRegularity.PaperTests.split_frobeniusSpace_of_traceSections
#print axioms FRegularity.PaperTests.all_ideals_test_of_unit_times_parameter

