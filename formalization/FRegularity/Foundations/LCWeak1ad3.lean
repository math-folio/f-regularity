module

public import FRegularity.Foundations.FRegularity
public import FRegularity.Upstream.AdicNoetherian
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.LocalRing

/-!
# Hochster's Epilogue, Question 3, second part

A gap at one principal localization of a weakly F-regular local domain
gives a primary cyclic counterexample with one-dimensional support.
The general reduction is independent of the literature input on completion.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace LCWeak1ad3

open FRegularity IsLocalRing

variable {R : Type} [CommRing R]

section Curve

variable [IsLocalRing R] [IsNoetherianRing R]

/-- In the local domain obtained after contraction, every nonzero prime contains
the parameter. Every nonzero nonunit belongs to a minimal prime over that
parameter, by the principal ideal theorem. Then use finite prime avoidance. -/
theorem dimension_one [IsDomain R] {t : R} (ht : t ∈ maximalIdeal R) (ht0 : t ≠ 0)
    (hall : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ → t ∈ Q) : ringKrullDim R = 1 :=
  let L : Ideal R := Ideal.span {t}
  have heightL : L.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ht0) ht
  have cover : ∀ x ∈ maximalIdeal R, ∃ Q ∈ L.minimalPrimes, x ∈ Q :=
    fun x hx ↦
      open Classical in
      if h : x = 0 then
        let ⟨Q, hQ⟩ := L.nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp ht)
        ⟨Q, hQ, h.symm ▸ Q.zero_mem⟩
      else
        let ⟨Q, hQ⟩ := (Ideal.span {x}).nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp hx)
        letI : Q.IsPrime := hQ.isPrime
        have hxQ : x ∈ Q := hQ.le (Ideal.mem_span_singleton_self x)
        have htQ : t ∈ Q := hall Q hQ.isPrime
          (fun he ↦ h (Ideal.mem_bot.mp (he ▸ hxQ)))
        have hh := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hQ
        ⟨Q, Ideal.mem_minimalPrimes_of_height_le
          ((Ideal.span_singleton_le_iff_mem Q).mpr htQ) (hh.trans_eq heightL.symm), hxQ⟩
  have fin := L.finite_minimalPrimes_of_isNoetherianRing
  have hunion : (maximalIdeal R : Set R) ⊆ ⋃ Q ∈ fin.toFinset, (Q : Set R) :=
    fun x hx ↦
      let ⟨Q, hQ, hxQ⟩ := cover x hx
      Set.mem_iUnion₂.mpr ⟨Q, fin.mem_toFinset.mpr hQ, hxQ⟩
  let ⟨_, hQ, hmQ⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
    (fun _ h _ _ ↦ (fin.mem_toFinset.mp h).isPrime)).mp hunion
  have hm : maximalIdeal R ∈ L.minimalPrimes :=
    let h := fin.mem_toFinset.mp hQ
    (le_antisymm (le_maximalIdeal h.isPrime.ne_top) hmQ) ▸ h
  have hheight : (maximalIdeal R).height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes L _ hm)
    (heightL.ge.trans (Ideal.height_mono hm.le))
  maximalIdeal_height_eq_ringKrullDim.symm.trans
    ((congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞)) hheight).trans WithBot.coe_one)

/-- Choose a closed point of D(t) containing (I : x). The closed point
condition is maximal disjointness from the powers of t in the original ring. -/
theorem detecting_prime {I : Ideal R} {t x : R} (ht : t ∈ maximalIdeal R)
    (hne : ∀ n : ℕ, t ^ n * x ∉ I) :
    ∃ P : Ideal R, P.IsPrime ∧ t ∉ P ∧ I.colon {x} ≤ P ∧ ringKrullDim (R ⧸ P) = 1 :=
  let C := I.colon {x}
  let S := Submonoid.powers t
  let avoids (P : Ideal R) := Disjoint (P : Set R) (S : Set R)
  have hc : avoids C := Set.disjoint_left.mpr
    (fun _ hy ⟨n, h⟩ ↦ hne n (Submodule.mem_colon_singleton.mp (Eq.mpr (congrArg (· ∈ C) h) hy)))
  let ⟨P, ⟨hle, ha⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherianRing R)
      {P : Ideal R | C ≤ P ∧ avoids P} ⟨C, le_rfl, hc⟩
  have hbad (Q : Ideal R) (hQ : P < Q) : ¬avoids Q :=
    fun h ↦ hmax Q ⟨hle.trans hQ.le, h⟩ hQ
  letI hp : Ideal.IsPrime P := Ideal.isPrime_of_maximally_disjoint P S ha hbad
  have htP : t ∉ P := fun h ↦ Set.disjoint_left.mp ha h (Submonoid.mem_powers t)
  let π := Ideal.Quotient.mk P
  letI : IsLocalRing (R ⧸ P) := .of_surjective' π Ideal.Quotient.mk_surjective
  have htπ : π t ∈ maximalIdeal (R ⧸ P) :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective ▸ Ideal.mem_map_of_mem π ht
  have hall (Q : Ideal (R ⧸ P)) (_hQ : Q.IsPrime) (hneQ : Q ≠ ⊥) : π t ∈ Q :=
    have hle' : P ≤ Q.comap π := Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap π)
    have hlt : P < Q.comap π := lt_of_le_of_ne hle' (fun he ↦ hneQ
      ((Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective Q).symm.trans
        ((congrArg (Ideal.map π) he.symm).trans (Ideal.map_quotient_self P))))
    let ⟨_, hy, n, h⟩ := Set.not_disjoint_iff.mp (hbad _ hlt)
    show t ∈ Q.comap π from (Ideal.IsPrime.comap π).mem_of_pow_mem n (Eq.mpr (congrArg (· ∈ Q.comap π) h) hy)
  ⟨P, hp, htP, hle, dimension_one htπ (mt Ideal.Quotient.eq_zero_iff_mem.mp htP) hall⟩

/-- Thicken the ideal in a local ring once, before choosing a Frobenius exponent. -/
theorem thicken {L : Ideal R} {z : R} (hz : z ∉ L) :
    ∃ K : Ideal R, L ≤ K ∧ z ∉ K ∧ K.radical = maximalIdeal R :=
  let π := Ideal.Quotient.mk L
  let m := maximalIdeal R
  have exists_power : ∃ n : ℕ, z ∉ L ⊔ m ^ n :=
    Classical.byContradiction fun h ↦
      have hall (n : ℕ) : z ∈ L ⊔ m ^ n := Classical.byContradiction fun hn ↦ h ⟨n, hn⟩
      have hpow (n : ℕ) : π z ∈ (m ^ n • ⊤ : Submodule R (R ⧸ L)) := by
        simpa only [π, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
          Ideal.Quotient.algebraMap_eq, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
          using Ideal.mem_map_of_mem π (hall n)
      have hinf := (Submodule.mem_iInf _).mpr hpow
      have hzero := m.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ L)
        (maximalIdeal.isMaximal R).ne_top
      hz (Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot R).mp (hzero ▸ hinf)))
  let ⟨n, hn⟩ := exists_power
  let K := L ⊔ m ^ n
  have htop : K ≠ ⊤ := fun e ↦ hn (show z ∈ K from e.symm ▸ Submodule.mem_top)
  have hle : m ≤ K.radical := fun _ hy ↦
    Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_sup_right (Ideal.pow_mem_pow hy n)⟩
  ⟨K, le_sup_left, hn, ((maximalIdeal.isMaximal R).eq_of_le
    (mt Ideal.radical_eq_top.mp htop) hle).symm⟩

omit [IsLocalRing R] in
/-- In the local ring at the detecting prime, add a power of its maximal
ideal and contract. The enlarged ideal still excludes all t^n x. -/
theorem primary_thickening {P I : Ideal R} [P.IsPrime] {t x : R}
    (htP : t ∉ P) (hle : I.colon {x} ≤ P) :
    ∃ J : Ideal R, I ≤ J ∧ J.IsPrimary ∧ J.radical = P ∧ ∀ n : ℕ, t ^ n * x ∉ J :=
  let A := Localization.AtPrime P
  let f := algebraMap R A
  have hx : f x ∉ I.map f :=
    fun h ↦
      let ⟨_, hs, hmem⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A I x).mp h
      hs (hle (Submodule.mem_colon_singleton.mpr hmem))
  let ⟨K, hIK, hK, hrad⟩ := thicken hx
  let J := K.comap f
  have hprimary : J.IsPrimary := (Ideal.isPrimary_of_isMaximal_radical
    (hrad.symm ▸ maximalIdeal.isMaximal A : K.radical.IsMaximal)).comap f
  have hradJ : J.radical = P :=
    (Ideal.comap_radical f K).symm.trans ((congrArg (Ideal.comap f) hrad).trans
      (IsLocalization.AtPrime.under_maximalIdeal A P))
  have excludes (n : ℕ) (hmem : t ^ n * x ∈ J) : False :=
    have hmem' : x * t ^ n ∈ J := mul_comm (t ^ n) x ▸ hmem
    have hpow : t ^ n ∈ J.radical := ((Ideal.isPrimary_iff.mp hprimary).2 hmem').resolve_left hK
    htP (Ideal.IsPrime.mem_of_pow_mem inferInstance n (hradJ ▸ hpow))
  ⟨J, Ideal.map_le_iff_le_comap.mp hIK, hprimary, hradJ, excludes⟩

omit [IsNoetherianRing R] in
/-- The parameter has maximal-ideal-primary image modulo P. -/
theorem radical_of_parameter {P K : Ideal R} [P.IsPrime] {t : R} (htP : t ∉ P)
    (hd : ringKrullDim (R ⧸ P) = 1) (hP : P ≤ K.radical) (ht : t ∈ K.radical) :
    maximalIdeal R ≤ K.radical :=
  let π := Ideal.Quotient.mk P
  letI : IsLocalRing (R ⧸ P) := .of_surjective' π Ideal.Quotient.mk_surjective
  have h : maximalIdeal (R ⧸ P) ≤ (Ideal.span {π t}).radical :=
    (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hd).2 (π t)
      (mt Ideal.Quotient.eq_zero_iff_mem.mp htP)
  have hK : (K.radical.map π).comap π = K.radical := Ideal.comap_map_mk hP
  have hle : Ideal.span {π t} ≤ K.radical.map π :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem π ht)
  have hm : maximalIdeal R ≤ ((K.radical.map π).radical).comap π :=
    Ideal.map_le_iff_le_comap.mp
      ((map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective).trans_le
        (h.trans (Ideal.radical_mono hle)))
  hm.trans_eq ((Ideal.comap_radical π _).trans
    ((congrArg Ideal.radical hK).trans (Ideal.radical_idem K)))

end Curve

section Frobenius

variable {p : ℕ} [ExpChar R p]

theorem iterated (J : Ideal R) (p a b : ℕ) [ExpChar R p] :
    frobeniusPower p a (frobeniusPower p b J) = frobeniusPower p (a + b) J :=
  (Ideal.map_map (iterateFrobenius R p b) (iterateFrobenius R p a)).trans
    (congrArg J.map (iterateFrobenius_add R p a b).symm)

/-- All ideals of a weakly F-regular domain are Frobenius closed. -/
theorem frobenius_closed [IsDomain R] {J : Ideal R} {y : R} {e : ℕ}
    (hw : WeaklyFRegular p R) (hy : y ^ (p ^ e) ∈ frobeniusPower p e J) : y ∈ J :=
  hw J y ⟨1, one_ne_zero, e, fun a ha ↦
    have h := Ideal.mem_map_of_mem (iterateFrobenius R p (a - e)) hy
    have heq : frobeniusPower p (a - e) (frobeniusPower p e J) = frobeniusPower p a J :=
      (iterated J p _ _).trans (congrArg (fun n ↦ frobeniusPower p n J) (Nat.sub_add_cancel ha))
    have hp : (y ^ (p ^ e)) ^ (p ^ (a - e)) = 1 * y ^ (p ^ a) := by
      simp only [← pow_mul, ← pow_add, Nat.add_sub_of_le ha, one_mul]
    show 1 * y ^ (p ^ a) ∈ frobeniusPower p a J from
      hp ▸ heq ▸ (show (y ^ (p ^ e)) ^ (p ^ (a - e)) ∈
        frobeniusPower p (a - e) (frobeniusPower p e J) from h)⟩

/-- For a fixed multiplier, membership at a later exponent forces membership
at every earlier exponent. The multiplier is first raised to the same power. -/
theorem descend [IsDomain R] {J : Ideal R} {y δ : R} {a e : ℕ}
    (hw : WeaklyFRegular p R) (hp : 0 < p) (ha : a ≤ e)
    (he : δ * y ^ (p ^ e) ∈ frobeniusPower p e J) :
    δ * y ^ (p ^ a) ∈ frobeniusPower p a J :=
  have hdvd : δ * y ^ (p ^ e) ∣ (δ * y ^ (p ^ a)) ^ (p ^ (e - a)) := by
    simpa only [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le ha] using
      (mul_dvd_mul (dvd_pow_self δ (pow_ne_zero (e - a) hp.ne'))
        (dvd_refl (y ^ (p ^ e))) :
        δ * y ^ (p ^ e) ∣ δ ^ (p ^ (e - a)) * y ^ (p ^ e))
  have hmem := (frobeniusPower p e J).mem_of_dvd hdvd he
  have heq : frobeniusPower p (e - a) (frobeniusPower p a J) = frobeniusPower p e J :=
    (iterated J p _ _).trans (congrArg (fun n ↦ frobeniusPower p n J) (Nat.sub_add_cancel ha))
  frobenius_closed hw (heq.symm ▸ hmem : (δ * y ^ (p ^ a)) ^ (p ^ (e - a)) ∈
    frobeniusPower p (e - a) (frobeniusPower p a J))

/-- In particular, the obstructions obtained below occur at *every*
sufficiently large Frobenius exponent for each fixed b. -/
theorem eventual_nonmembership [IsDomain R] {J : Ideal R} {y δ : R}
    (hw : WeaklyFRegular p R) (hp : 0 < p) (hδ : δ ≠ 0) (hy : y ∉ J) :
    ∃ N : ℕ, ∀ e ≥ N, δ * y ^ (p ^ e) ∉ frobeniusPower p e J :=
  have h : ∃ a : ℕ, δ * y ^ (p ^ a) ∉ frobeniusPower p a J :=
    Classical.byContradiction fun h ↦ hy (hw J y ⟨δ, hδ, 0, fun e _ ↦
      Classical.byContradiction fun he ↦ h ⟨e, he⟩⟩)
  let ⟨a, ha⟩ := h
  ⟨a, fun _ he hmem ↦ ha (descend hw hp he hmem)⟩

variable [IsLocalRing R]

/-- The class belongs to H⁰ at the maximal ideal. -/
@[expose] def InH0 {K : Ideal R} (z : R ⧸ K) : Prop :=
  ∃ n : ℕ, ∀ r ∈ maximalIdeal R ^ n, r • z = 0

/-- The original linear annihilation bound for the fixed cyclic module R/J. -/
@[expose] def LC (p : ℕ) [ExpChar R p] (J : Ideal R) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ (e : ℕ) (z : R ⧸ frobeniusPower p e J), InH0 z →
    ∀ r ∈ maximalIdeal R ^ (b * p ^ e), r • z = 0

/-- Even a single fixed parameter and a single family of classes suffice. -/
@[expose] def Detects (p : ℕ) [ExpChar R p] (J : Ideal R) (t δ x : R) : Prop :=
  t ∈ maximalIdeal R ∧ t ∉ J.radical ∧ δ ≠ 0 ∧
  (∀ e : ℕ, InH0 (Ideal.Quotient.mk (frobeniusPower p e J) (δ * x ^ (p ^ e)))) ∧
  ∀ b : ℕ, ∃ N : ℕ, ∀ e ≥ N,
    t ^ (b * p ^ e) • Ideal.Quotient.mk (frobeniusPower p e J) (δ * x ^ (p ^ e)) ≠ 0

theorem Detects.not_lc {J : Ideal R} {t δ x : R} (h : Detects p J t δ x) : ¬ LC p J :=
  fun ⟨b, _, hall⟩ ↦
    let ⟨N, hN⟩ := h.2.2.2.2 b
    hN N le_rfl (hall N _ (h.2.2.2.1 N) _ (Ideal.pow_mem_pow h.1 _))

omit [IsLocalRing R] in
theorem smul_mk_zero {K : Ideal R} {r z : R} :
    r • Ideal.Quotient.mk K z = 0 ↔ r * z ∈ K := by
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]

variable [IsNoetherianRing R]

/-- A t-power annihilator together with the one-dimensional support gives
maximal-ideal-power torsion. The annihilating power here can depend on e. -/
theorem inH0_of_parameter_torsion {P J : Ideal R} [P.IsPrime] {t z : R} {e n : ℕ}
    (htP : t ∉ P) (hd : ringKrullDim (R ⧸ P) = 1) (hJ : J.radical = P)
    (hz : t ^ n * z ∈ frobeniusPower p e J) :
    InH0 (Ideal.Quotient.mk (frobeniusPower p e J) z) :=
  let F := frobeniusPower p e J
  let K := F.colon {z}
  have hle : J ≤ K.radical :=
    fun _ ha ↦ Ideal.mem_radical_iff.mpr ⟨p ^ e, Submodule.mem_colon_singleton.mpr
      (F.mul_mem_right z (Ideal.mem_map_of_mem (iterateFrobenius R p e) ha))⟩
  have hP : P ≤ K.radical := hJ.ge.trans (Ideal.radical_le_radical_iff.mpr hle)
  have ht : t ∈ K.radical :=
    Ideal.mem_radical_iff.mpr ⟨n, Submodule.mem_colon_singleton.mpr hz⟩
  have hr := radical_of_parameter htP hd hP ht
  let ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr
    (maximalIdeal R).fg_of_isNoetherianRing
  ⟨m, fun _ ha ↦ smul_mk_zero.mpr (Submodule.mem_colon_singleton.mp (hm ha))⟩

/-- The algebraic reduction from nonuniform denominators. No completion
assumption or test element theorem occurs in this result. -/
theorem of_denominators [IsDomain R] {I : Ideal R} {t δ x : R}
    (hw : WeaklyFRegular p R) (hp : 0 < p) (ht : t ∈ maximalIdeal R) (hδ : δ ≠ 0)
    (hne : ∀ n : ℕ, t ^ n * x ∉ I)
    (hin : ∀ e : ℕ, ∃ n : ℕ, t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) :
    ∃ P J : Ideal R, P.IsPrime ∧ J.IsPrimary ∧ J.radical = P ∧
      ringKrullDim (R ⧸ P) = 1 ∧ I ≤ J ∧ Detects p J t δ x ∧ ¬ LC p J :=
  let ⟨P, hP, htP, hle, hd⟩ := detecting_prime ht hne
  let ⟨J, hIJ, hJ, hr, hnot⟩ := primary_thickening htP hle
  have torsion (e : ℕ) :
      InH0 (Ideal.Quotient.mk (frobeniusPower p e J) (δ * x ^ (p ^ e))) :=
    let ⟨n, hn⟩ := hin e
    inH0_of_parameter_torsion (n := n) htP hd hr (Ideal.map_mono hIJ
      (mul_assoc (t ^ n) δ (x ^ (p ^ e)) ▸ hn))
  have detect : Detects p J t δ x :=
    ⟨ht, hr.symm ▸ htP, hδ, torsion, fun b ↦
      let ⟨N, hN⟩ := eventual_nonmembership hw hp hδ (hnot b)
      ⟨N, fun e he h ↦
        have eq : δ * (t ^ b * x) ^ (p ^ e) = t ^ (b * p ^ e) * (δ * x ^ (p ^ e)) := by
          rw [mul_pow, ← pow_mul, mul_left_comm]
        hN e he (eq.symm ▸ smul_mk_zero.mp h)⟩⟩
  ⟨P, J, hP, hJ, hr, hd, hIJ, detect, detect.not_lc⟩

end Frobenius

section Transport

/-- Only ordinary ideal membership and nonmembership are transported.
No base change formula for tight closure is needed. -/
theorem base_change {S : Type} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    {p : ℕ} [ExpChar R p] [ExpChar S p] {t δ x : R} {I : Ideal R}
    (hne : ∀ n : ℕ, t ^ n * x ∉ I)
    (hin : ∀ e : ℕ, ∃ n : ℕ, t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) :
    let f := algebraMap R S
    (∀ n : ℕ, f t ^ n * f x ∉ I.map f) ∧
    (∀ e : ℕ, ∃ n : ℕ, f t ^ n * f δ * f x ^ (p ^ e) ∈ frobeniusPower p e (I.map f)) :=
  let f := algebraMap R S
  have nonmem (n : ℕ) (h : f t ^ n * f x ∈ I.map f) : False :=
    have heq : f (t ^ n * x) = f t ^ n * f x := by simp only [map_mul, map_pow]
    have hh : t ^ n * x ∈ (I.map f).comap f := show f (t ^ n * x) ∈ I.map f from heq.symm ▸ h
    hne n ((I.comap_map_eq_self_of_faithfullyFlat (B := S)) ▸ hh)
  have eq (e : ℕ) : (frobeniusPower p e I).map f = frobeniusPower p e (I.map f) :=
    (Ideal.map_map (iterateFrobenius R p e) f).trans
      ((congrArg I.map (f.iterateFrobenius_comm p e)).trans (Ideal.map_map f _).symm)
  ⟨nonmem, fun e ↦
    let ⟨n, hn⟩ := hin e
    ⟨n, by simpa only [map_mul, map_pow, eq e] using Ideal.mem_map_of_mem f hn⟩⟩

/-- Package exactly the local ring, prime, primary ideal, dimension, and
failure of the bound. The existence of the family of classes is stronger. -/
@[expose] def Example (p : ℕ) (R : Type) [CommRing R] [IsLocalRing R] [ExpChar R p] : Prop :=
  WeaklyFRegular p R ∧ ∃ P J : Ideal R, P.IsPrime ∧ J.IsPrimary ∧ J.radical = P ∧
    ringKrullDim (R ⧸ P) = 1 ∧ (∃ t δ x : R, Detects p J t δ x) ∧ ¬ LC p J

theorem example_of_denominators [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    {p : ℕ} [ExpChar R p] {I : Ideal R} {t δ x : R} (hw : WeaklyFRegular p R) (hp : 0 < p)
    (ht : t ∈ maximalIdeal R) (hδ : δ ≠ 0) (hne : ∀ n : ℕ, t ^ n * x ∉ I)
    (hin : ∀ e : ℕ, ∃ n : ℕ, t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) : Example p R :=
  let ⟨P, J, hP, hJ, hr, hd, _, h, hfail⟩ := of_denominators hw hp ht hδ hne hin
  ⟨hw, P, J, hP, hJ, hr, hd, ⟨t, δ, x, h⟩, hfail⟩

end Transport

section Application

variable (p : ℕ) [Fact p.Prime]

set_option backward.isDefEq.respectTransparency false in
/-- Before completion the same failure already follows from the existing
interpolation proof using only the standard axioms. -/
theorem before_completion :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R)
      (_ : IsNoetherianRing R) (_ : ExpChar R p),
      CharP R p ∧ HasPrimeFieldPresentation p R ∧ Example p R :=
  let R := InterpolationClosedRing p
  letI := isNoetherianRing_interpolationVertexRing p
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (expChar_prime_iff R (Fact.out : p.Prime)).mp inferInstance,
    interpolationClosedRing_essFiniteType p,
    example_of_denominators (R := R) (interpolationClosedRing_weaklyFRegular p)
      (Fact.out : p.Prime).pos
      (interpolationVertexParameter_mem_maximalIdeal
        (interpolationCoefficientParameter_mem_maximalIdeal p))
      (interpolationVertexWitness_ne_zero (interpolationCoefficientParameter p))
      (interpolationClosedRing_nonmem p)
      (interpolationClosedRing_pow_mul_mem_frobeniusPower p)⟩

abbrev Completion (R : Type) [CommRing R] [IsLocalRing R] :=
  AdicCompletion (maximalIdeal R) R

/-- The sole literature input, specialized to the maximal-ideal completion
of a local domain essentially of finite type over 𝔽_p.
Such a ring is excellent (Stacks 07QU, 07QW). Apply Hochster–Huneke,
*F-regularity, test elements, and smooth base change*, Trans. AMS 346 (1994),
Corollary 7.28, then Theorem 3.4(c) for normality of the complete local ring.
In a domain their 3.1–3.2 agree with the nonzero multiplier definition used here. -/
axiom Literature.hh_completion [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [ExpChar R p] [ExpChar (Completion R) p] (hchar : CharP R p)
    (hft : HasPrimeFieldPresentation p R) (hw : WeaklyFRegular p R) :
    IsDomain (Completion R) ∧ WeaklyFRegular p (Completion R)

/-- The completed version of the reduction. Faithful flatness is used for
ordinary nonmembership, and the literature input only for the ambient ring. -/
theorem after_completion [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [ExpChar R p] {I : Ideal R} {t δ x : R} (hchar : CharP R p)
    (hft : HasPrimeFieldPresentation p R) (hw : WeaklyFRegular p R)
    (ht : t ∈ maximalIdeal R) (hδ : δ ≠ 0) (hne : ∀ n : ℕ, t ^ n * x ∉ I)
    (hin : ∀ e : ℕ, ∃ n : ℕ, t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) :
    ∃ _ : ExpChar (Completion R) p, CharP (Completion R) p ∧
      IsDomain (Completion R) ∧ Example p (Completion R) :=
  let T := Completion R
  let f := algebraMap R T
  letI : Module.FaithfullyFlat R T := .of_flat_of_isLocalHom
  have hinj : Function.Injective f := AdicCompletion.of_injective (maximalIdeal R) R
  letI : ExpChar T p := expChar_of_injective_algebraMap hinj p
  let ⟨hdom, hwT⟩ := Literature.hh_completion p hchar hft hw
  have htT : f t ∈ maximalIdeal T :=
    AdicCompletion.maximalIdeal_eq_map.ge (Ideal.mem_map_of_mem f ht)
  have hδT : f δ ≠ 0 := (map_ne_zero_iff f hinj).mpr hδ
  let ⟨hneT, hinT⟩ := base_change (S := T) hne hin
  ⟨inferInstance, (expChar_prime_iff T (Fact.out : p.Prime)).mp inferInstance, hdom,
    example_of_denominators hwT (Fact.out : p.Prime).pos htT hδT hneT hinT⟩

set_option backward.isDefEq.respectTransparency false in
/-- Negative answer to Hochster, Epilogue Q3, even with all the restrictions
in the second part, for each prime characteristic. -/
theorem counterexample :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsLocalRing T)
      (_ : IsNoetherianRing T) (_ : ExpChar T p),
      CharP T p ∧ IsAdicComplete (maximalIdeal T) T ∧ Example p T :=
  let R := InterpolationClosedRing p
  letI := isNoetherianRing_interpolationVertexRing p
  let ⟨hExp, hchar, hdom, hex⟩ := after_completion p (R := R)
    ((expChar_prime_iff R (Fact.out : p.Prime)).mp inferInstance)
    (interpolationClosedRing_essFiniteType p) (interpolationClosedRing_weaklyFRegular p)
    (interpolationVertexParameter_mem_maximalIdeal
      (interpolationCoefficientParameter_mem_maximalIdeal p))
    (interpolationVertexWitness_ne_zero (interpolationCoefficientParameter p))
    (interpolationClosedRing_nonmem p)
    (interpolationClosedRing_pow_mul_mem_frobeniusPower p)
  ⟨Completion R, inferInstance, hdom, inferInstance, inferInstance, hExp,
    hchar, inferInstance, hex⟩

end Application

end LCWeak1ad3
