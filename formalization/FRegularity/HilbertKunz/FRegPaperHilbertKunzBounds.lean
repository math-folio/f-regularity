module

public import FRegularity.HilbertKunz.FRegPaperHilbertKunzGrowth
public import Mathlib.RingTheory.Filtration

/-!
# Polynomial length bounds and uniform control of a principal defect

A parameter ideal with at most four generators bounds the colengths
of its powers by a quartic. Artin--Rees for a regular multiplier and
a telescoping estimate then save one power in the principal defect.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree

variable {R : Type*} [CommRing R]

def colength (I : Ideal R) : ℕ∞ := Module.length R (R ⧸ I)

theorem colength_anti {I J : Ideal R} (h : I ≤ J) : colength J ≤ colength I :=
  Module.length_le_of_surjective (Ideal.Quotient.factorₐ R h).toLinearMap
    (Ideal.Quotient.factor_surjective h)

/-- Multiplication by x on R/I, with its kernel pulled back to R. -/
theorem colength_step (I : Ideal R) (x : R) :
    ∃ K : Ideal R, (∀ a : R, a ∈ K ↔ x * a ∈ I) ∧
      colength I = colength K + colength (I ⊔ Ideal.span {x}) := by
  let μ := (Ideal.Quotient.mkₐ R I).toLinearMap.comp (LinearMap.mul R R x)
  let J := I ⊔ Ideal.span {x}
  have hIJ : I ≤ J := le_sup_left
  let π := (Ideal.Quotient.factorₐ R hIJ).toLinearMap
  have hπ : π.ker = μ.range := by
    ext y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I a) = 0 ↔ _
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hc
      refine ⟨z, ?_⟩
      change Ideal.Quotient.mk I (x*z) = _
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add]
    · rintro ⟨b,hb⟩
      have hb' : Ideal.Quotient.mk J (x*b) = Ideal.Quotient.mk J a :=
        congrArg (Ideal.Quotient.factor hIJ) hb
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← hb']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (J.mul_mem_right b (show x ∈ J from Submodule.mem_sup_right (Ideal.mem_span_singleton_self x)))
  have hs : Function.Surjective π := Ideal.Quotient.factor_surjective hIJ
  have h := Module.length_eq_add_of_exact π.ker.subtype π
    π.ker.subtype_injective hs (LinearMap.exact_subtype_ker_map π)
  rw [hπ, ← μ.quotKerEquivRange.length_eq] at h
  exact ⟨μ.ker,fun a => Ideal.Quotient.eq_zero_iff_mem,h⟩

theorem colength_singleton_pow (W : Ideal R) (x : R) (n : ℕ) :
    colength (W ⊔ Ideal.span {x^n}) ≤ (n : ℕ∞) * colength (W ⊔ Ideal.span {x}) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one, sup_top_eq, Nat.cast_zero, zero_mul]
    exact Module.length_eq_zero.le
  | succ n ih =>
    obtain ⟨K,hK,hstep⟩ := colength_step (W ⊔ Ideal.span {x^(n+1)}) x
    have hle : W ⊔ Ideal.span {x^n} ≤ K := by
      refine sup_le (fun a ha => (hK a).mpr (Submodule.mem_sup_left (W.mul_mem_left x ha))) ?_
      rw [Ideal.span_singleton_le_iff_mem, hK, ← pow_succ']
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [hstep, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((colength_anti hle).trans ih)
      (colength_anti (sup_le_sup_right le_sup_left _))

theorem colength_span_pow (s : Finset R) (n : ℕ) (W : Ideal R) :
    colength (W ⊔ (Ideal.span (s : Set R))^n) ≤
      (n : ℕ∞)^s.card * colength (W ⊔ Ideal.span (s : Set R)) := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    rw [Finset.coe_empty, Ideal.span_empty, Finset.card_empty, pow_zero, one_mul, sup_bot_eq]
    exact colength_anti le_sup_left
  | @insert x s hx ih =>
    let A : Ideal R := Ideal.span {x}
    let B := Ideal.span (s : Set R)
    have hle : B^n ⊔ Ideal.span {x^n} ≤ (A ⊔ B)^n := by
      rw [← Ideal.span_singleton_pow]
      exact sup_le (Ideal.pow_right_mono le_sup_right _) (Ideal.pow_right_mono le_sup_left _)
    rw [Finset.coe_insert, Ideal.span_insert, Finset.card_insert_of_notMem hx, pow_succ',
      mul_assoc]
    refine le_trans (colength_anti (sup_le_sup_left hle W)) ?_
    rw [← sup_assoc]
    refine (colength_singleton_pow (W ⊔ B^n) x n).trans ?_
    rw [sup_right_comm, ← sup_assoc W (Ideal.span {x}) (Ideal.span (s : Set R))]
    exact mul_le_mul_right (ih (W ⊔ A)) _


section Regular
variable [IsNoetherianRing R] [IsDomain R]

/-- Uniform Artin--Rees cancellation. -/
theorem exists_cancel_power (J : Ideal R) {d : R} (hd : d ≠ 0) :
    ∃ c : ℕ, ∀ s : ℕ, ∀ a : R, d * a ∈ J^(s+c) → a ∈ J^s := by
  let D : Ideal R := Ideal.span {d}
  obtain ⟨c,hc⟩ := Ideal.exists_pow_inf_eq_pow_smul J (D : Submodule R R)
  refine ⟨c,fun s a ha => ?_⟩
  have h := hc (s+c) (Nat.le_add_left _ _)
  change J^(s+c) * ⊤ ⊓ D = J^(s+c-c) * (J^c * ⊤ ⊓ D) at h
  rw [Ideal.mul_top, Ideal.mul_top, Nat.add_sub_cancel] at h
  have hmem : d * a ∈ J^(s+c) ⊓ D :=
    ⟨ha,Ideal.mem_span_singleton.mpr (dvd_mul_right d a)⟩
  rw [h] at hmem
  have hmem' : d * a ∈ D * J^s := by
    rw [mul_comm]
    exact Ideal.mul_mono_right inf_le_right hmem
  obtain ⟨b,hb,heq⟩ := Ideal.mem_span_singleton_mul.mp hmem'
  rwa [mul_left_cancel₀ hd heq] at hb

/-- Telescoping the Artin--Rees estimate for q consecutive steps,
with B any ideal containing the starting power. -/
theorem exists_defect_steps (J : Ideal R) {d : R} (hd : d ≠ 0) :
    ∃ c : ℕ, ∀ s q : ℕ, ∀ B : Ideal R, J^s ≤ B →
    (q : ℕ∞) * colength (B ⊔ Ideal.span {d}) ≤ colength (J^(s+q*c)) := by
  obtain ⟨c,hc⟩ := exists_cancel_power J hd
  refine ⟨c,fun s q B hB => ?_⟩
  induction q with
  | zero => rw [Nat.cast_zero, zero_mul]; exact zero_le
  | succ q ih =>
    let s' := s + q*c
    obtain ⟨K,hK,hstep⟩ := colength_step (J^(s'+c)) d
    have hKJ : K ≤ J^s' := fun a ha => hc s' a ((hK a).mp ha)
    have hJB : J^(s'+c) ≤ B := (Ideal.pow_le_pow_right (show s ≤ s'+c by
      dsimp [s']; omega)).trans hB
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add (ih.trans (colength_anti hKJ))
      (colength_anti (sup_le_sup hJB le_rfl))).trans hstep.ge

end Regular

/-- A parameter family need not be minimal or regular. -/
def ParametersFour [IsLocalRing R] (s : Finset R) : Prop :=
  s.card ≤ 4 ∧ Ideal.span (s : Set R) ≤ IsLocalRing.maximalIdeal R ∧
  IsLocalRing.maximalIdeal R ≤ (Ideal.span (s : Set R)).radical

theorem span_power_le {I : Ideal R} (s : Finset R) {n : ℕ}
    (hs : ∀ x ∈ s, x^n ∈ I) : (Ideal.span (s : Set R))^(s.card*n+1) ≤ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.coe_insert, Ideal.span_insert, Finset.card_insert_of_notMem hx,
      Nat.succ_mul, show s.card * n + n + 1 = n + (s.card*n+1) by omega]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ?_)
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hs x (Finset.mem_insert_self _ _)
    · exact ih (fun a ha => hs a (Finset.mem_insert_of_mem ha))

section Local
open IsLocalRing
variable [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
variable {p : ℕ} [Fact p.Prime] [ExpChar R p] {s : Finset R}

omit [IsDomain R] in
theorem ParametersFour.frobenius_bound (hs : ParametersFour s)
    {U : Ideal R} (hU : maximalIdeal R ≤ U.radical) :
    ∃ A : ℕ, 0 < A ∧ ∀ e : ℕ,
      (Ideal.span (s : Set R))^(A * p^e) ≤ frobeniusPower p e U := by
  obtain ⟨N,hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hU (Ideal.fg_of_isNoetherianRing _)
  refine ⟨4*N+1, Nat.succ_pos _,fun e => ?_⟩
  have hp : 1 ≤ p^e := pow_pos (Fact.out : p.Prime).pos _
  have hle : s.card * (N * p^e) + 1 ≤ (4*N+1) * p^e := by
    rw [Nat.add_mul, one_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hs.1) hp
  refine (Ideal.pow_le_pow_right hle).trans (span_power_le s fun x hx => ?_)
  have hxm : x ∈ maximalIdeal R := hs.2.1 (Ideal.subset_span hx)
  rw [pow_mul]
  exact Ideal.mem_map_of_mem (iterateFrobenius R p e) (hN (Ideal.pow_mem_pow hxm N))

/-- The fixed constant controls all e simultaneously. The second bound
has an extra q on the left and is the required cubic defect estimate. -/
theorem ParametersFour.bound (hs : ParametersFour s) (hr : PrimeResidue R)
    {d : R} (hd : d ≠ 0) {U : Ideal R} (hU : maximalIdeal R ≤ U.radical) :
    ∃ D : ℕ, ∀ e : ℕ,
      frobeniusColength p U e ≤ (↑(D * (p^e)^4) : ℕ∞) ∧
      (↑(p^e) : ℕ∞) * colength (frobeniusPower p e U ⊔ Ideal.span {d}) ≤
        (↑(D * (p^e)^4) : ℕ∞) := by
  let J := Ideal.span (s : Set R)
  have hfin : colength J ≠ ⊤ := hr.finite_colength (p := p) hs.2.2
  obtain ⟨A,hA,hF⟩ := hs.frobenius_bound (p := p) hU
  obtain ⟨c,hc⟩ := exists_defect_steps J hd
  refine ⟨(A+c)^4 * (colength J).toNat, fun e => ?_⟩
  let q := p^e
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hp : 1 ≤ (↑(A*q+q*c) : ℕ∞) := by
    exact_mod_cast (Nat.add_pos_left (Nat.mul_pos hA hq) (q*c))
  have hb : colength (J^(A*q+q*c)) ≤ (↑((A+c)^4 * (colength J).toNat * q^4) : ℕ∞) := by
    have hstep := colength_span_pow s (A*q+q*c) (⊥ : Ideal R)
    rw [bot_sup_eq, bot_sup_eq] at hstep
    refine hstep.trans ((mul_le_mul_left (pow_le_pow_right₀ hp hs.1) _).trans ?_)
    change (↑(A*q+q*c) : ℕ∞)^4 * colength J ≤ _
    rw [mul_comm q c, ← add_mul, Nat.cast_mul, mul_pow, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow, ENat.natCast_toNat hfin, Nat.cast_add]
    exact (mul_right_comm _ _ _).le
  exact ⟨(colength_anti ((Ideal.pow_le_pow_right (Nat.le_add_right _ _)).trans (hF e))).trans hb,
    (hc (A*q) q _ (hF e)).trans hb⟩

end Local
end FRegularity.PaperFree
