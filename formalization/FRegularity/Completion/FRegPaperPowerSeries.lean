module

public import FRegularity.Foundations.FFiniteType
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Frobenius on power-series rings over the prime field

For the complete ring in Lemma `complete`, finiteness follows from its
presentation as a quotient of a power-series ring in seven variables. We
give the residue-monomial decomposition for any finite variable set and
every iterated Frobenius, not just the first one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity

scoped instance expChar_mvPowerSeries_zmod {σ : Type*} {p : ℕ} [Fact p.Prime] :
    ExpChar (MvPowerSeries σ (ZMod p)) p :=
  expChar_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective p

namespace FormalSeries
open MvPowerSeries

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- The exponent vector of a residue monomial. -/
def exponent [Finite σ] {q : ℕ} (a : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

@[simp]
theorem exponent_apply [Finite σ] {q : ℕ} (a : σ → Fin q) (i : σ) :
    exponent a i = (a i).val :=
  congrFun (Finsupp.coe_equivFunOnFinite_symm (fun i => (a i).val)) i

theorem exists_index [Finite σ] {q : ℕ} (hq : 0 < q) (m : σ →₀ ℕ) :
    ∃ (a : σ → Fin q) (n : σ →₀ ℕ), m = q • n + exponent a := by
  refine ⟨fun i => ⟨m i % q, Nat.mod_lt _ hq⟩, m.mapRange (fun x => x / q) (Nat.zero_div q), ?_⟩
  ext i
  simp only [Finsupp.add_apply, exponent_apply]
  change m i = q * (m i / q) + m i % q
  exact (Nat.div_add_mod (m i) q).symm

/-- An iterated Frobenius power is supported on the dilated lattice. -/
theorem coeff_power (e : ℕ) (f : MvPowerSeries σ (ZMod p)) (n : σ →₀ ℕ) :
    coeff (p ^ e • n) (f ^ (p ^ e)) = coeff n f := by
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero,
    coeff_map, coeff_expand_smul, iterateFrobenius_def, ZMod.pow_card_pow]

theorem coeff_power_zero (e : ℕ) (f : MvPowerSeries σ (ZMod p)) {n : σ →₀ ℕ}
    {i : σ} (hn : ¬p ^ e ∣ n i) : coeff n (f ^ (p ^ e)) = 0 := by
  rw [← map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero,
    coeff_map, coeff_expand_of_not_dvd _ _ _ hn, map_zero]

theorem coeff_term_zero [Finite σ] (e : ℕ) (a c : σ → Fin (p ^ e))
    (h : c ≠ a) (n : σ →₀ ℕ) (f : MvPowerSeries σ (ZMod p)) :
    coeff (p ^ e • n + exponent a) (f ^ (p ^ e) * monomial (exponent c) 1) = 0 := by
  rw [coeff_mul_monomial]
  split_ifs with hm
  · rw [mul_one]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ a i := by
      by_contra! H
      exact h (funext H)
    apply coeff_power_zero (i := i)
    intro hd
    obtain ⟨j,hj⟩ := hd
    have hle := hm i
    change (p ^ e * n i + exponent a i) - exponent c i = p ^ e * j at hj
    change exponent c i ≤ p ^ e * n i + exponent a i at hle
    have hmod := congrArg (fun x : ℕ => x % p ^ e) (Nat.sub_eq_iff_eq_add hle |>.mp hj)
    simp only [exponent_apply, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (a i).isLt,
      Nat.mod_eq_of_lt (c i).isLt] at hmod
    exact hi (Fin.ext hmod.symm)
  · rfl

variable [Fintype σ] [DecidableEq σ]

/-- Reassemble the residue classes of a series. -/
def assemble (e : ℕ) (v : (σ → Fin (p ^ e)) → MvPowerSeries σ (ZMod p)) :
    MvPowerSeries σ (ZMod p) :=
  ∑ a, (iterateFrobenius _ p e) (v a) * monomial (exponent a) 1

theorem coeff_assemble (e : ℕ) (v : (σ → Fin (p ^ e)) → MvPowerSeries σ (ZMod p))
    (a : σ → Fin (p ^ e)) (n : σ →₀ ℕ) :
    coeff (p ^ e • n + exponent a) (assemble e v) = coeff n (v a) := by
  rw [assemble, map_sum, Finset.sum_eq_single a]
  · rw [iterateFrobenius_def, coeff_add_mul_monomial, mul_one, coeff_power]
  · intro c _ hc
    exact coeff_term_zero e a c hc n (v c)
  · simp

theorem assemble_bijective (e : ℕ) :
    Function.Bijective (assemble (σ := σ) (p := p) e) := by
  constructor
  · intro v w h
    funext a
    apply MvPowerSeries.ext
    intro n
    rw [← coeff_assemble e v a n, ← coeff_assemble e w a n, h]
  · intro f
    let v : (σ → Fin (p ^ e)) → MvPowerSeries σ (ZMod p) :=
      fun a n => coeff (p ^ e • n + exponent a) f
    refine ⟨v, ?_⟩
    apply MvPowerSeries.ext
    intro m
    obtain ⟨a,n,rfl⟩ := exists_index (pow_pos (Fact.out : p.Prime).pos e) m
    rw [coeff_assemble]
    rfl

private theorem coords {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (φ : R →+* S) (b : ι → S) (h : Function.Bijective (fun v : ι → R => ∑ i, φ (v i) * b i)) :
    φ.Finite ∧ @Module.Free R S _ _ (Module.compHom S φ) := by
  let := φ.toAlgebra
  let F : (ι → R) →ₗ[R] S :=
    { toFun := fun v => ∑ i, φ (v i) * b i
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, RingHom.id_apply]
        rw [Algebra.smul_def, Finset.mul_sum]
        rfl }
  have hF : Function.Bijective F := h
  exact ⟨Module.Finite.of_surjective F hF.2, Module.Free.of_equiv (LinearEquiv.ofBijective F hF)⟩

end FormalSeries

/-- Each iterated Frobenius is finite free on the prime-field power-series ring. -/
theorem finite_free_iterateFrobenius_mvPowerSeries_zmod {σ : Type*} [Finite σ]
    {p : ℕ} [Fact p.Prime] (e : ℕ) :
    (iterateFrobenius (MvPowerSeries σ (ZMod p)) p e).Finite ∧
    @Module.Free (MvPowerSeries σ (ZMod p)) (MvPowerSeries σ (ZMod p)) _ _
      (Module.compHom _ (iterateFrobenius (MvPowerSeries σ (ZMod p)) p e)) := by
  classical
  let := Fintype.ofFinite σ
  exact FormalSeries.coords (iterateFrobenius (MvPowerSeries σ (ZMod p)) p e)
    (fun a : σ → Fin (p ^ e) => MvPowerSeries.monomial (FormalSeries.exponent a) (1 : ZMod p))
    (FormalSeries.assemble_bijective (σ := σ) (p := p) e)

/-- Finiteness for all quotients, in particular a quotient in seven variables. -/
theorem finite_frobenius_of_powerSeries_presentation {σ R : Type*} [Finite σ]
    [CommRing R] {p : ℕ} [Fact p.Prime] [ExpChar R p]
    (f : MvPowerSeries σ (ZMod p) →+* R) (hf : Function.Surjective f) :
    (frobenius R p).Finite := by
  apply finite_frobenius_of_surjective f hf
  rw [← iterateFrobenius_one]
  exact (finite_free_iterateFrobenius_mvPowerSeries_zmod 1).1

end FRegularity
