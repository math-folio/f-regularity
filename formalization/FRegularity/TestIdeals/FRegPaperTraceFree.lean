module

public import FRegularity.Foundations.FPurity
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Trace ideals and strong F-regularity

An elementary sufficient criterion uses only a coefficient expansion
at each exponent. In a Noetherian domain, if every element lies in the
q-th power of its ideal of q-th root coefficients, the trace ideals
stabilize and Krull intersection forces them eventually to be the
unit ideal. This applies in particular if all Frobenius twists are free.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity

universe u
variable {R : Type u} [CommRing R]

/-- Values on d of all inverse-linear maps at a single exponent. -/
def traceValues (p e : ℕ) (d : R) : Ideal R where
  carrier := {y | ∃ φ : R →+ R, IsFrobeniusInverseLinear p e φ ∧ φ d = y}
  zero_mem' := ⟨0, by intro r x; simp, rfl⟩
  add_mem' := by
    rintro x y ⟨φ,hφ,rfl⟩ ⟨ψ,hψ,rfl⟩
    exact ⟨φ+ψ, by intro r z; simp only [AddMonoidHom.add_apply, hφ r z, hψ r z, smul_add], rfl⟩
  smul_mem' := by
    rintro r x ⟨φ,hφ,rfl⟩
    exact ⟨r • φ, by intro a z; simp only [AddMonoidHom.smul_apply, hφ a z, smul_comm r a], rfl⟩

theorem mem_traceValues {p e : ℕ} {d y : R} :
    y ∈ traceValues p e d ↔ ∃ φ : R →+ R, IsFrobeniusInverseLinear p e φ ∧ φ d = y := Iff.rfl

variable {p : ℕ}

theorem traceValues_mono (d : R) (hp : 0 < p) {ψ : R →+ R}
    (hψ : IsFrobeniusInverseLinear p 1 ψ) (h1 : ψ 1 = 1) :
    Monotone (fun e => traceValues p e d) := by
  apply monotone_nat_of_le_succ
  intro e y hy
  obtain ⟨φ,hφ,rfl⟩ := mem_traceValues.mp hy
  let θ := ψ.comp (AddMonoidHom.mulLeft (d ^ (p-1)))
  have hθ (a x : R) : θ (a ^ p * x) = a * θ x := by
    change ψ (d^(p-1) * (a^p * x)) = a * ψ (d^(p-1) * x)
    rw [mul_left_comm, show ψ (a ^ p * (d^(p-1)*x)) = _ by
      simpa only [pow_one, smul_eq_mul] using hψ a (d^(p-1)*x)]
  have hd : θ d = d := by
    change ψ (d^(p-1) * d) = d
    rw [← pow_succ, Nat.sub_add_cancel hp]
    simpa only [pow_one, mul_one, h1, smul_eq_mul] using hψ d 1
  refine mem_traceValues.mpr ⟨φ.comp θ, ?_, by rw [AddMonoidHom.comp_apply, hd]⟩
  intro r x
  rw [AddMonoidHom.comp_apply, pow_succ p, pow_mul, hθ, hφ]
  rfl

variable [ExpChar R p]

/-- The expansion in a free Frobenius basis gives the coefficient-power bound. -/
theorem mem_traceValues_pow_of_free (e : ℕ) (d : R)
    [Module.Free R (FrobeniusSpace p e R)] : d ∈ traceValues p e d ^ (p^e) := by
  classical
  let b := Module.Free.chooseBasis R (FrobeniusSpace p e R)
  let x : FrobeniusSpace p e R := pushF p e d
  let j : FrobeniusSpace p e R →+ R := AddMonoidHom.id R
  change j x ∈ traceValues p e d ^ (p^e)
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Ideal.sum_mem
  intro i _
  have hi : b.repr x i ∈ traceValues p e d :=
    mem_traceValues.mpr ⟨(b.coord i).toAddMonoidHom.comp (pushF p e),
      fun r z => (b.coord i).map_smul r (pushF p e z), rfl⟩
  exact Ideal.mul_mem_right (j (b i)) _ (Ideal.pow_mem_pow hi (p^e))

/-- Krull intersection suffices; this avoids a regularity or Kunz criterion. -/
theorem stronglyFRegular_of_traceValues [IsNoetherianRing R] [IsDomain R] [Fact p.Prime]
    (hex : ∀ (e : ℕ) (d : R), d ∈ traceValues p e d ^ (p ^ e)) :
    StronglyFRegular p R := by
  have hp := (Fact.out : p.Prime)
  have h1 : (1 : R) ∈ traceValues p 1 1 :=
    Ideal.pow_le_self (pow_pos hp.pos 1).ne' (hex 1 1)
  obtain ⟨ψ,hψ,hψ1⟩ := mem_traceValues.mp h1
  intro d hd
  let F : ℕ →o Ideal R := ⟨fun e => traceValues p e d, traceValues_mono d hp.pos hψ hψ1⟩
  obtain ⟨N,hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) F
  have htop : F (N+1) = ⊤ := by
    by_contra hne
    apply hd
    apply (Ideal.mem_bot).mp
    rw [← (F (N+1)).iInf_pow_eq_bot_of_isDomain hne]
    apply (Submodule.mem_iInf _).mpr
    intro k
    let e := N + 1 + k
    have he : k ≤ p ^ e := (show k ≤ e by dsimp [e]; omega).trans
      ((Nat.lt_two_pow_self (n := e)).le.trans (Nat.pow_le_pow_left hp.two_le e))
    have hfe : F (N+1) = F e :=
      (hN (N+1) (Nat.le_succ _)).symm.trans (hN e (by dsimp [e]; omega))
    rw [hfe]
    exact Ideal.pow_le_pow_right he (hex e d)
  exact ⟨N+1, Nat.succ_pos _, mem_traceValues.mp
    (show (1 : R) ∈ F (N+1) by rw [htop]; exact Submodule.mem_top)⟩

theorem stronglyFRegular_of_free_iterates [IsNoetherianRing R] [IsDomain R] [Fact p.Prime]
    (hf : ∀ e : ℕ, Module.Free R (FrobeniusSpace p e R)) : StronglyFRegular p R := by
  apply stronglyFRegular_of_traceValues
  intro e d
  let := hf e
  exact mem_traceValues_pow_of_free e d

end FRegularity
