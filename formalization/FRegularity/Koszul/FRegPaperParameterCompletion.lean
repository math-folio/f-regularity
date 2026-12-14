module

public import FRegularity.Completion.FRegPaperCompletion
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Parameter powers under localization and completion

For K with maximal radical m, the composite B → B_m → T induces
bijections B / K^n → T / K^n T at every n. In particular parameter
relations in the completed ring contract without changing the power.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Ideal AdicCompletion IsLocalRing
namespace FRegularity.PaperCompletion

variable {B : Type*} [CommRing B] [IsNoetherianRing B] (K m : Ideal B) [m.IsMaximal]
    (R : Type*) [CommRing R] [Algebra B R] [IsLocalRing R] [IsLocalization.AtPrime R m]

/-- Every residue modulo a power of the extended maximal ideal comes from B. -/
theorem completion_local_dense (n : ℕ) (y : Hat R) :
    ∃ b : B, y - algebraMap R (Hat R) (algebraMap B R b) ∈
      (m ^ n).map ((algebraMap R (Hat R)).comp (algebraMap B R)) := by
  let : IsNoetherianRing R := IsLocalization.isNoetherianRing m.primeCompl R inferInstance
  let M := maximalIdeal R
  let e := IsLocalization.AtPrime.equivQuotMaximalIdealPow m R n
  obtain ⟨a, ha⟩ := e.surjective (evalₐ M n y)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hb : Ideal.Quotient.mk (M ^ n) (algebraMap B R b) = evalₐ M n y :=
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk m R n b).symm.trans ha
  refine ⟨b, ?_⟩
  rw [← Ideal.map_map, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal m R,
    ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (I := maximalIdeal R)
      (maximalIdeal R).fg_of_isNoetherianRing]
  change eval M R n (y - algebraMap R (Hat R) (algebraMap B R b)) = 0
  let E := Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (M ^ n))
  apply E.injective
  change evalₐ M n (y - AdicCompletion.of M R (algebraMap B R b)) = E 0
  rw [map_sub, AdicCompletion.evalₐ_of, hb, sub_self, _root_.map_zero]

theorem completion_local_parameter_powers (hr : K.radical = m) :
    let f := (algebraMap R (Hat R)).comp (algebraMap B R)
    ∀ n : ℕ, (∀ b : B, f b ∈ (K ^ n).map f → b ∈ K ^ n) ∧
      (∀ y : Hat R, ∃ b : B, y - f b ∈ (K ^ n).map f) := by
  let : IsNoetherianRing R := IsLocalization.isNoetherianRing m.primeCompl R inferInstance
  let := hat_flat (R := R)
  intro f n
  by_cases hn : n = 0
  · subst n
    simp [Ideal.map_top]
  have hrad : (K ^ n).radical = m := (Ideal.radical_pow K hn).trans hr
  constructor
  · have primary : (K ^ n).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (by
      rw [hrad]
      infer_instance)
    have hd : Disjoint (m.primeCompl : Set B) (K ^ n : Ideal B) := by
      rw [Set.disjoint_left]
      intro b hb hk
      exact (Ideal.mem_primeCompl_iff.mp hb) (hrad ▸ (Ideal.le_radical hk))
    have hcontr := IsLocalization.under_map_of_isPrimary_disjoint m.primeCompl R primary hd
    intro b hb
    change algebraMap R (Hat R) (algebraMap B R b) ∈
      (K ^ n).map ((algebraMap R (Hat R)).comp (algebraMap B R)) at hb
    rw [← Ideal.map_map, mem_map_iff] at hb
    exact hcontr ▸ (show b ∈ ((K ^ n).map (algebraMap B R)).under B from hb)
  · obtain ⟨i, hi⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge m.fg_of_isNoetherianRing
    intro y
    obtain ⟨b, hb⟩ := completion_local_dense m R i y
    exact ⟨b, Ideal.map_mono hi hb⟩

theorem completion_local_parameter_tests (hr : K.radical = m) :
    let f := (algebraMap R (Hat R)).comp (algebraMap B R)
    (∀ n : ℕ, ∀ b : B, f b ∈ (K ^ n).map f → b ∈ K ^ n) ∧
      (∀ y : Hat R, ∃ b : B, y - f b ∈ K.map f) := by
  have H := completion_local_parameter_powers K m R hr
  exact ⟨fun n => (H n).1, by simpa only [pow_one] using (H 1).2⟩

end FRegularity.PaperCompletion
