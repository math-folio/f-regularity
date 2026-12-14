module

public import FRegularity.Koszul.FRegPaperParameterCompletion
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Completion over the polynomial ring at a single closed fiber

The module comparison uses only exact contraction at all powers,
surjectivity at level one and separatedness of the target. It therefore
does not require interchanging completions and arbitrary localizations.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperDual

open AdicCompletion Submodule
open scoped TensorProduct

universe u
variable {P : Type u} [CommRing P] {I : Ideal P}

section Modules

variable {M N : Type u} [AddCommGroup M] [Module P M] [AddCommGroup N] [Module P N]

theorem dense_of_finite_ideal (hI : I.FG) (z : AdicCompletion I M) (n : ℕ) :
    ∃ x : M, z - of I M x ∈ (I ^ n • ⊤ : Submodule P (AdicCompletion I M)) := by
  obtain ⟨x, hx⟩ := (I ^ n • (⊤ : Submodule P M)).mkQ_surjective (eval I M n z)
  refine ⟨x, ?_⟩
  rwa [pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub,
    eval_of, sub_eq_zero, eq_comm]

theorem bijective_completion_of_contraction (hI : I.FG) [IsHausdorff I N]
    (F : AdicCompletion I M →ₗ[P] N)
    (hcontract : ∀ (n : ℕ) (x : M),
      F (of I M x) ∈ (I ^ n • ⊤ : Submodule P N) → x ∈ (I ^ n • ⊤ : Submodule P M))
    (hcover : ∀ y : N, ∃ x : M, y - F (of I M x) ∈ (I • ⊤ : Submodule P N)) :
    Function.Bijective F := by
  let : IsAdicComplete I (AdicCompletion I M) := AdicCompletion.isAdicComplete hI
  constructor
  · apply (injective_iff_map_eq_zero F).mpr
    intro z hz
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    rw [SModEq.zero]
    obtain ⟨x, hx⟩ := dense_of_finite_ideal hI z n
    have h : F (z - of I M x) ∈ (I ^ n • ⊤ : Submodule P N) :=
      smul_top_le_comap_smul_top _ F hx
    rw [map_sub, hz, zero_sub, neg_mem_iff] at h
    have h' : of I M x ∈ (I ^ n • ⊤ : Submodule P (AdicCompletion I M)) :=
      smul_top_le_comap_smul_top _ (of I M) (hcontract n x h)
    simpa only [sub_add_cancel] using
      (I ^ n • (⊤ : Submodule P (AdicCompletion I M))).add_mem hx h'
  · apply surjective_of_mkQ_comp_surjective (I := I)
    intro z
    obtain ⟨y, rfl⟩ := (I • (⊤ : Submodule P N)).mkQ_surjective z
    obtain ⟨x, hx⟩ := hcover y
    refine ⟨of I M x, Eq.symm ?_⟩
    exact (Submodule.Quotient.eq _).mpr hx

theorem baseChange_of_contraction [IsNoetherianRing P] [Module.Finite P M]
    [IsHausdorff I N] [Module (AdicCompletion I P) N] [IsScalarTower P (AdicCompletion I P) N]
    (f : M →ₗ[P] N)
    (hcontract : ∀ (n : ℕ) (x : M),
      f x ∈ (I ^ n • ⊤ : Submodule P N) → x ∈ (I ^ n • ⊤ : Submodule P M))
    (hcover : ∀ y : N, ∃ x : M, y - f x ∈ (I • ⊤ : Submodule P N)) :
    IsBaseChange (AdicCompletion I P) f := by
  let E := ofTensorProductEquivOfFiniteNoetherian I M
  let F := (f.liftBaseChange (AdicCompletion I P)).comp E.symm.toLinearMap
  have he (x : M) : F (of I M x) = f x := by
    dsimp only [F, E, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [ofTensorProductEquivOfFiniteNoetherian_symm_of, LinearMap.liftBaseChange_one_tmul]
  have hF : Function.Bijective F := by
    apply bijective_completion_of_contraction (Ideal.fg_of_isNoetherianRing I) (F.restrictScalars P)
    · intro n x
      rw [LinearMap.restrictScalars_apply, he]
      exact hcontract n x
    · intro y
      obtain ⟨x, hx⟩ := hcover y
      exact ⟨x, by rwa [LinearMap.restrictScalars_apply, he]⟩
  refine IsBaseChange.of_equiv (E.trans (LinearEquiv.ofBijective F hF)) ?_
  intro x
  change F (E (1 ⊗ₜ[P] x)) = f x
  rw [← ofTensorProductEquivOfFiniteNoetherian_symm_of I M x, LinearEquiv.apply_symm_apply, he]

end Modules

section RingExtension

variable {R : Type u} [CommRing R] (g : P →+* R) {m : Ideal R} (hg : I.map g ≤ m)
include hg

/-- The coefficient-ring completion maps naturally into the target completion. -/
theorem exists_adic_map : ∃ F : AdicCompletion I P →+* AdicCompletion m R,
    ∀ a : P, F (algebraMap P (AdicCompletion I P) a) =
      algebraMap R (AdicCompletion m R) (g a) := by
  have hle (n : ℕ) : I ^ n ≤ (m ^ n).comap g := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hg
  let H (n : ℕ) := Ideal.quotientMap (I := I ^ n) (m ^ n) g (hle n)
  let F (n : ℕ) := (H n).comp (evalₐ I n).toRingHom
  have hm : ∀ {i j : ℕ} (h : i ≤ j),
      (Ideal.Quotient.factorPow m h).comp (F j) = F i := by
    intro i j hij
    ext z
    obtain ⟨w, rfl⟩ := AdicCompletion.mk_surjective I P z
    change Ideal.Quotient.factorPow m hij (H j (evalₐ I j (AdicCompletion.mk I P w))) =
      H i (evalₐ I i (AdicCompletion.mk I P w))
    rw [evalₐ_mk, evalₐ_mk]
    change Ideal.Quotient.mk (m ^ i) (g (w.val j)) = Ideal.Quotient.mk (m ^ i) (g (w.val i))
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    apply hle i
    have hw := SModEq.sub_mem.mp (w.property hij).symm
    rwa [Ideal.smul_eq_mul, Ideal.mul_top] at hw
  refine ⟨AdicCompletion.liftRingHom m F hm, fun a => ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalₐ_liftRingHom]
  change H n (evalₐ I n (of I P a)) = evalₐ m n (of m R (g a))
  rw [evalₐ_of, evalₐ_of]
  rfl

end RingExtension


section Basis

variable {B T : Type u} [CommRing B] [CommRing T] [Algebra P B]
    {ι : Type*} [Fintype ι] [IsNoetherianRing P]

/-- Exact contraction and one-level surjectivity give an actual basis over the
completed coefficient ring. Its values are the images of the original basis. -/
theorem basis_of_tests (b : Module.Basis ι P B)
    (f : B →+* T) (F : AdicCompletion I P →+* T)
    (hF : ∀ a : P, F (algebraMap P (AdicCompletion I P) a) = f (algebraMap P B a))
    (hh : IsHausdorff ((I.map (algebraMap P B)).map f) T)
    (hc : ∀ (n : ℕ) (x : B), f x ∈ ((I.map (algebraMap P B)) ^ n).map f →
      x ∈ (I.map (algebraMap P B)) ^ n)
    (hs : ∀ y : T, ∃ x : B, y - f x ∈ (I.map (algebraMap P B)).map f) :
    letI := F.toAlgebra
    ∃ e : Module.Basis ι (AdicCompletion I P) T, ∀ i, e i = f (b i) := by
  let := F.toAlgebra
  let := (f.comp (algebraMap P B)).toAlgebra
  let : IsScalarTower P (AdicCompletion I P) T :=
    IsScalarTower.of_algebraMap_eq (fun a => (hF a).symm)
  let : Module.Finite P B := Module.Finite.of_basis b
  let : IsHausdorff I T := by
    apply (IsHausdorff.map_algebraMap_iff (S := T)).mp
    rw [Ideal.map_map] at hh
    exact hh
  let φ : B →ₐ[P] T := { f with commutes' := fun _ => rfl }
  have hbc : IsBaseChange (AdicCompletion I P) φ.toLinearMap := by
    apply baseChange_of_contraction
    · intro n x hx
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow] at hx ⊢
      specialize hc n x
      rw [Ideal.map_pow, Ideal.map_map] at hc
      exact hc hx
    · intro y
      obtain ⟨x, hx⟩ := hs y
      refine ⟨x, ?_⟩
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      rw [Ideal.map_map] at hx
      exact hx
  refine ⟨(b.baseChange (AdicCompletion I P)).map hbc.equiv, ?_⟩
  intro i
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hbc.equiv_tmul, one_smul]
  rfl

end Basis

end FRegularity.PaperDual

namespace FRegularity.PaperDual

open PaperCompletion IsLocalRing
universe u

variable {P B : Type u} [CommRing P] [CommRing B] [Algebra P B]
  [IsNoetherianRing P] [IsNoetherianRing B] {ι : Type*} [Fintype ι]
  (I : Ideal P) (m : Ideal B) [m.IsMaximal]
  (R : Type u) [CommRing R] [Algebra B R] [IsLocalRing R] [IsNoetherianRing R]
  [IsLocalization.AtPrime R m]

local notation "A" => AdicCompletion I P
local notation "T" => Hat R

/-- An actual finite free structure over the completed parameter ring with
the required closed fiber. We record the images of the original basis. -/
theorem completed_basis (b : Module.Basis ι P B)
    (hr : (I.map (algebraMap P B)).radical = m) :
    let f := (algebraMap R T).comp (algebraMap B R)
    ∃ F : A →+* T,
      (∀ a : P, F (algebraMap P A a) = f (algebraMap P B a)) ∧
      ((I.map (algebraMap P A)).map F).radical = maximalIdeal T ∧
      (letI := F.toAlgebra
       ∃ e : Module.Basis ι A T, ∀ i, e i = f (b i)) := by
  let f := (algebraMap R T).comp (algebraMap B R)
  let g := (algebraMap B R).comp (algebraMap P B)
  let K := I.map (algebraMap P B)
  have hk : K ≤ m := Ideal.le_radical.trans hr.le
  have hg : I.map g ≤ maximalIdeal R := by
    dsimp only [g]
    rw [← Ideal.map_map, ← IsLocalization.AtPrime.map_eq_maximalIdeal m R]
    exact Ideal.map_mono hk
  obtain ⟨F, hF⟩ := exists_adic_map g hg
  have heq : F.comp (algebraMap P A) = f.comp (algebraMap P B) := RingHom.ext hF
  have hmax : m.map f = maximalIdeal T := by
    dsimp only [f]
    rw [← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal m R,
      AdicCompletion.maximalIdeal_eq_map]
  have hr' : (K.map f).radical = maximalIdeal T := by
    apply le_antisymm
    · exact (maximalIdeal.isMaximal T).isPrime.radical_le_iff.mpr ((Ideal.map_mono hk).trans hmax.le)
    · rw [← hmax, ← hr]
      exact Ideal.map_radical_le f
  have hh : IsHausdorff (K.map f) T := IsHausdorff.of_isLocalRing _ _
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top
      (Ideal.le_radical.trans hr'.le))
  obtain ⟨hc,hs⟩ := completion_local_parameter_tests K m R hr
  refine ⟨F, hF, ?_, basis_of_tests b f F hF hh hc hs⟩
  rw [Ideal.map_map, heq, ← Ideal.map_map]
  exact hr'

end FRegularity.PaperDual
