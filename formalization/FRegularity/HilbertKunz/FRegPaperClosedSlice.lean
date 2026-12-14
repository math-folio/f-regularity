module

public import FRegularity.Koszul.FRegPaperParameterStages
public import Mathlib.RingTheory.Regular.Flat
public import FRegularity.Koszul.FRegPaperContinuousDual
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The first closed-fiber slice for a finite free dual

Reduce an A-linear functional modulo the residue field, then use it
as a continuous functional on T. The kernel and the target annihilator
are identified elementwise; no appeal to a duality axiom or to a
perfect trace form is needed.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperDual

open PaperCompletion IsLocalRing
universe u

variable {k A T : Type u} [Field k] [CommRing A] [CommRing T]
  [Algebra k A] [Algebra k T] [Algebra A T] [IsScalarTower k A T]
  {J : Ideal T} {ι : Type*} [Fintype ι]
  (ε : A →ₐ[k] k) (D : Module.Dual A T ≃ₗ[A] J)
  (hD : ∀ (b : T) (ψ : Module.Dual A T),
    (D (ψ.comp (LinearMap.mulLeft A b)) : T) = b * (D ψ : T))

local notation "I" => RingHom.ker ε.toRingHom
local notation "Q" => Ideal.map (algebraMap A T) I

include hD


theorem dual_precompose (a : T) (u : J) :
    D.symm (a • u) = (D.symm u).comp (LinearMap.mulLeft A a) := by
  apply D.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [hD, LinearEquiv.apply_symm_apply]
  rfl

/-- Reduction to the coefficient field in the ordinary continuous dual. -/
@[expose] noncomputable def reduction : J →ₗ[T] CoDual k T where
  toFun u := ε.toLinearMap.comp ((D.symm u).restrictScalars k)
  map_add' u v := by
    apply coDual_ext
    intro x
    change ε ((D.symm (u + v)) x) = ε (D.symm u x) + ε (D.symm v x)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' a u := by
    apply coDual_ext
    intro x
    change ε (D.symm (a • u) x) = ε (D.symm u (a * x))
    rw [dual_precompose D hD]
    rfl

theorem reduction_apply (u : J) (x : T) :
    form (reduction ε D hD u) x = ε (D.symm u x) := rfl

theorem reduction_killed (u : J) (b : T) (hb : b ∈ Q) :
    b • reduction ε D hD u = 0 := by
  have h : Q ≤ Ideal.torsionOf T (CoDual k T) (reduction ε D hD u) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change algebraMap A T a • reduction ε D hD u = 0
    apply coDual_ext
    intro x
    rw [form_smul, reduction_apply ε D hD, ← Algebra.smul_def, map_smul, smul_eq_mul,
      map_mul, show ε a = 0 from ha, zero_mul, form_zero, LinearMap.zero_apply]
  exact h hb


/-- Testing the coefficients on a finite basis proves the exact kernel. -/
theorem reduction_ker (e : Module.Basis ι A T) (u : J) :
    reduction ε D hD u = 0 ↔ (u : T) ∈ Q * J := by
  classical
  constructor
  · intro hu
    have hm (i : ι) : e.dualBasis.repr (D.symm u) i ∈ I := by
      rw [e.dualBasis_repr]
      change ε (D.symm u (e i)) = 0
      rw [← reduction_apply ε D hD, hu, form_zero, LinearMap.zero_apply]
    have he : u = ∑ i, e.dualBasis.repr (D.symm u) i • D (e.dualBasis i) := by
      simpa only [map_sum, map_smul, LinearEquiv.apply_symm_apply] using
        (congrArg D (e.dualBasis.sum_repr (D.symm u))).symm
    rw [he, Submodule.coe_sum]
    apply Submodule.sum_mem
    intro i _
    change e.dualBasis.repr (D.symm u) i • (D (e.dualBasis i) : T) ∈ Q * J
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (hm i)) (D (e.dualBasis i)).property
  · intro hu
    let W : Ideal T := (reduction ε D hD).ker.map J.subtype
    have hw : Q * J ≤ W := by
      apply Ideal.mul_le.mpr
      intro a ha x hx
      refine ⟨a • (⟨x, hx⟩ : J), LinearMap.mem_ker.mpr ?_, rfl⟩
      rw [map_smul]
      exact reduction_killed ε D hD _ _ ha
    obtain ⟨v, hv, he⟩ := hw hu
    rw [← show v = u from Subtype.ext he]
    exact LinearMap.mem_ker.mp hv


omit [Fintype ι] in
/-- Every functional killed by the parameter ideal comes from a
basis-coordinate lift of its residue-field values. -/
theorem reduction_hit (e : Module.Basis ι A T) (y : CoDual k T)
    (hy : ∀ a ∈ Q, a • y = 0) : ∃ u : J, reduction ε D hD u = y := by
  classical
  have hs (a : A) (x : T) : form y (a • x) = ε a * form y x := by
    have ha : a - algebraMap k A (ε a) ∈ I := by
      change ε (a - algebraMap k A (ε a)) = 0
      rw [map_sub, ε.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have he := congrArg (fun z : CoDual k T => form z x)
      (hy _ (Ideal.mem_map_of_mem (algebraMap A T) ha))
    change form y (algebraMap A T (a - algebraMap k A (ε a)) * x) = 0 at he
    rw [← Algebra.smul_def, sub_smul, map_sub, sub_eq_zero,
      IsScalarTower.algebraMap_smul, map_smul (form y) (ε a) x, smul_eq_mul] at he
    exact he
  let ψ : Module.Dual A T := e.constr A (fun i => algebraMap k A (form y (e i)))
  refine ⟨D ψ, ?_⟩
  apply coDual_ext
  intro x
  rw [reduction_apply, LinearEquiv.symm_apply_apply]
  have hspan : x ∈ Submodule.span A (Set.range e) := by rw [e.span_eq]; exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp only [ψ, Module.Basis.constr_basis, ε.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, smul_eq_mul, map_mul, hs, hx]

/-- Ordinary duality on the closed parameter slice for a finite-free dual. -/
theorem closed_slice [IsLocalRing T] [IsNoetherianRing T] (e : Module.Basis ι A T)
    (hr : (Q).radical = maximalIdeal T) :
    Nonempty (Slice J Q (ContinuousDual k T)) := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr.ge
    (IsNoetherian.noetherian (maximalIdeal T))
  let f := reduction ε D hD
  have hf (u : J) : f u ∈ hZero (maximalIdeal T) (CoDual k T) :=
    (mem_hZero _ _).mpr ⟨n, fun a ha => reduction_killed ε D hD u a (hn ha)⟩
  refine ⟨⟨f.codRestrict (ContinuousDual k T) hf, ?_, ?_⟩⟩
  · intro u
    exact (show (f.codRestrict (ContinuousDual k T) hf) u = 0 ↔ f u = 0 from
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩).trans
        (reduction_ker ε D hD e u)
  · intro y hy
    obtain ⟨u, hu⟩ := reduction_hit ε D hD e y.val
      (fun a ha => congrArg Subtype.val (hy a ha))
    exact ⟨u, Subtype.ext hu⟩


open RingTheory.Sequence

/-- On the finite free dual, the coefficient parameters are weakly
regular, and their images give the ordinary duality model. -/
theorem good_mapped_parameters [IsLocalRing T] [IsNoetherianRing T]
    (e : Module.Basis ι A T) {rs : List A} (reg : IsWeaklyRegular A rs)
    (hk : Ideal.ofList rs = I) (hr : (Q).radical = maximalIdeal T) :
    Good J (ContinuousDual k T) (rs.map (algebraMap A T)) := by
  classical
  let : Module.Free A T := Module.Free.of_basis e
  let L := e.toDualEquiv.trans D
  have hQ : Ideal.ofList (rs.map (algebraMap A T)) = Q := by rw [← Ideal.map_ofList, hk]
  refine ⟨?_, by rwa [hQ], by rw [hQ]; exact closed_slice ε D hD e hr⟩
  have hreg := reg.of_flat (S := T)
  rw [isWeaklyRegular_map_algebraMap_iff] at hreg ⊢
  exact (L.isWeaklyRegular_congr rs).mp hreg

theorem arbitrary_presentation [IsLocalRing T] [IsNoetherianRing T]
    (e : Module.Basis ι A T) {rs : List A} (reg : IsWeaklyRegular A rs)
    (hk : Ideal.ofList rs = I) (hr : (Q).radical = maximalIdeal T)
    (h4 : rs.length = 4) {x y z v : T}
    (hpar : (parameters x y z v 1).radical = maximalIdeal T) :
    Nonempty (StagePresentation J (parameters x y z v) (x * y * z * v)
      (ContinuousDual k T)) := by
  let := injective_continuousDual (R := T) (k := k)
  have h := good_mapped_parameters ε D hD e reg hk hr
  have h' : Good J (ContinuousDual k T) [x, y, z, v] := by
    apply h.transfer
    · simp only [List.length_map, h4, List.length_cons, List.length_nil]
    · simpa only [parameters_eq_ofList, pow_one] using hpar
  apply h'.presentation
  intro y
  obtain ⟨n, hn⟩ := (mem_hZero _ _).mp y.property
  exact ⟨n, fun a ha => Subtype.ext (hn a ha)⟩

end FRegularity.PaperDual
