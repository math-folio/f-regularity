module

public import FRegularity.Completion.FRegPaperInverseCompletion
public import FRegularity.Foundations.FPurity
public import FRegularity.Foundations.FRegularCriterion

/-!
# Frobenius and completion as modules

A Frobenius twist of an adic completion agrees with the completion
of the Frobenius twist. For finite Frobenius over a Noetherian ring,
this identifies it with scalar extension to the completion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity
open AdicCompletion
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p]
namespace CompletedTwist

/-- Forget the scalar twist. -/
def forgetF (p e : ℕ) : FrobeniusSpace p e R →+ R := AddMonoidHom.id R

theorem forgetF_mem {J : Ideal R} {e : ℕ} {x : FrobeniusSpace p e R}
    (hx : x ∈ (J • ⊤ : Submodule R (FrobeniusSpace p e R))) : forgetF p e x ∈ J := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun a b ha hb => ?_)
  · exact J.mul_mem_right (forgetF p e y) (J.pow_mem_of_mem hr (p ^ e) (expChar_pow_pos R p e))
  · rw [map_add]
    exact J.add_mem ha hb

theorem val_eq_iff (I : Ideal R) (hI : I.FG)
    {M : Type u} [AddCommGroup M] [Module R M] (x y : AdicCompletion I M) (n : ℕ) :
    x.val n = y.val n ↔ x - y ∈
      ((I.map (algebraMap R (AdicCompletion I R))) ^ n • ⊤ :
        Submodule (AdicCompletion I R) (AdicCompletion I M)) := by
  rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, Submodule.restrictScalars_map_smul_eq]
  simp only [Submodule.restrictScalars_top, AdicCompletion.pow_smul_top_eq_ker_eval hI,
    LinearMap.mem_ker, map_sub, sub_eq_zero, AdicCompletion.eval_apply]

theorem val_eq_of_le (I : Ideal R) {M : Type u} [AddCommGroup M] [Module R M]
    {x y : AdicCompletion I M} {n m : ℕ} (hnm : n ≤ m)
    (h : x.val m = y.val m) : x.val n = y.val n := by
  rw [← transitionMap_comp_eval_apply I M hnm x,
    ← transitionMap_comp_eval_apply I M hnm y, h]

/-- All inverse-linear extensions of the twist map are automatically bijective. -/
theorem bijective_lift (I : Ideal R) (hI : I.FG) [ExpChar (AdicCompletion I R) p]
    (e : ℕ) {φ : AdicCompletion I R →+ AdicCompletion I (FrobeniusSpace p e R)}
    (hφ : IsFrobeniusInverseLinear p e φ)
    (hof : ∀ r : R, φ (algebraMap R (AdicCompletion I R) r) = of I _ (pushF p e r)) :
    Function.Bijective φ := by
  let ι := algebraMap R (AdicCompletion I R)
  let J := I.map ι
  obtain ⟨c,hc,hmod⟩ := exists_frobenius_modulus J (hI.map ι) p e
  have hcont {x y : AdicCompletion I R} {n : ℕ} (h : x.val (c*n) = y.val (c*n)) :
      (φ x).val n = (φ y).val n := by
    have hxy : x - y ∈ J^(c*n) := by
      change x - y ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ (c*n)
      rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
        AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact h
    rw [val_eq_iff I hI, ← map_sub]
    exact mem_smul_top_of_mem_frobeniusPower hφ (hmod n hxy)
  constructor
  · apply (injective_iff_map_eq_zero φ).mpr
    intro x hx
    apply AdicCompletion.ext
    intro n
    obtain ⟨r,hr⟩ := Submodule.Quotient.mk_surjective _ (x.val (c*n))
    have hxr : (ι r).val (c*n) = x.val (c*n) := hr
    have h0 : (φ (ι r)).val n = (φ x).val n := hcont hxr
    rw [hof r, hx] at h0
    have hrn : pushF p e r ∈ (I^n • ⊤ : Submodule R (FrobeniusSpace p e R)) :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [← val_eq_of_le I (Nat.le_mul_of_pos_left n hc) hxr]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (show r ∈ (I^n • ⊤ : Submodule R R) by
        rw [smul_eq_mul, Ideal.mul_top]
        exact forgetF_mem hrn)
  · intro y
    obtain ⟨b,rfl⟩ := mk_surjective _ _ y
    let a : AdicCauchySequence I R := ⟨fun n => forgetF p e (b.val n), by
      intro m n hmn
      rw [SModEq.sub_mem, ← map_sub]
      simpa only [smul_eq_mul, Ideal.mul_top] using forgetF_mem (SModEq.sub_mem.mp (b.property hmn))⟩
    refine ⟨mk I R a, AdicCompletion.ext fun n => ?_⟩
    have h : (mk I R a).val (c*n) = (ι (a.val (c*n))).val (c*n) := rfl
    rw [hcont (n := n) h, hof]
    exact (b.property (Nat.le_mul_of_pos_left n hc)).symm

end CompletedTwist

/-- Frobenius twist commutes with completion, compatibly with all input elements. -/
theorem exists_completion_twist_equiv (I : Ideal R) (hI : I.FG) (p e : ℕ)
    [ExpChar R p] [ExpChar (AdicCompletion I R) p] :
    ∃ g : FrobeniusSpace p e (AdicCompletion I R) ≃ₗ[AdicCompletion I R]
        AdicCompletion I (FrobeniusSpace p e R),
      ∀ r : R, g (pushF p e (algebraMap R (AdicCompletion I R) r)) = of I _ (pushF p e r) := by
  have h : IsFrobeniusInverseLinear p e (pushF (R := R) p e) := fun r x => pushF_smul e r x
  obtain ⟨φ,hφ,hof⟩ := h.exists_completion I hI
  let g : FrobeniusSpace p e (AdicCompletion I R) →ₗ[AdicCompletion I R]
      AdicCompletion I (FrobeniusSpace p e R) :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := hφ }
  have hg : Function.Bijective g := CompletedTwist.bijective_lift I hI e hφ hof
  exact ⟨LinearEquiv.ofBijective g hg, hof⟩

/-- In the Noetherian F-finite case this is the Frobenius base-change
isomorphism for the completion map. -/
theorem exists_completion_twist_tensor_equiv [IsNoetherianRing R] (I : Ideal R) (p e : ℕ)
    [ExpChar R p] [ExpChar (AdicCompletion I R) p] (hf : (frobenius R p).Finite) :
    ∃ g : FrobeniusSpace p e (AdicCompletion I R) ≃ₗ[AdicCompletion I R]
        (AdicCompletion I R ⊗[R] FrobeniusSpace p e R),
      ∀ r : R, g (pushF p e (algebraMap R (AdicCompletion I R) r)) = 1 ⊗ₜ[R] pushF p e r := by
  let : Module.Finite R (FrobeniusSpace p e R) := finite_iterate hf e
  obtain ⟨g,hg⟩ := exists_completion_twist_equiv I I.fg_of_isNoetherianRing p e
  refine ⟨g.trans (ofTensorProductEquivOfFiniteNoetherian I _).symm, fun r => ?_⟩
  rw [LinearEquiv.trans_apply, hg, ofTensorProductEquivOfFiniteNoetherian_symm_of]

end FRegularity
