module

public import FRegularity.Foundations.FRegPaperGBridge

/-! The relative Frobenius square of an adic completion of an F-finite
Noetherian ring is a pushout. This is the remaining ring-theoretic assembly
step before testing the formal fibers. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option warningAsError true

open Ideal AdicCompletion
namespace FRegularity.Excellence.GBridge
noncomputable section
variable {R : Type} [CommRing R]

namespace CompletionTwist 
def Twist (_p : ℕ) (R : Type) := R
namespace Twist
variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ}
instance (p : ℕ) : AddCommGroup (Twist p R) := inferInstanceAs (AddCommGroup R)
def push (p : ℕ) : R ≃+ Twist p R := AddEquiv.refl R
instance [ExpChar R p] : Module R (Twist p R) := Module.compHom R (frobenius R p)
theorem finite_iff [ExpChar R p] : Module.Finite R (Twist p R) ↔ (frobenius R p).Finite := Iff.rfl
@[instance_reducible] def viaAlgebra (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [ExpChar S p] : Module R (Twist p S) :=
  Module.compHom (Twist p S) (algebraMap R S)
attribute [local instance 200] viaAlgebra
theorem tower [Algebra R S] [ExpChar S p] : IsScalarTower R S (Twist p S) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
end Twist
end CompletionTwist

section Frob
open CompletionTwist
variable {p : ℕ} [Fact p.Prime] [ExpChar R p] [IsNoetherianRing R]
local instance twistRing : CommRing (Twist p R) := inferInstanceAs (CommRing R)
local instance frobAlg : Algebra R (Twist p R) :=
  ((frobenius R p) : R →+* Twist p R).toAlgebra
def fftIdeal (I : Ideal R) : Ideal (Twist p R) := I
def fpIdeal (I : Ideal R) : Ideal (Twist p R) := I.map (algebraMap R (Twist p R))
theorem fpIdeal_le (I : Ideal R) : fpIdeal (p := p) I ≤ fftIdeal (p := p) I := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change a^p ∈ I
  exact Ideal.pow_mem_of_mem _ ha p (Fact.out : Nat.Prime p).pos
theorem exists_pow_le_fpIdeal (I : Ideal R) :
    ∃ n : ℕ, 1 ≤ n ∧ (fftIdeal (p := p) I)^n ≤ fpIdeal (p := p) I := by
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (I := fftIdeal (p := p) I) (J := fpIdeal (p := p) I)
    (by intro a ha; exact ⟨p,Ideal.mem_map_of_mem _ ha⟩) (by exact I.fg_of_isNoetherianRing)
  exact ⟨n+1,by omega,(Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn⟩
def twistBaseCoherent (I : Ideal R) :
    AdicCompletion I (Twist p R) ≃ₗ[R] AdicCompletion (fpIdeal (p := p) I) (Twist p R) :=
  completionBase (R := R) (S := Twist p R) I (Twist p R)
def twistBaseCofinal (I : Ideal R) :
    AdicCompletion (fpIdeal (p := p) I) (Twist p R) ≃ₗ[R]
      AdicCompletion (fftIdeal (p := p) I) (Twist p R) :=
  let h := exists_pow_le_fpIdeal (p := p) I
  ((cofinal (fftIdeal (p := p) I) (fpIdeal (p := p) I) (Classical.choose h)
    (Classical.choose_spec h).1 (Classical.choose_spec h).2 (fpIdeal_le I)).symm.toLinearEquiv).restrictScalars R
variable (I : Ideal R) [ExpChar (AdicCompletion I R) p]
attribute [local instance 200] Twist.viaAlgebra Twist.tower
def twistBaseIdent :
    AdicCompletion (fftIdeal (p := p) I) (Twist p R) ≃ₗ[R] Twist p (AdicCompletion I R) where
  __ := Equiv.refl _
  map_add' x y := rfl
  map_smul' a x := by
    let y : AdicCompletion I R := x
    change (a • x : AdicCompletion (fftIdeal (p := p) I) (Twist p R)) =
      ((algebraMap R (AdicCompletion I R) a) ^ p) * y
    rw [Algebra.smul_def,← _root_.map_pow (algebraMap R (AdicCompletion I R))]
    rfl
def twistBase :
    AdicCompletion I (Twist p R) ≃ₗ[R] Twist p (AdicCompletion I R) :=
  (twistBaseCoherent I).trans ((twistBaseCofinal I).trans (twistBaseIdent (p := p) I))

theorem twistBaseCofinal_of (a : Twist p R) :
    twistBaseCofinal (p := p) I (of (fpIdeal (p := p) I) (Twist p R) a) =
      of (fftIdeal (p := p) I) (Twist p R) a := by
  let h := exists_pow_le_fpIdeal (p := p) I
  let e := cofinal (fftIdeal (p := p) I) (fpIdeal (p := p) I) (Classical.choose h)
    (Classical.choose_spec h).1 (Classical.choose_spec h).2 (fpIdeal_le I)
  change e.symm (of (fpIdeal (p := p) I) (Twist p R) a) = _
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  exact (compare_of _ _ _ _ a).symm
theorem twistBase_of (a : R) :
    twistBase (p := p) I (of I (Twist p R) (Twist.push p a)) =
      Twist.push p (algebraMap R (AdicCompletion I R) a) := by
  change twistBaseIdent (p := p) I
    (twistBaseCofinal (p := p) I (completionBase (R := R) (S := Twist p R) I
      (Twist p R) (of I (Twist p R) (Twist.push p a)))) = _
  rw [completionBase_of]
  change twistBaseIdent (p := p) I (twistBaseCofinal (p := p) I
    (of (fpIdeal (p := p) I) (Twist p R) (Twist.push p a))) = _
  rw [twistBaseCofinal_of]
  rfl
theorem hausdorff_target : IsHausdorff I (Twist p (AdicCompletion I R)) := by
  let e := twistBase (p := p) I
  refine ⟨fun x hx ↦ e.symm.injective ?_⟩
  rw [_root_.map_zero]
  apply IsHausdorff.haus' (I := I) _
  intro n
  exact SModEq.zero.2 (Submodule.smul_top_le_comap_smul_top (I^n) e.symm.toLinearMap
    (SModEq.zero.1 (hx n)))
theorem approx (n : ℕ) (b : AdicCompletion I R) :
    ∃ a : R, b - algebraMap R (AdicCompletion I R) a ∈
      (I^n • ⊤ : Submodule R (AdicCompletion I R)) := by
  rcases Submodule.mkQ_surjective (I^n • ⊤ : Submodule R R) (eval I R n b) with ⟨a,ha⟩
  refine ⟨a,?_⟩
  rw [pow_smul_top_eq_ker_eval (I := I) (M := R) I.fg_of_isNoetherianRing, LinearMap.mem_ker, map_sub,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, eval_of,ha,sub_self]
theorem ideal_smul_mem {M : Type} [AddCommGroup M] [Module R M] [Module (AdicCompletion I R) M]
    [IsScalarTower R (AdicCompletion I R) M] (n : ℕ) {s : AdicCompletion I R}
    (hs : s ∈ (I^n • ⊤ : Submodule R (AdicCompletion I R))) (x : M) :
    s • x ∈ (I^n • ⊤ : Submodule R M) := by
  refine Submodule.smul_induction_on hs ?_ ?_
  · intro a ha b _
    rw [smul_assoc]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro a b ha hb
    rw [add_smul]
    exact Submodule.add_mem _ ha hb
theorem twistBase_smul (b : AdicCompletion I R) (x : AdicCompletion I (Twist p R)) :
    twistBase (p := p) I (b • x) = b • twistBase (p := p) I x := by
  let e := twistBase (p := p) I
  have := hausdorff_target (p := p) I
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro n
  obtain ⟨a, ha⟩ := approx I n b
  have hx := ideal_smul_mem I n ha x
  have he := ideal_smul_mem I n ha (e x)
  have h1 := Submodule.smul_top_le_comap_smul_top (I^n) e.toLinearMap hx
  have h2 := Submodule.sub_mem (I^n • ⊤ : Submodule R (Twist p (AdicCompletion I R))) h1 he
  refine SModEq.sub_mem.2 ?_
  simpa [e,sub_smul,map_sub,IsScalarTower.algebraMap_smul] using h2
def twistBaseB :
    AdicCompletion I (Twist p R) ≃ₗ[AdicCompletion I R] Twist p (AdicCompletion I R) :=
  { twistBase (p := p) I with map_smul' := twistBase_smul I }

set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits
local instance twistBaseRing : CommRing (Twist p R) := inferInstanceAs (CommRing R)
local instance twistBaseAlg : Algebra R (Twist p R) := (frobenius R p).toAlgebra
local instance twistCompRing : CommRing (Twist p (AdicCompletion I R)) :=
  inferInstanceAs (CommRing (AdicCompletion I R))
local instance compFrobAlg : Algebra R (Twist p (AdicCompletion I R)) :=
  ((frobenius (AdicCompletion I R) p).comp (algebraMap R (AdicCompletion I R))).toAlgebra
local instance compFrobAlgB : Algebra (AdicCompletion I R) (Twist p (AdicCompletion I R)) :=
  (frobenius (AdicCompletion I R) p).toAlgebra
local instance compFrobTower : IsScalarTower R (AdicCompletion I R) (Twist p (AdicCompletion I R)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
def compFrobLeft : AdicCompletion I R →ₐ[AdicCompletion I R] Twist p (AdicCompletion I R) :=
  Algebra.ofId _ _
def compFrobRight : Twist p R →ₐ[R] Twist p (AdicCompletion I R) where
  __ := (algebraMap R (AdicCompletion I R))
  commutes' a := (RingHom.map_frobenius (algebraMap R (AdicCompletion I R)) p a)
def compRelativeFrob :
    AdicCompletion I R ⊗[R] Twist p R →ₐ[AdicCompletion I R] Twist p (AdicCompletion I R) :=
  Algebra.TensorProduct.lift (compFrobLeft (p := p) I) (compFrobRight (p := p) I)
    (fun _ _ ↦ Commute.all _ _)
theorem compRelativeFrob_tmul (b : AdicCompletion I R) (a : R) :
    compRelativeFrob (p := p) I (b ⊗ₜ[R] Twist.push p a) =
      b • Twist.push p (algebraMap R (AdicCompletion I R) a) := by
  rw [compRelativeFrob, Algebra.TensorProduct.lift_tmul]
  rfl
theorem compRelativeFrob_bijective (ff : (frobenius R p).Finite) :
    Function.Bijective (compRelativeFrob (p := p) I) := by
  have : Module.Finite R (Twist p R) := Twist.finite_iff.mpr ff
  let E := (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I (Twist p R)).trans (twistBaseB I)
  suffices h : ((compRelativeFrob (p := p) I).toLinearMap).restrictScalars R = E.toLinearMap.restrictScalars R by
    have w : (fun x ↦ compRelativeFrob (p := p) I x) = (fun x ↦ E x) :=
      funext fun x ↦ congrArg (fun (f : _ →ₗ[R] _) => f x) h
    rw [show ⇑(compRelativeFrob (p := p) I) = ⇑E from w]
    exact E.bijective
  apply TensorProduct.ext'
  intro b t
  obtain ⟨a,rfl⟩ := (Twist.push p).surjective t
  change compRelativeFrob (p := p) I (b ⊗ₜ[R] Twist.push p a) = E (b ⊗ₜ[R] Twist.push p a)
  rw [compRelativeFrob_tmul]
  simp only [E, LinearEquiv.trans_apply, ofTensorProductEquivOfFiniteNoetherian_apply,
    ofTensorProduct_tmul, _root_.map_smul]
  exact congrArg (b • ·) (twistBase_of (p := p) I a).symm
theorem completion_frob_pushout (ff : (frobenius R p).Finite) :
    IsPushout (CommRingCat.ofHom (algebraMap R (AdicCompletion I R)))
      (CommRingCat.ofHom (frobenius R p))
      (CommRingCat.ofHom (frobenius (AdicCompletion I R) p))
      (CommRingCat.ofHom (algebraMap R (AdicCompletion I R))) := by
  let B := AdicCompletion I R
  let E := (RingEquiv.ofBijective (compRelativeFrob (p := p) I).toRingHom
      (compRelativeFrob_bijective (p := p) I ff)).toCommRingCatIso
  have h := CommRingCat.isPushout_tensorProduct R B (Twist p R)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) E ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change compRelativeFrob (p := p) I (b ⊗ₜ[R] Twist.push p 1) = frobenius B p b
    rw [compRelativeFrob_tmul, map_one]
    change b^p * 1 = b^p
    simp
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change compRelativeFrob (p := p) I (1 ⊗ₜ[R] Twist.push p a) = algebraMap R B a
    rw [compRelativeFrob_tmul, one_smul]
    rfl
#print axioms completion_frob_pushout
#print axioms twistBaseB
#print axioms twistBase
end Frob
#print axioms cofinal


end
end FRegularity.Excellence.GBridge
