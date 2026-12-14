module

public import FRegularity.Foundations.FRegularWeak
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of Frobenius pushforwards over the prime field

On the additive group of `B = k ⊗[𝔽_p] R`, restriction of scalars along
`id ⊗ F_R^e` models `k ⊗[𝔽_p] F_*^e R`. Restriction along `F_B^e` gives
`F_*^e B`. The isomorphism between these two actions uses perfection only on
the coefficient field and places no restriction on its cardinality.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped TensorProduct

namespace FRegularity.WeakLocus

variable (p : ℕ) [Fact p.Prime] (k R : Type) [Field k] [CommRing R]
  [CharP k p] [CharP R p] [Algebra (ZMod p) k] [Algebra (ZMod p) R]

local notation "B" => (k ⊗[ZMod p] R)

theorem tensorCharP : CharP B p :=
  haveI : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  charP_of_injective_ringHom
    (f := Algebra.TensorProduct.includeLeftRingHom (R := ZMod p) (A := k))
    (Algebra.TensorProduct.includeLeft_injective (S := k) (A := k)
      (algebraMap (ZMod p) R).injective) p

attribute [local instance] tensorCharP

variable (e : ℕ)

/-- The scalar action on the extension of the Frobenius pushforward of `R`. -/
@[expose] noncomputable def tensorRightFrobenius : B →ₐ[ZMod p] B :=
  let F := iterateFrobenius R p e
  let f : R →ₐ[ZMod p] R := ⟨F, RingHom.congr_fun
    (Subsingleton.elim (F.comp (algebraMap (ZMod p) R)) (algebraMap (ZMod p) R))⟩
  Algebra.TensorProduct.map (AlgHom.id (ZMod p) k) f

omit [CharP k p] in
@[simp] theorem tensorRightFrobenius_tmul (a : k) (r : R) :
    tensorRightFrobenius p k R e (a ⊗ₜ[ZMod p] r) = a ⊗ₜ[ZMod p] (r ^ (p ^ e)) := rfl

omit [CharP k p] in
theorem tensorRightFrobenius_mul_tmul (b a : k) (s r : R) :
    tensorRightFrobenius p k R e (b ⊗ₜ[ZMod p] s) * (a ⊗ₜ[ZMod p] r) =
      (b * a) ⊗ₜ[ZMod p] (s ^ (p ^ e) * r) :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

variable [PerfectRing k p]

/-- Apply the iterated Frobenius on the coefficient field only. -/
@[expose] noncomputable def tensorCoeffFrobenius : B ≃ₐ[ZMod p] B :=
  let F := iterateFrobeniusEquiv k p e
  let f : k ≃ₐ[ZMod p] k := AlgEquiv.ofRingEquiv (f := F) (RingHom.congr_fun
    (Subsingleton.elim (F.toRingHom.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) k)))
  Algebra.TensorProduct.congr f (AlgEquiv.refl : R ≃ₐ[ZMod p] R)

theorem tensorFrobenius_factor (x : B) :
    tensorCoeffFrobenius p k R e (tensorRightFrobenius p k R e x) =
      iterateFrobenius B p e x :=
  TensorProduct.inductionOn x
    (fun a r => (Algebra.TensorProduct.tmul_pow (R := ZMod p) a r (p ^ e)).symm)
    (fun x y hx hy => by simp only [map_add, hx, hy])

/-- Scalar extension identifies the Frobenius pushforwards as `B`-modules. -/
@[expose] noncomputable def tensorFrobeniusLinearEquiv :
    @LinearEquiv B B _ _ (RingHom.id B) (RingHom.id B) _ _ B B _ _
      (Module.compHom B (tensorRightFrobenius p k R e).toRingHom)
      (Module.compHom B (iterateFrobenius B p e)) :=
  let φ := tensorCoeffFrobenius p k R e
  @AddEquiv.toLinearEquiv B B B _ _ _
    (Module.compHom B (tensorRightFrobenius p k R e).toRingHom)
    (Module.compHom B (iterateFrobenius B p e)) φ.toAddEquiv
    (fun c x => (map_mul φ (tensorRightFrobenius p k R e c) x).trans
      (congrArg (· * φ x) (tensorFrobenius_factor p k R e c)))

@[simp] theorem tensorFrobeniusLinearEquiv_tmul (a : k) (r : R) :
    tensorFrobeniusLinearEquiv p k R e (a ⊗ₜ[ZMod p] r) =
      (a ^ (p ^ e)) ⊗ₜ[ZMod p] r := rfl

@[simp] theorem tensorFrobeniusLinearEquiv_symm_tmul (a : k) (r : R) :
    (tensorFrobeniusLinearEquiv p k R e).symm (a ⊗ₜ[ZMod p] r) =
      (iterateFrobeniusEquiv k p e).symm a ⊗ₜ[ZMod p] r := rfl

/-- Both scalar actions in the linear equivalence, written as products on `B`. -/
theorem tensorFrobeniusLinearEquiv_mul (c x : B) :
    tensorFrobeniusLinearEquiv p k R e (tensorRightFrobenius p k R e c * x) =
      c ^ (p ^ e) * tensorFrobeniusLinearEquiv p k R e x :=
  (tensorFrobeniusLinearEquiv p k R e).map_smul c x

/-- In particular the inverse transports the input to a splitting unchanged. -/
@[simp] theorem tensorFrobeniusLinearEquiv_symm_one_tmul (r : R) :
    (tensorFrobeniusLinearEquiv p k R e).symm ((1 : k) ⊗ₜ[ZMod p] r) =
      (1 : k) ⊗ₜ[ZMod p] r :=
  congrArg (fun a : k => a ⊗ₜ[ZMod p] r) (map_one (iterateFrobeniusEquiv k p e).symm)

/-- An inverse-linear map with values in a `B`-module extends from the right
factor, preserving every prescribed value on `1 ⊗ r`. The right factor acts
on the target via `R → B`. -/
theorem extend_frobeniusInverseLinear {M : Type} [AddCommGroup M] [Module B M]
    (f : R →+ M)
    (hf : ∀ s r : R, f (s ^ (p ^ e) * r) = ((1 : k) ⊗ₜ[ZMod p] s) • f r) :
    ∃ g : B →+ M, IsFrobeniusInverseLinear p e g ∧
      ∀ r : R, g ((1 : k) ⊗ₜ[ZMod p] r) = f r :=
  letI := Module.compHom M (algebraMap (ZMod p) B)
  let w : k →+ R →+ M :=
    ((smulAddHom B (R →+ M)).flip f).comp (algebraMap k B).toAddMonoidHom
  let h : B →+ M := TensorProduct.liftAddHom w fun c a r =>
    (ZMod.map_smul (w.flip r) c a).trans (ZMod.map_smul (w a) c r).symm
  have ht (a : k) (r : R) : h (a ⊗ₜ[ZMod p] r) = (a ⊗ₜ[ZMod p] (1 : R)) • f r := rfl
  have hp (b a : k) (s r : R) :
      h (tensorRightFrobenius p k R e (b ⊗ₜ[ZMod p] s) * (a ⊗ₜ[ZMod p] r)) =
        (b ⊗ₜ[ZMod p] s) • h (a ⊗ₜ[ZMod p] r) := by
    simp only [tensorRightFrobenius_mul_tmul, ht, hf, ← mul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hx (b : k) (s : R) (x : B) :
      h (tensorRightFrobenius p k R e (b ⊗ₜ[ZMod p] s) * x) = (b ⊗ₜ[ZMod p] s) • h x :=
    TensorProduct.inductionOn x (fun a r => hp b a s r)
      (fun y z hy hz => by simp only [mul_add, map_add, hy, hz, smul_add])
  have hs (c x : B) : h (tensorRightFrobenius p k R e c * x) = c • h x :=
    TensorProduct.inductionOn c (fun b s => hx b s x)
      (fun y z hy hz => by simp only [map_add, add_mul, hy, hz, add_smul])
  let φ := (tensorFrobeniusLinearEquiv p k R e).symm
  ⟨h.comp (tensorCoeffFrobenius p k R e).symm.toAddEquiv.toAddMonoidHom,
    fun c x => (congrArg h (φ.map_smul c x)).trans (hs c (φ x)),
    fun r => (congrArg h (tensorFrobeniusLinearEquiv_symm_one_tmul p k R e r)).trans
      ((ht 1 r).trans (one_smul B (f r)))⟩

/-- In particular an interpolation map `F_*^e R → R/I` sending `d` to `1`
gives the corresponding map `F_*^e B → B/IB` at the same exponent. -/
theorem extend_frobeniusInverseLinear_quotient (I : Ideal R) (d : R)
    (f : R →+ R ⧸ I) (hf : IsFrobeniusInverseLinear p e f) (hd : f d = 1) :
    let ι : R →+* B := Algebra.TensorProduct.includeRight.toRingHom
    ∃ g : B →+ B ⧸ I.map ι, IsFrobeniusInverseLinear p e g ∧ g (ι d) = 1 :=
  let ι : R →+* B := Algebra.TensorProduct.includeRight.toRingHom
  let F := Ideal.quotientMap (I.map ι) ι (Ideal.le_comap_map (I := I))
  have h (s r : R) : F (f (s ^ (p ^ e) * r)) = ι s • F (f r) :=
    (congrArg F (hf s r)).trans (map_mul F (Ideal.Quotient.mk I s) (f r))
  let ⟨g, hg, hgd⟩ := extend_frobeniusInverseLinear p k R e
    (F.toAddMonoidHom.comp f) h
  ⟨g, hg, (hgd d).trans ((congrArg F hd).trans (map_one F))⟩

end FRegularity.WeakLocus
