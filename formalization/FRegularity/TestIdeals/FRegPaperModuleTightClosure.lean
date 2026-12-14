module

public import FRegularity.Foundations.FRegularity

/-!
# Tight closure for submodules of finite modules over the actual vertex R

This verifies the contextual module-level assertion in the paper for its own
concrete ring, independently of the cited general theorem on weak regularity.
The Frobenius functor is the tensor with the previously fixed Frobenius twist.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperModuleTests

open scoped TensorProduct
open IsLocalRing

universe u v

variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p]

/-- Frobenius image of a quotient class, after multiplication by a coefficient
on the usual (untwisted) side of the Frobenius bimodule. The expression
`pushF p e d ⊗ₜ x` uses the twisted action only for forming the balanced tensor. -/
def ModuleFrobeniusVanish (M : Type v) [AddCommGroup M] [Module R M]
    (p e : ℕ) [ExpChar R p] (x : M) (d : R) : Prop :=
  (pushF p e d) ⊗ₜ[R] x = (0 : FrobeniusSpace p e R ⊗[R] M)

/-- Tight closure in a module means eventual vanishing of the quotient
class after Frobenius, with one fixed nonzero coefficient. -/
def MemModuleTightClosure (p : ℕ) [ExpChar R p]
    {M : Type v} [AddCommGroup M] [Module R M] (N : Submodule R M) (x : M) : Prop :=
  ∃ d : R, d ≠ 0 ∧ ∃ b : ℕ, ∀ e ≥ b,
    ModuleFrobeniusVanish (M ⧸ N) p e (Submodule.Quotient.mk x) d

/-- This tensor-quotient formulation is literally the usual Frobenius
image condition: the coefficient times the p^e-Frobenius image of x
belongs to the image of F^e(N)→F^e(M). -/
theorem moduleVanish_quotient_iff_image {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (e : ℕ) (x : M) (d : R) :
    ModuleFrobeniusVanish (M ⧸ N) p e (Submodule.Quotient.mk x) d ↔
      pushF p e d ⊗ₜ[R] x ∈ LinearMap.range
        (TensorProduct.map (LinearMap.id : FrobeniusSpace p e R →ₗ[R] FrobeniusSpace p e R)
          N.subtype) := by
  unfold ModuleFrobeniusVanish
  let q := TensorProduct.tensorQuotientEquiv (FrobeniusSpace p e R) N
  constructor
  · intro h
    apply (Submodule.Quotient.mk_eq_zero _).mp
    simpa only [q, TensorProduct.tensorQuotientEquiv_apply_mk_tmul, map_zero] using congrArg q h
  · intro h
    apply q.injective
    simpa only [q, TensorProduct.tensorQuotientEquiv_apply_mk_tmul, map_zero] using
      (Submodule.Quotient.mk_eq_zero _).mpr h

private def shiftLinear {s e : ℕ} {ψ : R →+ R}
    (hψ : IsFrobeniusInverseLinear p s ψ) :
    FrobeniusSpace p (e+s) R →ₗ[R] FrobeniusSpace p e R where
  toFun x := pushF p e (ψ x)
  map_add' x y :=
    (congrArg (pushF p e) (map_add ψ (show R from x) (show R from y))).trans
      (map_add (pushF p e) (ψ x) (ψ y))
  map_smul' r x := by
    change pushF p e (ψ (r ^ (p ^ (e+s)) * (show R from x))) = r • pushF p e (ψ x)
    rw [show r ^ (p ^ (e+s)) = (r ^ (p ^ e)) ^ (p ^ s) by rw [pow_add,pow_mul],
      hψ, smul_eq_mul]
    exact pushF_smul e r (ψ x)

private theorem shiftLinear_apply {s e : ℕ} {ψ : R →+ R}
    (hψ : IsFrobeniusInverseLinear p s ψ) (d : R) :
    shiftLinear (e := e) hψ (pushF p (e+s) d) = pushF p e (ψ d) := rfl

private def inverseToLinear {Q : Type v} [AddCommGroup Q] [Module R Q] {e : ℕ}
    {ψ : R →+ Q} (hψ : IsFrobeniusInverseLinear p e ψ) :
    FrobeniusSpace p e R →ₗ[R] Q where
  toFun x := ψ x
  map_add' x y := map_add ψ (show R from x) (show R from y)
  map_smul' r x := hψ r x

private theorem inverseToLinear_apply {Q : Type v} [AddCommGroup Q] [Module R Q]
    {e : ℕ} {ψ : R →+ Q} (hψ : IsFrobeniusInverseLinear p e ψ) (d : R) :
    inverseToLinear hψ (pushF p e d) = ψ d := rfl

private theorem moduleVanish_shift {M : Type v} [AddCommGroup M] [Module R M]
    {x : M} {d : R} {e s : ℕ} {ψ : R →+ R}
    (hψ : IsFrobeniusInverseLinear p s ψ) (h : ModuleFrobeniusVanish M p (e+s) x d) :
    ModuleFrobeniusVanish M p e x (ψ d) := by
  change pushF p (e+s) d ⊗ₜ[R] x = 0 at h
  unfold ModuleFrobeniusVanish
  exact by simpa only [LinearMap.rTensor_tmul, shiftLinear_apply, map_zero] using
    congrArg ((shiftLinear hψ).rTensor M) h

private theorem moduleVanish_mem_smul {M : Type v} [AddCommGroup M] [Module R M]
    {x : M} {d : R} {e : ℕ} {J : Ideal R} {φ : R →+ (R ⧸ J)}
    (hφ : IsFrobeniusInverseLinear p e φ) (h1 : φ d = 1) (h : ModuleFrobeniusVanish M p e x d) :
    x ∈ (J • ⊤ : Submodule R M) := by
  change pushF p e d ⊗ₜ[R] x = 0 at h
  have hzero : (1 : R ⧸ J) ⊗ₜ[R] x = 0 := by
    simpa only [LinearMap.rTensor_tmul, inverseToLinear_apply, h1, map_zero] using
      congrArg ((inverseToLinear hφ).rTensor M) h
  apply (Submodule.Quotient.mk_eq_zero _).mp
  simpa only [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] using
    congrArg (TensorProduct.quotTensorEquivQuotSMul M J) hzero

/-- The same approximation and coefficient-replacement argument applies to
all finite modules, not only quotients by ideals. -/
theorem moduleTightClosure_eq_of_approximations [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    {t δ : R} (ht : t ∈ maximalIdeal R)
    (maps : ∀ (d : R), d ≠ 0 → ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ e : ℕ, ∃ φ : R →+ R,
      IsFrobeniusInverseLinear p e φ ∧ φ d = δ ^ ℓ)
    (approximation : ∀ ℓ M : ℕ, 0 < ℓ → ∀ b : ℕ, ∃ e ≥ b,
      ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
        IsFrobeniusInverseLinear p e φ ∧ φ (δ ^ ℓ) = 1)
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Submodule R M) (x : M) : MemModuleTightClosure p N x ↔ x ∈ N := by
  constructor
  · rintro ⟨d,hd,b,hAll⟩
    obtain ⟨ℓ,hℓ,s,ψ,hψ,hψd⟩ := maps d hd
    let K : Ideal R := Ideal.span {t}
    have hK : K ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
    let xbar : M ⧸ N := Submodule.Quotient.mk x
    have hm (j : ℕ) : xbar ∈ (K^j • ⊤ : Submodule R (M ⧸ N)) := by
      obtain ⟨e,he,φ,hφ,h1⟩ := approximation ℓ j hℓ b
      have hδV : ModuleFrobeniusVanish (M ⧸ N) p e xbar (δ^ℓ) := by
        rw [← hψd]
        exact moduleVanish_shift hψ (hAll (e+s) (he.trans (Nat.le_add_right e s)))
      exact moduleVanish_mem_smul hφ h1 hδV
    have hh : xbar ∈ (⨅ j : ℕ, K^j • ⊤ : Submodule R (M ⧸ N)) :=
      (Submodule.mem_iInf _).mpr hm
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing K hK] at hh
    exact (Submodule.Quotient.mk_eq_zero N).mp ((Submodule.mem_bot R).mp hh)
  · intro hx
    refine ⟨1,one_ne_zero,0,fun e _ ↦ ?_⟩
    unfold ModuleFrobeniusVanish
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hx, TensorProduct.tmul_zero]

/-- All-exponent vanishing on the quotient for a fixed coefficient. -/
def ModuleEveryExponent (p : ℕ) [ExpChar R p]
    {M : Type v} [AddCommGroup M] [Module R M] (N : Submodule R M) (x : M) (d : R) : Prop :=
  ∀ e : ℕ, ModuleFrobeniusVanish (M ⧸ N) p e (Submodule.Quotient.mk x) d

/-- Exact finite-module statements, constructed before specializing the ring. -/
structure ModuleTightClosureData (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p] : Prop where
  eqMem (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Submodule R M) (x : M) : MemModuleTightClosure p N x ↔ x ∈ N
  testElement (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Submodule R M) (x : M) (d : R) :
    d ≠ 0 → (MemModuleTightClosure p N x ↔ ModuleEveryExponent p N x d)

private theorem moduleDataOfApproximations [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    {t δ : R} (ht : t ∈ maximalIdeal R)
    (maps : ∀ (d : R), d ≠ 0 → ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ e : ℕ, ∃ φ : R →+ R,
      IsFrobeniusInverseLinear p e φ ∧ φ d = δ ^ ℓ)
    (approximation : ∀ ℓ M : ℕ, 0 < ℓ → ∀ b : ℕ, ∃ e ≥ b,
      ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
        IsFrobeniusInverseLinear p e φ ∧ φ (δ ^ ℓ) = 1) :
    ModuleTightClosureData.{u,v} R p := by
  refine ⟨fun _ _ _ _ N x => moduleTightClosure_eq_of_approximations ht maps approximation N x, ?_⟩
  intro M _ _ _ N x d hd
  constructor
  · intro h e
    have hx := (moduleTightClosure_eq_of_approximations ht maps approximation N x).mp h
    unfold ModuleFrobeniusVanish
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hx, TensorProduct.tmul_zero]
  · intro h
    exact ⟨d,hd,0,fun e _ ↦ h e⟩

set_option backward.isDefEq.respectTransparency false in
/-- The finite-module argument for the manuscript's actual ring. This does not
assume or formalize the general theorem for arbitrary weakly regular rings. -/
theorem closedVertex_module_data (p : ℕ) [Fact p.Prime] :
    ModuleTightClosureData.{0,v} (InterpolationClosedRing p) p := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let : IsNoetherianRing R := isNoetherianRing_interpolationVertexRing p
  apply moduleDataOfApproximations (R := R) (p := p) (δ := interpolationVertexWitness t)
    (interpolationVertexParameter_mem_maximalIdeal
      (interpolationCoefficientParameter_mem_maximalIdeal p))
  · exact power_maps (R := R) (S := InterpolationWitnessLocalization p)
      (finite_frobenius_interpolationVertexRing p) (interpolationVertexWitness_ne_zero t)
      (stronglyFRegular_interpolationVertexWitnessLocalization (L := InterpolationWitnessLocalization p) p)
  · intro ℓ Mprec hℓ b
    obtain ⟨E,hE⟩ := exists_interpolationVertex_approximations p (M := Mprec) hℓ
    exact ⟨max b E, le_max_left _ _, hE _ (le_max_right _ _)⟩

set_option backward.isDefEq.respectTransparency false in
theorem closedVertex_moduleTightClosure_iff_mem (p : ℕ) [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [Module (InterpolationClosedRing p) M]
    [Module.Finite (InterpolationClosedRing p) M] (N : Submodule (InterpolationClosedRing p) M)
    (x : M) : MemModuleTightClosure (R := InterpolationClosedRing p) p N x ↔ x ∈ N :=
  (closedVertex_module_data p).eqMem M N x

set_option backward.isDefEq.respectTransparency false in
/-- Every nonzero coefficient is a finitistic module test element for the actual R. -/
theorem closedVertex_module_test_element (p : ℕ) [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [Module (InterpolationClosedRing p) M]
    [Module.Finite (InterpolationClosedRing p) M] (N : Submodule (InterpolationClosedRing p) M)
    (x : M) {d : InterpolationClosedRing p} (hd : d ≠ 0) :
    MemModuleTightClosure (R := InterpolationClosedRing p) p N x ↔
      ModuleEveryExponent (R := InterpolationClosedRing p) p N x d :=
  (closedVertex_module_data p).testElement M N x d hd

end FRegularity.PaperModuleTests

#print axioms FRegularity.PaperModuleTests.moduleVanish_quotient_iff_image
#print axioms FRegularity.PaperModuleTests.closedVertex_moduleTightClosure_iff_mem
#print axioms FRegularity.PaperModuleTests.closedVertex_module_test_element
