module

public import FRegularity.Foundations.FRegularWeak
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Inverse-linear maps after adic completion

Extend an inverse-linear map for a fixed Frobenius exponent by taking
Cauchy representatives on a cofinal subsequence. The exponent and the
prescribed value are unchanged. The target can be any module; for
quotients over a Noetherian ring we identify the completed target
with the corresponding quotient of the completed ring.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity
open AdicCompletion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {p e : ℕ} [ExpChar R p]

/-- An adic modulus of continuity, uniform in both the target and the functional. -/
theorem exists_frobenius_modulus (I : Ideal R) (hI : I.FG) (p e : ℕ) [ExpChar R p] :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, I ^ (c * n) ≤ frobeniusPower p e (I ^ n) := by
  have h : I ≤ (frobeniusPower p e I).radical := fun x hx =>
    ⟨p ^ e, Ideal.mem_map_of_mem (iterateFrobenius R p e) hx⟩
  obtain ⟨c,hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h hI
  refine ⟨c+1, Nat.succ_pos _, fun n => ?_⟩
  rw [pow_mul, frobeniusPower, Ideal.map_pow]
  exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ c)).trans hc) n

/-- Inverse-linear maps into a module extend to the completions. -/
theorem IsFrobeniusInverseLinear.exists_completion (I : Ideal R) (hI : I.FG)
    {φ : R →+ M} (hφ : IsFrobeniusInverseLinear p e φ) :
    ∃ ψ : AdicCompletion I R →+ AdicCompletion I M, IsFrobeniusInverseLinear p e ψ ∧
      ∀ x : R, ψ (algebraMap R (AdicCompletion I R) x) = of I M (φ x) := by
  obtain ⟨c,hc,hmod⟩ := exists_frobenius_modulus I hI p e
  have hcont {n : ℕ} {x y : R} (h : x - y ∈ I ^ (c * n)) :
      φ x ≡ φ y [SMOD (I ^ n • ⊤ : Submodule R M)] := by
    rw [SModEq.sub_mem, ← map_sub]
    exact mem_smul_top_of_mem_frobeniusPower hφ (hmod n h)
  choose a ha using mk_surjective I R
  have ha' (x : AdicCompletion I R) (n : ℕ) :
      evalₐ I n x = Ideal.Quotient.mk (I ^ n) ((a x).val n) := by
    conv => lhs; rw [← ha x, evalₐ_mk]
  let b (x : AdicCompletion I R) : AdicCauchySequence I M :=
    ⟨fun n => φ ((a x).val (c * n)), by
      intro m n hmn
      apply hcont
      have h := (a x).property (Nat.mul_le_mul_left c hmn)
      simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using h⟩
  let g (x : AdicCompletion I R) := mk I M (b x)
  have hg (x : AdicCompletion I R) (n : ℕ) (z : R)
      (hz : evalₐ I (c * n) x = Ideal.Quotient.mk _ z) :
      (g x).val n = Submodule.Quotient.mk (φ z) := by
    rw [ha'] at hz
    exact hcont (n := n) (Ideal.Quotient.eq.mp hz)
  have hg_add (x y : AdicCompletion I R) : g (x + y) = g x + g y := by
    apply AdicCompletion.ext
    intro n
    rw [hg _ n ((a x).val (c*n) + (a y).val (c*n)) (by rw [map_add, ha' x, ha' y, map_add]),
      map_add]
    rfl
  let ψ : AdicCompletion I R →+ AdicCompletion I M :=
    { toFun := g
      map_add' := hg_add
      map_zero' := add_left_cancel (by simpa only [add_zero] using (hg_add 0 0).symm) }
  refine ⟨ψ, ?_, ?_⟩
  · intro r x
    change g (r ^ (p ^ e) * x) = r • g x
    apply AdicCompletion.ext
    intro n
    have hr : r.val n = Submodule.Quotient.mk ((a r).val (c*n)) := by
      conv => lhs; rw [← ha r]
      exact (a r).property (Nat.le_mul_of_pos_left n hc)
    rw [hg _ n (((a r).val (c*n)) ^ (p ^ e) * (a x).val (c*n))
        (by rw [map_mul, map_pow, ha' r, ha' x, map_mul, map_pow]),
      hφ, smul_eval, hr]
    rfl
  · intro x
    apply AdicCompletion.ext
    intro n
    exact hg _ n x (by rw [AdicCompletion.algebraMap_apply, evalₐ_of]; rfl)

/-- This form is suitable for carrying a normalization condition into a quotient
of the completion. Neither the Frobenius exponent nor the ideal changes. -/
theorem IsFrobeniusInverseLinear.exists_completion_quotient [IsNoetherianRing R]
    (I J : Ideal R) {δ : R} {φ : R →+ (R ⧸ J)}
    (hφ : IsFrobeniusInverseLinear p e φ) (hδ : φ δ = 1) :
    ∃ ψ : AdicCompletion I R →+ (AdicCompletion I R ⧸ J.map (algebraMap R (AdicCompletion I R))),
      IsFrobeniusInverseLinear p e ψ ∧ ψ (algebraMap R (AdicCompletion I R) δ) = 1 := by
  obtain ⟨f,hf,hof⟩ := hφ.exists_completion I I.fg_of_isNoetherianRing
  let α := (ofTensorProductEquivOfFiniteNoetherian I (R ⧸ J)).symm
  let β := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (AdicCompletion I R) J
  let g := α.trans β.symm.toLinearEquiv
  refine ⟨g.toLinearMap.toAddMonoidHom.comp f, ?_, ?_⟩
  · intro r x
    change g (f _) = r • g (f x)
    rw [hf, map_smul]
  · change g (f _) = 1
    rw [hof, hδ]
    apply β.injective
    change β (β.symm (α _)) = β 1
    rw [AlgEquiv.apply_symm_apply, map_one β]
    exact ofTensorProductEquivOfFiniteNoetherian_symm_of I (R ⧸ J) 1

/-- In particular, maps normalized modulo the prescribed power of a parameter
extend to maps normalized modulo the same power of its image. -/
theorem IsFrobeniusInverseLinear.exists_completion_mod_pow [IsNoetherianRing R]
    (I : Ideal R) {t δ : R} {m : ℕ} {φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ m)}
    (hφ : IsFrobeniusInverseLinear p e φ) (hδ : φ δ = 1) :
    ∃ ψ : AdicCompletion I R →+ (AdicCompletion I R ⧸
        (Ideal.span {algebraMap R (AdicCompletion I R) t} : Ideal (AdicCompletion I R)) ^ m),
      IsFrobeniusInverseLinear p e ψ ∧ ψ (algebraMap R (AdicCompletion I R) δ) = 1 := by
  have h := hφ.exists_completion_quotient I _ hδ
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at h
  exact h

end FRegularity
