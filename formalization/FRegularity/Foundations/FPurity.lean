module

public import FRegularity.Foundations.FRegularStrong
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p]

/-- Underlying additive group of R with scalars restricted along F^e. -/
@[expose] def FrobeniusSpace (_p _e : ℕ) (R : Type u) := R

instance (p e : ℕ) : AddCommGroup (FrobeniusSpace p e R) := inferInstanceAs (AddCommGroup R)

noncomputable instance (e : ℕ) : Module R (FrobeniusSpace p e R) :=
  Module.compHom R (iterateFrobenius R p e)

@[expose] def pushF (p e : ℕ) : R →+ FrobeniusSpace p e R := AddMonoidHom.id R

theorem pushF_smul (e : ℕ) (r x : R) :
    pushF p e (r ^ (p^e) * x) = r • pushF p e x := rfl

/-- The R-linear map R → F_*^e R sending 1 to F_*^e δ. -/
@[expose] noncomputable def frobeniusTestMap (p e : ℕ) [ExpChar R p] (δ : R) :
    R →ₗ[R] FrobeniusSpace p e R :=
  LinearMap.toSpanSingleton R _ (pushF p e δ)

theorem frobeniusTestMap_apply (e : ℕ) (r δ : R) :
    frobeniusTestMap p e δ r = pushF p e (r ^ (p^e) * δ) := rfl

private theorem noninjective_tensor {M : Type u} [AddCommGroup M] [Module R M]
    {I : Ideal R} (g : R →ₗ[R] M) {z : R} (hz : z ∉ I)
    (h : g z ∈ (I • ⊤ : Submodule R M)) :
    ¬ Function.Injective (g.lTensor (R ⧸ I)) :=
  fun hinj ↦
    have him : (1 : R ⧸ I) ⊗ₜ[R] g z = 0 :=
      (TensorProduct.quotTensorEquivQuotSMul M I).injective
        (by rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero]
            exact (Submodule.Quotient.mk_eq_zero _).mpr h)
    have hzero : (1 : R ⧸ I) ⊗ₜ[R] z = 0 := hinj (by
      rw [LinearMap.lTensor_tmul, him, map_zero])
    hz (Ideal.Quotient.eq_zero_iff_mem.mp (by
      simpa [Algebra.smul_def] using congrArg (TensorProduct.rid R (R ⧸ I)) hzero))

/-- A single cyclic module detects non-purity for every exponent, even zero. -/
theorem noninjective_frobenius_tensor {I : Ideal R} {t δ x : R} {e : ℕ}
    (nonmem : ∀ n : ℕ, t ^ n * x ∉ I)
    (membership : ∃ n : ℕ, t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) :
    ¬ Function.Injective ((frobeniusTestMap p e δ).lTensor (R ⧸ I)) :=
  let ⟨n,hn⟩ := membership
  have hle : n ≤ n * p ^ e := Nat.le_mul_of_pos_right n (expChar_pow_pos R p e)
  have hexp : t ^ (n * p ^ e) = t ^ (n * p ^ e - n) * t ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hmul : (t ^ n * x) ^ (p ^ e) * δ =
      t ^ (n * p ^ e - n) * (t ^ n * δ * x ^ (p ^ e)) := by
    simp only [mul_pow, ← pow_mul, hexp, mul_assoc, mul_left_comm, mul_comm]
  have hin : (t ^ n * x) ^ (p ^ e) * δ ∈ frobeniusPower p e I :=
    hmul ▸ (frobeniusPower p e I).mul_mem_left _ hn
  noninjective_tensor (frobeniusTestMap p e δ) (nonmem n)
    (mem_smul_top_of_mem_frobeniusPower (φ := pushF p e) (pushF_smul e) hin)

end FRegularity
