module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# The finite-free relative dual as an actual ideal

The pairing below uses an arbitrary nonzero coefficient functional, not
the field trace. Its injectivity and the common denominator do not need
separability and therefore work at the prime seven as well.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperDual
open scoped nonZeroDivisors
open Polynomial

universe u

variable {P B : Type u} [CommRing P] [IsDomain P] [CommRing B] [IsDomain B] [Algebra P B]

section Endomorphism

variable {M : Type u} [AddCommGroup M] [Module P M]

omit [IsDomain P] in
/-- An algebraic injective endomorphism divides a nonzero scalar, even
without assuming a two-sided cancellation property of the endomorphism. -/
private theorem exists_inverse_up_to_scalar (f : Module.End P M)
    (hf : Function.Injective f) (halg : IsAlgebraic P f) :
    ∃ d : P, d ≠ 0 ∧ ∃ g : Module.End P M, ∀ x : M, f (g x) = d • x := by
  obtain ⟨p, hp0, hp⟩ := halg
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [C_0, sub_zero, X_dvd_iff] at hpq hq
  rw [hpq, map_mul, aeval_X_pow] at hp
  have hfi (n : ℕ) : Function.Injective (f ^ n : Module.End P M) := by
    induction n with
    | zero => rw [pow_zero]; exact Function.injective_id
    | succ n ih => rw [pow_succ]; exact ih.comp hf
  have hz : aeval f q = 0 := by
    ext x
    apply hfi (rootMultiplicity 0 p)
    change ((f ^ rootMultiplicity 0 p) * aeval f q) x = (f ^ rootMultiplicity 0 p) 0
    rw [hp, map_zero]
    rfl
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := q)
  refine ⟨-(q.coeff 0), neg_ne_zero.mpr hq, aeval f r, fun x => ?_⟩
  have he := congrArg (aeval f) hr
  rw [map_sub, hz, zero_sub, aeval_C, map_mul, aeval_X, ← map_neg] at he
  exact DFunLike.congr_fun he.symm x

end Endomorphism

section Pairing

/-- The ordinary relative dual, embedded as an ideal, with the B-action
specified by precomposition with multiplication. -/
structure IdealDual (P B : Type u) [CommRing P] [CommRing B] [Algebra P B]
    (J : Ideal B) where
  equiv : Module.Dual P B ≃ₗ[P] J
  mult : ∀ (b : B) (ψ : Module.Dual P B),
    (equiv (ψ.comp (LinearMap.mulLeft P b)) : B) = b * (equiv ψ : B)

private def pairing (φ : Module.Dual P B) : B →ₗ[P] Module.Dual P B where
  toFun b := φ.comp (LinearMap.mulLeft P b)
  map_add' b c := by
    ext x
    change φ ((b + c) * x) = φ (b * x) + φ (c * x)
    rw [add_mul, map_add]
  map_smul' a b := by
    ext x
    change φ ((a • b) * x) = a • φ (b * x)
    rw [smul_mul_assoc, map_smul]

private theorem pairing_injective [Algebra.IsAlgebraic P B]
    (φ : Module.Dual P B) (hφ : φ ≠ 0) :
    Function.Injective (pairing φ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hne
  apply hφ
  apply LinearMap.ext
  intro y
  obtain ⟨z, a, ha, hz⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul P y hne
  change φ y = 0
  apply (mul_eq_zero.mp (show a * φ y = 0 by
    change a • φ y = 0
    rw [← map_smul, hz]
    exact DFunLike.congr_fun hx z)).resolve_left ha

private theorem dual_lift [Algebra.IsAlgebraic P B]
    (φ : Module.Dual P B) (hφ : φ ≠ 0) (d : P) (hd : d ≠ 0)
    (g : Module.Dual P B →ₗ[P] B) (hg : ∀ ψ : Module.Dual P B, pairing φ (g ψ) = d • ψ) :
    ∃ J : Ideal B, J ≠ ⊥ ∧ Nonempty (IdealDual P B J) := by
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro ψ hψ
    apply LinearMap.ext
    intro x
    have h := hg ψ
    rw [hψ, map_zero] at h
    exact (mul_eq_zero.mp (show d * ψ x = 0 from DFunLike.congr_fun h.symm x)).resolve_left hd
  have hm (b : B) (ψ : Module.Dual P B) :
      g (ψ.comp (LinearMap.mulLeft P b)) = b * g ψ := by
    apply pairing_injective φ hφ
    rw [hg]
    apply LinearMap.ext
    intro x
    change d * ψ (b * x) = φ (b * g ψ * x)
    rw [mul_comm b (g ψ), mul_assoc]
    exact DFunLike.congr_fun (hg ψ).symm (b * x)
  let J : Ideal B :=
    { carrier := Set.range g
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u + v, map_add g u v⟩
      zero_mem' := ⟨0, map_zero g⟩
      smul_mem' := by
        rintro b _ ⟨ψ, rfl⟩
        exact ⟨_, hm b ψ⟩ }
  let F := g.codRestrict (J.restrictScalars P) (fun x => ⟨x, rfl⟩)
  have hf : Function.Bijective F :=
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨J, ?_, ⟨⟨LinearEquiv.ofBijective F hf, hm⟩⟩⟩
  intro hJ
  have hy : g φ ∈ J := ⟨φ, rfl⟩
  rw [hJ, Ideal.mem_bot] at hy
  exact hφ (hi (hy.trans (map_zero g).symm))

end Pairing

/-- For a finite-free extension of domains the finite-free relative
dual is representable by a nonzero ideal. The action law is built into
`IdealDual` rather than inferred from any unproved duality statement. -/
theorem exists_idealDual {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : Module.Basis ι P B) : ∃ J : Ideal B, J ≠ ⊥ ∧ Nonempty (IdealDual P B J) := by
  classical
  let : Module.Finite P B := Module.Finite.of_basis e
  let i : ι := Classical.arbitrary ι
  let φ := e.coord i
  have hφ : φ ≠ 0 := by
    intro h
    have hx := DFunLike.congr_fun h (e i)
    simp only [φ, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      LinearMap.zero_apply, one_ne_zero] at hx
  let F : Module.End P B := e.toDualEquiv.symm.toLinearMap.comp (pairing φ)
  have hi : Function.Injective F := e.toDualEquiv.symm.injective.comp (pairing_injective φ hφ)
  obtain ⟨d, hd, g, hg⟩ := exists_inverse_up_to_scalar F hi
    (Algebra.IsAlgebraic.isAlgebraic F)
  apply dual_lift φ hφ d hd (g.comp e.toDualEquiv.symm.toLinearMap)
  intro ψ
  apply e.toDualEquiv.symm.injective
  rw [map_smul]
  exact hg (e.toDualEquiv.symm ψ)

end FRegularity.PaperDual

#print axioms FRegularity.PaperDual.exists_idealDual
