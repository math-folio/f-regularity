module

public import FRegularity.Completion.FRegPaperTwistCompletion
public import FRegularity.Completion.FRegPaperPowerSeries
public import FRegularity.Frobenius.FPolynomialTrace
public import FRegularity.Frobenius.FPolynomialTraceLocalization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Frobenius base change on principal opens of a completion -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity
open scoped TensorProduct
open CompletedTwist
open TensorProduct.AlgebraTensorModule

universe u v w x

section Localization

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  (M : Submonoid R) [IsLocalization M S] (p e : ℕ) [ExpChar R p] [ExpChar S p]

/-- A localized Frobenius twist is the localization of the original one. -/
theorem exists_localization_twist_equiv (S : Type v) [CommRing S] [Algebra R S]
    [IsLocalization M S] [ExpChar S p] :
    Nonempty ((S ⊗[R] FrobeniusSpace p e R) ≃ₗ[S] FrobeniusSpace p e S) := by
  let := Module.compHom (FrobeniusSpace p e S) (algebraMap R S)
  let : IsScalarTower R S (FrobeniusSpace p e S) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : FrobeniusSpace p e R →ₗ[R] FrobeniusSpace p e S :=
    { toFun := algebraMap R S
      map_add' := map_add _
      map_smul' := by
        intro r z
        change algebraMap R S (r ^ (p ^ e) * (forgetF p e z)) =
          (algebraMap R S r) ^ (p ^ e) * algebraMap R S (forgetF p e z)
        rw [map_mul, map_pow] }
  have : IsLocalizedModule M f := by
    constructor
    · intro s
      rw [← (Algebra.lsmul R (A := S) R (FrobeniusSpace p e S)).commutes]
      exact (IsLocalization.map_units S s).map _
    · intro y
      obtain ⟨⟨r,s⟩,hs⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p)
        (S := S) e (forgetF p e y)
      refine ⟨⟨pushF p e r,s⟩, ?_⟩
      change (algebraMap R S (s : R)) ^ (p ^ e) * (forgetF p e y) = algebraMap R S r
      rw [← hs, ← map_pow]
      exact IsLocalization.mk'_spec' S r (s ^ (p ^ e))
    · intro r s hrs
      obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists M S (x := (forgetF p e r)) (y := (forgetF p e s))).mp hrs
      refine ⟨c, ?_⟩
      change (c : R) ^ (p ^ e) * (forgetF p e r) = (c : R) ^ (p ^ e) * (forgetF p e s)
      have hpow : (c : R) ^ (p ^ e) = (c : R) ^ (p ^ e - 1) * c := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt (expChar_pow_pos R p e))]
      rw [hpow, mul_assoc, hc, mul_assoc]
  exact ⟨(IsLocalizedModule.isBaseChange M S f).equiv⟩

include M in
theorem free_twist_localization [Module.Free R (FrobeniusSpace p e R)] :
    Module.Free S (FrobeniusSpace p e S) := by
  obtain ⟨g⟩ := exists_localization_twist_equiv M p e S
  exact Module.Free.of_equiv g

end Localization

section Square

variable {R : Type u} {S : Type v} {T : Type w} {U : Type x}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] [Algebra R T] [Algebra R U]
    [Algebra T U] [Algebra S U] [IsScalarTower R T U] [IsScalarTower R S U]
    {p : ℕ} [ExpChar R p] [ExpChar S p] [ExpChar T p] [ExpChar U p]

/-- Transport freeness from one localization to the other side of a
commutative square whose horizontal Frobenius twists are related by base change. -/
theorem free_twist_square (M : Submonoid R) [IsLocalization M T]
    (N : Submonoid S) [IsLocalization N U] {e : ℕ}
    (g : FrobeniusSpace p e S ≃ₗ[S] S ⊗[R] FrobeniusSpace p e R)
    (h : Module.Free T (FrobeniusSpace p e T)) : Module.Free U (FrobeniusSpace p e U) := by
  obtain ⟨gT⟩ := exists_localization_twist_equiv M p e T
  obtain ⟨gU⟩ := exists_localization_twist_equiv N p e U
  let a : (U ⊗[T] FrobeniusSpace p e T) ≃ₗ[U] U ⊗[R] FrobeniusSpace p e R :=
    (gT.symm.baseChange T U _ _).trans (cancelBaseChange R T U U _)
  let b : (U ⊗[S] FrobeniusSpace p e S) ≃ₗ[U] U ⊗[R] FrobeniusSpace p e R :=
    (g.baseChange S U _ _).trans (cancelBaseChange R S U U _)
  exact Module.Free.of_equiv (a.trans (b.symm.trans gU))

end Square

/-- Specialization of the square to completion followed by a principal open. -/
theorem free_twist_away_completion {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) {p : ℕ} [ExpChar R p] [ExpChar (AdicCompletion I R) p]
    {δ : R} (T : Type v) [CommRing T] [Algebra R T] [ExpChar T p]
    [IsLocalization.Away δ T]
    (U : Type w) [CommRing U] [Algebra (AdicCompletion I R) U] [ExpChar U p]
    [IsLocalization.Away (algebraMap R (AdicCompletion I R) δ) U]
    (hf : (frobenius R p).Finite) {e : ℕ}
    (h : Module.Free T (FrobeniusSpace p e T)) :
    Module.Free U (FrobeniusSpace p e U) := by
  let S := AdicCompletion I R
  let := ((algebraMap S U).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  have hu (s : Submonoid.powers δ) : IsUnit (algebraMap R U s) := by
    obtain ⟨x,n,rfl⟩ := s
    rw [IsScalarTower.algebraMap_apply R S U, map_pow]
    exact IsLocalization.map_units U (⟨(algebraMap R S δ)^n, n, rfl⟩ :
      Submonoid.powers (algebraMap R S δ))
  let := (IsLocalization.lift (S := T) hu).toAlgebra
  let : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq (S := T) hu x).symm
  obtain ⟨g,_⟩ := exists_completion_twist_tensor_equiv I p e hf
  exact free_twist_square (Submonoid.powers δ) (Submonoid.powers (algebraMap R S δ)) g h

/-- Change coordinates on the scalar ring, preserving a free Frobenius twist. -/
theorem free_twist_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {p e : ℕ} [ExpChar R p] [ExpChar S p] (g : R ≃+* S)
    (h : Module.Free R (FrobeniusSpace p e R)) :
    Module.Free S (FrobeniusSpace p e S) := by
  let : RingHomInvPair g.toRingHom g.symm.toRingHom := RingHomInvPair.of_ringEquiv g
  let : RingHomInvPair g.symm.toRingHom g.toRingHom := RingHomInvPair.of_ringEquiv_symm g
  let F : FrobeniusSpace p e R ≃ₛₗ[g.toRingHom] FrobeniusSpace p e S :=
    { toFun := g
      invFun := g.symm
      left_inv := g.left_inv
      right_inv := g.right_inv
      map_add' := map_add _
      map_smul' := by
        intro r z
        change g (r ^ (p ^ e) * forgetF p e z) =
          (g r) ^ (p ^ e) * g (forgetF p e z)
        rw [map_mul, map_pow] }
  exact Module.Free.of_equiv F


section PrimePolynomial
open MvPolynomial FormalSeries

variable {σ : Type*} [Finite σ] {p : ℕ} [Fact p.Prime]

private theorem exp_lt {q : ℕ} (a : σ → Fin q) (i : σ) :
    exponent a i < q := by rw [exponent_apply]; exact (a i).isLt

private theorem exp_inj {q : ℕ} : Function.Injective (exponent (σ := σ) (q := q)) := by
  intro a b h
  funext i
  apply Fin.ext
  rw [← exponent_apply, ← exponent_apply, h]

/-- The polynomial twists are free for every finite family of variables. -/
theorem free_twist_mvPolynomial_zmod (e : ℕ) :
    Module.Free (MvPolynomial σ (ZMod p)) (FrobeniusSpace p e (MvPolynomial σ (ZMod p))) := by
  classical
  let := Fintype.ofFinite σ
  let R := MvPolynomial σ (ZMod p)
  let v : (σ → Fin (p ^ e)) → FrobeniusSpace p e R :=
    fun a => pushF p e (monomial (exponent a) 1)
  let L (i : σ → Fin (p ^ e)) : FrobeniusSpace p e R →ₗ[R] R :=
    { toFun := polynomialFrobeniusProjection (p := p) e (exponent i)
      map_add' := map_add _
      map_smul' := isFrobeniusInverseLinear_polynomialFrobeniusProjection e (exponent i) (exp_lt i) }
  have pair (a i : σ → Fin (p ^ e)) : L i (v a) = if a = i then 1 else 0 := by
    change polynomialFrobeniusProjection (p := p) e (exponent i) (monomial (exponent a) 1) = _
    rw [polynomialFrobeniusProjection_residue_monomial e _ _ (exp_lt a) (exp_lt i)]
    simp only [exp_inj.eq_iff]
  have hli : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h i
    have h' := congrArg (L i) h
    simpa only [map_sum, map_smul, pair, smul_eq_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero] using h'
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro z _
    let f : R := z
    change pushF p e f ∈ _
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      obtain ⟨a,b,rfl⟩ := exists_index (pow_pos (Fact.out : p.Prime).pos e) m
      have ha : v a ∈ Submodule.span R (Set.range v) := Submodule.subset_span ⟨a,rfl⟩
      have he : pushF p e (monomial (p^e • b + exponent a) c) =
          (monomial b c : R) • v a := by
        change _ = pushF p e ((monomial b c) ^ (p^e) * monomial (exponent a) 1)
        rw [monomial_pow, ZMod.pow_card_pow, monomial_mul_monomial, mul_one]
      rw [he]
      exact Submodule.smul_mem _ _ ha
    | add f g hf hg =>
      rw [map_add]
      exact Submodule.add_mem _ hf hg
  exact Module.Free.of_basis (Module.Basis.mk hli hsp)

end PrimePolynomial

end FRegularity
