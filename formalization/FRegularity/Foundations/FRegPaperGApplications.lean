module

public import FRegularity.Foundations.FRegPaperGCompletion
public import FRegularity.Foundations.FRegPaperKunzCatenary
public import FRegularity.Completion.FRegPaperFrobeniusCompletion
public import FRegularity.Upstream.AdicNoetherian

/-!
# Formal fibers and excellence in the F-regularity counterexample

All primes of all prime-local completions are checked, after every finite
residue-field extension. The original counterexample is excellent and the
Hochster Q6 and weak-implies-pure conclusions use no literature axioms.
For the completed interpolation ring we establish the G property and J-2;
this file does not claim universal catenarity or domainhood of that ring.
-/

@[expose] public section
set_option linter.style.haveILetI false
set_option warningAsError true

open Ideal AdicCompletion CategoryTheory CategoryTheory.Limits CommRingCat
open scoped TensorProduct

namespace FRegularity.Excellence.GBridge
noncomputable section

theorem tensor_regular_of_rel {R B L : Type} [CommRing R] [CommRing B] [Field L]
    [Algebra R B] [Algebra R L] {p : ℕ} [Fact p.Prime]
    [ExpChar R p] [ExpChar B p] [ExpChar L p] [IsNoetherianRing (B ⊗[R] L)]
    (rel : IsPushout (ofHom (algebraMap R B)) (ofHom (frobenius R p))
      (ofHom (frobenius B p)) (ofHom (algebraMap R B))) :
    IsRegularRing (B ⊗[R] L) := by
  rcases subsingleton_or_nontrivial (B ⊗[R] L) with h | h
  · constructor
    intro Q hQ
    exact (hQ.ne_top (Subsingleton.elim _ _)).elim
  · have : ExpChar (B ⊗[R] L) p := FRegularity.Kunz.expChar_target (algebraMap B _)
    exact FRegularity.Excellence.regular_ring_of_flat_frobenius (p := p) (tensor_frob_flat rel)
theorem fiber_regular_of_rel {R B L : Type} [CommRing R] [CommRing B] [Field L]
    [Algebra R B] (Q : Ideal R) [Q.IsPrime] [Algebra Q.ResidueField L]
    [Module.Finite Q.ResidueField L] [IsNoetherianRing B] {p : ℕ} [Fact p.Prime]
    [ExpChar R p] [ExpChar B p]
    (rel : IsPushout (ofHom (algebraMap R B)) (ofHom (frobenius R p))
      (ofHom (frobenius B p)) (ofHom (algebraMap R B))) :
    IsRegularRing (L ⊗[Q.ResidueField] Q.Fiber B) := by
  let K := Q.ResidueField
  let E := Q.Fiber B
  letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra B (Q.Fiber B) := Algebra.TensorProduct.rightAlgebra
  let e := Algebra.TensorProduct.cancelBaseChange R K L L B
  let ef := e.toRingEquiv.trans (Algebra.TensorProduct.comm R L B).toRingEquiv
  have : IsNoetherianRing E := isNoetherianRing_of_ringEquiv _
    (Ideal.Fiber.algEquivAux₁ (S := B) Q).symm.toRingEquiv
  have : IsNoetherianRing (E ⊗[K] L) := IsNoetherianRing.of_finite E _
  have : IsNoetherianRing (L ⊗[K] E) := isNoetherianRing_of_ringEquiv _
    (Algebra.TensorProduct.comm K E L).toRingEquiv
  have : IsNoetherianRing (B ⊗[R] L) := isNoetherianRing_of_ringEquiv _
    ef
  have : ExpChar L p := FRegularity.Kunz.expChar_target (algebraMap R L)
  have : IsRegularRing (B ⊗[R] L) := tensor_regular_of_rel rel
  exact IsRegularRing.of_ringEquiv ef.symm
#print axioms fiber_regular_of_rel
#print axioms relative_pushout_baseChange
#print axioms tensor_frob_flat
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem geometricFormalFibers_of_finite_frobenius {R : Type} [CommRing R] [IsNoetherianRing R]
    {p : ℕ} [Fact p.Prime] [ExpChar R p] (ff : (frobenius R p).Finite) :
    FRegularity.WeakLocus.geometricFormalFibers R := by
  intro P
  let A := Localization.AtPrime P.asIdeal
  let I := IsLocalRing.maximalIdeal A
  let B := AdicCompletion I A
  have : IsNoetherianRing A := inferInstance
  have : IsNoetherianRing B := Ideal.isNoetherianRing_adicCompletion I
  have : ExpChar A p := FRegularity.Kunz.expChar_target (p := p) (algebraMap R A)
  have : ExpChar B p := FRegularity.Kunz.expChar_target (p := p) (algebraMap A B)
  have fa : (frobenius A p).Finite :=
    FRegularity.Kunz.Twist.localized_finite (S := A) (p := p) P.asIdeal.primeCompl ff
  change ∀ (Q : Ideal A) [Q.IsPrime] (L : Type) [Field L] [Algebra Q.ResidueField L]
    [Module.Finite Q.ResidueField L], IsRegularRing (L ⊗[Q.ResidueField] Q.Fiber B)
  intro Q hQ L _ _ _
  have hp := completion_frob_pushout (R := A) (p := p) I fa
  exact fiber_regular_of_rel (R := A) (B := B) (L := L) (p := p) Q hp

theorem excellent_of_finite_frobenius_of_universalCatenary {R : Type} [CommRing R]
    [IsNoetherianRing R] {p : ℕ} [Fact p.Prime] [ExpChar R p]
    (ff : (frobenius R p).Finite) (cat : FRegularity.Excellence.UniversalCatenary R) :
    FRegularity.WeakLocus.excellent R :=
  ⟨inferInstance, geometricFormalFibers_of_finite_frobenius ff,
    fun S _ _ _ ↦ ⟨FRegularity.Excellence.j2_of_finite_frobenius ff S, cat S⟩⟩

theorem excellentCounterexample_verified (p : ℕ) [Fact p.Prime] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : ExpChar R p),
      CharP R p ∧ FRegularity.WeakLocus.excellent R ∧ (frobenius R p).Finite ∧
        FRegularity.JointFailure p R := by
  obtain ⟨R,cr,dom,noeth,loc,exp,ch,reg,cat,ff,h⟩ :=
    FRegularity.Excellence.j2_catenary_counterexample p
  exact ⟨R,cr,dom,loc,exp,ch, excellent_of_finite_frobenius_of_universalCatenary ff cat,ff,h⟩

theorem negativeWeakImpliesPure_verified (p : ℕ) [Fact p.Prime] :
    ¬ (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
        [ExpChar R p] [CharP R p], FRegularity.WeakLocus.excellent R → (frobenius R p).Finite →
        (∀ (I : Ideal R) (z : R), FRegularity.WeakLocus.tight p I z ↔ z ∈ I) →
        ∀ d : R, d ≠ 0 → ∃ e : ℕ, 0 < e ∧
          ∀ (M : Type) [AddCommGroup M] [Module R M],
            Function.Injective ((FRegularity.frobeniusTestMap p e d).lTensor M)) :=
  fun h ↦
    let ⟨R, cr, dom, loc, exp, ch, he, ff, hw, _, _, d, _, I, _, hd, fail, _⟩ :=
      excellentCounterexample_verified p
    let ⟨e, _, pure⟩ := @h R cr dom he.1 loc exp ch he ff
      (fun I z ↦ (FRegularity.WeakLocus.tight_domain I z).trans (FRegularity.memTightClosure_iff_mem hw)) d hd
    fail e (pure (R ⧸ I))

#print axioms geometricFormalFibers_of_finite_frobenius
#print axioms excellentCounterexample_verified
#print axioms negativeWeakImpliesPure_verified
theorem negativeQ6_verified (p : ℕ) [Fact p.Prime] : ¬ FRegularity.WeakLocus.Question6 p := by
  intro hopen
  obtain ⟨R, cr, alg, dom, noeth, ch, ft, h, _⟩ :=
    FRegularity.WeakLocus.affineQ6 (ZMod p) p
  have : ExpChar R p := (expChar_prime_iff R (p := p) Fact.out).2 ch
  have ff : (frobenius R p).Finite :=
    FRegularity.finite_frobenius_of_finiteType (FRegularity.WeakLocus.finitePerfectFrobenius (k := ZMod p))
  apply h
  apply hopen R
  intro P
  let S := Localization.AtPrime P.asIdeal
  have : ExpChar S p := FRegularity.Kunz.expChar_target (algebraMap R S)
  have hh : (frobenius S p).Finite :=
    FRegularity.Kunz.Twist.localized_finite P.asIdeal.primeCompl ff
  exact excellent_of_finite_frobenius_of_universalCatenary hh
    (FRegularity.Excellence.affine_stalk_catenary (ZMod p) R P)
#print axioms negativeQ6_verified
theorem completedInterpolation_G_J2 (p : ℕ) [Fact p.Prime] :
    FRegularity.WeakLocus.geometricFormalFibers (FRegularity.InterpolationVertexCompletion p) ∧
      FRegularity.Excellence.J2 (FRegularity.InterpolationVertexCompletion p) := by
  let R := FRegularity.InterpolationClosedRing p
  have : IsNoetherianRing R := FRegularity.isNoetherianRing_interpolationVertexRing p
  let B := FRegularity.InterpolationVertexCompletion p
  have : ExpChar B p := FRegularity.interpolationVertexCompletion_expChar p
  have ff : (frobenius B p).Finite := FRegularity.finite_frobenius_interpolationVertexCompletion p
  exact ⟨geometricFormalFibers_of_finite_frobenius ff,
    FRegularity.Excellence.j2_of_finite_frobenius ff⟩

#print axioms completedInterpolation_G_J2


end
end FRegularity.Excellence.GBridge
