module

public import FRegularity.Affine.WeakFLocusHochster1ad3
public import FRegularity.Foundations.LCWeak1ad3

/-! # The weak-implies-strong conjecture with excellence in the statement

Use the actual affine stalk, so that the sole literature input is exactly
the one already used for Hochster Q6. Transport ordinary ideal membership
along the vertex isomorphism before testing purity and localization.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity
open WeakLocus

@[expose] def JointFailure (p : ℕ) (R : Type) [CommRing R] [ExpChar R p] : Prop :=
  WeaklyFRegular p R ∧ ¬ StronglyFRegular p R ∧
    ∃ (t δ x : R) (I : Ideal R), t ≠ 0 ∧ δ ≠ 0 ∧ WitnessFailure p t δ x I

/-- Keep the ideal and multiplier fixed when passing to the principal open. -/
theorem joint_witness {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [ExpChar R p]
    {t δ x : R} {I : Ideal R} (ht : t ≠ 0) (hd : δ ≠ 0) (hn : ∀ n : ℕ, t^n*x ∉ I)
    (hm : ∀ e : ℕ, ∃ n : ℕ, t^n * δ * x^(p^e) ∈ frobeniusPower p e I) :
    ¬ StronglyFRegular p R ∧ WitnessFailure p t δ x I :=
  let T := Localization.Away t
  letI : ExpChar T p := expChar_of_injective_algebraMap
    (IsLocalization.injective (R := R) (M := Submonoid.powers t) T
      (powers_le_nonZeroDivisors_of_noZeroDivisors ht)) p
  have mem := tightClosureWitness_away_of_pow_mul_mem_frobeniusPower (S := T)
    ht hd hn (fun i _ ↦ hm i)
  ⟨not_stronglyFRegular_of_pow_mul_mem_frobeniusPower hd hn (fun i _ ↦ hm i),
    fun i ↦ noninjective_frobenius_tensor hn (hm i), T, inferInstance, inferInstance,
    inferInstance, inferInstance, fun h ↦ mem.2 (h _ _ mem.1), mem⟩

theorem joint_of_equiv {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    {p : ℕ} [ExpChar R p] [ExpChar S p] (E : R ≃+* S)
    (hw : WeaklyFRegular p R) {t δ x : R} {I : Ideal R}
    (ht : t ≠ 0) (hd : δ ≠ 0) (hn : ∀ n : ℕ, t^n*x ∉ I)
    (hm : ∀ e : ℕ, ∃ n : ℕ, t^n * δ * x^(p^e) ∈ frobeniusPower p e I) :
    JointFailure p S :=
  letI := E.toRingHom.toAlgebra
  let e : R ≃ₐ[R] S := { E with commutes' := fun _ ↦ rfl }
  letI : Module.FaithfullyFlat R S :=
    Module.FaithfullyFlat.of_linearEquiv R R e.toLinearEquiv.symm
  let ⟨hn', hm'⟩ := LCWeak1ad3.base_change (S := S) hn hm
  have ht' := (map_ne_zero_iff E E.injective).mpr ht
  have hd' := (map_ne_zero_iff E E.injective).mpr hd
  let ⟨hs, fail⟩ := joint_witness ht' hd' hn' hm'
  ⟨ofEquiv E.symm hw, hs, _, _, _, _, ht', hd', fail⟩

variable (p : ℕ) [Fact p.Prime]

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic part, including finite type of the affine model. -/
theorem affineStalkFailure :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (ZMod p) B) (_ : Algebra.FiniteType (ZMod p) B)
      (P : PrimeSpectrum B) (_ : IsDomain (Localization.AtPrime P.asIdeal))
      (_ : ExpChar (Localization.AtPrime P.asIdeal) p),
      let S := Localization.AtPrime P.asIdeal
      CharP S p ∧ (frobenius S p).Finite ∧ JointFailure p S :=
  let k := ZMod p
  let A := Polynomial k
  let X : A := Polynomial.X
  let B := interpolationAlgebra X
  let t := interpolationCoefficientParameter p
  let P : PrimeSpectrum B :=
    ⟨(interpolationVertex t).comap
      (interpolationBaseChange (algebraMap A (InterpolationCoefficientRing p)) X), inferInstance⟩
  let E := vertexEquiv (interpolationCoefficientPrime p).primeCompl X
    (IsLocalization.injective (InterpolationCoefficientRing p)
      (Ideal.primeCompl_le_nonZeroDivisors (interpolationCoefficientPrime p)))
  let S := Localization.AtPrime P.asIdeal
  letI hft : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (globalFiniteType k p)
  letI : ExpChar B p := B.val.toRingHom.expChar Subtype.val_injective p
  letI : ExpChar S p := expChar_of_injective_algebraMap
    (IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors P.asIdeal)) p
  have hB : (frobenius B p).Finite :=
    finite_frobenius_of_finiteType (finitePerfectFrobenius (k := k))
  ⟨B, inferInstance, inferInstance, hft, P, inferInstance, inferInstance,
    (expChar_prime_iff S (Fact.out : p.Prime)).mp inferInstance,
    finite_frobenius_localization P.asIdeal.primeCompl hB,
    joint_of_equiv E.symm (interpolationClosedRing_weaklyFRegular p)
      (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p))
      (interpolationVertexWitness_ne_zero t) (interpolationClosedRing_nonmem p)
      (interpolationClosedRing_pow_mul_mem_frobeniusPower p)⟩

/-- A single excellent local domain witnesses both failures. -/
theorem excellentCounterexample :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : ExpChar R p),
      CharP R p ∧ excellent R ∧ (frobenius R p).Finite ∧ JointFailure p R :=
  let ⟨B, _, _, _, P, dom, exp, ch, ff, h⟩ := affineStalkFailure p
  ⟨_, inferInstance, dom, inferInstance, exp, ch,
    Literature.affineStalkExcellent (ZMod p) B P, ff, h⟩

/-- Aberbach–Huneke–Polstra v2, Conjecture 1.1, restricted to local
F-finite domains. The pure-map version uses all modules at each exponent. -/
theorem negativeWeakImpliesPure :
    ¬ (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
        [ExpChar R p] [CharP R p], excellent R → (frobenius R p).Finite →
        (∀ (I : Ideal R) (z : R), tight p I z ↔ z ∈ I) →
        ∀ d : R, d ≠ 0 → ∃ e : ℕ, 0 < e ∧
          ∀ (M : Type) [AddCommGroup M] [Module R M],
            Function.Injective ((frobeniusTestMap p e d).lTensor M)) :=
  fun h ↦
    let ⟨R, cr, dom, loc, exp, ch, he, ff, hw, _, _, d, _, I, _, hd, fail, _⟩ :=
      excellentCounterexample p
    let ⟨e, _, pure⟩ := @h R cr dom he.1 loc exp ch he ff
      (fun I z ↦ (tight_domain I z).trans (memTightClosure_iff_mem hw)) d hd
    fail e (pure (R ⧸ I))

end FRegularity

