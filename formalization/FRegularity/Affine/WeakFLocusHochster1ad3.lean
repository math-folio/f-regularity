module

public import FRegularity.Affine.WeakFLocus1ad3
public import FRegularity.Affine.WeakFLocusTensor1ad3
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Order.RelSeries

/-!
# The statement for locally excellent Noetherian rings

This file separates the general formulation from the affine theorem.
Only the last step uses a literature axiom about excellence of localizations
of algebras of finite type over fields.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.WeakLocus
open PrimeSpectrum
open scoped TensorProduct

/-- Hochster, §3. The coefficient avoids every minimal prime. The power
ideal is written by its generators to work for any stalk of the ring. -/
@[expose] def tight (p : ℕ) {R : Type} [CommRing R] (I : Ideal R) (z : R) : Prop :=
  ∃ d : R, (∀ P ∈ minimalPrimes R, d ∉ P) ∧
    ∃ n : ℕ, ∀ e ≥ n, d * z ^ (p ^ e) ∈
      Ideal.span ((fun a : R ↦ a ^ (p ^ e)) '' (I : Set R))

/-- The weakly F-regular locus, also defined for rings with zero divisors. -/
@[expose] def weakLocus (p : ℕ) (R : Type) [CommRing R] : Set (PrimeSpectrum R) :=
  {Q | ∀ (I : Ideal (Localization.AtPrime Q.asIdeal)) z, tight p I z ↔ z ∈ I}

theorem tight_domain {p : ℕ} {R : Type} [CommRing R] [IsDomain R] [ExpChar R p]
    (I : Ideal R) (z : R) : tight p I z ↔ memTightClosure p I z :=
  have coeff_iff (d : R) : (∀ P ∈ minimalPrimes R, d ∉ P) ↔ d ≠ 0 := by
    simp [IsDomain.minimalPrimes_eq_singleton_bot]
  exists_congr fun d ↦ and_congr (coeff_iff d) Iff.rfl

theorem weakLocus_domain (p : ℕ) (R : Type) [CommRing R] [IsDomain R] [ExpChar R p] :
    weakLocus p R = locus p R :=
  Set.ext fun Q ↦
    let T := Localization.AtPrime Q.asIdeal
    letI : ExpChar T p := expChar_of_injective_algebraMap
      (IsLocalization.injective T (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)) p
    show (∀ (I : Ideal T) z, tight p I z ↔ z ∈ I) ↔ WeaklyFRegular p T from
      ⟨fun h I z hz ↦ (h I z).mp ((tight_domain I z).mpr hz),
       fun h I z ↦ (tight_domain I z).trans (memTightClosure_iff_mem h)⟩

/-- Stacks Project, Definitions 15.51.1 and 10.166.2. Test *every* finite
residue field extension at every prime of every prime-local completion map. -/
@[expose] def geometricFormalFibers (R : Type) [CommRing R] : Prop :=
  ∀ P : PrimeSpectrum R, let S := Localization.AtPrime P.asIdeal
    ∀ (Q : Ideal S) [Q.IsPrime] (L : Type) [Field L] [Algebra Q.ResidueField L]
      [Module.Finite Q.ResidueField L],
      IsRegularRing (L ⊗[Q.ResidueField] Q.Fiber (AdicCompletion (IsLocalRing.maximalIdeal S) S))

/-- Stacks 10.105.1. Bound all finite chains in each interval and
compare saturated chains with the same endpoints. -/
@[expose] def catenary (R : Type) [CommRing R] : Prop :=
  (∀ P Q : PrimeSpectrum R, P ≤ Q → ∃ n : ℕ,
    ∀ s : RelSeries {x : PrimeSpectrum R × PrimeSpectrum R | x.1 < x.2},
      s.head = P → s.last = Q → s.length ≤ n) ∧
  ∀ s t : RelSeries {x : PrimeSpectrum R × PrimeSpectrum R | x.1 ⋖ x.2},
    s.head = t.head → s.last = t.last → s.length = t.length

/-- Stacks 15.53.1. J-2 and universal catenarity are tested on every
finite type algebra. -/
@[expose] def excellent (R : Type) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ geometricFormalFibers R ∧
    ∀ (S : Type) [CommRing S] [Algebra R S] [Algebra.FiniteType R S],
      IsOpen {P : PrimeSpectrum S | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} ∧
      catenary S

@[expose] def locallyExcellent (R : Type) [CommRing R] : Prop :=
  ∀ P : PrimeSpectrum R, excellent (Localization.AtPrime P.asIdeal)

/-- Hochster, tcms.pdf, Epilogue p.18, Q6 with the convention at the top of p.18. -/
@[expose] def Question6 (p : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [CharP R p], locallyExcellent R →
    IsOpen (weakLocus p R)

/-- In the notation of Q6 itself the affine counterexample uses no
literature axioms. -/
theorem affineQ6 (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : IsDomain R)
      (_ : IsNoetherianRing R) (_ : CharP R p) (_ : Algebra.FiniteType k R),
      ¬ IsOpen (weakLocus p R) ∧
      ¬ IsOpen ((Subtype.val : closedPoints (PrimeSpectrum R) → _) ⁻¹' weakLocus p R) :=
  let ⟨R, cr, alg, dom, noeth, _, ch, ft, _, _, h, hc⟩ := affineCounterexample k p
  ⟨R, cr, alg, dom, noeth, ch, ft, (weakLocus_domain p R).symm ▸
    (show ¬ IsOpen (locus p R) ∧
      ¬ IsOpen ((Subtype.val : closedPoints (PrimeSpectrum R) → _) ⁻¹' locus p R)
      from ⟨h, hc⟩)⟩

/-- The Stacks Project, Proposition 15.53.3(1) (07QW) and Lemma 15.53.2
(07QU), specialized to a field and localization at a prime. -/
axiom Literature.affineStalkExcellent (k R : Type) [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] (P : PrimeSpectrum R) :
    excellent (Localization.AtPrime P.asIdeal)

theorem negativeQ6 (p : ℕ) [Fact p.Prime] : ¬ Question6 p :=
  fun hopen ↦
    let ⟨R, _, _, _, _, _, _, h, _⟩ := affineQ6 (ZMod p) p
    h (hopen R (Literature.affineStalkExcellent (ZMod p) R))

end FRegularity.WeakLocus
