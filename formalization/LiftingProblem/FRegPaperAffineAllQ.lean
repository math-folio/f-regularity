module

public import LiftingProblem.WeakFLocus1ad3
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# A single principal open for every Frobenius exponent

[§11, lem:affine](../../papers/f-regularity/sec-affine.tex#L23).
Here the coefficient ring of the open is k[t,1/t], not k(t).
We expose the exponent-by-exponent input to `TightPlus.tight` before
its fixed multiplier and threshold zero are hidden by existential quantifiers.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperAffine

/-- The unit-parameter argument works in the coefficient domain itself. -/
theorem unit_all_powers {K : Type} [CommRing K] [IsDomain K] {t : K}
    (p : ℕ) [ExpChar K p] (ht : IsUnit t) (e : ℕ) :
    fiberDistinguishedWitness t * (fiberLargeGenerator t 0 ^ 2) ^ (p ^ e) ∈
      frobeniusPower p e (fiberIdeal t) := by
  have step : FiberInductiveStep t (p^e) :=
    fun k _ _ hf ↦ TightPlus.fiber_inductiveStep_of_edge_decomposition ht
      (TightPlus.fiber_edge_decomposition ht (p := p) e 0) k hf
  have lift : FiberQuotientsLift t (p^e+1) (3*(p^e+1)+1) := by
    simpa only [Nat.add_comm 1] using TightPlus.fiberQuotientsLift ht (d := 1) Nat.one_pos (p^e+1)
  simpa only [pow_mul] using fiber_witness_mem_frobeniusPower (p := p) (e := e) step lift
    (TightPlus.fiberQuotientsDivide ht (by omega))

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "A₀" => Polynomial k
local notation "t₀" => (Polynomial.X : A₀)
local notation "K₀" => Localization.Away t₀
local notation "a₀" => algebraMap A₀ K₀
local notation "C₀" => interpolationAlgebra t₀
local notation "D₀" => interpolationAlgebra (a₀ t₀)
local notation "F₀" => interpolationBaseChange a₀ t₀

/-- The two actual affine domains, the localization map, and the same
nonzero multiplier δ = abc, valid on this open for every e, including zero.
No perfection assumption is needed for this membership. -/
theorem affine_all_powers :
    letI : IsDomain K₀ := IsLocalization.Away.isDomain K₀ (show t₀ ≠ 0 from Polynomial.X_ne_zero)
    letI : ExpChar K₀ p := expChar_of_injective_algebraMap
      (IsLocalization.injective K₀ (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show t₀ ≠ 0 from Polynomial.X_ne_zero))) p
    letI : Algebra C₀ D₀ := (F₀).toAlgebra
    letI : Algebra k D₀ := Algebra.compHom D₀ (algebraMap k C₀)
    letI : ExpChar D₀ p := (D₀).val.toRingHom.expChar Subtype.val_injective p
    IsDomain C₀ ∧ IsDomain D₀ ∧ Algebra.FiniteType k C₀ ∧ Algebra.FiniteType k D₀ ∧
      IsLocalization.Away (algebraMap A₀ C₀ t₀) D₀ ∧
      F₀ (interpolationWitness t₀) ≠ 0 ∧ ∀ e : ℕ,
        F₀ (interpolationWitness t₀) * F₀ (fiberLargeGenerator t₀ 0 ^ 2) ^ (p ^ e) ∈
          frobeniusPower p e ((fiberIdeal t₀).map F₀) := by
  let : IsDomain K₀ := IsLocalization.Away.isDomain K₀ (show t₀ ≠ 0 from Polynomial.X_ne_zero)
  let : ExpChar K₀ p := expChar_of_injective_algebraMap
    (IsLocalization.injective K₀ (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show t₀ ≠ 0 from Polynomial.X_ne_zero))) p
  let : Algebra C₀ D₀ := (F₀).toAlgebra
  let : Algebra k D₀ := Algebra.compHom D₀ (algebraMap k C₀)
  let : ExpChar D₀ p := (D₀).val.toRingHom.expChar Subtype.val_injective p
  have ha : Function.Injective a₀ := IsLocalization.injective K₀
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show t₀ ≠ 0 from Polynomial.X_ne_zero))
  let : IsLocalization.Away (algebraMap A₀ C₀ t₀) D₀ :=
    interpolationAlgebra_isLocalization (K := K₀) (t := t₀) ha
  let : Algebra.FinitePresentation C₀ D₀ :=
    IsLocalization.Away.finitePresentation (algebraMap A₀ C₀ t₀)
  let : IsScalarTower k C₀ D₀ := IsScalarTower.of_compHom k C₀ D₀
  have hc : Algebra.FiniteType k C₀ := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k A₀) (WeakLocus.globalFiniteType k p)
  refine ⟨inferInstance, inferInstance, hc, Algebra.FiniteType.trans hc
    (inferInstance : Algebra.FiniteType C₀ D₀), inferInstance, ?_, ?_⟩
  · rw [interpolationBaseChange_witness]
    exact interpolationWitness_ne_zero (a₀ t₀)
  · intro e
    simpa only [interpolationBaseChange_ideal, interpolationBaseChange_witness, map_pow,
      interpolationBaseChange_large] using
      unit_all_powers (K := K₀) p (IsLocalization.Away.algebraMap_isUnit t₀) e

end FRegularity.PaperAffine
