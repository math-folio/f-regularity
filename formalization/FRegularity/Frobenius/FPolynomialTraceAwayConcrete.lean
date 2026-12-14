module

public import FRegularity.Frobenius.FPolynomialTraceAwayFinite
public import FRegularity.Frobenius.FPolynomialTraceAwayLocalized
public import FRegularity.Interpolation.FInterpolationPolynomialFinalLocalization
public import FRegularity.Construction.FSixGenerators
public import Mathlib.RingTheory.Localization.Submodule

/-!
# Finiteness and strong Frobenius regularity of the concrete localizations
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

private theorem coefficientParameter_ne_zero (p : ℕ) [Fact p.Prime] :
    interpolationCoefficientParameter p ≠ 0 := by
  intro h
  apply Polynomial.X_ne_zero (R := ZMod p)
  apply IsLocalization.injective (InterpolationCoefficientRing p)
    (Ideal.primeCompl_le_nonZeroDivisors (interpolationCoefficientPrime p))
  simpa only [map_zero, interpolationCoefficientParameter] using h

/-- The six degree-one generators make the concrete graded ring finite type
over the coefficient ring. -/
theorem finiteType_interpolationAlgebra_at_parameter (p : ℕ) [Fact p.Prime] :
    Algebra.FiniteType (InterpolationCoefficientRing p)
      (interpolationAlgebra (interpolationCoefficientParameter p)) :=
  interpolationAlgebra_finiteType (coefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)

/-- The concrete graded ring is Noetherian. -/
theorem isNoetherianRing_interpolationAlgebra_at_parameter (p : ℕ) [Fact p.Prime] :
    IsNoetherianRing (interpolationAlgebra (interpolationCoefficientParameter p)) := by
  let := finiteType_interpolationAlgebra_at_parameter p
  exact Algebra.FiniteType.isNoetherianRing (InterpolationCoefficientRing p) _

/-- The concrete vertex local ring is Noetherian. -/
theorem isNoetherianRing_interpolationVertexRing (p : ℕ) [Fact p.Prime] :
    IsNoetherianRing (InterpolationVertexRing (interpolationCoefficientParameter p)) :=
  IsLocalization.isNoetherianRing (interpolationVertex
    (interpolationCoefficientParameter p)).primeCompl
    (InterpolationVertexRing (interpolationCoefficientParameter p))
    (isNoetherianRing_interpolationAlgebra_at_parameter p)

set_option backward.isDefEq.respectTransparency false in
/-- The concrete vertex local ring is Frobenius-finite. -/
theorem finite_frobenius_interpolationVertexRing (p : ℕ) [Fact p.Prime] :
    RingHom.Finite (A := InterpolationVertexRing (interpolationCoefficientParameter p))
      (B := InterpolationVertexRing (interpolationCoefficientParameter p))
      (frobenius (InterpolationVertexRing (interpolationCoefficientParameter p)) p) := by
  let t := interpolationCoefficientParameter p
  let B := interpolationAlgebra t
  let : ExpChar B p := B.val.toRingHom.expChar Subtype.val_injective p
  let := finiteType_interpolationAlgebra_at_parameter p
  have hA : (frobenius (InterpolationCoefficientRing p) p).Finite :=
    finite_frobenius_of_polynomialLocalization (interpolationCoefficientPrime p).primeCompl
  have hB : (frobenius B p).Finite := finite_frobenius_of_finiteType hA
  exact finite_frobenius_localization (interpolationVertex t).primeCompl hB

/-- The witness open set of the concrete vertex local ring is strongly
Frobenius regular. -/
theorem stronglyFRegular_interpolationVertexWitnessLocalization (p : ℕ) [Fact p.Prime]
    {L : Type*} [CommRing L] [ExpChar L p]
    [Algebra (InterpolationVertexRing (interpolationCoefficientParameter p)) L]
    [IsLocalization.Away (interpolationVertexWitness (interpolationCoefficientParameter p)) L] :
    StronglyFRegular p L := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationVertexRing t
  let : IsLocalization.Away (algebraMap (interpolationAlgebra t) R (interpolationWitness t)) L :=
    inferInstanceAs (IsLocalization.Away (interpolationVertexWitness t) L)
  exact stronglyFRegular_localized_interpolationAway_of_polynomialLocalization
    (R := R) (L := L) (interpolationCoefficientPrime p).primeCompl t (interpolationVertex t).primeCompl

end FRegularity
