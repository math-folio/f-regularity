module

public import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericWitness
public import FRegularity.GenericFiber.FGenericFiberComplete

/-! The generic-fiber witness containment expressed after clearing denominators at the vertex. -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

/-- The image of the coefficient parameter in its fraction field. -/
@[expose] noncomputable def interpolationGenericParameter (p : ℕ) [Fact p.Prime] :
    InterpolationCoefficientFractionField p :=
  algebraMap (InterpolationCoefficientRing p) (InterpolationCoefficientFractionField p)
    (interpolationCoefficientParameter p)

instance interpolationCoefficientFractionField_expChar (p : ℕ) [Fact p.Prime] :
    ExpChar (InterpolationCoefficientFractionField p) p :=
  expChar_of_injective_algebraMap (IsFractionRing.injective
    (InterpolationCoefficientRing p) (InterpolationCoefficientFractionField p)) p

theorem interpolationGenericParameter_ne_zero (p : ℕ) [Fact p.Prime] :
    interpolationGenericParameter p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective
    (InterpolationCoefficientRing p) (InterpolationCoefficientFractionField p))).mpr
    (interpolationCoefficientParameter_ne_zero p)

theorem interpolationVertexParameter_ne_zero {A : Type*} [CommRing A] [IsLocalRing A] [IsDomain A]
    {t : A} (ht : t ≠ 0) : interpolationVertexParameter t ≠ 0 := by
  intro h
  have hB : algebraMap A (interpolationAlgebra t) t = 0 := by
    apply IsLocalization.injective (InterpolationVertexRing t)
      (Ideal.primeCompl_le_nonZeroDivisors (interpolationVertex t))
    simpa only [map_zero, interpolationVertexParameter] using h
  apply ht
  have hA := congrArg (fun f : interpolationAlgebra t ↦
    MvPolynomial.constantCoeff (f : InterpolationPolynomialRing A)) hB
  simpa using hA

/-- The principal open localization of the concrete vertex ring at (t). -/
noncomputable abbrev InterpolationParameterLocalization (p : ℕ) [Fact p.Prime] :=
  Localization.Away (interpolationVertexParameter (interpolationCoefficientParameter p))

noncomputable instance interpolationParameterLocalization_commRing (p : ℕ) [Fact p.Prime] :
    CommRing (InterpolationParameterLocalization p) :=
  @OreLocalization.instCommRing (InterpolationClosedRing p) inferInstance
    (Submonoid.powers (interpolationVertexParameter (interpolationCoefficientParameter p))) inferInstance

set_option backward.isDefEq.respectTransparency false in
instance interpolationParameterLocalization_expChar (p : ℕ) [Fact p.Prime] :
    ExpChar (InterpolationParameterLocalization p) p :=
  expChar_of_injective_algebraMap
    (IsLocalization.injective (R := InterpolationClosedRing p)
      (M := Submonoid.powers (interpolationVertexParameter (interpolationCoefficientParameter p)))
      (InterpolationParameterLocalization p) (powers_le_nonZeroDivisors_of_noZeroDivisors
        (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p)))) p

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Clear the parameter denominators in the coefficient-field witness. -/
theorem interpolationClosedRing_pow_mul_mem_of_fiber (p : ℕ) [Fact p.Prime] (e : ℕ)
    (hmem : fiberDistinguishedWitness (interpolationGenericParameter p) *
      fiberLargeGenerator (interpolationGenericParameter p) 0 ^ (2 * p ^ e) ∈
        frobeniusPower p e (fiberIdeal (interpolationGenericParameter p))) :
    let t := interpolationCoefficientParameter p
    ∃ n : ℕ, interpolationVertexParameter t ^ n * interpolationVertexWitness t *
      (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) ∈
        frobeniusPower p e (interpolationVertexFiberIdeal t) := by
  let t := interpolationCoefficientParameter p
  let K := InterpolationCoefficientFractionField p
  let R := InterpolationClosedRing p
  let T := InterpolationParameterLocalization p
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  let : Algebra R T := inferInstanceAs (Algebra R (Localization.Away (interpolationVertexParameter t)))
  let : IsLocalization.Away (interpolationVertexParameter t) T :=
    inferInstanceAs (IsLocalization.Away (interpolationVertexParameter t)
      (Localization.Away (interpolationVertexParameter t)))
  exact interpolationVertex_pow_mul_mem_of_fiber (A := InterpolationCoefficientRing p)
    (t := t) (K := K) (T := T) (p := p)
    (IsFractionRing.injective (InterpolationCoefficientRing p) K) e hmem

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For every Frobenius exponent, clearing a power of the parameter puts the
witness times the Frobenius power of `X²` in the required ideal of the vertex ring. -/
theorem interpolationClosedRing_pow_mul_mem_frobeniusPower (p : ℕ) [Fact p.Prime] (e : ℕ) :
    let t := interpolationCoefficientParameter p
    ∃ n : ℕ, interpolationVertexParameter t ^ n * interpolationVertexWitness t *
      (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) ∈
        frobeniusPower p e (interpolationVertexFiberIdeal t) :=
  interpolationClosedRing_pow_mul_mem_of_fiber p e
    (fiber_generic_witness_mem_frobeniusPower (p := p) (interpolationGenericParameter_ne_zero p) e)

end FRegularity
