module

public import FRegularity.Interpolation.FInterpolationPolynomialFinal
public import FRegularity.Interpolation.FInterpolationPolynomialFinalGeneric
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! The fraction field of the coefficient ring is obtained by inverting its parameter. -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

private theorem fractionRing_away_uniformizer (A K : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    {t : A} (ht : Irreducible t) : IsLocalization.Away t K := by
  let f : A →+* K := algebraMap A K
  have hf : Function.Injective f := IsFractionRing.injective A K
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨n, hn⟩ := s.property
    change IsUnit (f s.val)
    rw [← hn, map_pow]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff f hf).mpr ht.ne_zero)).pow n
  · intro z
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hb : b.val ≠ 0 := nonZeroDivisors.ne_zero b.property
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb ht
    refine ⟨⟨a * (↑(u⁻¹) : A), ⟨t ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change z * f (t ^ n) = f (a * (↑(u⁻¹) : A))
    have hnz : f (↑u : A) ≠ 0 := (u.isUnit.map f).ne_zero
    apply mul_right_cancel₀ hnz
    calc
      _ = z * f b.val := by rw [hu, map_mul]; ac_rfl
      _ = f a := h
      _ = _ := by rw [← map_mul, mul_assoc]; simp
  · intro a b h
    exact ⟨1, by simpa only [Submonoid.coe_one, one_mul] using hf h⟩

/-- The generic coefficient field (K) of the manuscript. -/
noncomputable abbrev InterpolationCoefficientFractionField (p : ℕ) [Fact p.Prime] :=
  FractionRing (InterpolationCoefficientRing p)

theorem interpolationCoefficientFractionField_isLocalization (p : ℕ) [Fact p.Prime] :
    IsLocalization.Away (interpolationCoefficientParameter p) (InterpolationCoefficientFractionField p) := by
  let A := InterpolationCoefficientRing p
  have hP : interpolationCoefficientPrime p ≠ ⊥ := by
    change Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p))) ≠ ⊥
    exact fun h ↦ Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h)
  let : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial (ZMod p)) hP A
  have hgen : IsLocalRing.maximalIdeal A = Ideal.span {interpolationCoefficientParameter p} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    change (Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p)))).map
      (algebraMap (Polynomial (ZMod p)) A) = _
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact fractionRing_away_uniformizer A (InterpolationCoefficientFractionField p)
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hgen)

end FRegularity
