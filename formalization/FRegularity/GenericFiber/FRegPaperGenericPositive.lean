module
public import FRegularity.TestIdeals.FRegPaperCompatibility
public import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericContainment
public section

/-!
# The positive-ideal form of the generic containment

Degree-zero coefficients vanish in the numerator after clearing a
parameter denominator. The power to cancel back is a unit in the generic fiber.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace FRegularity.PaperAudit

set_option maxHeartbeats 300000 in
theorem generic_positive_mul_square {A K : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [Field K] [Algebra A K] {t : A}
    [IsLocalization.Away t K] (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (hf : Function.Injective (algebraMap A K)) {p : ℕ} [ExpChar K p] (e : ℕ)
    {g : interpolationAlgebra (algebraMap A K t)}
    (hg : g ∈ RingHom.ker (WeakLocus.coeff (algebraMap A K t))) :
    g * (fiberLargeGenerator (algebraMap A K t) 0 ^ 2) ^ (p ^ e) ∈
      frobeniusPower p e (fiberIdeal (algebraMap A K t)) := by
  let r := algebraMap A K t
  let B := interpolationAlgebra r
  let H := algebraMap K B
  have hr : r ≠ 0 := fun h ↦ ht (hf (h.trans (map_zero (algebraMap A K)).symm))
  obtain ⟨n,a,ha⟩ := interpolationAlgebra_clear_parameter (t := t) hf g
  have ha₀ : a ∈ RingHom.ker (WeakLocus.coeff t) := by
    apply RingHom.mem_ker.mpr
    apply hf
    change algebraMap A K (MvPolynomial.constantCoeff a.val) = _
    rw [← MvPolynomial.constantCoeff_map, map_zero]
    change WeakLocus.coeff r (interpolationBaseChange (algebraMap A K) t a) = 0
    have hg₀ : WeakLocus.coeff r g = 0 := RingHom.mem_ker.mp hg
    rw [ha, map_mul, hg₀, mul_zero]
  have hx := fiber_ker_mul_witness_pow (p := p) (e := e) (algebraMap A K) hr
    (six_gen_local ht hm) ha₀
  rw [ha] at hx
  have hz : H ((r ^ n)⁻¹) * (H r) ^ n = 1 := by
    calc
      _ = H ((r ^ n)⁻¹) * H (r ^ n) :=
        congrArg (fun z : B ↦ H ((r ^ n)⁻¹) * z) (map_pow H r n).symm
      _ = H ((r ^ n)⁻¹ * r ^ n) := (map_mul H _ _).symm
      _ = 1 := (congrArg H (inv_mul_cancel₀ (pow_ne_zero n hr))).trans (map_one H)
  have h := (frobeniusPower p e (fiberIdeal r)).mul_mem_left (H ((r ^ n)⁻¹)) hx
  rw [← mul_assoc, ← mul_assoc, hz, one_mul] at h
  exact h

set_option maxHeartbeats 500000 in
/-- Both containments and the distinguished element on the specified
generic fiber, at every prime and every exponent including zero. -/
theorem interpolation_generic_containments (p : ℕ) [Fact p.Prime] (e : ℕ) :
    let r := interpolationGenericParameter p
    let J := frobeniusPower p e (fiberIdeal r)
    (∀ f : interpolationAlgebra r,
      f.val ∈ interpolationPiece r (2 * (p ^ e) + 1) → f ∈ J) ∧
    (∀ g ∈ RingHom.ker (WeakLocus.coeff r),
      g * fiberLargeGenerator r 0 ^ (2 * (p ^ e)) ∈ J) ∧
    fiberDistinguishedWitness r * fiberLargeGenerator r 0 ^ (2 * (p ^ e)) ∈ J := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  have hr := interpolationGenericParameter_ne_zero p
  refine ⟨fun f hf ↦ fiber_generic_piece_mem_frobeniusPower (p := p) hr e (f := f) hf,
    ?_, fiber_generic_witness_mem_frobeniusPower (p := p) hr e⟩
  intro g hg
  rw [pow_mul]
  exact generic_positive_mul_square (A := A) (K := K) (p := p) (t := t)
    (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)
    (IsFractionRing.injective A K) e (g := g) hg

end FRegularity.PaperAudit

#print axioms FRegularity.PaperAudit.generic_positive_mul_square
#print axioms FRegularity.PaperAudit.interpolation_generic_containments
