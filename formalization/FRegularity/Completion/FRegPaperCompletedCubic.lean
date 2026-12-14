module

public import FRegularity.Completion.FRegPaperCubicParameter
public import FRegularity.Construction.FRegPaperClosedFiberSpan
public import FRegularity.Construction.FRegPaperClosedFiberIndependence
public import FRegularity.Localization.FRegPaperSection
public import FRegularity.Construction.FRegPaperPrimeResidue

/-!
# The reduced line and its primary cubic thickening at the completed vertex

The element corresponding to the uniformizer of the power-series ring is
the image of the original parameter t. The cubic variable maps to the original
large generator X, not to an unspecified generator of the nilradical.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperQuotientIso

open IsLocalRing PaperAudit PaperTests PaperPrecision PaperFree

section Specialization

variable {A R : Type*} [CommRing A] [IsLocalRing A]
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Algebra A R]
    {p : ℕ} [Fact p.Prime] [ExpChar R p]
    {I P : Ideal R} {x t : R}

/-- Passing to a coefficient DVR with prime residue field is enough;
no preexisting presentation of the completed thickening is required. -/
private theorem from_closed_data (u : A) (f : R →+* A)
    (hmax : maximalIdeal A = Ideal.span {u}) (ha : PrimeResidue A)
    (hu : algebraMap A R u = t) (hs : ∀ a : A, f (algebraMap A R a) = a)
    (hker : RingHom.ker f = P)
    (ht : t ∈ maximalIdeal R)
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hx : x^3 ∈ I) (hcol : ∀ y, x^2*y ∈ I → y ∈ P)
    (hsep : ∀ n : ℕ, t^n*x^2 ∉ I)
    (hg : ∀ y : R, ∃ a b c : A,
      y - (algebraMap A R a + algebraMap A R b * x + algebraMap A R c * x^2) ∈ I) :
    CompletedCubic (ZMod p) I P t x := by
  let : CharP R p := (expChar_prime_iff R (Fact.out : p.Prime)).mp inferInstance
  apply completed_cubic_of_data (ZMod p) (ZMod.castHom (dvd_refl p) R) ht hr hx hsep
  · exact cubic_natural_residues u hu (by rw [← hmax]; exact ha) hg
  · rw [← hker]
    exact cubic_line_of_kernel f hs hx (by rw [hker]; exact hcol) hg

end Specialization

variable (p : ℕ) [Fact p.Prime]
attribute [local instance] isNoetherianRing_interpolationVertexRing
local notation "R" => InterpolationClosedRing p
local notation "A" => InterpolationCoefficientRing p
local notation "t" => interpolationCoefficientParameter p

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- In the actual completion T, P is prime, L is P-primary,
T/P is the power series ring over the prime field of dimension one,
and T/L is the marked cubic quotient over that power series ring. -/
theorem completedVertex_cubic :
    CompletedCubic (ZMod p) (interpolationVertexFiberIdeal t) (vertexLineIdeal t)
      (interpolationVertexParameter t) (interpolationVertexLargeGenerator t) :=
  @from_closed_data A R inferInstance inferInstance inferInstance
    (isNoetherianRing_interpolationVertexRing p) inferInstance inferInstance p
    inferInstance inferInstance (interpolationVertexFiberIdeal t) (vertexLineIdeal t)
    (interpolationVertexLargeGenerator t) (interpolationVertexParameter t)
    t (closedCoefficient p) (coefficient_maximalIdeal_eq p) (coefficient_prime_residue p)
    (IsScalarTower.algebraMap_apply A (interpolationAlgebra t) R t)
    (closedCoefficient_on_coefficient p) (closedCoefficient_ker p)
    (interpolationVertexParameter_mem_maximalIdeal
      (interpolationCoefficientParameter_mem_maximalIdeal p))
    (closed_parameter_radical p) (closedRing_large_cube_mem p)
    (vertex_colon_line (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p))
    (interpolationClosedRing_nonmem p) (closedRing_three_term_spanning p)

end FRegularity.PaperQuotientIso

#print axioms FRegularity.PaperQuotientIso.completedVertex_cubic
