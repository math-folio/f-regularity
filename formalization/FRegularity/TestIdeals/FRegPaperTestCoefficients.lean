module

public import FRegularity.TestIdeals.FRegPaperTestsExact
public import FRegularity.TestIdeals.FRegPaperCompatibility
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Coefficient retraction and parameter expansion for the concrete local ring. -/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

namespace FRegularity.PaperTests

open FRegularity.PaperAudit

theorem coeff_unit_on_vertex_denominator (p : ℕ) [Fact p.Prime]
    (s : (interpolationVertex (interpolationCoefficientParameter p)).primeCompl) :
    IsUnit (WeakLocus.coeff (interpolationCoefficientParameter p) s) := by
  exact (IsLocalRing.notMem_maximalIdeal).mp s.property

/-- Constant coefficient extends through the actual closed vertex
localization to the coefficient DVR. -/
@[expose] noncomputable def closedCoefficient (p : ℕ) [Fact p.Prime] :
    InterpolationClosedRing p →+* InterpolationCoefficientRing p :=
  IsLocalization.lift (S := InterpolationClosedRing p)
    (coeff_unit_on_vertex_denominator p)

theorem closedCoefficient_on_graded (p : ℕ) [Fact p.Prime]
    (b : interpolationAlgebra (interpolationCoefficientParameter p)) :
    closedCoefficient p (algebraMap _ (InterpolationClosedRing p) b) =
      WeakLocus.coeff (interpolationCoefficientParameter p) b :=
  IsLocalization.lift_eq (S := InterpolationClosedRing p) (coeff_unit_on_vertex_denominator p) b

theorem closedCoefficient_on_coefficient (p : ℕ) [Fact p.Prime]
    (a : InterpolationCoefficientRing p) :
    closedCoefficient p (algebraMap _ (InterpolationClosedRing p) a) = a := by
  let t := interpolationCoefficientParameter p
  rw [IsScalarTower.algebraMap_apply (InterpolationCoefficientRing p)
    (interpolationAlgebra t) (InterpolationClosedRing p),
    closedCoefficient_on_graded, WeakLocus.coeff_base]

theorem closedCoefficient_parameter (p : ℕ) [Fact p.Prime] :
    closedCoefficient p (interpolationVertexParameter (interpolationCoefficientParameter p)) =
      interpolationCoefficientParameter p := by
  let t := interpolationCoefficientParameter p
  rw [interpolationVertexParameter, closedCoefficient_on_graded, WeakLocus.coeff_base]

/-- The kernel of the retraction is exactly the positive-degree prime. -/
theorem closedCoefficient_ker (p : ℕ) [Fact p.Prime] :
    RingHom.ker (closedCoefficient p) =
      vertexLineIdeal (interpolationCoefficientParameter p) := by
  let t := interpolationCoefficientParameter p
  let B := interpolationAlgebra t
  let R := InterpolationClosedRing p
  let P := (interpolationVertex t).primeCompl
  rw [← IsLocalization.map_under P R (RingHom.ker (closedCoefficient p)), vertexLineIdeal]
  congr 1
  ext b
  change closedCoefficient p (algebraMap B R b) = 0 ↔
    WeakLocus.coeff t b = 0
  rw [closedCoefficient_on_graded]

private theorem coefficientRing_maximalIdeal (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal (InterpolationCoefficientRing p) =
      Ideal.span ({interpolationCoefficientParameter p} : Set (InterpolationCoefficientRing p)) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (interpolationCoefficientPrime p)
    (InterpolationCoefficientRing p)]
  change (Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod p)))).map
    (algebraMap _ (InterpolationCoefficientRing p)) = _
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private theorem coefficientRing_DVR (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing (InterpolationCoefficientRing p) := by
  let D := Polynomial (ZMod p)
  let A := InterpolationCoefficientRing p
  let N := (interpolationCoefficientPrime p).primeCompl
  let : IsPrincipalIdealRing A := ⟨fun I => by
    rw [← IsLocalization.map_under N A I]
    exact (show (I.under D).IsPrincipal from inferInstance).map_ringHom (algebraMap D A)⟩
  refine { not_a_field' := ?_ }
  rw [coefficientRing_maximalIdeal]
  intro hh
  have hm := Ideal.mem_span_singleton_self (interpolationCoefficientParameter p)
  exact interpolationCoefficientParameter_ne_zero p (Ideal.mem_bot.mp (hh ▸ hm))

/-- Every nonzero coefficient is a unit times a power of the actual
coefficient parameter. -/
theorem coefficientRing_unit_parameter (p : ℕ) [Fact p.Prime]
    {d : InterpolationCoefficientRing p} (hd : d≠0) :
    ∃ i : ℕ, ∃ u : (InterpolationCoefficientRing p)ˣ,
      d = (u : InterpolationCoefficientRing p)*(interpolationCoefficientParameter p)^i := by
  let : IsDiscreteValuationRing (InterpolationCoefficientRing p) := coefficientRing_DVR p
  exact IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (coefficientRing_maximalIdeal p))

/-- Coefficients outside the positive-degree prime have one exponent
threshold valid for all ideals in the actual local ring. -/
theorem all_ideals_test_outside_positive (p : ℕ) [Fact p.Prime]
    {d : InterpolationClosedRing p} (hd : d∉vertexLineIdeal (interpolationCoefficientParameter p)) :
    ∃ N : ℕ, ∀ (I : Ideal (InterpolationClosedRing p)), IsTestExponent p N d I := by
  let t := interpolationCoefficientParameter p
  let A := InterpolationCoefficientRing p
  let R := InterpolationClosedRing p
  let K := InterpolationCoefficientFractionField p
  let z := interpolationVertexParameter t
  let P := vertexLineIdeal t
  let f := closedCoefficient p
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  have hP : P ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (J := P) ((vertexLineIdeal_isPrime t).ne_top)
  have hPc : Compatible p P := fun e _ φ hφ w hw =>
    vertex_compatible (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p)
      (IsFractionRing.injective A K) hφ hw
  have hfd : f d≠0 := by
    intro hh
    apply hd
    rw [← closedCoefficient_ker p]
    exact hh
  obtain ⟨i,u,hu⟩ := coefficientRing_unit_parameter p hfd
  let v : Rˣ := Units.map (algebraMap A R) u
  have hres : d - (v:R)*z^i ∈ P := by
    change d - (v:R)*z^i ∈ vertexLineIdeal (interpolationCoefficientParameter p)
    rw [← closedCoefficient_ker p]
    change f (d - (v:R)*z^i)=0
    have hbase : f (v:R) = (u:A) := by
      change closedCoefficient p (algebraMap A R (u:A)) = _
      exact closedCoefficient_on_coefficient p _
    have hz : f z = t := closedCoefficient_parameter p
    rw [f.map_sub d ((v:R)*z^i), f.map_mul (v:R) (z^i),
      map_pow f z i, hbase, hz, hu, sub_self]
  refine ⟨i+1,fun I e he y hy => ?_⟩
  apply (memTightClosure_iff_mem (interpolationClosedRing_weaklyFRegular p)).mpr
  exact all_ideals_test_of_unit_times_parameter (Fact.out : p.Prime).one_lt hP hPc v hres
    (fun e he => by
      obtain ⟨ψ,hψ,h⟩ := interpolationClosedRing_exact_traceSections p e i he
      exact ⟨ψ,hψ,by simpa using h i he⟩) e he I y hy

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.closedCoefficient_ker
#print axioms FRegularity.PaperTests.all_ideals_test_outside_positive

