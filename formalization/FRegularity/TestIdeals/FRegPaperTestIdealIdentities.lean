module

public import FRegularity.TestIdeals.FRegPaperTestsExact
public import FRegularity.TestIdeals.FRegPaperTestGenerators
public import FRegularity.TestIdeals.FRegPaperCompatibility

/-! Exact big and finitistic test ideals for the paper's concrete witness. -/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace FRegularity.PaperTests

open FRegularity.PaperAudit

private theorem closedRing_power_maps (p : ℕ) [Fact p.Prime]
    (d : InterpolationClosedRing p) (hd : d ≠ 0) :
    ∃ n e : ℕ, ∃ φ : InterpolationClosedRing p →+ InterpolationClosedRing p,
      IsFrobeniusInverseLinear (R := InterpolationClosedRing p) (M := InterpolationClosedRing p)
        p e φ ∧ φ d = (interpolationVertexWitness (interpolationCoefficientParameter p))^n := by
  let t := interpolationCoefficientParameter p
  obtain ⟨ℓ, _, e, φ, hφ, hv⟩ := power_maps
    (R := InterpolationClosedRing p) (S := InterpolationWitnessLocalization p)
    (finite_frobenius_interpolationVertexRing p) (interpolationVertexWitness_ne_zero t)
    (stronglyFRegular_interpolationVertexWitnessLocalization (L := InterpolationWitnessLocalization p) p)
    d hd
  exact ⟨ℓ,e,φ,hφ,hv⟩

private theorem closedRing_split_one (p e : ℕ) [Fact p.Prime] :
    ∃ φ : InterpolationClosedRing p →+ InterpolationClosedRing p,
      IsFrobeniusInverseLinear (R := InterpolationClosedRing p) (M := InterpolationClosedRing p)
        p e φ ∧ φ 1 = 1 := by
  have hq : 0<p^e := Nat.pow_pos (Fact.out : p.Prime).pos
  obtain ⟨φ,hφ,h⟩ := interpolationClosedRing_exact_traceSections p e 0 hq
  exact ⟨φ,hφ,by simpa using h 0 hq⟩

private theorem closedRing_positive_compatible (p : ℕ) [Fact p.Prime] :
    Compatible (R := InterpolationClosedRing p) p
      (vertexLineIdeal (interpolationCoefficientParameter p)) := by
  intro e he ψ hψ x hx
  let t := interpolationCoefficientParameter p
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  exact vertex_compatible (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)
    (IsFractionRing.injective A K) hψ hx

private theorem closedRing_witness_mem_positive (p : ℕ) [Fact p.Prime] :
    interpolationVertexWitness (interpolationCoefficientParameter p) ∈
      vertexLineIdeal (interpolationCoefficientParameter p) := by
  let t := interpolationCoefficientParameter p
  apply Ideal.mem_map_of_mem
  change WeakLocus.coeff t (fiberDistinguishedWitness t) = 0
  rw [fiberDistinguishedWitness_eq]
  simp [WeakLocus.coeff, fiberSmallGenerator, fiberSmallPolynomial]

/-- On every localization of the closed vertex ring, every nonzero compatible
ideal contains the extension of the actual six-generator positive-degree ideal. -/
theorem positiveIdeal_map_le_every_nonzero_compatible (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] [Algebra (InterpolationClosedRing p) S]
    (M : Submonoid (InterpolationClosedRing p)) [IsLocalization M S]
    {H : Ideal S} (h0 : H≠⊥) (hH : Compatible p H) :
    (vertexLineIdeal (interpolationCoefficientParameter p)).map
      (algebraMap (InterpolationClosedRing p) S) ≤ H := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let A := InterpolationCoefficientRing p
  let B := interpolationAlgebra t
  let f := algebraMap R S
  let fB := algebraMap B R
  have hδ : f (interpolationVertexWitness t)∈H :=
    compatible_contains_distinguished_localization (R := R) M (Fact.out : p.Prime).one_lt
      (fun e _ => closedRing_split_one p e) (closedRing_power_maps p) h0 hH
  have hsmall (i : Fin 3) : f (fB (fiberSmallGenerator t i))∈H := by
    obtain ⟨φ,hφ,hv⟩ := (closedRing_generator_trace_chain p i).1
    let ψ := localizeFrobeniusInverseLinear (S := S) (M := M) hφ
    have hψ := isFrobeniusInverseLinear_localize (S := S) (M := M) hφ
    have hh := hH 3 (by decide) ψ hψ _ hδ
    change localizeFrobeniusInverseLinear (S := S) (M := M) hφ
      (f (interpolationVertexWitness t))∈H at hh
    rw [localizeFrobeniusInverseLinear_algebraMap, hv, map_neg] at hh
    exact (Ideal.neg_mem_iff H).mp hh
  have hlarge (i : Fin 3) : f (fB (fiberLargeGenerator t i))∈H := by
    obtain ⟨φ,hφ,hv⟩ := (closedRing_generator_trace_chain p i).2
    let ψ := localizeFrobeniusInverseLinear (S := S) (M := M) hφ
    have hψ := isFrobeniusInverseLinear_localize (S := S) (M := M) hφ
    have hh := hH 3 (by decide) ψ hψ _ (hsmall i)
    change localizeFrobeniusInverseLinear (S := S) (M := M) hφ
      (f (fB (fiberSmallGenerator t i)))∈H at hh
    rwa [localizeFrobeniusInverseLinear_algebraMap, hv] at hh
  change ((WeakLocus.line t).asIdeal.map fB).map f ≤ H
  rw [Ideal.map_map]
  apply Ideal.map_le_iff_le_comap.mpr
  change RingHom.ker (WeakLocus.coeff t) ≤ H.comap (f.comp fB)
  apply ker_le_of_adjoin (WeakLocus.coeff t) (WeakLocus.coeff_base t)
    (six_gen_local (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p))
  · intro b hb
    rcases hb with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp [WeakLocus.coeff, fiberSmallGenerator, fiberSmallPolynomial]
    · simp [WeakLocus.coeff, fiberLargeGenerator, fiberLargePolynomial]
  · intro b hb
    rcases hb with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact hsmall i
    · exact hlarge i

/-- The intersection is attained by the concrete nonzero compatible ideal,
so it is the manuscript's least nonzero compatible (big test) ideal. -/
theorem localized_big_test_exact (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] [Algebra (InterpolationClosedRing p) S] [ExpChar S p]
    (M : Submonoid (InterpolationClosedRing p)) [IsLocalization M S]
    (hf : Function.Injective (algebraMap (InterpolationClosedRing p) S)) :
    bigTestIntersection p S =
      (vertexLineIdeal (interpolationCoefficientParameter p)).map
        (algebraMap (InterpolationClosedRing p) S) := by
  let t := interpolationCoefficientParameter p
  let f := algebraMap (InterpolationClosedRing p) S
  apply bigTestIntersection_eq_of_least
  · exact (Submodule.ne_bot_iff _).mpr ⟨f (interpolationVertexWitness t),
      Ideal.mem_map_of_mem f (closedRing_witness_mem_positive p),
      (map_ne_zero_iff f hf).mpr (interpolationVertexWitness_ne_zero t)⟩
  · exact compatible_map_localization M hf (finite_frobenius_interpolationVertexRing p)
      (closedRing_positive_compatible p)
  · intro H h0 hH
    exact positiveIdeal_map_le_every_nonzero_compatible p M h0 hH

theorem closedRing_big_test_exact (p : ℕ) [Fact p.Prime] :
    bigTestIntersection p (InterpolationClosedRing p) =
      vertexLineIdeal (interpolationCoefficientParameter p) := by
  let M : Submonoid (InterpolationClosedRing p) := ⊥
  let : IsLocalization M (InterpolationClosedRing p) :=
    IsLocalization.self (show M≤IsUnit.submonoid (InterpolationClosedRing p) from bot_le)
  have hin : Function.Injective (algebraMap (InterpolationClosedRing p) (InterpolationClosedRing p)) := by
    rw [Algebra.algebraMap_self]
    exact Function.injective_id
  have h := localized_big_test_exact p (S := InterpolationClosedRing p) M hin
  simpa only [Algebra.algebraMap_self, Ideal.map_id] using h

theorem parameterLocalization_big_test_exact (p : ℕ) [Fact p.Prime] :
    bigTestIntersection p (InterpolationParameterLocalization p) =
      (vertexLineIdeal (interpolationCoefficientParameter p)).map
        (algebraMap (InterpolationClosedRing p) (InterpolationParameterLocalization p)) := by
  let t := interpolationCoefficientParameter p
  let z := interpolationVertexParameter t
  let S := InterpolationParameterLocalization p
  exact localized_big_test_exact p (S := S) (Submonoid.powers z)
    (IsLocalization.injective (R := InterpolationClosedRing p) (M := Submonoid.powers z)
      S (powers_le_nonZeroDivisors_of_noZeroDivisors
        (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p))))

/-- The localization of the actual closed vertex ring at its positive prime. -/
noncomputable abbrev InterpolationLineStalk (p : ℕ) [Fact p.Prime] :=
  Localization.AtPrime (vertexLineIdeal (interpolationCoefficientParameter p))

noncomputable instance interpolationLineStalk_commRing (p : ℕ) [Fact p.Prime] :
    CommRing (InterpolationLineStalk p) :=
  @OreLocalization.instCommRing (InterpolationClosedRing p) inferInstance
    (vertexLineIdeal (interpolationCoefficientParameter p)).primeCompl inferInstance

theorem interpolationLineStalk_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap (InterpolationClosedRing p) (InterpolationLineStalk p)) :=
  IsLocalization.injective (R := InterpolationClosedRing p)
    (M := (vertexLineIdeal (interpolationCoefficientParameter p)).primeCompl)
    (InterpolationLineStalk p) (Ideal.primeCompl_le_nonZeroDivisors _)

instance interpolationLineStalk_expChar (p : ℕ) [Fact p.Prime] :
    ExpChar (InterpolationLineStalk p) p :=
  expChar_of_injective_algebraMap (interpolationLineStalk_injective p) p

theorem lineStalk_big_test_exact (p : ℕ) [Fact p.Prime] :
    bigTestIntersection p (InterpolationLineStalk p) =
      (vertexLineIdeal (interpolationCoefficientParameter p)).map
        (algebraMap (InterpolationClosedRing p) (InterpolationLineStalk p)) :=
  localized_big_test_exact p (vertexLineIdeal (interpolationCoefficientParameter p)).primeCompl
    (interpolationLineStalk_injective p)

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.closedRing_big_test_exact
#print axioms FRegularity.PaperTests.parameterLocalization_big_test_exact
#print axioms FRegularity.PaperTests.lineStalk_big_test_exact

