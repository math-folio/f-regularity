module

public import FRegularity.TestIdeals.FRegPaperTestIdealIdentities

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace FRegularity.PaperTests
open FRegularity.PaperAudit

section Generic
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {p : ℕ} [ExpChar R p] [ExpChar S p]

theorem frobeniusPower_map_local (e : ℕ) (I : Ideal R) :
    (frobeniusPower p e I).map (algebraMap R S) =
      frobeniusPower p e (I.map (algebraMap R S)) := by
  let f := algebraMap R S
  change (I.map (iterateFrobenius R p e)).map f =
    (I.map f).map (iterateFrobenius S p e)
  rw [Ideal.map_map, Ideal.map_map, f.iterateFrobenius_comm p e]

omit [ExpChar R p] [ExpChar S p] in
/-- The colon by one specified element commutes with arbitrary localization. -/
theorem localized_colon_singleton (M : Submonoid R) [IsLocalization M S] (I : Ideal R) (x : R) :
    (I.map (algebraMap R S)).colon ({algebraMap R S x} : Set S) =
      (I.colon ({x} : Set R)).map (algebraMap R S) := by
  ext z
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M z
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hmk : IsLocalization.mk' S a s * algebraMap R S x = IsLocalization.mk' S (a*x) s := by
    rw [← IsLocalization.mk'_one (M := M) (S := S) x, ← IsLocalization.mk'_mul, mul_one]
  rw [hmk, IsLocalization.mk'_mem_map_algebraMap_iff M S,
    IsLocalization.mk'_mem_map_algebraMap_iff M S]
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, mul_assoc]

/-- A cleared nonzero witness remains a tight-closure witness in every
injective localization that inverts the clearing parameter. -/
theorem memTightClosure_of_clear_to_unit
    (hi : Function.Injective (algebraMap R S)) {t δ x : R} {I : Ideal R}
    (ht : IsUnit (algebraMap R S t)) (hδ : δ≠0)
    (h : ∀ e : ℕ, ∃ n : ℕ, t^n*δ*x^(p^e)∈frobeniusPower p e I) :
    memTightClosure p (I.map (algebraMap R S)) (algebraMap R S x) := by
  let f := algebraMap R S
  refine ⟨f δ,(map_ne_zero_iff f hi).mpr hδ,0,?_⟩
  intro e _
  obtain ⟨n,hn⟩ := h e
  have hm := Ideal.mem_map_of_mem f hn
  rw [frobeniusPower_map_local, map_mul, map_mul, map_pow, map_pow, mul_assoc] at hm
  exact (Ideal.unit_mul_mem_iff_mem _ (ht.pow n)).mp hm

end Generic

/-- At every injective localization where the parameter is a unit, the
finitistic test ideal equals the actual extended positive-degree ideal. -/
theorem localized_finitistic_test_exact (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] [Algebra (InterpolationClosedRing p) S] [ExpChar S p]
    (M : Submonoid (InterpolationClosedRing p)) [IsLocalization M S]
    (hi : Function.Injective (algebraMap (InterpolationClosedRing p) S))
    (ht : IsUnit (algebraMap (InterpolationClosedRing p) S
      (interpolationVertexParameter (interpolationCoefficientParameter p)))) :
    finitisticTestIdeal p S =
      (vertexLineIdeal (interpolationCoefficientParameter p)).map
        (algebraMap (InterpolationClosedRing p) S) := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let f := algebraMap R S
  let I := interpolationVertexFiberIdeal t
  let x := interpolationVertexLargeGenerator t ^ 2
  let P := vertexLineIdeal t
  have hb := localized_big_test_exact p (S := S) M hi
  have hc : ∀ N : ℕ, ∀ d : S, d≠0 → coefficientHull p N d≠⊥ := by
    intro N d hd
    refine coefficientHull_nonzero_of_splitOne ?_ N hd
    intro e
    have hq : 0<p^e := Nat.pow_pos (Fact.out : p.Prime).pos
    obtain ⟨φ,hφ,h⟩ := interpolationClosedRing_exact_traceSections p e 0 hq
    have h1 : φ 1 = 1 := by simpa using h 0 hq
    refine ⟨localizeFrobeniusInverseLinear (S := S) (M := M) hφ,
      isFrobeniusInverseLinear_localize (S := S) (M := M) hφ, ?_⟩
    simpa only [map_one, h1] using
      localizeFrobeniusInverseLinear_algebraMap (S := S) (M := M) hφ (1:R)
  have hz : memTightClosure p (I.map f) (f x) :=
    memTightClosure_of_clear_to_unit (R := R) (S := S) hi ht (interpolationVertexWitness_ne_zero t)
      (interpolationClosedRing_pow_mul_mem_frobeniusPower p)
  have hcol : (I.map f).colon ({f x} : Set S) ≤ P.map f := by
    rw [localized_colon_singleton (R := R) (S := S) M I x]
    apply Ideal.map_mono
    intro y hy
    have hh : y*x ∈ I := Submodule.mem_colon_singleton.mp hy
    rw [mul_comm] at hh
    exact vertex_colon_line (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p) y hh
  apply le_antisymm ?_ (hb ▸ bigTestIntersection_le_finitisticTestIdeal hc)
  intro d hd
  apply hcol
  apply Submodule.mem_colon_singleton.mpr
  exact mem_finitisticTestIdeal.mp hd (I.map f) (f x) hz

theorem parameterLocalization_finitistic_test_exact (p : ℕ) [Fact p.Prime] :
    finitisticTestIdeal p (InterpolationParameterLocalization p) =
      (vertexLineIdeal (interpolationCoefficientParameter p)).map
        (algebraMap (InterpolationClosedRing p) (InterpolationParameterLocalization p)) := by
  let t := interpolationCoefficientParameter p
  let z := interpolationVertexParameter t
  let S := InterpolationParameterLocalization p
  exact localized_finitistic_test_exact p (S := S) (Submonoid.powers z)
    (IsLocalization.injective (R := InterpolationClosedRing p) (M := Submonoid.powers z)
      S (powers_le_nonZeroDivisors_of_noZeroDivisors
        (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p))))
    (IsLocalization.Away.algebraMap_isUnit (S := S) z)

theorem lineStalk_finitistic_test_exact (p : ℕ) [Fact p.Prime] :
    finitisticTestIdeal p (InterpolationLineStalk p) =
      (vertexLineIdeal (interpolationCoefficientParameter p)).map
        (algebraMap (InterpolationClosedRing p) (InterpolationLineStalk p)) := by
  let t := interpolationCoefficientParameter p
  let P := vertexLineIdeal t
  let S := InterpolationLineStalk p
  exact localized_finitistic_test_exact p (S := S) P.primeCompl
    (interpolationLineStalk_injective p)
    (IsLocalization.map_units (M := P.primeCompl) S
      (⟨interpolationVertexParameter t, vertex_parameter_out (interpolationCoefficientParameter_ne_zero p)⟩ :
        P.primeCompl))

theorem positive_coefficients_have_no_testExponent (p : ℕ) [Fact p.Prime]
    {d : InterpolationClosedRing p}
    (hd : d∈vertexLineIdeal (interpolationCoefficientParameter p)) (N : ℕ) :
    ¬ IsTestExponent p N d (interpolationVertexFiberIdeal (interpolationCoefficientParameter p)) := by
  let t := interpolationCoefficientParameter p
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  refine not_testExponent_of_mem_clearedWitnessIdeal
    (S := InterpolationParameterLocalization p)
    (t := interpolationVertexParameter t) (x := interpolationVertexLargeGenerator t ^ 2)
    (interpolationClosedRing_weaklyFRegular p) (interpolationClosedRing_nonmem p) ?_ N
  apply (mem_clearedWitnessIdeal (t := interpolationVertexParameter t)).mpr
  intro e
  exact vertex_p_pow_mem_clear (p := p) (e := e)
    (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (IsFractionRing.injective A K) hd

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.parameterLocalization_finitistic_test_exact
#print axioms FRegularity.PaperTests.lineStalk_finitistic_test_exact
#print axioms FRegularity.PaperTests.positive_coefficients_have_no_testExponent

