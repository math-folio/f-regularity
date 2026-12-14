module

public import FRegularity.GenericFiber.FRegPaperGenericLocalizations
public import FRegularity.GenericFiber.FRegPaperRegularAwayCharts

/-!
# Regularity of the actual principal open away from the section

We identify the extensions of both vertex ideals as *the same ideal*
of E = R[1/t]. Every other stalk of E is regular by the generic-fiber
charts and transitivity of localization. No implication from strong
F-regularity to regularity is used.
-/

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

namespace FRegularity.PaperCharts

open PaperSplinter WeakLocus

section Transfer
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem regular_localization_off (M : Submonoid A) [IsLocalization M B]
    (P : Ideal A)
    (h : ∀ Q : Ideal A, ∀ [Q.IsPrime], Q ≠ P → IsRegularLocalRing (Localization.AtPrime Q))
    (J : Ideal B) [J.IsPrime] (hne : J ≠ P.map (algebraMap A B)) :
    IsRegularLocalRing (Localization.AtPrime J) := by
  let Q := J.comap (algebraMap A B)
  have hq : Q ≠ P := by
    intro eq
    apply hne
    rw [← eq]
    exact (IsLocalization.map_under M B J).symm
  let L := Localization.AtPrime J
  have : IsLocalization.AtPrime L Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M L J
  have : IsRegularLocalRing (Localization.AtPrime Q) := h Q hq
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) L).toRingEquiv

end Transfer

section Vertex
variable {A K : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [Field K] [Algebra A K]
  {t : A} [IsLocalization.Away t K]

theorem vertex_generic_map (hi : Function.Injective (algebraMap A K))
    (E : Type) [CommRing E] [Algebra (InterpolationVertexRing t) E]
    [Algebra (interpolationAlgebra (algebraMap A K t)) E]
    (hf : ∀ b : interpolationAlgebra t,
      algebraMap _ E (interpolationBaseChange (algebraMap A K) t b) =
        algebraMap (InterpolationVertexRing t) E
          (algebraMap (interpolationAlgebra t) (InterpolationVertexRing t) b)) :
    (line (algebraMap A K t)).asIdeal.map (algebraMap _ E) =
      (vertexPrime t).map (algebraMap (InterpolationVertexRing t) E) := by
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (algebraMap A K t)
  let f := interpolationBaseChange (algebraMap A K) t
  let : Algebra B C := f.toAlgebra
  let : IsLocalization.Away (algebraMap A B t) C := interpolationAlgebra_isLocalization hi
  have hu : (line (algebraMap A K t)).asIdeal.comap f = (line t).asIdeal := by
    ext b
    rw [Ideal.mem_comap]
    change (MvPolynomial.map (algebraMap A K) b.val).coeff 0 = 0 ↔ b.val.coeff 0 = 0
    rw [MvPolynomial.coeff_map,map_eq_zero_iff _ hi]
  have hg : (line t).asIdeal.map f = (line (algebraMap A K t)).asIdeal := by
    rw [← hu]
    exact IsLocalization.map_under (Submonoid.powers (algebraMap A B t)) C _
  rw [← hg, vertexPrime, Ideal.map_map, Ideal.map_map]
  exact congrArg (line t).asIdeal.map (RingHom.ext hf)

end Vertex

section Actual
variable (p : ℕ) [Fact p.Prime]
local notation "Aₚ" => InterpolationCoefficientRing p
local notation "Kₚ" => InterpolationCoefficientFractionField p
local notation "tₚ" => interpolationCoefficientParameter p
local notation "Cₚ" => interpolationAlgebra (interpolationGenericParameter p)
local notation "Rₚ" => InterpolationClosedRing p
local notation "Eₚ" => InterpolationParameterLocalization p

/-- Section 9: the extended vertex is maximal, and E away from it is regular. -/
theorem open_regular_away :
    let P := (vertexPrime tₚ).map (algebraMap Rₚ Eₚ)
    P.IsMaximal ∧ ∀ Q : Ideal Eₚ, ∀ [Q.IsPrime], Q ≠ P →
      IsRegularLocalRing (Localization.AtPrime Q) := by
  let : IsLocalization.Away tₚ Kₚ := interpolationCoefficientFractionField_isLocalization p
  obtain ⟨a,M,hl,hm,hf⟩ := away_localization p
  let : Algebra (interpolationAlgebra (algebraMap Aₚ Kₚ tₚ)) Eₚ := a
  let t := interpolationGenericParameter p
  have hP : (line t).asIdeal.map (algebraMap Cₚ Eₚ) =
      (vertexPrime tₚ).map (algebraMap Rₚ Eₚ) :=
    vertex_generic_map (t := tₚ) (IsFractionRing.injective Aₚ Kₚ) Eₚ hf
  have hj : (line t).asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective
    (coeff t) (fun z ↦ ⟨algebraMap Kₚ Cₚ z, coeff_base t z⟩)
  have hd : Disjoint (M : Set Cₚ) ((line t).asIdeal : Set Cₚ) :=
    Set.disjoint_left.mpr (fun z hm' hz ↦ hm z hm'
      (show coeff t z = 0 from RingHom.mem_ker.mp hz))
  dsimp only
  rw [← hP]
  exact ⟨IsLocalization.isMaximal_of_isMaximal_disjoint M Eₚ _ hd,
    regular_localization_off M (line t).asIdeal (regular_away p)⟩

end Actual

end FRegularity.PaperCharts
