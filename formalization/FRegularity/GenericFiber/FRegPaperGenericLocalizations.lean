module

public import FRegularity.TestIdeals.FRegPaperSplinter

/-!
# The two localizations of the generic fibre in §7

The ordinary principal-open ring is not identified with the generic
stalk.  Its denominator monoid is only shown to avoid the vertex prime.
The two resulting algebra structures commute with the original maps.
-/

public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperSplinter
open WeakLocus

section Denominators
variable {A K E : Type} [CommRing A] [IsDomain A] [CommRing K] [Algebra A K]
  {t : A} [IsLocalization.Away t K] [CommRing E] [Algebra (interpolationAlgebra t) E]

/-- Localize first in the coefficient parameter, then in a larger
denominator monoid avoiding the positive-degree prime. -/
theorem lift_denominators (hi : Function.Injective (algebraMap A K))
    (N : Submonoid (interpolationAlgebra t)) [IsLocalization N E]
    (hN : Submonoid.powers (algebraMap A (interpolationAlgebra t) t) ≤ N)
    (hL : N ≤ (line t).asIdeal.primeCompl) :
    ∃ _ : Algebra (interpolationAlgebra (algebraMap A K t)) E,
      ∃ M : Submonoid (interpolationAlgebra (algebraMap A K t)),
        IsLocalization M E ∧
        (∀ z ∈ M, (z.val : InterpolationPolynomialRing K).coeff 0 ≠ 0) ∧
        (∀ b : interpolationAlgebra t, algebraMap _ E (interpolationBaseChange
          (algebraMap A K) t b) = algebraMap (interpolationAlgebra t) E b) := by
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (algebraMap A K t)
  let U := Submonoid.powers (algebraMap A B t)
  let : Algebra B C := (interpolationBaseChange (algebraMap A K) t).toAlgebra
  let : IsLocalization U C := interpolationAlgebra_isLocalization (t := t) hi
  let : Algebra C E := IsLocalization.localizationAlgebraOfSubmonoidLe C E U N hN
  let : IsScalarTower B C E :=
    IsLocalization.localization_isScalarTower_of_submonoid_le C E U N hN
  refine ⟨inferInstance,N.map (algebraMap B C),
    IsLocalization.isLocalization_of_submonoid_le C E U N hN,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    change (MvPolynomial.map (algebraMap A K) a.val).coeff 0 ≠ 0
    rw [MvPolynomial.coeff_map, map_ne_zero_iff _ hi]
    exact fun e ↦ hL ha (RingHom.mem_ker.mpr e)
  · exact fun b ↦ (IsScalarTower.algebraMap_apply B C E b).symm

end Denominators

section Vertex
variable {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]

/-- Pull the principal-open denominators all the way back to the
unlocalized interpolation algebra. -/
@[expose] noncomputable def openDenoms (t : A) : Submonoid (interpolationAlgebra t) :=
  IsLocalization.localizationLocalizationSubmodule (interpolationVertex t).primeCompl
    (Submonoid.powers (interpolationVertexParameter t))

omit [IsDomain A] in
theorem powers_le_openDenoms (t : A) :
    Submonoid.powers (algebraMap A (interpolationAlgebra t) t) ≤ openDenoms t := by
  refine Submonoid.powers_le.mpr ?_
  apply IsLocalization.mem_localizationLocalizationSubmodule.mpr
  exact ⟨⟨interpolationVertexParameter t, Submonoid.mem_powers _⟩, 1,
    by rw [Submonoid.coe_one,map_one,mul_one]; rfl⟩

theorem openDenoms_le_compl {t : A} (ht : t ≠ 0) :
    openDenoms t ≤ (line t).asIdeal.primeCompl := by
  intro x hx
  obtain ⟨⟨_,n,rfl⟩,z,h⟩ := IsLocalization.mem_localizationLocalizationSubmodule.mp hx
  have he : x = algebraMap A (interpolationAlgebra t) t ^ n * z.val := by
    apply IsLocalization.injective (InterpolationVertexRing t)
      (Ideal.primeCompl_le_nonZeroDivisors (interpolationVertex t))
    rw [map_mul,map_pow]
    exact h
  have hz : z.val ∈ (line t).asIdeal.primeCompl :=
    fun e ↦ Set.disjoint_left.mp (line_disjoint t) z.property e
  rw [he]
  exact (line t).asIdeal.primeCompl.mul_mem
    ((line t).asIdeal.primeCompl.pow_mem (parameter_out ht) n) hz

end Vertex


section General
variable {A K : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [CommRing K] [Algebra A K]
  {t : A} [IsLocalization.Away t K]

/-- Both kinds of localization are recorded using the original algebra
map on the closed vertex ring. -/
@[expose] def FromGeneric (K : Type) [CommRing K] [Algebra A K] (t : A) (E : Type)
    [CommRing E] [Algebra (InterpolationVertexRing t) E] : Prop :=
  ∃ _ : Algebra (interpolationAlgebra (algebraMap A K t)) E,
    ∃ M : Submonoid (interpolationAlgebra (algebraMap A K t)), IsLocalization M E ∧
      (∀ z ∈ M, (z.val : InterpolationPolynomialRing K).coeff 0 ≠ 0) ∧
      (∀ b : interpolationAlgebra t,
        algebraMap _ E (interpolationBaseChange (algebraMap A K) t b) =
          algebraMap (InterpolationVertexRing t) E
            (algebraMap (interpolationAlgebra t) (InterpolationVertexRing t) b))

theorem fromGeneric_away (ht : t ≠ 0) (hi : Function.Injective (algebraMap A K))
    (E : Type) [CommRing E] [Algebra (InterpolationVertexRing t) E]
    [IsLocalization.Away (interpolationVertexParameter t) E] :
    FromGeneric K t E := by
  let B := interpolationAlgebra t
  let R := InterpolationVertexRing t
  let : Algebra B E := ((algebraMap R E).comp (algebraMap B R)).toAlgebra
  let : IsScalarTower B R E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsLocalization (openDenoms t) E :=
    IsLocalization.localization_localization_isLocalization (interpolationVertex t).primeCompl
      (Submonoid.powers (interpolationVertexParameter t)) E
  exact lift_denominators (E := E) hi (openDenoms t)
    (powers_le_openDenoms t) (openDenoms_le_compl ht)

theorem fromGeneric_stalk (ht : t ≠ 0) (hi : Function.Injective (algebraMap A K)) :
    FromGeneric K t (Localization.AtPrime (vertexPrime t)) := by
  let : IsLocalization.AtPrime (Localization.AtPrime (vertexPrime t)) (line t).asIdeal :=
    vertexPrime_localization t
  exact lift_denominators (E := Localization.AtPrime (vertexPrime t)) hi
    (line t).asIdeal.primeCompl (Submonoid.powers_le.mpr (parameter_out ht)) le_rfl

end General

section Glue
variable (p : ℕ) [Fact p.Prime]

local notation "Aₚ" => InterpolationCoefficientRing p
local notation "Kₚ" => InterpolationCoefficientFractionField p
local notation "tₚ" => interpolationCoefficientParameter p
local notation "Bₚ" => interpolationAlgebra tₚ
local notation "Cₚ" => interpolationAlgebra (interpolationGenericParameter p)
local notation "Rₚ" => InterpolationClosedRing p
local notation "Tₚ" => InterpolationParameterLocalization p
local notation "Vₚ" => GenericStalk p

/-- The actual principal open R[1/t], with denominators of nonzero
constant term, and compatibility on the original graded algebra. -/
theorem away_localization :
    ∃ _ : Algebra Cₚ Tₚ, ∃ M : Submonoid Cₚ, IsLocalization M Tₚ ∧
      (∀ z ∈ M, (z.val : InterpolationPolynomialRing Kₚ).coeff 0 ≠ 0) ∧
      (∀ b : Bₚ, algebraMap Cₚ Tₚ (interpolationBaseChange (algebraMap Aₚ Kₚ) tₚ b) =
        algebraMap Rₚ Tₚ (algebraMap Bₚ Rₚ b)) := by
  let : IsLocalization.Away tₚ Kₚ := interpolationCoefficientFractionField_isLocalization p
  exact fromGeneric_away (interpolationCoefficientParameter_ne_zero p)
    (IsFractionRing.injective Aₚ Kₚ) Tₚ

/-- The actual generic stalk R at the extended vertex prime, with
denominators of nonzero constant term and the same compatibility. -/
theorem stalk_localization :
    ∃ _ : Algebra Cₚ Vₚ, ∃ M : Submonoid Cₚ, IsLocalization M Vₚ ∧
      (∀ z ∈ M, (z.val : InterpolationPolynomialRing Kₚ).coeff 0 ≠ 0) ∧
      (∀ b : Bₚ, algebraMap Cₚ Vₚ (interpolationBaseChange (algebraMap Aₚ Kₚ) tₚ b) =
        algebraMap Rₚ Vₚ (algebraMap Bₚ Rₚ b)) := by
  let : IsLocalization.Away tₚ Kₚ := interpolationCoefficientFractionField_isLocalization p
  exact fromGeneric_stalk (interpolationCoefficientParameter_ne_zero p)
    (IsFractionRing.injective Aₚ Kₚ)

end Glue

end FRegularity.PaperSplinter
