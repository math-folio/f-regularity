import FRegularity.Foundations.FRegPaperGApplications
import FRegularity.Construction.FRegPaperCM
import FRegularity.Construction.FRegPaperEmbeddingDimension
import FRegularity.GenericFiber.FRegPaperGenericHeight
import FRegularity.Localization.FRegPaperCubicIsoClosed
import FRegularity.Localization.FRegPaperCubicIsoConcrete
import FRegularity.Localization.FRegPaperLocalizedClosure
import FRegularity.Localization.FRegPaperLocalizedSquareNonmembership
import FRegularity.TestIdeals.FRegPaperTestCoefficients
import FRegularity.TestIdeals.FRegPaperTestIdealIdentities

/-!
# All parts of the main theorem at a single specified closed vertex

Here the local ring, its prime, the tight-closure ideal, the coefficients
and the elements are fixed before the assertions. Cohen–Macaulayness is
certified by a regular sequence of length equal to the dimension.  The
two localized cubic identifications are marked ring isomorphisms. The
displayed quotient module R/I tests purity for every exponent.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000

noncomputable section
namespace FRegularity

/-- Excellence of the actual ring, not just of an isomorphic affine stalk. -/
theorem interpolationClosedRing_excellent (p : ℕ) [Fact p.Prime] :
    WeakLocus.excellent (InterpolationClosedRing p) := by
  let R := InterpolationClosedRing p
  let : IsNoetherianRing R := isNoetherianRing_interpolationVertexRing p
  refine Excellence.GBridge.excellent_of_finite_frobenius_of_universalCatenary
    (finite_frobenius_interpolationVertexRing p) ?_
  obtain ⟨f,hf⟩ := interpolationClosedRing_essFiniteType p
  let := f.toAlgebra
  let : Algebra.EssFiniteType (ZMod p) R := hf
  intro S _ _ _
  exact (Excellence.universal_ranked (ZMod p) R S).catenary

namespace PaperMain

open PaperQuotientIso

private theorem localConsequences {R E : Type} [CommRing R] [CommRing E]
    [IsDomain R] [IsDomain E] {p : ℕ} [ExpChar R p] [ExpChar E p]
    {I : Ideal R} (f : R →+* E) {x : R}
    (hI : tightClosureIdealPaper (p := p) I = I)
    (h : tightClosureIdealPaper (p := p) (I.map f) = I.map f ⊔ Ideal.span {f x ^ 2})
    (hn : f x ^ 2 ∉ I.map f) :
    (I.map f < tightClosureIdealPaper (p := p) (I.map f)) ∧
    ¬ WeaklyFRegular p E ∧
    (tightClosureIdealPaper (p := p) I).map f < tightClosureIdealPaper (p := p) (I.map f) := by
  have hm : f x ^ 2 ∈ tightClosureIdealPaper (p := p) (I.map f) := by
    rw [h]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hs : I.map f < tightClosureIdealPaper (p := p) (I.map f) :=
    lt_of_le_not_ge (by rw [h]; exact le_sup_left) (fun hle ↦ hn (hle hm))
  exact ⟨hs, fun hw ↦ hn (hw _ _ hm), by rw [hI]; exact hs⟩

/-- The explicit quotient test for failure of purity, with the separate
failure of every linear functional at the same element. -/
def WitnessFailureAt (p : ℕ) (R : Type) [CommRing R] [ExpChar R p]
    (I : Ideal R) (δ : R) : Prop :=
  ∀ e : ℕ, ¬ Function.Injective ((frobeniusTestMap p e δ).lTensor (R ⧸ I)) ∧
    ∀ φ : FrobeniusSpace p e R →ₗ[R] R, φ (pushF p e δ) ≠ 1

private theorem linearFailure {R : Type} [CommRing R] {p : ℕ} [ExpChar R p]
    {t δ w : R} {I : Ideal R} (h : WitnessFailure p t δ w I) :
    WitnessFailureAt p R I δ := by
  intro e
  refine ⟨h.1 e, fun φ hφ ↦ h.1 e ?_⟩
  have hs : φ.comp (frobeniusTestMap p e δ) = LinearMap.id := by
    apply LinearMap.ext
    intro r
    change φ (pushF p e (r ^ (p^e) * δ)) = r
    rw [pushF_smul, map_smul, hφ, smul_eq_mul, mul_one]
  have hl : (φ.lTensor (R ⧸ I)).comp ((frobeniusTestMap p e δ).lTensor (R ⧸ I)) =
      LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hs, LinearMap.lTensor_id]
  have hi : Function.LeftInverse (φ.lTensor (R ⧸ I))
      ((frobeniusTestMap p e δ).lTensor (R ⧸ I)) := fun x ↦ LinearMap.congr_fun hl x
  exact hi.injective

/-- The closed marked algebra, with specified scalar action. -/
abbrev MarkedCubicAt (A R : Type) [CommRing A] [CommRing R] [Algebra A R]
    (I : Ideal R) (X : R) : Prop :=
  ∃ u : (Polynomial A ⧸ cubicIdeal A) ≃ₐ[A] (R ⧸ I),
    u (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk I X

/-- All positive-degree linear maps on the Frobenius twist. -/
abbrev LinearCartierAt (p : ℕ) (R : Type) [CommRing R] [ExpChar R p] (P : Ideal R) : Prop :=
  ∀ e : ℕ, 0 < e → ∀ φ : FrobeniusSpace p e R →ₗ[R] R,
    ∀ x ∈ P, φ (pushF p e x) ∈ P

/-- The ordinary map for the element one splits. -/
abbrev OrdinarySplitsAt (p : ℕ) (R : Type) [CommRing R] [ExpChar R p] (e : ℕ) : Prop :=
  ∃ φ : FrobeniusSpace p e R →ₗ[R] R,
    φ.comp (frobeniusTestMap p e (1 : R)) = LinearMap.id

private theorem linearCartier {p : ℕ} {R : Type} [CommRing R] [ExpChar R p] {P : Ideal R}
    (hP : PaperTests.Compatible p P) : LinearCartierAt p R P := by
  intro e he φ x hx
  let ψ : R →+ R := φ.toAddMonoidHom.comp (pushF p e)
  have hψ : IsFrobeniusInverseLinear p e ψ := by
    intro r y
    change φ (pushF p e (r ^ (p ^ e) * y)) = r • φ (pushF p e y)
    rw [pushF_smul, map_smul]
  exact hP e he ψ hψ x hx

private theorem ordinarySplits {p e : ℕ} {R : Type} [CommRing R] [ExpChar R p]
    {ψ : R →+ R} (hψ : IsFrobeniusInverseLinear p e ψ) (h1 : ψ 1 = 1) :
    OrdinarySplitsAt p R e := by
  let φ : FrobeniusSpace p e R →ₗ[R] R :=
    { toFun := fun x ↦ ψ x
      map_add' := fun _ _ ↦ map_add ψ _ _
      map_smul' := fun r x ↦ hψ r x }
  refine ⟨φ, LinearMap.ext fun r ↦ ?_⟩
  change ψ (r^(p^e) * 1) = r
  rw [hψ r 1, h1, smul_eq_mul, mul_one]

/-- The marked quotient and the three closure consequences at a specified
localization, stated once for both coefficient maps. -/
def LocalizedAt (p : ℕ) (K R E : Type) [CommRing K] [CommRing R] [CommRing E]
    [IsDomain R] [IsDomain E] [ExpChar R p] [ExpChar E p]
    (f : R →+* E) (I : Ideal R) (x : R) : Prop :=
  let J := I.map f
  (∃ u : (Polynomial K ⧸ cubicIdeal K) ≃+* (E ⧸ J),
     u (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk J (f x)) ∧
  tightClosureIdealPaper (p := p) J = J ⊔ Ideal.span {f x ^ 2} ∧
  J < tightClosureIdealPaper (p := p) J ∧ ¬ WeaklyFRegular p E ∧
  (tightClosureIdealPaper (p := p) I).map f < tightClosureIdealPaper (p := p) J

private theorem tight_fixed {p : ℕ} {R : Type} [CommRing R] [IsDomain R] [ExpChar R p]
    (hw : WeaklyFRegular p R) (I : Ideal R) : tightClosureIdealPaper (p := p) I = I :=
  Ideal.ext fun _ ↦ memTightClosure_iff_mem hw


private theorem localized_of_data {p : ℕ} {K R E : Type}
    [CommRing K] [CommRing R] [CommRing E] [IsDomain R] [IsDomain E]
    [ExpChar R p] [ExpChar E p] [Algebra R E] (I : Ideal R) (x : R)
    (hI : tightClosureIdealPaper (p := p) I = I)
    (hQ : let J := I.map (algebraMap R E)
          let y := Ideal.Quotient.mk J (algebraMap R E x)
          ∃ u : (Polynomial K ⧸ cubicIdeal K) ≃+* (E ⧸ J),
            u (Ideal.Quotient.mk _ Polynomial.X) = y)
    (h : let J := I.map (algebraMap R E)
         let y := algebraMap R E x
         tightClosureIdealPaper (p := p) J = J ⊔ Ideal.span {y ^ 2})
    (hn : let J := I.map (algebraMap R E)
          let y := algebraMap R E x
          y ^ 2 ∉ J) : LocalizedAt p K R E (algebraMap R E) I x :=
  ⟨hQ, h, localConsequences (p := p) (R := R) (E := E) (x := x) (I := I)
    (algebraMap R E) hI h hn⟩

variable (p : ℕ) [Fact p.Prime]
local notation "Rₚ" => InterpolationClosedRing p
local notation "Aₚ" => InterpolationCoefficientRing p
local notation "Kₚ" => InterpolationCoefficientFractionField p
local notation "tₚ" => interpolationCoefficientParameter p
local notation "τₚ" => interpolationVertexParameter tₚ
local notation "δₚ" => interpolationVertexWitness tₚ
local notation "Xₚ" => interpolationVertexLargeGenerator tₚ
local notation "Iₚ" => interpolationVertexFiberIdeal tₚ
local notation "Pₚ" => PaperSplinter.vertexPrime tₚ
local notation "Dₚ" => InterpolationParameterLocalization p
local notation "Sₚ" => PaperSplinter.GenericStalk p

private theorem vertexStructure :
    IsDomain Rₚ ∧ IsNoetherianRing Rₚ ∧ IsLocalRing Rₚ ∧ CharP Rₚ p ∧
    Function.Injective (algebraMap Aₚ Rₚ) ∧ algebraMap Aₚ Rₚ tₚ = τₚ ∧
    HasPrimeFieldPresentation p Rₚ ∧ WeakLocus.excellent Rₚ ∧
    RingHom.Finite (A := Rₚ) (B := Rₚ) (frobenius Rₚ p) := by
  have hA : Function.Injective (algebraMap Aₚ Rₚ) :=
    (show Function.LeftInverse (PaperTests.closedCoefficient p) (algebraMap Aₚ Rₚ) from
      PaperTests.closedCoefficient_on_coefficient p).injective
  exact ⟨inferInstance, isNoetherianRing_interpolationVertexRing p, inferInstance,
    (expChar_prime_iff Rₚ (Fact.out : p.Prime)).mp inferInstance, hA,
    IsScalarTower.algebraMap_apply Aₚ (interpolationAlgebra tₚ) Rₚ tₚ,
    interpolationClosedRing_essFiniteType p, interpolationClosedRing_excellent p,
    finite_frobenius_interpolationVertexRing p⟩

private theorem vertexDimension :
    ringKrullDim Rₚ = 4 ∧
    (∃ rs : List Rₚ, rs.length = 4 ∧ RingTheory.Sequence.IsRegular Rₚ rs) ∧
    Module.finrank (IsLocalRing.ResidueField Rₚ) (IsLocalRing.CotangentSpace Rₚ) = 7 := by
  obtain ⟨rs,h4,hr,hd⟩ := PaperCM.closed_parameter_certificate p
  exact ⟨hd, ⟨rs,h4,hr⟩, PaperEmbeddingDimension.closed_embeddingDimension p⟩

-- In these proof-only specializations, infer the dependent arguments from
-- the checked leaves. Their explicit result types are stated immediately below.
set_option linter.defProp false in
private def inferredFailure := linearFailure (interpolationClosedRing_failures p)

private theorem vertexFailure :
    WeaklyFRegular p Rₚ ∧ ¬ StronglyFRegular p Rₚ ∧ δₚ ≠ 0 ∧
    WitnessFailureAt p Rₚ Iₚ δₚ :=
  ⟨interpolationClosedRing_weaklyFRegular p, interpolationClosedRing_notStrong p,
    interpolationVertexWitness_ne_zero tₚ, inferredFailure p⟩

private theorem vertexPrime :
    (Pₚ).IsPrime ∧ Ideal.height (R := Rₚ) Pₚ = 3 ∧ τₚ ∉ Pₚ :=
  ⟨PaperSplinter.vertexPrime_prime tₚ,
    PaperSplinter.vertexPrime_height (interpolationCoefficientParameter_ne_zero p),
    PaperAudit.vertex_parameter_out (interpolationCoefficientParameter_ne_zero p)⟩

private theorem vertexCubic :
    MarkedCubicAt Aₚ Rₚ Iₚ Xₚ ∧ tightClosureIdealPaper (R := Rₚ) (p := p) Iₚ = Iₚ :=
  ⟨interpolation_closed_cubic_quotient p,
    tight_fixed (R := Rₚ) (p := p) (interpolationClosedRing_weaklyFRegular p) Iₚ⟩

set_option linter.defProp false in
private def inferredAway :=
  localized_of_data (p := p) _ _ (vertexCubic p).2 (interpolation_away_cubic_quotient p)
    (PaperEdge.interpolation_away_exact p) (PaperEdge.interpolation_away_square_nonmem p)

private theorem vertexAway :
    LocalizedAt p Kₚ Rₚ Dₚ (algebraMap Rₚ Dₚ) Iₚ Xₚ :=
  inferredAway p

set_option linter.defProp false in
private def inferredStalk :=
  localized_of_data (p := p) _ _ (vertexCubic p).2 (interpolation_stalk_cubic_quotient p)
    (PaperEdge.interpolation_stalk_exact p) (PaperEdge.interpolation_stalk_square_nonmem p)

private theorem vertexStalk :
    LocalizedAt p Kₚ Rₚ Sₚ (algebraMap Rₚ Sₚ) Iₚ Xₚ :=
  inferredStalk p

/-- The same explicitly specified local domain has all the properties
of the main theorem, simultaneously at each prime p. -/
theorem closed_vertex_main :
    (IsDomain Rₚ ∧ IsNoetherianRing Rₚ ∧ IsLocalRing Rₚ ∧ CharP Rₚ p ∧
      Function.Injective (algebraMap Aₚ Rₚ) ∧ algebraMap Aₚ Rₚ tₚ = τₚ ∧
      HasPrimeFieldPresentation p Rₚ ∧ WeakLocus.excellent Rₚ ∧
      RingHom.Finite (A := Rₚ) (B := Rₚ) (frobenius Rₚ p)) ∧
    (ringKrullDim Rₚ = 4 ∧
      (∃ rs : List Rₚ, rs.length = 4 ∧ RingTheory.Sequence.IsRegular Rₚ rs) ∧
      Module.finrank (IsLocalRing.ResidueField Rₚ) (IsLocalRing.CotangentSpace Rₚ) = 7) ∧
    (WeaklyFRegular p Rₚ ∧ ¬ StronglyFRegular p Rₚ ∧ δₚ ≠ 0 ∧
      WitnessFailureAt p Rₚ Iₚ δₚ) ∧
    ((Pₚ).IsPrime ∧ Ideal.height (R := Rₚ) Pₚ = 3 ∧ τₚ ∉ Pₚ) ∧
    (MarkedCubicAt Aₚ Rₚ Iₚ Xₚ ∧ tightClosureIdealPaper (R := Rₚ) (p := p) Iₚ = Iₚ) ∧
    LocalizedAt p Kₚ Rₚ Dₚ (algebraMap Rₚ Dₚ) Iₚ Xₚ ∧
    LocalizedAt p Kₚ Rₚ Sₚ (algebraMap Rₚ Sₚ) Iₚ Xₚ :=
  ⟨vertexStructure p, vertexDimension p, vertexFailure p, vertexPrime p, vertexCubic p,
    vertexAway p, vertexStalk p⟩

/-- The positive prime is stable under *every* linear Frobenius functional. -/
theorem closed_vertex_cartier : LinearCartierAt p Rₚ Pₚ := by
  apply linearCartier (R := Rₚ) (p := p)
  change PaperTests.Compatible (R := Rₚ) p (PaperAudit.vertexLineIdeal tₚ)
  rw [← PaperTests.closedRing_big_test_exact p]
  exact PaperTests.compatible_bigTestIntersection

/-- Ordinary Frobenius does split. The failure in the main theorem is
for the specified element δ, not for the element 1. -/
theorem closed_vertex_frobenius_splits (e : ℕ) : OrdinarySplitsAt p Rₚ e := by
  have hq : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨ψ,hψ,hs⟩ := PaperTests.interpolationClosedRing_exact_traceSections p e 0 hq
  have h1 : ψ 1 = 1 := by simpa using hs 0 hq
  exact ordinarySplits (R := Rₚ) (p := p) (e := e) (ψ := ψ) hψ h1

end PaperMain

#print axioms FRegularity.interpolationClosedRing_excellent
#print axioms FRegularity.PaperMain.closed_vertex_main
#print axioms FRegularity.PaperMain.closed_vertex_cartier
#print axioms FRegularity.PaperMain.closed_vertex_frobenius_splits

end FRegularity
