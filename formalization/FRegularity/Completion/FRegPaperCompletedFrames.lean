module

public import FRegularity.HilbertKunz.FRegPaperDualFrame
public import FRegularity.TestIdeals.FRegPaperSplinterNormal

/-!
# Four-dimensional Frobenius frames and normality of the completed vertex

The degree four here is counted on the explicit localized polynomial
chart. We do not assume a dimension theorem or a Hilbert--Kunz limit.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open MvPolynomial FormalSeries IsLocalRing
universe u v w

theorem frame_polynomial {σ : Type*} [Fintype σ] (p : ℕ) [Fact p.Prime] :
    Frame p 1 (p ^ Fintype.card σ) (1 : MvPolynomial σ (ZMod p)) := by
  classical
  let E : Fin (p ^ Fintype.card σ) ≃ (σ → Fin (p^1)) :=
    (Fintype.equivFinOfCardEq (show Fintype.card (σ → Fin (p^1)) = p ^ Fintype.card σ by simp)).symm
  let m := fun i => exponent (E i)
  have hm (i) (j : σ) : m i j < p^1 := by
    change exponent (E i) j < _
    rw [exponent_apply]
    exact (E i j).isLt
  have hi : Function.Injective m := by
    intro i j hij
    apply E.injective
    funext k
    apply Fin.ext
    exact (exponent_apply (E i) k).symm.trans
      ((DFunLike.congr_fun hij k).trans (exponent_apply (E j) k))
  refine ⟨fun i => monomial (m i) 1,fun i => polynomialFrobeniusProjection 1 (m i),
    fun i => isFrobeniusInverseLinear_polynomialFrobeniusProjection 1 _ (hm i),?_⟩
  intro i j
  rw [polynomialFrobeniusProjection_residue_monomial 1 _ _ (hm j) (hm i)]
  simp only [hi.eq_iff, eq_comm]

section PolynomialOpen

variable {A : Type u} [CommRing A] [IsDomain A]

omit [IsDomain A] in
theorem frame_polynomial_over_localization
    {p : ℕ} [Fact p.Prime] [Algebra (Polynomial (ZMod p)) A]
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A] :
    Frame p 1 (p ^ 4) (1 : InterpolationPolynomialRing A) := by
  let P := MvPolynomial (Fin 3) (Polynomial (ZMod p))
  let E : MvPolynomial (Fin 3 ⊕ PUnit.{1}) (ZMod p) ≃ₐ[ZMod p] P :=
    (MvPolynomial.sumAlgEquiv (ZMod p) (Fin 3) PUnit.{1}).trans
      (MvPolynomial.mapAlgEquiv _ (MvPolynomial.uniqueAlgEquiv (ZMod p) PUnit.{1}))
  have hP : Frame p 1 (p ^ 4) (1 : P) := by
    have h := (frame_polynomial (σ := Fin 3 ⊕ PUnit.{1}) p).ringEquiv E.toRingEquiv
    rw [map_one] at h
    simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_punit] using h
  let := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := Polynomial (ZMod p)) (S := A)
  exact hP.localization_one (M.map (MvPolynomial.C (σ := Fin 3)))

local notation "P" => InterpolationPolynomialRing A
local notation "B" => interpolationAlgebra

private theorem transfer_frame {p : ℕ} [ExpChar A p] {e a : ℕ} (t : A)
    {T : Type u} [CommRing T] [Algebra (B t) T] [ExpChar T p]
    [IsLocalization.Away (interpolationWitness t) T]
    {L : Type w} [CommRing L] [Algebra T L] [ExpChar L p]
    (W : Submonoid T) (hWL : IsLocalization W L)
    (hP : Frame p e a (1 : P)) : Frame p e a (1 : L) := by
  let := polynomialAlgebraOnInterpolationAway (L := T) t
  let := isLocalization_polynomialAway_interpolationAway (L := T) t
  have hT : Frame p e a (1 : T) :=
    hP.localization_one (Submonoid.powers (interpolationDelta : P))
  exact hT.localization_one W

set_option backward.isDefEq.respectTransparency false in
/-- The monomial presentation of the witness open set transfers the unit dual frame. -/
theorem frame_interpolation_open
    {p : ℕ} [ExpChar A p] {e a : ℕ} (t : A)
    {R : Type v} [CommRing R] [Algebra (B t) R]
    (N : Submonoid (B t)) [IsLocalization N R]
    {L : Type w} [CommRing L] [Algebra R L] [ExpChar L p]
    [IsLocalization.Away (algebraMap (B t) R (interpolationWitness t)) L]
    (hP : Frame p e a (1 : P)) : Frame p e a (1 : L) := by
  let δ := interpolationWitness t
  let D := Submonoid.powers δ
  let T := Localization D
  let := ((algebraMap R L).comp (algebraMap (B t) R)).toAlgebra
  let : IsScalarTower (B t) R L := IsScalarTower.of_algebraMap_eq' rfl
  let U := Submonoid.powers (algebraMap (B t) R δ)
  let W := IsLocalization.localizationLocalizationSubmodule N U
  let : IsLocalization W L := IsLocalization.localization_localization_isLocalization N U L
  have hDW : D ≤ W := by
    rintro _ ⟨n, rfl⟩
    apply IsLocalization.mem_localizationLocalizationSubmodule.mpr
    exact ⟨⟨(algebraMap (B t) R δ) ^ n, ⟨n, rfl⟩⟩, 1, by simp⟩
  let := IsLocalization.localizationAlgebraOfSubmonoidLe T L D W hDW
  let := IsLocalization.localization_isScalarTower_of_submonoid_le T L D W hDW
  let : ExpChar (B t) p := (B t).val.toRingHom.expChar Subtype.val_injective p
  let : ExpChar T p := expChar_of_injective_algebraMap
    (IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors
      (interpolationWitness_ne_zero t))) p
  let : IsLocalization.Away (interpolationWitness t) T := inferInstanceAs (IsLocalization D T)
  have hl := IsLocalization.isLocalization_of_submonoid_le T L D W hDW
  exact transfer_frame (T := T) (L := L) t _ hl hP

end PolynomialOpen

set_option backward.isDefEq.respectTransparency false in
theorem frame_interpolationWitnessLocalization (p : ℕ) [Fact p.Prime] :
    Frame p 1 (p ^ 4) (1 : InterpolationWitnessLocalization p) := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let L := InterpolationWitnessLocalization p
  let : IsLocalization.Away (algebraMap (interpolationAlgebra t) R (interpolationWitness t)) L :=
    inferInstanceAs (IsLocalization.Away (interpolationVertexWitness t) L)
  exact frame_interpolation_open (R := R) (L := L) t (interpolationVertex t).primeCompl
    (frame_polynomial_over_localization (interpolationCoefficientPrime p).primeCompl)

set_option backward.isDefEq.respectTransparency false in
theorem closedVertex_one_frame (p : ℕ) [Fact p.Prime] :
    ∃ d : InterpolationClosedRing p, d ≠ 0 ∧ Frame p 1 (p ^ 4) d := by
  let δ := interpolationVertexWitness (interpolationCoefficientParameter p)
  have hδ := powers_le_nonZeroDivisors_of_noZeroDivisors
    (interpolationVertexWitness_ne_zero (interpolationCoefficientParameter p))
  obtain ⟨d,hd⟩ := Frame.clear (Submonoid.powers δ)
    (IsLocalization.injective (InterpolationWitnessLocalization p) hδ)
    (finite_frobenius_interpolationVertexRing p) (frame_interpolationWitnessLocalization p)
  exact ⟨d,nonZeroDivisors.ne_zero (hδ d.property),hd⟩

private theorem completion_frames_of_one {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] {p : ℕ} [Fact p.Prime] [ExpChar R p]
    (h : ∃ d : R, d ≠ 0 ∧ Frame p 1 (p ^ 4) d) :
    ∃ d : LocalCompletion R, d ≠ 0 ∧
      ∀ e : ℕ, Frame p e ((p ^ e) ^ 4) d := by
  let := faithfullyFlat_local_completion (R := R)
  have hinj := FaithfulSMul.algebraMap_injective R (LocalCompletion R)
  obtain ⟨d,hd,hF⟩ := h
  refine ⟨algebraMap R (LocalCompletion R) (d^2),
    fun he => (pow_ne_zero 2 hd) (hinj (he.trans (map_zero _).symm)),fun e => ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact (hF.iterate (Fact.out : p.Prime).two_le e).completion
    (maximalIdeal R) (Ideal.fg_of_isNoetherianRing _)

/-- One fixed nonzero multiplier and q^4 dual pairs, for every q. -/
theorem completedVertex_frames (p : ℕ) [Fact p.Prime] :
    ∃ d : InterpolationVertexCompletion p, d ≠ 0 ∧
      ∀ e : ℕ, Frame p e ((p ^ e) ^ 4) d := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  exact completion_frames_of_one (closedVertex_one_frame p)

/-- Normality, via the finite-domain-extension splitting of the same completion. -/
theorem completedVertex_normal (p : ℕ) [Fact p.Prime] :
    IsIntegrallyClosed (InterpolationVertexCompletion p) := by
  let := isDomain_interpolationVertexCompletion_of_operators p
  exact PaperSplinter.normal (completedVertex_domain_splinter.{0} p).2

end FRegularity.PaperFree
