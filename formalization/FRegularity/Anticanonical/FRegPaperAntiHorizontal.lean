module

public import FRegularity.Anticanonical.FRegPaperAntiObstruction
public import FRegularity.Anticanonical.FRegPaperAntiLocalization
public import FRegularity.Affine.FRegPaperAffineDimension

/-!
# The explicit inverse algebra on the punctured spectrum

For R at the closed vertex, J the image of (a,b,c), P the horizontal
vertex, the algebra of inverse levels fails to be Noetherian at P.
No positive inverse level is principal at P or in R. The module
identification with the relative canonical dual is recorded separately.
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 10500
set_option backward.isDefEq.respectTransparency false

namespace FRegularity.PaperAnti
open PaperSplinter WeakLocus IsLocalRing

section Localization
variable {K : Type} [Field K]
local notation "B[" t "]" => interpolationAlgebra t
local notation "J[" t "]" => Ideal.span (Set.range (fiberSmallGenerator t))
local notation "a[" t "]" => fiberSmallGenerator t 0

theorem mapped_nonNoetherian {t : K} (ht : t ≠ 0)
    (hc : ∀ n : ℕ, 0 < n → ((-t)^n)^3 ≠ 1)
    (M : Submonoid (B[t])) (E : Type*) [CommRing E] [Algebra (B[t]) E]
    [IsLocalization M E] (ho : ∀ s ∈ M, s.val.coeff 0 ≠ 0) :
    ¬ IsNoetherianRing (inverseRing ((J[t]).map (algebraMap (B[t]) E))
      (algebraMap (B[t]) E (a[t]))) ∧
    ∀ n : ℕ, 0 < n → ¬ (level ((J[t]).map (algebraMap (B[t]) E))
      (algebraMap (B[t]) E (a[t])) n).IsPrincipal := by
  have hM : M ≤ (line t).asIdeal.primeCompl :=
    fun _ hs h ↦ ho _ hs h
  have hi : Function.Injective (algebraMap (B[t]) E) :=
    IsLocalization.injective E (hM.trans (Ideal.primeCompl_le_nonZeroDivisors _))
  constructor
  · obtain ⟨A,hA⟩ := inverseMap_localization M E (fiberSmallGenerator t) (a[t]) hi
    choose w hw hdeg hedge using witness ht
    refine localized_obstruction M (inverseRing ((J[t]).map (algebraMap (B[t]) E))
      (algebraMap (B[t]) E (a[t]))) w hw (edgeProbe t) ?_ ?_
    · exact fun m _ hs ↦ edgeProbe_survives (hdeg m) (hedge m) (hM hs)
    · exact fun _ i hi' _ hx ↦ edgeProbe_vanishes hi' (hc _ (Nat.sub_pos_of_lt hi')) (hdeg i) hx
  · intro n hn
    rw [← localize_level M E]
    exact level_nonprincipal ht M E ho hn

end Localization

section Transfer
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
    (M : Submonoid R) [IsLocalization M E] (g : Fin 3 → R) (a : R)
local notation "J" => Ideal.span (Set.range g)
local notation "φ" => algebraMap R E
include M

theorem descended_nonprincipal {n : ℕ}
    (h : ¬ (level (Ideal.map φ J) (φ a) n).IsPrincipal) :
    ¬ (level J a n).IsPrincipal := by
  intro hp
  apply h
  rw [← localize_level M E,← Ideal.span_singleton_generator (level J a n),
    Ideal.map_span,Set.image_singleton]
  infer_instance

theorem localization_nonNoetherian (hi : Function.Injective φ)
    (h : ¬ IsNoetherianRing (inverseRing (Ideal.map φ J) (φ a))) :
    ¬ IsNoetherianRing (Localization (M.map (algebraMap R (inverseRing J a)))) := by
  obtain ⟨A,hA⟩ := inverseMap_localization M E g a hi
  let V := inverseRing (Ideal.map φ J) (φ a)
  let N := M.map (algebraMap R (inverseRing J a))
  intro hn
  apply h
  exact @isNoetherianRing_of_ringEquiv (Localization N) _ V _
    (IsLocalization.algEquiv N (Localization N) V).toRingEquiv hn

/-- A base-ring localization at a prime, on every graded level simultaneously. -/
def localInverseFailure (P : Ideal R) [P.IsPrime] (v : Fin 3 → R) (b : R) : Prop :=
  ¬ IsNoetherianRing (Localization (P.primeCompl.map
    (algebraMap R (inverseRing (Ideal.span (Set.range v)) b))))

omit M [IsLocalization M E] in
theorem prime_nonNoetherian [IsDomain R] (P : Ideal R) [P.IsPrime] [IsLocalization P.primeCompl E]
    (h : ¬ IsNoetherianRing (inverseRing (Ideal.map φ J) (φ a))) :
    localInverseFailure P g a :=
  localization_nonNoetherian (E := E) P.primeCompl g a
    (IsLocalization.injective E (Ideal.primeCompl_le_nonZeroDivisors P)) h

end Transfer

section Actual
variable (p : ℕ) [Fact p.Prime]
local notation "Aₚ" => InterpolationCoefficientRing p
local notation "Kₚ" => InterpolationCoefficientFractionField p
local notation "tₚ" => interpolationCoefficientParameter p
local notation "τₚ" => interpolationGenericParameter p
local notation "Bₚ" => interpolationAlgebra tₚ
local notation "Cₚ" => interpolationAlgebra τₚ
local notation "Rₚ" => InterpolationClosedRing p
local notation "Pₚ" => vertexPrime tₚ
local notation "Vₚ" => GenericStalk p

noncomputable def closedSmall : Fin 3 → Rₚ :=
  algebraMap Bₚ Rₚ ∘ fiberSmallGenerator tₚ

noncomputable def closedJ : Ideal Rₚ := Ideal.span (Set.range (closedSmall p))

theorem closedJ_map : closedJ p =
    (Ideal.span (Set.range (fiberSmallGenerator tₚ))).map (algebraMap Bₚ Rₚ) := by
  rw [closedJ,closedSmall,Ideal.map_span,Set.range_comp]

theorem horizontal_punctured : Pₚ ≠ maximalIdeal Rₚ := by
  intro he
  have h : (Ideal.height (R := Rₚ) Pₚ : WithBot ENat) = ringKrullDim Rₚ := by
    rw [he,maximalIdeal_height_eq_ringKrullDim]
  rw [vertexPrime_height (interpolationCoefficientParameter_ne_zero p),closed_dimension p] at h
  norm_num at h

theorem horizontal_obstruction :
    ¬ IsNoetherianRing (inverseRing ((closedJ p).map (algebraMap Rₚ Vₚ))
      (algebraMap Rₚ Vₚ (closedSmall p 0))) ∧
    ∀ n : ℕ, 0 < n → ¬ (level ((closedJ p).map (algebraMap Rₚ Vₚ))
      (algebraMap Rₚ Vₚ (closedSmall p 0)) n).IsPrincipal := by
  obtain ⟨A,M,hM,ho,hcompat⟩ := stalk_localization p
  have hg : algebraMap Cₚ Vₚ ∘ fiberSmallGenerator τₚ = algebraMap Rₚ Vₚ ∘ closedSmall p := by
    funext i
    simp only [Function.comp_apply,closedSmall]
    rw [← hcompat,interpolationBaseChange_small]
    rfl
  have hj : (Ideal.span (Set.range (fiberSmallGenerator τₚ))).map (algebraMap Cₚ Vₚ) =
      (closedJ p).map (algebraMap Rₚ Vₚ) := by
    rw [closedJ,Ideal.map_span,Ideal.map_span,← Set.range_comp,← Set.range_comp,hg]
  have he : algebraMap Cₚ Vₚ (fiberSmallGenerator τₚ 0) =
      algebraMap Rₚ Vₚ (closedSmall p 0) := congrFun hg 0
  have h := mapped_nonNoetherian (interpolationGenericParameter_ne_zero p)
    (fun _ hn ↦ parameter_twist_ne p hn) M Vₚ ho
  rw [hj,he] at h
  exact h

theorem closed_nonprincipal {n : ℕ} (hn : 0 < n) :
    ¬ (level (closedJ p) (closedSmall p 0) n).IsPrincipal := by
  exact descended_nonprincipal (R := Rₚ) (E := Vₚ) (n := n) (Pₚ).primeCompl (closedSmall p) (closedSmall p 0)
    ((horizontal_obstruction p).2 n hn)

theorem local_inverse_nonNoetherian :
    localInverseFailure (R := Rₚ) Pₚ (closedSmall p) (closedSmall p 0) := by
  exact @prime_nonNoetherian Rₚ Vₚ inferInstance inferInstance OreLocalization.instAlgebra
    (closedSmall p) (closedSmall p 0) inferInstance Pₚ inferInstance
    (Localization.isLocalization (M := (Pₚ).primeCompl)) (horizontal_obstruction p).1

end Actual
end FRegularity.PaperAnti
