import FRegularity.Anticanonical.FRegPaperAntiClosedDual
import FRegularity.Anticanonical.FRegPaperAntiReflexive
import FRegularity.Anticanonical.FRegPaperAntiHorizontal
import FRegularity.TestIdeals.FRegPaperSplinterNormal

/-!
# Non-Noetherian anticanonical algebra at the horizontal vertex

The ideal J=(a,b,c) is the relative canonical dual over a regular
local parameter ring. Its inverse H=(a:J) is identified with Hom(J,R).
The coefficient algebra inside R[T] consists exactly of polynomials
whose n-th coefficients lie in the divisorial powers (H^n)**.
It is not Noetherian after localizing at a specified nonmaximal prime.
No positive (J^n)** or (H^n)** is principal. No comparison theorem
between F-regularity variants or assumption about symbolic rings is used.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
namespace FRegularity.PaperAnti
open PaperSplinter PaperCompletedParameters PaperCM IsLocalRing

section Generic
variable {R : Type*} [CommRing R] [IsDomain R]

theorem natural_dual (H : Ideal R) {b : R} (hb : b ∈ H) (hne : b ≠ 0) :
    ∃ e : Module.Dual R (↥H) ≃ₗ[R] complement b H,
      ∀ ψ, (e ψ).val = ψ ⟨b,hb⟩ := by
  let D : Ideal R → R → Prop := fun I a ↦
    ∀ ha : a ∈ I, ∃ u : Module.Dual R (↥I) ≃ₗ[R] complement a I,
      ∀ ψ, (u ψ).val = ψ ⟨a,ha⟩
  have h : D (H^1) (b^1) := fun _ ↦
    ⟨LinearEquiv.ofBijective (evalLevel H hb 1) (evalLevel_bijective H hb 1 hne), fun _ ↦ rfl⟩
  rw [pow_one H,pow_one b] at h
  exact h hb

theorem natural_double_dual (J : Ideal R) {a : R} (ha : a ∈ J) (hne : a ≠ 0) (n : ℕ) :
    ∃ e : Module.Dual R (Module.Dual R (↥(J^n))) ≃ₗ[R] reflexivePower J a n,
      ∀ ψ, (e ψ).val = ψ (Submodule.subtype (J^n)) := by
  let e := LinearEquiv.ofBijective (evalLevel J ha n) (evalLevel_bijective J ha n hne)
  have h : a^n ∈ level J a n := complement_contains _ _
  obtain ⟨u,hu⟩ := natural_dual (level J a n) h (pow_ne_zero n hne)
  refine ⟨e.symm.dualMap.trans u,fun ψ ↦ (hu _).trans ?_⟩
  change ψ (e.symm ⟨a^n,h⟩) = _
  have he : e (Submodule.subtype (J^n)) = ⟨a^n,h⟩ := rfl
  rw [← he,e.symm_apply_apply]

end Generic

theorem not_trivial_double_dual {R : Type*} [CommRing R] [IsDomain R] (J : Ideal R)
    {a : R} (ha : a ∈ J) (hne : a ≠ 0) {n : ℕ} (h : ¬ (reflexivePower J a n).IsPrincipal) :
    ¬ Nonempty (Module.Dual R (Module.Dual R (↥(J^n))) ≃ₗ[R] R) := by
  rintro ⟨f⟩
  obtain ⟨e⟩ := double_dual J ha hne n
  let g := f.symm.trans e
  apply h
  refine ⟨(g 1).val,?_⟩
  change reflexivePower J a n = Ideal.span {(g 1).val}
  apply le_antisymm
  · intro x hx
    obtain ⟨r,hr⟩ := g.surjective ⟨x,hx⟩
    refine Ideal.mem_span_singleton.mpr ⟨r,?_⟩
    have hh := congrArg Subtype.val ((map_smul g r (1 : R)).symm.trans
      ((congrArg g (mul_one r)).trans hr))
    exact (hh.symm.trans (mul_comm r _))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (g 1).property)

/-- The canonical ideal has no positive reflexive power trivial as a module. -/
def noTrivialPower {R : Type*} [CommRing R] (J : Ideal R) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Nonempty (Module.Dual R (Module.Dual R (↥(J^n))) ≃ₗ[R] R)

def noPrincipalPower {R : Type*} [CommRing R] (J : Ideal R) (a : R) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ (reflexivePower J a n).IsPrincipal

def negativeLevels {R : Type*} [CommRing R] (J : Ideal R) (a : R) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ (level J a n).IsPrincipal

def negativeSetup {R : Type*} [CommRing R] (J : Ideal R) (a : R) : Prop :=
  a ∈ J ∧ a ≠ 0 ∧ negativeLevels J a

def powerFailure {R : Type*} [CommRing R] (J : Ideal R) (a : R) : Prop :=
  noPrincipalPower J a ∧ noTrivialPower J

theorem noTrivialPower_of_nonprincipal {R : Type*} [CommRing R] [IsDomain R] {J : Ideal R} {a : R}
    (hs : negativeSetup J a) : powerFailure J a := by
  obtain ⟨ha,hne,h⟩ := hs
  exact ⟨fun _ hn ↦ nonprincipal_reflexive ha hne (h _ hn),
    fun _ hn ↦ not_trivial_double_dual J ha hne (nonprincipal_reflexive ha hne (h _ hn))⟩

theorem vertex_small_ne {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] (t : A) :
    (@algebraMap (interpolationAlgebra t) (InterpolationVertexRing t) _ _
       OreLocalization.instAlgebra) (fiberSmallGenerator t 0) ≠ 0 := by
  have hi : Function.Injective (@algebraMap (interpolationAlgebra t) (InterpolationVertexRing t) _ _
       OreLocalization.instAlgebra) := IsLocalization.injective (InterpolationVertexRing t)
    (Ideal.primeCompl_le_nonZeroDivisors (interpolationVertex t))
  intro h
  have he := hi (h.trans (map_zero _).symm)
  have hd : (interpolationDelta : InterpolationPolynomialRing A) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ MvPolynomial.X_ne_zero j
  exact mul_ne_zero (MvPolynomial.X_ne_zero 0) hd (congrArg Subtype.val he)

section Actual
variable (p : ℕ) [Fact p.Prime]
local notation "A₀" => InterpolationCoefficientRing p
local notation "t₀" => interpolationCoefficientParameter p
local notation "P₀" => MvPolynomial (Fin 3) A₀
local notation "I₀" => Ideal.ofList (polynomialParameters t₀)
local notation "R₀" => InterpolationClosedRing p
local notation "J₀" => closedJ p
local notation "a₀" => closedSmall p 0
local notation "H₀" => complement a₀ J₀
local notation "P₁" => vertexPrime t₀

local instance activeMaximal : (I₀).IsMaximal := parameter_maximal p

theorem closed_canonical :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra P₀ A) (_ : Algebra A R₀),
      IsLocalization (I₀).primeCompl A ∧ IsRegularLocalRing A ∧ ringKrullDim A = 4 ∧
      Nonempty (Module.Basis (Fin 7) A R₀) ∧ Nonempty (PaperDual.IdealDual A R₀ J₀) := by
  rw [closedJ_map]
  exact closed_relative_canonical p

theorem closedSmall_mem : a₀ ∈ J₀ :=
  Ideal.subset_span (Set.mem_range_self 0)

theorem closedSmall_ne : a₀ ≠ 0 := vertex_small_ne t₀

theorem closed_anti_ideal : Nonempty (Module.Dual R₀ (↥J₀) ≃ₗ[R₀] H₀) :=
  dual_complement (R := R₀) (b := a₀) J₀ (closedSmall_mem p) (closedSmall_ne p)

theorem closed_inverse_power (n : ℕ) : level J₀ a₀ n = reflexivePower H₀ a₀ n := by
  let : IsNoetherianRing R₀ := isNoetherianRing_interpolationVertexRing p
  let : IsIntegrallyClosed R₀ := normal (closed_splinter.{0} p)
  exact inverse_power (R := R₀) (a := a₀) J₀ (closedSmall_mem p) (closedSmall_ne p) n

theorem closed_inverse_ring_mem (f : Polynomial R₀) :
    f ∈ inverseRing J₀ a₀ ↔ ∀ n, f.coeff n ∈ reflexivePower H₀ a₀ n := by
  change (∀ n, f.coeff n ∈ level J₀ a₀ n) ↔ _
  exact forall_congr' fun n ↦ by rw [closed_inverse_power p n]

theorem closed_negative_levels : negativeLevels (R := R₀) J₀ a₀ :=
  fun _ hn ↦ closed_nonprincipal p hn

theorem closed_setup : negativeSetup (R := R₀) J₀ a₀ :=
  ⟨closedSmall_mem p,closedSmall_ne p,closed_negative_levels p⟩

theorem closed_nontrivial_powers : powerFailure (R := R₀) J₀ a₀ :=
  @noTrivialPower_of_nonprincipal R₀ inferInstance inferInstance J₀ a₀ (closed_setup p)

theorem closed_canonical_nonprincipal : noPrincipalPower (R := R₀) J₀ a₀ :=
  (closed_nontrivial_powers p).1

theorem closed_anticanonical_nonprincipal {n : ℕ} (hn : 0 < n) :
    ¬ (reflexivePower H₀ a₀ n).IsPrincipal := by
  rw [← closed_inverse_power p n]
  exact closed_nonprincipal p hn

/-- No positive reflexive power of the canonical ideal is isomorphic to the local ring. -/
theorem closed_not_QGorenstein : noTrivialPower (R := R₀) J₀ :=
  (closed_nontrivial_powers p).2

/-- The failure of Noetherianity occurs at the height-three horizontal vertex. -/
theorem closed_anti_puncture :
    (P₁).IsPrime ∧ Ideal.height (R := R₀) P₁ = 3 ∧ P₁ ≠ maximalIdeal R₀ ∧
    localInverseFailure (R := R₀) P₁ (closedSmall p) a₀ :=
  ⟨inferInstance,vertexPrime_height (interpolationCoefficientParameter_ne_zero p),
    horizontal_punctured p,local_inverse_nonNoetherian p⟩

end Actual
end FRegularity.PaperAnti
