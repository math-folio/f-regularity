module

public import FRegularity.Completion.FRegPaperFrobeniusDomain
public import FRegularity.Completion.FRegPaperCompletedWeak
public import FRegularity.TestIdeals.FRegPaperSplinter

/-!
# Analytic irreducibility and weak F-regularity of the actual interpolation ring

The free-open criterion is applied *before* invoking any argument requiring
a local domain. In particular it is not assumed that completion preserves
weak F-regularity, normality, or irreducibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity

open IsLocalRing PaperSplinter
open scoped nonZeroDivisors
universe u v w

section GeneralCriterion

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {p : ℕ} [Fact p.Prime] [ExpChar R p] [ExpChar (LocalCompletion R) p]

/-- On the completed ring we get both a domain and a splinter. No input
about irreducibility, normality or regularity of the completion is needed. -/
theorem completion_domain_splinter_of_free_open {δ t : R} (hδ : δ ∈ R⁰)
    (ht : t ∈ maximalIdeal R) (hf : (frobenius R p).Finite)
    (T : Type w) [CommRing T] [Algebra R T] [IsLocalization.Away δ T] [ExpChar T p]
    (h : ∀ e : ℕ, Module.Free T (FrobeniusSpace p e T))
    (happ : ∀ ℓ n : ℕ, 0 < ℓ → 0 < n → ∃ e : ℕ,
      ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R)^n),
        IsFrobeniusInverseLinear p e φ ∧ φ (δ^ℓ) = 1) :
    IsDomain (LocalCompletion R) ∧ Splinter.{u,v} (LocalCompletion R) := by
  let S := LocalCompletion R
  let f := algebraMap R S
  have := faithfullyFlat_local_completion (R := R)
  have hδ' : f δ ∈ S⁰ := flat_map_regular hδ
  have ht' : f t ∈ maximalIdeal S :=
    AdicCompletion.maximalIdeal_eq_map.ge (Ideal.mem_map_of_mem f ht)
  have happ' : ∀ ℓ n : ℕ, 0 < ℓ → 0 < n → ∃ e : ℕ,
      ∃ φ : S →+ (S ⧸ (Ideal.span {f t} : Ideal S)^n),
        IsFrobeniusInverseLinear p e φ ∧ φ ((f δ)^ℓ) = 1 := by
    intro ℓ n hℓ hn
    obtain ⟨e,φ,hφ,h1⟩ := happ ℓ n hℓ hn
    obtain ⟨ψ,hψ,h2⟩ := hφ.exists_completion_mod_pow (maximalIdeal R) h1
    rw [map_pow] at h2
    exact ⟨e,ψ,hψ,h2⟩
  let U := Localization.Away (f δ)
  let : ExpChar U p := expChar_of_injective_algebraMap
    (IsLocalization.injective U (Submonoid.powers_le.mpr hδ')) p
  have hu (e : ℕ) : Module.Free U (FrobeniusSpace p e U) :=
    free_twist_away_completion (δ := δ) (maximalIdeal R) T U hf (h e)
  have hdom : IsDomain S :=
    isDomain_of_free_open_of_approximations hδ' ht' U hu happ'
  have hd : δ ≠ 0 := nonZeroDivisors.ne_zero hδ
  have hs := stronglyFRegular_completed_open hd hf T h U
  have hfs : (frobenius S p).Finite := finite_frobenius_LocalCompletion p hf
  exact ⟨hdom, splinter_of_approximations ht'
    (power_maps hfs (nonZeroDivisors.ne_zero hδ') hs) happ'⟩

end GeneralCriterion

set_option backward.isDefEq.respectTransparency false in
/-- Actual completion, in every prime characteristic. -/
theorem completedVertex_domain_splinter (p : ℕ) [Fact p.Prime] :
    IsDomain (InterpolationVertexCompletion p) ∧
      Splinter.{0,v} (InterpolationVertexCompletion p) := by
  let a := interpolationCoefficientParameter p
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  apply completion_domain_splinter_of_free_open (R := InterpolationClosedRing p)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (interpolationVertexWitness_ne_zero a))
    (interpolationVertexParameter_mem_maximalIdeal (interpolationCoefficientParameter_mem_maximalIdeal p))
    (finite_frobenius_interpolationVertexRing p) (InterpolationWitnessLocalization p)
    (free_twist_interpolationWitnessLocalization p)
  intro ℓ n hℓ _
  obtain ⟨E,hE⟩ := exists_interpolationVertex_approximations p (M := n) hℓ
  exact ⟨E,hE _ le_rfl⟩

/-- Analytic irreducibility deduced from the inverse-linear operators. -/
theorem isDomain_interpolationVertexCompletion_of_operators (p : ℕ) [Fact p.Prime] :
    IsDomain (InterpolationVertexCompletion p) :=
  (completedVertex_domain_splinter.{0} p).1

/-- Weak F-regularity of the completion, with only the primality hypothesis. -/
theorem completedVertex_weaklyFRegular (p : ℕ) [Fact p.Prime] :
    WeaklyFRegular p (InterpolationVertexCompletion p) := by
  let := isDomain_interpolationVertexCompletion_of_operators p
  exact weaklyFRegular_interpolationVertexCompletion p

/-- The completed example is an F-finite Noetherian local domain,
weakly but not strongly F-regular. -/
theorem completedVertex_counterexample (p : ℕ) [Fact p.Prime] :
    IsDomain (InterpolationVertexCompletion p) ∧
      IsNoetherianRing (InterpolationVertexCompletion p) ∧
      IsLocalRing (InterpolationVertexCompletion p) ∧
      (frobenius (InterpolationVertexCompletion p) p).Finite ∧
      WeaklyFRegular p (InterpolationVertexCompletion p) ∧
      ¬ StronglyFRegular p (InterpolationVertexCompletion p) := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  exact ⟨isDomain_interpolationVertexCompletion_of_operators p, inferInstance, inferInstance,
    finite_frobenius_interpolationVertexCompletion p, completedVertex_weaklyFRegular p,
    (completedVertex_failures p).2⟩

/-- Completeness for the maximal ideal of the target local ring. -/
theorem completedVertex_complete (p : ℕ) [Fact p.Prime] :
    letI : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
    IsAdicComplete (maximalIdeal (InterpolationVertexCompletion p))
      (InterpolationVertexCompletion p) := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  exact inferInstanceAs (IsAdicComplete (maximalIdeal (InterpolationVertexCompletion p))
    (InterpolationVertexCompletion p))

end FRegularity
