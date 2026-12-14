import FRegularity.Koszul.FRegPaperThetaMap
import FRegularity.Koszul.FRegPaperVertexCanonical

/-!
# The completed interpolation vertex, with the literal one-based maps

Only primality of the characteristic is assumed. A canonical ideal here
is any ideal isomorphic, including the action of T, to the relative dual
over the completed regular coefficient ring. The normalized numerator is
specified as the least positive stabilization index of the kernels of
the actual maps of submodule quotients, without naming any ambient ideals.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 180000

noncomputable section
namespace FRegularity.PaperDual
open PaperCompletion IsLocalRing Filter

universe u

section Linear

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {p : ℕ} [ExpChar R p] {t : R}
local notation "T" => Hat R

/-- Quantitative failure for the quotient maps, with one-based indices.
For every starting stage all sufficiently large e give a strict increase. -/
def LinearKoszulStatement (p : ℕ) [ExpChar R p] (t : R) (J : Ideal T) : Prop :=
  letI := hat_expChar (R := R) p
  ∀ x y z v : T, (parameters x y z v 1).radical = maximalIdeal T →
    let θ := fun e => thetaMap p e J x y z v
    (∀ r₀ : ℕ, ∀ hr₀ : 1 ≤ r₀, ∃ E : ℕ, 1 ≤ E ∧ ∀ e ≥ E,
       ∃ r : ℕ, ∃ hr : r₀ < r, LinearMap.ker (θ e r₀ hr₀) < LinearMap.ker (θ e r (hr₀.trans hr.le))) ∧
    ∃ r : ℕ → ℕ,
      (∀ e, IsLeast {i : ℕ | ∃ hi : 1 ≤ i, ∀ j (hij : i ≤ j),
        LinearMap.ker (θ e i hi) = LinearMap.ker (θ e j (hi.trans hij))} (r e)) ∧
      (let L := liminf (fun e => (((r e : ℝ) / Real.sqrt ((p : ℝ)^e)) : EReal)) atTop
       ∀ c : ℕ, 0 < c → (algebraMap R T t) ^ c ∈ parameters x y z v 1 →
         ((Real.sqrt (2/27) / (4*(c : ℝ)) : ℝ) : EReal) ≤ L ∧
           (x = algebraMap R T t → ((Real.sqrt (2/27) : ℝ) : EReal) ≤ L))

theorem linearKoszul_of_ambient {J : Ideal T} (h : KoszulStatement p t J) :
    LinearKoszulStatement p t J := by
  let := hat_expChar (R := R) p
  intro x y z v hr
  obtain ⟨hs, hl⟩ := h x y z v hr
  refine ⟨?_, fun e => stableOffset p e J (parameters_step x y z v) + 1,
    fun e => thetaMap_isLeast p e J x y z v, hl⟩
  intro r₀ hr₀
  obtain ⟨E,hE,he⟩ := hs r₀ hr₀
  refine ⟨E,hE,fun e he' => ?_⟩
  obtain ⟨r,hr,hk⟩ := he e he'
  exact ⟨r,hr,(thetaMap_ker_lt_iff p e J x y z v hr₀ (hr₀.trans hr.le)).mpr hk⟩

end Linear

section Relative

variable {P B : Type u} [CommRing P] [CommRing B] [Algebra P B]
  (rs : List P) {R : Type u} [CommRing R] [Algebra B R] [IsLocalRing R] [IsNoetherianRing R]
  {p : ℕ} [ExpChar R p] {t : R}
local notation "I" => Ideal.ofList rs
local notation "A" => AdicCompletion I P
local notation "T" => Hat R

/-- The coefficient embedding, its compatibility and the relative dual are
kept with the assertion about every representative of the canonical ideal. -/
def LinearCanonicalKernels (p : ℕ) [ExpChar R p] (t : R) (b : Module.Basis (Fin 7) P B) :
    Prop :=
  let f := (algebraMap R T).comp (algebraMap B R)
  ∃ F : A →+* T,
    (∀ a : P, F (algebraMap P A a) = f (algebraMap P B a)) ∧
    (((I).map (algebraMap P A)).map F).radical = maximalIdeal T ∧
    (letI := F.toAlgebra
     (∃ e : Module.Basis (Fin 7) A T, ∀ i, e i = f (b i)) ∧
       OrdinaryDuality A T ∧
       (∀ J : Ideal T, Nonempty (IdealDual A T J) → LinearKoszulStatement p t J))

theorem linearCanonical_of_ambient (b : Module.Basis (Fin 7) P B)
    (h : CanonicalKernels rs p t b) : LinearCanonicalKernels rs p t b := by
  obtain ⟨F,hF,hr,hb⟩ := h
  let := F.toAlgebra
  obtain ⟨e,hd,hk⟩ := hb
  exact ⟨F,hF,hr,e,hd,fun J hJ => linearKoszul_of_ambient (hk J hJ)⟩

end Relative

open PaperCM
open scoped FRegularity.PaperFreeBasis

variable (p : ℕ) [Fact p.Prime]
local notation "A₀" => InterpolationCoefficientRing p
local notation "t₀" => interpolationCoefficientParameter p
local notation "P₀" => MvPolynomial (Fin 3) A₀
local notation "rs₀" => polynomialParameters t₀
local notation "I₀" => Ideal.ofList rs₀
local notation "B₀" => interpolationAlgebra t₀
local notation "R₀" => InterpolationClosedRing p
local notation "A₁" => AdicCompletion I₀ P₀
local notation "τ₀" => interpolationVertexParameter t₀

/-- For the actual completed ring, every canonical ideal and every system of
four parameters have the one-based strict kernel and lower-limit properties. -/
theorem vertex_linear_canonical_kernels :
    (IsRegularLocalRing A₁ ∧ ringKrullDim A₁ = 4) ∧
      @LinearCanonicalKernels P₀ B₀ inferInstance inferInstance (PaperFreeBasis.qAction t₀) rs₀
        R₀ inferInstance OreLocalization.instAlgebra inferInstance
        (isNoetherianRing_interpolationVertexRing p) p inferInstance τ₀ (vertex_basis p) :=
  ⟨(vertex_canonical_kernels p).1,
    @linearCanonical_of_ambient P₀ B₀ inferInstance inferInstance (PaperFreeBasis.qAction t₀)
      rs₀ R₀ inferInstance OreLocalization.instAlgebra inferInstance
      (isNoetherianRing_interpolationVertexRing p) p inferInstance τ₀
      (vertex_basis p) (vertex_canonical_kernels p).2⟩

end FRegularity.PaperDual

#print axioms FRegularity.PaperDual.linearKoszul_of_ambient
#print axioms FRegularity.PaperDual.vertex_linear_canonical_kernels
