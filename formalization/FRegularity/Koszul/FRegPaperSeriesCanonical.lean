import FRegularity.Koszul.FRegPaperVertexTheta
import FRegularity.Koszul.FRegPaperSeriesBase

/-!
# The Koszul assertion over the literal four-variable coefficient ring

Source: [§10, thm:koszul and cor:kernel-rate](../../../english/sec-completion.tex#L150).
We use the manuscript's concrete description of a canonical ideal:
an ideal isomorphic, as a T-module, to Hom_Q(T,Q) with Q the formal
power series ring. No claim about derived dualizing complexes is used.
-/

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperDual
open PaperCompletion IsLocalRing

universe u

section Transport

variable {Q A T : Type u} [CommRing Q] [CommRing A] [CommRing T]
  [Algebra Q T] [Algebra A T]
  (e : Q ≃+* A) (he : ∀ c : Q, algebraMap Q T c = algebraMap A T (e c))

private theorem inverse_compatibility (he : ∀ c : Q, algebraMap Q T c = algebraMap A T (e c))
    (a : A) : algebraMap A T a = algebraMap Q T (e.symm a) := by
  rw [he, e.apply_symm_apply]

private noncomputable def changeBase (he : ∀ c : Q, algebraMap Q T c = algebraMap A T (e c))
    (ψ : Module.Dual Q T) : Module.Dual A T where
  toFun x := e (ψ x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    change e (ψ (a • x)) = a * e (ψ x)
    rw [Algebra.smul_def, inverse_compatibility e he, ← Algebra.smul_def, map_smul,
      smul_eq_mul, map_mul, e.apply_symm_apply]

include he in
private theorem changeBase_bijective : Function.Bijective (changeBase e he) := by
  let g := changeBase e.symm (inverse_compatibility e he)
  have l : Function.LeftInverse g (changeBase e he) := by
    intro ψ
    ext x
    exact e.symm_apply_apply (ψ x)
  have r : Function.RightInverse g (changeBase e he) := by
    intro ψ
    ext x
    exact e.apply_symm_apply (ψ x)
  exact ⟨l.injective, r.surjective⟩

include he in
theorem changeBase_idealDual {J : Ideal T} (D : IdealDual A T J) :
    Nonempty (IdealDual Q T J) := by
  let m : Module.Dual Q T →ₗ[Q] J :=
    { toFun := fun ψ => D.equiv (changeBase e he ψ)
      map_add' := by
        intro ψ χ
        rw [← map_add]
        congr 1
        ext x
        exact map_add e (ψ x) (χ x)
      map_smul' := by
        intro c ψ
        have h : changeBase e he (c • ψ) = (e c) • changeBase e he ψ := by
          ext x
          exact map_mul e c (ψ x)
        rw [h, map_smul]
        apply Subtype.ext
        change e c • (D.equiv (changeBase e he ψ) : T) =
          c • (D.equiv (changeBase e he ψ) : T)
        rw [Algebra.smul_def, Algebra.smul_def, he] }
  have hm : Function.Bijective m := D.equiv.bijective.comp (changeBase_bijective e he)
  refine ⟨⟨LinearEquiv.ofBijective m hm, ?_⟩⟩
  intro b ψ
  have h : changeBase e he (ψ.comp (LinearMap.mulLeft Q b)) =
      (changeBase e he ψ).comp (LinearMap.mulLeft A b) := by
    ext x
    rfl
  change (D.equiv (changeBase e he (ψ.comp (LinearMap.mulLeft Q b))) : T) =
    b * (D.equiv (changeBase e he ψ) : T)
  rw [h, D.mult]

include he in
theorem changeBase_idealDual_iff (J : Ideal T) :
    Nonempty (IdealDual A T J) ↔ Nonempty (IdealDual Q T J) :=
  ⟨fun ⟨D⟩ => changeBase_idealDual e he D,
    fun ⟨D⟩ => changeBase_idealDual e.symm (inverse_compatibility e he) D⟩

end Transport

section Uniqueness

variable {Q T : Type u} [CommRing Q] [CommRing T] [IsLocalRing Q] [IsLocalRing T]
  [IsNoetherianRing T]

/-- A ring map to a Noetherian local target is unique if fixed on a
set of residue representatives and on specified local generators.
No continuity assumption on a competing homomorphism is needed. -/
theorem parameter_hom_ext (f g : Q →+* T) (S : Set Q)
    (hS : Ideal.span S = maximalIdeal Q)
    (hm : (maximalIdeal Q).map f ≤ maximalIdeal T)
    (hs : ∀ x ∈ S, f x = g x)
    (hc : ∀ x : Q, ∃ c : Q, x - c ∈ maximalIdeal Q ∧ f c = g c) : f = g := by
  have hcng : ∀ n : ℕ, ∀ x : Q, f x - g x ∈ maximalIdeal T ^ n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      have step : ∀ z ∈ Ideal.span S, ∀ u : Q,
          f (u * z) - g (u * z) ∈ maximalIdeal T ^ (n+1) := by
        intro z hz u
        induction hz using Submodule.span_induction generalizing u with
        | mem y hy =>
          rw [map_mul, map_mul, ← hs y hy, ← sub_mul, pow_succ]
          exact Ideal.mul_mem_mul (ih u) (hm (Ideal.mem_map_of_mem f
            (hS.le (Ideal.subset_span hy))))
        | zero => simp
        | add a b _ _ ha hb =>
          rw [mul_add, map_add, map_add, add_sub_add_comm]
          exact Ideal.add_mem _ (ha u) (hb u)
        | smul a b _ hb =>
          rw [smul_eq_mul, ← mul_assoc]
          exact hb (u * a)
      intro x
      obtain ⟨c,hc',he⟩ := hc x
      have h := step (x - c) (hS.ge hc') 1
      rwa [one_mul, map_sub, map_sub, he, sub_sub_sub_cancel_right] at h
  apply RingHom.ext
  intro x
  have h : f x - g x ∈ ⨅ n : ℕ, maximalIdeal T ^ n :=
    Ideal.mem_iInf.mpr fun n => hcng n x
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsMaximal.ne_top (inferInstance : (maximalIdeal T).IsMaximal))] at h
  exact sub_eq_zero.mp (Ideal.mem_bot.mp h)

end Uniqueness

section Coordinates

variable {P B : Type} [CommRing P] [CommRing B] [Algebra P B]
  {R : Type} [CommRing R] [Algebra B R] [IsLocalRing R] [IsNoetherianRing R]
  (p : ℕ) [Fact p.Prime]
local notation "T" => Hat R
local notation "Q" => MvPowerSeries (Fin 4) (ZMod p)
local notation "X" => MvPowerSeries.X (R := ZMod p) (σ := Fin 4)
local notation "C" => MvPowerSeries.C (R := ZMod p) (σ := Fin 4)

/-- Coordinate conditions on a ring map out of the literal power series
ring: generators in order t, X, Y, Z, and the prime-field coefficients. -/
def SeriesCoordinates (u : P) (V : Fin 3 → P)
    (c : ZMod p → P) (G : Q →+* T) : Prop :=
  let f := (algebraMap R T).comp (algebraMap B R)
  G (X 0) = f (algebraMap P B u) ∧
  (∀ i : Fin 3, G (X i.succ) = f (algebraMap P B (V i))) ∧
  (∀ a : ZMod p, G (C a) = f (algebraMap P B (c a)))

/-- The relative-dual model over the literal power series ring, with
the one-based quotient maps and both asymptotic estimates. -/
def SeriesCanonicalKernels [ExpChar R p] (t : R)
    (u : P) (V : Fin 3 → P) (c : ZMod p → P) (b : Module.Basis (Fin 7) P B) : Prop :=
  let f := (algebraMap R T).comp (algebraMap B R)
  (IsRegularLocalRing Q ∧ ringKrullDim Q = 4) ∧
  ∃ G : Q →+* T,
    SeriesCoordinates (B := B) p u V c G ∧
    (∀ H : Q →+* T, SeriesCoordinates (B := B) p u V c H → G = H) ∧
    ((Ideal.ofList [X 0, X 1, X 2, X 3]).map G).radical = maximalIdeal T ∧
    (letI := G.toAlgebra
     (∃ e : Module.Basis (Fin 7) Q T, ∀ i, e i = f (b i)) ∧
     OrdinaryDuality Q T ∧
     (∀ J : Ideal T, Nonempty (IdealDual Q T J) → LinearKoszulStatement p t J))

local notation "D" => Ideal.ofList [X 0, X 1, X 2, X 3]
variable {u : P} {V : Fin 3 → P} {c : ZMod p → P}

private theorem coordinates_unique [IsRegularLocalRing Q]
    (hD : D = maximalIdeal Q) {G H : Q →+* T}
    (hr : ((D).map G).radical = maximalIdeal T)
    (hG : SeriesCoordinates (B := B) p u V c G)
    (hH : SeriesCoordinates (B := B) p u V c H) : G = H := by
  apply parameter_hom_ext G H _ hD
  · rw [← hD, ← hr]
    exact Ideal.le_radical
  · intro x hx
    change x ∈ [X 0, X 1, X 2, X 3] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hG.1.trans hH.1.symm
    · exact (hG.2.1 0).trans (hH.2.1 0).symm
    · exact (hG.2.1 1).trans (hH.2.1 1).symm
    · exact (hG.2.1 2).trans (hH.2.1 2).symm
  · intro x
    let a := MvPowerSeries.constantCoeff x
    refine ⟨C a, ?_, (hG.2.2 a).trans (hH.2.2 a).symm⟩
    by_contra hn
    have hu := (notMem_maximalIdeal.mp hn).map MvPowerSeries.constantCoeff
    rw [map_sub, MvPowerSeries.constantCoeff_C, show MvPowerSeries.constantCoeff x = a from rfl,
      sub_self] at hu
    exact not_isUnit_zero hu

local notation "I" => Ideal.ofList [u, V 0, V 1, V 2]
local notation "A" => AdicCompletion I P

private theorem coordinates_maximal [IsNoetherianRing P] [IsRegularLocalRing A]
    [IsRegularLocalRing Q] (hm : (I).IsMaximal) (e : Q ≃+* A)
    (ht : e (X 0) = algebraMap P A u)
    (hx : ∀ i : Fin 3, e (X i.succ) = algebraMap P A (V i)) :
    (D).map (e : Q →+* A) = (I).map (algebraMap P A) ∧ D = maximalIdeal Q := by
  have h : (D).map (e : Q →+* A) = (I).map (algebraMap P A) := by
    rw [Ideal.map_ofList, Ideal.map_ofList]
    simp only [List.map_cons, List.map_nil, RingEquiv.coe_toRingHom]
    rw [ht, show e (X 1) = _ from hx 0, show e (X 2) = _ from hx 1,
      show e (X 3) = _ from hx 2]
  refine ⟨h, ?_⟩
  apply e.idealComapOrderIso.symm.injective
  rw [RingEquiv.idealComapOrderIso_symm_apply, RingEquiv.idealComapOrderIso_symm_apply,
    map_ringEquiv_maximalIdeal, PaperCompletedParameters.maximalIdeal_eq I]
  exact h

variable [ExpChar R p] {t : R}

theorem seriesCanonical_of_coordinates [IsNoetherianRing P] (hm : (I).IsMaximal)
    (b : Module.Basis (Fin 7) P B)
    (h : (IsRegularLocalRing A ∧ ringKrullDim A = 4) ∧
      LinearCanonicalKernels [u, V 0, V 1, V 2] p t b)
    (he : ∃ e : Q ≃+* A, e (X 0) = algebraMap P A u ∧
      (∀ i : Fin 3, e (X i.succ) = algebraMap P A (V i)) ∧
      (∀ a : ZMod p, e (C a) = algebraMap P A (c a))) :
    SeriesCanonicalKernels p t u V c b := by
  obtain ⟨⟨ha,h4⟩, F,hF,hr,hb⟩ := h
  obtain ⟨e,ht,hx,hc⟩ := he
  have hQ : IsRegularLocalRing Q := IsRegularLocalRing.of_ringEquiv e.symm
  obtain ⟨hm',hd⟩ := coordinates_maximal p hm e ht hx
  let G := F.comp (e : Q →+* A)
  have hg : SeriesCoordinates (B := B) p u V c G := by
    refine ⟨?_, fun i => ?_, fun a => ?_⟩
    · exact (congrArg F ht).trans (hF u)
    · exact (congrArg F (hx i)).trans (hF (V i))
    · exact (congrArg F (hc a)).trans (hF (c a))
  have hg' : ((D).map G).radical = maximalIdeal T := by
    rw [show G = F.comp (e : Q →+* A) from rfl, ← Ideal.map_map, hm', hr]
  have h4' : ringKrullDim Q = 4 := (ringKrullDim_eq_of_ringEquiv e).trans h4
  refine ⟨⟨hQ, h4'⟩, G, hg, fun H => coordinates_unique p hd hg' hg, hg', ?_⟩
  let := F.toAlgebra
  let := G.toAlgebra
  obtain ⟨⟨b',hb'⟩,hu,hk⟩ := hb
  have hact : ∀ a : Q, algebraMap Q T a = algebraMap A T (e a) := fun _ => rfl
  have hs : ∀ a : A, ∀ x : T, e.symm a • x = a • x := by
    intro a x
    rw [Algebra.smul_def, Algebra.smul_def, hact, e.apply_symm_apply]
  have hD := changeBase_idealDual_iff e hact
  refine ⟨⟨b'.mapCoeffs e.symm hs, fun i => (b'.mapCoeffs_apply e.symm hs i).trans (hb' i)⟩,
    ⟨?_, fun J hJ => hu.2 J ((hD J).mpr hJ)⟩, fun J hJ => hk J ((hD J).mpr hJ)⟩
  obtain ⟨J,hJ,hJ'⟩ := hu.1
  exact ⟨J,hJ,(hD J).mp hJ'⟩

end Coordinates

section Vertex

open MvPolynomial
open scoped FRegularity.PaperFreeBasis

variable (p : ℕ) [Fact p.Prime]
local notation "A₀" => InterpolationCoefficientRing p
local notation "t₀" => interpolationCoefficientParameter p
local notation "P₀" => MvPolynomial (Fin 3) A₀
local notation "B₀" => interpolationAlgebra t₀
local notation "R₀" => InterpolationClosedRing p
local notation "τ₀" => interpolationVertexParameter t₀

/-- The literal §10 canonical-ideal assertions at the actual completed
vertex, with unique map from the four-variable formal power series ring,
the indicated seven basis vectors, and quantification over *all*
representatives of the T-linear relative dual. -/
theorem vertex_series_kernels :
    @SeriesCanonicalKernels P₀ B₀ inferInstance inferInstance (PaperFreeBasis.qAction t₀)
      R₀ inferInstance OreLocalization.instAlgebra inferInstance
      (isNoetherianRing_interpolationVertexRing p) p inferInstance inferInstance τ₀
      (C t₀) X (prime_parameter_constants p) (vertex_basis p) :=
  @seriesCanonical_of_coordinates P₀ B₀ inferInstance inferInstance (PaperFreeBasis.qAction t₀)
    R₀ inferInstance OreLocalization.instAlgebra inferInstance
    (isNoetherianRing_interpolationVertexRing p) p inferInstance
    (C t₀) X (prime_parameter_constants p) inferInstance τ₀ inferInstance
    (PaperCompletedParameters.parameter_maximal p) (vertex_basis p)
    (vertex_linear_canonical_kernels p) (PaperSeriesBase.parameter_series p)

end Vertex

end FRegularity.PaperDual
