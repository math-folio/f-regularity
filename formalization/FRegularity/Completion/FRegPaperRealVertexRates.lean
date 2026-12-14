module

public import FRegularity.Completion.FRegPaperRealRates
public import FRegularity.Completion.FRegPaperPrecisionRate
public import FRegularity.Koszul.FRegPaperKernelRate

/-!
# Quantitative completed H⁰, vertex-denominator and kernel rates

The left hand sequence of the paper's theorem on local cohomology has
integer numerator and real denominator q·√q. Its lower limit is taken in
the extended reals. No upper bound or convergence hypothesis is necessary.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperPrecision

open Filter PaperCompletion

section Kernel
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
local notation "T" => Hat R

/-- The stabilization index in r is the one-based stage, not its
offset. The presentation and injectivity hypotheses are explicit. -/
@[expose] def KernelLimitTarget (p : ℕ) [ExpChar R p] (t : R) : Prop :=
  ∀ {U : Type u} [AddCommGroup U] [Module T U] [Module.Injective T U]
    {J : Ideal T} {x y z v : T}
    (_hJ : J ≠ ⊥) (_hr : (parameters x y z v 1).radical = IsLocalRing.maximalIdeal T)
    (_D : StagePresentation J (parameters x y z v) (x * y * z * v) U)
    {c : ℕ} (_hc : 0 < c) (_ht : (algebraMap R T t) ^ c ∈ parameters x y z v 1),
    letI := hat_expChar (R := R) p
    let r := fun e => stableOffset (R := T) p e J (parameters_step x y z v) + 1
    let L := liminf (fun e => (((r e : ℝ) / Real.sqrt ((p : ℝ)^e)) : EReal)) atTop
    ((Real.sqrt (2/27) / (4*(c : ℝ)) : ℝ) : EReal) ≤ L ∧
      (x = algebraMap R T t → ((Real.sqrt (2/27) : ℝ) : EReal) ≤ L)

theorem KernelTarget.liminf {p : ℕ} [ExpChar R p] [Fact p.Prime] {t : R}
    (h : KernelTarget p t) : KernelLimitTarget p t := by
  intro U _ _ _ J x y z v hJ hr D c hc ht
  let := hat_expChar (R := R) p
  exact liminf_kernel_constants (p := p)
    (f := fun e => stableOffset (R := T) p e J (parameters_step x y z v) + 1)
    (P := x = algebraMap R T t) hc (h hJ hr D ht)

/-- The completed local cohomology rate as a property of a given ideal.
Pull the expression through generic types before specializing to the vertex. -/
@[expose] def IndexLimitTarget (p : ℕ) [ExpChar R p] (I : Ideal R) : Prop :=
  ((Real.sqrt (2/27) : ℝ) : EReal) ≤ liminf
    (fun e => (((hatIndex (R := R) p e I : ℝ) /
        ((p : ℝ)^e * Real.sqrt ((p : ℝ)^e))) : EReal)) atTop

private theorem index_liminf {p : ℕ} [ExpChar R p] [Fact p.Prime] (I : Ideal R)
    (h : ∃ E : ℕ, ∀ e ≥ E, 2 * (p ^ e) ^ 3 ≤
      27 * (hatIndex (R := R) p e I + 4 * p ^ e) ^ 2) : IndexLimitTarget p I :=
  liminf_lc_of_cubic (p := p) (f := fun e => hatIndex (R := R) p e I) h

end Kernel

variable (p : ℕ) [Fact p.Prime]
local notation "R" => InterpolationClosedRing p
local notation "t" => interpolationCoefficientParameter p
attribute [local instance] isNoetherianRing_interpolationVertexRing

/-- Any sequence of exponents clearing the vertex witness eventually
satisfies the same lower limit as the completed H⁰ index. -/
theorem vertex_denominator_liminf (f : ℕ → ℕ)
    (hc : ∀ᶠ e in atTop,
      interpolationVertexParameter t ^ (f e) * interpolationVertexWitness t *
          (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) ∈
        frobeniusPower p e (interpolationVertexFiberIdeal t)) :
    ((Real.sqrt (2/27) : ℝ) : EReal) ≤ liminf
      (fun e => (((f e : ℝ) / ((p : ℝ)^e * Real.sqrt ((p : ℝ)^e))) : EReal)) atTop := by
  obtain ⟨E, hE⟩ := vertex_denominator_rate p
  apply liminf_lc_of_cubic (p := p) (f := f)
  apply eventually_atTop.mp
  filter_upwards [hc, eventually_ge_atTop E] with e he he'
  exact hE e he' (f e) he

/-- The theorem on the completed local cohomology index, with no
hypothesis besides primality of p. -/
theorem vertex_hatIndex_liminf :
    IndexLimitTarget («R» := R) p (interpolationVertexFiberIdeal t) :=
  @index_liminf R inferInstance (isNoetherianRing_interpolationVertexRing p)
    inferInstance p inferInstance inferInstance (interpolationVertexFiberIdeal t)
    (vertex_hatIndex_rate p)

/-- The precise quantitative conclusion for every injective stage
presentation at the completed vertex. -/
theorem vertex_kernel_liminf :
    KernelLimitTarget («R» := R) p (interpolationVertexParameter t) :=
  @KernelTarget.liminf R inferInstance (isNoetherianRing_interpolationVertexRing p)
    inferInstance p inferInstance inferInstance (interpolationVertexParameter t)
    (vertex_kernel_rate p)

end FRegularity.PaperPrecision

#print axioms FRegularity.PaperPrecision.vertex_denominator_liminf
#print axioms FRegularity.PaperPrecision.vertex_hatIndex_liminf
#print axioms FRegularity.PaperPrecision.vertex_kernel_liminf
