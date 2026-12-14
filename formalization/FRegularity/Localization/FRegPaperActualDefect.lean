module

public import FRegularity.Sheaves.FRegPaperEpsteinPrincipal
public import FRegularity.Localization.FRegPaperCubicDefect
import all FRegularity.Localization.FRegPaperClosure

/-!
# The actual one-dimensional section defect over D(t)

We realize the quotient of the two ideals as the image under the quotient
map by the smaller one. The K-action is the unique extension of the given
A-action. The marked isomorphism and the linear equivalence below therefore
use the same coefficients and the same distinguished generator.
-/

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 60000

namespace FRegularity.PaperEpstein
open FRegularity.PaperEdge FRegularity.PaperQuotientIso

/-- In the marked K-cubic, the tight closure modulo the input ideal
is precisely the one-dimensional line with generator the marked square. -/
@[expose] def MarkedDefectLine (p : ℕ) (K : Type) [Field K]
    {E : Type} [CommRing E] [IsDomain E] [ExpChar E p] [Algebra K E]
    (I : Ideal E) (x : E) : Prop :=
  let q := Ideal.Quotient.mk I
  let D := (tightClosureIdealPaper (p := p) I).map q
  (∃ e : (Polynomial K ⧸ cubicIdeal K) ≃ₐ[K] (E ⧸ I),
    e (Ideal.Quotient.mk _ Polynomial.X) = q x) ∧
  (q x)^2 ≠ 0 ∧
  (∃ L : K ≃ₗ[K] ↥D, ∀ a : K, (L a).val = algebraMap K _ a * (q x)^2)

theorem markedDefectLine_of_data {p : ℕ} {K E : Type} [Field K]
    [CommRing E] [IsDomain E] [ExpChar E p] [Algebra K E]
    (I : Ideal E) (x : E)
    (hex : tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x^2})
    (hn : x^2 ∉ I)
    (hc : (Ideal.Quotient.mk I x)^3 = 0)
    (hsp : ∀ z : E ⧸ I, ∃ a b c : K, z = algebraMap K _ a +
      algebraMap K _ b*Ideal.Quotient.mk I x + algebraMap K _ c*(Ideal.Quotient.mk I x)^2) :
    MarkedDefectLine p K I x := by
  let z := Ideal.Quotient.mk I x
  let D := (tightClosureIdealPaper (p := p) I).map (Ideal.Quotient.mk I)
  have hn' : z^2 ≠ 0 := by
    intro h
    apply hn
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_pow] using h
  have hu (a b c : K) (h : algebraMap K (E ⧸ I) a + algebraMap K (E ⧸ I) b * z +
      algebraMap K (E ⧸ I) c * z^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
    cubic_three_terms_unique z hc (cubic_scalar_faithful_of_field hn') h
  refine ⟨⟨_, cubic_quotient_equiv_X z hc hu hsp⟩, hn', ?_⟩
  have hm : z^2 ∈ D := by
    simpa only [map_one, one_mul] using cubic_tight_defect_all_scalars I x hex (1 : K)
  let L : K →ₗ[K] ↥D := LinearMap.toSpanSingleton K ↥D ⟨z^2, hm⟩
  have hv (a : K) : (L a).val = algebraMap K (E ⧸ I) a * z^2 := by
    change a • (z^2) = _
    exact Algebra.smul_def _ _
  have hL : Function.Bijective L := by
    constructor
    · intro a b h
      have hU := cubic_tight_defect_unique_scalar I x hex hc hn' hsp (L a).val (L a).property
      exact hU.unique (hv a) ((congrArg Subtype.val h).trans (hv b))
    · intro w
      obtain ⟨a,ha,_⟩ := cubic_tight_defect_unique_scalar I x hex hc hn' hsp w.val w.property
      exact ⟨a,Subtype.ext ((hv a).trans ha.symm)⟩
  exact ⟨LinearEquiv.ofBijective L hL,hv⟩

private theorem sections_fixed {p : ℕ} {R : Type} [CommRing R] [IsDomain R] [ExpChar R p]
    (hw : WeaklyFRegular p R) (I : Ideal R) : tightClosureIdealPaper (p := p) I = I :=
  Ideal.ext fun _ ↦ memTightClosure_iff_mem hw

set_option backward.isDefEq.respectTransparency false in
/-- The two section ideals over the actual principal open have a defect
K · X². In particular the K-structure is not chosen by arbitrary transport
through an unmarked equivalence of abstract rings. -/
theorem interpolation_away_defect_line (p : ℕ) [Fact p.Prime] :
    let A := InterpolationCoefficientRing p
    let K := InterpolationCoefficientFractionField p
    let R := InterpolationClosedRing p
    let E := InterpolationParameterLocalization p
    let t := interpolationCoefficientParameter p
    let I := interpolationVertexFiberIdeal t
    let g := algebraMap R E
    (tightClosureIdealPaper (p := p) I).map g = I.map g ∧
    ∃ d : K →+* E,
      d.comp (algebraMap A K) = g.comp (algebraMap A R) ∧
      (∀ h : K →+* E, h.comp (algebraMap A K) = g.comp (algebraMap A R) → h = d) ∧
      (letI : Algebra K E := d.toAlgebra
       MarkedDefectLine p K (I.map g) (g (interpolationVertexLargeGenerator t))) := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let E := InterpolationParameterLocalization p
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let g := algebraMap R E
  constructor
  · exact congrArg (Ideal.map g)
      (sections_fixed (R := R) (interpolationClosedRing_weaklyFRegular p)
        (interpolationVertexFiberIdeal t))
  obtain ⟨alg,M,hL,hM,hF⟩ := PaperSplinter.away_localization p
  let : Algebra C E := alg
  let : IsLocalization M E := hL
  let f := algebraMap C E
  let d := f.comp (algebraMap K C)
  let F := interpolationBaseChange (algebraMap A K) t
  let : Algebra K E := d.toAlgebra
  let : IsScalarTower K C E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsLocalization.Away t K := interpolationCoefficientFractionField_isLocalization p
  have ha : d.comp (algebraMap A K) = g.comp (algebraMap A R) := by
    refine RingHom.ext fun a ↦ ?_
    exact (congrArg f (interpolationBaseChange_algebraMap (algebraMap A K) t a).symm).trans
      (hF (algebraMap A B a))
  refine ⟨d, ha, fun h hh ↦ ?_, ?_⟩
  · apply IsLocalization.ringHom_ext (Submonoid.powers t)
    exact hh.trans ha.symm
  have hg : Algebra.adjoin K (PaperAudit.six (interpolationGenericParameter p)) = ⊤ :=
    PaperAudit.six_gen_generic (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p) (IsFractionRing.injective A K)
  let U := (fiberIdeal (interpolationGenericParameter p)).map f
  let x := f (fiberLargeGenerator (interpolationGenericParameter p) 0)
  obtain ⟨hc,hsp⟩ := fiber_local_cubic_normal_form (E := E) hg M hM
  have h : MarkedDefectLine p K U x :=
    markedDefectLine_of_data U x (interpolation_generic_exact p (E := E) M hM)
      (interpolation_generic_square_not_mem_localization p (E := E) M hM) hc hsp
  have heq : f.comp F = g.comp (algebraMap B R) := RingHom.ext hF
  have hI : U = (interpolationVertexFiberIdeal t).map g := by
    calc
      U = ((fiberIdeal t).map F).map f :=
        congrArg (Ideal.map f) (interpolationBaseChange_ideal (algebraMap A K) t).symm
      _ = _ := by rw [Ideal.map_map, interpolationVertexFiberIdeal, Ideal.map_map, heq]
  have hx : x = g (interpolationVertexLargeGenerator t) :=
    (congrArg f (interpolationBaseChange_large (algebraMap A K) t 0).symm).trans (hF _)
  rw [hI,hx] at h
  exact h

#print axioms markedDefectLine_of_data
#print axioms interpolation_away_defect_line

end FRegularity.PaperEpstein
