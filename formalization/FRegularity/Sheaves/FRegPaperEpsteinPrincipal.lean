module

public import FRegularity.Sheaves.FRegPaperEpsteinSections
public import FRegularity.Localization.FRegPaperLocalizedClosure
public import FRegularity.Localization.FRegPaperLocalizedSquareNonmembership
import all FRegularity.Localization.FRegPaperClosure

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FRegularity.PaperEpstein

open FRegularity.PaperEdge

set_option backward.isDefEq.respectTransparency false in
theorem interpolation_away_square_tight_membership (p : ℕ) [Fact p.Prime] :
    let R := InterpolationClosedRing p
    let T := InterpolationParameterLocalization p
    let t := interpolationCoefficientParameter p
    let f := algebraMap R T
    let I := (interpolationVertexFiberIdeal t).map f
    let x := f (interpolationVertexLargeGenerator t)
    memTightClosure p I (x^2) := by
  let R := InterpolationClosedRing p
  let T := InterpolationParameterLocalization p
  let t := interpolationCoefficientParameter p
  let f := algebraMap R T
  let I := (interpolationVertexFiberIdeal t).map f
  let x := f (interpolationVertexLargeGenerator t)
  change x^2 ∈ tightClosureIdealPaper (p := p) I
  have h := interpolation_away_exact p
  change tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x^2} at h
  rw [h]
  have hspan : Ideal.span ({x^2} : Set T) ≤ I ⊔ Ideal.span {x^2} := le_sup_right
  exact hspan (Ideal.subset_span (Set.mem_singleton (x^2)))

set_option linter.defProp false in
/-- Actual incompatibility of the two principal sections in the manuscript,
obtained from the exact §7 closure calculation. -/
noncomputable def interpolation_no_compatible_principal_sections (p : ℕ) [Fact p.Prime] :=
  let t := interpolationCoefficientParameter p
  let f := algebraMap (InterpolationClosedRing p) (InterpolationParameterLocalization p)
  let I := interpolationVertexFiberIdeal t
  let x := f (interpolationVertexLargeGenerator t)
  no_compatible_tightClosure_sections
    (R := InterpolationClosedRing p) (S := InterpolationParameterLocalization p)
    (p := p) f I (interpolationClosedRing_weaklyFRegular p) (z := x^2)
    (interpolation_away_square_tight_membership p)
    (interpolation_away_square_nonmem p)


/-- A literal principal-localization counterexample to compatible
tight-closure section data in every prime characteristic. -/
theorem exists_no_compatible_principal_sections (p : ℕ) [Fact p.Prime] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R) (_ : ExpChar R p),
      ∃ (t : R) (I : Ideal R) (S : Type) (_ : CommRing S)
        (_ : Algebra R S) (_ : IsLocalization.Away t S) (_ : ExpChar S p),
        ¬ ∃ D : BasicOpenIdealSections (algebraMap R S),
          (∀ r : R, r ∈ D.global ↔ memTightClosure p I r) ∧
          (∀ s : S, s ∈ D.onBasicOpen ↔ memTightClosure p (I.map (algebraMap R S)) s) := by
  obtain ⟨R,hR,hD,hN,hL,hC,_,_,_,_,hw,_,t,δ,x,I,_,_,_,S,hS,hA,hLoc,hCS,_,hm,hn⟩ :=
    counterexample p
  exact ⟨R,hR,hD,hN,hL,hC,t,I,S,hS,hA,hLoc,hCS,
    no_compatible_tightClosure_sections (algebraMap R S) I hw hm hn⟩

#print axioms exists_no_compatible_principal_sections

set_option linter.defProp false in
/-- Therefore this actual R is not semi F-regular in Epstein's sense:
one particular actual principal localization is not weakly F-regular. -/
noncomputable def interpolation_principal_open_not_weak (p : ℕ) [Fact p.Prime] :=
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let S := InterpolationParameterLocalization p
  let f := algebraMap R S
  let I := (interpolationVertexFiberIdeal t).map f
  let x := (f (interpolationVertexLargeGenerator t))^2
  fun h : WeaklyFRegular p S ↦
    interpolation_away_square_nonmem p (h I x (interpolation_away_square_tight_membership p))

#print axioms interpolation_principal_open_not_weak
#print axioms interpolation_away_square_tight_membership
set_option pp.funBinderTypes true in
#check interpolation_no_compatible_principal_sections
#print axioms interpolation_no_compatible_principal_sections

end FRegularity.PaperEpstein
