module
public import FRegularity.Localization.FRegPaperLocalizedDenominators
public import FRegularity.GenericFiber.FRegPaperGenericLocalizations
public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 45000
namespace FRegularity.PaperEdge
set_option backward.isDefEq.respectTransparency false in
theorem interpolation_vertex_square_nonmem_from_genericLocal (p : ℕ) [Fact p.Prime]
    {E : Type} [CommRing E]
    [Algebra (interpolationAlgebra (interpolationGenericParameter p)) E]
    [Algebra (InterpolationClosedRing p) E]
    (M : Submonoid (interpolationAlgebra (interpolationGenericParameter p))) [IsLocalization M E]
    (hM : ∀ s ∈ M, (s.val : InterpolationPolynomialRing (InterpolationCoefficientFractionField p)).coeff 0 ≠ 0)
    (hF : ∀ b : interpolationAlgebra (interpolationCoefficientParameter p),
      algebraMap (interpolationAlgebra (interpolationGenericParameter p)) E
        (interpolationBaseChange
          (algebraMap (InterpolationCoefficientRing p) (InterpolationCoefficientFractionField p))
          (interpolationCoefficientParameter p) b) =
      algebraMap (InterpolationClosedRing p) E (algebraMap _ (InterpolationClosedRing p) b)) :
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let I := (interpolationVertexFiberIdeal t).map (algebraMap R E)
    let x := algebraMap R E (interpolationVertexLargeGenerator t)
    x ^ 2 ∉ I := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let f := algebraMap C E
  let F := interpolationBaseChange (algebraMap A K) t
  have he : f.comp F = (algebraMap R E).comp (algebraMap B R) := RingHom.ext hF
  have hI : (fiberIdeal (interpolationGenericParameter p)).map f =
      (interpolationVertexFiberIdeal t).map (algebraMap R E) := by
    calc
      _ = ((fiberIdeal t).map F).map f :=
        congrArg (Ideal.map f) (interpolationBaseChange_ideal (algebraMap A K) t).symm
      _ = _ := by rw [Ideal.map_map, interpolationVertexFiberIdeal, Ideal.map_map, he]
  have hx : f (fiberLargeGenerator (interpolationGenericParameter p) 0) =
      algebraMap R E (interpolationVertexLargeGenerator t) := by
    exact (congrArg f (interpolationBaseChange_large (algebraMap A K) t 0).symm).trans (hF _)
  have h := interpolation_generic_square_not_mem_localization p (E := E) M hM
  change (f (fiberLargeGenerator (interpolationGenericParameter p) 0))^2 ∉
    (fiberIdeal (interpolationGenericParameter p)).map f at h
  rw [hI,hx] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem interpolation_away_square_nonmem (p : ℕ) [Fact p.Prime] :
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let E := InterpolationParameterLocalization p
    let I := (interpolationVertexFiberIdeal t).map (algebraMap R E)
    let x := algebraMap R E (interpolationVertexLargeGenerator t)
    x ^ 2 ∉ I := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let E := InterpolationParameterLocalization p
  obtain ⟨alg,M,hLoc,hM,hF⟩ := PaperSplinter.away_localization p
  let : Algebra C E := alg
  let : IsLocalization M E := hLoc
  exact interpolation_vertex_square_nonmem_from_genericLocal p (E := E) M hM hF

set_option backward.isDefEq.respectTransparency false in
theorem interpolation_stalk_square_nonmem (p : ℕ) [Fact p.Prime] :
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let E := PaperSplinter.GenericStalk p
    let I := (interpolationVertexFiberIdeal t).map (algebraMap R E)
    let x := algebraMap R E (interpolationVertexLargeGenerator t)
    x ^ 2 ∉ I := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let E := PaperSplinter.GenericStalk p
  obtain ⟨alg,M,hLoc,hM,hF⟩ := PaperSplinter.stalk_localization p
  let : Algebra C E := alg
  let : IsLocalization M E := hLoc
  exact interpolation_vertex_square_nonmem_from_genericLocal p (E := E) M hM hF

#print axioms interpolation_vertex_square_nonmem_from_genericLocal
#print axioms interpolation_away_square_nonmem
#print axioms interpolation_stalk_square_nonmem
end FRegularity.PaperEdge
