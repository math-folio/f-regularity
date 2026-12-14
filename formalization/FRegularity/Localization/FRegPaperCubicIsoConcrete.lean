module

public import FRegularity.Localization.FRegPaperCubicIso
public import FRegularity.Localization.FRegPaperLocalizedDenominators
public import FRegularity.GenericFiber.FRegPaperGenericLocalizations

/-! Marked truncated polynomial quotients for the generic algebra and
the actual principal-open and generic stalk. -/

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000

namespace FRegularity.PaperQuotientIso

section GenericQuotient

open FRegularity.PaperEdge

/-- The exact marked quotient, for every admissible localization of the
coefficient-field algebra. -/
theorem generic_quotient_cubic_of_data {K : Type} [Field K] {t : K} {E : Type}
    [CommRing E] [Algebra K E] [Algebra (interpolationAlgebra t) E]
    [IsScalarTower K (interpolationAlgebra t) E]
    (hg : Algebra.adjoin K (PaperAudit.six t) = ⊤)
    (M : Submonoid (interpolationAlgebra t)) [IsLocalization M E]
    (hM : ∀ s ∈ M, (s.val : InterpolationPolynomialRing K).coeff 0 ≠ 0)
    (h2 : (algebraMap (interpolationAlgebra t) E (fiberLargeGenerator t 0))^2 ∉
      (fiberIdeal t).map (algebraMap (interpolationAlgebra t) E)) :
    let I := (fiberIdeal t).map (algebraMap (interpolationAlgebra t) E)
    let x := Ideal.Quotient.mk I (algebraMap (interpolationAlgebra t) E (fiberLargeGenerator t 0))
    ∃ f : (Polynomial K ⧸ cubicIdeal K) ≃ₐ[K] (E ⧸ I),
      f (Ideal.Quotient.mk _ Polynomial.X) = x := by
  let B := interpolationAlgebra t
  let J := (fiberIdeal t).map (algebraMap B E)
  let x := Ideal.Quotient.mk J (algebraMap B E (fiberLargeGenerator t 0))
  obtain ⟨hc,hsp⟩ := fiber_local_cubic_normal_form (E := E) hg M hM
  have hn : x^2 ≠ 0 := by
    intro h
    apply h2
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_pow] using h
  have hu (a b c : K) (h : algebraMap K (E ⧸ J) a + algebraMap K (E ⧸ J) b * x +
      algebraMap K (E ⧸ J) c * x^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
    cubic_three_terms_unique x hc (cubic_scalar_faithful_of_field hn) h
  exact ⟨cubic_quotient_equiv x hc hu hsp, cubic_quotient_equiv_X x hc hu hsp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Given the actual maps, the marked quotient is the coordinate-field
truncated polynomial ring on the original large generator. -/
theorem vertex_local_quotient_cubic_from_generic (p : ℕ) [Fact p.Prime]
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
    let K := InterpolationCoefficientFractionField p
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let I := (interpolationVertexFiberIdeal t).map (algebraMap R E)
    let x := Ideal.Quotient.mk I (algebraMap R E (interpolationVertexLargeGenerator t))
    ∃ F : (Polynomial K ⧸ cubicIdeal K) ≃+* (E ⧸ I),
      F (Ideal.Quotient.mk _ Polynomial.X) = x := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let f := algebraMap C E
  let g := algebraMap R E
  let F := interpolationBaseChange (algebraMap A K) t
  let : Algebra K E := (f.comp (algebraMap K C)).toAlgebra
  let : IsScalarTower K C E := IsScalarTower.of_algebraMap_eq' rfl
  let := interpolationCoefficientFractionField_isLocalization p
  have hg : Algebra.adjoin K (PaperAudit.six (interpolationGenericParameter p)) = ⊤ :=
    PaperAudit.six_gen_generic (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (IsFractionRing.injective A K)
  have h2 := interpolation_generic_square_not_mem_localization p (E := E) M hM
  obtain ⟨e,he⟩ := generic_quotient_cubic_of_data (t := interpolationGenericParameter p) (E := E) hg M hM h2
  let I := (fiberIdeal (interpolationGenericParameter p)).map f
  let J := (interpolationVertexFiberIdeal t).map g
  let x := f (fiberLargeGenerator (interpolationGenericParameter p) 0)
  let y := g (interpolationVertexLargeGenerator t)
  have heq : f.comp F = g.comp (algebraMap B R) := RingHom.ext hF
  have hI : I = J := by
    calc
      I = ((fiberIdeal t).map F).map f :=
        congrArg (Ideal.map f) (interpolationBaseChange_ideal (algebraMap A K) t).symm
      _ = J := by unfold J; rw [Ideal.map_map,interpolationVertexFiberIdeal,Ideal.map_map,heq]
  have hx : x = y :=
    (congrArg f (interpolationBaseChange_large (algebraMap A K) t 0).symm).trans (hF _)
  let h : E ⧸ I ≃+* E ⧸ J := Ideal.quotEquivOfEq hI
  refine ⟨e.toRingEquiv.trans h,?_⟩
  change h (e (Ideal.Quotient.mk _ Polynomial.X)) = Ideal.Quotient.mk J y
  rw [he]
  change Ideal.Quotient.mk J x = Ideal.Quotient.mk J y
  rw [hx]


theorem interpolation_generic_cubic_quotient (p : ℕ) [Fact p.Prime] :
    let K := InterpolationCoefficientFractionField p
    let t := interpolationGenericParameter p
    ∃ e : (Polynomial K ⧸ cubicIdeal K) ≃ₐ[K] (interpolationAlgebra t ⧸ fiberIdeal t),
      e (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk (fiberIdeal t) (fiberLargeGenerator t 0) := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationGenericParameter p
  let C := interpolationAlgebra t
  let I := fiberIdeal t
  let x := Ideal.Quotient.mk I (fiberLargeGenerator t 0)
  let := interpolationCoefficientFractionField_isLocalization p
  have hn : x^2 ≠ 0 := by
    intro hz
    apply interpolation_generic_square_not_mem p
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_pow] using hz
  have hg : Algebra.adjoin K (PaperAudit.six (interpolationGenericParameter p)) = ⊤ :=
    PaperAudit.six_gen_generic (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (IsFractionRing.injective A K)
  exact ⟨_, cubic_quotient_equiv_X x (PaperAudit.fiber_class_cube_zero t)
    (fun _ _ _ ↦ cubic_three_terms_unique x (PaperAudit.fiber_class_cube_zero t)
      (cubic_scalar_faithful_of_field hn)) (PaperAudit.fiber_three_terms_of_six t hg)⟩

set_option backward.isDefEq.respectTransparency false in
theorem interpolation_away_cubic_quotient (p : ℕ) [Fact p.Prime] :
    let K := InterpolationCoefficientFractionField p
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let E := InterpolationParameterLocalization p
    let I := (interpolationVertexFiberIdeal t).map (algebraMap R E)
    let x := Ideal.Quotient.mk I (algebraMap R E (interpolationVertexLargeGenerator t))
    ∃ e : (Polynomial K ⧸ cubicIdeal K) ≃+* (E ⧸ I),
      e (Ideal.Quotient.mk _ Polynomial.X) = x := by
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let E := InterpolationParameterLocalization p
  obtain ⟨ac,M,hL,hM,hF⟩ := PaperSplinter.away_localization p
  let : Algebra C E := ac
  let : IsLocalization M E := hL
  exact vertex_local_quotient_cubic_from_generic p M hM hF

set_option backward.isDefEq.respectTransparency false in
theorem interpolation_stalk_cubic_quotient (p : ℕ) [Fact p.Prime] :
    let K := InterpolationCoefficientFractionField p
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let E := PaperSplinter.GenericStalk p
    let I := (interpolationVertexFiberIdeal t).map (algebraMap R E)
    let x := Ideal.Quotient.mk I (algebraMap R E (interpolationVertexLargeGenerator t))
    ∃ e : (Polynomial K ⧸ cubicIdeal K) ≃+* (E ⧸ I),
      e (Ideal.Quotient.mk _ Polynomial.X) = x := by
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let E := PaperSplinter.GenericStalk p
  obtain ⟨ac,M,hL,hM,hF⟩ := PaperSplinter.stalk_localization p
  let : Algebra C E := ac
  let : IsLocalization M E := hL
  exact vertex_local_quotient_cubic_from_generic p M hM hF

#print axioms generic_quotient_cubic_of_data
#print axioms vertex_local_quotient_cubic_from_generic
#print axioms interpolation_generic_cubic_quotient
#print axioms interpolation_away_cubic_quotient
#print axioms interpolation_stalk_cubic_quotient



end GenericQuotient

end FRegularity.PaperQuotientIso
