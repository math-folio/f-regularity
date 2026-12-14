module
public import FRegularity.Localization.FRegPaperLocalizedDenominators
public import FRegularity.Frobenius.FRegPaperLocalPowerMaps
public import FRegularity.Localization.FRegPaperClosure
public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 45000
namespace FRegularity.PaperEdge
open MvPolynomial
variable {K : Type} [Field K]
local notation "S" => InterpolationPolynomialRing K

theorem fiber_localized_exact {p : ℕ} [Fact p.Prime] [ExpChar K p] {t : K}
    (ht : t ≠ 0) (hg : Algebra.adjoin K (PaperAudit.six t) = ⊤)
    (hfin : (frobenius K p).Finite) (hS : StronglyFRegular p S)
    {E : Type} [CommRing E] [IsDomain E] [ExpChar E p] [Algebra K E]
    [Algebra (interpolationAlgebra t) E] [IsScalarTower K (interpolationAlgebra t) E]
    (M : Submonoid (interpolationAlgebra t)) [IsLocalization M E]
    (hM : ∀ s ∈ M, (s.val : S).coeff 0 ≠ 0) :
    let B := interpolationAlgebra t
    let I := (fiberIdeal t).map (algebraMap B E)
    let x := algebraMap B E (fiberLargeGenerator t 0)
    tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x^2} := by
  let B := interpolationAlgebra t
  let f := algebraMap B E
  let I := (fiberIdeal t).map f
  let x := f (fiberLargeGenerator t 0)
  have hm : M ≤ nonZeroDivisors B := by
    intro s hs
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun e ↦ hM s hs (by simp [e]))
  have hf : Function.Injective f := IsLocalization.injective E hm
  have hx : ¬ memTightClosure p I x :=
    fiber_large_not_tight_localization_of_maps (E := E) ht M hM
      (fiber_local_power_maps ht hfin hS M hM)
  have hsq : memTightClosure p I (x ^ 2) := by
    simpa only [map_pow] using WeakLocus.mapTight f hf
      (TightPlus.tight (K := K) p (isUnit_iff_ne_zero.mpr ht))
  obtain ⟨hc,hn⟩ := fiber_local_cubic_normal_form (E := E) hg M hM
  exact tightClosureIdeal_eq_of_cubicNormalForm_paper hc hn hsq hx


theorem genericField_finite_and_ambient_strong (p : ℕ) [Fact p.Prime] :
    let K := InterpolationCoefficientFractionField p
    (frobenius K p).Finite ∧ StronglyFRegular p (InterpolationPolynomialRing K) := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  have fA : (frobenius A p).Finite :=
    finite_frobenius_of_polynomialLocalization (interpolationCoefficientPrime p).primeCompl
  have fK : (frobenius K p).Finite := finite_frobenius_localization (nonZeroDivisors A) fA
  have sA : StronglyFRegular p (InterpolationPolynomialRing A) :=
    stronglyFRegular_mvPolynomial_of_polynomialLocalization (interpolationCoefficientPrime p).primeCompl
  let : Algebra (InterpolationPolynomialRing A) (InterpolationPolynomialRing K) :=
    MvPolynomial.algebraMvPolynomial
  let C₀ : A →+* InterpolationPolynomialRing A := MvPolynomial.C
  let N : Submonoid (InterpolationPolynomialRing A) := (nonZeroDivisors A).map C₀.toMonoidHom
  let : IsLocalization N (InterpolationPolynomialRing K) :=
    inferInstanceAs (IsLocalization ((nonZeroDivisors A).map
      (MvPolynomial.C (σ := Fin 3) (R := A))) (InterpolationPolynomialRing K))
  have sK : StronglyFRegular p (InterpolationPolynomialRing K) :=
    stronglyFRegular_localization N sA
  exact ⟨fK,sK⟩

theorem interpolation_generic_exact (p : ℕ) [Fact p.Prime] {E : Type}
    [CommRing E] [IsDomain E] [ExpChar E p] [Algebra (InterpolationCoefficientFractionField p) E]
    [Algebra (interpolationAlgebra (interpolationGenericParameter p)) E]
    [IsScalarTower (InterpolationCoefficientFractionField p)
      (interpolationAlgebra (interpolationGenericParameter p)) E]
    (M : Submonoid (interpolationAlgebra (interpolationGenericParameter p))) [IsLocalization M E]
    (hM : ∀ s ∈ M, (s.val : InterpolationPolynomialRing (InterpolationCoefficientFractionField p)).coeff 0 ≠ 0) :
    let t := interpolationGenericParameter p
    let B := interpolationAlgebra t
    let I := (fiberIdeal t).map (algebraMap B E)
    let x := algebraMap B E (fiberLargeGenerator t 0)
    tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x^2} := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  let := interpolationCoefficientFractionField_isLocalization p
  have hg : Algebra.adjoin K (PaperAudit.six (interpolationGenericParameter p)) = ⊤ :=
    PaperAudit.six_gen_generic (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (IsFractionRing.injective A K)
  obtain ⟨hfin,hS⟩ := genericField_finite_and_ambient_strong p
  exact fiber_localized_exact (t := interpolationGenericParameter p) (E := E)
    (interpolationGenericParameter_ne_zero p) hg hfin hS M hM

#print axioms fiber_localized_exact
#print axioms genericField_finite_and_ambient_strong
#print axioms interpolation_generic_exact


theorem interpolation_generic_algebra_exact (p : ℕ) [Fact p.Prime] :
    let t := interpolationGenericParameter p
    tightClosureIdealPaper (p := p) (fiberIdeal t) =
      fiberIdeal t ⊔ Ideal.span {fiberLargeGenerator t 0 ^ 2} := by
  let B := interpolationAlgebra (interpolationGenericParameter p)
  let M : Submonoid B := ⊥
  let : IsLocalization M B := IsLocalization.self bot_le
  have hM (s : B) (hs : s ∈ M) : (s.val :
      InterpolationPolynomialRing (InterpolationCoefficientFractionField p)).coeff 0 ≠ 0 := by
    have eq : s = 1 := (Submonoid.mem_bot.mp hs)
    rw [eq]
    simp
  have h := interpolation_generic_exact p (E := B) M hM
  let I : Ideal B := fiberIdeal (interpolationGenericParameter p)
  let x : B := fiberLargeGenerator (interpolationGenericParameter p) 0
  change tightClosureIdealPaper (p := p) (I.map (algebraMap B B)) =
    I.map (algebraMap B B) ⊔ Ideal.span {(algebraMap B B x)^2} at h
  simpa only [Algebra.algebraMap_self,Ideal.map_id,RingHom.id_apply] using h

set_option backward.isDefEq.respectTransparency false in
theorem interpolation_vertex_exact_from_genericLocal (p : ℕ) [Fact p.Prime]
    {E : Type} [CommRing E] [IsDomain E] [ExpChar E p]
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
    tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x ^ 2} := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let f := algebraMap C E
  let F := interpolationBaseChange (algebraMap A K) t
  let : Algebra K E := (f.comp (algebraMap K C)).toAlgebra
  let : IsScalarTower K C E := IsScalarTower.of_algebraMap_eq' rfl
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
  have h := interpolation_generic_exact p (E := E) M hM
  let J := (fiberIdeal (interpolationGenericParameter p)).map f
  let X := f (fiberLargeGenerator (interpolationGenericParameter p) 0)
  change tightClosureIdealPaper (p := p) J = J ⊔ Ideal.span {X ^ 2} at h
  dsimp only [J, X] at h
  rw [hI,hx] at h
  exact h

#print axioms interpolation_generic_algebra_exact
#print axioms interpolation_vertex_exact_from_genericLocal


instance interpolationAway_isDomain_paper (p : ℕ) [Fact p.Prime] :
    IsDomain (InterpolationParameterLocalization p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (InterpolationParameterLocalization p)
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p)))

set_option backward.isDefEq.respectTransparency false in
theorem interpolation_away_exact (p : ℕ) [Fact p.Prime] :
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let E := InterpolationParameterLocalization p
    let I := (interpolationVertexFiberIdeal t).map (algebraMap R E)
    let x := algebraMap R E (interpolationVertexLargeGenerator t)
    tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x ^ 2} := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let E := InterpolationParameterLocalization p
  obtain ⟨alg,M,hLoc,hM,hF⟩ := PaperSplinter.away_localization p
  let : Algebra C E := alg
  let : IsLocalization M E := hLoc
  exact interpolation_vertex_exact_from_genericLocal p (E := E) M hM hF

instance genericStalk_expChar_paper (p : ℕ) [Fact p.Prime] :
    ExpChar (PaperSplinter.GenericStalk p) p := by
  obtain ⟨h,_,_,_,_,_⟩ := PaperSplinter.generic_failure.{0} p
  exact h

instance genericStalk_isDomain_paper (p : ℕ) [Fact p.Prime] :
    IsDomain (PaperSplinter.GenericStalk p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (PaperSplinter.GenericStalk p)
    (Ideal.primeCompl_le_nonZeroDivisors
      (PaperSplinter.vertexPrime (interpolationCoefficientParameter p)))

set_option backward.isDefEq.respectTransparency false in
theorem interpolation_stalk_exact (p : ℕ) [Fact p.Prime] :
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let E := PaperSplinter.GenericStalk p
    let I := (interpolationVertexFiberIdeal t).map (algebraMap R E)
    let x := algebraMap R E (interpolationVertexLargeGenerator t)
    tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x ^ 2} := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let E := PaperSplinter.GenericStalk p
  obtain ⟨alg,M,hLoc,hM,hF⟩ := PaperSplinter.stalk_localization p
  let : Algebra C E := alg
  let : IsLocalization M E := hLoc
  exact interpolation_vertex_exact_from_genericLocal p (E := E) M hM hF

#print axioms interpolation_away_exact
#print axioms interpolation_stalk_exact


end FRegularity.PaperEdge
