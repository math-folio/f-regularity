module

public import FRegularity.Sheaves.FRegPaperEpsteinScheme
public import FRegularity.Sheaves.FRegPaperEpsteinSubsheaf

/-!
# The actual Epstein ideal subsheaf of the interpolation example

In Mathlib's ideal-sheaf-data model, quasi-coherence of this subsheaf would
provide IdealSheafData with the same sections on every affine open. The
two calculated principal sections contradict that assertion.
-/

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace FRegularity.PaperEpstein

universe u

section General

variable {R S : Type u} [CommRing R] [CommRing S] {p : ℕ} [ExpChar R p] [ExpChar S p]
variable {X : Scheme.{u}} [IsIntegral X]
variable (charOn : ∀ U : X.Opens, Nonempty U → ExpChar Γ(X,U) p)
variable (D : X.IdealSheafData)

/-- A quasi-coherent ideal-data model of the actual local-affine subsheaf
would in particular satisfy the two intrinsic affine closure tests. -/
theorem no_idealSheafData_represents_epstein_subfunctor
    (f : R →+* S) (I : Ideal R)
    (U : X.affineOpens) (t : Γ(X,U))
    (a : R ≃+* Γ(X,U)) (b : S ≃+* Γ(X,X.affineBasicOpen t))
    (hcomm : b.toRingHom.comp f =
      (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom.comp a.toRingHom)
    (hU : Nonempty (U : X.Opens)) (hV : Nonempty (X.affineBasicOpen t : X.Opens))
    (hiU : D.ideal U = I.map a.toRingHom)
    (hiV : D.ideal (X.affineBasicOpen t) = (I.map f).map b.toRingHom)
    (hNo : ¬ ∃ J : BasicOpenIdealSections f,
      (∀ r : R, r ∈ J.global ↔ memTightClosure p I r) ∧
      (∀ s : S, s ∈ J.onBasicOpen ↔ memTightClosure p (I.map f) s)) :
    ¬ ∃ D' : X.IdealSheafData, ∀ W : X.affineOpens, ∀ z : Γ(X,W),
      z ∈ D'.ideal W ↔ z ∈ (epsteinIdealSubfunctor charOn D).obj (op (W : X.Opens)) := by
  rintro ⟨D',hD'⟩
  apply no_idealSheafData_with_intrinsic_tight_sections f I U t a b hcomm hNo
  refine ⟨D',?_,?_⟩
  · intro r
    refine (hD' U r).trans ((epsteinIdealSubfunctor_affine_sections charOn D U hU r).trans ?_)
    let := charOn (U : X.Opens) hU
    change memTightClosure p (D.ideal U) r ↔ _
    rw [hiU]
  · intro s
    let V := X.affineBasicOpen t
    refine (hD' V s).trans ((epsteinIdealSubfunctor_affine_sections charOn D V hV s).trans ?_)
    let := charOn (V : X.Opens) hV
    change memTightClosure p (D.ideal V) s ↔ _
    rw [hiV]

end General

section Actual

set_option backward.isDefEq.respectTransparency false in
/-- Every nonempty open of the spectrum of a prime-characteristic domain
has the same exponential characteristic in its ring of sections. -/
theorem spec_open_expChar (R : Type u) [CommRing R] [IsDomain R] (p : ℕ) [ExpChar R p]
    (U : (Spec (CommRingCat.of R)).Opens) (hU : Nonempty U) :
    ExpChar Γ(Spec (CommRingCat.of R),U) p := by
  let RC := CommRingCat.of R
  let X := Spec RC
  let := hU
  let : Algebra R Γ(X,U) := StructureSheaf.openAlgebra R (op U)
  apply expChar_of_injective_algebraMap (R := R)
  change Function.Injective
    (((Scheme.ΓSpecIso RC).inv ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom)
  have h : Function.Injective (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) :=
    map_injective_of_isIntegral X (homOfLE (show U ≤ ⊤ from le_top))
  exact h.comp ((Scheme.ΓSpecIso RC).symm.commRingCatIsoToRingEquiv.injective)

set_option backward.isDefEq.respectTransparency false in
set_option linter.defProp false in
/-- In every prime characteristic the actual Epstein ideal subsheaf of
the chosen interpolation ideal has no quasi-coherent ideal-data model. -/
noncomputable def interpolation_epstein_ideal_subsheaf_not_quasiCoherent
    (p : ℕ) [Fact p.Prime] :=
  let R := InterpolationClosedRing p
  let E := InterpolationParameterLocalization p
  let t₀ := interpolationCoefficientParameter p
  let t := interpolationVertexParameter t₀
  let I : Ideal R := interpolationVertexFiberIdeal t₀
  let f : R →+* E := algebraMap R E
  let c : PrincipalCoordinates f := principalCoordinatesSpec R E t
  let X := Spec (CommRingCat.of R)
  letI : IsIntegral c.X := inferInstanceAs (IsIntegral X)
  let charOn := spec_open_expChar R p
  let aTop : R ≃+* Γ(c.X,⊤) := c.equivTop
  let J : Ideal Γ(c.X,⊤) := I.map aTop.toRingHom
  let D : c.X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop J
  have hU : Nonempty (c.U : c.X.Opens) :=
    ⟨⟨Nonempty.some (inferInstance : Nonempty X), Opens.mem_top _⟩⟩
  have hV : Nonempty (c.X.affineBasicOpen c.t : c.X.Opens) := by
    change Nonempty ((Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv t))
    rw [basicOpen_eq_of_affine (R := CommRingCat.of R) t]
    refine ⟨⟨⟨⊥,inferInstance⟩,?_⟩⟩
    change t ∉ (⊥ : Ideal R)
    simpa only [Ideal.mem_bot] using
      interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p)
  have hiU : D.ideal c.U = I.map c.equivTop.toRingHom := by
    change D.ideal ⟨⊤,isAffineOpen_top X⟩ = J
    simp [D]
  let V := c.X.affineBasicOpen c.t
  let q : Γ(c.X,c.U) →+* Γ(c.X,V) :=
    (c.X.presheaf.map (homOfLE (c.X.basicOpen_le c.t)).op).hom
  have hiV : D.ideal V = (I.map f).map c.equivOpen.toRingHom := by
    calc
      D.ideal V = (D.ideal c.U).map q := (D.map_ideal_basicOpen c.U c.t).symm
      _ = (I.map c.equivTop.toRingHom).map q :=
        congrArg (fun K : Ideal Γ(c.X,c.U) ↦ K.map q) hiU
      _ = I.map (q.comp c.equivTop.toRingHom) := Ideal.map_map c.equivTop.toRingHom q
      _ = I.map (c.equivOpen.toRingHom.comp f) :=
        congrArg (fun k : R →+* Γ(c.X,V) ↦ I.map k) c.square.symm
      _ = (I.map f).map c.equivOpen.toRingHom := (Ideal.map_map f c.equivOpen.toRingHom).symm
  no_idealSheafData_represents_epstein_subfunctor (R := R) (S := E) (p := p) charOn D f I
    c.U c.t c.equivTop c.equivOpen c.square hU hV hiU hiV
    (interpolation_no_compatible_principal_sections p)

set_option pp.funBinderTypes true in
#check interpolation_epstein_ideal_subsheaf_not_quasiCoherent
#print axioms spec_open_expChar
#print axioms no_idealSheafData_represents_epstein_subfunctor
#print axioms interpolation_epstein_ideal_subsheaf_not_quasiCoherent

end Actual

end FRegularity.PaperEpstein
