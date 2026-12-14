module

public import FRegularity.Sheaves.FRegPaperEpsteinPrincipal
public import FRegularity.Sheaves.FRegPaperEpsteinRelative
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.Algebra.CharP.Algebra

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace FRegularity.PaperEpstein

universe u

/-- No quasi-coherent ideal data can have the prescribed incompatible ideals
on an affine open and its basic open. This does not construct a sheaf. -/
theorem no_idealSheafData_of_basicOpen_mismatch
    {X : Scheme.{u}} (U : X.affineOpens) (s : Γ(X, U))
    (J : Ideal Γ(X, U)) (L : Ideal Γ(X, X.affineBasicOpen s))
    (h : J.map (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom ≠ L) :
    ¬ ∃ D : X.IdealSheafData, D.ideal U = J ∧ D.ideal (X.affineBasicOpen s) = L := by
  rintro ⟨D,hJ,hL⟩
  have hD := D.map_ideal_basicOpen U s
  rw [hJ,hL] at hD
  exact h hD

/-- The same incompatibility in prescribed affine ring coordinates. -/
theorem no_idealSheafData_in_ring_coordinates
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {X : Scheme.{u}} (U : X.affineOpens) (s : Γ(X, U))
    (a : R ≃+* Γ(X, U)) (b : S ≃+* Γ(X, X.affineBasicOpen s))
    (hcomm : b.toRingHom.comp f =
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.comp a.toRingHom)
    (I : Ideal R) (J : Ideal S) (hne : I.map f ≠ J) :
    ¬ ∃ D : X.IdealSheafData,
      D.ideal U = I.map a.toRingHom ∧
      D.ideal (X.affineBasicOpen s) = J.map b.toRingHom :=
  no_idealSheafData_of_basicOpen_mismatch U s _ _
    (incompatible_map_after_ring_coordinates f _ a b hcomm I J hne)

#print axioms no_idealSheafData_of_basicOpen_mismatch
#print axioms no_idealSheafData_in_ring_coordinates


/-- Transport the two named section predicates, rather than assuming an
abstract equality of ideals commutes with the change of coordinates. -/
theorem no_idealSheafData_with_tight_section_predicates
    {R S : Type u} [CommRing R] [CommRing S] {p : ℕ} [ExpChar R p] [ExpChar S p]
    (f : R →+* S) (I : Ideal R)
    {X : Scheme.{u}} (U : X.affineOpens) (t : Γ(X, U))
    (a : R ≃+* Γ(X, U)) (b : S ≃+* Γ(X, X.affineBasicOpen t))
    (hcomm : b.toRingHom.comp f =
      (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom.comp a.toRingHom)
    (hNo : ¬ ∃ D : BasicOpenIdealSections f,
      (∀ r : R, r ∈ D.global ↔ memTightClosure p I r) ∧
      (∀ s : S, s ∈ D.onBasicOpen ↔ memTightClosure p (I.map f) s)) :
    ¬ ∃ D : X.IdealSheafData,
      (∀ r : R, a r ∈ D.ideal U ↔ memTightClosure p I r) ∧
      (∀ s : S, b s ∈ D.ideal (X.affineBasicOpen t) ↔
        memTightClosure p (I.map f) s) := by
  rintro ⟨D,hU,hV⟩
  let J := (D.ideal U).comap a.toRingHom
  let L := (D.ideal (X.affineBasicOpen t)).comap b.toRingHom
  have hJ : J.map a.toRingHom = D.ideal U :=
    Ideal.map_comap_of_surjective _ a.surjective (D.ideal U)
  have hL : L.map b.toRingHom = D.ideal (X.affineBasicOpen t) :=
    Ideal.map_comap_of_surjective _ b.surjective (D.ideal (X.affineBasicOpen t))
  have hmap : J.map f = L := by
    apply b.idealComapOrderIso.symm.injective
    change (J.map f).map b.toRingHom = L.map b.toRingHom
    let g : Γ(X,U) →+* Γ(X,X.affineBasicOpen t) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom
    have hg : b.toRingHom.comp f = g.comp a.toRingHom := hcomm
    calc
      (J.map f).map b.toRingHom = J.map (b.toRingHom.comp f) := Ideal.map_map f b.toRingHom
      _ = J.map (g.comp a.toRingHom) :=
        congrArg (fun q : R →+* Γ(X,X.affineBasicOpen t) ↦ J.map q) hg
      _ = (J.map a.toRingHom).map g := (Ideal.map_map a.toRingHom g).symm
      _ = (D.ideal U).map g := congrArg (fun K : Ideal Γ(X,U) ↦ K.map g) hJ
      _ = D.ideal (X.affineBasicOpen t) := D.map_ideal_basicOpen U t
      _ = L.map b.toRingHom := hL.symm
  exact hNo ⟨⟨J,L,hmap⟩, hU, hV⟩

#print axioms no_idealSheafData_with_tight_section_predicates


/-- The obstruction stated using tight closure calculated intrinsically in
the two actual section rings, rather than a transported membership label. -/
theorem no_idealSheafData_with_intrinsic_tight_sections
    {R S : Type u} [CommRing R] [CommRing S] {p : ℕ} [ExpChar R p] [ExpChar S p]
    (f : R →+* S) (I : Ideal R)
    {X : Scheme.{u}} (U : X.affineOpens) (t : Γ(X, U))
    (a : R ≃+* Γ(X, U)) (b : S ≃+* Γ(X, X.affineBasicOpen t))
    (hcomm : b.toRingHom.comp f =
      (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom.comp a.toRingHom)
    (hNo : ¬ ∃ D : BasicOpenIdealSections f,
      (∀ r : R, r ∈ D.global ↔ memTightClosure p I r) ∧
      (∀ s : S, s ∈ D.onBasicOpen ↔ memTightClosure p (I.map f) s)) :
    letI : ExpChar Γ(X, U) p := expChar_of_injective_ringHom (f := a.toRingHom) a.injective p
    letI : ExpChar Γ(X, X.affineBasicOpen t) p := expChar_of_injective_ringHom (f := b.toRingHom) b.injective p
    ¬ ∃ D : X.IdealSheafData,
      (∀ r : Γ(X,U), r ∈ D.ideal U ↔ memTightClosure p (I.map a.toRingHom) r) ∧
      (∀ s : Γ(X,X.affineBasicOpen t), s ∈ D.ideal (X.affineBasicOpen t) ↔
        memTightClosure p ((I.map f).map b.toRingHom) s) := by
  let : ExpChar Γ(X, U) p := expChar_of_injective_ringHom (f := a.toRingHom) a.injective p
  let : ExpChar Γ(X, X.affineBasicOpen t) p := expChar_of_injective_ringHom (f := b.toRingHom) b.injective p
  rintro ⟨D,hU,hV⟩
  apply no_idealSheafData_with_tight_section_predicates f I U t a b hcomm hNo
  refine ⟨D, ?_, ?_⟩
  · intro r
    exact (hU (a r)).trans (memTightClosure_map_ringEquiv_iff a I r)
  · intro s
    exact (hV (b s)).trans (memTightClosure_map_ringEquiv_iff b (I.map f) s)

#print axioms no_idealSheafData_with_intrinsic_tight_sections

/-- A real affine scheme with the two actual section rings identified
with a given ring and its principal open, including the restriction square. -/
structure PrincipalCoordinates {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) where
  X : Scheme.{u}
  U : X.affineOpens
  t : Γ(X,U)
  equivTop : R ≃+* Γ(X,U)
  equivOpen : S ≃+* Γ(X,X.affineBasicOpen t)
  square : equivOpen.toRingHom.comp f =
    (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom.comp equivTop.toRingHom

set_option backward.isDefEq.respectTransparency false in
/-- Canonical coordinates for Spec R and D(t), using an arbitrary concrete
model of the localization away from t. -/
@[expose] noncomputable def principalCoordinatesSpec (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (t : R) [IsLocalization.Away t S] :
    PrincipalCoordinates (algebraMap R S) := by
  let RC := CommRingCat.of R
  let X := Spec RC
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let a : R ≃+* Γ(X,U) := (Scheme.ΓSpecIso RC).symm.commRingCatIsoToRingEquiv
  let r := a t
  let V := X.affineBasicOpen r
  have hV : (V : X.Opens) = PrimeSpectrum.basicOpen t := by
    change (Spec RC).basicOpen ((Scheme.ΓSpecIso RC).inv t) = PrimeSpectrum.basicOpen t
    exact basicOpen_eq_of_affine (R := RC) t
  letI : Algebra R Γ(X,V) := StructureSheaf.openAlgebra R (op (V : X.Opens))
  have hl (W : X.Opens) (hW : W = PrimeSpectrum.basicOpen t) :
      @IsLocalization.Away R _ t Γ(X,W) _ (StructureSheaf.openAlgebra R (op W)) := by
    subst W
    exact StructureSheaf.IsLocalization.to_basicOpen R t
  letI : IsLocalization.Away t Γ(X,V) := hl (V : X.Opens) hV
  let bA : S ≃ₐ[R] Γ(X,V) := IsLocalization.algEquiv (Submonoid.powers t) S Γ(X,V)
  let b := bA.toRingEquiv
  refine ⟨X,U,r,a,b,?_⟩
  have hb : b.toRingHom.comp (algebraMap R S) = algebraMap R Γ(X,V) :=
    RingHom.ext bA.commutes
  rw [hb]
  rfl

#print axioms principalCoordinatesSpec


end FRegularity.PaperEpstein
