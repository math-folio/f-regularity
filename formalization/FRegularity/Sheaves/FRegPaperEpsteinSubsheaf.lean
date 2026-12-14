module

public import FRegularity.Sheaves.FRegPaperEpsteinAffineCover
public import FRegularity.Localization.FRegPaperClosure
public import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Epstein's actual local-affine ideal subsheaf, for integral schemes

The underlying Type-valued Subfunctor is a sheaf of the usual Zariski
topology. Each fiber is an ideal in the ambient ring of sections.
-/

public section
set_option autoImplicit false
set_option warningAsError true

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace FRegularity.PaperEpstein

universe u

variable {X : Scheme.{u}} [IsIntegral X] {p : ℕ}
variable (charOn : ∀ U : X.Opens, Nonempty U → ExpChar Γ(X,U) p)
variable (D : X.IdealSheafData)

set_option backward.isDefEq.respectTransparency false in
/-- Sections passing Epstein's local-affine test form an ideal. The
definition includes the empty open by vacuity. -/
@[expose] def localAffineTightIdeal (U : X.Opens) : Ideal Γ(X,U) where
  carrier := {z | localAffineTight charOn D U z}
  zero_mem' := by
    intro x hx
    obtain ⟨V,hVU,hxV⟩ := exists_affine_neighborhood hx
    have hnV : Nonempty (V : X.Opens) := ⟨⟨x,hxV⟩⟩
    let := charOn (V : X.Opens) hnV
    refine ⟨V,hVU,hxV,?_⟩
    change memTightClosure p (D.ideal V) (sectionRestrict hVU 0)
    exact memTightClosure_of_mem (by simpa only [map_zero] using (D.ideal V).zero_mem)
  add_mem' := by
    intro y z hy hz x hx
    obtain ⟨V,hVU,hxV,hyV⟩ := hy x hx
    obtain ⟨W,hWU,hxW,hzW⟩ := hz x hx
    obtain ⟨A,hA,hxA⟩ := exists_affine_neighborhood
      (show x ∈ (V : X.Opens) ⊓ (W : X.Opens) from ⟨hxV,hxW⟩)
    have hAV : A ≤ V := hA.trans inf_le_left
    have hAW : A ≤ W := hA.trans inf_le_right
    let hnA : Nonempty (A : X.Opens) := ⟨⟨x,hxA⟩⟩
    let := hnA
    let := charOn (A : X.Opens) hnA
    have hyA := affineTight_restrict charOn D hAV hnA ⟨⟨x,hxV⟩⟩ hyV
    have hzA := affineTight_restrict charOn D hAW hnA ⟨⟨x,hxW⟩⟩ hzW
    rw [sectionRestrict_comp_apply] at hyA hzA
    have hAV' : (A : X.Opens) ≤ (V : X.Opens) := hAV
    let hAU : (A : X.Opens) ≤ U := hAV'.trans hVU
    refine ⟨A,hAU,hxA,?_⟩
    change memTightClosure p (D.ideal A) (sectionRestrict hAU (y + z))
    rw [map_add]
    exact memTightClosure_add_paper hyA hzA
  smul_mem' := by
    intro a z hz x hx
    obtain ⟨V,hVU,hxV,ht⟩ := hz x hx
    let hnV : Nonempty (V : X.Opens) := ⟨⟨x,hxV⟩⟩
    let := charOn (V : X.Opens) hnV
    refine ⟨V,hVU,hxV,?_⟩
    change memTightClosure p (D.ideal V) (sectionRestrict hVU (a * z))
    rw [map_mul]
    exact memTightClosure_mul_left_paper ht (sectionRestrict hVU a)

/-- The actual subfunctor of the structure sheaf of types. -/
@[expose] def epsteinIdealSubfunctor :
    Subfunctor (X.presheaf ⋙ CategoryTheory.forget CommRingCat) where
  obj U := (localAffineTightIdeal charOn D (unop U) : Set Γ(X,unop U))
  map := by
    intro U V i z hz
    change localAffineTight charOn D (unop U) z at hz
    change localAffineTight charOn D (unop V) ((X.presheaf.map i).hom z)
    have hi : (homOfLE i.unop.le).op = i := Subsingleton.elim _ _
    have ht := localAffineTight_restrict charOn D i.unop.le hz
    change localAffineTight charOn D (unop V)
      ((X.presheaf.map (homOfLE i.unop.le).op).hom z) at ht
    rwa [hi] at ht

set_option backward.isDefEq.respectTransparency false in
/-- The locality of the neighborhood predicate gives the sheaf axiom
for the actual subfunctor of the underlying structure sheaf. -/
theorem epsteinIdealSubfunctor_isSheaf :
    TopCat.Presheaf.IsSheaf (epsteinIdealSubfunctor charOn D).toFunctor := by
  let J := Opens.grothendieckTopology X
  let F := X.presheaf ⋙ CategoryTheory.forget CommRingCat
  let G := epsteinIdealSubfunctor charOn D
  have hF : TopCat.Presheaf.IsSheaf F :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp
      (CategoryTheory.forget CommRingCat) X.presheaf).mp X.sheaf.property
  apply (CategoryTheory.isSheaf_iff_isSheaf_of_type J G.toFunctor).mpr
  apply (G.isSheaf_iff ((CategoryTheory.isSheaf_iff_isSheaf_of_type J F).mp hF)).mpr
  intro U z hcov
  change localAffineTight charOn D (unop U) z
  intro x hx
  obtain ⟨V,j,hj,hxV⟩ := (Opens.mem_grothendieckTopology X).mp hcov x hx
  change localAffineTight charOn D V ((X.presheaf.map j.op).hom z) at hj
  obtain ⟨W,hWV,hxW,ht⟩ := hj x hxV
  refine ⟨W,hWV.trans j.le,hxW,?_⟩
  rw [← sectionRestrict_comp_apply hWV j.le]
  have hj' : (homOfLE j.le).op = j.op := Subsingleton.elim _ _
  change affineTight charOn D W ⟨⟨x,hxW⟩⟩
    (sectionRestrict hWV ((X.presheaf.map (homOfLE j.le).op).hom z))
  rwa [hj']

/-- The actual sheaf together with its embedding from `epsteinIdealSubfunctor.ι`
and the section ideals `localAffineTightIdeal`. -/
@[expose] def epsteinIdealSheaf : TopCat.Sheaf (Type u) (X : TopCat) :=
  ⟨(epsteinIdealSubfunctor charOn D).toFunctor, epsteinIdealSubfunctor_isSheaf charOn D⟩

/-- The ideal fibers of the actual subsheaf are ordinary tight closure on
nonempty affine opens. -/
theorem epsteinIdealSubfunctor_affine_sections (U : X.affineOpens)
    (hU : Nonempty (U : X.Opens)) (z : Γ(X,U)) :
    z ∈ (epsteinIdealSubfunctor charOn D).obj (op (U : X.Opens)) ↔
      affineTight charOn D U hU z :=
  localAffineTight_iff_affineTight charOn D U hU z

#print axioms localAffineTightIdeal
#print axioms epsteinIdealSubfunctor_isSheaf
#print axioms epsteinIdealSheaf
#print axioms epsteinIdealSubfunctor_affine_sections

end FRegularity.PaperEpstein
