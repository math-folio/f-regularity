module

public import FRegularity.Sheaves.FRegPaperEpsteinRelative
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# The local-affine tight-closure predicate on an integral scheme

Input ideal data is the original quasi-coherent ideal, not its closure.
This module proves ordinary tight-closure membership on each nonempty
affine open from the authentic pointwise affine-neighborhood predicate.
-/

public section
set_option autoImplicit false
set_option warningAsError true

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace FRegularity.PaperEpstein

universe u

variable {X : Scheme.{u}}

/-- The section restriction as a ring homomorphism. -/
@[expose] def sectionRestrict {U V : X.Opens} (h : U ≤ V) : Γ(X,V) →+* Γ(X,U) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem sectionRestrict_self {U : X.Opens} (z : Γ(X,U)) :
    sectionRestrict (X := X) (le_refl U) z = z := by
  simp [sectionRestrict]

theorem sectionRestrict_comp_apply {U V W : X.Opens} (h : U ≤ V) (k : V ≤ W)
    (z : Γ(X,W)) :
    sectionRestrict (X := X) h (sectionRestrict (X := X) k z) =
      sectionRestrict (X := X) (h.trans k) z := by
  change ((sectionRestrict h).comp (sectionRestrict k)) z = _
  simp only [sectionRestrict, ← CommRingCat.hom_comp, ← Functor.map_comp]; rfl

theorem exists_affine_neighborhood {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ V : X.affineOpens, (V : X.Opens) ≤ U ∧ x ∈ (V : X.Opens) := by
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact ⟨⟨V,hV⟩,hVU,hxV⟩

variable {p : ℕ}
variable (charOn : ∀ U : X.Opens, Nonempty U → ExpChar Γ(X,U) p)
variable (D : X.IdealSheafData)

/-- The ordinary tight closure of the prescribed ideal on an affine open. -/
@[expose] def affineTight (U : X.affineOpens) (hU : Nonempty (U : X.Opens))
    (z : Γ(X,U)) : Prop :=
  let := charOn (U : X.Opens) hU
  memTightClosure p (D.ideal U) z

/-- Epstein's pointwise local-affine predicate in the integral ideal case. -/
@[expose] def localAffineTight (U : X.Opens) (z : Γ(X,U)) : Prop :=
  ∀ x ∈ U, ∃ (V : X.affineOpens) (hVU : (V : X.Opens) ≤ U)
    (hx : x ∈ (V : X.Opens)),
    affineTight charOn D V ⟨⟨x,hx⟩⟩ (sectionRestrict hVU z)

variable [IsIntegral X]

set_option backward.isDefEq.respectTransparency false in
theorem affineTight_restrict {U V : X.affineOpens} (h : U ≤ V)
    (hU : Nonempty (U : X.Opens)) (hV : Nonempty (V : X.Opens))
    {z : Γ(X,V)} (hz : affineTight charOn D V hV z) :
    affineTight charOn D U hU (sectionRestrict h z) := by
  let := hU
  let := charOn (U : X.Opens) hU
  let := charOn (V : X.Opens) hV
  have hj : Function.Injective (sectionRestrict (X := X) h) :=
    map_injective_of_isIntegral X (homOfLE h)
  change memTightClosure p (D.ideal V) z at hz
  change memTightClosure p (D.ideal U) (sectionRestrict h z)
  rw [← D.map_ideal h]
  exact map_memTightClosure_paper (sectionRestrict h) hj hz

set_option backward.isDefEq.respectTransparency false in
theorem localAffineTight_restrict {U V : X.Opens} (h : U ≤ V) {z : Γ(X,V)}
    (hz : localAffineTight charOn D V z) :
    localAffineTight charOn D U (sectionRestrict h z) := by
  intro x hx
  obtain ⟨W,hWV,hxW,ht⟩ := hz x (h hx)
  obtain ⟨Z,hZi,hxZ⟩ := exists_affine_neighborhood (show x ∈ (W : X.Opens) ⊓ U from ⟨hxW,hx⟩)
  have hZW : Z ≤ W := hZi.trans inf_le_left
  have hZU : (Z : X.Opens) ≤ U := hZi.trans inf_le_right
  refine ⟨Z,hZU,hxZ,?_⟩
  have hT := affineTight_restrict charOn D hZW ⟨⟨x,hxZ⟩⟩ ⟨⟨x,hxW⟩⟩ ht
  rw [sectionRestrict_comp_apply] at hT ⊢
  exact hT

set_option backward.isDefEq.respectTransparency false in
theorem affineTight_basicOpen_iff
    (U : X.affineOpens) (hU : Nonempty (U : X.Opens))
    (f : Γ(X,U)) (hf : f ≠ 0) (hV : Nonempty (X.affineBasicOpen f : X.Opens))
    (z : Γ(X,U)) :
    letI : Nonempty (U : X.Opens) := hU
    letI := charOn (U : X.Opens) hU
    affineTight charOn D (X.affineBasicOpen f) hV (sectionRestrict (X.basicOpen_le f) z) ↔
      onPrincipal (p := p) f hf (D.ideal U) z := by
  let := hU
  let := hV
  let := charOn (U : X.Opens) hU
  let := charOn (X.affineBasicOpen f : X.Opens) hV
  let V := X.affineBasicOpen f
  let A := Γ(X,U)
  let B := Γ(X,V)
  let T := Localization.Away f
  let q : A →+* B := sectionRestrict (X.basicOpen_le f)
  let : Algebra A B := q.toAlgebra
  let : IsLocalization.Away f B := U.2.isLocalization_basicOpen f
  let g := algebraMap A T
  let b : T ≃ₐ[A] B := IsLocalization.algEquiv (Submonoid.powers f) T B
  let : ExpChar T p := expChar_of_injective_algebraMap
    (IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hf)) p
  have hq : b.toRingEquiv.toRingHom.comp g = q := RingHom.ext b.commutes
  have he := memTightClosure_map_ringEquiv_iff
    (p := p) b.toRingEquiv ((D.ideal U).map g) (g z)
  change memTightClosure p (((D.ideal U).map g).map b.toRingEquiv.toRingHom) (b (g z)) ↔
    memTightClosure p ((D.ideal U).map g) (g z) at he
  have hbz : b (g z) = q z := DFunLike.congr_fun hq z
  have hi : (D.ideal U).map q = D.ideal V := D.map_ideal_basicOpen U f
  rw [Ideal.map_map,hq,hbz,hi] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- An actual affine section passes the local-affine test exactly when it
passes the ordinary tight-closure test in the section ring itself. -/
theorem localAffineTight_iff_affineTight (U : X.affineOpens)
    (hU : Nonempty (U : X.Opens)) (z : Γ(X,U)) :
    localAffineTight charOn D (U : X.Opens) z ↔ affineTight charOn D U hU z := by
  let := hU
  let := charOn (U : X.Opens) hU
  constructor
  · intro hz
    change memTightClosure p (D.ideal U) z
    apply (memTightClosure_iff_span_principalTightGenerators (D.ideal U) z).mpr
    apply (U.2.iSup_basicOpen_eq_self_iff).mp
    apply le_antisymm
    · exact iSup_le fun f ↦ X.basicOpen_le f.val
    · intro x hx
      obtain ⟨V,hVU,hxV,ht⟩ := hz x hx
      obtain ⟨f,hfV,hxf⟩ := U.2.exists_basicOpen_le (⟨x,hxV⟩ : (V : X.Opens)) hx
      have hf : f ≠ 0 := by
        intro h0
        simp only [h0,Scheme.basicOpen_zero,Opens.mem_bot] at hxf
      let W := X.affineBasicOpen f
      let hnW : Nonempty (W : X.Opens) := ⟨⟨x,hxf⟩⟩
      have hWV : W ≤ V := hfV
      have hres := affineTight_restrict charOn D hWV hnW ⟨⟨x,hxV⟩⟩ ht
      rw [sectionRestrict_comp_apply] at hres
      have H := (affineTight_basicOpen_iff charOn D U hU f hf hnW z).mp hres
      have hg : f ∈ principalTightGenerators (p := p) (D.ideal U) z := ⟨hf,H⟩
      exact Opens.mem_iSup.mpr ⟨⟨f,hg⟩,hxf⟩
  · intro hz x hx
    refine ⟨U,le_rfl,hx,?_⟩
    rwa [sectionRestrict_self]

#print axioms sectionRestrict_comp_apply
#print axioms affineTight_restrict
#print axioms localAffineTight_restrict
#print axioms affineTight_basicOpen_iff
#print axioms localAffineTight_iff_affineTight

end FRegularity.PaperEpstein
