module

public import FRegularity.Foundations.FRegularity

/-!
# The exact restriction obstruction behind Epstein's example

This does not define Epstein's tight-closure sheaf. It formalizes the obstruction
to the principal-open restriction law already forced by quasi-coherence.
-/

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

namespace FRegularity.PaperEpstein

/-- The two ideal sections and restriction identity forced on a principal open of
an affine scheme by a quasi-coherent ideal sheaf, in ring coordinates. -/
structure BasicOpenIdealSections {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) where
  global : Ideal R
  onBasicOpen : Ideal S
  map_global : global.map f = onBasicOpen

/-- The contradiction uses only the two sectional memberships, not a construction
or coherence theorem for the tight-closure sheaf. -/
theorem no_compatible_tightClosure_sections {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    {p : ℕ} [ExpChar R p] [ExpChar S p] (f : R →+* S)
    (I : Ideal R) (hw : WeaklyFRegular p R) {z : S}
    (hm : memTightClosure p (I.map f) z) (hn : z ∉ I.map f) :
    ¬ ∃ D : BasicOpenIdealSections f,
      (∀ r : R, r ∈ D.global ↔ memTightClosure p I r) ∧
      (∀ s : S, s ∈ D.onBasicOpen ↔ memTightClosure p (I.map f) s) := by
  rintro ⟨D,hR,hS⟩
  have hI : D.global = I :=
    Ideal.ext fun r ↦ (hR r).trans (memTightClosure_iff_mem hw)
  apply hn
  rw [← hI, D.map_global]
  exact (hS z).mpr hm

/-- Changing to the isomorphic actual section rings preserves the obstruction. -/
theorem incompatible_map_after_ring_coordinates {R S R' S' : Type*}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    (f : R →+* S) (g : R' →+* S') (a : R ≃+* R') (b : S ≃+* S')
    (hcomm : b.toRingHom.comp f = g.comp a.toRingHom)
    (I : Ideal R) (J : Ideal S) (hne : I.map f ≠ J) :
    (I.map a.toRingHom).map g ≠ J.map b.toRingHom := by
  intro h
  apply hne
  apply b.idealComapOrderIso.symm.injective
  change (I.map f).map b.toRingHom = J.map b.toRingHom
  rw [Ideal.map_map, hcomm, ← Ideal.map_map]
  exact h

#print axioms no_compatible_tightClosure_sections
#print axioms incompatible_map_after_ring_coordinates

end FRegularity.PaperEpstein
