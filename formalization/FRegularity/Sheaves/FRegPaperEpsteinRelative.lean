module

public import FRegularity.Sheaves.FRegPaperEpsteinGluing

/-!
# Tight-closure membership on a covered principal open

The covers are taken in the original spectrum, but the tests are in the
actual localization. This is not an ideal-sheaf construction.
-/

public section
set_option autoImplicit false
set_option warningAsError true

open TopologicalSpace

namespace FRegularity.PaperEpstein

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {t : R} [IsLocalization.Away t S]

/-- A cover of the principal open in the original spectrum is a cover by the
mapped basic opens in the spectrum of the actual localization. -/
theorem basicOpen_cover_away_iff {ι : Type*} (f : ι → R) :
    (⨆ i, PrimeSpectrum.basicOpen (algebraMap R S (f i))) = ⊤ ↔
      PrimeSpectrum.basicOpen t ≤ ⨆ i, PrimeSpectrum.basicOpen (f i) := by
  let g := algebraMap R S
  have hmem (i : ι) (Q : PrimeSpectrum S) :
      Q ∈ PrimeSpectrum.basicOpen (g (f i)) ↔
        PrimeSpectrum.comap g Q ∈ PrimeSpectrum.basicOpen (f i) := Iff.rfl
  have hr : Set.range (PrimeSpectrum.comap g) =
      (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range S t
  constructor
  · intro hc P hP
    have hm : P ∈ Set.range (PrimeSpectrum.comap g) := hr.symm ▸ hP
    obtain ⟨Q,rfl⟩ := hm
    have hQ : Q ∈ ⨆ i, PrimeSpectrum.basicOpen (g (f i)) := hc.symm ▸ Opens.mem_top Q
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hQ
    exact Opens.mem_iSup.mpr ⟨i,(hmem i Q).mp hi⟩
  · intro hc
    apply top_unique
    intro Q _
    have hQ : PrimeSpectrum.comap g Q ∈ PrimeSpectrum.basicOpen t := by
      change PrimeSpectrum.comap g Q ∈ (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum R))
      rw [← hr]
      exact Set.mem_range_self Q
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hc hQ)
    exact Opens.mem_iSup.mpr ⟨i,(hmem i Q).mpr hi⟩

variable [IsDomain S] {p : ℕ} [ExpChar S p]

/-- Relative finite-cover detection of tight closure for a section already
in the ring of the original principal open. -/
theorem memTightClosure_iff_relative_finite_basicOpen
    {ι : Type*} [Fintype ι] (f : ι → R) (hn : ∀ i, algebraMap R S (f i) ≠ 0)
    (hcover : PrimeSpectrum.basicOpen t ≤ ⨆ i, PrimeSpectrum.basicOpen (f i))
    (J : Ideal S) (z : S) :
    memTightClosure p J z ↔ ∀ i, onPrincipal (p := p) (algebraMap R S (f i)) (hn i) J z :=
  memTightClosure_iff_finite_basicOpen
    (fun i ↦ algebraMap R S (f i)) hn
    ((basicOpen_cover_away_iff (S := S) (t := t) f).mpr hcover) J z

/-- Generators of relative basic opens on which the section passes the
ordinary localized tight-closure test. -/
@[expose] def relativeTightGenerators (J : Ideal S) (z : S) : Set R :=
  (algebraMap R S) ⁻¹' principalTightGenerators (p := p) J z

/-- Detection on an arbitrary number of relative basic opens. -/
theorem memTightClosure_iff_cover_by_relativeTightGenerators (J : Ideal S) (z : S) :
    memTightClosure p J z ↔
      PrimeSpectrum.basicOpen t ≤
        ⨆ f ∈ relativeTightGenerators (R := R) (p := p) J z, PrimeSpectrum.basicOpen f := by
  let g := algebraMap R S
  let good := relativeTightGenerators (R := R) (p := p) J z
  constructor
  · intro hz
    have h1 : (1 : R) ∈ good := by
      change g 1 ∈ principalTightGenerators (p := p) J z
      rw [map_one]
      exact ⟨one_ne_zero,onPrincipal_of_memTightClosure one_ne_zero hz⟩
    have hle : PrimeSpectrum.basicOpen (1 : R) ≤
        ⨆ f ∈ good, PrimeSpectrum.basicOpen f :=
      le_iSup_of_le 1 (le_iSup (fun _ : (1 : R) ∈ good ↦ PrimeSpectrum.basicOpen (1 : R)) h1)
    rw [PrimeSpectrum.basicOpen_one] at hle
    exact le_top.trans hle
  · intro hc
    let f : good → R := Subtype.val
    have hc' : PrimeSpectrum.basicOpen t ≤ ⨆ i, PrimeSpectrum.basicOpen (f i) := by
      refine hc.trans (iSup_le fun a ↦ iSup_le fun ha ↦ ?_)
      exact le_iSup (fun i : good ↦ PrimeSpectrum.basicOpen (f i)) ⟨a,ha⟩
    have hloc := (basicOpen_cover_away_iff (S := S) (t := t) f).mpr hc'
    apply (memTightClosure_iff_cover_by_principalTightGenerators J z).mpr
    apply top_unique
    refine hloc.symm.le.trans (iSup_le fun i ↦ ?_)
    exact le_iSup_of_le (g (f i)) (le_iSup
      (fun _ : g (f i) ∈ principalTightGenerators (p := p) J z ↦ PrimeSpectrum.basicOpen (g (f i)))
      i.prop)

#print axioms basicOpen_cover_away_iff
#print axioms memTightClosure_iff_relative_finite_basicOpen
#print axioms memTightClosure_iff_cover_by_relativeTightGenerators

/-- Tight closure in transported ring coordinates agrees with the intrinsic
tight-closure test of the target ring. -/
theorem memTightClosure_map_ringEquiv_iff {R S : Type*}
    [CommRing R] [CommRing S] {p : ℕ} [ExpChar R p] [ExpChar S p]
    (e : R ≃+* S) (I : Ideal R) (z : R) :
    memTightClosure p (I.map e.toRingHom) (e z) ↔ memTightClosure p I z := by
  refine ⟨?_, map_memTightClosure_paper e.toRingHom e.injective⟩
  intro hz
  have h := map_memTightClosure_paper e.symm.toRingHom e.symm.injective hz
  have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
    RingHom.ext e.symm_apply_apply
  change memTightClosure p ((I.map e.toRingHom).map e.symm.toRingHom) (e.symm (e z)) at h
  rwa [Ideal.map_map, he, Ideal.map_id, RingEquiv.symm_apply_apply] at h

#print axioms memTightClosure_map_ringEquiv_iff

end FRegularity.PaperEpstein
