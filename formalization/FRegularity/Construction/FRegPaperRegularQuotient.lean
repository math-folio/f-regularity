import FRegularity.Construction.FRegPaperPresentation
import FRegularity.GenericFiber.FRegPaperChartCriterion
import FRegularity.TestIdeals.FRegPaperSplinter
import Mathlib.RingTheory.Localization.Algebra

/-!
# Regular-local presentation of the closed ring

Localize the explicit six-generator presentation at the preimage of the
vertex. The source is regular local; the four displayed relations extend
to the entire localized kernel. This is the presentation invoked in
the comparison with splinterness in Section 9.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 520000

namespace FRegularity.PaperRegularQuotient
open PaperPresentation

section General
variable {R S : Type*} [CommRing R] [CommRing S]

theorem primeCompl_image (f : R →+* S) (hf : Function.Surjective f)
    (Q : Ideal S) [Q.IsPrime] : (Q.comap f).primeCompl.map f = Q.primeCompl := by
  ext x
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact hr
  · intro hx
    obtain ⟨r,rfl⟩ := hf x
    exact ⟨r,hx,rfl⟩

theorem kernel_localized (f : R →+* S) (hf : Function.Surjective f)
    (Q : Ideal S) [Q.IsPrime] :
    RingHom.ker (Localization.localRingHom (Q.comap f) Q f rfl) =
      (RingHom.ker f).map (algebraMap R (Localization.AtPrime (Q.comap f))) :=
  IsLocalization.ker_map (S := Localization.AtPrime (Q.comap f)) (Localization.AtPrime Q) f
    (primeCompl_image f hf Q)

def HasLocalizedPresentation (f : R →+* S) (I : Ideal R) (Q : Ideal S) [Q.IsPrime] : Prop :=
  let L := Localization.AtPrime (Q.comap f)
  IsRegularLocalRing L ∧
    Nonempty ((L ⧸ I.map (algebraMap R L)) ≃+* Localization.AtPrime Q)

theorem quotient_localized [IsRegularRing R] (f : R →+* S)
    (hf : Function.Surjective f) (I : Ideal R) (hk : RingHom.ker f = I)
    (Q : Ideal S) [Q.IsPrime] :
    HasLocalizedPresentation f I Q := by
  refine ⟨inferInstance, ?_⟩
  rw [← hk, ← kernel_localized f hf Q]
  exact ⟨RingHom.quotientKerEquivOfSurjective (PaperCharts.local_surjective f hf Q)⟩

end General

/-- Witnessed quotient of an ordinary regular local ring. -/
def IsRegularQuotient (S : Type) [CommRing S] : Prop :=
  ∃ (L : Type) (_ : CommRing L) (_ : IsRegularLocalRing L) (K : Ideal L), Nonempty ((L ⧸ K) ≃+* S)

theorem regular_of_presentation {R S : Type} [CommRing R] [CommRing S]
    {f : R →+* S} {I : Ideal R} {Q : Ideal S} [Q.IsPrime]
    (h : HasLocalizedPresentation f I Q) : IsRegularQuotient (Localization.AtPrime Q) :=
  ⟨Localization.AtPrime (Q.comap f),inferInstance,h.1,_,h.2⟩

section Presentation
variable {A : Type} [CommRing A] [IsLocalRing A] [IsDomain A]
open scoped FRegularity.PaperFreeBasis

theorem presEval_surjective [IsNoetherianRing A]
    (t : A) (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    Function.Surjective (presEval t).toRingHom := by
  intro y
  obtain ⟨x,rfl⟩ := (quotientEval_bijective t ht hm).surjective y
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨w,(quotientEval_mk t w).symm⟩

theorem vertex_presentation [IsRegularRing A]
    (t : A) (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    HasLocalizedPresentation (presEval t).toRingHom (relationIdeal t) (interpolationVertex t) :=
  quotient_localized (presEval t).toRingHom (presEval_surjective t ht hm) (relationIdeal t)
    (ker_presEval_eq t ht hm) (interpolationVertex t)

theorem vertex_regular_quotient [IsRegularRing A]
    (t : A) (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    IsRegularQuotient (InterpolationVertexRing t) :=
  regular_of_presentation (vertex_presentation t ht hm)

end Presentation

theorem closed_regular_quotient (p : ℕ) [Fact p.Prime] :
    IsRegularQuotient (InterpolationClosedRing p) :=
  vertex_regular_quotient (interpolationCoefficientParameter p)
    (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)

end FRegularity.PaperRegularQuotient
