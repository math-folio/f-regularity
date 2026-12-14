module

public import FRegularity.GenericFiber.FRegPaperGenericOpenCharts
public import FRegularity.Localization.FRegPaperLocalLocus

/-!
# The two F-regular loci on the principal open

The direct splitting computation on R supplies the strong F-regularity
asserted for the regular stalks of E in Section 9. We transfer between
stalks via their isomorphism, without localizing weak F-regularity of a
nonlocal ring.
-/

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

namespace FRegularity.PaperCharts
open PaperSplinter WeakLocus

section General
variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ} [ExpChar R p] [ExpChar S p]

theorem strong_conjugate (f : R ≃+* S) (h : StronglyFRegular p R) : StronglyFRegular p S := by
  intro x hx
  obtain ⟨e,he,φ,hφ,h1⟩ := h (f.symm x) ((map_ne_zero_iff f.symm f.symm.injective).mpr hx)
  refine ⟨e,he,f.toAddMonoidHom.comp (φ.comp f.symm.toAddMonoidHom),?_,?_⟩
  · intro a b
    change f (φ (f.symm (a^(p^e)*b))) = a * f (φ (f.symm b))
    rw [map_mul,map_pow,hφ,smul_eq_mul,map_mul,f.apply_symm_apply]
  · change f (φ (f.symm x)) = 1
    rw [h1,map_one]

variable [IsDomain R] [IsDomain S] [Algebra R S]

theorem stalks_localization (M : Submonoid R) [IsLocalization M S]
    (Q : PrimeSpectrum S) :
    let P := PrimeSpectrum.comap (algebraMap R S) Q
    (Q ∈ locus p S ↔ P ∈ locus p R) ∧ (Q ∈ strongLocus p S ↔ P ∈ strongLocus p R) := by
  let P := PrimeSpectrum.comap (algebraMap R S) Q
  let U := Localization.AtPrime P.asIdeal
  let V := Localization.AtPrime Q.asIdeal
  let : ExpChar U p := expChar_of_injective_algebraMap
    (IsLocalization.injective U (Ideal.primeCompl_le_nonZeroDivisors P.asIdeal)) p
  let : ExpChar V p := expChar_of_injective_algebraMap
    (IsLocalization.injective V (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)) p
  have : IsLocalization.AtPrime V P.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M V Q.asIdeal
  let f := (IsLocalization.algEquiv P.asIdeal.primeCompl U V).toRingEquiv
  exact ⟨⟨WeakLocus.ofEquiv (p := p) f,WeakLocus.ofEquiv (p := p) f.symm⟩,
    ⟨strong_conjugate (p := p) f.symm,strong_conjugate (p := p) f⟩⟩

theorem loci_at_maximal_image (M : Submonoid R) [IsLocalization M S]
    (P : Ideal R) [P.IsPrime] (hP : (P.map (algebraMap R S)).IsMaximal)
    (hw : ∀ q : PrimeSpectrum R, q ∈ locus p R ↔ q.asIdeal ≠ P)
    (hs : ∀ q : PrimeSpectrum R, q ∈ strongLocus p R ↔ ¬ P ≤ q.asIdeal)
    (Q : PrimeSpectrum S) :
    (Q ∈ locus p S ↔ Q.asIdeal ≠ P.map (algebraMap R S)) ∧
      (Q ∈ strongLocus p S ↔ Q.asIdeal ≠ P.map (algebraMap R S)) := by
  let f := algebraMap R S
  have hd : Disjoint (M : Set R) (P : Set R) := by
    apply Set.disjoint_left.mpr
    exact fun x hx h ↦ hP.ne_top ((P.map f).eq_top_of_isUnit_mem
      (Ideal.mem_map_of_mem f h) (IsLocalization.map_units S ⟨x,hx⟩))
  let q := PrimeSpectrum.comap f Q
  have he : q.asIdeal = P ↔ Q.asIdeal = P.map f := by
    change Q.asIdeal.comap f = P ↔ _
    constructor
    · intro h
      rw [← h]
      exact (IsLocalization.map_under M S Q.asIdeal).symm
    · intro h
      rw [h]
      exact IsLocalization.under_map_of_isPrime_disjoint M S (inferInstance : P.IsPrime) hd
  have hl : P ≤ q.asIdeal ↔ Q.asIdeal = P.map f := by
    change P ≤ Q.asIdeal.comap f ↔ _
    rw [← Ideal.map_le_iff_le_comap]
    exact ⟨fun h ↦ (hP.eq_of_le Q.isPrime.ne_top h).symm,fun h ↦ h.ge⟩
  obtain ⟨h1,h2⟩ := stalks_localization (p := p) M Q
  exact ⟨h1.trans ((hw q).trans he.not), h2.trans ((hs q).trans hl.not)⟩

end General

/-- Equality of the two F-regular loci after localizing away
from the closed-point parameter. -/
@[expose] def PuncturedLoci (S : Type) [CommRing S] [IsDomain S]
    (p : ℕ) [ExpChar S p] (V : Ideal S) : Prop :=
  ∀ Q : PrimeSpectrum S,
    (Q ∈ locus p S ↔ Q.asIdeal ≠ V) ∧ (Q ∈ strongLocus p S ↔ Q.asIdeal ≠ V)

/-- Uniform corollary for any presentation of the open ring as a
localization in which the section ideal becomes maximal. -/
@[expose] def OpenTransfer (R : Type) [CommRing R] (p : ℕ) (P : Ideal R) : Prop :=
  ∀ (S : Type) [CommRing S] [IsDomain S] [Algebra R S] [ExpChar S p]
    (M : Submonoid R) [IsLocalization M S],
    (P.map (algebraMap R S)).IsMaximal → PuncturedLoci S p (P.map (algebraMap R S))

theorem of_loci {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [ExpChar R p]
    (P : Ideal R) [P.IsPrime]
    (hw : ∀ q : PrimeSpectrum R, q ∈ locus p R ↔ q.asIdeal ≠ P)
    (hs : ∀ q : PrimeSpectrum R, q ∈ strongLocus p R ↔ ¬ P ≤ q.asIdeal) :
    OpenTransfer R p P := by
  intro S _ _ _ _ M _ hP
  exact loci_at_maximal_image M P hP hw hs

set_option maxHeartbeats 1550000 in
theorem transfer_closed (p : ℕ) [Fact p.Prime] :
    OpenTransfer (InterpolationClosedRing p) p (vertexPrime (interpolationCoefficientParameter p)) :=
  of_loci _ (closed_vertex_locus_exact p) (closed_vertex_strong_locus_exact p)

theorem open_domain (p : ℕ) [Fact p.Prime] :
    IsDomain (InterpolationParameterLocalization p) :=
  IsLocalization.Away.isDomain _
    (interpolationVertexParameter_ne_zero (interpolationCoefficientParameter_ne_zero p))

attribute [local instance] open_domain

set_option maxHeartbeats 190000 in
theorem open_exact_loci (p : ℕ) [Fact p.Prime] :
    PuncturedLoci (InterpolationParameterLocalization p) p
      ((vertexPrime (interpolationCoefficientParameter p)).map
        (algebraMap (InterpolationClosedRing p) (InterpolationParameterLocalization p))) :=
  transfer_closed p (InterpolationParameterLocalization p)
    (Submonoid.powers (interpolationVertexParameter (interpolationCoefficientParameter p)))
    (open_regular_away p).1

end FRegularity.PaperCharts
