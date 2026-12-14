module

public import FRegularity.Affine.FRegPaperAffineDimension
public import FRegularity.TestIdeals.FRegPaperTestIdealIdentities

/-!
# The weak locus in the local example

Do not confuse the affine counterexample with its local ring: on
the latter, the only closed point is good, even though a generization
of that point is bad.
-/
public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperSplinter
open WeakLocus PrimeSpectrum PaperTests


/-- In a weakly F-regular local domain the unique closed point is good.
If one prime localization is bad the locus is not open. -/
theorem local_locus {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    {p : ℕ} [ExpChar R p] (h : WeaklyFRegular p R)
    (P : Ideal R) [P.IsPrime] [ExpChar (Localization.AtPrime P) p]
    (hb : ¬ WeaklyFRegular p (Localization.AtPrime P)) :
    ¬ IsOpen (locus p R) ∧ closedLocus p R = Set.univ := by
  let m := IsLocalRing.maximalIdeal R
  let q : PrimeSpectrum R := ⟨P,inferInstance⟩
  let o : PrimeSpectrum R := ⟨m,inferInstance⟩
  have ho : o ∈ locus p R := by
    let : IsLocalization.AtPrime R m :=
      IsLocalization.of_le_isUnit (fun _ h ↦ IsLocalRing.notMem_maximalIdeal.mp h)
    let : ExpChar (Localization.AtPrime m) p := expChar_of_injective_algebraMap
      (IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors m)) p
    exact WeakLocus.ofEquiv (p := p)
      (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) R).toRingEquiv h
  have hs := (le_iff_specializes q o).mp (IsLocalRing.le_maximalIdeal_of_isPrime P)
  refine ⟨fun hO ↦ hb (hs.mem_open hO ho), ?_⟩
  apply Set.eq_univ_of_forall
  rintro ⟨Q,hQ⟩
  have hmax := (isClosed_singleton_iff_isMaximal Q).mp hQ
  have he : Q = o := PrimeSpectrum.ext (hmax.eq_of_le
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (IsLocalRing.le_maximalIdeal hmax.ne_top))
  change Q ∈ locus p R
  exact he.symm ▸ ho

theorem closed_vertex_locus (p : ℕ) [Fact p.Prime] :
    ¬ IsOpen (locus p (InterpolationClosedRing p)) ∧
      closedLocus p (InterpolationClosedRing p) = Set.univ := by
  obtain ⟨e,_,_,_,_,h⟩ := generic_failure.{0} p
  exact local_locus (R := InterpolationClosedRing p) (interpolationClosedRing_weaklyFRegular p)
    (vertexPrime (interpolationCoefficientParameter p)) h


/-- For a local ring, a unit positive coefficient hull for every nonzero
input produces a single splitting for each such input. -/
theorem strong_of_hulls {S : Type*} [CommRing S] [IsLocalRing S]
    {p : ℕ} [ExpChar S p]
    (hall : ∀ d : S, d ≠ 0 → coefficientHull p 1 d = ⊤) :
    StronglyFRegular p S := by
  intro d hd
  have he : ∃ e ≥ 1, ∃ φ : S →+ S, IsFrobeniusInverseLinear p e φ ∧
      ∃ a : S, IsUnit (φ (d * a)) := by
    by_contra! hn
    have h : coefficientHull p 1 d ≤ IsLocalRing.maximalIdeal S := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e,he,φ,hφ,a,rfl⟩
      exact hn e he φ hφ a
    rw [hall d hd] at h
    exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_unique h)
  obtain ⟨e,he,φ,hφ,a,u,hu⟩ := he
  let b : S := ↑u⁻¹
  refine ⟨e, he, (AddMonoidHom.mulLeft b).comp (φ.comp (AddMonoidHom.mulLeft a)), ?_, ?_⟩
  · intro r z
    change b * φ (a * (r ^ (p ^ e) * z)) = r * (b * φ (a * z))
    rw [mul_left_comm a, hφ, smul_eq_mul, mul_left_comm b]
  · change b * φ (a * d) = 1
    rw [mul_comm a, ← hu]
    simp [b]

/-- All positive cofinal coefficient hulls become the unit ideal
on a localization that inverts a member of the section prime. -/
theorem hulls_off_vertex (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] [Algebra (InterpolationClosedRing p) S] [ExpChar S p]
    (M : Submonoid (InterpolationClosedRing p)) [IsLocalization M S]
    (hi : Function.Injective (algebraMap (InterpolationClosedRing p) S))
    (hm : ∃ m : M, m.val ∈ vertexPrime (interpolationCoefficientParameter p))
    (N : ℕ) (d : S) (hd : d ≠ 0) :
    coefficientHull p N d = ⊤ := by
  have hn : coefficientHull p N d ≠ ⊥ := by
    refine coefficientHull_nonzero_of_splitOne ?_ N hd
    intro e
    have hq : 0 < p ^ e := Nat.pow_pos (Fact.out : p.Prime).pos
    obtain ⟨φ,hφ,h⟩ := interpolationClosedRing_exact_traceSections p e 0 hq
    have h1 : φ 1 = 1 := by simpa using h 0 hq
    refine ⟨localizeFrobeniusInverseLinear (S := S) (M := M) hφ,
      isFrobeniusInverseLinear_localize (S := S) (M := M) hφ, ?_⟩
    simpa only [map_one, h1] using localizeFrobeniusInverseLinear_algebraMap
      (S := S) (M := M) hφ (1 : InterpolationClosedRing p)
  have hle := bigTestIntersection_le hn (compatible_coefficientHull N d)
  rw [localized_big_test_exact p M hi] at hle
  obtain ⟨m,hm⟩ := hm
  exact Ideal.eq_top_of_isUnit_mem _ (hle (Ideal.mem_map_of_mem _ hm))
    (IsLocalization.map_units S m)


/-- The splitting locus, with characteristic inherited from the domain. -/
@[expose] def strongLocus (p : ℕ) (R : Type) [CommRing R] [IsDomain R] [ExpChar R p] :
    Set (PrimeSpectrum R) :=
  { Q | letI : ExpChar (Localization.AtPrime Q.asIdeal) p :=
          expChar_of_injective_algebraMap (IsLocalization.injective _
            (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)) p
        StronglyFRegular p (Localization.AtPrime Q.asIdeal) }

theorem local_of_hulls {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [ExpChar R p]
    (Q : PrimeSpectrum R) (P : Ideal R) (ho : ¬ P ≤ Q.asIdeal)
    (ha : ∀ {S : Type} [CommRing S] [Algebra R S] [ExpChar S p]
      (M : Submonoid R) [IsLocalization M S],
      Function.Injective (algebraMap R S) → (∃ m : M, m.val ∈ P) →
      ∀ (N : ℕ) (d : S), d ≠ 0 → coefficientHull p N d = ⊤) :
    Q ∈ locus p R ∧ Q ∈ strongLocus p R := by
  let S := Localization.AtPrime Q.asIdeal
  have hi := IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)
  let : ExpChar S p := expChar_of_injective_algebraMap hi p
  obtain ⟨x,hx,hQ⟩ := Set.not_subset.mp ho
  have hh := ha Q.asIdeal.primeCompl hi ⟨⟨x,hQ⟩,hx⟩
  refine ⟨?_, strong_of_hulls (hh 1)⟩
  change WeaklyFRegular p S
  intro I z hz
  obtain ⟨d,hd,N,h⟩ := hz
  have hle := coefficientHull_le_colon h
  rw [hh N d hd] at hle
  have ho := hle (show (1:S) ∈ (⊤ : Ideal S) from Submodule.mem_top)
  simpa only [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] using ho

/-- Both splitting and tight closure properties off the section,
without using smoothness as a hypothesis. -/
theorem off_vertex (p : ℕ) [Fact p.Prime]
    (Q : PrimeSpectrum (InterpolationClosedRing p))
    (ho : ¬ vertexPrime (interpolationCoefficientParameter p) ≤ Q.asIdeal) :
    Q ∈ locus p (InterpolationClosedRing p) ∧ Q ∈ strongLocus p (InterpolationClosedRing p) :=
  local_of_hulls (R := InterpolationClosedRing p) Q (vertexPrime (interpolationCoefficientParameter p)) ho (fun {S} _ _ _ M _ hi hm ↦ hulls_off_vertex p (S := S) M hi hm)

theorem strict_specialization_aux {R : Type} [CommRing R] [IsLocalRing R]
    (h4 : ringKrullDim R = 4)
    (P : Ideal R) [P.IsPrime] (h3 : P.height = 3)
    (Q : PrimeSpectrum R) (hs : P < Q.asIdeal) :
    Q.asIdeal = IsLocalRing.maximalIdeal R := by
  have lo := Ideal.height_add_one_le_of_lt_of_isPrime hs
  rw [h3] at lo
  let m := IsLocalRing.maximalIdeal R
  have le : Q.asIdeal ≤ m := IsLocalRing.le_maximalIdeal_of_isPrime Q.asIdeal
  by_contra h
  have lo' : (5 : ENat) ≤ m.height := by
    have inc := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne le h)
    exact (show (5 : ENat) = 3+1+1 by norm_num).le.trans ((add_le_add_left lo 1).trans inc)
  have up : m.height ≤ (4 : ENat) := by
    have he := m.height_le_ringKrullDim_of_isPrime
    rw [h4] at he
    apply WithBot.coe_le_coe.mp
    simpa using he
  exact (by norm_num : ¬ (5 : ENat) ≤ 4) (lo'.trans up)

/-- A strict specialization of the height-three section in the
four-dimensional local spectrum is the closed point. -/
theorem strict_specialization (p : ℕ) [Fact p.Prime]
    (Q : PrimeSpectrum (InterpolationClosedRing p))
    (hs : vertexPrime (interpolationCoefficientParameter p) < Q.asIdeal) :
    Q.asIdeal = IsLocalRing.maximalIdeal (InterpolationClosedRing p) :=
  strict_specialization_aux (R := InterpolationClosedRing p) (closed_dimension p)
    (vertexPrime (interpolationCoefficientParameter p))
    (vertexPrime_height (interpolationCoefficientParameter_ne_zero p)) Q hs

/-- Exact local weak locus: the generic point of the vertex section
is the only exception, not the whole section. -/
theorem closed_vertex_locus_exact (p : ℕ) [Fact p.Prime]
    (Q : PrimeSpectrum (InterpolationClosedRing p)) :
    Q ∈ locus p (InterpolationClosedRing p) ↔
      Q.asIdeal ≠ vertexPrime (interpolationCoefficientParameter p) := by
  constructor
  · rintro h hQ
    obtain ⟨_,_,_,_,_,hb⟩ := generic_failure.{0} p
    have he : Q = ⟨vertexPrime (interpolationCoefficientParameter p), inferInstance⟩ :=
      PrimeSpectrum.ext hQ
    rw [he] at h
    exact hb h
  · intro h
    by_cases hq : vertexPrime (interpolationCoefficientParameter p) ≤ Q.asIdeal
    · have he := strict_specialization p Q (lt_of_le_of_ne hq h.symm)
      have hc : IsClosed {Q} := (isClosed_singleton_iff_isMaximal Q).mpr
        (he.symm ▸ IsLocalRing.maximalIdeal.isMaximal _)
      have : (⟨Q,hc⟩ : closedPoints _) ∈ closedLocus p (InterpolationClosedRing p) := by
        rw [(closed_vertex_locus p).2]
        exact Set.mem_univ _
      exact this
    · exact (off_vertex p Q hq).1


/-- A splitting for every nonzero input pushes one into the least
nonzero compatible ideal, if the latter exists. -/
theorem strong_big {S : Type*} [CommRing S] {p : ℕ} [ExpChar S p]
    (h : StronglyFRegular p S) : bigTestIntersection p S = ⊤ := by
  rw [Ideal.eq_top_iff_one, bigTestIntersection, Submodule.mem_sInf]
  rintro H ⟨hn,hc⟩
  obtain ⟨d,hd,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨e,he,φ,hφ,h1⟩ := h d hne
  rw [← h1]
  exact hc e he φ hφ d hd

theorem local_strong_avoids {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [ExpChar R p]
    (Q : PrimeSpectrum R) (P : Ideal R)
    (ha : ∀ {S : Type} [CommRing S] [Algebra R S] [ExpChar S p]
      (M : Submonoid R) [IsLocalization M S],
      Function.Injective (algebraMap R S) → bigTestIntersection p S = P.map (algebraMap R S))
    (h : Q ∈ strongLocus p R) : ¬ P ≤ Q.asIdeal := by
  let S := Localization.AtPrime Q.asIdeal
  have hi := IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)
  let : ExpChar S p := expChar_of_injective_algebraMap hi p
  intro hp
  have he := strong_big (S := S) (p := p) h
  rw [ha Q.asIdeal.primeCompl hi] at he
  have hle := Ideal.map_mono (f := algebraMap R S) hp
  rw [he, Localization.AtPrime.map_eq_maximalIdeal] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_unique hle)

set_option maxHeartbeats 550000 in
/-- In contrast the entire section is missing from the strong locus. -/
theorem closed_vertex_strong_locus_exact (p : ℕ) [Fact p.Prime]
    (Q : PrimeSpectrum (InterpolationClosedRing p)) :
    Q ∈ strongLocus p (InterpolationClosedRing p) ↔
      ¬ vertexPrime (interpolationCoefficientParameter p) ≤ Q.asIdeal :=
  ⟨by
     apply local_strong_avoids (R := InterpolationClosedRing p) (p := p) Q
       (vertexPrime (interpolationCoefficientParameter p))
     intro S _ _ _ M _ hi
     exact localized_big_test_exact p (S := S) M hi,
   fun h ↦ (off_vertex p Q h).2⟩

end FRegularity.PaperSplinter
