module

public import FRegularity.Localization.FRegPaperQuotient
public import Mathlib.RingTheory.Ideal.Colon

/-! Prime compatibility of the positive-degree ideal of the F-regularity example. -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperAudit

open MvPolynomial

theorem compatible_of_torsion_witness {R : Type*} [CommRing R] {p e : ℕ}
    [ExpChar R p] {P I : Ideal R} [P.IsPrime] {t x : R} (ht : t ∉ P)
    (han : ∀ y : R, x * y ∈ I → y ∈ P)
    (hpow : ∀ d ∈ P, ∃ n : ℕ, t ^ n * d * x ^ (p ^ e) ∈ frobeniusPower p e I)
    {φ : R →+ R} (hφ : IsFrobeniusInverseLinear p e φ) {d : R} (hd : d ∈ P) :
    φ d ∈ P := by
  obtain ⟨n, hn⟩ := hpow d hd
  have hle : n ≤ n * p ^ e := Nat.le_mul_of_pos_right n (expChar_pow_pos R p e)
  have hexp : t ^ (n * p ^ e) = t ^ (n * p ^ e - n) * t ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hmul : (t ^ n * x) ^ (p ^ e) * d =
      t ^ (n * p ^ e - n) * (t ^ n * d * x ^ (p ^ e)) := by
    simp only [mul_pow, ← pow_mul, hexp, mul_assoc, mul_left_comm, mul_comm]
  have hin : (t ^ n * x) ^ (p ^ e) * d ∈ frobeniusPower p e I :=
    hmul ▸ (frobeniusPower p e I).mul_mem_left _ hn
  have hmem : φ ((t ^ n * x) ^ (p ^ e) * d) ∈ I := by
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using
      mem_map_of_mem_frobeniusPower hφ hin
  rw [hφ, smul_eq_mul] at hmem
  have hp : t ^ n * φ d ∈ P := han _ (by simpa only [mul_assoc, mul_left_comm] using hmem)
  exact (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hp).resolve_left
    (fun hh ↦ ht (Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› n hh))



theorem ker_le_of_adjoin {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (f : B →+* A) (hf : ∀ a, f (algebraMap A B a) = a)
    {G : Set B} (hg : Algebra.adjoin A G = ⊤) (hg0 : ∀ r ∈ G, f r = 0)
    (L : Ideal B) (hL : G ⊆ (L : Set B)) : RingHom.ker f ≤ L := by
  intro z hz
  have hh : z - algebraMap A B (f z) ∈ L := by
    refine Algebra.adjoin_induction (p := fun r _ ↦ r - algebraMap A B (f r) ∈ L)
      ?_ ?_ ?_ ?_ (hg.symm ▸ (show z ∈ (⊤ : Subalgebra A B) by simp))
    · intro r hr
      simpa only [hg0 r hr, map_zero, sub_zero] using (show r ∈ L from hL hr)
    · intro a
      rw [hf, sub_self]
      exact L.zero_mem
    · intro u v _ _ hu hv
      simp only [map_add]
      rw [show u + v - (algebraMap A B (f u) + algebraMap A B (f v)) =
        (u - algebraMap A B (f u)) + (v - algebraMap A B (f v)) by ring]
      exact L.add_mem hu hv
    · intro u v _ _ hu hv
      simp only [map_mul]
      rw [show u * v - (algebraMap A B (f u) * algebraMap A B (f v)) =
        u * (v - algebraMap A B (f v)) + (u - algebraMap A B (f u)) * algebraMap A B (f v) by ring]
      exact L.add_mem (L.mul_mem_left _ hv) (L.mul_mem_right _ hu)
  simpa only [RingHom.mem_ker.mp hz, map_zero, sub_zero] using hh

theorem fiber_one_mul_witness_pow {K : Type*} [Field K] {p e : ℕ} [ExpChar K p]
    {t : K} (ht : t ≠ 0) {g : interpolationAlgebra t}
    (hg : (g : InterpolationPolynomialRing K) ∈ interpolationPiece t 1) :
    g * (fiberLargeGenerator t 0 ^ 2) ^ (p ^ e) ∈ frobeniusPower p e (fiberIdeal t) := by
  apply fiber_generic_piece_mem_frobeniusPower ht e
  have h := interpolationPiece_mul hg
      (fiber_power_mem_piece (fiberLargePolynomial_mem_piece t 0) (2 * (p ^ e)))
  simpa only [Nat.add_comm, Subalgebra.coe_mul, Subalgebra.coe_pow, fiberLargeGenerator, pow_mul] using h

theorem fiber_ker_mul_witness_pow {A K : Type} [CommRing A] [Field K]
    {p e : ℕ} [ExpChar K p] {t : A} (f : A →+* K) (ht : f t ≠ 0)
    (hgen : Algebra.adjoin A (Set.range (fiberSmallGenerator t) ∪ Set.range (fiberLargeGenerator t)) = ⊤)
    {g : interpolationAlgebra t} (hg : g ∈ RingHom.ker (WeakLocus.coeff t)) :
    interpolationBaseChange f t g * (fiberLargeGenerator (f t) 0 ^ 2) ^ (p ^ e) ∈
      frobeniusPower p e (fiberIdeal (f t)) := by
  let F := interpolationBaseChange f t
  let J := frobeniusPower p e (fiberIdeal (f t))
  let w := (fiberLargeGenerator (f t) 0 ^ 2) ^ (p ^ e)
  let L := (J.colon ({w} : Set (interpolationAlgebra (f t)))).comap F
  have hL (r : interpolationAlgebra t) : r ∈ L ↔ F r * w ∈ J :=
    Submodule.mem_colon_singleton (N := J)
  refine (hL g).mp <| ker_le_of_adjoin (WeakLocus.coeff t) (WeakLocus.coeff_base t) hgen ?_ L ?_ hg
  · rintro r (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · change constantCoeff (fiberSmallPolynomial i) = 0
      simp [fiberSmallPolynomial]
    · change constantCoeff (fiberLargePolynomial t i) = 0
      simp [fiberLargePolynomial]
  · rintro r (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · apply (hL _).mpr
      rw [show F (fiberSmallGenerator t i) = fiberSmallGenerator (f t) i from
        interpolationBaseChange_small f t i]
      exact fiber_one_mul_witness_pow ht (fiberSmallPolynomial_mem_piece _ i)
    · apply (hL _).mpr
      rw [show F (fiberLargeGenerator t i) = fiberLargeGenerator (f t) i from
        interpolationBaseChange_large f t i]
      exact fiber_one_mul_witness_pow ht (fiberLargePolynomial_mem_piece _ i)

#print axioms ker_le_of_adjoin
#print axioms fiber_one_mul_witness_pow
#print axioms fiber_ker_mul_witness_pow

theorem fiber_ker_pow_mem_clear {A K : Type} [CommRing A] [Field K] [Algebra A K]
    {p e : ℕ} [ExpChar A p] [ExpChar K p] {t : A} [IsLocalization.Away t K]
    (hf : Function.Injective (algebraMap A K)) (ht : t ≠ 0)
    (hgen : Algebra.adjoin A (Set.range (fiberSmallGenerator t) ∪ Set.range (fiberLargeGenerator t)) = ⊤)
    {g : interpolationAlgebra t} (hg : g ∈ RingHom.ker (WeakLocus.coeff t)) :
    ∃ n : ℕ, (algebraMap A (interpolationAlgebra t) t) ^ n *
      g * (fiberLargeGenerator t 0 ^ 2) ^ (p ^ e) ∈ frobeniusPower p e (fiberIdeal t) := by
  let f := algebraMap A K
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (f t)
  let F := interpolationBaseChange f t
  let tB := algebraMap A B t
  let w := fiberLargeGenerator t 0 ^ 2
  let J := frobeniusPower p e (fiberIdeal t)
  let : Algebra B C := F.toAlgebra
  let : IsLocalization.Away tB C := interpolationAlgebra_isLocalization (t := t) hf
  have hfrob : J.map F = frobeniusPower p e (fiberIdeal (f t)) := by
    rw [show J = frobeniusPower p e (fiberIdeal t) from rfl, frobeniusPower, Ideal.map_map,
      RingHom.iterateFrobenius_comm, ← Ideal.map_map, interpolationBaseChange_ideal]
    rfl
  have hx : F (g * w ^ (p ^ e)) ∈ J.map F := by
    rw [hfrob, map_mul, map_pow, show F w = fiberLargeGenerator (f t) 0 ^ 2 by
      exact (map_pow F _ _).trans (congrArg (· ^ 2) (interpolationBaseChange_large f t 0))]
    exact fiber_ker_mul_witness_pow f ((map_ne_zero_iff f hf).mpr ht) hgen hg
  have hx' : algebraMap B C (g * w ^ (p ^ e)) ∈ J.map (algebraMap B C) := hx
  obtain ⟨s, hs, hJ⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers tB) C J (g * w ^ (p ^ e))).mp hx'
  obtain ⟨n, rfl⟩ := hs
  exact ⟨n, by simpa only [mul_assoc] using hJ⟩

section Vertex
variable {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]

@[expose] noncomputable def vertexLineIdeal (t : A) : Ideal (InterpolationVertexRing t) :=
  (WeakLocus.line t).asIdeal.map (algebraMap (interpolationAlgebra t) (InterpolationVertexRing t))

omit [IsNoetherianRing A] in
theorem vertexLine_disjoint (t : A) :
    Disjoint ((interpolationVertex t).primeCompl : Set (interpolationAlgebra t))
      ((WeakLocus.line t).asIdeal : Set (interpolationAlgebra t)) := by
  rw [Set.disjoint_left]
  intro r hr hL
  apply hr
  change WeakLocus.coeff t r ∈ IsLocalRing.maximalIdeal A
  rw [RingHom.mem_ker.mp hL]
  exact (IsLocalRing.maximalIdeal A).zero_mem

instance vertexLineIdeal_isPrime (t : A) : (vertexLineIdeal t).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (interpolationVertex t).primeCompl
    (InterpolationVertexRing t) (WeakLocus.line t).asIdeal
    (WeakLocus.line t).isPrime (vertexLine_disjoint t)

omit [IsNoetherianRing A] in
theorem vertex_parameter_out {t : A} (ht : t ≠ 0) :
    interpolationVertexParameter t ∉ vertexLineIdeal t := by
  intro h
  obtain ⟨s, hs, hP⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (interpolationVertex t).primeCompl (InterpolationVertexRing t)
    (WeakLocus.line t).asIdeal (algebraMap A (interpolationAlgebra t) t)).mp h
  have hs0 : s ∉ (WeakLocus.line t).asIdeal := (Set.disjoint_left.mp (vertexLine_disjoint t)) hs
  exact WeakLocus.parameter_out ht
    (((WeakLocus.line t).isPrime.mem_or_mem hP).resolve_left hs0)

theorem vertex_colon_line {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (y : InterpolationVertexRing t)
    (hy : (interpolationVertexLargeGenerator t ^ 2) * y ∈ interpolationVertexFiberIdeal t) :
    y ∈ vertexLineIdeal t := by
  let B := interpolationAlgebra t
  let R := InterpolationVertexRing t
  let L := fiberIdeal t
  let P := (WeakLocus.line t).asIdeal
  let w := fiberLargeGenerator t 0 ^ 2
  let f := algebraMap B R
  let M := (interpolationVertex t).primeCompl
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj M y
  have hxy : f (w * a) ∈ L.map f := by
    have hx : (interpolationVertexLargeGenerator t)^2 = f w := (map_pow f _ _).symm
    have hh := (L.map f).mul_mem_right (f s) hy
    rwa [hx, mul_assoc, ha, ← map_mul] at hh
  obtain ⟨u, hu, hu'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    M R L _).mp hxy
  have hwa : (u * a) * w ∈ L := by simpa only [mul_assoc, mul_comm w a] using hu'
  have hp : u * a ∈ P := WeakLocus.multiplier ht (RingHom.id A) (fun _ _ h ↦ h) hm _ hwa
  have hu0 : u ∉ P := (Set.disjoint_left.mp (vertexLine_disjoint t)) hu
  have haP : a ∈ P := ((WeakLocus.line t).isPrime.mem_or_mem hp).resolve_left hu0
  exact (IsLocalization.mem_map_algebraMap_iff M R).mpr ⟨⟨⟨a,haP⟩,s⟩,ha⟩

theorem localization_pow_clear {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {p e : ℕ} [ExpChar B p] [ExpChar R p] (M : Submonoid B) [IsLocalization M R]
    {P I : Ideal B} {t w : B}
    (h : ∀ a ∈ P, ∃ n : ℕ, t^n * a * w^(p^e) ∈ frobeniusPower p e I)
    {d : R} (hd : d ∈ P.map (algebraMap B R)) :
    ∃ n : ℕ, (algebraMap B R t)^n * d * (algebraMap B R w)^(p^e) ∈
      frobeniusPower p e (I.map (algebraMap B R)) := by
  let f := algebraMap B R
  let J := frobeniusPower p e (I.map f)
  obtain ⟨⟨⟨a,haP⟩,s⟩,ha⟩ := (IsLocalization.mem_map_algebraMap_iff M R).mp hd
  obtain ⟨n, hn⟩ := h a haP
  have hfrob : (frobeniusPower p e I).map f = J := by
    change (I.map (iterateFrobenius B p e)).map f =
      (I.map f).map (iterateFrobenius R p e)
    rw [Ideal.map_map, Ideal.map_map, RingHom.iterateFrobenius_comm]
  have hh : f t ^ n * f a * (f w)^(p^e) ∈ J := by
    simpa only [hfrob,map_mul,map_pow] using Ideal.mem_map_of_mem f hn
  refine ⟨n, ?_⟩
  change f t ^ n * d * (f w)^(p^e) ∈ J
  rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units R s)]
  rw [← ha] at hh
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

set_option maxHeartbeats 180000 in
theorem vertex_p_pow_mem_clear {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    {K : Type} [Field K] [Algebra A K] [IsLocalization.Away t K]
    (hf : Function.Injective (algebraMap A K))
    {p e : ℕ} [ExpChar A p] [ExpChar K p] {d : InterpolationVertexRing t}
    (hd : d ∈ vertexLineIdeal t) :
    ∃ n : ℕ, interpolationVertexParameter t ^ n * d *
      (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) ∈
        frobeniusPower p e (interpolationVertexFiberIdeal t) := by
  let B := interpolationAlgebra t
  let R := InterpolationVertexRing t
  let : ExpChar B p := B.val.toRingHom.expChar Subtype.val_injective p
  have h := localization_pow_clear (R := R) (p := p) (e := e)
    (interpolationVertex t).primeCompl (I := fiberIdeal t)
    (t := algebraMap A B t) (w := fiberLargeGenerator t 0 ^ 2)
    (fun a ha ↦ fiber_ker_pow_mem_clear (p := p) (e := e) hf ht (six_gen_local ht hm) ha)
    hd
  have he : algebraMap B R (fiberLargeGenerator t 0 ^ 2) =
      interpolationVertexLargeGenerator t ^ 2 := map_pow (algebraMap B R) _ _
  rw [he] at h
  exact h

set_option maxHeartbeats 250000 in
theorem vertex_compatible {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    {K : Type} [Field K] [Algebra A K] [IsLocalization.Away t K]
    (hf : Function.Injective (algebraMap A K)) {p e : ℕ} [ExpChar A p] [ExpChar K p]
    {φ : InterpolationVertexRing t →+ InterpolationVertexRing t}
    (hφ : IsFrobeniusInverseLinear (R := InterpolationVertexRing t)
      (M := InterpolationVertexRing t) p e φ) {d : InterpolationVertexRing t}
    (hd : d ∈ vertexLineIdeal t) :
    φ d ∈ vertexLineIdeal t := by
  let R := InterpolationVertexRing t
  let P := vertexLineIdeal t
  let I := interpolationVertexFiberIdeal t
  let u := interpolationVertexParameter t
  let w := interpolationVertexLargeGenerator t ^ 2
  have hp : P.IsPrime := vertexLineIdeal_isPrime t
  have hu : u ∉ P := vertex_parameter_out ht
  have hx (y : R) (hy : w * y ∈ I) : y ∈ P := vertex_colon_line ht hm y hy
  have hw (y : R) (hy : y ∈ P) :
      ∃ n : ℕ, u^n * y * w^(p^e) ∈ frobeniusPower p e I :=
    vertex_p_pow_mem_clear (p := p) (e := e) ht hm hf (d := y) hy
  exact @compatible_of_torsion_witness R
    (inferInstanceAs (CommRing (InterpolationVertexRing t))) p e
    (interpolationVertexRing_expChar t) P I hp u w hu hx hw φ hφ d hd

#print axioms fiber_ker_pow_mem_clear
#print axioms vertexLineIdeal_isPrime
#print axioms vertex_colon_line
#print axioms vertex_p_pow_mem_clear
#print axioms vertex_compatible

end Vertex

end FRegularity.PaperAudit
