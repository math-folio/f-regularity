module

public import FRegularity.Construction.FRegPaperEdge
public import FRegularity.Localization.FRegPaperQuotient
public import Mathlib.RingTheory.Nilpotent.Basic
public import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericContainment
public import Mathlib.RingTheory.Localization.Ideal

/-! Homogeneous nonmembership and cubic quotients under denominators with nonzero constant coefficient. -/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 40000

namespace FRegularity.PaperEdge
open MvPolynomial

variable {K : Type} [Field K]
local notation "S" => InterpolationPolynomialRing K
local notation "U[" t "]" => (fiberDifferenceOne t : S)
local notation "V[" t "]" => (fiberDifferenceTwo t : S)

theorem fiber_large_witness_pow_mul_nonmem {p e ell : ℕ} [ExpChar K p] {t : K} (ht : t ≠ 0)
    (hq : 12*ell < p^e) {s : interpolationAlgebra t} (hs : (s.val : S).coeff 0 ≠ 0) :
    fiberDistinguishedWitness t ^ ell * fiberLargeGenerator t 0 ^ (p^e) * s ∉
      frobeniusPower p e (fiberIdeal t) := by
  intro hp
  let q := p^e
  let B := interpolationAlgebra t
  let L : S := fiberLargePolynomial t 0
  obtain ⟨G,a,b,H⟩ := frobenius_ideal_coefficients hp
  have h := congrArg (B.val.toRingHom) H
  simp only [map_add,map_mul,map_pow,map_sum] at h
  change (interpolationDelta ^ 4) ^ ell * L ^ q * s.val =
    (∑ i, ((G i).val : S) * (fiberSmallPolynomial i) ^ q) +
      a.val * U[t] ^ q + b.val * V[t] ^ q at h
  let Z : S := ∑ i, ((G i).val : S) * X i ^ q
  have hsum : (∑ i, ((G i).val : S) * (fiberSmallPolynomial i) ^ q) =
      interpolationDelta ^ q * Z := by
    simp only [Z, Finset.mul_sum, fiberSmallPolynomial, mul_pow]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [← pow_mul, hsum] at h
  have he : interpolationDelta ^ (4*ell) * L ^ q * s.val =
      U[t] ^ q * a.val + V[t] ^ q * b.val + interpolationDelta ^ q * Z := by
    linear_combination h
  have hdeg : (interpolationDelta ^ (4*ell) * L ^ q : S).IsHomogeneous (4*q+12*ell) := by
    have H1 := (interpolationDelta_homogeneous (A := K)).pow (4*ell)
    have H2 := (mem_interpolationPiece.mp (fiberLargePolynomial_mem_piece t 0)).1.pow q
    exact (show 3*(4*ell)+4*1*q = 4*q+12*ell by omega) ▸ H1.mul H2
  have hU : (U[t] ^ q : S).IsHomogeneous (4*q) := by
    simpa only [Nat.mul_one] using (mem_interpolationPiece.mp (fiberDifferenceOne_mem_piece t)).1.pow q
  have hV : (V[t] ^ q : S).IsHomogeneous (4*q) := by
    simpa only [Nat.mul_one] using (mem_interpolationPiece.mp (fiberDifferenceTwo_mem_piece t)).1.pow q
  have hZ : homogeneousComponent (4*q+12*ell) (interpolationDelta ^ q * Z) =
      interpolationDelta ^ q * homogeneousComponent (q+12*ell) Z := by
    rw [show 4*q+12*ell = 3*q+(q+12*ell) by omega,
      fiber_homogeneousComponent_mul ((interpolationDelta_homogeneous (A := K)).pow q)]
  let u := (s.val : S).coeff 0
  let A := interpolationDelta ^ (4*ell) * L ^ q
  have hL : homogeneousComponent (4*q+12*ell) (A * s.val) = A * C u := by
    simpa only [Nat.add_zero, homogeneousComponent_zero] using
      (fiber_homogeneousComponent_mul (r := s.val) (n := 0) hdeg)
  have hh := congrArg (homogeneousComponent (4*q+12*ell)) he
  rw [hL,map_add,map_add, fiber_homogeneousComponent_mul hU,
    fiber_homogeneousComponent_mul hV, hZ] at hh
  have hn : 4*ell + (q-4*ell) = q := by dsimp [q] at *; omega
  let a' := C u⁻¹ * homogeneousComponent (12*ell) a.val
  let b' := C u⁻¹ * homogeneousComponent (12*ell) b.val
  let Z' := C u⁻¹ * homogeneousComponent (q+12*ell) Z
  have hform : A = U[t] ^ q * a' + V[t] ^ q * b' + interpolationDelta ^ (4*ell+(q-4*ell)) * Z' := by
    calc
      A = (A * C u) * C u⁻¹ := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, mul_one]
      _ = _ := by rw [hh, hn]; unfold a' b' Z'; ring
  have hf : a'.IsHomogeneous (3*(4*ell)) := by
    rw [show 3*(4*ell) = 12*ell by omega]
    exact (homogeneousComponent_isHomogeneous _ _).C_mul _
  have hg : b'.IsHomogeneous (3*(4*ell)) := by
    rw [show 3*(4*ell) = 12*ell by omega]
    exact (homogeneousComponent_isHomogeneous _ _).C_mul _
  exact no_large_power_relation ht (by dsimp [q] at *; omega)
    (by dsimp [q] at *; omega) hf hg hform


/-- A localization at any set of nonzero-constant-term denominators preserves
the lower tight closure nonmembership of X. -/
theorem fiber_large_not_tight_localization_of_maps {p : ℕ} [Fact p.Prime] [ExpChar K p]
    {t : K} (ht : t ≠ 0) {E : Type*} [CommRing E] [ExpChar E p]
    [Algebra (interpolationAlgebra t) E] (M : Submonoid (interpolationAlgebra t))
    [IsLocalization M E] (hM : ∀ s ∈ M, (s.val : S).coeff 0 ≠ 0)
    (hmap : ∀ d : E, d ≠ 0 →
      ∃ ell : ℕ, 0 < ell ∧ ∃ e : ℕ, ∃ ψ : E →+ E,
        IsFrobeniusInverseLinear p e ψ ∧ ψ d =
          (algebraMap (interpolationAlgebra t) E (fiberDistinguishedWitness t)) ^ ell) :
    ¬ memTightClosure p ((fiberIdeal t).map (algebraMap (interpolationAlgebra t) E))
      (algebraMap (interpolationAlgebra t) E (fiberLargeGenerator t 0)) := by
  let B := interpolationAlgebra t
  let f := algebraMap B E
  let I := fiberIdeal t
  let x := fiberLargeGenerator t 0
  let δ := fiberDistinguishedWitness t
  intro h
  obtain ⟨ell, _, N, hN⟩ := exists_pow_isTightClosureWitness hmap h
  let e := max N (12*ell)
  have hq : 12*ell < p^e := (le_max_right N (12*ell)).trans_lt
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have hfrob : (frobeniusPower p e I).map f = frobeniusPower p e (I.map f) := by
    unfold frobeniusPower
    rw [Ideal.map_map, Ideal.map_map, RingHom.iterateFrobenius_comm]
  have hh : f (δ ^ ell * x ^ (p^e)) ∈ (frobeniusPower p e I).map f := by
    rw [hfrob, map_mul, map_pow, map_pow]
    exact hN e (le_max_left N (12*ell))
  obtain ⟨s,hs,hh'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    M E (frobeniusPower p e I) (δ ^ ell * x ^ (p^e))).mp hh
  exact fiber_large_witness_pow_mul_nonmem ht hq (hM s hs)
    (by simpa only [mul_comm] using hh')

#print axioms fiber_large_witness_pow_mul_nonmem
#print axioms fiber_large_not_tight_localization_of_maps


private theorem fiberIdeal_le_coeff_ker (t : K) :
    fiberIdeal t ≤ RingHom.ker (WeakLocus.coeff t) := by
  apply Ideal.span_le.mpr
  rintro x (⟨i,rfl⟩ | h)
  · apply RingHom.mem_ker.mpr
    change constantCoeff (fiberSmallPolynomial i) = 0
    simp [fiberSmallPolynomial]
  · have h0 (i : Fin 3) : WeakLocus.coeff t (fiberLargeGenerator t i) = 0 := by
      change constantCoeff (fiberLargePolynomial t i) = 0
      simp [fiberLargePolynomial]
    rcases h with rfl | h
    · exact RingHom.mem_ker.mpr (by simp [fiberDifferenceOne, h0])
    · rw [Set.mem_singleton_iff.mp h]
      exact RingHom.mem_ker.mpr (by simp [fiberDifferenceTwo, h0])

set_option backward.isDefEq.respectTransparency false in
theorem fiber_quotient_unit_of_coeff (t : K)
    (hgen : Algebra.adjoin K (PaperAudit.six t) = ⊤) (s : interpolationAlgebra t)
    (hs : (s.val : S).coeff 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk (fiberIdeal t) s) := by
  let B := interpolationAlgebra t
  let I := fiberIdeal t
  let Q := B ⧸ I
  let : CommRing Q := inferInstanceAs (CommRing (B ⧸ I))
  let q := Ideal.Quotient.mk I
  let x := q (fiberLargeGenerator t 0)
  let C₀ : Q →+* K := Ideal.Quotient.lift I (WeakLocus.coeff t)
    (fun z hz ↦ RingHom.mem_ker.mp (fiberIdeal_le_coeff_ker t hz))
  obtain ⟨a,b,c,h⟩ := PaperAudit.fiber_three_terms_of_six t hgen (q s)
  change q s = algebraMap K Q a + algebraMap K Q b * x + algebraMap K Q c * x^2 at h
  have hbase (r : K) : C₀ (algebraMap K Q r) = r := by
    rw [← Ideal.Quotient.mk_algebraMap]
    exact (Ideal.Quotient.lift_mk _ _ _).trans (WeakLocus.coeff_base t r)
  have hx : C₀ x = 0 := by
    change WeakLocus.coeff t (fiberLargeGenerator t 0) = 0
    change constantCoeff (fiberLargePolynomial t 0) = 0
    simp [fiberLargePolynomial]
  have hqa : WeakLocus.coeff t s = a := by
    have H := congrArg C₀ h
    rw [C₀.map_add,C₀.map_add,C₀.map_mul,C₀.map_mul,C₀.map_pow,hx,zero_pow (by decide : 2 ≠ 0),
      mul_zero,mul_zero,add_zero,add_zero,hbase] at H
    exact H
  have ha : a ≠ 0 := by
    rw [← hqa]
    exact hs
  have hn : IsNilpotent (algebraMap K Q b * x + algebraMap K Q c * x^2) := by
    refine ⟨3, ?_⟩
    rw [show algebraMap K Q b * x + algebraMap K Q c * x^2 =
      (algebraMap K Q b + algebraMap K Q c * x) * x by ring, mul_pow,
      show x^3 = 0 from PaperAudit.fiber_class_cube_zero t, mul_zero]
  rw [h, add_assoc]
  exact hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K Q))
    (Commute.all _ _)

theorem fiber_local_cubic_normal_form {E : Type*} [CommRing E] [Algebra K E]
    {t : K} [Algebra (interpolationAlgebra t) E] [IsScalarTower K (interpolationAlgebra t) E]
    (hgen : Algebra.adjoin K (PaperAudit.six t) = ⊤) (M : Submonoid (interpolationAlgebra t))
    [IsLocalization M E] (hM : ∀ s ∈ M, (s.val : S).coeff 0 ≠ 0) :
    let B := interpolationAlgebra t
    let I := (fiberIdeal t).map (algebraMap B E)
    let x := Ideal.Quotient.mk I (algebraMap B E (fiberLargeGenerator t 0))
    x ^ 3 = 0 ∧ ∀ y : E ⧸ I, ∃ a b c : K,
      y = algebraMap K _ a + algebraMap K _ b * x + algebraMap K _ c * x ^ 2 := by
  let B := interpolationAlgebra t
  let f := IsScalarTower.toAlgHom K B E
  let I := fiberIdeal t
  let J := I.map (algebraMap B E)
  let fQ := Ideal.quotientMapₐ J f (Ideal.le_comap_map)
  let qB := Ideal.Quotient.mk I
  let qE := Ideal.Quotient.mk J
  let x := qB (fiberLargeGenerator t 0)
  have hF (b : B) : fQ (qB b) = qE (algebraMap B E b) := rfl
  have hsurj : Function.Surjective fQ := by
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj M z
    have hu : IsUnit (qB (s : B)) := fiber_quotient_unit_of_coeff t hgen s (hM s s.prop)
    obtain ⟨u,hU⟩ := hu
    refine ⟨qB a * (↑u⁻¹ : B ⧸ I), ?_⟩
    change z * algebraMap B E (s : B) = algebraMap B E a at ha
    have H : fQ (qB a) = qE z * fQ (qB (s : B)) := by
      rw [hF,hF,← map_mul,ha]
    rw [map_mul,H,mul_assoc,← map_mul,← hU,Units.mul_inv,map_one,mul_one]
  change (fQ x)^3 = 0 ∧ ∀ y : E ⧸ J, ∃ a b c : K,
    y = algebraMap K _ a + algebraMap K _ b * fQ x + algebraMap K _ c * (fQ x)^2
  refine ⟨by rw [← map_pow, show x^3 = 0 from PaperAudit.fiber_class_cube_zero t, map_zero], ?_⟩
  intro y
  obtain ⟨z,rfl⟩ := hsurj y
  obtain ⟨a,b,c,h⟩ := PaperAudit.fiber_three_terms_of_six t hgen z
  change z = algebraMap K _ a + algebraMap K _ b * x + algebraMap K _ c * x^2 at h
  exact ⟨a,b,c,by simp only [h,map_add,map_mul,map_pow, AlgHom.commutes]⟩

#print axioms fiber_quotient_unit_of_coeff
#print axioms fiber_local_cubic_normal_form


theorem square_not_mem_original_localization {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] {t : A} (ht : t ≠ 0)
    (hm : t ∈ IsLocalRing.maximalIdeal A) {E : Type} [CommRing E]
    [Algebra (interpolationAlgebra t) E] (M : Submonoid (interpolationAlgebra t))
    [IsLocalization M E] (hM : M ≤ (WeakLocus.line t).asIdeal.primeCompl) :
    algebraMap (interpolationAlgebra t) E (fiberLargeGenerator t 0 ^ 2) ∉
      (fiberIdeal t).map (algebraMap (interpolationAlgebra t) E) := by
  intro h
  obtain ⟨s, hs, hh⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M E
    (fiberIdeal t) (fiberLargeGenerator t 0 ^ 2)).mp h
  exact hM hs (WeakLocus.multiplier ht (RingHom.id A) Function.injective_id hm s hh)

theorem interpolation_generic_square_not_mem (p : ℕ) [Fact p.Prime] :
    let t := interpolationGenericParameter p
    fiberLargeGenerator t 0 ^ 2 ∉ fiberIdeal t := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (interpolationGenericParameter p)
  let F := interpolationBaseChange (algebraMap A K) t
  let : Algebra B C := F.toAlgebra
  let := interpolationCoefficientFractionField_isLocalization p
  let M := Submonoid.powers (algebraMap A B t)
  let : IsLocalization M C := interpolationAlgebra_isLocalization (IsFractionRing.injective A K)
  have h := square_not_mem_original_localization (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (E := C) M
    (Submonoid.powers_le.mpr (WeakLocus.parameter_out (interpolationCoefficientParameter_ne_zero p)))
  change F (fiberLargeGenerator t 0 ^ 2) ∉ (fiberIdeal t).map F at h
  rwa [map_pow, interpolationBaseChange_large, interpolationBaseChange_ideal] at h


/-- Quotient membership for an element of the graded algebra is unchanged
after localizing by denominators with nonzero constant coefficient. -/
theorem fiber_mem_iff_mem_localized {t : K} {E : Type*} [CommRing E]
    [Algebra (interpolationAlgebra t) E]
    (hg : Algebra.adjoin K (PaperAudit.six t) = ⊤)
    (M : Submonoid (interpolationAlgebra t)) [IsLocalization M E]
    (hM : ∀ s ∈ M, (s.val : S).coeff 0 ≠ 0) (b : interpolationAlgebra t) :
    algebraMap (interpolationAlgebra t) E b ∈
      (fiberIdeal t).map (algebraMap (interpolationAlgebra t) E) ↔ b ∈ fiberIdeal t := by
  refine ⟨?_, fun hb ↦ Ideal.mem_map_of_mem _ hb⟩
  intro h
  obtain ⟨s, hs, hb⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M E (fiberIdeal t) b).mp h
  let q := Ideal.Quotient.mk (fiberIdeal t)
  obtain ⟨u, hu⟩ := fiber_quotient_unit_of_coeff t hg s (hM s hs)
  have hq : q s * q b = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
  rw [← hu] at hq
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q b = 0
  have h' := congrArg (fun z ↦ (↑u⁻¹ : interpolationAlgebra t ⧸ fiberIdeal t) * z) hq
  rwa [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h'

theorem interpolation_generic_square_not_mem_localization (p : ℕ) [Fact p.Prime]
    {E : Type} [CommRing E] [Algebra (interpolationAlgebra (interpolationGenericParameter p)) E]
    (M : Submonoid (interpolationAlgebra (interpolationGenericParameter p))) [IsLocalization M E]
    (hM : ∀ s ∈ M, (s.val : InterpolationPolynomialRing (InterpolationCoefficientFractionField p)).coeff 0 ≠ 0) :
    let t := interpolationGenericParameter p
    let B := interpolationAlgebra t
    (algebraMap B E (fiberLargeGenerator t 0)) ^ 2 ∉ (fiberIdeal t).map (algebraMap B E) := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let := interpolationCoefficientFractionField_isLocalization p
  have hg := PaperAudit.six_gen_generic (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (IsFractionRing.injective A K)
  let t := interpolationGenericParameter p
  let C := interpolationAlgebra t
  let f := algebraMap C E
  let x := fiberLargeGenerator t 0
  change (f x)^2 ∉ (fiberIdeal t).map f
  rw [← map_pow f x 2]
  intro hh
  apply interpolation_generic_square_not_mem p
  have hg' : Algebra.adjoin K (PaperAudit.six t) = ⊤ := hg
  exact (fiber_mem_iff_mem_localized (t := t) (E := E) hg' M hM (x^2)).mp hh

#print axioms fiber_mem_iff_mem_localized
#print axioms interpolation_generic_square_not_mem_localization


#print axioms interpolation_generic_square_not_mem

end FRegularity.PaperEdge
