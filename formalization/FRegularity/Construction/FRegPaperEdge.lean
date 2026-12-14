module

public import FRegularity.GenericFiber.FEdgeForms
public import FRegularity.GenericFiber.FGenericFiberRestrictionKernel
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Prime.Lemmas

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperEdge
open MvPolynomial

variable {K : Type*} [Field K]
local notation "S" => InterpolationPolynomialRing K

/-- No homogeneous relation with coefficients of degree below q, when the
first linear form is a nonzero coordinate multiple and the second is independent. -/
theorem lowDegree_coordinateRelation (j : Fin 3) {c : K} (hc : c ≠ 0)
    {v f g : S} (hvd : ¬ (X j : S) ∣ v) {q d : ℕ} (hd : d < q)
    (hg : g.IsHomogeneous d) (heq : (C c * X j) ^ q * f + v ^ q * g = 0) :
    f = 0 ∧ g = 0 := by
  have hp : Prime (X j : S) := prime_X
  have hn : (C c * X j : S) ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) (X_ne_zero j)
  have hdvd : (X j : S) ^ q ∣ v ^ q * g := by
    rw [eq_neg_of_add_eq_zero_right heq, mul_pow]
    exact ⟨-(C c ^ q * f), by ring⟩
  have hvq : ¬ (X j : S) ∣ v ^ q := fun h => hvd (hp.dvd_of_dvd_pow h)
  have hg' := hp.pow_dvd_of_dvd_mul_left q hvq hdvd
  have hz : g = 0 := by
    by_contra hz
    have h := totalDegree_le_of_dvd_of_isDomain hg' hz
    rw [totalDegree_X_pow, hg.totalDegree hz] at h
    omega
  rw [hz, mul_zero, add_zero] at heq
  exact ⟨(mul_eq_zero.mp heq).resolve_left (pow_ne_zero q hn), hz⟩

/-- The two normalized edge forms have no nontrivial relation in degree below q. -/
theorem lowDegree_edgeRelation {t : K} (ht : t ≠ 0) (i : Fin 3)
    {f g : S} {q d : ℕ} (hd : d < q)
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (heq : edgeU t i ^ q * f + edgeV t i ^ q * g = 0) : f = 0 ∧ g = 0 := by
  fin_cases i
  · apply lowDegree_coordinateRelation 1 ht _ hd hg heq
    rw [← fiberErase_eq_zero_iff]
    simp [edgeV, fiberErase_X_ne (show (2 : Fin 3) ≠ 1 by decide), X_ne_zero]
  · have he : (C (1 : K) * X 0) ^ q * f + edgeV t 1 ^ q * g = 0 := by
      simpa [edgeU] using heq
    apply lowDegree_coordinateRelation 0 one_ne_zero _ hd hg he
    rw [← fiberErase_eq_zero_iff]
    simp [edgeV, fiberErase_X_ne (show (2 : Fin 3) ≠ 0 by decide), ht, X_ne_zero]
  · have he : (C (1 : K) * X 1) ^ q * g + edgeU t 2 ^ q * f = 0 := by
      simpa [edgeV, add_comm] using heq
    apply And.symm
    apply lowDegree_coordinateRelation 1 one_ne_zero _ hd hf he
    rw [← fiberErase_eq_zero_iff]
    simp [edgeU, fiberErase_X_ne (show (0 : Fin 3) ≠ 1 by decide), ht, X_ne_zero]

#print axioms lowDegree_edgeRelation


local notation "U[" t "]" => (fiberDifferenceOne t : S)
local notation "V[" t "]" => (fiberDifferenceTwo t : S)
local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i

theorem erase_delta (i : Fin 3) :
    fiberErase i (interpolationDelta : S) = 0 := by
  fin_cases i <;> simp [interpolationDelta, Fin.prod_univ_three]

private theorem erase_zero_from_edge {t : K} (ht : t ≠ 0)
    (i : Fin 3) {q d : ℕ} (hd : d < q)
    {f g : S} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (heq : fiberErase i (U[t] ^ q * f + V[t] ^ q * g) = 0) :
    fiberErase i f = 0 ∧ fiberErase i g = 0 := by
  have ⟨hu, hv⟩ := edge_factors t i
  simp only [map_add, map_mul, map_pow, hu, hv, mul_pow] at heq
  have hh : D[t,i] ^ q *
      (edgeU t i ^ q * fiberErase i f + edgeV t i ^ q * fiberErase i g) = 0 := by
    rw [mul_add]
    linear_combination heq
  exact lowDegree_edgeRelation ht i hd (fiberErase_homogeneous i hf) (fiberErase_homogeneous i hg)
    ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (fiberDifference_ne_zero t i)))

theorem peel {t : K} (ht : t ≠ 0) {q n m : ℕ} (hd : 3*n < q) (hm : 0 < m)
    {s H f g : S} (hf : f.IsHomogeneous (3*n)) (hg : g.IsHomogeneous (3*n))
    (he : interpolationDelta ^ n * s = U[t] ^ q * f + V[t] ^ q * g +
      interpolationDelta ^ (n+m) * H) :
    ∃ a b : K, s = U[t] ^ q * C a + V[t] ^ q * C b + interpolationDelta ^ m * H := by
  induction n generalizing f g with
  | zero =>
    have hf0 : f.IsHomogeneous 0 := by simpa only [Nat.mul_zero] using hf
    have hg0 : g.IsHomogeneous 0 := by simpa only [Nat.mul_zero] using hg
    have hfc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := f)).mpr hf0)
    have hgc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := g)).mpr hg0)
    refine ⟨f.coeff 0, g.coeff 0, ?_⟩
    rw [← hfc, ← hgc]
    simpa only [pow_zero, one_mul, Nat.zero_add] using he
  | succ n ih =>
    have hr (i : Fin 3) : fiberErase i f = 0 ∧ fiberErase i g = 0 := by
      apply erase_zero_from_edge ht i hd hf hg
      have h := congrArg (fiberErase i) he
      rw [map_mul, map_pow, erase_delta, zero_pow (Nat.succ_ne_zero n), zero_mul, map_add,
        map_mul, map_pow, erase_delta, zero_pow (by omega : n+1+m ≠ 0), zero_mul, add_zero] at h
      exact h.symm
    obtain ⟨u, hu⟩ := fiber_delta_dvd_of_erase_zero (fun i ↦ (hr i).1)
    obtain ⟨v, hv⟩ := fiber_delta_dvd_of_erase_zero (fun i ↦ (hr i).2)
    let u' := homogeneousComponent (3*n) u
    let v' := homogeneousComponent (3*n) v
    have hcomp {w z : S} (hw : w.IsHomogeneous (3*(n+1))) (heq : w = interpolationDelta * z) :
        w = interpolationDelta * homogeneousComponent (3*n) z := by
      have h := congrArg (homogeneousComponent (3*(n+1))) heq
      rw [homogeneousComponent_eq_self hw, show 3*(n+1) = 3+3*n by omega,
        fiber_homogeneousComponent_mul interpolationDelta_homogeneous] at h
      exact h
    have hu' : f = interpolationDelta * u' := hcomp hf hu
    have hv' : g = interpolationDelta * v' := hcomp hg hv
    have hδ : (interpolationDelta : S) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i
    have hh : interpolationDelta * (interpolationDelta ^ n * s) = interpolationDelta *
        (U[t] ^ q * u' + V[t] ^ q * v' + interpolationDelta ^ (n+m) * H) := by
      rw [pow_succ, hu', hv', show n+1+m = n+m+1 by omega, pow_succ] at he
      linear_combination he
    exact ih (by omega) (homogeneousComponent_isHomogeneous _ _)
      (homogeneousComponent_isHomogeneous _ _) (mul_left_cancel₀ hδ hh)

#print axioms erase_zero_from_edge
#print axioms peel

private theorem erase_large_zero (t : K) :
    fiberErase (0 : Fin 3) (fiberLargePolynomial t 0) = 0 := by
  simp [fiberLargePolynomial]

private theorem erase_large_one_ne (t : K) :
    fiberErase (1 : Fin 3) (fiberLargePolynomial t 0 : S) ≠ 0 := by
  have h : fiberErase (1 : Fin 3) (fiberLargePolynomial t 0) = X 0 * D[t,1] := by
    simp [fiberLargePolynomial, interpolationDifference, MvPolynomial.algebraMap_eq,
      fiberErase_X_ne (show (0 : Fin 3) ≠ 1 by decide),
      fiberErase_X_ne (show (2 : Fin 3) ≠ 1 by decide)]
  rw [h]
  exact mul_ne_zero (X_ne_zero 0) (fiberDifference_ne_zero t 1)

theorem no_large_power_relation {t : K} (ht : t ≠ 0) {q n m : ℕ} (hd : 3*n < q) (hm : 0 < m)
    {H f g : S} (hf : f.IsHomogeneous (3*n)) (hg : g.IsHomogeneous (3*n)) :
    ¬ (interpolationDelta ^ n * fiberLargePolynomial t 0 ^ q =
      U[t] ^ q * f + V[t] ^ q * g + interpolationDelta ^ (n+m) * H) := by
  intro he
  obtain ⟨a,b,h⟩ := peel ht hd hm hf hg he
  have hq : q ≠ 0 := by omega
  have he0 := congrArg (fiberErase (0 : Fin 3)) h
  rw [map_pow, erase_large_zero, zero_pow hq, map_add, map_mul, map_pow, erase_delta,
    zero_pow (Nat.ne_of_gt hm), zero_mul, add_zero] at he0
  have ⟨ha,hb⟩ := erase_zero_from_edge ht 0 (by omega : 0 < q)
    (isHomogeneous_C (σ := Fin 3) a) (isHomogeneous_C (σ := Fin 3) b) he0.symm
  rw [fiberErase_C] at ha hb
  rw [ha,hb,mul_zero,mul_zero,zero_add,zero_add] at h
  have h1 := congrArg (fiberErase (1 : Fin 3)) h
  rw [map_pow, map_mul, map_pow, erase_delta, zero_pow (Nat.ne_of_gt hm), zero_mul] at h1
  exact (pow_ne_zero q (erase_large_one_ne t)) h1

theorem frobenius_ideal_coefficients {p e : ℕ} [ExpChar K p] {t : K}
    {f : interpolationAlgebra t} (hf : f ∈ frobeniusPower p e (fiberIdeal t)) :
    ∃ (G : Fin 3 → interpolationAlgebra t) (u v : interpolationAlgebra t),
      f = (∑ i, G i * fiberSmallGenerator t i ^ (p^e)) +
        u * fiberDifferenceOne t ^ (p^e) + v * fiberDifferenceTwo t ^ (p^e) := by
  have he : frobeniusPower p e (fiberIdeal t) = Ideal.span
      (insert (fiberDifferenceOne t ^ (p^e)) (insert (fiberDifferenceTwo t ^ (p^e))
        (Set.range (fun i ↦ fiberSmallGenerator t i ^ (p^e))))) := by
    rw [frobeniusPower, fiberIdeal, Ideal.map_span, Set.image_union, Set.image_pair, ← Set.range_comp]
    congr 1
    ext x
    simp [Function.comp_def, iterateFrobenius_def]
  rw [he] at hf
  obtain ⟨u, z, hz, hzu⟩ := Ideal.mem_span_insert.mp hf
  obtain ⟨v, w, hw, hzw⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨G, hGw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  refine ⟨G,u,v,?_⟩
  rw [hzu,hzw,← hGw]
  ac_rfl

theorem fiber_large_witness_pow_nonmem {p e ell : ℕ} [ExpChar K p] {t : K} (ht : t ≠ 0)
    (hq : 12*ell < p^e) :
    fiberDistinguishedWitness t ^ ell * fiberLargeGenerator t 0 ^ (p^e) ∉
      frobeniusPower p e (fiberIdeal t) := by
  intro hp
  let q := p^e
  let B := interpolationAlgebra t
  let L : S := fiberLargePolynomial t 0
  obtain ⟨G,a,b,H⟩ := frobenius_ideal_coefficients hp
  have h := congrArg (B.val.toRingHom) H
  simp only [map_add,map_mul,map_pow,map_sum] at h
  change (interpolationDelta ^ 4) ^ ell * L ^ q =
    (∑ i, ((G i).val : S) * (fiberSmallPolynomial i) ^ q) +
      a.val * U[t] ^ q + b.val * V[t] ^ q at h
  let Z : S := ∑ i, ((G i).val : S) * X i ^ q
  have hsum : (∑ i, ((G i).val : S) * (fiberSmallPolynomial i) ^ q) =
      interpolationDelta ^ q * Z := by
    simp only [Z, Finset.mul_sum, fiberSmallPolynomial, mul_pow]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [← pow_mul, hsum] at h
  have he : interpolationDelta ^ (4*ell) * L ^ q =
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
  have hh := congrArg (homogeneousComponent (4*q+12*ell)) he
  rw [homogeneousComponent_eq_self hdeg,map_add,map_add,
    fiber_homogeneousComponent_mul hU, fiber_homogeneousComponent_mul hV, hZ] at hh
  have hn : 4*ell + (q-4*ell) = q := by dsimp [q] at *; omega
  have hform : interpolationDelta ^ (4*ell) * L ^ q =
      U[t] ^ q * homogeneousComponent (12*ell) a.val + V[t] ^ q * homogeneousComponent (12*ell) b.val +
        interpolationDelta ^ (4*ell+(q-4*ell)) * homogeneousComponent (q+12*ell) Z := by
    rw [hn]
    exact hh
  have hf : (homogeneousComponent (12*ell) a.val).IsHomogeneous (3*(4*ell)) := by
    rw [show 3*(4*ell) = 12*ell by omega]
    exact homogeneousComponent_isHomogeneous _ _
  have hg : (homogeneousComponent (12*ell) b.val).IsHomogeneous (3*(4*ell)) := by
    rw [show 3*(4*ell) = 12*ell by omega]
    exact homogeneousComponent_isHomogeneous _ _
  exact no_large_power_relation ht (by dsimp [q] at *; omega)
    (by dsimp [q] at *; omega) hf hg hform

#print axioms no_large_power_relation
#print axioms frobenius_ideal_coefficients
#print axioms fiber_large_witness_pow_nonmem


/-- Once multipliers are replaced by powers of the distinguished element, the
integer degree bound excludes X itself from tight closure. -/
theorem fiber_large_not_tight_of_maps {p : ℕ} [Fact p.Prime] [ExpChar K p] {t : K}
    (ht : t ≠ 0)
    (hmap : ∀ d : interpolationAlgebra t, d ≠ 0 →
      ∃ ell : ℕ, 0 < ell ∧ ∃ e : ℕ, ∃ ψ : interpolationAlgebra t →+ interpolationAlgebra t,
        IsFrobeniusInverseLinear p e ψ ∧ ψ d = fiberDistinguishedWitness t ^ ell) :
    ¬ memTightClosure p (fiberIdeal t) (fiberLargeGenerator t 0) := by
  intro h
  obtain ⟨ell, _, N, hN⟩ := exists_pow_isTightClosureWitness hmap h
  let e := max N (12*ell)
  have hq : 12*ell < p^e := (le_max_right N (12*ell)).trans_lt
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  exact fiber_large_witness_pow_nonmem ht hq (hN e (le_max_left N (12*ell)))

#print axioms fiber_large_not_tight_of_maps

end FRegularity.PaperEdge
