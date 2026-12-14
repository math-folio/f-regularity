module

public import FRegularity.GenericFiber.FGenericFiberQuotientArithmetic
public import FRegularity.GenericFiber.FGenericFiberLifting
public import FRegularity.Interpolation.FInterpolationIntersectionBasis

/-!
# Stable multiplication by the two other variables on the cyclic quotients
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {K : Type u} [Field K]

local notation "S" => InterpolationPolynomialRing K
local notation "G" => MvPolynomial.homogeneousSubmodule (Fin 3) K
local notation "J[" t "," i "]" => interpolationIdeal t (MvPolynomial.X : Fin 3 → S) i
local notation "D[" t "," i "]" => interpolationDifference t (MvPolynomial.X : Fin 3 → S) i

attribute [local instance] MvPolynomial.gradedAlgebra

theorem fiberDifference_homogeneous (t : K) (i : Fin 3) :
    (D[t,i]).IsHomogeneous 3 := by
  simpa only [interpolationDifference, MvPolynomial.algebraMap_eq] using
    (MvPolynomial.isHomogeneous_X_pow (i+1) 3).sub
      (MvPolynomial.isHomogeneous_C_mul_X_pow t (i+1+1) 3)

/-- The three ideal powers are homogeneous for total degree. -/
theorem fiberIdealPower_homogeneous (t : K) (i : Fin 3) (m : ℕ) :
    (J[t,i] ^ m).IsHomogeneous G := by
  have hJ : (J[t,i]).IsHomogeneous G := by
    apply Ideal.homogeneous_span
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact ⟨1, MvPolynomial.isHomogeneous_X K i⟩
    · exact ⟨3, fiberDifference_homogeneous t i⟩
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    intro n f _
    exact Submodule.mem_top
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hJ

/-- Extracting homogeneous degree `k+n` when one factor has degree `k`. -/
theorem fiber_homogeneousComponent_mul {f r : S} {k n : ℕ} (hf : f.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent (k+n) (f*r) = f * MvPolynomial.homogeneousComponent n r := by
  rw [mul_comm f r, mul_comm f]
  change MvPolynomial.weightedHomogeneousComponent (1 : Fin 3 → ℕ) (k+n) (r*f) =
    MvPolynomial.weightedHomogeneousComponent (1 : Fin 3 → ℕ) n r * f
  simpa only [Nat.add_sub_cancel_left] using
    MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (f := r) hf
      (show k ≤ k+n by omega)

private theorem fiber_pow_mono {I L : Ideal S} (h : I ≤ L) (m : ℕ) : I^m ≤ L^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

private theorem fiber_sup_pow_le (I L : Ideal S) (m : ℕ) : (I ⊔ L)^m ≤ I^m ⊔ L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono ih le_rfl).trans ?_
    rw [Ideal.mul_sup, Ideal.sup_mul]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right))
      (Ideal.mul_le_right.trans le_sup_right)

private theorem fiber_homogeneous_mem_add_coordinate {t : K} {i j k : Fin 3}
    (hik : i ≠ k)
    (hdeg : ∀ a : Fin 3 →₀ ℕ, a.degree = a i + a j + a k)
    (hk : MvPolynomial.X k ^ 3 ∈ J[t,i] ⊔ Ideal.span {MvPolynomial.X j})
    {f : S} {m N : ℕ} (hf : f.IsHomogeneous N) (hm : 3*m ≤ N) :
    f ∈ J[t,i]^m ⊔ Ideal.span {MvPolynomial.X j} := by
  classical
  let I : Ideal S := J[t,i]
  let L : Ideal S := Ideal.span {MvPolynomial.X j}
  let M : Ideal S := Ideal.span {MvPolynomial.X i, MvPolynomial.X k ^ 3}
  have hM : M ≤ I ⊔ L := by
    apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    · exact hk
  have hMP : M^m ≤ I^m ⊔ L := (fiber_pow_mono hM m).trans (fiber_sup_pow_le I L m)
  rw [f.as_sum]
  apply Ideal.sum_mem
  intro a ha
  by_cases hja : a j = 0
  · have htot : a i + a k = N := by
      have h : a.degree = N := by
        simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
          hf (MvPolynomial.mem_support_iff.mp ha)
      rwa [hdeg a, hja, add_zero] at h
    let b := min (a i) m
    have hb : b ≤ m := min_le_right _ _
    have hbi : b ≤ a i := min_le_left _ _
    have hka : 3*(m-b) ≤ a k := by
      dsimp [b]
      omega
    have hxi : (MvPolynomial.X i : S) ∈ M := Ideal.subset_span (by simp)
    have hxk : (MvPolynomial.X k : S)^3 ∈ M := Ideal.subset_span (by simp)
    have hpow := Ideal.mul_mem_mul (Ideal.pow_mem_pow hxi b) (Ideal.pow_mem_pow hxk (m-b))
    have hterm : MvPolynomial.X i ^ b * MvPolynomial.X k ^ (3*(m-b)) ∈ M^m := by
      simpa only [← pow_add, Nat.add_sub_of_le hb, ← pow_mul] using hpow
    apply hMP (Ideal.mem_of_dvd _ ?_ hterm)
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.monomial_dvd_monomial]
    refine ⟨Or.inr ?_, one_dvd _⟩
    intro b'
    rw [Finsupp.add_apply]
    by_cases hi : b' = i
    · subst b'
      simpa [Finsupp.single_eq_of_ne hik] using hbi
    · by_cases hkb : b' = k
      · subst b'
        simpa [Finsupp.single_eq_of_ne hik.symm] using hka
      · simp [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hkb]
  · exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr
      (MvPolynomial.X_dvd_monomial.mpr (Or.inr hja)))

private theorem fiber_next_cube_mem (t : K) (i : Fin 3) :
    (MvPolynomial.X (i+1) : S)^3 ∈ J[t,i] ⊔ Ideal.span {MvPolynomial.X (i+1+1)} := by
  let I : Ideal S := J[t,i]
  let L : Ideal S := Ideal.span {MvPolynomial.X (i+1+1)}
  have hd : D[t,i] ∈ I := Ideal.subset_span (by simp)
  have hz : (MvPolynomial.X (i+1+1) : S) ∈ L := Ideal.mem_span_singleton_self _
  have hmul : MvPolynomial.C t * MvPolynomial.X (i+1+1)^3 ∈ L :=
    L.mul_mem_left _ (L.pow_mem_of_mem hz 3 (by decide))
  have hsum := (I ⊔ L).add_mem (Ideal.mem_sup_left hd) (Ideal.mem_sup_right hmul)
  simpa only [interpolationDifference, MvPolynomial.algebraMap_eq, sub_add_cancel] using hsum

private theorem fiber_last_cube_mem {t : K} (ht : t ≠ 0) (i : Fin 3) :
    (MvPolynomial.X (i+1+1) : S)^3 ∈ J[t,i] ⊔ Ideal.span {MvPolynomial.X (i+1)} := by
  let I : Ideal S := J[t,i]
  let L : Ideal S := Ideal.span {MvPolynomial.X (i+1)}
  have hd : D[t,i] ∈ I := Ideal.subset_span (by simp)
  have hy : (MvPolynomial.X (i+1) : S) ∈ L := Ideal.mem_span_singleton_self _
  have hsub := (I ⊔ L).sub_mem (Ideal.mem_sup_right (L.pow_mem_of_mem hy 3 (by decide)))
    (Ideal.mem_sup_left hd)
  have hmul := (I ⊔ L).mul_mem_left (MvPolynomial.C t⁻¹) hsub
  have hform : MvPolynomial.C t⁻¹ * (MvPolynomial.X (i+1)^3 - D[t,i]) =
      MvPolynomial.X (i+1+1)^3 := by
    simp [interpolationDifference, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, ht]
  rwa [hform] at hmul

/-- A homogeneous class of degree at least `3m` is divisible by either
coordinate other than the distinguished variable in the quotient by `J_i^m`. -/
theorem fiber_divide_coordinate_surjective {t : K} (ht : t ≠ 0) {i j : Fin 3} (hj : j ≠ i)
    {m n : ℕ} {f : S} (hm : 3*m ≤ n+1) (hf : f.IsHomogeneous (n+1)) :
    ∃ r : S, r.IsHomogeneous n ∧ f - MvPolynomial.X j * r ∈ J[t,i]^m := by
  have hcases : ∀ i j : Fin 3, j ≠ i → j = i+1 ∨ j = i+1+1 := by decide
  have hmem : f ∈ J[t,i]^m ⊔ Ideal.span {MvPolynomial.X j} := by
    rcases hcases i j hj with rfl | rfl
    · exact fiber_homogeneous_mem_add_coordinate (Ne.symm (fiber_last_ne_self i))
        (fun a ↦ interpolationCyclicDegree a i) (fiber_last_cube_mem ht i) hf hm
    · apply fiber_homogeneous_mem_add_coordinate (Ne.symm (fiber_next_ne_self i))
        (fun a ↦ ?_) (fiber_next_cube_mem t i) hf hm
      rw [interpolationCyclicDegree a i, add_right_comm]
  obtain ⟨g, hg, b, hb, heq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
  let c := MvPolynomial.homogeneousComponent n r
  refine ⟨c, MvPolynomial.homogeneousComponent_isHomogeneous n r, ?_⟩
  have hc := congrArg (MvPolynomial.homogeneousComponent (n+1)) heq
  rw [map_add, MvPolynomial.homogeneousComponent_eq_self hf] at hc
  have hl : MvPolynomial.homogeneousComponent (n+1) (MvPolynomial.X j * r) =
      MvPolynomial.X j * c := by
    simpa only [Nat.add_comm] using fiber_homogeneousComponent_mul (f := MvPolynomial.X j)
      (r := r) (n := n) (MvPolynomial.isHomogeneous_X K j)
  rw [hl] at hc
  rw [← hc, add_sub_cancel_right]
  exact MvPolynomial.homogeneousComponent_mem_of_mem (fiberIdealPower_homogeneous t i m) hg _

/-- The same stable surjectivity holds for powers of either coordinate. -/
theorem fiber_divide_coordinate_pow_surjective {t : K} (ht : t ≠ 0) {i j : Fin 3} (hj : j ≠ i)
    {m n q : ℕ} {f : S} (hm : 3*m ≤ n+1) (hf : f.IsHomogeneous (n+q)) :
    ∃ r : S, r.IsHomogeneous n ∧ f - MvPolynomial.X j ^ q * r ∈ J[t,i]^m := by
  induction q generalizing f with
  | zero =>
    exact ⟨f, by simpa using hf, by simp⟩
  | succ q ih =>
    have hf' : f.IsHomogeneous ((n+q)+1) := by simpa only [Nat.add_succ] using hf
    obtain ⟨r, hr, hrel⟩ := fiber_divide_coordinate_surjective ht hj (m := m) (by omega) hf'
    obtain ⟨R, hR, hrel'⟩ := ih hr
    refine ⟨R, hR, ?_⟩
    have hform : f - MvPolynomial.X j ^ (q+1) * R =
        (f - MvPolynomial.X j * r) + MvPolynomial.X j * (r - MvPolynomial.X j ^ q * R) := by
      rw [pow_succ']
      ring
    rw [hform]
    exact Ideal.add_mem _ hrel (Ideal.mul_mem_left _ _ hrel')

/-- The stability input in §6 follows from coordinate division and cancellation. -/
theorem fiberQuotientsDivide {t : K} (ht : t ≠ 0) {m q n : ℕ} (hm : 3*m ≤ n+1) :
    FiberQuotientsDivide t m q n := by
  intro i
  dsimp only
  constructor
  · intro f hf
    obtain ⟨r, hr, hrel⟩ := fiber_divide_coordinate_pow_surjective ht (fiber_last_ne_self i) hm hf
    have he : fiberQuotientMap t m i (f - MvPolynomial.X (i+1+1)^q*r) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hrel
    rw [map_sub, sub_eq_zero] at he
    exact ⟨r, hr, he.symm⟩
  · intro f hhom hf
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hf
    clear hf hhom
    induction q with
    | zero => simpa using hmem
    | succ q ih =>
      apply ih
      apply fiber_last_cancel
      simpa only [pow_succ', mul_assoc] using hmem

end FRegularity
