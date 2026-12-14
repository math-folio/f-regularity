module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integer weights in the weak Frobenius regularity interpolation

The triangular intervals index the rows of the interpolation. Their weights ensure that
off-diagonal terms in the row equations have nonnegative valuation and can survive
reduction only in the prescribed order.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

/-- The triangular number `T_h`. -/
@[expose] def triangular (h : ℕ) : ℕ := (h + 1).choose 2

theorem triangular_eq (h : ℕ) : triangular h = h * (h + 1) / 2 := by
  simp [triangular, Nat.choose_two_right, Nat.mul_comm]

private theorem two_mul_triangular (h : ℕ) : 2 * triangular h = h * (h + 1) := by
  simpa [triangular, Nat.mul_comm] using (Nat.add_one_mul_choose_eq h 1).symm

@[simp] theorem triangular_zero : triangular 0 = 0 := by decide

theorem triangular_succ (h : ℕ) : triangular (h + 1) = triangular h + h + 1 := by
  simp [triangular, Nat.choose_succ_succ', Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem triangular_strictMono : StrictMono triangular :=
  strictMono_nat_of_lt_succ fun h => by rw [triangular_succ]; omega

private theorem le_triangular (h : ℕ) : h ≤ triangular h := by
  cases h with
  | zero => simp
  | succ h => rw [triangular_succ]; omega

private theorem exists_triangular_upper (n : ℕ) : ∃ i : ℕ, n < triangular (i + 1) :=
  ⟨n, (Nat.lt_succ_self n).trans_le (le_triangular (n + 1))⟩

private def rowIndex (n : ℕ) : ℕ := Nat.find (exists_triangular_upper n)

private theorem rowIndex_bounds (n : ℕ) :
    triangular (rowIndex n) ≤ n ∧ n < triangular (rowIndex n + 1) := by
  refine ⟨?_, Nat.find_spec (exists_triangular_upper n)⟩
  by_cases h : rowIndex n = 0
  · simp [h]
  · have hp : rowIndex n - 1 + 1 = rowIndex n := by omega
    have hmin := Nat.find_min (exists_triangular_upper n)
      (m := rowIndex n - 1) (show rowIndex n - 1 < rowIndex n by omega)
    simpa [hp] using hmin

private theorem rowIndex_eq {n i : ℕ} (hl : triangular i ≤ n)
    (hu : n < triangular (i + 1)) : rowIndex n = i := by
  have hle : rowIndex n ≤ i := Nat.find_min' (exists_triangular_upper n) hu
  refine le_antisymm hle (Nat.le_of_not_gt fun hlt => ?_)
  exact (Nat.not_lt_of_ge (triangular_strictMono.monotone hlt)) <|
    lt_of_le_of_lt hl (rowIndex_bounds n).2

/-- The positive `k(n)` such that `T_(k-1) ≤ n < T_k`. -/
def interpolationRowLength (n : ℕ) : ℕ := rowIndex n + 1

theorem interpolationRowLength_pos (n : ℕ) : 0 < interpolationRowLength n :=
  Nat.succ_pos _

theorem interpolationRowLength_spec (n : ℕ) :
    triangular (interpolationRowLength n - 1) ≤ n ∧ n < triangular (interpolationRowLength n) := by
  simpa [interpolationRowLength] using rowIndex_bounds n

theorem interpolationRowLength_unique {n k : ℕ} (hk : 0 < k)
    (hl : triangular (k - 1) ≤ n) (hu : n < triangular k) :
    interpolationRowLength n = k := by
  have hs : k - 1 + 1 = k := by omega
  exact (congrArg (· + 1)
    (rowIndex_eq hl (show n < triangular (k - 1 + 1) by simpa [hs] using hu))).trans hs

/-- A row index has a unique positive block length and a unique remainder. -/
theorem interpolation_row_decomposition (n : ℕ) :
    ∃! kr : ℕ × ℕ, 0 < kr.1 ∧ kr.2 < kr.1 ∧ n = triangular (kr.1 - 1) + kr.2 := by
  let k := interpolationRowLength n
  let r := n - triangular (k - 1)
  have hk := interpolationRowLength_pos n
  change 0 < k at hk
  obtain ⟨hl, hu⟩ := interpolationRowLength_spec n
  change triangular (k - 1) ≤ n at hl
  change n < triangular k at hu
  have hs : triangular k = triangular (k - 1) + k := by
    have he : k - 1 + 1 = k := by omega
    simpa only [he, Nat.add_assoc] using triangular_succ (k - 1)
  refine ⟨(k, r), ⟨hk, by change r < k; omega,
    by change n = triangular (k - 1) + r; omega⟩, fun kr ⟨hk', hr', hn'⟩ => ?_⟩
  have hs' : kr.1 - 1 + 1 = kr.1 := by omega
  have hu' : n < triangular kr.1 := by
    calc
      n < triangular (kr.1 - 1) + (kr.1 - 1) + 1 := by omega
      _ = triangular kr.1 := (triangular_succ _).symm.trans (congrArg triangular hs')
  have he := interpolationRowLength_unique hk' (show triangular (kr.1 - 1) ≤ n by omega) hu'
  refine Prod.ext he.symm ?_
  change kr.2 = n - triangular (interpolationRowLength n - 1)
  rw [he]
  omega

/-- The weight function `g(n)` of the manuscript. -/
@[expose] def interpolationG (n : ℕ) : ℕ :=
  3 * (interpolationRowLength n).choose 3 +
    3 * (n - triangular (interpolationRowLength n - 1)) * (interpolationRowLength n - 1) / 2

/-- The integer `d_n=g(n)+2n`. -/
@[expose] def interpolationD (n : ℕ) : ℕ := interpolationG n + 2 * n

/-- The integer `f(n)=g(n)+3n`. -/
@[expose] def interpolationF (n : ℕ) : ℕ := interpolationG n + 3 * n

/-- The valuation assigned to a selected point, measured in its own row. -/
@[expose] def interpolationWeight (n : ℕ) (j : ℤ) : ℤ := interpolationD n - j

/-- The precision `G_H` of the interpolation. -/
@[expose] def interpolationCutoff (H : ℕ) : ℕ := 3 * H.choose 3

private theorem interpolationG_triangular_add {k r : ℕ} (hr : r < k + 1) :
    interpolationG (triangular k + r) = 3 * (k + 1).choose 3 + 3 * r * k / 2 := by
  have hi : rowIndex (triangular k + r) = k :=
    rowIndex_eq (by omega) (by rw [triangular_succ]; omega)
  simp [interpolationG, interpolationRowLength, hi]

private theorem interpolationG_triangular_add_le {k r : ℕ} (hr : r ≤ k + 1) :
    interpolationG (triangular k + r) = 3 * (k + 1).choose 3 + 3 * r * k / 2 := by
  by_cases hr' : r < k + 1
  · exact interpolationG_triangular_add hr'
  · have hrEq : r = k + 1 := by omega
    subst r
    have hnext := interpolationG_triangular_add (k := k + 1) (r := 0) (by omega)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_div] at hnext
    rw [show triangular k + (k + 1) = triangular (k + 1) by rw [triangular_succ]; omega,
      hnext, Nat.choose_succ_succ' (k + 1) 2]
    have hdouble : 3 * (k + 1) * k = 2 * (3 * triangular k) := by
      calc
        3 * (k + 1) * k = 3 * (k * (k + 1)) := by ring
        _ = 2 * (3 * triangular k) := by rw [← two_mul_triangular]; ring
    change 3 * (triangular k + (k + 1).choose 3) =
      3 * (k + 1).choose 3 + 3 * (k + 1) * k / 2
    omega

private theorem rowIndex_remainder (n : ℕ) :
    n = triangular (rowIndex n) + (n - triangular (rowIndex n)) ∧
      n - triangular (rowIndex n) < rowIndex n + 1 := by
  obtain ⟨hl, hu⟩ := rowIndex_bounds n
  rw [triangular_succ] at hu
  omega

/-- The weight function increases weakly across and within triangular intervals. -/
theorem interpolationG_monotone : Monotone interpolationG := by
  refine monotone_nat_of_le_succ fun n => ?_
  obtain ⟨hn, hr⟩ := rowIndex_remainder n
  let k := rowIndex n
  let r := n - triangular k
  change n = triangular k + r at hn
  change r < k + 1 at hr
  rw [hn, Nat.add_assoc, interpolationG_triangular_add hr,
    interpolationG_triangular_add_le (show r + 1 ≤ k + 1 by omega)]
  exact Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 3 (by omega)))) _

/-- The floor inequalities (3) in the manuscript. -/
theorem interpolation_step (n : ℕ) :
    interpolationG (n + interpolationRowLength n) ≤ interpolationF n ∧
      interpolationF n < interpolationG (n + interpolationRowLength n + 1) := by
  obtain ⟨hn, hr⟩ := rowIndex_remainder n
  let k := rowIndex n
  let r := n - triangular k
  change n = triangular k + r at hn
  change r < k + 1 at hr
  have hlen : interpolationRowLength n = k + 1 := rfl
  have hn' : n + interpolationRowLength n = triangular (k + 1) + r := by
    rw [hlen, triangular_succ]; omega
  have hn'' : n + interpolationRowLength n + 1 = triangular (k + 1) + (r + 1) := by
    rw [hn', Nat.add_assoc]
  have hg : interpolationG n = 3 * (k + 1).choose 3 + 3 * r * k / 2 :=
    hn.symm ▸ interpolationG_triangular_add hr
  have hf : interpolationF n = 3 * (k + 2).choose 3 + 3 * r * (k + 2) / 2 := by
    rw [interpolationF, hg, Nat.choose_succ_succ' (k + 1) 2]
    change 3 * (k + 1).choose 3 + 3 * r * k / 2 + 3 * n =
      3 * (triangular k + (k + 1).choose 3) + 3 * r * (k + 2) / 2
    simp only [Nat.mul_add]
    omega
  rw [hn'', hn', interpolationG_triangular_add (show r < k + 1 + 1 by omega),
    interpolationG_triangular_add_le (show r + 1 ≤ k + 1 + 1 by omega), hf]
  change 3 * (k + 2).choose 3 + 3 * r * (k + 1) / 2 ≤
      3 * (k + 2).choose 3 + 3 * r * (k + 2) / 2 ∧
    3 * (k + 2).choose 3 + 3 * r * (k + 2) / 2 <
      3 * (k + 2).choose 3 + 3 * (r + 1) * (k + 1) / 2
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega

/-- The lower bound on a selected point's weight, including the positive gap. -/
theorem interpolation_weight_lower {n : ℕ} {j : ℤ}
    (h : j ≤ 2 * (n : ℤ) - interpolationRowLength n) :
    (interpolationG n : ℤ) + interpolationRowLength n ≤ interpolationWeight n j := by
  simp only [interpolationWeight, interpolationD, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

theorem interpolation_weight_pos {n : ℕ} {j : ℤ}
    (h : j ≤ 2 * (n : ℤ) - interpolationRowLength n) : 0 < interpolationWeight n j := by
  have hpos := interpolationRowLength_pos n
  have hlower := interpolation_weight_lower h
  omega

/-- The selected point lies in a second row through its second coordinate. -/
theorem interpolation_row_compare_y {n m : ℕ} (hm : m ≤ n + interpolationRowLength n)
    (hnm : 0 < n ∨ 0 < m) :
    0 ≤ interpolationWeight n (-(m : ℤ)) + (n + m : ℤ) - interpolationD m ∧
      (interpolationWeight n (-(m : ℤ)) + (n + m : ℤ) - interpolationD m = 0 → n < m) := by
  have hnonneg := (interpolationG_monotone hm).trans (interpolation_step n).1
  have hstrict (hmn : m ≤ n) : interpolationG m < interpolationF n := by
    have hmono := interpolationG_monotone hmn
    simp only [interpolationF]
    omega
  simp only [interpolationWeight, interpolationD, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨?_, fun heq => Nat.lt_of_not_ge (fun hmn => ?_)⟩
  · simp only [interpolationF] at hnonneg
    omega
  · have h := hstrict hmn
    simp only [interpolationF] at h
    omega

/-- A selected point in a second row through its third coordinate has strictly
larger weight than the valuation required there. -/
theorem interpolation_row_compare_z {n m : ℕ} (hm : m + interpolationRowLength n ≤ n) :
    0 < interpolationWeight n (n + m : ℤ) - n - interpolationD m := by
  have hlen : interpolationRowLength n = rowIndex n + 1 := rfl
  have hn := (rowIndex_bounds n).2
  rw [triangular_succ] at hn
  have hm' : m < triangular (rowIndex n) := by omega
  have hrow : rowIndex m < rowIndex n := by
    refine Nat.lt_of_not_ge fun hle => ?_
    exact (Nat.not_lt_of_ge ((triangular_strictMono.monotone hle).trans
      (rowIndex_bounds m).1)) hm'
  have hlen' : interpolationRowLength m = rowIndex m + 1 := rfl
  have hstrict := (interpolation_step m).2.trans_le
    (interpolationG_monotone (show m + interpolationRowLength m + 1 ≤ n by omega))
  simp only [interpolationWeight, interpolationD, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [interpolationF] at hstrict
  omega

/-- A selected point through the second coordinate cannot also be selected in that
second row. The other cyclic orientation follows by exchanging the two rows. -/
theorem interpolation_selected_rows_disjoint {n m : ℕ}
    (hn : m ≤ n + interpolationRowLength n)
    (hm : (n + m : ℤ) ≤ 2 * (m : ℤ) - interpolationRowLength m) : False := by
  have hmpos := interpolationRowLength_pos m
  have hy := (interpolation_row_compare_y hn (Or.inr (by omega))).1
  have hz := interpolation_row_compare_z (n := m) (m := n) (by omega)
  simp only [interpolationWeight] at hy hz
  omega

/-- Every coordinate of a selected point is at least `-T_H`. -/
theorem interpolation_coordinate_bounds {H n : ℕ} {j : ℤ} (hH : 3 ≤ H)
    (hn : n ≤ triangular (H - 1))
    (hlo : -(n : ℤ) - interpolationRowLength n ≤ j)
    (hhi : j ≤ 2 * (n : ℤ) - interpolationRowLength n) :
    -(triangular H : ℤ) ≤ -(n : ℤ) ∧ -(triangular H : ℤ) ≤ j ∧
      -(triangular H : ℤ) ≤ (n : ℤ) - j := by
  have hindex : rowIndex n ≤ H - 1 :=
    triangular_strictMono.le_iff_le.mp ((rowIndex_bounds n).1.trans hn)
  have hlen : interpolationRowLength n = rowIndex n + 1 := rfl
  have hs := triangular_succ (H - 1)
  rw [show H - 1 + 1 = H by omega] at hs
  omega

/-- The common exponent removed from the coefficient equations is nonnegative. -/
theorem interpolation_exponent_shift_nonneg {H n h : ℕ} (hH : 3 ≤ H)
    (hn : n ≤ triangular (H - 1)) (hh : h ≤ 3 * n) : h ≤ triangular H + interpolationD n := by
  have hle := hn.trans (triangular_strictMono.monotone (show H - 1 ≤ H by omega))
  simp only [interpolationD]
  omega

theorem interpolationG_at_cutoff {H : ℕ} (hH : 0 < H) :
    interpolationG (triangular (H - 1)) = interpolationCutoff H := by
  have hg := interpolationG_triangular_add (k := H - 1) (r := 0) (by omega)
  simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_div] at hg
  rw [show H - 1 + 1 = H by omega] at hg
  exact hg

/-- A point through the second coordinate vanishes to the full precision if the
second row lies beyond the cutoff. -/
theorem interpolation_weight_truncated_y {H n m : ℕ} (hH : 3 ≤ H)
    (hn : n ≤ triangular (H - 1)) (hm : triangular (H - 1) < m)
    (hlo : m ≤ n + interpolationRowLength n) :
    (interpolationCutoff H : ℤ) ≤ interpolationWeight n (-(m : ℤ)) := by
  have hcross := (interpolation_row_compare_y hlo (Or.inr (by omega))).1
  have hg := interpolationG_monotone hm.le
  rw [interpolationG_at_cutoff (by omega : 0 < H)] at hg
  simp only [interpolationD, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcross
  omega

/-- A point through the third coordinate vanishes to the full precision if the
second row lies beyond the cutoff. -/
theorem interpolation_weight_truncated_z {H n m : ℕ} (_hH : 3 ≤ H)
    (hn : n ≤ triangular (H - 1)) (hm : triangular (H - 1) < m)
    (hhi : m + interpolationRowLength n ≤ n) :
    (interpolationCutoff H : ℤ) ≤ interpolationWeight n (n + m : ℤ) := by
  omega

/-- The cubic numerator of the precision at `H = h + 2`. -/
theorem two_mul_interpolationCutoff (h : ℕ) :
    2 * interpolationCutoff (h + 2) = h * (h + 1) * (h + 2) := by
  have hchoose : (h + 2) * triangular h = (h + 2).choose 3 * 3 :=
    Nat.add_one_mul_choose_eq (h + 1) 2
  calc
    2 * interpolationCutoff (h + 2) = 2 * ((h + 2) * triangular h) := by
      rw [interpolationCutoff, hchoose, Nat.mul_comm 3]
    _ = (h + 2) * (2 * triangular h) := by ring
    _ = h * (h + 1) * (h + 2) := by rw [two_mul_triangular]; ring

private theorem interpolation_cutoff_budget {ell M h : ℕ}
    (hh : 4 ≤ h) (hM : 14 * (M * ell) ≤ h) :
    M * (ell * (3 * triangular (h + 3) + 4)) ≤ interpolationCutoff (h + 2) := by
  have hproduct : (h + 3) * (h + 4) ≤ 4 * (h * h) := by
    calc
      (h + 3) * (h + 4) ≤ (2 * h) * (2 * h) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (h * h) := by ring
  have hsquare : 4 ≤ h * h := (by decide : 4 ≤ 4 * 4).trans (Nat.mul_le_mul hh hh)
  have htri : 2 * triangular (h + 3) = (h + 3) * (h + 4) :=
    two_mul_triangular (h + 3)
  have hT : 3 * triangular (h + 3) + 4 ≤ 7 * (h * h) := by omega
  have hc : h * (h * h) ≤ 2 * interpolationCutoff (h + 2) := by
    rw [two_mul_interpolationCutoff, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hscaled : 2 * (M * (ell * (3 * triangular (h + 3) + 4))) ≤
      2 * interpolationCutoff (h + 2) := calc
    _ = (2 * (M * ell)) * (3 * triangular (h + 3) + 4) := by ring
    _ ≤ (2 * (M * ell)) * (7 * (h * h)) := Nat.mul_le_mul_left _ hT
    _ = (14 * (M * ell)) * (h * h) := by ring
    _ ≤ h * (h * h) := Nat.mul_le_mul_right _ hM
    _ ≤ _ := hc
  omega

/-- For each fixed `ell > 0` and `M`, all sufficiently large `q` admit the maximal
`H` of §4 with enough precision. All bounds use integer arithmetic. -/
theorem exists_interpolation_parameters_maximal {ell M : ℕ} (hell : 0 < ell) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∃ H ≥ 3, ell * (3 * triangular H + 4) ≤ q - 1 ∧
      M * q ≤ interpolationCutoff H ∧
      ∀ K : ℕ, ell * (3 * triangular K + 4) ≤ q - 1 → K ≤ H := by
  let cost (i : ℕ) := ell * (3 * triangular i + 4)
  have hcost : Monotone cost := fun _ _ hij =>
    Nat.mul_le_mul_left ell (by have h := triangular_strictMono.monotone hij; omega)
  let base := 14 * (M * ell) + 6
  refine ⟨cost base + 1, fun q hq => ?_⟩
  have hex : ∃ i, q - 1 < cost i := by
    have htri := le_triangular q
    have hmul : 3 * triangular q + 4 ≤ cost q := by
      exact Nat.le_mul_of_pos_left _ hell
    exact ⟨q, by omega⟩
  let i := Nat.find hex
  have hi : q - 1 < cost i := Nat.find_spec hex
  have hbase : base < i := by
    refine Nat.lt_of_not_ge fun hle => ?_
    have h := hcost hle
    omega
  let H := i - 1
  have hiH : i = H + 1 := by omega
  have hbaseH : base ≤ H := by omega
  have hfit : cost H ≤ q - 1 :=
    Nat.le_of_not_gt (Nat.find_min hex (m := H) (show H < i by omega))
  have hqH : q ≤ cost (H + 1) := by rw [← hiH]; omega
  have hbudget := interpolation_cutoff_budget (h := H - 2) (ell := ell) (M := M)
    (by omega) (by omega)
  rw [show H - 2 + 3 = H + 1 by omega, show H - 2 + 2 = H by omega] at hbudget
  refine ⟨H, by omega, hfit, (Nat.mul_le_mul_left M hqH).trans hbudget, fun K hK => ?_⟩
  refine Nat.le_of_not_gt fun hlt => ?_
  exact (Nat.not_le_of_gt hi) ((hcost (hiH ▸ hlt)).trans hK)

/-- The two inequalities of §4 for all sufficiently large integers `q`. -/
theorem exists_interpolation_parameters {ell M : ℕ} (hell : 0 < ell) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∃ H ≥ 3, ell * (3 * triangular H + 4) ≤ q - 1 ∧
      M * q ≤ interpolationCutoff H := by
  obtain ⟨Q, hQ⟩ := exists_interpolation_parameters_maximal (M := M) hell
  exact ⟨Q, fun q hq => let ⟨H, hH, hfit, hbudget, _⟩ := hQ q hq; ⟨H, hH, hfit, hbudget⟩⟩

/-- The integer choice at every sufficiently large Frobenius exponent, with the
precision expressed as a floor as in §4. -/
theorem exists_frobenius_interpolation_parameters {p ell M : ℕ} (hp : 1 < p) (hell : 0 < ell) :
    ∃ E : ℕ, ∀ e ≥ E, ∃ H ≥ 3, ell * (3 * triangular H + 4) ≤ p ^ e - 1 ∧
      M ≤ interpolationCutoff H / p ^ e := by
  obtain ⟨E, hE⟩ := exists_interpolation_parameters (M := M) hell
  refine ⟨E, fun e he => ?_⟩
  obtain ⟨H, hH, hfit, hbudget⟩ := hE (p ^ e) (he.trans (Nat.lt_pow_self hp).le)
  exact ⟨H, hH, hfit, (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr hbudget⟩

end FRegularity
