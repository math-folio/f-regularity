module

public import FRegularity.GenericFiber.FGenericFiberQuotientStable
public import FRegularity.GenericFiber.FGenericFiberSimultaneousEdges

/-!
# Restriction divisibility and the kernel of the three edge restrictions
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {K : Type u} [Field K]

local notation "S" => InterpolationPolynomialRing K
local notation "J[" t "," i "]" => interpolationIdeal t (MvPolynomial.X : Fin 3 → S) i
local notation "D[" t "," i "]" => interpolationDifference t (MvPolynomial.X : Fin 3 → S) i

/-- An element of `J_i^m` restricts to an element of `(D_i^m)` on edge `i`. -/
theorem fiber_restriction_dvd {t : K} {m : ℕ} {i : Fin 3} {f : S}
    (hf : f ∈ J[t,i]^m) : D[t,i]^m ∣ fiberErase i f := by
  cases m with
  | zero => simp
  | succ m =>
    rw [interpolationIdeal, fiber_pair_power_succ, Submodule.mem_sup] at hf
    obtain ⟨a, ha, b, hb, heq⟩ := hf
    obtain ⟨A, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨B, _, rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
    refine ⟨fiberErase i A, ?_⟩
    rw [← heq, map_add, map_mul, map_pow, fiberErase_difference, map_mul,
      fiberErase_X_same, zero_mul, add_zero]

/-- A normalized edge restriction has degree `d` and is fixed by its edge projection. -/
theorem fiber_restriction_exists_normalized {t : K} {d m : ℕ} {f : S}
    (hf : f ∈ genericFiberPiece t d m) (i : Fin 3) :
    ∃ h : S, h.IsHomogeneous d ∧ fiberErase i h = h ∧ fiberErase i f = D[t,i]^m * h := by
  rw [mem_genericFiberPiece] at hf
  obtain ⟨h, heq⟩ := fiber_restriction_dvd (hf.2 i)
  let g := MvPolynomial.homogeneousComponent d h
  have hh := congrArg (MvPolynomial.homogeneousComponent (d+3*m)) heq
  rw [MvPolynomial.homogeneousComponent_eq_self (fiberErase_homogeneous i hf.1),
    Nat.add_comm d, fiber_homogeneousComponent_mul ((fiberDifference_homogeneous t i).pow m)] at hh
  refine ⟨fiberErase i g, fiberErase_homogeneous i (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
    fiberErase_idem i g, ?_⟩
  have he := congrArg (fiberErase i) hh
  simpa only [fiberErase_idem, map_mul, map_pow, fiberErase_difference] using he

/-- Vanishing on all three coordinate planes forces divisibility by `Δ`. -/
theorem fiber_delta_dvd_of_erase_zero {f : S} (hf : ∀ i, fiberErase i f = 0) :
    (interpolationDelta : S) ∣ f := by
  let x : Fin 3 → S := MvPolynomial.X
  have hd (i : Fin 3) : x i ∣ f := fiberErase_eq_zero_iff.mp (hf i)
  obtain ⟨a, ha⟩ := hd 0
  have h1 : x 1 ∣ a := by
    have hp : Prime (x 1) := MvPolynomial.prime_X
    have hh : x 1 ∣ x 0 * a := ha ▸ hd 1
    exact (hp.dvd_mul.mp hh).resolve_left (by simp [x])
  obtain ⟨b, hb⟩ := h1
  have h2 : x 2 ∣ b := by
    have hp : Prime (x 2) := MvPolynomial.prime_X
    have hh : x 2 ∣ x 0 * (x 1 * b) := by rw [← hb, ← ha]; exact hd 2
    have hh' := (hp.dvd_mul.mp hh).resolve_left (by simp [x])
    exact (hp.dvd_mul.mp hh').resolve_left (by simp [x])
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, ?_⟩
  rw [ha, hb, hc, interpolationDelta, Fin.prod_univ_three]
  simp only [x, mul_assoc]

/-- The kernel formula of §5. Each of the three cubics survives setting
its own or either of the other two coordinates to zero when `t ≠ 0`. -/
theorem fiber_restrictions_kernel {t : K} (ht : t ≠ 0) {d m : ℕ} {f : S}
    (hf : f ∈ genericFiberPiece t d (m+1)) (hres : ∀ i, fiberErase i f = 0) :
    ∃ r : S, r ∈ genericFiberPiece t d m ∧ f = interpolationDelta * r := by
  obtain ⟨r, hr⟩ := fiber_delta_dvd_of_erase_zero hres
  rw [mem_genericFiberPiece] at hf
  let r' := MvPolynomial.homogeneousComponent (d+3*m) r
  have hidx : d+3*(m+1) = 3+(d+3*m) := by omega
  have hform : f = interpolationDelta * r' := by
    have h := congrArg (MvPolynomial.homogeneousComponent (d+3*(m+1))) hr
    rw [MvPolynomial.homogeneousComponent_eq_self hf.1, hidx,
      fiber_homogeneousComponent_mul interpolationDelta_homogeneous] at h
    exact h
  refine ⟨r', mem_genericFiberPiece.mpr ⟨MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩,
    hform⟩
  intro i
  have hi := hf.2 i
  rw [hform, interpolationDelta, prod_fin_three_cyclic _ i] at hi
  simp only [mul_assoc] at hi
  exact fiber_last_cancel (fiber_next_cancel ht (fiber_divide_own hi))

/-- A multiple of `Δ` by an element of `V(d,m)` lies in `V(d,m+1)` and
vanishes on each edge. Together with `fiber_restrictions_kernel` this gives
both inclusions in the kernel formula of §5. -/
theorem fiber_restrictions_kernel_iff {t : K} (ht : t ≠ 0) {d m : ℕ} {f : S} :
    (f ∈ genericFiberPiece t d (m+1) ∧ ∀ i, fiberErase i f = 0) ↔
      ∃ r : S, r ∈ genericFiberPiece t d m ∧ f = interpolationDelta * r := by
  constructor
  · exact fun ⟨hf, hres⟩ ↦ fiber_restrictions_kernel ht hf hres
  · rintro ⟨r, hr, rfl⟩
    constructor
    · have hm := genericFiberPiece_mul (genericFiberPiece_delta_pow t 1) hr
      simpa only [pow_one, zero_add, Nat.add_comm 1] using hm
    · intro i
      rw [interpolationDelta, prod_fin_three_cyclic _ i]
      simp only [map_mul, fiberErase_X_same, zero_mul]

end FRegularity
