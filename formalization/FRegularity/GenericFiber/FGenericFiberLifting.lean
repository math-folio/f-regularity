module

public import FRegularity.GenericFiber.FGenericFiberPiece

/-!
# Simultaneous lifting of the alternating corrections in §6
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open scoped BigOperators

universe u

variable {K : Type u} [CommRing K]

/-- Quotient by the power of the ideal in one cyclic direction. -/
abbrev fiberQuotient (t : K) (m : ℕ) (i : Fin 3) :=
  InterpolationPolynomialRing K ⧸ interpolationIdeal t MvPolynomial.X i ^ m

/-- The projection to one of the three quotients. -/
@[expose] noncomputable def fiberQuotientMap (t : K) (m : ℕ) (i : Fin 3) :
    InterpolationPolynomialRing K →+* fiberQuotient t m i :=
  Ideal.Quotient.mk _

/-- Equation (9), described using homogeneous representatives in each quotient. -/
@[expose] def FiberQuotientsLift (t : K) (m n : ℕ) : Prop :=
  ∀ f : Fin 3 → InterpolationPolynomialRing K,
    (∀ i, (f i).IsHomogeneous n) → ∃ g : InterpolationPolynomialRing K,
      g.IsHomogeneous n ∧ ∀ i, fiberQuotientMap t m i g = fiberQuotientMap t m i (f i)

/-- Multiplication by the last variable to the `q`-th power has the required
surjectivity and cancellation in the three cyclic quotients. -/
@[expose] def FiberQuotientsDivide (t : K) (m q n : ℕ) : Prop :=
  ∀ i : Fin 3,
    let π := fiberQuotientMap t m i
    let z := (MvPolynomial.X (i + 1 + 1) : InterpolationPolynomialRing K) ^ q
    (∀ f : InterpolationPolynomialRing K, f.IsHomogeneous (n + q) →
      ∃ r : InterpolationPolynomialRing K, r.IsHomogeneous n ∧ π (z * r) = π f) ∧
    (∀ f : InterpolationPolynomialRing K, f.IsHomogeneous (n + q) →
      π (z * f) = 0 → π f = 0)

private theorem fiberPivotEntries_homogeneous (k j : Fin 3)
    {n : ℕ} {r : Fin 3 → InterpolationPolynomialRing K}
    (hr : ∀ i, (r i).IsHomogeneous n) : (fiberPivotEntries k r j).IsHomogeneous n := by
  fin_cases k <;> fin_cases j <;> simp [fiberPivotEntries, hr,
    MvPolynomial.isHomogeneous_zero, MvPolynomial.IsHomogeneous.neg]

private theorem fiberCorrection_homogeneous {n q : ℕ}
    {x r : Fin 3 → InterpolationPolynomialRing K}
    (hx : ∀ i, (x i).IsHomogeneous q) (hr : ∀ i, (r i).IsHomogeneous n)
    (j : Fin 3) : (fiberCorrection x r j).IsHomogeneous (n + q) := by
  fin_cases j
  · exact ((hr 0).mul (hx 1)).add ((hr 1).mul (hx 2))
  · exact ((hr 0).neg.mul (hx 0)).add ((hr 2).mul (hx 2))
  · exact ((hr 1).neg.mul (hx 0)).sub ((hr 2).mul (hx 1))

/-- The alternating corrections convert an ambient decomposition into one
whose coefficients belong to all three ideal powers. -/
theorem fiber_coefficients_mem_of_lift_divide {t : K} {m n q : ℕ}
    (hlift : FiberQuotientsLift t m n) (hdivide : FiberQuotientsDivide t m q n)
    {f : InterpolationPolynomialRing K} {h : Fin 3 → InterpolationPolynomialRing K}
    (hf : ∀ i, f ∈ interpolationIdeal t MvPolynomial.X i ^ m)
    (hh : ∀ i, (h i).IsHomogeneous (n + q))
    (hhf : f = ∑ i, MvPolynomial.X i ^ q * h i) :
    ∃ H : Fin 3 → InterpolationPolynomialRing K,
      (∀ i, (H i).IsHomogeneous (n + q) ∧
        ∀ j, H i ∈ interpolationIdeal t MvPolynomial.X j ^ m) ∧
      f = ∑ i, MvPolynomial.X i ^ q * H i := by
  classical
  let x : Fin 3 → InterpolationPolynomialRing K := fun i ↦ MvPolynomial.X i ^ q
  have hx (i : Fin 3) : (x i).IsHomogeneous q := MvPolynomial.isHomogeneous_X_pow i q
  have hlocal (j : Fin 3) : ∃ L : Fin 3 → InterpolationPolynomialRing K,
      (∀ i, (L i).IsHomogeneous n) ∧
      ∀ i, fiberQuotientMap t m j (fiberCorrection x L i) = fiberQuotientMap t m j (h i) := by
    let π := fiberQuotientMap t m j
    let k := j + 1 + 1
    have hdiv (i : Fin 3) := (hdivide j).1 (h i) (hh i)
    choose r hr hrq using hdiv
    refine ⟨fiberPivotEntries k r, fun i ↦ fiberPivotEntries_homogeneous k i hr, fun i ↦ ?_⟩
    rw [fiberCorrection_map]
    have hm : π ∘ fiberPivotEntries k r = fiberPivotEntries k (π ∘ r) :=
      funext fun a ↦ fiberPivotEntries_map π k r a
    rw [hm]
    refine fiberCorrection_of_relation (π ∘ x) (π ∘ h) (π ∘ r) k ?_ ?_ ?_ i
    · have hfq : π f = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hf j)
      rw [hhf, map_sum] at hfq
      simpa only [Function.comp_apply, map_mul, x] using hfq
    · intro a
      simpa only [map_mul, Function.comp_apply, x, k] using hrq a
    · intro ha
      let g := ∑ b, x b * r b
      have hg : g.IsHomogeneous (n + q) := by
        apply Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 3) K (n + q))
        intro b _
        simpa only [MvPolynomial.mem_homogeneousSubmodule, Nat.add_comm] using (hx b).mul (hr b)
      have hgq : π (x k * g) = 0 := by
        simpa only [g, map_mul, map_sum, Function.comp_apply] using ha
      simpa only [g, map_sum, map_mul, Function.comp_apply] using (hdivide j).2 g hg hgq
  choose L hL hLq using hlocal
  have hentries (i : Fin 3) := hlift (fun j ↦ L j i) (fun j ↦ hL j i)
  choose M hM hMq using hentries
  let H (i : Fin 3) := h i - fiberCorrection x M i
  refine ⟨H, fun i ↦ ⟨(hh i).sub (fiberCorrection_homogeneous hx hM i), fun j ↦ ?_⟩, ?_⟩
  · apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change fiberQuotientMap t m j (H i) = 0
    have hMeq : fiberQuotientMap t m j ∘ M = fiberQuotientMap t m j ∘ L j :=
      funext fun a ↦ hMq a j
    dsimp only [H]
    rw [map_sub, fiberCorrection_map, hMeq, ← fiberCorrection_map, hLq j i, sub_self]
  · exact hhf.trans (fiberCorrection_sub x h M).symm

/-- The coefficient inclusion in (10). The two inputs are (9) in degree
`3m+1` and multiplication in the individual quotients, with `m=q+1`. -/
theorem fiber_final_inclusion {t : K} {q : ℕ}
    (hlift : FiberQuotientsLift t (q + 1) (3 * (q + 1) + 1))
    (hdivide : FiberQuotientsDivide t (q + 1) q (3 * (q + 1) + 1))
    {f : InterpolationPolynomialRing K} (hf : f ∈ genericFiberPiece t (2*q+1) (q+1)) :
    ∃ H : Fin 3 → InterpolationPolynomialRing K,
      (∀ i, H i ∈ genericFiberPiece t (q+1) (q+1)) ∧ f = ∑ i, MvPolynomial.X i ^ q * H i := by
  rw [mem_genericFiberPiece] at hf
  obtain ⟨h, hh, hhf⟩ := fiber_homogeneous_exists_coefficients
    (K := K) (q := q) (n := 3 * (q + 1) + 1 + q) (f := f) (by omega)
    (by convert hf.1 using 1; omega)
  obtain ⟨H, hH, hHf⟩ := fiber_coefficients_mem_of_lift_divide hlift hdivide hf.2 hh hhf
  exact ⟨H, fun i ↦ mem_genericFiberPiece.mpr
    ⟨by convert (hH i).1 using 1; omega, (hH i).2⟩, hHf⟩

/-- The equality (10), expressed by the existence of three homogeneous coefficients. -/
theorem fiber_final_membership_iff {t : K} {q : ℕ}
    (hlift : FiberQuotientsLift t (q + 1) (3 * (q + 1) + 1))
    (hdivide : FiberQuotientsDivide t (q + 1) q (3 * (q + 1) + 1))
    (f : InterpolationPolynomialRing K) : f ∈ genericFiberPiece t (2*q+1) (q+1) ↔
      ∃ H : Fin 3 → InterpolationPolynomialRing K,
        (∀ i, H i ∈ genericFiberPiece t (q+1) (q+1)) ∧ f = ∑ i, MvPolynomial.X i ^ q * H i := by
  constructor
  · exact fiber_final_inclusion hlift hdivide
  · rintro ⟨H, hH, rfl⟩
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi := mem_genericFiberPiece.mp (hH i)
    refine mem_genericFiberPiece.mpr ⟨?_, fun j ↦ Ideal.mul_mem_left _ _ (hi.2 j)⟩
    have hd : q + (q+1+3*(q+1)) = 2*q+1+3*(q+1) := by omega
    simpa only [hd] using (MvPolynomial.isHomogeneous_X_pow i q).mul hi.1

end FRegularity
