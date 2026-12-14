module

public import FRegularity.Interpolation.FInterpolationMatrix
public import FRegularity.Interpolation.FInterpolationMatrixGeometry

/-!
# The simultaneous equations for the selected interpolation points

This instantiates the block determinant argument with the weighted lattice points.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open scoped BigOperators

variable {A : Type u} [CommRing A]

/-- The contribution of a lattice point of weight `weight` to one equation,
before multiplying by the unknown for that point. -/
@[expose] def interpolationEquationTerm (t : A) (H : ℕ) (r : InterpolationSystemIndex H)
    (point : Fin 3 → ℤ) (weight : ℤ) : A :=
  if point r.1.1 = -(r.1.2.val : ℤ) then
    (((triangular H : ℤ) + point (r.1.1 + 1)).toNat.choose r.2.val : A) *
      t ^ (weight + point (r.1.1 + 1) - interpolationD r.1.2.val).toNat
  else 0

private def interpolationMatrix (t : A) (H : ℕ) :
    Matrix (InterpolationSystemIndex H) (InterpolationSystemIndex H) A :=
  Matrix.of fun r a ↦
    interpolationEquationTerm t H r (interpolationPoint a) (interpolationSelectedWeight a)

private def interpolationBlockStart (H : ℕ) (r : InterpolationRow H) : ℕ :=
  ((triangular H : ℤ) - r.2.val - interpolationRowLength r.2.val).toNat

private theorem interpolationMatrix_diag (t : A) {H : ℕ} (hH : 3 ≤ H)
    (r : InterpolationRow H) (h k : Fin (3 * r.2.val + 1)) :
    interpolationMatrix t H ⟨r, h⟩ ⟨r, k⟩ =
      ((interpolationBlockStart H r + k.val).choose h.val : A) := by
  have hl := interpolationPoint_lower hH (⟨r, 0⟩ : InterpolationSystemIndex H) (r.1 + 1)
  rw [interpolationPoint_next] at hl
  have hchoose : ((triangular H : ℤ) +
      interpolationSelectedJ (⟨r, k⟩ : InterpolationSystemIndex H)).toNat =
      interpolationBlockStart H r + k.val := by
    simp only [interpolationSelectedJ, interpolationBlockStart, Fin.val_zero,
      Nat.cast_zero, add_zero] at hl ⊢
    omega
  have hzero : interpolationSelectedWeight (⟨r, k⟩ : InterpolationSystemIndex H) +
      interpolationSelectedJ ⟨r, k⟩ - interpolationD r.2.val = 0 := by
    simp [interpolationSelectedWeight, interpolationWeight]
  change interpolationEquationTerm t H ⟨r, h⟩
    (interpolationPoint ⟨r, k⟩) (interpolationSelectedWeight ⟨r, k⟩) = _
  unfold interpolationEquationTerm
  dsimp only
  rw [interpolationPoint_own (⟨r, k⟩ : InterpolationSystemIndex H),
    interpolationPoint_next (⟨r, k⟩ : InterpolationSystemIndex H), hchoose, hzero]
  simp

private theorem interpolationMatrix_upper [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) (H : ℕ) (r s : InterpolationRow H)
    (h : Fin (3 * r.2.val + 1)) (k : Fin (3 * s.2.val + 1))
    (hrs : r ≠ s) (hn : r.2.val ≤ s.2.val) :
    interpolationMatrix t H ⟨r, h⟩ ⟨s, k⟩ ∈ IsLocalRing.maximalIdeal A := by
  let a : InterpolationSystemIndex H := ⟨s, k⟩
  by_cases hrow : interpolationPoint a r.1 = -(r.2.val : ℤ)
  · have hd : r.1 ≠ s.1 := by
      intro he
      rw [he] at hrow
      have ho : interpolationPoint a s.1 = -(s.2.val : ℤ) := interpolationPoint_own a
      exact hrs (Prod.ext he (Fin.ext (by omega)))
    have hx := interpolation_cross_row_compare (a := a) hd hrow
    have hp : 0 < (interpolationSelectedWeight a + interpolationPoint a (r.1 + 1) -
        interpolationD r.2.val).toNat := by
      have hz : 0 < interpolationSelectedWeight a + interpolationPoint a (r.1 + 1) -
          interpolationD r.2.val :=
        lt_of_le_of_ne hx.1 fun he ↦ (Nat.not_lt_of_ge hn) (hx.2 he.symm)
      omega
    change interpolationEquationTerm t H ⟨r, h⟩ (interpolationPoint a)
      (interpolationSelectedWeight a) ∈ IsLocalRing.maximalIdeal A
    simpa only [interpolationEquationTerm, ite_eq_left hrow] using
      (IsLocalRing.maximalIdeal A).mul_mem_left
        (((triangular H : ℤ) + interpolationPoint a (r.1 + 1)).toNat.choose h.val : A)
        ((IsLocalRing.maximalIdeal A).pow_mem_of_mem ht _ hp)
  · change interpolationEquationTerm t H ⟨r, h⟩ (interpolationPoint a)
      (interpolationSelectedWeight a) ∈ IsLocalRing.maximalIdeal A
    simpa only [interpolationEquationTerm, ite_eq_right hrow] using
      (IsLocalRing.maximalIdeal A).zero_mem

/-- The simultaneous equations (5) in §3 have an exact solution over `A`,
with the coefficient of the origin fixed to one. -/
theorem interpolation_solve [IsLocalRing A] {H : ℕ} (hH : 3 ≤ H) {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) :
    ∃ b : InterpolationSystemIndex H → A, ∀ r,
      interpolationEquationTerm t H r (fun _ ↦ 0) 0 +
        ∑ a : InterpolationSystemIndex H,
          interpolationEquationTerm t H r (interpolationPoint a) (interpolationSelectedWeight a) *
            b a = 0 := by
  obtain ⟨b, hb⟩ := interpolation_exists_coefficients
    (degree := fun r : InterpolationRow H ↦ r.2.val)
    (interpolationMatrix t H) (interpolationBlockStart H)
    (interpolationMatrix_diag t hH) (interpolationMatrix_upper ht H)
    (fun r ↦ -interpolationEquationTerm t H r (fun _ ↦ 0) 0)
  refine ⟨b, fun r ↦ ?_⟩
  rw [add_comm, add_eq_zero_iff_eq_neg]
  exact congrFun hb r

end FRegularity
