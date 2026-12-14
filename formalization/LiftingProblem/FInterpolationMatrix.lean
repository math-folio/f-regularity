module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The interpolation matrix in the (F)-regularity construction

The matrices of consecutive binomial coefficients have determinant one in
every characteristic. This also gives an exact solution over a local ring
when reduction to the residue field has these diagonal blocks.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

open scoped BigOperators
open OrderDual

variable {A : Type u} [CommRing A]

/-- Columns are the truncated coefficients of successive powers of `1 + V`. -/
@[expose] def consecutiveBinomialMatrix (A : Type u) [CommRing A] (s m : ℕ) :
    Matrix (Fin m) (Fin m) A :=
  Matrix.of fun h k ↦ ((s + k.val).choose h.val : A)

private def binomialShift (s m : ℕ) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun h k ↦ if k ≤ h then (s.choose (h.val - k.val) : A) else 0

private theorem binomialShift_mul (s m : ℕ) :
    (binomialShift s m : Matrix (Fin m) (Fin m) A) * consecutiveBinomialMatrix A 0 m =
      consecutiveBinomialMatrix A s m := by
  ext h j
  simp only [Matrix.mul_apply, binomialShift, consecutiveBinomialMatrix, Matrix.of_apply,
    Nat.zero_add, Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (if k ≤ h.val then (s.choose (h.val - k) : A) else 0) *
      (j.val.choose k : A))]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt h.isLt))]
  · rw [Nat.add_comm s j.val, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    exact Finset.sum_congr rfl fun _ hk ↦ by
      rw [ite_eq_left (Finset.mem_range_succ_iff.mp hk), mul_comm]
  · exact fun _ _ hk ↦ by
      rw [ite_eq_right (mt Finset.mem_range_succ_iff.mpr hk), zero_mul]

private theorem binomialShift_lower (s m : ℕ) :
    (binomialShift s m : Matrix (Fin m) (Fin m) A).IsLowerTriangular :=
  fun i j hij ↦ by simp [binomialShift, not_le.mpr (show i < j from hij)]

private theorem binomialMatrix_zero_upper (m : ℕ) :
    (consecutiveBinomialMatrix A 0 m).IsUpperTriangular :=
  fun i j hij ↦ by
    simp [consecutiveBinomialMatrix, Nat.choose_eq_zero_of_lt (show j.val < i.val from hij)]

/-- Even in positive characteristic, the determinant is exactly one. -/
theorem det_consecutiveBinomialMatrix (s m : ℕ) :
    (consecutiveBinomialMatrix A s m).det = 1 := by
  rw [← binomialShift_mul s m, Matrix.det_mul]
  rw [Matrix.det_of_isLowerTriangular _ (binomialShift_lower (A := A) s m),
    Matrix.det_of_isUpperTriangular (binomialMatrix_zero_upper (A := A) m)]
  simp [binomialShift, consecutiveBinomialMatrix]

/-- An equation or an unknown in the block indexed by `r`. -/
abbrev InterpolationIndex (β : Type v) (degree : β → ℕ) :=
  Σ r : β, Fin (3 * degree r + 1)

private def interpolationBlockEquiv {β : Type v} (degree : β → ℕ) (r : βᵒᵈ) :
    Fin (3 * degree (ofDual r) + 1) ≃
      {i : InterpolationIndex β degree // toDual i.1 = r} :=
  ((Equiv.subtypeEquivRight
    (p := fun i : InterpolationIndex β degree ↦ toDual i.1 = r)
    (q := fun i ↦ i.1 = ofDual r)
    (fun _ ↦ ⟨fun h ↦ congrArg ofDual h, fun h ↦ congrArg toDual h⟩)).trans
    (Equiv.sigmaSubtype (ofDual r))).symm

variable {β : Type v} [Fintype β] [DecidableEq β] {degree : β → ℕ}

/-- For a matrix whose diagonal blocks are consecutive binomial matrices,
vanishing above these blocks over the residue field gives determinant one there. -/
theorem interpolation_residue_det [IsLocalRing A]
    (M : Matrix (InterpolationIndex β degree) (InterpolationIndex β degree) A)
    (start : β → ℕ)
    (hdiag : ∀ (r : β) (h k : Fin (3 * degree r + 1)),
      M ⟨r, h⟩ ⟨r, k⟩ = ((start r + k.val).choose h.val : A))
    (hupper : ∀ (r s : β) (h : Fin (3 * degree r + 1)) (k : Fin (3 * degree s + 1)),
      r ≠ s → degree r ≤ degree s → M ⟨r, h⟩ ⟨s, k⟩ ∈ IsLocalRing.maximalIdeal A) :
    IsLocalRing.residue A M.det = 1 := by
  let rank (r : β) := toLex (degree r, Fintype.equivFin β r)
  let : LinearOrder β := LinearOrder.lift' rank fun _ _ h ↦
    (Fintype.equivFin β).injective (congrArg (fun x ↦ (ofLex x).2) h)
  let b (i : InterpolationIndex β degree) : βᵒᵈ := toDual i.1
  let M₀ := (IsLocalRing.residue A).mapMatrix M
  have htri : M₀.BlockTriangular b := by
    intro i j hij
    change rank i.1 < rank j.1 at hij
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      (hupper i.1 j.1 i.2 j.2 (fun h ↦ (ne_of_lt hij) (congrArg rank h))
        (Prod.Lex.toLex_lt_toLex'.mp hij).1)
  rw [(IsLocalRing.residue A).map_det M, htri.det_fintype]
  have hblocks (r : βᵒᵈ) : (M₀.toSquareBlock b r).det = 1 := by
    let e := interpolationBlockEquiv degree r
    have he : (M₀.toSquareBlock b r).submatrix e e =
        consecutiveBinomialMatrix (IsLocalRing.ResidueField A) (start (ofDual r))
          (3 * degree (ofDual r) + 1) := by
      ext h k
      change IsLocalRing.residue A (M ⟨ofDual r, h⟩ ⟨ofDual r, k⟩) = _
      simpa [consecutiveBinomialMatrix] using
        congrArg (IsLocalRing.residue A) (hdiag (ofDual r) h k)
    rw [← Matrix.det_submatrix_equiv_self e, he, det_consecutiveBinomialMatrix]
  simp [hblocks]

/-- Every right hand side of the interpolation system has an exact solution
over the given local ring. -/
theorem interpolation_exists_coefficients [IsLocalRing A]
    (M : Matrix (InterpolationIndex β degree) (InterpolationIndex β degree) A)
    (start : β → ℕ)
    (hdiag : ∀ (r : β) (h k : Fin (3 * degree r + 1)),
      M ⟨r, h⟩ ⟨r, k⟩ = ((start r + k.val).choose h.val : A))
    (hupper : ∀ (r s : β) (h : Fin (3 * degree r + 1)) (k : Fin (3 * degree s + 1)),
      r ≠ s → degree r ≤ degree s → M ⟨r, h⟩ ⟨s, k⟩ ∈ IsLocalRing.maximalIdeal A)
    (rhs : InterpolationIndex β degree → A) :
    ∃ b : InterpolationIndex β degree → A, M.mulVec b = rhs := by
  have hdet : IsUnit M.det := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp <|
    (interpolation_residue_det M start hdiag hupper).trans_ne one_ne_zero
  exact ⟨(M⁻¹).mulVec rhs, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]⟩

end FRegularity
