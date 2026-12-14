module

public import FRegularity.Interpolation.FInterpolationMatrixSystem
public import FRegularity.Interpolation.FInterpolationPolynomialHomogeneous

/-!
# The exact interpolation height and uniqueness statements of the paper

This includes the two small heights permitted by the printed proposition,
and the uniqueness assertion for the full coefficient system.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperInterpolation

universe u v

open scoped BigOperators

variable {A : Type u} [CommRing A]

/-- The homogeneous interpolation polynomial exists at every height permitted
by the paper, including the vacuous congruence cutoffs at one and two. -/
theorem homogeneous_polynomial [IsLocalRing A] {H : ℕ} (hH : 0 < H)
    {t : A} (ht : t ∈ IsLocalRing.maximalIdeal A) :
    ∃ P : MvPolynomial (Fin 3) A, P.IsHomogeneous (9 * triangular H) ∧
      P - (∏ d : Fin 3, MvPolynomial.X d) ^ (3 * triangular H) ∈
        Ideal.span {algebraMap A (MvPolynomial (Fin 3) A) t} ∧
      ∀ d, P ∈ interpolationIdeal t MvPolynomial.X d ^ (3 * triangular H + 1) ⊔
        Ideal.span {algebraMap A (MvPolynomial (Fin 3) A) t ^ interpolationCutoff H} := by
  by_cases hlarge : 3 ≤ H
  · exact interpolation_exists_homogeneous_polynomial hlarge ht
  have hcut : interpolationCutoff H = 0 := by
    rcases (show H = 1 ∨ H = 2 by omega) with rfl | rfl <;> decide
  let Δ : MvPolynomial (Fin 3) A := ∏ d : Fin 3, MvPolynomial.X d
  have hΔ : Δ.IsHomogeneous 3 := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun d : Fin 3 ↦ (MvPolynomial.X d : MvPolynomial (Fin 3) A))
      (fun _ ↦ 1) (fun d _ ↦ MvPolynomial.isHomogeneous_X A d)
    simpa [Δ] using h
  refine ⟨Δ ^ (3 * triangular H), ?_, ?_, ?_⟩
  · simpa only [← mul_assoc, show (3 : ℕ) * 3 = 9 by decide] using hΔ.pow (3 * triangular H)
  · simpa only [Δ, sub_self] using
      (Ideal.span ({algebraMap A (MvPolynomial (Fin 3) A) t} :
        Set (MvPolynomial (Fin 3) A))).zero_mem
  · intro d
    simp [hcut]


/-- Coordinate bound in the whole printed positive-height range. -/
theorem coordinate_bounds {H n : ℕ} {j : ℤ} (hH : 0 < H)
    (hn : n ≤ triangular (H - 1))
    (hlo : -(n : ℤ) - interpolationRowLength n ≤ j)
    (hhi : j ≤ 2 * (n : ℤ) - interpolationRowLength n) :
    -(triangular H : ℤ) ≤ -(n : ℤ) ∧ -(triangular H : ℤ) ≤ j ∧
      -(triangular H : ℤ) ≤ (n : ℤ) - j := by
  have hk := interpolationRowLength_pos n
  have hindex : interpolationRowLength n - 1 ≤ H - 1 :=
    triangular_strictMono.le_iff_le.mp ((interpolationRowLength_spec n).1.trans hn)
  have hs := triangular_succ (H - 1)
  rw [show H - 1 + 1 = H by omega] at hs
  omega

theorem point_lower {H : ℕ} (hH : 0 < H) (a : InterpolationSystemIndex H)
    (d : Fin 3) : -(triangular H : ℤ) ≤ interpolationPoint a d := by
  have hb := interpolationSelectedJ_bounds a
  obtain ⟨h₀, h₁, h₂⟩ := coordinate_bounds hH (Nat.lt_succ_iff.mp a.1.2.isLt) hb.1 hb.2
  unfold interpolationPoint
  split
  · exact h₀
  · split
    · exact h₁
    · exact h₂

/-- The actual square coefficient matrix in the paper, with equation and
unknown indices both equipped with each lattice block's Taylor index. -/
@[expose] def coefficientMatrix (t : A) (H : ℕ) :
    Matrix (InterpolationSystemIndex H) (InterpolationSystemIndex H) A :=
  Matrix.of fun r a ↦
    interpolationEquationTerm t H r (interpolationPoint a) (interpolationSelectedWeight a)

private def blockStart (H : ℕ) (r : InterpolationRow H) : ℕ :=
  ((triangular H : ℤ) - r.2.val - interpolationRowLength r.2.val).toNat

private theorem matrix_diagonal (t : A) {H : ℕ} (hH : 0 < H)
    (r : InterpolationRow H) (h k : Fin (3 * r.2.val + 1)) :
    coefficientMatrix t H ⟨r, h⟩ ⟨r, k⟩ =
      ((blockStart H r + k.val).choose h.val : A) := by
  have hl := point_lower hH (⟨r, 0⟩ : InterpolationSystemIndex H) (r.1 + 1)
  rw [interpolationPoint_next] at hl
  have hchoose : ((triangular H : ℤ) +
      interpolationSelectedJ (⟨r, k⟩ : InterpolationSystemIndex H)).toNat =
      blockStart H r + k.val := by
    simp only [interpolationSelectedJ, blockStart, Fin.val_zero,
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

/-- An above-block coefficient belongs already to the literal parameter ideal,
not merely to the maximal ideal. -/
private theorem matrix_above (t : A) (H : ℕ) (r s : InterpolationRow H)
    (h : Fin (3 * r.2.val + 1)) (k : Fin (3 * s.2.val + 1))
    (hrs : r ≠ s) (hn : r.2.val ≤ s.2.val) :
    coefficientMatrix t H ⟨r, h⟩ ⟨s, k⟩ ∈ Ideal.span {t} := by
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
    change interpolationEquationTerm t H ⟨r, h⟩
      (interpolationPoint a) (interpolationSelectedWeight a) ∈ Ideal.span {t}
    simpa only [interpolationEquationTerm, ite_eq_left hrow] using
      (Ideal.span {t}).mul_mem_left
        (((triangular H : ℤ) + interpolationPoint a (r.1 + 1)).toNat.choose h.val : A)
        ((Ideal.span {t}).pow_mem_of_mem (Ideal.mem_span_singleton_self t) _ hp)
  · change interpolationEquationTerm t H ⟨r, h⟩
      (interpolationPoint a) (interpolationSelectedWeight a) ∈ Ideal.span {t}
    simpa only [interpolationEquationTerm, ite_eq_right hrow] using
      (Ideal.span {t}).zero_mem

open OrderDual in
/-- The determinant of a block triangular binomial system is one, already
before passing from the parameter quotient to its residue field. -/
private theorem det_binomial_blocks {B : Type u} [CommRing B]
    {β : Type v} [Fintype β] [DecidableEq β] {degree : β → ℕ}
    (M : Matrix (InterpolationIndex β degree) (InterpolationIndex β degree) B)
    (start : β → ℕ)
    (hdiag : ∀ (r : β) (h k : Fin (3 * degree r + 1)),
      M ⟨r, h⟩ ⟨r, k⟩ = ((start r + k.val).choose h.val : B))
    (hupper : ∀ (r s : β) (h : Fin (3 * degree r + 1)) (k : Fin (3 * degree s + 1)),
      r ≠ s → degree r ≤ degree s → M ⟨r, h⟩ ⟨s, k⟩ = 0) :
    M.det = 1 := by
  let rank (r : β) := toLex (degree r, Fintype.equivFin β r)
  let : LinearOrder β := LinearOrder.lift' rank fun _ _ h ↦
    (Fintype.equivFin β).injective (congrArg (fun x ↦ (ofLex x).2) h)
  let b (i : InterpolationIndex β degree) : βᵒᵈ := toDual i.1
  have htri : M.BlockTriangular b := by
    intro i j hij
    change rank i.1 < rank j.1 at hij
    exact hupper i.1 j.1 i.2 j.2 (fun h ↦ (ne_of_lt hij) (congrArg rank h))
      (Prod.Lex.toLex_lt_toLex'.mp hij).1
  rw [htri.det_fintype]
  have hblocks (r : βᵒᵈ) : (M.toSquareBlock b r).det = 1 := by
    let e : Fin (3 * degree (ofDual r) + 1) ≃
        {i : InterpolationIndex β degree // toDual i.1 = r} :=
      ((Equiv.subtypeEquivRight
        (p := fun i : InterpolationIndex β degree ↦ toDual i.1 = r)
        (q := fun i ↦ i.1 = ofDual r)
        (fun _ ↦ ⟨fun h ↦ congrArg ofDual h, fun h ↦ congrArg toDual h⟩)).trans
        (Equiv.sigmaSubtype (ofDual r))).symm
    have he : (M.toSquareBlock b r).submatrix e e =
        consecutiveBinomialMatrix B (start (ofDual r)) (3 * degree (ofDual r) + 1) := by
      ext h k
      exact hdiag (ofDual r) h k
    rw [← Matrix.det_submatrix_equiv_self e, he, det_consecutiveBinomialMatrix]
  simp [hblocks]

/-- The coefficient matrix's determinant is one modulo t, for all H ≥ 1. -/
theorem determinant_mod_parameter (t : A) {H : ℕ} (hH : 0 < H) :
    (Ideal.Quotient.mk (Ideal.span {t})) (coefficientMatrix t H).det = 1 := by
  let f := Ideal.Quotient.mk (Ideal.span {t})
  rw [f.map_det]
  apply det_binomial_blocks (degree := fun r : InterpolationRow H ↦ r.2.val) _ (blockStart H)
  · intro r h k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, f, matrix_diagonal t hH, map_natCast]
  · intro r s h k hrs hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (matrix_above t H r s h k hrs hn)

/-- The simultaneous coefficient equations have exactly one solution over the
local coefficient ring, for every H ≥ 1. -/
theorem unique_solution [IsLocalRing A] {H : ℕ} (hH : 0 < H) {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) :
    ∃! b : InterpolationSystemIndex H → A, ∀ r,
      interpolationEquationTerm t H r (fun _ ↦ 0) 0 +
        ∑ a : InterpolationSystemIndex H,
          interpolationEquationTerm t H r (interpolationPoint a) (interpolationSelectedWeight a) *
            b a = 0 := by
  let M := coefficientMatrix t H
  let rhs (r : InterpolationSystemIndex H) := -interpolationEquationTerm t H r (fun _ ↦ 0) 0
  have hmod := determinant_mod_parameter t hH
  have ht' : (Ideal.span {t} : Ideal A) ≤ IsLocalRing.maximalIdeal A :=
    (Ideal.span_singleton_le_iff_mem _).mpr ht
  have hres : IsLocalRing.residue A M.det = 1 := by
    have hmem : M.det - 1 ∈ Ideal.span {t} := Ideal.Quotient.eq.mp (by simpa [M] using hmod)
    have h := (IsLocalRing.residue_eq_zero_iff (M.det - 1)).mpr (ht' hmem)
    simpa only [map_sub, map_one, sub_eq_zero] using h
  have hdet : IsUnit M.det := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hres.trans_ne one_ne_zero)
  have hiff (b : InterpolationSystemIndex H → A) :
      (∀ r, interpolationEquationTerm t H r (fun _ ↦ 0) 0 +
        ∑ a : InterpolationSystemIndex H,
          interpolationEquationTerm t H r (interpolationPoint a) (interpolationSelectedWeight a) *
            b a = 0) ↔ M.mulVec b = rhs := by
    rw [funext_iff]
    apply forall_congr'
    intro r
    rw [add_comm, add_eq_zero_iff_eq_neg]
    rfl
  refine ⟨(M⁻¹).mulVec rhs, (hiff _).mpr ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · intro b hb
    rw [← (hiff b).mp hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

end FRegularity.PaperInterpolation

#print axioms FRegularity.PaperInterpolation.homogeneous_polynomial
#print axioms FRegularity.PaperInterpolation.determinant_mod_parameter
#print axioms FRegularity.PaperInterpolation.unique_solution
