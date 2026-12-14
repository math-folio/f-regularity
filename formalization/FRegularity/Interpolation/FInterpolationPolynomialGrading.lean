module

public import FRegularity.Interpolation.FInterpolationPolynomialMultiplier

/-!
# The graded algebra of the interpolation construction
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {A : Type u} [CommRing A]

/-- The polynomial ring of the construction. -/
abbrev InterpolationPolynomialRing (A : Type u) [CommRing A] := MvPolynomial (Fin 3) A

/-- The piece `B_n` consists of polynomials of degree `4n` in all three ideal powers. -/
@[expose] noncomputable def interpolationPiece (t : A) (n : ℕ) :
    Submodule A (InterpolationPolynomialRing A) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) A (4 * n) ⊓
    ⨅ d : Fin 3, (interpolationIdeal t MvPolynomial.X d ^ n).restrictScalars A

theorem mem_interpolationPiece {t : A} {n : ℕ} {f : InterpolationPolynomialRing A} :
    f ∈ interpolationPiece t n ↔
      f.IsHomogeneous (4 * n) ∧ ∀ d, f ∈ interpolationIdeal t MvPolynomial.X d ^ n := by
  simp [interpolationPiece]

theorem interpolationPiece_mul {t : A} {m n : ℕ} {f g : InterpolationPolynomialRing A}
    (hf : f ∈ interpolationPiece t m) (hg : g ∈ interpolationPiece t n) :
    f * g ∈ interpolationPiece t (m + n) := by
  rw [mem_interpolationPiece] at hf hg ⊢
  refine ⟨by simpa only [Nat.mul_add] using hf.1.mul hg.1, fun d ↦ ?_⟩
  rw [pow_add]
  exact Ideal.mul_mem_mul (hf.2 d) (hg.2 d)

/-- The graded algebra `B`, as the sum of its homogeneous pieces. -/
@[expose] noncomputable def interpolationAlgebra (t : A) :
    Subalgebra A (InterpolationPolynomialRing A) where
  carrier := ↑(⨆ n, interpolationPiece t n : Submodule A _)
  add_mem' := Submodule.add_mem _
  mul_mem' := by
    intro f g hf hg
    apply (show (⨆ n, interpolationPiece t n) * (⨆ n, interpolationPiece t n) ≤
        (⨆ n, interpolationPiece t n) from ?_) (Submodule.mul_mem_mul hf hg)
    simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    refine iSup_le fun m ↦ iSup_le fun n ↦ Submodule.mul_le.mpr fun f hf g hg ↦ ?_
    exact Submodule.mem_iSup_of_mem (m + n) (interpolationPiece_mul hf hg)
  algebraMap_mem' r := by
    apply Submodule.mem_iSup_of_mem 0
    rw [mem_interpolationPiece, MvPolynomial.algebraMap_eq]
    simp only [mul_zero, pow_zero, Ideal.one_eq_top, Submodule.mem_top, implies_true, and_true]
    exact MvPolynomial.isHomogeneous_C _ r

theorem mem_interpolationAlgebra_of_piece {t : A} {n : ℕ} {f : InterpolationPolynomialRing A}
    (hf : f ∈ interpolationPiece t n) : f ∈ interpolationAlgebra t :=
  Submodule.mem_iSup_of_mem n hf

/-- The distinguished witness element `δ = Δ⁴` in (B_3). -/
theorem interpolationWitness_mem_piece (t : A) :
    (interpolationDelta ^ 4 : InterpolationPolynomialRing A) ∈ interpolationPiece t 3 := by
  rw [mem_interpolationPiece]
  refine ⟨interpolationDelta_homogeneous.pow 4, fun d ↦ ?_⟩
  exact (Ideal.pow_le_pow_right (by decide : 3 ≤ 4))
    (Ideal.pow_mem_pow (interpolationDelta_mem_ideal t d) 4)

end FRegularity
