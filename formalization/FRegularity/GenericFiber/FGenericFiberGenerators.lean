module

public import FRegularity.Interpolation.FInterpolationPolynomialGrading

/-!
# The six degree-one elements and the ideal of §1
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open scoped BigOperators

universe u

variable {K : Type u} [CommRing K]

/-- The polynomial `a`, `b` or `c`, according to the cyclic direction. -/
@[expose] noncomputable def fiberSmallPolynomial (i : Fin 3) : InterpolationPolynomialRing K :=
  MvPolynomial.X i * interpolationDelta

/-- The polynomial `X`, `Y` or `Z`, according to the cyclic direction. -/
@[expose] noncomputable def fiberLargePolynomial (t : K) (i : Fin 3) : InterpolationPolynomialRing K :=
  MvPolynomial.X i * (MvPolynomial.X (i+1+1) ^ 3 - MvPolynomial.C t * MvPolynomial.X i ^ 3 +
    MvPolynomial.C (t ^ 2) * MvPolynomial.X (i+1) ^ 3)

theorem fiberSmallPolynomial_mem_piece (t : K) (i : Fin 3) :
    fiberSmallPolynomial i ∈ interpolationPiece t 1 := by
  rw [mem_interpolationPiece]
  exact ⟨(MvPolynomial.isHomogeneous_X K i).mul interpolationDelta_homogeneous,
    fun j ↦ by simpa only [pow_one, fiberSmallPolynomial] using
      (interpolationIdeal t MvPolynomial.X j).mul_mem_left _ (interpolationDelta_mem_ideal t j)⟩

private theorem fiberDirection_cases : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+1+1 := by decide

private theorem fiberDirection_cycle : ∀ i : Fin 3, i+1+1+1 = i := by decide

private theorem fiberLargePolynomial_mem_ideal (t : K) (i j : Fin 3) :
    fiberLargePolynomial t i ∈ interpolationIdeal t MvPolynomial.X j := by
  let I (k : Fin 3) : Ideal (InterpolationPolynomialRing K) := interpolationIdeal t MvPolynomial.X k
  let D (k : Fin 3) : InterpolationPolynomialRing K := interpolationDifference t MvPolynomial.X k
  have hx (k : Fin 3) : MvPolynomial.X k ∈ I k := Ideal.subset_span (by simp)
  have hd (k : Fin 3) : D k ∈ I k := Ideal.subset_span (by simp [D])
  rcases fiberDirection_cases i j with h | h | h
  · rw [h, fiberLargePolynomial]
    exact (I i).mul_mem_right _ (hx i)
  · rw [h]
    have hform : fiberLargePolynomial t i = MvPolynomial.X i * D (i+1) +
        MvPolynomial.C (t ^ 2) * (MvPolynomial.X i * MvPolynomial.X (i+1) ^ 3) := by
      simp only [fiberLargePolynomial, D, interpolationDifference, fiberDirection_cycle,
        MvPolynomial.algebraMap_eq]
      ring
    rw [hform]
    refine (I (i+1)).add_mem ((I (i+1)).mul_mem_left _ (hd _)) ?_
    exact (I (i+1)).mul_mem_left _ ((I (i+1)).mul_mem_left _
      ((I (i+1)).pow_mem_of_mem (hx _) 3 (by decide)))
  · rw [h]
    have hform : fiberLargePolynomial t i = MvPolynomial.X i * MvPolynomial.X (i+1+1) ^ 3 -
        MvPolynomial.C t * (MvPolynomial.X i * D (i+1+1)) := by
      simp only [fiberLargePolynomial, D, interpolationDifference, fiberDirection_cycle,
        MvPolynomial.algebraMap_eq, map_pow]
      ring
    rw [hform]
    refine (I (i+1+1)).sub_mem ?_ ((I (i+1+1)).mul_mem_left _ ((I (i+1+1)).mul_mem_left _ (hd _)))
    exact (I (i+1+1)).mul_mem_left _ ((I (i+1+1)).pow_mem_of_mem (hx _) 3 (by decide))

theorem fiberLargePolynomial_mem_piece (t : K) (i : Fin 3) :
    fiberLargePolynomial t i ∈ interpolationPiece t 1 := by
  rw [mem_interpolationPiece]
  constructor
  · have h₁ := MvPolynomial.isHomogeneous_X_pow (R := K) (i+1+1) 3
    have h₂ := MvPolynomial.isHomogeneous_C_mul_X_pow t i 3
    have h₃ := MvPolynomial.isHomogeneous_C_mul_X_pow (t ^ 2) (i+1) 3
    exact (MvPolynomial.isHomogeneous_X K i).mul ((h₁.sub h₂).add h₃)
  · simpa only [pow_one] using fiberLargePolynomial_mem_ideal t i

/-- The degree-one element `a`, `b` or `c` of the graded algebra. -/
@[expose] noncomputable def fiberSmallGenerator (t : K) (i : Fin 3) : interpolationAlgebra t :=
  ⟨fiberSmallPolynomial i, mem_interpolationAlgebra_of_piece (fiberSmallPolynomial_mem_piece t i)⟩

/-- The degree-one element `X`, `Y` or `Z` of the graded algebra. -/
@[expose] noncomputable def fiberLargeGenerator (t : K) (i : Fin 3) : interpolationAlgebra t :=
  ⟨fiberLargePolynomial t i, mem_interpolationAlgebra_of_piece (fiberLargePolynomial_mem_piece t i)⟩

/-- The difference `u = X-Y`. -/
@[expose] noncomputable def fiberDifferenceOne (t : K) : interpolationAlgebra t :=
  fiberLargeGenerator t 0 - fiberLargeGenerator t 1

/-- The difference `v = Y-Z`. -/
@[expose] noncomputable def fiberDifferenceTwo (t : K) : interpolationAlgebra t :=
  fiberLargeGenerator t 1 - fiberLargeGenerator t 2

theorem fiberDifferenceOne_mem_piece (t : K) :
    (fiberDifferenceOne t : InterpolationPolynomialRing K) ∈ interpolationPiece t 1 :=
  (interpolationPiece t 1).sub_mem (fiberLargePolynomial_mem_piece t 0)
    (fiberLargePolynomial_mem_piece t 1)

theorem fiberDifferenceTwo_mem_piece (t : K) :
    (fiberDifferenceTwo t : InterpolationPolynomialRing K) ∈ interpolationPiece t 1 :=
  (interpolationPiece t 1).sub_mem (fiberLargePolynomial_mem_piece t 1)
    (fiberLargePolynomial_mem_piece t 2)

/-- The distinguished element `δ = Δ⁴` of the graded algebra. -/
@[expose] noncomputable def fiberDistinguishedWitness (t : K) : interpolationAlgebra t :=
  ⟨interpolationDelta ^ 4, mem_interpolationAlgebra_of_piece (interpolationWitness_mem_piece t)⟩

theorem fiberDistinguishedWitness_eq (t : K) :
    fiberDistinguishedWitness t = fiberSmallGenerator t 0 * fiberSmallGenerator t 1 *
      fiberSmallGenerator t 2 := by
  apply Subtype.ext
  change interpolationDelta ^ 4 = fiberSmallPolynomial 0 * fiberSmallPolynomial 1 * fiberSmallPolynomial 2
  simp only [fiberSmallPolynomial, interpolationDelta, Fin.prod_univ_three]
  ring

/-- The ideal `I = (a,b,c,u,v)` in the graded algebra. -/
@[expose] noncomputable def fiberIdeal (t : K) : Ideal (interpolationAlgebra t) :=
  Ideal.span (Set.range (fiberSmallGenerator t) ∪ {fiberDifferenceOne t, fiberDifferenceTwo t})

theorem fiberSmallGenerator_mem_ideal (t : K) (i : Fin 3) : fiberSmallGenerator t i ∈ fiberIdeal t :=
  Ideal.subset_span (Or.inl ⟨i, rfl⟩)

theorem fiberDifferenceOne_mem_ideal (t : K) : fiberDifferenceOne t ∈ fiberIdeal t :=
  Ideal.subset_span (Or.inr (Or.inl rfl))

theorem fiberDifferenceTwo_mem_ideal (t : K) : fiberDifferenceTwo t ∈ fiberIdeal t :=
  Ideal.subset_span (Or.inr (Or.inr rfl))

end FRegularity
