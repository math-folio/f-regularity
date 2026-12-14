module

public import FRegularity.Localization.FNonmembershipBoundary
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination

/-!
# The degree-eight part of the five-generator ideal
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial
open scoped BigOperators

universe u

variable {A : Type u} [CommRing A]

private theorem component_mul_of_homogeneous {n m : ℕ} (f g : InterpolationPolynomialRing A)
    (hg : g.IsHomogeneous m) :
    homogeneousComponent (n + m) (f * g) = homogeneousComponent n f * g := by
  let := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := A)
  simpa only [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    using DirectSum.coe_decompose_mul_add_of_right_mem
      (homogeneousSubmodule (Fin 3) A) (i := n) (j := m) (a := f) hg

private theorem component_mem_piece (t : A) (n : ℕ) (f : interpolationAlgebra t) :
    homogeneousComponent (4 * n) (f : InterpolationPolynomialRing A) ∈ interpolationPiece t n := by
  change (f : InterpolationPolynomialRing A) ∈ Submodule.comap (homogeneousComponent (4 * n))
    (interpolationPiece t n)
  apply (show (⨆ m, interpolationPiece t m) ≤ _ from iSup_le fun m ↦ ?_) f.property
  intro g hg
  rw [Submodule.mem_comap, homogeneousComponent_of_mem (mem_interpolationPiece.mp hg).1]
  split_ifs with heq
  · rwa [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) heq]
  · exact (interpolationPiece t n).zero_mem

private theorem ideal_coefficients {t : A} {f : interpolationAlgebra t}
    (hf : f ∈ fiberIdeal t) :
    ∃ (g : Fin 3 → interpolationAlgebra t) (u v : interpolationAlgebra t),
      f = (∑ i, g i * fiberSmallGenerator t i) +
        u * fiberDifferenceOne t + v * fiberDifferenceTwo t := by
  have h : fiberIdeal t = Ideal.span
      (insert (fiberDifferenceOne t) (insert (fiberDifferenceTwo t)
        (Set.range (fiberSmallGenerator t)))) := by
    rw [fiberIdeal]
    congr 1
    ext x
    simp
  rw [h] at hf
  obtain ⟨u, z, hz, hzu⟩ := Ideal.mem_span_insert.mp hf
  obtain ⟨v, w, hw, hzw⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨g, hgw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  refine ⟨g, u, v, ?_⟩
  rw [hzu, hzw, ← hgw]
  ac_rfl

private theorem degree_eight_relation (t : A) (g : interpolationAlgebra t)
    (h : g * fiberLargeGenerator t 0 ^ 2 ∈ fiberIdeal t) :
    ∃ (E u v : InterpolationPolynomialRing A),
      u ∈ interpolationPiece t 1 ∧ v ∈ interpolationPiece t 1 ∧
      C (constantCoeff (g : InterpolationPolynomialRing A)) * fiberLargePolynomial t 0 ^ 2 =
        interpolationDelta * E +
          u * (fiberLargePolynomial t 0 - fiberLargePolynomial t 1) +
          v * (fiberLargePolynomial t 1 - fiberLargePolynomial t 2) := by
  obtain ⟨g', u, v, heq⟩ := ideal_coefficients h
  have heq8 := congrArg
    (fun f : interpolationAlgebra t ↦ homogeneousComponent 8 ((interpolationAlgebra t).val f)) heq
  simp only [map_mul, map_pow, map_add, map_sum] at heq8
  have hL : (((interpolationAlgebra t).val (fiberLargeGenerator t 0)) ^ 2).IsHomogeneous 8 :=
    (mem_interpolationPiece.mp (fiberLargePolynomial_mem_piece t 0)).1.pow 2
  have hS (i : Fin 3) : ((interpolationAlgebra t).val (fiberSmallGenerator t i)).IsHomogeneous 4 :=
    (mem_interpolationPiece.mp (fiberSmallPolynomial_mem_piece t i)).1
  have hU : ((interpolationAlgebra t).val (fiberDifferenceOne t)).IsHomogeneous 4 :=
    (mem_interpolationPiece.mp (fiberDifferenceOne_mem_piece t)).1
  have hV : ((interpolationAlgebra t).val (fiberDifferenceTwo t)).IsHomogeneous 4 :=
    (mem_interpolationPiece.mp (fiberDifferenceTwo_mem_piece t)).1
  simp_rw [component_mul_of_homogeneous (n := 0) _ _ hL,
    fun i ↦ component_mul_of_homogeneous (n := 4) ((interpolationAlgebra t).val (g' i)) _ (hS i),
    component_mul_of_homogeneous (n := 4) _ _ hU,
    component_mul_of_homogeneous (n := 4) _ _ hV, homogeneousComponent_zero] at heq8
  have hΔ : (∑ i, homogeneousComponent 4 ((interpolationAlgebra t).val (g' i)) *
      (interpolationAlgebra t).val (fiberSmallGenerator t i)) =
      interpolationDelta * ∑ i, homogeneousComponent 4 ((interpolationAlgebra t).val (g' i)) * X i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ * fiberSmallPolynomial i = _
    rw [fiberSmallPolynomial]
    ac_rfl
  rw [hΔ] at heq8
  exact ⟨_, _, _, component_mem_piece t 1 u, component_mem_piece t 1 v, heq8⟩

private theorem span_small_large (t : A) (f : InterpolationPolynomialRing A)
    (hf : f ∈ Submodule.span A (Set.range (fiberSmallPolynomial (K := A)) ∪
      Set.range (fiberLargePolynomial t))) :
    ∃ (c : Fin 3 → A) (E : InterpolationPolynomialRing A),
      f = interpolationDelta * E + ∑ i, C (c i) * fiberLargePolynomial t i := by
  rw [Submodule.span_union] at hf
  obtain ⟨fS, hfS, fL, hfL, heq⟩ := Submodule.mem_sup.mp hf
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hfS
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hfL
  refine ⟨c, ∑ i, C (s i) * X i, ?_⟩
  rw [← heq, ← hs, ← hc]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, fiberSmallPolynomial, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- An element that carries `X^2` into `I` has zero constant term. -/
theorem fiber_constantCoeff_eq_zero_of_mul_large_sq_mem_ideal [IsDomain A]
    (t : A) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hspan : interpolationPiece t 1 ≤ Submodule.span A
      (Set.range (fiberSmallPolynomial (K := A)) ∪ Set.range (fiberLargePolynomial t)))
    (g : interpolationAlgebra t)
    (h : g * fiberLargeGenerator t 0 ^ 2 ∈ fiberIdeal t) :
    constantCoeff (g : InterpolationPolynomialRing A) = 0 := by
  obtain ⟨E, u, v, hu, hv, heq⟩ := degree_eight_relation t g h
  obtain ⟨c, E₁, hc⟩ := span_small_large t u (hspan hu)
  obtain ⟨d, E₂, hd⟩ := span_small_large t v (hspan hv)
  let r := constantCoeff (g : InterpolationPolynomialRing A)
  let L := fiberLargePolynomial t
  have hdiv : interpolationDelta ∣
      C (c 0 - r) * L 0 ^ 2 + C (d 1 - c 1) * L 1 ^ 2 + C (-d 2) * L 2 ^ 2 +
      C (c 1 - c 0 + d 0) * (L 0 * L 1) +
      C (d 2 - d 1 - c 2) * (L 1 * L 2) + C (c 2 - d 0) * (L 2 * L 0) := by
    refine ⟨-(E + E₁ * (L 0 - L 1) + E₂ * (L 1 - L 2)), ?_⟩
    rw [hc, hd] at heq
    simp only [L, r, Fin.sum_univ_three, map_sub, map_neg, map_add] at heq ⊢
    linear_combination -heq
  obtain ⟨ha, hb, hc', hd', he, hf⟩ :=
    fiber_quadratic_coefficients_eq_zero t ht ht1 _ _ _ _ _ _ hdiv
  change r = 0
  linear_combination -ha - hb - hc' - hd' - he - hf

end FRegularity
