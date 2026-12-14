module

public import FRegularity.TestIdeals.FRegPaperTestCoefficients
public import Mathlib.RingTheory.Nilpotent.Basic

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 120000

namespace FRegularity.PaperTests
open FRegularity.PaperAudit

section Graded
variable {A : Type} [CommRing A]

private theorem graded_fiber_ideal_coeff_zero (t : A) :
    fiberIdeal t ≤ RingHom.ker (WeakLocus.coeff t) := by
  apply Ideal.span_le.mpr
  intro z hz
  change WeakLocus.coeff t z=0
  have hsmall (i : Fin 3) : WeakLocus.coeff t (fiberSmallGenerator t i)=0 := by
    simp [WeakLocus.coeff, fiberSmallGenerator, fiberSmallPolynomial]
  have hlarge (i : Fin 3) : WeakLocus.coeff t (fiberLargeGenerator t i)=0 := by
    simp [WeakLocus.coeff, fiberLargeGenerator, fiberLargePolynomial]
  rcases hz with h | h
  · obtain ⟨i,rfl⟩ := h
    exact hsmall i
  · rcases Set.mem_insert_iff.mp h with h | h
    · rw [h]
      simp only [fiberDifferenceOne, map_sub, hlarge, sub_self]
    · obtain rfl := Set.mem_singleton_iff.mp h
      simp only [fiberDifferenceTwo, map_sub, hlarge, sub_self]

private theorem graded_three_term_congruence {t : A}
    (hg : Algebra.adjoin A (six t) = ⊤) (d : interpolationAlgebra t) :
    ∃ a b c : A, d - (algebraMap A _ a+algebraMap A _ b*fiberLargeGenerator t 0+
      algebraMap A _ c*(fiberLargeGenerator t 0)^2) ∈ fiberIdeal t := by
  let B := interpolationAlgebra t
  let J := fiberIdeal t
  let π := Ideal.Quotient.mk J
  obtain ⟨a,b,c,h⟩ := fiber_three_terms_of_six t hg (π d)
  refine ⟨a,b,c,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,sub_eq_zero,map_add,map_add,map_mul,map_mul,map_pow,
    Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap]
  exact h

private theorem graded_denominator_image_unit {t : A}
    (hg : Algebra.adjoin A (six t) = ⊤) (d : interpolationAlgebra t)
    (hu : IsUnit (WeakLocus.coeff t d)) :
    IsUnit (Ideal.Quotient.mk (fiberIdeal t) d) := by
  let B := interpolationAlgebra t
  let J := fiberIdeal t
  let Q := B ⧸ J
  let π := Ideal.Quotient.mk J
  let x := π (fiberLargeGenerator t 0)
  let g := algebraMap A Q
  let f := algebraMap A B
  obtain ⟨a,b,c,hn⟩ := graded_three_term_congruence hg d
  have hcoef : WeakLocus.coeff t d=a := by
    have h := (RingHom.mem_ker.mp (graded_fiber_ideal_coeff_zero t hn))
    have hx : WeakLocus.coeff t (fiberLargeGenerator t 0)=0 := by
      simp [WeakLocus.coeff, fiberLargeGenerator, fiberLargePolynomial]
    rw [map_sub,sub_eq_zero,map_add,map_add,map_mul,map_mul,map_pow,hx,
      zero_pow (by decide : 2≠0),mul_zero,mul_zero,add_zero,add_zero,WeakLocus.coeff_base] at h
    exact h
  have he : π d=g a+g b*x+g c*x^2 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    rw [map_sub,sub_eq_zero,map_add,map_add,map_mul,map_mul,map_pow,
      Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.mk_algebraMap] at h
    exact h
  let v : Q := g b*x+g c*x^2
  have hnil : IsNilpotent v := by
    refine ⟨3,?_⟩
    have hmul : v=(g b+g c*x)*x := by dsimp only [v]; ring
    have hp : ((g b+g c*x)*x)^3 = (g b+g c*x)^3*x^3 :=
      mul_pow (g b+g c*x) x 3
    rw [hmul, hp, show x^3=0 from fiber_class_cube_zero t]
    exact mul_zero _
  have huA : IsUnit a := hcoef ▸ hu
  rw [he,add_assoc]
  change IsUnit (g a+v)
  have hc : Commute v (g a) := show v*g a = g a*v from mul_comm v (g a)
  exact hnil.isUnit_add_left_of_commute (huA.map g) hc

end Graded

private theorem three_terms_after_localization {A B R : Type}
    [CommRing A] [CommRing B] [CommRing R] [Algebra A B] [Algebra A R] [Algebra B R]
    [IsScalarTower A B R] (M : Submonoid B) [IsLocalization M R]
    (J : Ideal B) (x : B)
    (span : ∀ d : B, ∃ a b c : A, d-(algebraMap A B a+algebraMap A B b*x+
      algebraMap A B c*x^2)∈J)
    (denUnit : ∀ s : M, IsUnit (Ideal.Quotient.mk J (s:B))) :
    ∀ y : R, ∃ a b c : A,
      y - (algebraMap A R a+algebraMap A R b*(algebraMap B R x)+
          algebraMap A R c*(algebraMap B R x)^2)∈J.map (algebraMap B R) := by
  intro y
  let π := Ideal.Quotient.mk J
  let F := algebraMap B R
  let f := algebraMap A R
  let I := J.map F
  obtain ⟨d,s,hs⟩ := IsLocalization.exists_mk'_eq M y
  have hu : IsUnit (π (s:B)) := denUnit s
  let w : (B ⧸ J)ˣ := hu.unit
  have hw : (w:B ⧸ J)=π (s:B) := hu.unit_spec
  obtain ⟨d',hd'⟩ := Ideal.Quotient.mk_surjective (I := J) (↑(w⁻¹) : B ⧸ J)
  have hdπ : π d'= (↑(w⁻¹):B⧸J) := hd'
  have hπs : π ((s:B)*d')=1 := by
    rw [map_mul π,hdπ,← hw]
    exact w.val_inv
  have hj : (s:B)*d'-1∈J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π ((s:B)*d'-1)=0
    rw [map_sub π,map_one π,hπs, sub_self]
  have hR : F ((s:B)*d'-1)∈I := Ideal.mem_map_of_mem F hj
  have hden : y * F (s:B)=F d := by rw [←hs, IsLocalization.mk'_spec]
  have he : F ((s:B)*d') = F ((s:B)*d'-1)+1 := by
    rw [← map_one F, ← map_add F, sub_add_cancel]
  have hzy : y-F (d*d') = (-y)*F ((s:B)*d'-1) := by
    calc
      _ = y-(y*F (s:B))*F d' := by rw [map_mul F, ← hden]
      _ = y-y*F ((s:B)*d') := by rw [map_mul F, mul_assoc]
      _ = _ := by rw [he]; ring
  have hz : y-F (d*d')∈I := hzy.symm ▸ I.mul_mem_left (-y) hR
  obtain ⟨a,b,c,hB⟩ := span (d*d')
  let n : R := f a+f b*(F x)+f c*(F x)^2
  have hn : F (d*d')-n∈I := by
    have hh := Ideal.mem_map_of_mem F hB
    change F (d*d'-(algebraMap A B a+algebraMap A B b*x+
      algebraMap A B c*x^2))∈I at hh
    have hbase (u : A) : F (algebraMap A B u)=algebraMap A R u :=
      (IsScalarTower.algebraMap_apply A B R u).symm
    simpa only [n, map_sub F,map_add F,map_mul F,map_pow F,f,hbase] using hh
  refine ⟨a,b,c,?_⟩
  change y-n∈I
  rw [show y-n=(y-F (d*d'))+(F (d*d')-n) by ring]
  exact I.add_mem hz hn

/-- Every class in the actual local witness quotient has a three-term
representative with coefficients in the local coefficient ring. -/
theorem closedRing_three_term_spanning (p : ℕ) [Fact p.Prime]
    (y : InterpolationClosedRing p) :
    let t := interpolationCoefficientParameter p
    let f := algebraMap (InterpolationCoefficientRing p) (InterpolationClosedRing p)
    let x := interpolationVertexLargeGenerator t
    ∃ a b c : InterpolationCoefficientRing p,
      y - (f a+f b*x+f c*x^2)∈interpolationVertexFiberIdeal t := by
  let t := interpolationCoefficientParameter p
  have hg := six_gen_local (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)
  exact three_terms_after_localization (A := InterpolationCoefficientRing p)
    (B := interpolationAlgebra t) (R := InterpolationClosedRing p)
    (interpolationVertex t).primeCompl (fiberIdeal t) (fiberLargeGenerator t 0)
    (graded_three_term_congruence hg)
    (fun u => graded_denominator_image_unit hg _ (coeff_unit_on_vertex_denominator p u)) y

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.closedRing_three_term_spanning

