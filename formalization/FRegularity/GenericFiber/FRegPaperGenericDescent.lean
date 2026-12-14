module

public import FRegularity.GenericFiber.FRegPaperGenericEdges
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The full printed descent range on the generic fiber

This separates the statements at any m≥q, m≥1 from the previously
formalized special schedule m=q+2+k. It also makes literal the m=0
restriction kernel, including the usual interpretation in negative degree.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperGeneric

open MvPolynomial

variable {K : Type*} [Field K]

local notation "S" => InterpolationPolynomialRing K
local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i
local notation "U[" t "]" => (fiberDifferenceOne t : S)
local notation "V[" t "]" => (fiberDifferenceTwo t : S)

private theorem fiber_pow_mul_mem (t : K) {q m : ℕ} (hqm : q ≤ m)
    {u A : S} (hu : u ∈ interpolationPiece t 1)
    (hA : A ∈ genericFiberPiece t (q+1) (m-q)) :
    u^q*A ∈ genericFiberPiece t (2*q+1) m := by
  have hq : u^q ∈ genericFiberPiece t q q := by
    rw [genericFiberPiece_diag]
    exact fiber_power_mem_piece hu q
  have hsum : q+(q+1)=2*q+1 := by omega
  have hm : q+(m-q)=m := by omega
  simpa only [hsum, hm] using genericFiberPiece_mul hq hA

private theorem fiber_delta_mul_mem (t : K) {d m : ℕ} (hm : 0 < m)
    {A : S} (hA : A ∈ genericFiberPiece t d (m-1)) :
    interpolationDelta*A ∈ genericFiberPiece t d m := by
  have hsum : 1+(m-1)=m := by omega
  simpa only [pow_one, zero_add, hsum] using genericFiberPiece_mul
    (genericFiberPiece_delta_pow t 1) hA

private theorem edge_transform {u v a b d : S} (q n m : ℕ) (h : q+n=m) :
    d^m*(u^q*a+v^q*b) = (d*u)^q*(d^n*a)+(d*v)^q*(d^n*b) := by
  rw [← h, pow_add, mul_pow, mul_pow]
  ring

/-- Literal equality in the descent lemma, for every m≥q with m positive. -/
theorem generic_descent_iff {t : K} (ht : t ≠ 0) {p : ℕ} [ExpChar K p]
    (e m : ℕ) (hqm : p^e ≤ m) (hm : 0 < m) (f : S) :
    f ∈ genericFiberPiece t (2*p^e+1) m ↔
      ∃ A B C : S, A ∈ genericFiberPiece t (p^e+1) (m-p^e) ∧
        B ∈ genericFiberPiece t (p^e+1) (m-p^e) ∧
        C ∈ genericFiberPiece t (2*p^e+1) (m-1) ∧
        f = U[t]^(p^e)*A+V[t]^(p^e)*B+interpolationDelta*C := by
  let q := p^e
  constructor
  · intro hf
    obtain ⟨g,hg,hF⟩ := normalized_restrictions_weighted hf
    obtain ⟨a,b,ha,hb,he⟩ := weighted_edge_surjective ht (p := p) e m hg
    have hcast : (m:ℤ)-(p^e:ℕ) = ((m-p^e:ℕ):ℤ) := by omega
    rw [hcast] at ha hb
    obtain ⟨A,hA,hAa⟩ := fiberRestrictionsSurjective_of_vertices ht (by omega : 0 < q+1)
      ha.1 ha.2.1 (fun i ↦ by simpa only [zpow_natCast] using ha.2.2 i)
    obtain ⟨B,hB,hBb⟩ := fiberRestrictionsSurjective_of_vertices ht (by omega : 0 < q+1)
      hb.1 hb.2.1 (fun i ↦ by simpa only [zpow_natCast] using hb.2.2 i)
    have he' (i : Fin 3) :
        fiberErase i f = (fiberErase i U[t])^q*fiberErase i A +
          (fiberErase i V[t])^q*fiberErase i B := by
      rw [hF i, he i, hAa i, hBb i, (edge_factors t i).1, (edge_factors t i).2]
      exact edge_transform q (m-q) m (by dsimp only [q]; omega)
    let r := f-U[t]^q*A-V[t]^q*B
    have hr : r ∈ genericFiberPiece t (2*q+1) ((m-1)+1) := by
      have hsame : m-1+1=m := by omega
      rw [hsame]
      exact (genericFiberPiece t (2*q+1) m).sub_mem
        ((genericFiberPiece t (2*q+1) m).sub_mem hf
          (fiber_pow_mul_mem t hqm (fiberDifferenceOne_mem_piece t) hA))
        (fiber_pow_mul_mem t hqm (fiberDifferenceTwo_mem_piece t) hB)
    have hz (i : Fin 3) : fiberErase i r = 0 := by
      dsimp only [r]
      rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, he' i,
        add_sub_cancel_left, sub_self]
    obtain ⟨C,hC,hCr⟩ := fiber_restrictions_kernel ht hr hz
    exact ⟨A,B,C,hA,hB,hC, by dsimp [r] at hCr; linear_combination hCr⟩
  · rintro ⟨A,B,C,hA,hB,hC,rfl⟩
    exact (genericFiberPiece t (2*q+1) m).add_mem
      ((genericFiberPiece t (2*q+1) m).add_mem
        (fiber_pow_mul_mem t hqm (fiberDifferenceOne_mem_piece t) hA)
        (fiber_pow_mul_mem t hqm (fiberDifferenceTwo_mem_piece t) hB))
      (fiber_delta_mul_mem t hm hC)

/-- The degree-d homogeneous m=0 kernel is Δ times the degree-(d−3) forms,
and is zero when d<3. -/
theorem zero_order_restriction_kernel {d : ℕ} {f : S} (hf : f.IsHomogeneous d) :
    (∀ i, fiberErase i f = 0) ↔
      ∃ g : S, g.IsHomogeneous (d-3) ∧ (d<3 → g=0) ∧ f=interpolationDelta*g := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := fiber_delta_dvd_of_erase_zero h
    by_cases hd : 3 ≤ d
    · have he : 3+(d-3)=d := by omega
      refine ⟨homogeneousComponent (d-3) g, homogeneousComponent_isHomogeneous _ _,
        fun hn ↦ (not_lt_of_ge hd hn).elim, ?_⟩
      calc
        f = homogeneousComponent d f := (homogeneousComponent_eq_self hf).symm
        _ = homogeneousComponent d (interpolationDelta*g) := congrArg _ hg
        _ = _ := by
          simpa only [he] using (fiber_homogeneousComponent_mul (n := d-3) (r := g)
            (interpolationDelta_homogeneous (A := K)))
    · have hn : f = 0 := by
        by_contra hf0
        have hΔ0 : (interpolationDelta : S) ≠ 0 := by
          rw [interpolationDelta]
          exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ X_ne_zero i)
        have hg0 : g ≠ 0 := fun hz ↦ hf0 (by simp [hg, hz])
        have hΔ := (interpolationDelta_homogeneous (A := K)).totalDegree hΔ0
        have hD := congrArg totalDegree hg
        rw [hf.totalDegree hf0, totalDegree_mul_of_isDomain hΔ0 hg0, hΔ] at hD
        omega
      exact ⟨0,isHomogeneous_zero _ _ _,fun _ ↦ rfl,by simp [hn]⟩
  · rintro ⟨g,_,_,rfl⟩ i
    rw [interpolationDelta, prod_fin_three_cyclic _ i]
    simp only [map_mul, fiberErase_X_same, zero_mul]

end FRegularity.PaperGeneric

#print axioms FRegularity.PaperGeneric.generic_descent_iff
#print axioms FRegularity.PaperGeneric.zero_order_restriction_kernel
