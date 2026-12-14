module

public import FRegularity.TestIdeals.FRegPaperTestCoefficients

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

namespace FRegularity.PaperTests
open FRegularity.PaperAudit

/-- A cubic normal form whose top coefficient detects a prime has no
nontrivial annihilation by an element outside that prime. -/
theorem cubic_triangular_coefficients {A R : Type*} [CommRing A] [CommRing R]
    {I P : Ideal R} (hp : P.IsPrime) (f : A →+* R)
    (hc : ∀ a, f a∈P → a=0) {x s : R} (hx : x^3∈I)
    (hcolon : ∀ y, x^2*y∈I → y∈P) (hs : s∉P)
    {a b c : A} (hh : s*(f a+f b*x+f c*x^2)∈I) :
    a=0 ∧ b=0 ∧ c=0 := by
  have lift (a : A) (ha : x^2*(s*f a)∈I) : a=0 :=
    hc a ((hp.mem_or_mem (hcolon _ ha)).resolve_left hs)
  have subback {r w : R} (hr : r∈I) (h : r-w∈I) : w∈I := by
    have hh := I.sub_mem hr h
    rwa [sub_sub_cancel] at hh
  have h0 : a=0 := by
    apply lift
    apply subback (I.mul_mem_left (x^2) hh)
    rw [show x^2*(s*(f a+f b*x+f c*x^2))-x^2*(s*f a) =
      x^3*(s*f b+s*f c*x) by ring]
    exact I.mul_mem_right _ hx
  simp only [h0,map_zero,zero_add] at hh
  have h1 : b=0 := by
    apply lift
    apply subback (I.mul_mem_left x hh)
    rw [show x*(s*(f b*x+f c*x^2))-x^2*(s*f b) = x^3*(s*f c) by ring]
    exact I.mul_mem_right _ hx
  simp only [h1,map_zero,zero_mul,zero_add] at hh
  have h2 : c=0 := lift c (by
    convert hh using 1
    ring)
  exact ⟨h0,h1,h2⟩

theorem closedRing_large_cube_mem (p : ℕ) [Fact p.Prime] :
    let t := interpolationCoefficientParameter p
    interpolationVertexLargeGenerator t ^ 3∈interpolationVertexFiberIdeal t := by
  let t := interpolationCoefficientParameter p
  have hB : (fiberLargeGenerator t 0)^3 ∈ fiberIdeal t := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow]
    exact fiber_class_cube_zero t
  let f := algebraMap (interpolationAlgebra t) (InterpolationClosedRing p)
  change f (fiberLargeGenerator t 0)^3 ∈ (fiberIdeal t).map f
  rw [← map_pow f (fiberLargeGenerator t 0) 3]
  exact Ideal.mem_map_of_mem f hB

private theorem closedRing_coeff_mem_positive_zero (p : ℕ) [Fact p.Prime]
    (a : InterpolationCoefficientRing p)
    (ha : algebraMap _ (InterpolationClosedRing p) a∈vertexLineIdeal (interpolationCoefficientParameter p)) :
    a=0 := by
  rw [← closedCoefficient_ker p] at ha
  change closedCoefficient p (algebraMap _ (InterpolationClosedRing p) a)=0 at ha
  rwa [closedCoefficient_on_coefficient] at ha

theorem closedRing_three_term_annihilated (p : ℕ) [Fact p.Prime]
    {a b c : InterpolationCoefficientRing p} {s : InterpolationClosedRing p}
    (hs : s∉vertexLineIdeal (interpolationCoefficientParameter p))
    (hh : let t := interpolationCoefficientParameter p
      let f := algebraMap (InterpolationCoefficientRing p) (InterpolationClosedRing p)
      let x := interpolationVertexLargeGenerator t
      s*(f a+f b*x+f c*x^2)∈interpolationVertexFiberIdeal t) :
    a=0 ∧ b=0 ∧ c=0 :=
  cubic_triangular_coefficients (vertexLineIdeal_isPrime (interpolationCoefficientParameter p))
    (algebraMap (InterpolationCoefficientRing p) (InterpolationClosedRing p))
    (closedRing_coeff_mem_positive_zero p) (closedRing_large_cube_mem p)
    (fun y hy => vertex_colon_line (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p) y hy) hs hh

/-- The three graded normal-form coefficients remain independent after
localizing at the closed vertex. -/
theorem closedRing_three_term_independence (p : ℕ) [Fact p.Prime]
    {a b c : InterpolationCoefficientRing p}
    (hh : let t := interpolationCoefficientParameter p
      let f := algebraMap (InterpolationCoefficientRing p) (InterpolationClosedRing p)
      let x := interpolationVertexLargeGenerator t
      f a+f b*x+f c*x^2∈interpolationVertexFiberIdeal t) :
    a=0 ∧ b=0 ∧ c=0 := by
  apply closedRing_three_term_annihilated p (s := 1)
    (fun h => (vertexLineIdeal_isPrime (interpolationCoefficientParameter p)).ne_top
      (by rw [Ideal.eq_top_iff_one]; exact h))
  simpa only [one_mul] using hh

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.closedRing_three_term_independence
#print axioms FRegularity.PaperTests.closedRing_large_cube_mem

