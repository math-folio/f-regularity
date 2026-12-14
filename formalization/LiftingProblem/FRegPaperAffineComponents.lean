module

public import LiftingProblem.FRegPaperAffineAllQ

/-!
# The full homogeneous equality on the parameter open

[§11, eq:affine-components](../../papers/f-regularity/sec-affine.tex#L30).
Work directly over a domain in which t is a unit, in particular k[t,1/t].
Writing d = 2q+1+s shifts the edge index by s throughout the q steps.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperAffine
variable {K : Type*} [CommRing K] [IsDomain K] {t : K} {q s : ℕ}
local notation "S" => InterpolationPolynomialRing K
local notation "U₀" => (fiberDifferenceOne t : S)
local notation "V₀" => (fiberDifferenceTwo t : S)
local notation "Δ₀" => (interpolationDelta : S)

private theorem peel (ht : IsUnit t) (edges : TightPlus.FiberEdgeDecomposition t q s)
    (k : ℕ) (hk : k ≤ q) {f : S}
    (hf : f ∈ genericFiberPiece t (2*q+(1+s)) (q+1+s+k)) :
    ∃ a b r : S, a ∈ interpolationPiece t (q+(1+s)) ∧
      b ∈ interpolationPiece t (q+(1+s)) ∧ r ∈ genericFiberPiece t (2*q+(1+s)) (q+1+s) ∧
      Δ₀ ^ (q-k) * f = U₀ ^ q * a + V₀ ^ q * b + Δ₀ ^ q * r := by
  induction k generalizing f with
  | zero =>
    exact ⟨0, 0, f, Submodule.zero_mem _, Submodule.zero_mem _, by simpa using hf, by simp⟩
  | succ k ih =>
    have hf' : f ∈ genericFiberPiece t (2*q+(1+s)) (q+2+(s+k)) := by
      simpa only [show q+1+s+(k+1) = q+2+(s+k) by omega, Nat.succ_eq_add_one] using hf
    obtain ⟨a,b,r,ha,hb,hr,he⟩ :=
      TightPlus.fiber_inductiveStep_of_edge_decomposition ht edges (s+k) hf'
    rw [← Nat.add_assoc (q+1) s k] at hr
    obtain ⟨A,B,R,hA,hB,hR,hrec⟩ := ih (by omega) hr
    have hmem {u : S} (hu : u ∈ genericFiberPiece t (q+(1+s)) (2+(s+k))) :
        Δ₀ ^ (q-(k+1)) * u ∈ interpolationPiece t (q+(1+s)) := by
      have hidx : q-(k+1)+(2+(s+k)) = q+(1+s) := by omega
      simpa only [zero_add, hidx, genericFiberPiece_diag] using genericFiberPiece_mul
        (genericFiberPiece_delta_pow t (q-(k+1))) hu
    refine ⟨Δ₀ ^ (q-(k+1))*a+A, Δ₀ ^ (q-(k+1))*b+B, R,
      Submodule.add_mem _ (hmem ha) hA, Submodule.add_mem _ (hmem hb) hB, hR, ?_⟩
    have hp : Δ₀ ^ (q-k) = Δ₀ ^ (q-(k+1))*Δ₀ := by
      rw [show q-k = q-(k+1)+1 by omega, pow_succ]
    calc
      _ = U₀ ^ q * (Δ₀ ^ (q-(k+1))*a) + V₀ ^ q * (Δ₀ ^ (q-(k+1))*b) +
          Δ₀ ^ (q-k)*r := by rw [he, hp]; ring
      _ = _ := by rw [hrec]; ring

/-- Equality as a membership iff: u^q and v^q get the first two
coefficients, the three small generators get the remaining three.
Every coefficient belongs to precisely the required graded piece. -/
theorem affine_components (ht : IsUnit t) (p e d : ℕ) [ExpChar K p] (hd : 2*p^e+1 ≤ d) (f : S) :
    f ∈ interpolationPiece t d ↔
    ∃ a b : S, ∃ H : Fin 3 → S, a ∈ interpolationPiece t (d-p^e) ∧
      b ∈ interpolationPiece t (d-p^e) ∧ (∀ i, H i ∈ interpolationPiece t (d-p^e)) ∧
      f = U₀ ^ (p^e)*a + V₀ ^ (p^e)*b + ∑ i, fiberSmallPolynomial i ^ (p^e)*H i := by
  let q := p^e
  constructor
  · intro hf
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hd
    have hf' : f ∈ genericFiberPiece t (2*q+(1+s)) (q+1+s+q) := by
      simpa only [show q+1+s+q = 2*q+(1+s) by omega, genericFiberPiece_diag,
        show 2*q+(1+s) = 2*q+1+s by omega] using hf
    obtain ⟨a,b,r,ha,hb,hr,he⟩ :=
      peel ht (TightPlus.fiber_edge_decomposition ht (p := p) e s) q le_rfl hf'
    rw [Nat.sub_self, pow_zero, one_mul] at he
    rw [mem_genericFiberPiece] at hr
    let n := s+1+3*(q+1+s)
    obtain ⟨g,hg,hg'⟩ := fiber_homogeneous_exists_coefficients
      (q := q) (n := n+q) (f := r) (by unfold n; omega)
      (by convert hr.1 using 1; unfold n; omega)
    obtain ⟨H,hH,hEq⟩ := fiber_coefficients_mem_of_lift_divide
      (TightPlus.fiberQuotientsLift ht (Nat.succ_pos s) (q+1+s))
      (TightPlus.fiberQuotientsDivide ht (by omega)) hr.2 hg hg'
    rw [show 2*p^e+1+s-p^e = q+(1+s) by omega]
    refine ⟨a,b,H,ha,hb,fun i ↦ mem_interpolationPiece.mpr ⟨?_,?_⟩,?_⟩
    · convert (hH i).1 using 1
      omega
    · simpa only [Nat.add_assoc] using (hH i).2
    · rw [he, hEq, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [fiberSmallPolynomial, mul_pow, mul_assoc, mul_left_comm, q]
  · rintro ⟨a,b,H,ha,hb,hH,rfl⟩
    have mul {g h : S} (hg : g ∈ interpolationPiece t 1)
        (hh : h ∈ interpolationPiece t (d-p^e)) :
        g ^ (p^e) * h ∈ interpolationPiece t d := by
      simpa only [show p^e+(d-p^e) = d by omega] using
        interpolationPiece_mul (fiber_power_mem_piece hg (p^e)) hh
    exact Submodule.add_mem _ (Submodule.add_mem _
      (mul (fiberDifferenceOne_mem_piece t) ha) (mul (fiberDifferenceTwo_mem_piece t) hb))
      (Submodule.sum_mem _ fun i _ ↦ mul (fiberSmallPolynomial_mem_piece t i) (hH i))

/-- The exact graded equality for the Laurent coefficient ring in §11. -/
theorem laurent_components (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e d : ℕ) (hd : 2*p^e+1 ≤ d) :
    let t₀ := (Polynomial.X : Polynomial k)
    let K₀ := Localization.Away t₀
    let u := algebraMap (Polynomial k) K₀ t₀
    let S₀ := InterpolationPolynomialRing K₀
    ∀ f : S₀, f ∈ interpolationPiece u d ↔
      ∃ a b : S₀, ∃ H : Fin 3 → S₀, a ∈ interpolationPiece u (d-p^e) ∧
        b ∈ interpolationPiece u (d-p^e) ∧ (∀ i, H i ∈ interpolationPiece u (d-p^e)) ∧
        f = (fiberDifferenceOne u : S₀) ^ (p^e)*a + (fiberDifferenceTwo u : S₀) ^ (p^e)*b +
          ∑ i, fiberSmallPolynomial i ^ (p^e)*H i := by
  let t₀ := (Polynomial.X : Polynomial k)
  let K₀ := Localization.Away t₀
  have hn : t₀ ≠ 0 := Polynomial.X_ne_zero
  let : IsDomain K₀ := IsLocalization.Away.isDomain K₀ hn
  let : ExpChar K₀ p := expChar_of_injective_algebraMap
    (IsLocalization.injective K₀ (powers_le_nonZeroDivisors_of_noZeroDivisors hn)) p
  exact affine_components (K := K₀) (IsLocalization.Away.algebraMap_isUnit t₀) p e d hd

end FRegularity.PaperAffine
