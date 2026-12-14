module

public import FRegularity.GenericFiber.FRegPaperGenericEdges
public import FRegularity.GenericFiber.FGenericFiberSimultaneousLift
public import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericContainment

/-!
# Edge obstruction for the anti-canonical algebra

The degree-zero twist at any positive level has zero edge restrictions:
the three constant restrictions have product monodromy different from one.
In twist two, by contrast, one can prescribe a nonzero restriction at
every level. No separability or algebraic-closure assumption is used.
-/
public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperAnti
open MvPolynomial

/-- The coefficient parameter cannot have finite multiplicative order,
even up to sign. -/
theorem parameter_twist_ne (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    ((-interpolationGenericParameter p)^m)^3 ≠ 1 := by
  intro he
  let R := InterpolationCoefficientRing p
  let L := InterpolationCoefficientFractionField p
  let t := interpolationCoefficientParameter p
  have hx : ((-t)^m)^3 = 1 := by
    apply IsFractionRing.injective R L
    rw [map_pow,map_pow,map_neg,map_one]
    exact he
  have hi : IsUnit (-t) :=
    IsUnit.of_pow_eq_one (show (-t)^(m*3) = 1 by rw [pow_mul,hx]) (by omega)
  exact IsLocalRing.notMem_maximalIdeal.mpr hi
    ((IsLocalRing.maximalIdeal R).neg_mem (interpolationCoefficientParameter_mem_maximalIdeal p))

variable {K : Type*} [Field K]
local notation "S" => InterpolationPolynomialRing K

theorem constant_cycle {c : K} (hc : c^3 ≠ 1) (w : Fin 3 → K)
    (hw : ∀ i, w (i + 1) = c * w i) (i : Fin 3) : w i = 0 := by
  have hcyc : i+1+1+1 = i := by revert i; decide
  have h : c^3 * w i = w i := by
    rw [show c^3*w i = c*(c*(c*w i)) by ring,
      ← hw i,← hw (i+1),← hw (i+1+1),hcyc]
  by_contra hn
  exact hc (mul_right_cancel₀ hn (h.trans (one_mul _).symm))

/-- Zero-edge constraint in twist zero. -/
theorem zero_edge {t : K} {m : ℕ} (ht : ((-t)^m)^3 ≠ 1)
    {f : S} (hf : f ∈ genericFiberPiece t 0 m) (i : Fin 3) :
    fiberErase i f = 0 := by
  obtain ⟨a,ha,he⟩ := PaperGeneric.normalized_restrictions_weighted hf
  let w (j : Fin 3) := (a j).coeff 0
  have hw (j : Fin 3) : a j = C (w j) := by
    rw [← homogeneousComponent_eq_self (ha.1 j),homogeneousComponent_zero]
  have hc (j : Fin 3) : w (j+1) = (-t)^m*w j := by
    have h := ha.2.2 j
    rw [hw, hw, fiberVertex_C, fiberVertex_C, zpow_natCast] at h
    exact h
  rw [he i,hw i,constant_cycle ht w hc i,map_zero,mul_zero]

/-- A nonvanishing witness in twist two at each level. Its edge
multiplier is the product of the two surviving coordinate variables. -/
theorem twist_two {t : K} (ht : t ≠ 0) (m : ℕ) :
    ∃ g ∈ genericFiberPiece t 2 m, ∀ i, fiberErase i g ≠ 0 := by
  let e (i : Fin 3) : S := X (i+1)*X (i+1+1)
  have hhom (i : Fin 3) : (e i).IsHomogeneous 2 :=
    (isHomogeneous_X K (i+1)).mul (isHomogeneous_X K (i+1+1))
  have hface (i : Fin 3) : fiberErase i (e i) = e i := by
    rw [show e i = _ * _ from rfl, map_mul, fiberErase_X_ne (fiber_next_ne_self i),
      fiberErase_X_ne (fiber_last_ne_self i)]
  have hvis (i j : Fin 3) : fiberVertex j (e i) = 0 := by
    unfold e
    rw [map_mul, fiberVertex_X, fiberVertex_X]
    split_ifs with h₁ h₂
    · exact (fiber_next_ne_last i (h₁.trans h₂.symm)).elim
    all_goals simp
  have hcompat (i : Fin 3) : fiberVertex (i+1+1) (e (i+1)) =
      (-t)^m*fiberVertex (i+1+1) (e i) := by rw [hvis,hvis,mul_zero]
  obtain ⟨g,hg,hge⟩ := fiberRestrictionsSurjective_of_vertices ht (by decide : 0 < 2)
    hhom hface hcompat
  refine ⟨g,hg,fun i ↦ ?_⟩
  rw [hge i]
  exact mul_ne_zero (pow_ne_zero _ (fiberDifference_ne_zero _ _))
    (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

end FRegularity.PaperAnti
