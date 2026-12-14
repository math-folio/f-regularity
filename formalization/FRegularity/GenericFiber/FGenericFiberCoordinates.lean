module

public import FRegularity.GenericFiber.FGenericFiberPiece
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Restriction to the three coordinate planes
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {K : Type u} [Field K]

/-- The evaluation that sets one variable to zero and fixes the other two. -/
@[expose] noncomputable def fiberErase (i : Fin 3) :
    InterpolationPolynomialRing K →ₐ[K] InterpolationPolynomialRing K :=
  MvPolynomial.aeval fun j ↦ if j = i then 0 else MvPolynomial.X j

@[simp] theorem fiberErase_X_same (i : Fin 3) :
    fiberErase i (MvPolynomial.X (R := K) i) = 0 := by simp [fiberErase]

theorem fiberErase_X_ne {i j : Fin 3} (h : j ≠ i) :
    fiberErase i (MvPolynomial.X (R := K) j) = MvPolynomial.X j := by simp [fiberErase, h]

@[simp] theorem fiberErase_C (i : Fin 3) (t : K) :
    fiberErase i (MvPolynomial.C t) = MvPolynomial.C t := by simp [fiberErase]

theorem fiberErase_idem (i : Fin 3) (f : InterpolationPolynomialRing K) :
    fiberErase i (fiberErase i f) = fiberErase i f := by
  have h : (fiberErase i : InterpolationPolynomialRing K →ₐ[K] InterpolationPolynomialRing K).comp
      (fiberErase i) = fiberErase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [fiberErase_X_ne hj]
  exact DFunLike.congr_fun h f

theorem fiberErase_eq_zero_iff {i : Fin 3} {f : InterpolationPolynomialRing K} :
    fiberErase i f = 0 ↔ MvPolynomial.X i ∣ f := by
  constructor
  · intro hf
    let I : Ideal (InterpolationPolynomialRing K) := Ideal.span {MvPolynomial.X i}
    let π := Ideal.Quotient.mkₐ K I
    have hπ : π (MvPolynomial.X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have h : π.comp (fiberErase i) = π := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hπ]
      · simp [fiberErase_X_ne hj]
    have hm := DFunLike.congr_fun h f
    change π (fiberErase i f) = π f at hm
    rw [hf, map_zero] at hm
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm.symm)
  · rintro ⟨g, rfl⟩
    simp

theorem fiber_next_ne_self : ∀ i : Fin 3, i+1 ≠ i := by decide
theorem fiber_last_ne_self : ∀ i : Fin 3, i+1+1 ≠ i := by decide
theorem fiber_next_ne_last : ∀ i : Fin 3, i+1 ≠ i+1+1 := by decide

theorem fiberErase_difference (t : K) (i : Fin 3) :
    fiberErase (K := K) i (interpolationDifference t MvPolynomial.X i) =
      interpolationDifference t MvPolynomial.X i := by
  simp [interpolationDifference, MvPolynomial.algebraMap_eq,
    fiberErase_X_ne (fiber_next_ne_self i), fiberErase_X_ne (fiber_last_ne_self i)]

theorem fiberErase_last_difference (t : K) (i : Fin 3) :
    fiberErase (K := K) (i+1+1) (interpolationDifference t MvPolynomial.X i) = MvPolynomial.X (i+1)^3 := by
  simp [interpolationDifference, MvPolynomial.algebraMap_eq, fiberErase_X_ne (fiber_next_ne_last i)]

theorem fiberDifference_ne_zero (t : K) (i : Fin 3) :
    (interpolationDifference t MvPolynomial.X i : InterpolationPolynomialRing K) ≠ 0 := by
  intro h
  have he := congrArg (fiberErase (i+1+1)) h
  rw [fiberErase_last_difference, map_zero] at he
  exact pow_ne_zero _ (MvPolynomial.X_ne_zero _) he

end FRegularity
