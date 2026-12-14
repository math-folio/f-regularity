module

public import FRegularity.Interpolation.FInterpolationPolynomialGrading
public import FRegularity.GenericFiber.FGenericFiberCorrection

/-!
# The spaces `V(d,m)` and homogeneous coefficient decompositions
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open scoped BigOperators

universe u

variable {K : Type u} [CommRing K]

/-- The space `V(d,m)` of homogeneous polynomials in the three ideal powers. -/
@[expose] noncomputable def genericFiberPiece (t : K) (d m : ℕ) :
    Submodule K (InterpolationPolynomialRing K) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) K (d + 3 * m) ⊓
    ⨅ i : Fin 3, (interpolationIdeal t MvPolynomial.X i ^ m).restrictScalars K

theorem mem_genericFiberPiece {t : K} {d m : ℕ} {f : InterpolationPolynomialRing K} :
    f ∈ genericFiberPiece t d m ↔
      f.IsHomogeneous (d + 3 * m) ∧ ∀ i, f ∈ interpolationIdeal t MvPolynomial.X i ^ m := by
  simp [genericFiberPiece]

/-- The diagonal spaces are precisely the graded pieces of the algebra. -/
theorem genericFiberPiece_diag (t : K) (n : ℕ) :
    genericFiberPiece t n n = interpolationPiece t n := by
  have hn : n + 3 * n = 4 * n := by omega
  simp [genericFiberPiece, interpolationPiece, hn]

theorem genericFiberPiece_mul {t : K} {d e m n : ℕ} {f g : InterpolationPolynomialRing K}
    (hf : f ∈ genericFiberPiece t d m) (hg : g ∈ genericFiberPiece t e n) :
    f * g ∈ genericFiberPiece t (d + e) (m + n) := by
  rw [mem_genericFiberPiece] at hf hg ⊢
  refine ⟨?_, fun i ↦ ?_⟩
  · have hd : (d + 3 * m) + (e + 3 * n) = d + e + 3 * (m + n) := by omega
    simpa only [hd] using hf.1.mul hg.1
  · rw [pow_add]
    exact Ideal.mul_mem_mul (hf.2 i) (hg.2 i)

theorem genericFiberPiece_delta_pow (t : K) (n : ℕ) :
    (interpolationDelta ^ n : InterpolationPolynomialRing K) ∈ genericFiberPiece t 0 n := by
  rw [mem_genericFiberPiece]
  exact ⟨by simpa using interpolationDelta_homogeneous.pow n,
    fun i ↦ Ideal.pow_mem_pow (interpolationDelta_mem_ideal t i) n⟩

/-- Above degree `3(q-1)`, every monomial has a variable with exponent at least `q`. -/
theorem fiber_homogeneous_exists_coefficients {f : InterpolationPolynomialRing K} {q n : ℕ}
    (hdegree : 3 * q ≤ n + q + 2) (hf : f.IsHomogeneous (n + q)) :
    ∃ h : Fin 3 → InterpolationPolynomialRing K, (∀ i, (h i).IsHomogeneous n) ∧
      f = ∑ i, MvPolynomial.X i ^ q * h i := by
  classical
  let P := MvPolynomial.homogeneousSubmodule (Fin 3) K n
  let L : (Fin 3 → P) →ₗ[K] InterpolationPolynomialRing K :=
    ∑ i : Fin 3, ((LinearMap.mulLeft K (MvPolynomial.X i ^ q)).comp P.subtype).comp
      (LinearMap.proj i)
  have heval (g : Fin 3 → P) : L g = ∑ i, MvPolynomial.X i ^ q * (g i : InterpolationPolynomialRing K) := by
    simp [L, LinearMap.sum_apply]
  suffices f ∈ LinearMap.range L by
    obtain ⟨g, hg⟩ := this
    exact ⟨fun i ↦ g i, fun i ↦ (g i).property, hg.symm.trans (heval g)⟩
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  have hs : a.degree = n + q := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hf (MvPolynomial.mem_support_iff.mp ha)
  have hex : ∃ i : Fin 3, q ≤ a i := by
    by_contra! h
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hs
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  obtain ⟨i, hi⟩ := hex
  let e := a - Finsupp.single i q
  have hadd : Finsupp.single i q + e = a :=
    add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hd : e.degree = n := by
    have hh := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single] at hh
    omega
  let g : P := ⟨MvPolynomial.monomial e (f.coeff a), MvPolynomial.isHomogeneous_monomial _ hd⟩
  refine ⟨Pi.single i g, ?_⟩
  rw [heval, Finset.sum_eq_single i, Pi.single_eq_same]
  · change MvPolynomial.X i ^ q * MvPolynomial.monomial e (f.coeff a) = _
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp
  · simp

end FRegularity
