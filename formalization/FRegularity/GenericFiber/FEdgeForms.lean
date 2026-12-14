module

public import FRegularity.GenericFiber.FGenericFiberSimultaneousEdges
public import FRegularity.GenericFiber.FGenericFiberWitness
public import FRegularity.Interpolation.FInterpolationIntersectionBasis

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial

variable {K : Type*} [Field K]

local notation "S" => InterpolationPolynomialRing K
local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i
local notation "U[" t "]" => (fiberDifferenceOne t : InterpolationPolynomialRing K)
local notation "V[" t "]" => (fiberDifferenceTwo t : InterpolationPolynomialRing K)

/-- The two linear forms obtained after removing the common edge cubic. -/
@[expose] noncomputable def edgeU (t : K) : Fin 3 → S :=
  ![C t * X 1, X 0, -(C t * X 0) - X 1]

@[expose] noncomputable def edgeV (t : K) : Fin 3 → S :=
  ![-(C t * X 1) - X 2, C t * X 2, X 1]

theorem edgeU_hom (t : K) (i : Fin 3) : (edgeU t i).IsHomogeneous 1 := by
  fin_cases i
  · exact (isHomogeneous_X K _).C_mul t
  · exact isHomogeneous_X K _
  · exact ((isHomogeneous_X K _).C_mul t).neg.sub (isHomogeneous_X K _)

theorem edgeV_hom (t : K) (i : Fin 3) : (edgeV t i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((isHomogeneous_X K _).C_mul t).neg.sub (isHomogeneous_X K _)
  · exact (isHomogeneous_X K _).C_mul t
  · exact isHomogeneous_X K _

theorem edge_factors (t : K) (i : Fin 3) :
    fiberErase i U[t] = D[t,i] * edgeU t i ∧
    fiberErase i V[t] = D[t,i] * edgeV t i := by
  change fiberErase i (fiberLargePolynomial t 0 - fiberLargePolynomial t 1) = _ ∧
    fiberErase i (fiberLargePolynomial t 1 - fiberLargePolynomial t 2) = _
  fin_cases i <;> simp [fiberLargePolynomial, interpolationDifference, MvPolynomial.algebraMap_eq,
    edgeU, edgeV, fiberErase, map_pow] <;> constructor <;> ring

theorem edge_vertex_nonzero {t : K} (ht : t ≠ 0) (i : Fin 3) :
    fiberVertex i U[t] ≠ 0 ∨ fiberVertex i V[t] ≠ 0 := by
  change fiberVertex i (fiberLargePolynomial t 0 - fiberLargePolynomial t 1) ≠ 0 ∨
    fiberVertex i (fiberLargePolynomial t 1 - fiberLargePolynomial t 2) ≠ 0
  fin_cases i <;> simp [fiberLargePolynomial, ht]

private theorem edge_cover {t : K} (ht : t ≠ 0) (i j : Fin 3) (hji : j ≠ i) :
    ∃ a b : K, (X j : S) = C a * edgeU t i + C b * edgeV t i := by
  have h : C t⁻¹ * (C t : S) = 1 := by rw [← map_mul, inv_mul_cancel₀ ht, map_one]
  fin_cases i <;> fin_cases j
  · exact False.elim (hji rfl)
  · exact ⟨t⁻¹, 0, by simp [edgeU, ← mul_assoc, h]⟩
  · exact ⟨-1, -1, by simp [edgeU, edgeV]⟩
  · exact ⟨1, 0, by simp [edgeU]⟩
  · exact False.elim (hji rfl)
  · exact ⟨0, t⁻¹, by simp [edgeV, ← mul_assoc, h]⟩
  · exact ⟨-t⁻¹, -t⁻¹, by simp [edgeU, edgeV, mul_sub, ← mul_assoc, h]⟩
  · exact ⟨0, 1, by simp [edgeV]⟩
  · exact False.elim (hji rfl)

private theorem edge_linear_mul {R : Type*} [CommRing R] (u v a b z : R) :
    (a*u+b*v)*z = u*(a*z)+v*(b*z) := by ring

private theorem edge_monomial {t : K} (ht : t ≠ 0) {p : ℕ} [ExpChar K p] (e : ℕ)
    (i : Fin 3) (d : Fin 3 →₀ ℕ) (hd : d.degree = 2*p^e+1) (c : K) :
    ∃ a b : S, a.IsHomogeneous (p^e+1) ∧ b.IsHomogeneous (p^e+1) ∧
      fiberErase i (monomial d c) = edgeU t i ^ (p^e) * a + edgeV t i ^ (p^e) * b :=
  if hi : d i ≠ 0 then
    have hx : X i ∣ monomial d c := by
      exact ⟨monomial (d - Finsupp.single i 1) c, by
        rw [mul_comm, ← pow_one (X i), ← monomial_add_single,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))]⟩
    ⟨0,0,isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by
      simp [fiberErase_eq_zero_iff.mpr hx]⟩
  else
    have hdeg := interpolationCyclicDegree d i
    have hex : ∃ j, j ≠ i ∧ p^e ≤ d j :=
      if h : p^e ≤ d (i+1) then ⟨_,fiberNext_ne_own i,h⟩
      else ⟨_,fiberLast_ne_own i,by omega⟩
    let ⟨j,hj,hle⟩ := hex
    let ⟨a,b,hab⟩ := edge_cover ht i j hj
    let r := d - Finsupp.single j (p^e)
    have heq : r + Finsupp.single j (p^e) = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hle)
    have hr : r.degree = p^e+1 :=
      have he : r.degree + p^e = 2*p^e+1 := by
        simpa only [map_add,Finsupp.degree_single] using (congrArg Finsupp.degree heq).trans hd
      by omega
    let z := fiberErase i (monomial r c)
    have hz : z.IsHomogeneous (p^e+1) := fiberErase_homogeneous i (isHomogeneous_monomial c hr)
    ⟨C (a^(p^e))*z, C (b^(p^e))*z, hz.C_mul _, hz.C_mul _, calc
      _ = (X j) ^ (p^e) * z := by
        rw [← heq, monomial_add_single, map_mul, map_pow, fiberErase_X_ne hj, mul_comm]
      _ = _ := by rw [hab, add_pow_expChar_pow _ _ p e, mul_pow, mul_pow, ← map_pow, ← map_pow,
        edge_linear_mul]⟩

theorem edge_decompose_unadjusted {t : K} (ht : t ≠ 0) {p : ℕ} [ExpChar K p] (e : ℕ)
    (i : Fin 3) {f : S} (hf : f.IsHomogeneous (2*p^e+1)) :
    ∃ a b : S, a.IsHomogeneous (p^e+1) ∧ b.IsHomogeneous (p^e+1) ∧
      fiberErase i f = edgeU t i ^ (p^e) * a + edgeV t i ^ (p^e) * b :=
  have h (d : f.support) := edge_monomial ht (p := p) e i d.val
    (show d.val.degree = 2*p^e+1 by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hf (mem_support_iff.mp d.property))
    (f.coeff d.val)
  let a (d : f.support) := (h d).choose
  let b (d : f.support) := (h d).choose_spec.choose
  have h' (d : f.support) := (h d).choose_spec.choose_spec
  ⟨∑ d, a d, ∑ d, b d, (homogeneousSubmodule (Fin 3) K _).sum_mem (fun d _ ↦ (h' d).1),
    (homogeneousSubmodule (Fin 3) K _).sum_mem (fun d _ ↦ (h' d).2.1), calc
      _ = ∑ d : f.support, fiberErase i (monomial d.val (f.coeff d.val)) := by
        rw [← map_sum, Finset.sum_coe_sort f.support (fun d ↦ monomial d (f.coeff d)), ← as_sum]
      _ = _ := by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun d _ ↦ (h' d).2.2⟩

end FRegularity
