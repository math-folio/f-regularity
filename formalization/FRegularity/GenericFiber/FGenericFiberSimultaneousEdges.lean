module

public import FRegularity.GenericFiber.FGenericFiberCoordinates

/-!
# Edge restrictions and vertex values for the generic fiber
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open MvPolynomial

variable {K : Type u} [Field K]

local notation "S" => InterpolationPolynomialRing K

local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i

theorem fiberNext_ne_own : ∀ i : Fin 3, i + 1 ≠ i := by decide
theorem fiberLast_ne_own : ∀ i : Fin 3, i + 1 + 1 ≠ i := by decide
theorem fiberLast_ne_next : ∀ i : Fin 3, i + 1 + 1 ≠ i + 1 := by decide

private theorem vertex_cases : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by decide

/-- Evaluation at the vertex at which only the coordinate `i` is one. -/
noncomputable def fiberVertex (i : Fin 3) : S →ₐ[K] K :=
  MvPolynomial.aeval fun j ↦ if j = i then 1 else 0

private noncomputable def vertexProject (i : Fin 3) : S →ₐ[K] S :=
  MvPolynomial.aeval fun j ↦ if j = i then X j else 0

@[simp] theorem fiberVertex_X (i j : Fin 3) :
    fiberVertex i (X j : S) = if j = i then 1 else 0 := by simp [fiberVertex]

@[simp] theorem fiberVertex_C (i : Fin 3) (a : K) : fiberVertex i (C a : S) = a := by
  simp [fiberVertex]

private theorem vertexProject_X (i j : Fin 3) :
    vertexProject i (X j : S) = if j = i then X j else 0 := by simp [vertexProject]

private theorem vertexProject_C (i : Fin 3) (a : K) :
    vertexProject i (C a : S) = C a := by simp [vertexProject, MvPolynomial.algebraMap_eq]

/-- An edge restriction remains homogeneous. -/
theorem fiberErase_homogeneous (i : Fin 3) {N : ℕ} {f : S} (hf : f.IsHomogeneous N) :
    (fiberErase i f).IsHomogeneous N := by
  have h (j : Fin 3) : (if j = i then (0 : S) else X j).IsHomogeneous 1 := by
    by_cases hj : j = i
    · rw [ite_eq_left hj]
      exact isHomogeneous_zero (σ := Fin 3) K 1
    · rw [ite_eq_right hj]
      exact isHomogeneous_X K j
  unfold fiberErase
  simpa only [one_mul] using hf.aeval _ h

theorem fiberErase_comm (i j : Fin 3) (f : S) :
    fiberErase i (fiberErase j f) = fiberErase j (fiberErase i f) := by
  have h : (fiberErase i : S →ₐ[K] S).comp (fiberErase j) =
      (fiberErase j).comp (fiberErase i) := by
    ext r : 1
    simp only [AlgHom.comp_apply]
    by_cases hir : r = i <;> by_cases hjr : r = j
    · rw [hjr, fiberErase_X_same, map_zero, ← hjr, hir, fiberErase_X_same, map_zero]
    · rw [fiberErase_X_ne hjr, hir, fiberErase_X_same, map_zero]
    · rw [fiberErase_X_ne hir, hjr, fiberErase_X_same, map_zero]
    · rw [fiberErase_X_ne hir, fiberErase_X_ne hjr, fiberErase_X_ne hir]
  exact DFunLike.congr_fun h f

theorem fiberVertex_erase {i j : Fin 3} (h : i ≠ j) (f : S) :
    fiberVertex i (fiberErase j f) = fiberVertex i f := by
  have he : (fiberVertex i : S →ₐ[K] K).comp (fiberErase j) = fiberVertex i := by
    ext r
    by_cases hr : r = j
    · subst r
      simp [h.symm]
    · simp [fiberErase_X_ne hr]
  exact DFunLike.congr_fun he f

private theorem vertexProject_comp_erase {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (f : S) :
    fiberErase i (fiberErase j f) = vertexProject k f := by
  have h : (fiberErase i : S →ₐ[K] S).comp (fiberErase j) = vertexProject k := by
    ext r
    rcases vertex_cases i j k hij hjk hik r with rfl|rfl|rfl
    · simp [fiberErase_X_ne hij, vertexProject_X, hik]
    · simp [vertexProject_X, hjk]
    · simp [fiberErase_X_ne hik.symm, fiberErase_X_ne hjk.symm, vertexProject_X]
  exact DFunLike.congr_fun h f

private theorem vertexProject_monomial (k : Fin 3) (e : Fin 3 →₀ ℕ) (a : K) :
    vertexProject k (monomial e a) = C (fiberVertex k (monomial e a)) * X k ^ e.degree := by
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, vertexProject_C, fiberVertex_C, map_mul]
  simp only [Finsupp.prod, map_prod, map_pow, fiberVertex_X, vertexProject_X]
  by_cases h : ∀ i ∈ e.support, i = k
  · have hleft : (∏ i ∈ e.support, (if i = k then X i else 0 : S) ^ e i) =
        ∏ i ∈ e.support, (X k : S) ^ e i := by
      exact Finset.prod_congr rfl (fun i hi ↦ by rw [h i hi, ite_eq_left rfl])
    have hright : (∏ i ∈ e.support, C (if i = k then 1 else 0 : K) ^ e i) = (1 : S) := by
      exact Finset.prod_eq_one (fun i hi ↦ by rw [ite_eq_left (h i hi), map_one, one_pow])
    rw [hleft, hright, mul_one, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  · simp only [not_forall] at h
    obtain ⟨i, hi, hk⟩ := h
    have he : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [Finset.prod_eq_zero hi (by rw [ite_eq_right hk, zero_pow he]),
      Finset.prod_eq_zero hi (by rw [ite_eq_right hk, map_zero, zero_pow he]), mul_zero, zero_mul]

/-- The intersection of two distinct coordinate faces is a vertex monomial. -/
theorem fiberErase_erase_homogeneous {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) {N : ℕ} {f : S} (hf : f.IsHomogeneous N) :
    fiberErase i (fiberErase j f) = C (fiberVertex k f) * X k ^ N := by
  rw [vertexProject_comp_erase hij hjk hik, MvPolynomial.as_sum f]
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [vertexProject_monomial, show e.degree = N by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp he)]

theorem fiberVertex_difference_next (t : K) (i : Fin 3) :
    fiberVertex (i + 1) D[t, i] = 1 := by
  simp [interpolationDifference, MvPolynomial.algebraMap_eq, fiberLast_ne_next i]

theorem fiberVertex_difference_last (t : K) (i : Fin 3) :
    fiberVertex (i + 1 + 1) D[t, i] = -t := by
  simp [interpolationDifference, MvPolynomial.algebraMap_eq, (fiberLast_ne_next i).symm]

/-- The cubic difference is homogeneous of degree three. -/
theorem fiberDifference_homogeneous (t : K) (i : Fin 3) :
    D[t, i].IsHomogeneous 3 := by
  rw [interpolationDifference, MvPolynomial.algebraMap_eq]
  exact (isHomogeneous_X_pow _ _).sub ((isHomogeneous_X_pow _ _).C_mul _)

/-- A representative on a coordinate face can be chosen to vanish at its two
endpoints by adding a multiple of the relevant cubic difference power. -/
theorem fiberEdge_zero_vertices {t : K} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d)
    (m : ℕ) (i : Fin 3) {f : S} (hf : f.IsHomogeneous (d + 3 * m)) :
    ∃ e : S, e.IsHomogeneous (d + 3 * m) ∧ fiberErase i e = e ∧
      fiberVertex (i + 1) e = 0 ∧ fiberVertex (i + 1 + 1) e = 0 ∧
      e - fiberErase i f ∈ interpolationIdeal t X i ^ m := by
  let a := fiberVertex (i + 1) f
  let b := fiberVertex (i + 1 + 1) f
  let P : S := C a * X (i + 1) ^ d + C (b / (-t) ^ m) * X (i + 1 + 1) ^ d
  let e := fiberErase i f - D[t, i] ^ m * P
  have hP : P.IsHomogeneous d :=
    (isHomogeneous_C_mul_X_pow _ _ _).add (isHomogeneous_C_mul_X_pow _ _ _)
  refine ⟨e, (fiberErase_homogeneous i hf).sub ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_comm] using ((fiberDifference_homogeneous t i).pow m).mul hP
  · simp [e, P, fiberErase_idem, fiberErase_difference, fiberErase_X_ne (fiberNext_ne_own i),
      fiberErase_X_ne (fiberLast_ne_own i)]
  · simp [e, P, a, fiberVertex_erase (fiberNext_ne_own i), fiberVertex_difference_next,
      fiberLast_ne_next i, Nat.ne_of_gt hd]
  · simp [e, P, b, fiberVertex_erase (fiberLast_ne_own i), fiberVertex_difference_last,
      (fiberLast_ne_next i).symm, Nat.ne_of_gt hd,
      mul_div_cancel₀ _ (pow_ne_zero m (neg_ne_zero.mpr ht))]
  · change fiberErase i f - D[t, i] ^ m * P - fiberErase i f ∈ _
    rw [sub_sub_cancel_left]
    apply Submodule.neg_mem
    apply Ideal.mul_mem_right
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _

private theorem fiberEdge_erase_three {N : ℕ} (hN : 0 < N) {e : Fin 3 → S}
    (hd : ∀ i, (e i).IsHomogeneous N) (he : ∀ i, fiberErase i (e i) = e i)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    fiberErase i (fiberErase j (e k)) = 0 := by
  rw [← he k]
  rw [fiberErase_erase_homogeneous hjk hik.symm hij.symm (hd k), map_mul,
    fiberErase_C, map_pow, fiberErase_X_same, zero_pow (Nat.ne_of_gt hN), mul_zero]

/-- Edges of positive degree whose restrictions agree on every common vertex
are the edge restrictions of one homogeneous polynomial. -/
theorem fiberGlueCompatibleEdges {N : ℕ} (hN : 0 < N) {e : Fin 3 → S}
    (hd : ∀ i, (e i).IsHomogeneous N) (he : ∀ i, fiberErase i (e i) = e i)
    (hcompat : ∀ i j, fiberErase i (e j) = fiberErase j (e i)) :
    ∃ F : S, F.IsHomogeneous N ∧ ∀ i, fiberErase i F = e i := by
  let F := (e 0 + e 1 + e 2) -
    (fiberErase 0 (e 1) + fiberErase 1 (e 2) + fiberErase 2 (e 0))
  refine ⟨F, ((hd 0).add (hd 1) |>.add (hd 2)).sub
    (((fiberErase_homogeneous 0 (hd 1)).add (fiberErase_homogeneous 1 (hd 2))).add
      (fiberErase_homogeneous 2 (hd 0))), fun i ↦ ?_⟩
  dsimp only [F]
  simp only [map_sub, map_add]
  fin_cases i
  · change fiberErase 0 (e 0) + fiberErase 0 (e 1) + fiberErase 0 (e 2) -
      (fiberErase 0 (fiberErase 0 (e 1)) + fiberErase 0 (fiberErase 1 (e 2)) +
        fiberErase 0 (fiberErase 2 (e 0))) = e 0
    rw [he 0, fiberErase_idem, fiberEdge_erase_three hN hd he (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2),
      fiberErase_comm 0 2, he 0, ← hcompat 0 2]
    abel
  · change fiberErase 1 (e 0) + fiberErase 1 (e 1) + fiberErase 1 (e 2) -
      (fiberErase 1 (fiberErase 0 (e 1)) + fiberErase 1 (fiberErase 1 (e 2)) +
        fiberErase 1 (fiberErase 2 (e 0))) = e 1
    rw [he 1, fiberErase_comm 1 0, he 1, ← hcompat 1 0, fiberErase_idem,
      fiberEdge_erase_three hN hd he (by decide : (1 : Fin 3) ≠ 2)
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0)]
    abel
  · change fiberErase 2 (e 0) + fiberErase 2 (e 1) + fiberErase 2 (e 2) -
      (fiberErase 2 (fiberErase 0 (e 1)) + fiberErase 2 (fiberErase 1 (e 2)) +
        fiberErase 2 (fiberErase 2 (e 0))) = e 2
    rw [he 2, fiberErase_idem, fiberErase_comm 2 1, he 2, ← hcompat 2 1,
      fiberEdge_erase_three hN hd he (by decide : (2 : Fin 3) ≠ 0)
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)]
    abel

private theorem last_next_eq : ∀ i : Fin 3, i + 1 + 1 + 1 = i := by decide

/-- The weighted compatibility (8) becomes equality on pairwise
intersections after multiplying each edge by its cubic difference power. -/
theorem fiberWeightedEdges_compatible (t : K) {d m : ℕ} {e : Fin 3 → S}
    (hd : ∀ i, (e i).IsHomogeneous d) (he : ∀ i, fiberErase i (e i) = e i)
    (hcompat : ∀ i, fiberVertex (i + 1 + 1) (e (i + 1)) =
      (-t) ^ m * fiberVertex (i + 1 + 1) (e i)) :
    ∀ i j, fiberErase i (D[t,j] ^ m * e j) = fiberErase j (D[t,i] ^ m * e i) := by
  let b (i : Fin 3) := D[t,i] ^ m * e i
  have hB (i) : (b i).IsHomogeneous (3 * m + d) :=
    ((fiberDifference_homogeneous t i).pow m).mul (hd i)
  have hBface (i) : fiberErase i (b i) = b i := by
    simp [b, fiberErase_difference, he]
  have hBnext (i) : fiberErase i (b (i + 1)) = fiberErase (i + 1) (b i) := by
    have hl := fiberLast_ne_own i
    have h := fiberLast_ne_next i
    calc
      fiberErase i (b (i + 1)) = C (fiberVertex (i + 1 + 1) (b (i + 1))) * X (i + 1 + 1) ^ (3*m+d) := by
        simpa only [hBface] using fiberErase_erase_homogeneous
          (fiberNext_ne_own i).symm h.symm hl.symm (hB (i + 1))
      _ = C (fiberVertex (i + 1 + 1) (b i)) * X (i + 1 + 1) ^ (3*m+d) := by
        simp only [b, map_mul, map_pow, fiberVertex_difference_next, fiberVertex_difference_last,
          one_pow, one_mul, hcompat i]
      _ = fiberErase (i + 1) (b i) := by
        symm
        simpa only [hBface] using fiberErase_erase_homogeneous
          (fiberNext_ne_own i) hl.symm h.symm (hB i)
  intro i j
  rcases (show j = i ∨ j = i + 1 ∨ j = i + 1 + 1 by
    exact vertex_cases i (i + 1) (i + 1 + 1) (fiberNext_ne_own i).symm
      (fiberLast_ne_next i).symm (fiberLast_ne_own i).symm j) with rfl | rfl | rfl
  · rfl
  · exact hBnext i
  · have h := (hBnext (i + 1 + 1)).symm
    simpa only [last_next_eq] using h

end FRegularity
