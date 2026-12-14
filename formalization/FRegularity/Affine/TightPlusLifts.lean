module

public import FRegularity.Affine.TightPlusUnit

/-!
# Simultaneous lifts over a domain

Adapted from the corresponding FGenericFiber and FEdge arguments in this project.
The coefficient is a unit of a domain. In particular no arbitrary polynomial in
the parameter is inverted.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false

namespace FRegularity.TightPlus

universe u

section GenericFiberSimultaneousEdges

open MvPolynomial

variable {K : Type u} [CommRing K] [IsDomain K]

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

/-- A representative on a coordinate face can be chosen to vanish at its two
endpoints by adding a multiple of the relevant cubic difference power. -/
theorem fiberEdge_zero_vertices {t : K} (ht : IsUnit t) {d : ℕ} (hd : 0 < d)
    (m : ℕ) (i : Fin 3) {f : S} (hf : f.IsHomogeneous (d + 3 * m)) :
    ∃ e : S, e.IsHomogeneous (d + 3 * m) ∧ fiberErase i e = e ∧
      fiberVertex (i + 1) e = 0 ∧ fiberVertex (i + 1 + 1) e = 0 ∧
      e - fiberErase i f ∈ interpolationIdeal t X i ^ m := by
  let a := fiberVertex (i + 1) f
  let b := fiberVertex (i + 1 + 1) f
  obtain ⟨c, hc⟩ := (show (-t)^m ∣ b from (ht.neg.pow m).dvd)
  let P : S := C a * X (i + 1) ^ d + C c * X (i + 1 + 1) ^ d
  let e := fiberErase i f - D[t, i] ^ m * P
  have hP : P.IsHomogeneous d :=
    (isHomogeneous_C_mul_X_pow _ _ _).add (isHomogeneous_C_mul_X_pow _ _ _)
  refine ⟨e, (fiberErase_homogeneous i hf).sub ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_comm] using ((fiberDifference_homogeneous t i).pow m).mul hP
  · simp [e, P, fiberErase_idem, fiberErase_difference, fiberErase_X_ne (fiberNext_ne_own i),
      fiberErase_X_ne (fiberLast_ne_own i)]
  · simp [e, P, a, fiberVertex_erase (fiberNext_ne_own i), fiberVertex_difference_next,
      fiberLast_ne_next i, Nat.ne_of_gt hd]
  · simp [e, P, fiberVertex_erase (fiberLast_ne_own i), fiberVertex_difference_last,
      (fiberLast_ne_next i).symm, Nat.ne_of_gt hd,
      ← hc, b]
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

end GenericFiberSimultaneousEdges

section GenericFiberSimultaneousLift

open MvPolynomial

variable {K : Type u} [CommRing K] [IsDomain K]

local notation "S" => InterpolationPolynomialRing K
local notation "J[" t "," i "]" => interpolationIdeal t (X : Fin 3 → S) i

private theorem fiberDirectionCases : ∀ i j : Fin 3, j ≠ i → j = i + 1 ∨ j = i + 1 + 1 :=
  by decide

/-- A family of edge polynomials with zero endpoints is glued by summing it. -/
theorem fiberEdge_sum_restrict {N : ℕ} {e : Fin 3 → S}
    (hd : ∀ i, (e i).IsHomogeneous N) (he : ∀ i, fiberErase i (e i) = e i)
    (hnext : ∀ i, fiberVertex (i + 1) (e i) = 0)
    (hlast : ∀ i, fiberVertex (i + 1 + 1) (e i) = 0) (i : Fin 3) :
    fiberErase i (∑ j, e j) = e i := by
  rw [map_sum, Finset.sum_eq_single i, he]
  · intro j _ hji
    rcases fiberDirectionCases j i hji.symm with h | h
    · rw [h, ← he j, fiberErase_erase_homogeneous (fiberNext_ne_own j)
      (fiberLast_ne_own j).symm (fiberLast_ne_next j).symm (hd j), hlast, map_zero, zero_mul]
    · rw [h, ← he j, fiberErase_erase_homogeneous (fiberLast_ne_own j)
      (fiberNext_ne_own j).symm (fiberLast_ne_next j) (hd j), hnext, map_zero, zero_mul]
  · simp

/-- A homogeneous dividend with zero edge restriction is a distinguished
variable times a homogeneous quotient. -/
theorem fiberErase_zero_factor {i : Fin 3} {N : ℕ} {f : S}
    (hf : f.IsHomogeneous (N + 1)) (he : fiberErase i f = 0) :
    ∃ g : S, g.IsHomogeneous N ∧ f = X i * g := by
  obtain ⟨g, rfl⟩ := fiberErase_eq_zero_iff.mp he
  refine ⟨g, ?_, rfl⟩
  intro e hne
  have hcoeff : (X i * g).coeff (Finsupp.single i 1 + e) ≠ 0 := by
    rw [MvPolynomial.coeff_X_mul]
    exact hne
  have hdeg : (Finsupp.single i 1 + e).degree = N + 1 := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hf hcoeff
  rw [map_add, Finsupp.degree_single] at hdeg
  have h : e.degree = N := by omega
  simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using h

private theorem fiberDelta_cyclic (i : Fin 3) :
    (interpolationDelta : S) = X i * X (i + 1) * X (i + 1 + 1) :=
  prod_fin_three_cyclic _ i

/-- Given a polynomial whose edge restrictions satisfy the congruences for
the next order, a simultaneous lift at the preceding order corrects the
residuals while preserving all three edge restrictions. -/
theorem fiberExtendWithFixedEdges {t : K} (ht : IsUnit t) {d m : ℕ}
    (hlift : FiberQuotientsLift t m (d + 3 * m)) {F : S} {f : Fin 3 → S}
    (hF : F.IsHomogeneous (d + 3 * (m + 1)))
    (hf : ∀ i, (f i).IsHomogeneous (d + 3 * (m + 1)))
    (he : ∀ i, fiberErase i (f i - F) ∈ J[t,i] ^ (m + 1)) :
    ∃ G : S, G.IsHomogeneous (d + 3 * (m + 1)) ∧
      (∀ i, fiberQuotientMap t (m + 1) i G = fiberQuotientMap t (m + 1) i (f i)) ∧
      (∀ i, fiberErase i G = fiberErase i F) := by
  let N := d + 3 * m
  let v (i : Fin 3) := f i - F - fiberErase i (f i - F)
  have hdeg : d + 3 * (m + 1) = N + 2 + 1 := by dsimp [N]; omega
  have hv (i) : (v i).IsHomogeneous (N + 2 + 1) := by
    rw [← hdeg]
    exact ((hf i).sub hF).sub (fiberErase_homogeneous i ((hf i).sub hF))
  have hz (i) : fiberErase i (v i) = 0 := by
    dsimp only [v]
    rw [map_sub, fiberErase_idem, sub_self]
  choose r hr hr_eq using (fun i ↦ fiberErase_zero_factor (hv i) (hz i))
  have hdiv₁ (i : Fin 3) := fiber_divide_coordinate_surjective ht (fiberNext_ne_own i)
    (m := m) (by dsimp [N]; omega) (hr i)
  choose u hu hu_eq using hdiv₁
  have hdiv₂ (i : Fin 3) := fiber_divide_coordinate_surjective ht (fiberLast_ne_own i)
    (m := m) (by dsimp [N]; omega) (hu i)
  choose w hw hw_eq using hdiv₂
  obtain ⟨P, hP, hPeq⟩ := hlift w hw
  have hrem (i : Fin 3) : r i - X (i + 1) * (X (i + 1 + 1) * P) ∈ J[t,i] ^ m := by
    have hP' : w i - P ∈ J[t,i] ^ m := Ideal.Quotient.eq.mp (hPeq i).symm
    convert Ideal.add_mem _ (hu_eq i)
      (Ideal.mul_mem_left _ (X (i + 1)) (Ideal.add_mem _ (hw_eq i)
        (Ideal.mul_mem_left _ (X (i + 1 + 1)) hP'))) using 1
    ring
  refine ⟨F + interpolationDelta * P, hF.add ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · convert (interpolationDelta_homogeneous (A := K)).mul hP using 1
    omega
  · apply Ideal.Quotient.eq.mpr
    suffices hmem : f i - (F + interpolationDelta * P) ∈ J[t,i] ^ (m + 1) from
      Ideal.Quotient.eq.mp (Ideal.Quotient.eq.mpr hmem).symm
    have hX : (X i : S) ∈ J[t,i] := Ideal.subset_span (by simp)
    have hdecomp : f i - (F + interpolationDelta * P) =
        fiberErase i (f i - F) + X i * (r i - X (i + 1) * (X (i + 1 + 1) * P)) := by
      rw [fiberDelta_cyclic i]
      have h := hr_eq i
      dsimp only [v] at h
      linear_combination h
    rw [hdecomp]
    apply Ideal.add_mem _ (he i)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hX (hrem i)
  · rw [map_add, map_mul, fiberDelta_cyclic i, map_mul, map_mul, fiberErase_X_same,
      zero_mul, zero_mul, zero_mul, add_zero]

/-- The simultaneous quotient map (9) is surjective in every degree
`d + 3m` with positive `d). -/
theorem fiberQuotientsLift {t : K} (ht : IsUnit t) {d : ℕ} (hd : 0 < d)
    (m : ℕ) : FiberQuotientsLift t m (d + 3 * m) := by
  induction m with
  | zero =>
    intro f hf
    refine ⟨0, isHomogeneous_zero (Fin 3) K _, fun i ↦ ?_⟩
    apply Ideal.Quotient.eq.mpr
    simp
  | succ m ih =>
    intro f hf
    choose e hde he hn hl hem using (fun i ↦ fiberEdge_zero_vertices ht hd (m + 1) i (hf i))
    let F : S := ∑ j, e j
    have hF : F.IsHomogeneous (d + 3 * (m + 1)) :=
      (homogeneousSubmodule (Fin 3) K _).sum_mem (fun j _ ↦ hde j)
    have hmem (i) : fiberErase i (f i - F) ∈ J[t,i] ^ (m + 1) := by
      rw [map_sub, fiberEdge_sum_restrict hde he hn hl]
      exact Submodule.neg_mem _ (hem i) |> fun hh ↦ by simpa only [neg_sub] using hh
    obtain ⟨G, hG, hGeq, _⟩ := fiberExtendWithFixedEdges ht ih hF hf hmem
    exact ⟨G, hG, hGeq⟩

local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i

/-- Surjectivity of the restriction map of Lemma 3, expressed by prescribing
the compatible products of the edge polynomials by the cubic difference powers. -/
theorem fiberRestrictionsSurjective {t : K} (ht : IsUnit t) {d m : ℕ}
    (hd : 0 < d) {e : Fin 3 → S} (hhom : ∀ i, (e i).IsHomogeneous d)
    (hface : ∀ i, fiberErase i (e i) = e i)
    (hcompat : ∀ i j, fiberErase i (D[t,j] ^ m * e j) = fiberErase j (D[t,i] ^ m * e i)) :
    ∃ F ∈ genericFiberPiece t d m, ∀ i, fiberErase i F = D[t,i] ^ m * e i := by
  let b (i : Fin 3) := D[t,i] ^ m * e i
  have hB (i : Fin 3) : (b i).IsHomogeneous (d + 3 * m) := by
    simpa only [Nat.add_comm] using ((fiberDifference_homogeneous t i).pow m).mul (hhom i)
  have hBface (i : Fin 3) : fiberErase i (b i) = b i := by
    simp [b, fiberErase_difference, hface]
  obtain ⟨F, hF, hFe⟩ := fiberGlueCompatibleEdges (by omega) hB hBface hcompat
  cases m with
  | zero =>
    exact ⟨F, mem_genericFiberPiece.mpr ⟨hF, fun i ↦ by simp⟩, hFe⟩
  | succ m =>
    have hJ (i : Fin 3) : b i ∈ J[t,i] ^ (m + 1) := by
      apply Ideal.mul_mem_right
      exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _
    have he (i : Fin 3) : fiberErase i ((0 : S) - F) ∈ J[t,i] ^ (m + 1) := by
      rw [zero_sub, map_neg, hFe i]
      exact Submodule.neg_mem _ (hJ i)
    obtain ⟨G, hG, hGq, hGe⟩ := fiberExtendWithFixedEdges (f := fun _ ↦ 0)
      ht (fiberQuotientsLift ht hd m) hF (fun _ ↦ isHomogeneous_zero (Fin 3) K _) he
    refine ⟨G, mem_genericFiberPiece.mpr ⟨hG, fun i ↦ ?_⟩, fun i ↦ (hGe i).trans (hFe i)⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((hGq i).trans (map_zero _))

/-- Surjectivity of `ρ_m` for the weighted vertex equality (8). -/
theorem fiberRestrictionsSurjective_of_vertices {t : K} (ht : IsUnit t) {d m : ℕ}
    (hd : 0 < d) {e : Fin 3 → S} (hhom : ∀ i, (e i).IsHomogeneous d)
    (hface : ∀ i, fiberErase i (e i) = e i)
    (hcompat : ∀ i, fiberVertex (i + 1 + 1) (e (i + 1)) =
      (-t) ^ m * fiberVertex (i + 1 + 1) (e i)) :
    ∃ F ∈ genericFiberPiece t d m, ∀ i, fiberErase i F = D[t,i] ^ m * e i :=
  fiberRestrictionsSurjective ht hd hhom hface (fiberWeightedEdges_compatible t hhom hface hcompat)

end GenericFiberSimultaneousLift

section GenericFiberRestrictionKernel

variable {K : Type u} [CommRing K] [IsDomain K]

local notation "S" => InterpolationPolynomialRing K
local notation "J[" t "," i "]" => interpolationIdeal t (MvPolynomial.X : Fin 3 → S) i
local notation "D[" t "," i "]" => interpolationDifference t (MvPolynomial.X : Fin 3 → S) i

/-- An element of `J_i^m` restricts to an element of `(D_i^m)` on edge `i`. -/
theorem fiber_restriction_dvd {t : K} {m : ℕ} {i : Fin 3} {f : S}
    (hf : f ∈ J[t,i]^m) : D[t,i]^m ∣ fiberErase i f := by
  cases m with
  | zero => simp
  | succ m =>
    rw [interpolationIdeal, fiber_pair_power_succ, Submodule.mem_sup] at hf
    obtain ⟨a, ha, b, hb, heq⟩ := hf
    obtain ⟨A, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨B, _, rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
    refine ⟨fiberErase i A, ?_⟩
    rw [← heq, map_add, map_mul, map_pow, fiberErase_difference, map_mul,
      fiberErase_X_same, zero_mul, add_zero]

/-- A normalized edge restriction has degree `d` and is fixed by its edge projection. -/
theorem fiber_restriction_exists_normalized {t : K} {d m : ℕ} {f : S}
    (hf : f ∈ genericFiberPiece t d m) (i : Fin 3) :
    ∃ h : S, h.IsHomogeneous d ∧ fiberErase i h = h ∧ fiberErase i f = D[t,i]^m * h := by
  rw [mem_genericFiberPiece] at hf
  obtain ⟨h, heq⟩ := fiber_restriction_dvd (hf.2 i)
  let g := MvPolynomial.homogeneousComponent d h
  have hh := congrArg (MvPolynomial.homogeneousComponent (d+3*m)) heq
  rw [MvPolynomial.homogeneousComponent_eq_self (fiberErase_homogeneous i hf.1),
    Nat.add_comm d, fiber_homogeneousComponent_mul ((fiberDifference_homogeneous t i).pow m)] at hh
  refine ⟨fiberErase i g, fiberErase_homogeneous i (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
    fiberErase_idem i g, ?_⟩
  have he := congrArg (fiberErase i) hh
  simpa only [fiberErase_idem, map_mul, map_pow, fiberErase_difference] using he

/-- Vanishing on all three coordinate planes forces divisibility by `Δ`. -/
theorem fiber_delta_dvd_of_erase_zero {f : S} (hf : ∀ i, fiberErase i f = 0) :
    (interpolationDelta : S) ∣ f := by
  let x : Fin 3 → S := MvPolynomial.X
  have hd (i : Fin 3) : x i ∣ f := fiberErase_eq_zero_iff.mp (hf i)
  obtain ⟨a, ha⟩ := hd 0
  have h1 : x 1 ∣ a := by
    have hp : Prime (x 1) := MvPolynomial.prime_X
    have hh : x 1 ∣ x 0 * a := ha ▸ hd 1
    exact (hp.dvd_mul.mp hh).resolve_left (by simp [x])
  obtain ⟨b, hb⟩ := h1
  have h2 : x 2 ∣ b := by
    have hp : Prime (x 2) := MvPolynomial.prime_X
    have hh : x 2 ∣ x 0 * (x 1 * b) := by rw [← hb, ← ha]; exact hd 2
    have hh' := (hp.dvd_mul.mp hh).resolve_left (by simp [x])
    exact (hp.dvd_mul.mp hh').resolve_left (by simp [x])
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, ?_⟩
  rw [ha, hb, hc, interpolationDelta, Fin.prod_univ_three]
  simp only [x, mul_assoc]

/-- The kernel formula of §5. Each of the three cubics survives setting
its own or either of the other two coordinates to zero when `t ≠ 0`. -/
theorem fiber_restrictions_kernel {t : K} (ht : IsUnit t) {d m : ℕ} {f : S}
    (hf : f ∈ genericFiberPiece t d (m+1)) (hres : ∀ i, fiberErase i f = 0) :
    ∃ r : S, r ∈ genericFiberPiece t d m ∧ f = interpolationDelta * r := by
  obtain ⟨r, hr⟩ := fiber_delta_dvd_of_erase_zero hres
  rw [mem_genericFiberPiece] at hf
  let r' := MvPolynomial.homogeneousComponent (d+3*m) r
  have hidx : d+3*(m+1) = 3+(d+3*m) := by omega
  have hform : f = interpolationDelta * r' := by
    have h := congrArg (MvPolynomial.homogeneousComponent (d+3*(m+1))) hr
    rw [MvPolynomial.homogeneousComponent_eq_self hf.1, hidx,
      fiber_homogeneousComponent_mul interpolationDelta_homogeneous] at h
    exact h
  refine ⟨r', mem_genericFiberPiece.mpr ⟨MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩,
    hform⟩
  intro i
  have hi := hf.2 i
  rw [hform, interpolationDelta, prod_fin_three_cyclic _ i] at hi
  simp only [mul_assoc] at hi
  exact fiber_last_cancel (fiber_next_cancel ht (fiber_divide_own hi))

/-- A multiple of `Δ` by an element of `V(d,m)` lies in `V(d,m+1)` and
vanishes on each edge. Together with `fiber_restrictions_kernel` this gives
both inclusions in the kernel formula of §5. -/
theorem fiber_restrictions_kernel_iff {t : K} (ht : IsUnit t) {d m : ℕ} {f : S} :
    (f ∈ genericFiberPiece t d (m+1) ∧ ∀ i, fiberErase i f = 0) ↔
      ∃ r : S, r ∈ genericFiberPiece t d m ∧ f = interpolationDelta * r := by
  constructor
  · exact fun ⟨hf, hres⟩ ↦ fiber_restrictions_kernel ht hf hres
  · rintro ⟨r, hr, rfl⟩
    constructor
    · have hm := genericFiberPiece_mul (genericFiberPiece_delta_pow t 1) hr
      simpa only [pow_one, zero_add, Nat.add_comm 1] using hm
    · intro i
      rw [interpolationDelta, prod_fin_three_cyclic _ i]
      simp only [map_mul, fiberErase_X_same, zero_mul]

end GenericFiberRestrictionKernel

end FRegularity.TightPlus
