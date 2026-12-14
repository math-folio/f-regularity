module

public import FRegularity.GenericFiber.FGenericFiberLifting
public import FRegularity.GenericFiber.FGenericFiberQuotientStable
public import FRegularity.GenericFiber.FGenericFiberSimultaneousEdges

/-!
# Simultaneous lifting in the three cyclic quotients over the generic fiber
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open MvPolynomial

variable {K : Type u} [Field K]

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
theorem fiberExtendWithFixedEdges {t : K} (ht : t ≠ 0) {d m : ℕ}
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
theorem fiberQuotientsLift {t : K} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d)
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
theorem fiberRestrictionsSurjective {t : K} (ht : t ≠ 0) {d m : ℕ}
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
theorem fiberRestrictionsSurjective_of_vertices {t : K} (ht : t ≠ 0) {d m : ℕ}
    (hd : 0 < d) {e : Fin 3 → S} (hhom : ∀ i, (e i).IsHomogeneous d)
    (hface : ∀ i, fiberErase i (e i) = e i)
    (hcompat : ∀ i, fiberVertex (i + 1 + 1) (e (i + 1)) =
      (-t) ^ m * fiberVertex (i + 1 + 1) (e i)) :
    ∃ F ∈ genericFiberPiece t d m, ∀ i, fiberErase i F = D[t,i] ^ m * e i :=
  fiberRestrictionsSurjective ht hd hhom hface (fiberWeightedEdges_compatible t hhom hface hcompat)

end FRegularity
