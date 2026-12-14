import FRegularity.Construction.FRegPaperFreeBasis
import FRegularity.Koszul.FRegPaperIdealDual
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped BigOperators
namespace FRegularity.PaperCanonicalIdeal
noncomputable section
open FRegularity.PaperFreeBasis
universe u
variable {Q B : Type u} [CommRing Q] [CommRing B] [Algebra Q B]
variable (a b c : B)

def smallIdeal : Ideal B := Ideal.span (Set.range (![a,b,c] : Fin 3 → B))
def idealVals : Fin 7 → B := ![a*b*c,b*c,c*a,a*b,c,a,b]
def idealSpan : Submodule Q B := Submodule.span Q (Set.range (idealVals a b c))

theorem idealVals_mem_span (i : Fin 7) : idealVals a b c i ∈ idealSpan (Q := Q) a b c :=
  Submodule.subset_span (Set.mem_range_self i)

theorem small_a_mem : a ∈ smallIdeal a b c := Ideal.subset_span ⟨0,rfl⟩
theorem small_b_mem : b ∈ smallIdeal a b c := Ideal.subset_span ⟨1,rfl⟩
theorem small_c_mem : c ∈ smallIdeal a b c := Ideal.subset_span ⟨2,rfl⟩

theorem idealVals_mem_smallIdeal (i : Fin 7) : idealVals a b c i ∈ smallIdeal a b c := by
  fin_cases i
  · exact Ideal.mul_mem_left _ (a*b) (small_c_mem a b c)
  · exact Ideal.mul_mem_left _ b (small_c_mem a b c)
  · exact Ideal.mul_mem_left _ c (small_a_mem a b c)
  · exact Ideal.mul_mem_left _ a (small_b_mem a b c)
  · exact small_c_mem a b c
  · exact small_a_mem a b c
  · exact small_b_mem a b c

def idealVec (i : Fin 7) : smallIdeal a b c :=
  ⟨idealVals a b c i,idealVals_mem_smallIdeal a b c i⟩

variable (u₁ v w x y z : Q)
variable (ha : a^2 = u₁ • c + v • b) (hb : b^2 = w • a + x • c)
  (hc : c^2 = y • b + z • a)

include ha hb hc in
theorem positive_powers_mem_span (i j k : ℕ) (h : 0 < i+j+k) :
    a^i*b^j*c^k ∈ idealSpan (Q := Q) a b c := by
  let H := idealSpan (Q := Q) a b c
  have Ha : a ∈ H := idealVals_mem_span a b c 5
  have Hb : b ∈ H := idealVals_mem_span a b c 6
  have Hc : c ∈ H := idealVals_mem_span a b c 4
  have Hab : a*b ∈ H := idealVals_mem_span a b c 3
  have Hbc : b*c ∈ H := idealVals_mem_span a b c 1
  have Hac : a*c ∈ H := by rw [mul_comm]; exact idealVals_mem_span a b c 2
  have Habc : a*b*c ∈ H := idealVals_mem_span a b c 0
  have aux (n : ℕ) : ∀ i j k : ℕ, i+j+k=n → 0<n → a^i*b^j*c^k ∈ H := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j k hn hp
      by_cases hi : 2 ≤ i
      · have i' : i = (i-2)+2 := by omega
        have eq : a^i*b^j*c^k = u₁ • (a^(i-2)*b^j*c^(k+1)) +
            v • (a^(i-2)*b^(j+1)*c^k) := by
          conv_lhs => rw [i',pow_add,ha]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega)))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega)))
      by_cases hj : 2 ≤ j
      · have j' : j = (j-2)+2 := by omega
        have eq : a^i*b^j*c^k = w • (a^(i+1)*b^(j-2)*c^k) +
            x • (a^i*b^(j-2)*c^(k+1)) := by
          conv_lhs => rw [j',pow_add,hb]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega)))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega)))
      by_cases hk : 2 ≤ k
      · have k' : k = (k-2)+2 := by omega
        have eq : a^i*b^j*c^k = y • (a^i*b^(j+1)*c^(k-2)) +
            z • (a^(i+1)*b^j*c^(k-2)) := by
          conv_lhs => rw [k',pow_add,hc]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega)))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega)))
      have hi' : i=0 ∨ i=1 := by omega
      have hj' : j=0 ∨ j=1 := by omega
      have hk' : k=0 ∨ k=1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
      · omega
      all_goals simp only [pow_zero,pow_one,one_mul,mul_one]
      exacts [Hc,Hb,Hbc,Ha,Hac,Hab,Habc]
  exact aux _ i j k rfl h

variable (e : Module.Basis (Fin 7) Q B)
variable (he : ∀ i, e i = basisVals a b c i)

include ha hb hc in
theorem basis_mul_small_mem_span (g : Fin 3) (i : Fin 7) :
    basisVals a b c i * (![a,b,c] : Fin 3 → B) g ∈ idealSpan (Q := Q) a b c := by
  fin_cases g <;> fin_cases i
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 0 0 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 2 0 0 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 1 0 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 0 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 2 1 0 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 1 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 2 0 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 0 1 0 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 1 0 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 0 2 0 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 0 1 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 2 0 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 0 2 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 1 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 0 0 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 0 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 0 1 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 0 0 2 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 1 1 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 0 1 2 (by decide))
  · simpa [basisVals,pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (positive_powers_mem_span a b c u₁ v w x y z ha hb hc 1 0 2 (by decide))

include ha hb hc he in
theorem smallIdeal_le_idealSpan :
    (smallIdeal a b c).restrictScalars Q ≤ idealSpan (Q := Q) a b c := by
  let H := idealSpan (Q := Q) a b c
  let J : Ideal B := {
    carrier := {z : B | ∀ w : B, w*z ∈ H}
    zero_mem' := fun w ↦ by simp
    add_mem' := by
      intro u v hu hv w
      rw [mul_add]
      exact H.add_mem (hu w) (hv w)
    smul_mem' := by
      intro r z hz w
      change w * (r*z) ∈ H
      rw [← mul_assoc]
      exact hz (w*r) }
  have hJ : smallIdeal a b c ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨g,rfl⟩
    intro b'
    have hrepr := e.sum_repr b'
    nth_rw 1 [← hrepr]
    rw [Finset.sum_mul]
    apply H.sum_mem
    intro i _
    rw [smul_mul_assoc,he]
    exact H.smul_mem _ (basis_mul_small_mem_span a b c u₁ v w x y z ha hb hc g i)
  intro p hp
  have h : p ∈ J := hJ hp
  change ∀ w : B, w*p ∈ H at h
  simpa only [one_mul] using h 1

include ha hb hc he in
theorem idealVec_span :
    Submodule.span Q (Set.range (idealVec a b c)) = ⊤ := by
  let f : (smallIdeal a b c) →ₗ[Q] B := ((smallIdeal a b c).restrictScalars Q).subtype
  have hmap : (Submodule.span Q (Set.range (idealVec a b c))).map f = idealSpan (Q := Q) a b c := by
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  apply top_unique
  intro j' _
  have hx : f j' ∈ idealSpan (Q := Q) a b c :=
    smallIdeal_le_idealSpan a b c u₁ v w x y z ha hb hc e he j'.property
  rw [← hmap] at hx
  obtain ⟨y',hy',hxy⟩ := hx
  have hEq : y' = j' := Subtype.ext hxy
  exact hEq ▸ hy'

def idealReindex : Fin 7 → Fin 7 := ![0,5,6,4,3,1,2]

theorem idealReindex_injective : Function.Injective idealReindex := by decide

theorem idealVals_eq_basisVals_at_ne_zero (i : Fin 7) (hi : i ≠ 0) :
    idealVals a b c i = basisVals a b c (idealReindex i) := by
  fin_cases i <;> simp_all [idealVals,basisVals,idealReindex]

include he in
theorem idealVec_linearIndependent [IsDomain Q]
    (hd : e.coord 0 (a*b*c) ≠ 0) : LinearIndependent Q (idealVec a b c) := by
  classical
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let g : smallIdeal a b c →ₗ[Q] B := ((smallIdeal a b c).restrictScalars Q).subtype
  have hsum := congrArg g hf
  simp only [Fintype.linearCombination_apply,map_sum,map_smul,map_zero] at hsum
  change ∑ i, f i • idealVals a b c i = 0 at hsum
  have hz0 : f 0 = 0 := by
    have h := congrArg (e.coord 0) hsum
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at h
    rw [Finset.sum_eq_single (0 : Fin 7)] at h
    · exact (mul_eq_zero.mp h).resolve_right hd
    · intro i hi hni
      have hρ : idealReindex i ≠ 0 := by
        intro hz'
        apply hni
        apply idealReindex_injective
        exact hz'
      rw [idealVals_eq_basisVals_at_ne_zero a b c i hni,← he,Module.Basis.coord_apply,
        Module.Basis.repr_self,Finsupp.single_eq_of_ne hρ.symm,mul_zero]
    · simp
  have ht : ∑ i, f i • e (idealReindex i) = 0 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0
    · subst i
      simp [hz0]
    · rw [idealVals_eq_basisVals_at_ne_zero a b c i hi,he]
  apply (linearIndependent_iff_injective_fintypeLinearCombination.mp
    (e.linearIndependent.comp idealReindex idealReindex_injective))
  rw [map_zero,Fintype.linearCombination_apply]
  exact ht

include ha hb hc he in
def idealBasisAux [IsDomain Q] (hd : e.coord 0 (a*b*c) ≠ 0) :
    Module.Basis (Fin 7) Q (smallIdeal a b c) :=
  Module.Basis.mk (idealVec_linearIndependent a b c e he hd)
    (by rw [idealVec_span a b c u₁ v w x y z ha hb hc e he])

include ha hb hc he in
theorem idealBasisAux_apply [IsDomain Q] (hd : e.coord 0 (a*b*c) ≠ 0) (i : Fin 7) :
    idealBasisAux a b c u₁ v w x y z ha hb hc e he hd i = idealVec a b c i := by
  rw [idealBasisAux,Module.Basis.mk_apply]

#print axioms idealVec_linearIndependent
#print axioms idealBasisAux

#print axioms idealVec_span

#print axioms positive_powers_mem_span
end
end FRegularity.PaperCanonicalIdeal
