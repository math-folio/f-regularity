import FRegularity.Koszul.FRegPaperCanonicalBasis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false
open scoped BigOperators

namespace FRegularity.PaperCanonicalIdeal
noncomputable section
universe u
variable {Q B : Type u} [CommRing Q] [CommRing B] [Algebra Q B]
variable {J : Ideal B}

def idealProduct (j : J) (b : B) : J := ⟨j.val * b, Ideal.mul_mem_right _ _ j.property⟩

def productPairing (lam : J →ₗ[Q] Q) : J →ₗ[Q] Module.Dual Q B where
  toFun j := {
    toFun := fun b ↦ lam (idealProduct j b)
    map_add' := by
      intro x y
      rw [← map_add]
      congr 1
      apply Subtype.ext
      exact mul_add _ _ _
    map_smul' := by
      intro r x
      simp only [RingHom.id_apply]
      rw [← map_smul]
      congr 1
      apply Subtype.ext
      exact mul_smul_comm _ _ _
  }
  map_add' := by
    intro x y
    ext b
    change lam (idealProduct (x+y) b) = lam (idealProduct x b) + lam (idealProduct y b)
    rw [← map_add]
    congr 1
    apply Subtype.ext
    exact add_mul _ _ _
  map_smul' := by
    intro r x
    ext b
    change lam (idealProduct (r • x) b) = r • lam (idealProduct x b)
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    exact smul_mul_assoc _ _ _

@[simp]
theorem productPairing_apply (lam : J →ₗ[Q] Q) (j : J) (b : B) :
    productPairing lam j b = lam (idealProduct j b) := rfl

def idDualOfUnitTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : Module.Basis ι Q B) (V : Module.Basis ι Q J) (lam : J →ₗ[Q] Q)
    (hdiag : ∀ i, lam (idealProduct (V i) (E i)) = 1)
    (hoff : ∀ i j, i < j → lam (idealProduct (V j) (E i)) = 0) : PaperDual.IdealDual Q B J := by
  classical
  let F : J ≃ₗ[Q] Module.Dual Q B := V.repr.trans E.dualBasis.repr.symm
  let L := productPairing lam
  let L₀ := F.symm.toLinearMap.comp L
  let M := LinearMap.toMatrix V V L₀
  have hM (i j : ι) : M i j = lam (idealProduct (V j) (E i)) := by
    rw [show M = LinearMap.toMatrix V V L₀ from rfl,LinearMap.toMatrix_apply]
    dsimp only [L₀,LinearMap.comp_apply,LinearEquiv.coe_coe,F,LinearEquiv.trans_symm,
      LinearEquiv.symm_symm,LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply,Module.Basis.dualBasis_repr]
    rfl
  have htri : M.IsLowerTriangular := by
    intro i j hij
    exact (hM i j).trans (hoff i j hij)
  have hdet : IsUnit M.det := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    simp only [hM,hdiag,Finset.prod_const_one,isUnit_one]
  let D : J ≃ₗ[Q] Module.Dual Q B := (Matrix.toLinearEquiv V M hdet).trans F
  have hD (x : J) : D x = L x := by
    change F ((Matrix.toLin V V M) x) = L x
    rw [show M = LinearMap.toMatrix V V L₀ from rfl,Matrix.toLin_toMatrix]
    change F (F.symm (L x)) = L x
    exact F.apply_symm_apply _
  refine ⟨D.symm,?_⟩
  intro b ψ
  have he : D (idealProduct (D.symm ψ) b) = ψ.comp (LinearMap.mulLeft Q b) := by
    ext x
    have hh := D.apply_symm_apply ψ
    rw [hD] at hh
    rw [hD]
    have hmul : idealProduct (idealProduct (D.symm ψ) b) x =
        idealProduct (D.symm ψ) (b*x) := by
      apply Subtype.ext
      exact mul_assoc _ _ _
    calc
      L (idealProduct (D.symm ψ) b) x = L (D.symm ψ) (b*x) := congrArg lam hmul
      _ = (ψ.comp (LinearMap.mulLeft Q b)) x := DFunLike.congr_fun hh (b*x)
  rw [← he,LinearEquiv.symm_apply_apply]
  exact mul_comm _ _

section SmallOnly
variable (a b c : B)
def smallOnlySpan : Submodule Q B :=
  Submodule.span Q (Set.range (fun i : Fin 6 ↦ idealVals a b c i.succ))

theorem smallOnlyVal_mem_span (i : Fin 6) :
    idealVals a b c i.succ ∈ smallOnlySpan (Q := Q) a b c := Submodule.subset_span (Set.mem_range_self i)

variable (u₁ v w x y z : Q)
variable (ha : a^2 = u₁ • c + v • b) (hb : b^2 = w • a + x • c)
  (hc : c^2 = y • b + z • a)

include ha hb hc in
theorem powers_mem_smallOnly (i j k : ℕ) (h : 0 < i+j+k)
    (hn : i+j+k ≤ 3) (hnot : ¬ (i=1 ∧ j=1 ∧ k=1)) :
    a^i*b^j*c^k ∈ smallOnlySpan (Q := Q) a b c := by
  let H := smallOnlySpan (Q := Q) a b c
  have Ha : a ∈ H := smallOnlyVal_mem_span a b c 4
  have Hb : b ∈ H := smallOnlyVal_mem_span a b c 5
  have Hc : c ∈ H := smallOnlyVal_mem_span a b c 3
  have Hab : a*b ∈ H := smallOnlyVal_mem_span a b c 2
  have Hbc : b*c ∈ H := smallOnlyVal_mem_span a b c 0
  have Hac : a*c ∈ H := by rw [mul_comm]; exact smallOnlyVal_mem_span a b c 1
  have aux (n : ℕ) : ∀ i j k : ℕ, i+j+k=n → 0<n → n≤3 → ¬ (i=1 ∧ j=1 ∧ k=1) → a^i*b^j*c^k ∈ H := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j k hh hp hmax hmix
      by_cases hi : 2 ≤ i
      · have i' : i = (i-2)+2 := by omega
        have eq : a^i*b^j*c^k = u₁ • (a^(i-2)*b^j*c^(k+1)) +
            v • (a^(i-2)*b^(j+1)*c^k) := by
          conv_lhs => rw [i',pow_add,ha]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega) (by omega) (by omega)))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega) (by omega) (by omega)))
      by_cases hj : 2 ≤ j
      · have j' : j = (j-2)+2 := by omega
        have eq : a^i*b^j*c^k = w • (a^(i+1)*b^(j-2)*c^k) +
            x • (a^i*b^(j-2)*c^(k+1)) := by
          conv_lhs => rw [j',pow_add,hb]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega) (by omega) (by omega)))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega) (by omega) (by omega)))
      by_cases hk : 2 ≤ k
      · have k' : k = (k-2)+2 := by omega
        have eq : a^i*b^j*c^k = y • (a^i*b^(j+1)*c^(k-2)) +
            z • (a^(i+1)*b^j*c^(k-2)) := by
          conv_lhs => rw [k',pow_add,hc]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega) (by omega) (by omega)))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl (by omega) (by omega) (by omega)))
      have hi' : i=0 ∨ i=1 := by omega
      have hj' : j=0 ∨ j=1 := by omega
      have hk' : k=0 ∨ k=1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
      · omega
      all_goals simp only [pow_zero,pow_one,one_mul,mul_one]
      · exact Hc
      · exact Hb
      · exact Hbc
      · exact Ha
      · exact Hac
      · exact Hab
      · exact (hmix ⟨rfl,rfl,rfl⟩).elim
  exact aux _ i j k rfl h hn hnot

theorem idealCoeff0_eq_zero_of_smallOnly
    (V : Module.Basis (Fin 7) Q (smallIdeal a b c))
    (hV : ∀ i, V i = idealVec a b c i)
    (j : smallIdeal a b c) (hj : j.val ∈ smallOnlySpan (Q := Q) a b c) :
    V.coord 0 j = 0 := by
  let f : smallIdeal a b c →ₗ[Q] B := ((smallIdeal a b c).restrictScalars Q).subtype
  let H := Submodule.span Q (Set.range (fun i : Fin 6 ↦ idealVec a b c i.succ))
  have hm : H.map f = smallOnlySpan (Q := Q) a b c := by
    rw [show H = Submodule.span Q _ from rfl,Submodule.map_span,← Set.range_comp]
    rfl
  rw [← hm] at hj
  obtain ⟨w',hw',he⟩ := hj
  have hEq : w' = j := Subtype.ext he
  have hk : H ≤ LinearMap.ker (V.coord 0) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change V.coord 0 (idealVec a b c i.succ) = 0
    rw [← hV,Module.Basis.coord_apply,Module.Basis.repr_self]
    simp
  exact (LinearMap.mem_ker.mp (hk (hEq ▸ hw')))

#print axioms powers_mem_smallOnly
#print axioms idealCoeff0_eq_zero_of_smallOnly
end SmallOnly

section SpecificPair
open FRegularity.PaperFreeBasis
variable (a b c : B)
variable (E : Module.Basis (Fin 7) Q B) (V : Module.Basis (Fin 7) Q (smallIdeal a b c))
variable (hE : ∀ i, E i = basisVals a b c i) (hV : ∀ i, V i = idealVec a b c i)

include hE hV in
theorem ideal_pair_diag (i : Fin 7) :
    V.coord 0 (idealProduct (V i) (E i)) = 1 := by
  have heq : idealProduct (V i) (E i) = V 0 := by
    apply Subtype.ext
    fin_cases i <;> simp [hE,hV,idealProduct,idealVec,idealVals,basisVals,mul_assoc,mul_left_comm,mul_comm]
  rw [heq,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]

variable (u₁ v w x y z : Q)
variable (ha : a^2 = u₁ • c + v • b) (hb : b^2 = w • a + x • c)
  (hc : c^2 = y • b + z • a)


def bExponents : Fin 7 → Fin 3 → ℕ :=
  ![![0,0,0],![1,0,0],![0,1,0],![0,0,1],![1,1,0],![0,1,1],![1,0,1]]

def jExponents : Fin 7 → Fin 3 → ℕ :=
  ![![1,1,1],![0,1,1],![1,0,1],![1,1,0],![0,0,1],![1,0,0],![0,1,0]]

def powWord (a b c : B) (f : Fin 3 → ℕ) : B := a^(f 0)*b^(f 1)*c^(f 2)

def prodExponents (i j : Fin 7) (k : Fin 3) : ℕ := jExponents j k + bExponents i k

theorem basisVals_as_pow (i : Fin 7) : basisVals a b c i = powWord a b c (bExponents i) := by
  fin_cases i <;> simp [basisVals,powWord,bExponents,mul_comm]

theorem idealVals_as_pow (i : Fin 7) : idealVals a b c i = powWord a b c (jExponents i) := by
  fin_cases i <;> simp [idealVals,powWord,jExponents,mul_comm]

theorem powWord_mul (f g : Fin 3 → ℕ) :
    powWord a b c f * powWord a b c g = powWord a b c (fun k ↦ f k + g k) := by
  simp only [powWord,pow_add]
  ring

theorem offExponentFacts : ∀ i j : Fin 7, i < j →
    let v := prodExponents i j
    0 < v 0 + v 1 + v 2 ∧ v 0 + v 1 + v 2 ≤ 3 ∧ ¬ (v 0=1 ∧ v 1=1 ∧ v 2=1) := by decide

include hE hV ha hb hc in
theorem ideal_pair_off (i j : Fin 7) (hij : i < j) :
    V.coord 0 (idealProduct (V j) (E i)) = 0 := by
  apply idealCoeff0_eq_zero_of_smallOnly a b c V hV
  simp only [hE,hV]
  change idealVals a b c j * basisVals a b c i ∈ smallOnlySpan (Q := Q) a b c
  rw [idealVals_as_pow,basisVals_as_pow,powWord_mul]
  have h := offExponentFacts i j hij
  exact powers_mem_smallOnly a b c u₁ v w x y z ha hb hc _ _ _ h.1 h.2.1 h.2.2

include hE hV ha hb hc in
def canonicalIdealDual_of_basis :
    PaperDual.IdealDual Q B (smallIdeal a b c) :=
  idDualOfUnitTriangular E V (V.coord 0)
    (ideal_pair_diag a b c E V hE hV)
    (ideal_pair_off a b c E V hE hV u₁ v w x y z ha hb hc)

#print axioms canonicalIdealDual_of_basis
end SpecificPair

#print axioms idDualOfUnitTriangular
end
end FRegularity.PaperCanonicalIdeal
