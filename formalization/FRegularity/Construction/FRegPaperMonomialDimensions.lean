module

public import FRegularity.GenericFiber.FGenericFiberCoordinates
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Exact dimensions of the homogeneous monomial spaces

Counting uses the actual finite antidiagonal of exponent vectors, and an
explicit linear coefficient equivalence. Faces are the same construction
with the vanished variable removed from the allowed support.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperGeneric

open MvPolynomial

variable (K : Type*) [Field K]

local notation "S" => InterpolationPolynomialRing K

private theorem coeff_add_eq (a : Fin 3 →₀ ℕ) (f g : S) :
    (f+g).coeff a = f.coeff a + g.coeff a :=
  map_add (MvPolynomial.coeffAddMonoidHom a) f g

/-- The polynomials homogeneous of degree d and supported on variables in s. -/
@[expose] noncomputable def monomialSpace (s : Finset (Fin 3)) (d : ℕ) : Submodule K S where
  carrier := {f | ∀ a, a ∉ s.finsuppAntidiag d → f.coeff a = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hf hg a ha ↦ by rw [coeff_add_eq, hf a ha, hg a ha, add_zero]
  smul_mem' := fun c _ hf a ha ↦ by rw [coeff_smul, hf a ha, smul_zero]

private theorem coeff_basisSum {s : Finset (Fin 3)} {d : ℕ}
    (c : s.finsuppAntidiag d → K) (a : Fin 3 →₀ ℕ) :
    (∑ b : s.finsuppAntidiag d, monomial b.val (c b)).coeff a =
      if h : a ∈ s.finsuppAntidiag d then c ⟨a,h⟩ else 0 := by
  classical
  rw [coeff_sum]
  split
  · rename_i ha
    rw [Finset.sum_eq_single ⟨a,ha⟩]
    · simp
    · intro b _ hb
      have hne : b.val ≠ a := fun h ↦ hb (Subtype.ext h)
      simp [coeff_monomial, hne]
    · simp
  · rename_i ha
    apply Finset.sum_eq_zero
    intro b _
    have hne : b.val ≠ a := fun h ↦ ha (h ▸ b.property)
    simp [coeff_monomial, hne]

/-- The actual coefficient parametrization, with no dimension assumption. -/
noncomputable def monomialCoeffEquiv (s : Finset (Fin 3)) (d : ℕ) :
    monomialSpace K s d ≃ₗ[K] (s.finsuppAntidiag d → K) where
  toFun f a := (f.val : S).coeff a.val
  invFun c := ⟨∑ b : s.finsuppAntidiag d, monomial b.val (c b),
    fun a ha ↦ by rw [coeff_basisSum K, dite_eq_right ha]⟩
  left_inv f := by
    apply Subtype.ext
    ext a
    change (∑ b : s.finsuppAntidiag d, monomial b.val ((f.val : S).coeff b.val)).coeff a =
      (f.val : S).coeff a
    rw [coeff_basisSum K]
    split
    · rfl
    · next h => exact (f.property a h).symm
  right_inv c := by
    funext a
    change (∑ b : s.finsuppAntidiag d, monomial b.val (c b)).coeff a.val = c a
    rw [coeff_basisSum K, dite_eq_left a.property]
  map_add' f g := by
    funext a
    exact coeff_add_eq K a.val f.val g.val
  map_smul' c f := by
    funext a
    exact coeff_smul _ _ _

noncomputable instance monomialSpace_finite (s : Finset (Fin 3)) (d : ℕ) :
    Module.Finite K (monomialSpace K s d) :=
  Module.Finite.equiv (monomialCoeffEquiv K s d).symm

theorem finrank_monomialSpace (s : Finset (Fin 3)) (d : ℕ) :
    Module.finrank K (monomialSpace K s d) = (s.card+d-1).choose d := by
  rw [(monomialCoeffEquiv K s d).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]

private theorem fiberErase_monomial (i : Fin 3) (a : Fin 3 →₀ ℕ) (c : K) :
    fiberErase i (monomial a c) = if a i = 0 then monomial a c else 0 := by
  split
  · rename_i hi
    rw [monomial_eq, map_mul, fiberErase_C, Finsupp.prod, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h ↦ Finsupp.mem_support_iff.mp hj (h ▸ hi)
    simp only [map_pow, fiberErase_X_ne hji]
  · rename_i hi
    apply fiberErase_eq_zero_iff.mpr
    exact ⟨monomial (a - Finsupp.single i 1) c, by
      rw [mul_comm, ← pow_one (X i), ← monomial_add_single,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))]⟩

private theorem coeff_fiberErase (i : Fin 3) (a : Fin 3 →₀ ℕ) (f : S) :
    (fiberErase i f).coeff a = if a i = 0 then f.coeff a else 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial b c =>
      rw [fiberErase_monomial K]
      by_cases ha : a i = 0 <;> by_cases hb : b i = 0
      · simp [ha, hb]
      · have hne : b ≠ a := fun h ↦ hb (h.symm ▸ ha)
        simp [ha, hb, coeff_monomial, hne]
      · have hne : b ≠ a := fun h ↦ ha (h ▸ hb)
        simp [ha, hb, coeff_monomial, hne]
      · simp [ha, hb]
  | add f g hf hg =>
      rw [map_add, coeff_add_eq, coeff_add_eq, hf, hg]
      split <;> simp

private theorem mem_antidiag_top (a : Fin 3 →₀ ℕ) (d : ℕ) :
    a ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag d ↔ a.degree = d := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem mem_antidiag_face (a : Fin 3 →₀ ℕ) (i : Fin 3) (d : ℕ) :
    a ∈ ((Finset.univ : Finset (Fin 3)).erase i).finsuppAntidiag d ↔
      a.degree = d ∧ a i = 0 := by
  rw [Finset.mem_finsuppAntidiag]
  have hs : a.support ⊆ (Finset.univ : Finset (Fin 3)).erase i ↔ a i = 0 := by
    constructor
    · intro h
      by_contra hn
      exact (Finset.notMem_erase i Finset.univ) (h (Finsupp.mem_support_iff.mpr hn))
    · intro h j hj
      rw [Finset.mem_erase]
      exact ⟨fun e ↦ Finsupp.mem_support_iff.mp hj (e ▸ h), Finset.mem_univ _⟩
  rw [hs]
  constructor
  · rintro ⟨hd, hi⟩
    refine ⟨?_, hi⟩
    rw [Finsupp.degree_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hd, hi, add_zero]
  · rintro ⟨hd, hi⟩
    refine ⟨?_, hi⟩
    have he := Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) a (Finset.mem_univ i)
    simpa only [hi, add_zero, ← Finsupp.degree_eq_sum, hd] using he

private theorem homogeneous_iff_support (d : ℕ) (f : S) :
    f.IsHomogeneous d ↔ ∀ a, a.degree ≠ d → f.coeff a = 0 := by
  constructor
  · intro hf a ha
    apply hf.coeff_eq_zero
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using ha
  · intro hf a ha
    have hdeg : a.degree = d := by
      by_contra hn
      exact ha (hf a hn)
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hdeg

theorem monomialSpace_top_eq (d : ℕ) :
    monomialSpace K Finset.univ d = homogeneousSubmodule (Fin 3) K d := by
  ext f
  change (∀ a, a ∉ (Finset.univ : Finset (Fin 3)).finsuppAntidiag d → f.coeff a = 0) ↔
    f.IsHomogeneous d
  simp only [mem_antidiag_top, homogeneous_iff_support K]

/-- Actual homogeneous face polynomials, embedded in the three-variable ring. -/
noncomputable abbrev faceSpace (i : Fin 3) (d : ℕ) : Submodule K S :=
  monomialSpace K (Finset.univ.erase i) d

theorem mem_faceSpace (i : Fin 3) (d : ℕ) (f : S) :
    f ∈ faceSpace K i d ↔ f.IsHomogeneous d ∧ fiberErase i f = f := by
  change (∀ a, a ∉ (Finset.univ.erase i).finsuppAntidiag d → f.coeff a = 0) ↔ _
  simp only [mem_antidiag_face, homogeneous_iff_support K]
  constructor
  · intro hf
    refine ⟨fun a h ↦ hf a (fun hh ↦ h hh.1), ?_⟩
    ext a
    by_cases ha : a i = 0
    · simp [coeff_fiberErase K, ha]
    · rw [coeff_fiberErase K, ite_eq_right ha, hf a (fun hh ↦ ha hh.2)]
  · intro ⟨hf,hface⟩ a ha
    by_cases hd : a.degree = d
    · have hne : a i ≠ 0 := fun h ↦ ha ⟨hd,h⟩
      rw [← hface, coeff_fiberErase K, ite_eq_right hne]
    · exact hf a hd

theorem finrank_homogeneousSubmodule_three (d : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin 3) K d) = (d+2).choose 2 := by
  rw [← monomialSpace_top_eq K, finrank_monomialSpace K, Finset.card_univ, Fintype.card_fin]
  rw [show 3+d-1=d+2 by omega]
  simpa only [show d+2-d=2 by omega] using
    (Nat.choose_symm (show d ≤ d+2 by omega)).symm

theorem finrank_faceSpace (i : Fin 3) (d : ℕ) :
    Module.finrank K (faceSpace K i d) = d+1 := by
  rw [faceSpace, finrank_monomialSpace K, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  rw [show 3-1+d-1=d+1 by omega]
  simpa only [show d+1-d=1 by omega, Nat.choose_one_right] using
    (Nat.choose_symm (show d ≤ d+1 by omega)).symm

end FRegularity.PaperGeneric

#print axioms FRegularity.PaperGeneric.monomialCoeffEquiv
#print axioms FRegularity.PaperGeneric.mem_faceSpace
#print axioms FRegularity.PaperGeneric.finrank_homogeneousSubmodule_three
#print axioms FRegularity.PaperGeneric.finrank_faceSpace
