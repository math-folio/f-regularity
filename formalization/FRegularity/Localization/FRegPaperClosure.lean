module

public import FRegularity.Foundations.FRegularWeak
public import Mathlib.RingTheory.Nilpotent.Basic

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p]

/-- The same witness works upon multiplication of the element by an arbitrary scalar. -/
theorem memTightClosure_mul_left_paper {I : Ideal R} {x : R}
    (h : memTightClosure p I x) (r : R) :
    memTightClosure p I (r * x) := by
  rcases h with ⟨d, hd, N, hN⟩
  refine ⟨d, hd, N, fun e he => ?_⟩
  have hmem := (frobeniusPower p e I).mul_mem_left (r ^ (p ^ e)) (hN e he)
  rw [mul_pow]
  convert hmem using 1; ac_rfl

variable [IsDomain R]

/-- The product of the two witnesses proves closure under addition. -/
theorem memTightClosure_add_paper {I : Ideal R} {x y : R}
    (hx : memTightClosure p I x) (hy : memTightClosure p I y) :
    memTightClosure p I (x + y) := by
  rcases hx with ⟨d, hd, N, hN⟩
  rcases hy with ⟨c, hc, M, hM⟩
  refine ⟨d * c, mul_ne_zero hd hc, max N M, fun e he => ?_⟩
  have heN : N ≤ e := le_trans (le_max_left N M) he
  have heM : M ≤ e := le_trans (le_max_right N M) he
  have hsum : (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e) := by
    simpa only [iterateFrobenius_def] using (iterateFrobenius R p e).map_add x y
  rw [hsum, mul_add]
  apply (frobeniusPower p e I).add_mem
  · convert (frobeniusPower p e I).mul_mem_left c (hN e heN) using 1; ac_rfl
  · convert (frobeniusPower p e I).mul_mem_left d (hM e heM) using 1; ac_rfl

/-- The actual tight closure ideal built from the repository's witness semantics. -/
def tightClosureIdealPaper (I : Ideal R) : Ideal R where
  carrier := {x | memTightClosure p I x}
  zero_mem' := memTightClosure_of_mem (I.zero_mem)
  add_mem' := fun hx hy => memTightClosure_add_paper hx hy
  smul_mem' := fun r _ hx => memTightClosure_mul_left_paper hx r

/-- A ring quotient with only the four indicated intermediate ideals reduces
exact tight closure to the two membership tests used in the paper. -/
theorem tightClosureIdeal_eq_middle_paper {I : Ideal R} {x : R}
    (hchain : ∀ J : Ideal R, I ≤ J →
      J = I ∨ J = I ⊔ Ideal.span {x ^ 2} ∨ J = I ⊔ Ideal.span {x} ∨ J = ⊤)
    (hsq : memTightClosure p I (x ^ 2)) (hsqI : x ^ 2 ∉ I)
    (hx : ¬ memTightClosure p I x) :
    tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x ^ 2} := by
  have hI : I ≤ tightClosureIdealPaper (p := p) I := fun z hz =>
    memTightClosure_of_mem hz
  rcases hchain _ hI with h | h | h | h
  · exact (hsqI (h ▸ hsq)).elim
  · exact h
  · exfalso
    apply hx
    change x ∈ tightClosureIdealPaper (p := p) I
    rw [h]
    exact (show Ideal.span ({x} : Set R) ≤ I ⊔ Ideal.span {x} from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton x))
  · exfalso
    apply hx
    change x ∈ tightClosureIdealPaper (p := p) I
    rw [h]
    simp

/-- The quotient model needed for §7: once all cosets have degree at most two and
the generator is nilpotent, the full tight closure follows from the exact two tests. -/
theorem tightClosureIdeal_eq_of_cubicNormalForm_paper
    {K : Type*} [Field K] {I : Ideal R} [Algebra K (R ⧸ I)] {x : R}
    (hNil : (Ideal.Quotient.mk I x) ^ 3 = 0)
    (hNormal : ∀ y : R ⧸ I, ∃ a b c : K,
      y = algebraMap K _ a + algebraMap K _ b * (Ideal.Quotient.mk I x) +
        algebraMap K _ c * (Ideal.Quotient.mk I x) ^ 2)
    (hsq : memTightClosure p I (x ^ 2)) (hx : ¬ memTightClosure p I x) :
    tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x ^ 2} := by
  let J : Ideal R := tightClosureIdealPaper (p := p) I
  let q : R →+* (R ⧸ I) := Ideal.Quotient.mk I
  have hI : I ≤ J := fun y hy => memTightClosure_of_mem hy
  have hsqJ : x ^ 2 ∈ J := hsq
  have hle : I ⊔ Ideal.span ({x ^ 2} : Set R) ≤ J :=
    sup_le hI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hsqJ))
  have hqcomap (B : Ideal R) : (B.map q).comap q = B ⊔ I := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [← RingHom.ker_eq_comap_bot]
    congr 1
    exact Ideal.mk_ker
  have hxQ : q x ∉ J.map q := by
    intro h
    apply hx
    change x ∈ J
    have h' : x ∈ (J.map q).comap q := h
    rwa [hqcomap, sup_of_le_left hI] at h'
  have hsqQ : (q x) ^ 2 ∈ J.map q := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem q hsqJ
  apply le_antisymm ?_ hle
  intro z hz
  have hzQ : q z ∈ J.map q := Ideal.mem_map_of_mem q hz
  rcases hNormal (q z) with ⟨a, b, c, hform⟩
  have hrem : algebraMap K (R ⧸ I) a + algebraMap K (R ⧸ I) b * q x ∈ J.map q := by
    have hh := (J.map q).sub_mem hzQ
      ((J.map q).mul_mem_left (algebraMap K _ c) hsqQ)
    rw [hform, add_sub_cancel_right] at hh
    exact hh
  have hNil' : IsNilpotent (q x) := ⟨3, hNil⟩
  have ha : a = 0 := by
    by_contra hne
    have hu : IsUnit (algebraMap K (R ⧸ I) a) :=
      (isUnit_iff_ne_zero.mpr hne).map (algebraMap K _)
    have hn : IsNilpotent (algebraMap K (R ⧸ I) b * q x) := by
      refine ⟨3, ?_⟩
      rw [mul_pow]
      exact mul_eq_zero_of_right _ hNil
    have htop := (J.map q).eq_top_of_isUnit_mem hrem
      (hn.isUnit_add_left_of_commute hu (Commute.all _ _))
    exact hxQ (by rw [htop]; simp)
  have hlinear : algebraMap K (R ⧸ I) b * q x ∈ J.map q := by
    simpa only [ha, map_zero, zero_add] using hrem
  have hb : b = 0 := by
    by_contra hne
    have hh := (J.map q).mul_mem_left (algebraMap K (R ⧸ I) b⁻¹) hlinear
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hh
    exact hxQ hh
  have hqz : q z = algebraMap K (R ⧸ I) c * (q x) ^ 2 := by
    simpa only [ha, hb, map_zero, zero_mul, zero_add] using hform
  let M : Ideal R := I ⊔ Ideal.span {x ^ 2}
  have hpow : x ^ 2 ∈ M :=
    (show Ideal.span ({x ^ 2} : Set R) ≤ M from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton (x ^ 2)))
  have hm : q z ∈ M.map q := by
    rw [hqz, ← map_pow]
    exact (M.map q).mul_mem_left _ (Ideal.mem_map_of_mem q hpow)
  have hm' : z ∈ (M.map q).comap q := hm
  rwa [hqcomap, sup_of_le_left (show I ≤ M from le_sup_left)] at hm'

#print axioms tightClosureIdeal_eq_middle_paper
#print axioms tightClosureIdeal_eq_of_cubicNormalForm_paper

end FRegularity
