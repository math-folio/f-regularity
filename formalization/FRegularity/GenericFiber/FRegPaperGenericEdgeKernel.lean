module

public import FRegularity.GenericFiber.FRegPaperGenericEdges
import all FRegularity.GenericFiber.FRegPaperGenericEdges
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The exact kernel of the generic-fiber edge map

The kernel vector on each edge is uniquely a multiple of the elementary
two-term syzygy. The multiplier has degree one and the printed integral
twist s−2q. The statement does not require q to be a Frobenius power.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace FRegularity.PaperGeneric

open MvPolynomial

variable {K : Type*} [Field K]

local notation "S" => InterpolationPolynomialRing K

private theorem edgeU_nonzero {t : K} (ht : t ≠ 0) (i : Fin 3) : edgeU t i ≠ 0 := by
  intro h
  fin_cases i
  · have h' := congrArg (fiberVertex (1 : Fin 3)) h
    simp [edgeU, ht] at h'
  · have h' := congrArg (fiberVertex (0 : Fin 3)) h
    simp [edgeU] at h'
  · have h' := congrArg (fiberVertex (1 : Fin 3)) h
    simp [edgeU] at h'

private theorem edgeU_prime {t : K} (ht : t ≠ 0) (i : Fin 3) : Prime (edgeU t i) := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one ((edgeU_hom t i).totalDegree (edgeU_nonzero ht i))
  intro a ha
  by_contra hn
  have ha0 : a = 0 := by
    by_contra h
    exact hn (isUnit_iff_ne_zero.mpr h)
  apply edgeU_nonzero ht i
  ext q
  simpa [ha0] using ha q

private theorem not_dvd_eval (a b : S) (v : Fin 3 → K)
    (h0 : eval v a = 0) (h1 : eval v b ≠ 0) : ¬ a ∣ b := by
  rintro ⟨c, rfl⟩
  apply h1
  rw [map_mul, h0, zero_mul]

private theorem edgeU_not_dvd_edgeV {t : K} (ht : t ≠ 0) (i : Fin 3) :
    ¬edgeU t i ∣ edgeV t i := by
  fin_cases i
  · apply not_dvd_eval _ _ ![0,0,1] <;> simp [edgeU, edgeV]
  · apply not_dvd_eval _ _ ![0,0,1] <;> simp [edgeU, edgeV, ht]
  · apply not_dvd_eval _ _ ![1,-t,0] <;> simp [edgeU, edgeV, ht]

private theorem edge_local_syzygy {t : K} (ht : t ≠ 0) (q : ℕ) (i : Fin 3)
    {a b : S} (hb : b.IsHomogeneous (q+1)) (hbb : fiberErase i b = b)
    (h : edgeU t i ^ q * a + edgeV t i ^ q * b = 0) :
    ∃ c : S, c.IsHomogeneous 1 ∧ fiberErase i c = c ∧
      a = edgeV t i ^ q * c ∧ b = -(edgeU t i ^ q * c) := by
  have hp := edgeU_prime ht i
  have hnot : ¬ edgeU t i ∣ edgeV t i ^ q := fun h' ↦
    (edgeU_not_dvd_edgeV ht i) (hp.dvd_of_dvd_pow h')
  have hd : edgeU t i ^ q ∣ edgeV t i ^ q * b :=
    ⟨-a, by rw [mul_neg]; exact (eq_neg_iff_add_eq_zero).mpr (by simpa [add_comm] using h)⟩
  obtain ⟨r, hr⟩ := hp.pow_dvd_of_dvd_mul_left q hnot hd
  let l := fiberErase i (homogeneousComponent 1 r)
  let c := -l
  have huc : (edgeU t i ^ q).IsHomogeneous q := by simpa using (edgeU_hom t i).pow q
  have hb' := congrArg (homogeneousComponent (q+1)) hr
  rw [homogeneousComponent_eq_self hb, fiber_homogeneousComponent_mul huc] at hb'
  have hl : b = edgeU t i ^ q * l := by
    have hu := (edge_forms_in_weighted t).1.2.1 i
    simpa only [l, hbb, map_mul, map_pow, hu] using congrArg (fiberErase i) hb'
  have hc : b = -(edgeU t i ^ q * c) := by simpa [c, mul_neg] using hl
  have h0 : edgeU t i ^ q * (a-edgeV t i^q*c) = 0 := by
    rw [hc] at h
    linear_combination h
  have h1 : a = edgeV t i^q*c :=
    sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero q hp.ne_zero))
  refine ⟨c, (fiberErase_homogeneous i (homogeneousComponent_isHomogeneous 1 r)).neg, ?_,
    h1, hc⟩
  simp only [c, l, map_neg, fiberErase_idem]

private theorem cancel_twisted_product {t a a' c c' : K} (ht : t ≠ 0) (s : ℤ) (q : ℕ)
    (haa' : a' = (-t)*a) (ha' : a' ≠ 0)
    (h : (a')^q*c' = (-t)^(s-(q:ℤ))*(a^q*c)) :
    c' = (-t)^(s-2*(q:ℤ))*c := by
  apply mul_left_cancel₀ (pow_ne_zero q ha')
  calc
    _ = (-t)^(s-(q:ℤ))*(a^q*c) := h
    _ = ((-t)^q*(-t)^(s-2*(q:ℤ)))*(a^q*c) := by
      rw [← zpow_natCast (-t) q, ← zpow_add₀ (neg_ne_zero.mpr ht)]
      congr 2
      omega
    _ = _ := by rw [haa', mul_pow]; ring

/-- The kernel is identified, with uniqueness, with the printed W(1,s−2q)
via the syzygy (v̄ᵠc, −ūᵠc). -/
theorem weighted_edge_kernel_iff {t : K} (ht : t ≠ 0) (q : ℕ) (s : ℤ)
    {a b : Fin 3 → S}
    (ha : InWeightedEdges t (q+1) (s-(q:ℤ)) a)
    (hb : InWeightedEdges t (q+1) (s-(q:ℤ)) b) :
    (∀ i, edgeU t i^q*a i+edgeV t i^q*b i = 0) ↔
      ∃! c : Fin 3 → S, InWeightedEdges t 1 (s-2*(q:ℤ)) c ∧
        ∀ i, a i = edgeV t i^q*c i ∧ b i = -(edgeU t i^q*c i) := by
  classical
  constructor
  · intro h
    choose c hc using fun i ↦ edge_local_syzygy ht q i (hb.1 i) (hb.2.1 i) (h i)
    have hmatch (i : Fin 3) : fiberVertex (i+1+1) (c (i+1)) =
        (-t)^(s-2*(q:ℤ))*fiberVertex (i+1+1) (c i) := by
      let l := i+1+1
      have hforms := edge_form_glue t i
      by_cases hv : fiberVertex l (edgeV t (i+1)) ≠ 0
      · apply cancel_twisted_product ht s q hforms.2 hv
        have hglue := ha.2.2 i
        rw [(hc (i+1)).2.2.1, (hc i).2.2.1] at hglue
        simpa only [map_mul, map_pow, l] using hglue
      · have hu := (edge_vertex_nonzero ht l).resolve_right (by
          simpa only [(global_form_at_common_vertex t i).2, l] using hv)
        rw [(global_form_at_common_vertex t i).1] at hu
        apply cancel_twisted_product ht s q hforms.1 hu
        have hglue := hb.2.2 i
        rw [(hc (i+1)).2.2.2, (hc i).2.2.2, map_neg, map_neg, mul_neg, neg_inj] at hglue
        simpa only [map_mul, map_pow, l] using hglue
    refine ⟨c, ⟨⟨fun i ↦ (hc i).1, fun i ↦ (hc i).2.1, hmatch⟩,
      fun i ↦ (hc i).2.2⟩, ?_⟩
    intro c' hc'
    funext i
    apply mul_left_cancel₀ (pow_ne_zero q (edgeU_nonzero ht i))
    exact neg_inj.mp (((hc'.2 i).2).symm.trans (hc i).2.2.2)
  · rintro ⟨c, hc, _⟩ i
    rw [(hc.2 i).1, (hc.2 i).2]
    ring

end FRegularity.PaperGeneric

#print axioms FRegularity.PaperGeneric.weighted_edge_kernel_iff
