module

public import FRegularity.GenericFiber.FEdgeDecomposition
import all FRegularity.GenericFiber.FEdgeDecomposition

/-!
# Weighted edge spaces at arbitrary integral twist

This makes literal the wider range of the printed generic-fiber edge
decomposition. Its proof is constructive: normalize the two possible
coefficients consistently at each common vertex. Negative exponents
of the nonzero coefficient parameter are permitted.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperGeneric

open MvPolynomial

variable {K : Type*} [Field K]

local notation "S" => InterpolationPolynomialRing K
local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i
local notation "U[" t "]" => (fiberDifferenceOne t : S)
local notation "V[" t "]" => (fiberDifferenceTwo t : S)

/-- The paper's edge space W(d,s), viewed as tuples of polynomials in three
variables with the missing variable absent on each respective edge. -/
@[expose] def InWeightedEdges (t : K) (d : ℕ) (s : ℤ) (a : Fin 3 → S) : Prop :=
  (∀ i, (a i).IsHomogeneous d) ∧ (∀ i, fiberErase i (a i) = a i) ∧
    ∀ i, fiberVertex (i + 1 + 1) (a (i + 1)) =
      (-t) ^ s * fiberVertex (i + 1 + 1) (a i)

/-- Edge multiplication adds both degrees and integral twists. -/
theorem InWeightedEdges.mul {t : K} (ht : t ≠ 0) {d d' : ℕ} {s s' : ℤ}
    {a b : Fin 3 → S} (ha : InWeightedEdges t d s a) (hb : InWeightedEdges t d' s' b) :
    InWeightedEdges t (d + d') (s + s') (fun i ↦ a i * b i) := by
  refine ⟨fun i ↦ (ha.1 i).mul (hb.1 i), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [map_mul, ha.2.1 i, hb.2.1 i]
  · simp only [map_mul, ha.2.2 i, hb.2.2 i, zpow_add₀ (neg_ne_zero.mpr ht)]
    ring

private theorem global_form_at_common_vertex (t : K) (i : Fin 3) :
    fiberVertex (i + 1 + 1) U[t] = fiberVertex (i + 1 + 1) (edgeU t (i + 1)) ∧
    fiberVertex (i + 1 + 1) V[t] = fiberVertex (i + 1 + 1) (edgeV t (i + 1)) := by
  have hU := congrArg (fiberVertex (i + 1 + 1)) (edge_factors t (i + 1)).1
  have hV := congrArg (fiberVertex (i + 1 + 1)) (edge_factors t (i + 1)).2
  simpa only [fiberVertex_erase (fiberNext_ne_own (i + 1)), map_mul,
    fiberVertex_difference_next, one_mul] using And.intro hU hV

private theorem edge_form_glue (t : K) (i : Fin 3) :
    fiberVertex (i + 1 + 1) (edgeU t (i + 1)) = -t * fiberVertex (i + 1 + 1) (edgeU t i) ∧
    fiberVertex (i + 1 + 1) (edgeV t (i + 1)) = -t * fiberVertex (i + 1 + 1) (edgeV t i) := by
  have hU := congrArg (fiberVertex (i + 1 + 1)) (edge_factors t i).1
  have hV := congrArg (fiberVertex (i + 1 + 1)) (edge_factors t i).2
  have h := global_form_at_common_vertex t i
  simpa only [fiberVertex_erase (fiberLast_ne_own i), map_mul, fiberVertex_difference_last,
    h.1, h.2] using And.intro hU hV

/-- Normalized edge restrictions of the two global coefficients really
belong to the printed W(1,1). -/
theorem edge_forms_in_weighted (t : K) :
    InWeightedEdges t 1 1 (edgeU t) ∧ InWeightedEdges t 1 1 (edgeV t) := by
  constructor
  · refine ⟨edgeU_hom t, ?_, fun i ↦ by simpa only [zpow_one] using (edge_form_glue t i).1⟩
    intro i
    fin_cases i <;> simp [edgeU, fiberErase]
  · refine ⟨edgeV_hom t, ?_, fun i ↦ by simpa only [zpow_one] using (edge_form_glue t i).2⟩
    intro i
    fin_cases i <;> simp [edgeV, fiberErase]

private theorem single_edge_coefficients {t : K} (ht : t ≠ 0)
    {p : ℕ} [ExpChar K p] (e : ℕ) (i : Fin 3) {f : S}
    (hf : f.IsHomogeneous (2*p^e+1)) (hface : fiberErase i f = f) :
    ∃ a b : S, a.IsHomogeneous (p^e+1) ∧ b.IsHomogeneous (p^e+1) ∧
      fiberErase i a = a ∧ fiberErase i b = b ∧
      (∀ j, j ≠ i → EdgeAligned (fiberVertex j U[t]) (fiberVertex j a) (fiberVertex j b)) ∧
      f = edgeU t i ^ (p^e) * a + edgeV t i ^ (p^e) * b := by
  obtain ⟨a,b,ha,hb,he⟩ := edge_decompose_unadjusted ht (p := p) e i hf
  obtain ⟨c,d,hc,hd,hv,he'⟩ := edge_adjust ht i (p^e) ha hb
  have hh : f = edgeU t i ^ (p^e) * c + edgeV t i ^ (p^e) * d :=
    hface.symm.trans (he.trans he'.symm)
  have hu := (edge_forms_in_weighted t).1.2.1 i
  have hV := (edge_forms_in_weighted t).2.2.1 i
  refine ⟨fiberErase i c, fiberErase i d, fiberErase_homogeneous i hc,
    fiberErase_homogeneous i hd, fiberErase_idem _ _, fiberErase_idem _ _, ?_, ?_⟩
  · intro j hj
    simpa only [fiberVertex_erase hj] using hv j hj
  · simpa only [map_add, map_mul, map_pow, hface, hu, hV] using congrArg (fiberErase i) hh

/-- The printed edge surjectivity for every integer twist s. There is no
assumption s≥q or that the given edge data are themselves liftable. -/
theorem weighted_edge_surjective {t : K} (ht : t ≠ 0) {p : ℕ} [ExpChar K p]
    (e : ℕ) (s : ℤ) {f : Fin 3 → S} (hf : InWeightedEdges t (2*p^e+1) s f) :
    ∃ a b : Fin 3 → S, InWeightedEdges t (p^e+1) (s-(p^e:ℕ)) a ∧
      InWeightedEdges t (p^e+1) (s-(p^e:ℕ)) b ∧
      ∀ i, f i = edgeU t i ^ (p^e) * a i + edgeV t i ^ (p^e) * b i := by
  classical
  let q := p^e
  have hsol (i : Fin 3) := single_edge_coefficients ht (p := p) e i (hf.1 i) (hf.2.1 i)
  choose a b hab using hsol
  have hmatch (i : Fin 3) :
      fiberVertex (i+1+1) (a (i+1)) = (-t)^(s-(q:ℤ)) * fiberVertex (i+1+1) (a i) ∧
      fiberVertex (i+1+1) (b (i+1)) = (-t)^(s-(q:ℤ)) * fiberVertex (i+1+1) (b i) := by
    let l := i+1+1
    let u := fiberVertex l (edgeU t (i+1))
    let v := fiberVertex l (edgeV t (i+1))
    let u₀ := fiberVertex l (edgeU t i)
    let v₀ := fiberVertex l (edgeV t i)
    let c := (-t)^(s-(q:ℤ))
    have hg : fiberVertex l U[t] = u ∧ fiberVertex l V[t] = v :=
      global_form_at_common_vertex t i
    have hgv : u = (-t)*u₀ ∧ v = (-t)*v₀ := edge_form_glue t i
    have hnv := edge_vertex_nonzero ht l
    rw [hg.1, hg.2] at hnv
    have hnext := (hab (i+1)).2.2.2.2.1 l (fiberNext_ne_own (i+1))
    have hprev := ((hab i).2.2.2.2.1 l (fiberLast_ne_own i)).scale c
    rw [hg.1] at hnext hprev
    have h0 : fiberVertex l (f i) = u₀^q*fiberVertex l (a i)+v₀^q*fiberVertex l (b i) := by
      simpa only [map_add, map_mul, map_pow, l, u₀, v₀, q] using
        congrArg (fiberVertex l) (hab i).2.2.2.2.2
    have h1 : fiberVertex l (f (i+1)) = u^q*fiberVertex l (a (i+1))+
        v^q*fiberVertex l (b (i+1)) := by
      simpa only [map_add, map_mul, map_pow, l, u, v, q] using
        congrArg (fiberVertex l) (hab (i+1)).2.2.2.2.2
    have hpow : (-t)^q*c = (-t)^s := by
      change (-t)^q*(-t)^(s-(q:ℤ)) = (-t)^s
      rw [← zpow_natCast (-t) q, ← zpow_add₀ (neg_ne_zero.mpr ht)]
      congr 1
      omega
    apply EdgeAligned.unique q hnv hnext hprev
    calc
      _ = fiberVertex l (f (i+1)) := h1.symm
      _ = (-t)^s * fiberVertex l (f i) := hf.2.2 i
      _ = ((-t)^q*c) * (u₀^q * fiberVertex l (a i) +
          v₀^q * fiberVertex l (b i)) := by rw [hpow, h0]
      _ = _ := by rw [hgv.1, hgv.2, mul_pow, mul_pow]; ring
  exact ⟨a,b, ⟨fun i ↦ (hab i).1, fun i ↦ (hab i).2.2.1, fun i ↦ (hmatch i).1⟩,
    ⟨fun i ↦ (hab i).2.1, fun i ↦ (hab i).2.2.2.1, fun i ↦ (hmatch i).2⟩,
    fun i ↦ (hab i).2.2.2.2.2⟩

/-- Normalized restrictions satisfy the weighted gluing equations for every
nonnegative ideal exponent. -/
theorem normalized_restrictions_weighted {t : K} {d m : ℕ} {f : S}
    (hf : f ∈ genericFiberPiece t d m) :
    ∃ a : Fin 3 → S, InWeightedEdges t d m a ∧
      ∀ i, fiberErase i f = D[t,i]^m * a i := by
  classical
  choose a ha using fun i ↦ fiber_restriction_exists_normalized hf i
  refine ⟨a, ⟨fun i ↦ (ha i).1, fun i ↦ (ha i).2.1, ?_⟩, fun i ↦ (ha i).2.2⟩
  intro i
  let l := i+1+1
  have h0 := congrArg (fiberVertex l) (ha i).2.2
  have h1 := congrArg (fiberVertex l) (ha (i+1)).2.2
  rw [fiberVertex_erase (fiberLast_ne_own i), map_mul, map_pow,
    fiberVertex_difference_last] at h0
  rw [fiberVertex_erase (fiberNext_ne_own (i+1)), map_mul, map_pow,
    fiberVertex_difference_next, one_pow, one_mul] at h1
  simpa only [l, zpow_natCast] using h1.symm.trans h0

end FRegularity.PaperGeneric

#print axioms FRegularity.PaperGeneric.edge_forms_in_weighted
#print axioms FRegularity.PaperGeneric.weighted_edge_surjective
#print axioms FRegularity.PaperGeneric.normalized_restrictions_weighted
