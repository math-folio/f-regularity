module

public import FRegularity.GenericFiber.FRegPaperGenericVDimensions
import all FRegularity.GenericFiber.FRegPaperGenericVDimensions

/-!
# The actual linear edge map and its kernel dimension

The edge map is a linear map between the genuine weighted coefficient
spaces, not only an existential polynomial equality.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace FRegularity.PaperGeneric

open MvPolynomial

variable {K : Type*} [Field K]

local notation "S" => InterpolationPolynomialRing K

private theorem edgeTuple_injective {t : K} {d : ℕ} {s : ℤ} :
    Function.Injective (edgeTuple (t := t) (d := d) (s := s)) := by
  intro x y h
  exact Subtype.ext (funext fun i ↦ Subtype.ext (congrFun h i))

private theorem weighted_add {t : K} {d : ℕ} {s : ℤ} {a b : Fin 3 → S}
    (ha : InWeightedEdges t d s a) (hb : InWeightedEdges t d s b) :
    InWeightedEdges t d s (fun i ↦ a i + b i) := by
  refine ⟨fun i ↦ (ha.1 i).add (hb.1 i), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [map_add, ha.2.1 i, hb.2.1 i]
  · rw [map_add, map_add, ha.2.2 i, hb.2.2 i, mul_add]

private theorem weighted_power_degree_one {t : K} {a : Fin 3 → S}
    (ha : InWeightedEdges t 1 1 a) (q : ℕ) :
    InWeightedEdges t q q (fun i ↦ a i^q) := by
  refine ⟨fun i ↦ by simpa using (ha.1 i).pow q, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [map_pow, ha.2.1 i]
  · rw [map_pow, map_pow, ha.2.2 i, zpow_one, mul_pow, zpow_natCast]

private theorem edge_target_weighted {t : K} (ht : t ≠ 0) (q : ℕ) (s : ℤ)
    (a b : WeightedEdgeSpace t (q+1) (s-(q:ℤ))) :
    InWeightedEdges t (2*q+1) s
      (fun i ↦ edgeU t i^q*edgeTuple a i + edgeV t i^q*edgeTuple b i) := by
  have hdeg : q+(q+1)=2*q+1 := by omega
  have htwist : (q:ℤ)+(s-(q:ℤ))=s := by omega
  simpa only [hdeg, htwist] using weighted_add
    ((weighted_power_degree_one (edge_forms_in_weighted t).1 q).mul ht (edgeTuple_weighted a))
    ((weighted_power_degree_one (edge_forms_in_weighted t).2 q).mul ht (edgeTuple_weighted b))

/-- The precise linear map displayed in the generic-fiber edge lemma. -/
noncomputable def weightedEdgeLinearMap {t : K} (ht : t ≠ 0) (q : ℕ) (s : ℤ) :
    (WeightedEdgeSpace t (q+1) (s-(q:ℤ)) × WeightedEdgeSpace t (q+1) (s-(q:ℤ))) →ₗ[K]
      WeightedEdgeSpace t (2*q+1) s where
  toFun a := ofWeightedEdges (edge_target_weighted ht q s a.1 a.2)
  map_add' a b := by
    apply edgeTuple_injective
    funext i
    change edgeU t i^q*(edgeTuple a.1 i + edgeTuple b.1 i) +
      edgeV t i^q*(edgeTuple a.2 i + edgeTuple b.2 i) =
      (edgeU t i^q*edgeTuple a.1 i + edgeV t i^q*edgeTuple a.2 i) +
      (edgeU t i^q*edgeTuple b.1 i + edgeV t i^q*edgeTuple b.2 i)
    ring
  map_smul' c a := by
    apply edgeTuple_injective
    funext i
    change edgeU t i^q*(c • edgeTuple a.1 i) +
      edgeV t i^q*(c • edgeTuple a.2 i) =
        c • (edgeU t i^q*edgeTuple a.1 i + edgeV t i^q*edgeTuple a.2 i)
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

theorem weightedEdgeLinearMap_surjective {t : K} (ht : t ≠ 0) {p : ℕ}
    [ExpChar K p] (e : ℕ) (s : ℤ) :
    Function.Surjective (weightedEdgeLinearMap ht (p^e) s) := by
  intro f
  obtain ⟨a,b,ha,hb,h⟩ := weighted_edge_surjective ht (p := p) e s (edgeTuple_weighted f)
  refine ⟨(ofWeightedEdges ha,ofWeightedEdges hb), edgeTuple_injective (funext fun i ↦ ?_)⟩
  exact (h i).symm

/-- The edge kernel has exactly the dimension three asserted in the paper. -/
theorem finrank_weightedEdgeLinearMap_kernel {t : K} (ht : t ≠ 0) {p : ℕ}
    [ExpChar K p] (e : ℕ) (s : ℤ) :
    Module.finrank K (LinearMap.ker (weightedEdgeLinearMap ht (p^e) s)) = 3 := by
  let Z := ↥(WeightedEdgeSpace t (p^e+1) (s-(p^e:ℕ)))
  let Y := ↥(WeightedEdgeSpace t (2*p^e+1) s)
  let : Module.Free K Z := Module.Free.of_divisionRing K Z
  let f : (Z × Z) →ₗ[K] Y := weightedEdgeLinearMap ht (p^e) s
  have hf : Function.Surjective f := weightedEdgeLinearMap_surjective ht (p := p) e s
  have h := rank_nullity_of_surjective (X := Z × Z) (Y := Y) f hf
  change Module.finrank K (WeightedEdgeSpace t (2*p^e+1) s) +
    Module.finrank K (LinearMap.ker (weightedEdgeLinearMap ht (p^e) s)) =
      Module.finrank K (Z × Z) at h
  rw [Module.finrank_prod,
    finrank_weightedEdgeSpace t (by omega : 0 < 2*p^e+1),
    finrank_weightedEdgeSpace t (by omega : 0 < p^e+1)] at h
  omega

end FRegularity.PaperGeneric

#print axioms FRegularity.PaperGeneric.weightedEdgeLinearMap_surjective
#print axioms FRegularity.PaperGeneric.finrank_weightedEdgeLinearMap_kernel
