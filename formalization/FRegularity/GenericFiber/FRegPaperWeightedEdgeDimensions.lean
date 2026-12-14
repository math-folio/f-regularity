module

public import FRegularity.Construction.FRegPaperMonomialDimensions
public import FRegularity.GenericFiber.FRegPaperGenericEdges
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Weighted edge-space dimensions and normalized restriction maps

W(d,s) is the kernel of three independent endpoint conditions.
The normalized edge restrictions from V(d,m) form a surjective linear map
onto W(d,m); the kernel is an injective copy of V(d,m−1).
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace FRegularity.PaperGeneric

open MvPolynomial

variable {K : Type*} [Field K]

local notation "S" => InterpolationPolynomialRing K
local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i

/-- All homogeneous faces before imposing the three vertex conditions. -/
noncomputable abbrev FaceTuples (K : Type*) [Field K] (d : ℕ) :=
  (i : Fin 3) → faceSpace K i d

@[expose] noncomputable def endpoint (d : ℕ) (i j : Fin 3) : FaceTuples K d →ₗ[K] K :=
  (fiberVertex j).toLinearMap.comp ((faceSpace K i d).subtype.comp (LinearMap.proj i))

/-- Three vertex differences, one at each pair of adjacent faces. -/
@[expose] noncomputable def gluingMap (t : K) (d : ℕ) (s : ℤ) : FaceTuples K d →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi fun i ↦ endpoint d (i+1) (i+1+1) - (-t)^s • endpoint d i (i+1+1)

theorem gluingMap_apply (t : K) (d : ℕ) (s : ℤ) (a : FaceTuples K d) (i : Fin 3) :
    gluingMap t d s a i =
      fiberVertex (i+1+1) ((a (i+1)).val : S) -
        (-t)^s*fiberVertex (i+1+1) ((a i).val : S) := rfl

/-- W(d,s) as an actual finite-dimensional K-vector space. -/
noncomputable abbrev WeightedEdgeSpace (t : K) (d : ℕ) (s : ℤ) :=
  LinearMap.ker (gluingMap t d s)

@[expose] noncomputable def ofWeightedEdges {t : K} {d : ℕ} {s : ℤ} {a : Fin 3 → S}
    (ha : InWeightedEdges t d s a) : WeightedEdgeSpace t d s := by
  let b : FaceTuples K d := fun i ↦ ⟨a i,
    (mem_faceSpace K i d (a i)).mpr ⟨ha.1 i, ha.2.1 i⟩⟩
  have h : gluingMap t d s b = 0 := by
    funext i
    rw [gluingMap_apply]
    exact sub_eq_zero.mpr (ha.2.2 i)
  exact ⟨b, LinearMap.mem_ker.mpr h⟩

@[expose] noncomputable def edgeTuple {t : K} {d : ℕ} {s : ℤ}
    (a : WeightedEdgeSpace t d s) (i : Fin 3) : S := (a.val i).val

theorem ofWeightedEdges_apply {t : K} {d : ℕ} {s : ℤ} {a : Fin 3 → S}
    (ha : InWeightedEdges t d s a) (i : Fin 3) :
    edgeTuple (ofWeightedEdges ha) i = a i := rfl

theorem edgeTuple_weighted {t : K} {d : ℕ} {s : ℤ} (a : WeightedEdgeSpace t d s) :
    InWeightedEdges t d s (edgeTuple a) := by
  refine ⟨fun i ↦ ((mem_faceSpace K i d _).mp (a.val i).property).1,
    fun i ↦ ((mem_faceSpace K i d _).mp (a.val i).property).2, ?_⟩
  intro i
  have h := congrFun (LinearMap.mem_ker.mp a.property) i
  rw [gluingMap_apply] at h
  exact sub_eq_zero.mp h

theorem gluingMap_surjective (t : K) {d : ℕ} (hd : 0 < d) (s : ℤ) :
    Function.Surjective (gluingMap t d s) := by
  intro b
  let a (i : Fin 3) : faceSpace K i d :=
    ⟨C (b (i-1))*X (i+1)^d, (mem_faceSpace K i d _).mpr
      ⟨(isHomogeneous_X_pow (i+1) d).C_mul _, by
        simp only [map_mul, map_pow, fiberErase_C, fiberErase_X_ne (fiberNext_ne_own i)]⟩⟩
  refine ⟨a, funext fun i ↦ ?_⟩
  rw [gluingMap_apply]
  simp only [a, map_mul, map_pow, fiberVertex_C, fiberVertex_X, ite_true,
    ite_eq_right (fiberLast_ne_next i).symm, one_pow, zero_pow (Nat.ne_of_gt hd),
    mul_zero, mul_one, sub_zero, add_sub_cancel_right]

/-- The printed dimension of W(d,s), in its full integral range. -/
theorem finrank_weightedEdgeSpace (t : K) {d : ℕ} (hd : 0 < d) (s : ℤ) :
    Module.finrank K (WeightedEdgeSpace t d s) = 3*d := by
  have h := (gluingMap t d s).finrank_range_add_finrank_ker
  have hdom : Module.finrank K (FaceTuples K d) = 3*(d+1) := by
    rw [Module.finrank_pi_fintype]
    norm_num [finrank_faceSpace, Finset.sum_const, nsmul_eq_mul]
  have hrange : Module.finrank K (LinearMap.range (gluingMap t d s)) = 3 := by
    rw [LinearMap.range_eq_top.mpr (gluingMap_surjective t hd s), finrank_top,
      Module.finrank_pi, Fintype.card_fin]
  change Module.finrank K (WeightedEdgeSpace t d s) = 3*d
  change Module.finrank K (LinearMap.range (gluingMap t d s)) +
    Module.finrank K (WeightedEdgeSpace t d s) = Module.finrank K (FaceTuples K d) at h
  rw [hrange,hdom] at h
  omega

private noncomputable def mulDiff (t : K) (m : ℕ) (i : Fin 3) : S →ₗ[K] S :=
  LinearMap.mulLeft K (D[t,i]^m)

private theorem mulDiff_injective (t : K) (m : ℕ) (i : Fin 3) :
    Function.Injective (mulDiff t m i) := fun _ _ h ↦
  mul_left_cancel₀ (pow_ne_zero m (fiberDifference_ne_zero t i)) h

private noncomputable def rawRho (t : K) (d m : ℕ) (i : Fin 3) :
    genericFiberPiece t d m →ₗ[K] S :=
  (mulDiff t m i).leftInverse.comp ((fiberErase i).toLinearMap.comp (genericFiberPiece t d m).subtype)

private theorem rawRho_eq {t : K} {d m : ℕ} (x : genericFiberPiece t d m) (i : Fin 3)
    (a : S) (h : fiberErase i x.val = D[t,i]^m*a) : rawRho t d m i x = a := by
  change (mulDiff t m i).leftInverse (fiberErase i x.val) = a
  rw [h]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (mulDiff_injective t m i)) a

private theorem rawRho_weighted (t : K) (d m : ℕ) (x : genericFiberPiece t d m) :
    InWeightedEdges t d m (fun i ↦ rawRho t d m i x) := by
  obtain ⟨a,ha,hx⟩ := normalized_restrictions_weighted x.property
  have he : (fun i ↦ rawRho t d m i x) = a := funext fun i ↦ rawRho_eq x i _ (hx i)
  rwa [he]

private noncomputable def rhoFaces (t : K) (d m : ℕ) :
    genericFiberPiece t d m →ₗ[K] FaceTuples K d :=
  LinearMap.pi fun i ↦ (rawRho t d m i).codRestrict _ fun x ↦
    (mem_faceSpace K i d _).mpr ⟨(rawRho_weighted t d m x).1 i, (rawRho_weighted t d m x).2.1 i⟩

/-- The actual normalized edge restriction linear map ρ_m. -/
noncomputable def weightedRestriction (t : K) (d m : ℕ) :
    genericFiberPiece t d m →ₗ[K] WeightedEdgeSpace t d m :=
  (rhoFaces t d m).codRestrict _ fun x ↦
    (ofWeightedEdges (rawRho_weighted t d m x)).property

theorem weightedRestriction_spec (t : K) (d m : ℕ) (x : genericFiberPiece t d m) (i : Fin 3) :
    fiberErase i x.val = D[t,i]^m*edgeTuple (weightedRestriction t d m x) i := by
  change fiberErase i x.val = D[t,i]^m * rawRho t d m i x
  obtain ⟨a,_,ha⟩ := normalized_restrictions_weighted x.property
  rw [rawRho_eq x i _ (ha i)]
  exact ha i

theorem weightedRestriction_surjective {t : K} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Function.Surjective (weightedRestriction t d m) := by
  intro y
  have hy := edgeTuple_weighted y
  obtain ⟨g,hg,h⟩ := fiberRestrictionsSurjective_of_vertices ht hd hy.1 hy.2.1
    (fun i ↦ by simpa only [zpow_natCast] using hy.2.2 i)
  refine ⟨⟨g,hg⟩, Subtype.ext (funext fun i ↦ Subtype.ext ?_)⟩
  exact rawRho_eq ⟨g,hg⟩ i _ (h i)

private theorem delta_nonzero : (interpolationDelta : S) ≠ 0 := by
  rw [interpolationDelta]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ X_ne_zero i)

noncomputable def mulDelta (t : K) (d m : ℕ) :
    genericFiberPiece t d m →ₗ[K] genericFiberPiece t d (m+1) :=
  ((LinearMap.mulLeft K (interpolationDelta:S)).comp (genericFiberPiece t d m).subtype).codRestrict
    _ fun x ↦ by
      change (interpolationDelta:S)*x.val ∈ genericFiberPiece t d (m+1)
      simpa only [pow_one, zero_add, Nat.add_comm 1] using
        genericFiberPiece_mul (genericFiberPiece_delta_pow t 1) x.property

private theorem mulDelta_injective (t : K) (d m : ℕ) :
    Function.Injective (mulDelta t d m) := by
  intro x y h
  apply Subtype.ext
  apply mul_left_cancel₀ delta_nonzero
  exact congrArg Subtype.val h

theorem weightedRestriction_succ_ker {t : K} (ht : t ≠ 0) (d m : ℕ) :
    LinearMap.ker (weightedRestriction t d (m+1)) = LinearMap.range (mulDelta t d m) := by
  ext x
  constructor
  · intro hx
    have hres (i : Fin 3) : fiberErase i x.val = 0 := by
      have hzero : weightedRestriction t d (m+1) x =
          (0 : WeightedEdgeSpace t d ((m+1:ℕ):ℤ)) := LinearMap.mem_ker.mp hx
      have h := congrArg (fun y : WeightedEdgeSpace t d ((m+1:ℕ):ℤ) ↦ edgeTuple y i) hzero
      have hz : edgeTuple (0 : WeightedEdgeSpace t d ((m+1:ℕ):ℤ)) i = 0 := rfl
      rw [weightedRestriction_spec t d (m+1), h, hz, mul_zero]
    obtain ⟨g,hg,he⟩ := fiber_restrictions_kernel ht x.property hres
    exact ⟨⟨g,hg⟩, Subtype.ext he.symm⟩
  · rintro ⟨y,rfl⟩
    have hall := (fiber_restrictions_kernel_iff ht).mpr ⟨y.val,y.property,rfl⟩
    have hres (i : Fin 3) := hall.2 i
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change edgeTuple (weightedRestriction t d (m+1) (mulDelta t d m y)) i = 0
    have h := (weightedRestriction_spec t d (m+1) (mulDelta t d m y) i).symm.trans (hres i)
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (fiberDifference_ne_zero t i))

noncomputable instance genericFiberPiece_finite (t : K) (d m : ℕ) :
    Module.Finite K (genericFiberPiece t d m) := by
  let B := homogeneousSubmodule (Fin 3) K (d+3*m)
  let : Module.Finite K B := by
    change Module.Finite K (homogeneousSubmodule (Fin 3) K (d+3*m))
    rw [← monomialSpace_top_eq K]
    infer_instance
  let f : genericFiberPiece t d m →ₗ[K] B :=
    (genericFiberPiece t d m).subtype.codRestrict B fun x ↦ (mem_genericFiberPiece.mp x.property).1
  exact Module.Finite.of_injective f fun _ _ h ↦ 
    Subtype.ext (congrArg (fun z : B ↦ z.val) h)

end FRegularity.PaperGeneric

#print axioms FRegularity.PaperGeneric.finrank_weightedEdgeSpace
#print axioms FRegularity.PaperGeneric.weightedRestriction_surjective
#print axioms FRegularity.PaperGeneric.weightedRestriction_succ_ker
