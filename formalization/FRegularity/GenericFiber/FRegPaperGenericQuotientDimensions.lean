module

public import FRegularity.GenericFiber.FRegPaperGenericVDimensions
import all FRegularity.GenericFiber.FRegPaperGenericVDimensions

/-!
# The simultaneous quotient spaces in the generic-fiber restriction lemma

The degree-n quotient pieces are actual images of the degree-n homogeneous
space. For the three finite-index quotients we use their product (the same
finite direct sum of vector spaces). The simultaneous projection is
surjective and its kernel is canonically V(d,m).
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace FRegularity.PaperGeneric

open MvPolynomial

variable {K : Type*} [Field K]

local notation "S" => InterpolationPolynomialRing K

noncomputable def homogeneousQuotientMap (t : K) (m n : ℕ) (i : Fin 3) :
    homogeneousSubmodule (Fin 3) K n →ₗ[K] fiberQuotient t m i :=
  (Ideal.Quotient.mkₐ K (interpolationIdeal t X i ^ m)).toLinearMap.comp
    (homogeneousSubmodule (Fin 3) K n).subtype

/-- The degree-n part of an individual quotient. -/
noncomputable abbrev HomogeneousQuotient (t : K) (m n : ℕ) (i : Fin 3) :=
  LinearMap.range (homogeneousQuotientMap t m n i)

/-- The simultaneous projection at degree d+3m from the paper. -/
noncomputable def simultaneousQuotient (t : K) (d m : ℕ) :
    homogeneousSubmodule (Fin 3) K (d+3*m) →ₗ[K]
      (i : Fin 3) → HomogeneousQuotient t m (d+3*m) i :=
  LinearMap.pi fun i ↦ (homogeneousQuotientMap t m (d+3*m) i).rangeRestrict

theorem simultaneousQuotient_surjective {t : K} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Function.Surjective (simultaneousQuotient t d m) := by
  classical
  intro a
  choose f hf using fun i ↦ (a i).property
  obtain ⟨g,hg,hgq⟩ := fiberQuotientsLift ht hd m (fun i ↦ (f i).val) (fun i ↦ (f i).property)
  refine ⟨⟨g,hg⟩, funext fun i ↦ Subtype.ext ?_⟩
  change fiberQuotientMap t m i g = (a i).val
  exact (hgq i).trans (hf i)

/-- Its kernel is exactly V(d,m), as a linear equivalence. -/
noncomputable def simultaneousQuotientKernelEquiv (t : K) (d m : ℕ) :
    genericFiberPiece t d m ≃ₗ[K] LinearMap.ker (simultaneousQuotient t d m) where
  toFun f :=
    ⟨⟨f.val,(mem_genericFiberPiece.mp f.property).1⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ Subtype.ext
        (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_genericFiberPiece.mp f.property).2 i)))⟩
  invFun f :=
    ⟨f.val.val, mem_genericFiberPiece.mpr ⟨f.val.property, fun i ↦
      Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg (fun x : (j : Fin 3) → HomogeneousQuotient t m (d+3*m) j ↦ (x i).val)
          (LinearMap.mem_ker.mp f.property))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem twice_choose_two (n : ℕ) : 2*((n+2).choose 2) = (n+2)*(n+1) := by
  simpa only [Nat.choose_one_right, Nat.mul_comm 2 ((n+2).choose 2)] using
    (Nat.add_one_mul_choose_eq (n+1) 1).symm

/-- The total dimension of the three target quotient pieces is the
paper's 9m(m+1)/2. This proof uses the now-established dimension of V. -/
theorem finrank_simultaneousQuotient_target {t : K} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Module.finrank K ((i : Fin 3) → HomogeneousQuotient t m (d+3*m) i) = 9*m*(m+1)/2 := by
  let : Module.Finite K (homogeneousSubmodule (Fin 3) K (d+3*m)) := by
    rw [← monomialSpace_top_eq K]
    infer_instance
  let X := ↥(homogeneousSubmodule (Fin 3) K (d+3*m))
  let Y := (i : Fin 3) → HomogeneousQuotient t m (d+3*m) i
  let f : X →ₗ[K] Y := simultaneousQuotient t d m
  have hf : Function.Surjective f := simultaneousQuotient_surjective ht hd m
  have h := rank_nullity_of_surjective (X := X) (Y := Y) f hf
  change Module.finrank K Y + Module.finrank K (LinearMap.ker (simultaneousQuotient t d m)) =
    Module.finrank K (homogeneousSubmodule (Fin 3) K (d+3*m)) at h
  rw [← (simultaneousQuotientKernelEquiv t d m).finrank_eq,
    finrank_genericFiberPiece ht hd, finrank_homogeneousSubmodule_three K] at h
  set a := Module.finrank K ((i : Fin 3) → HomogeneousQuotient t m (d+3*m) i) with he
  change a + ((d+2).choose 2+3*m*d) = (d+3*m+2).choose 2 at h
  have hd' := twice_choose_two d
  have hm' := twice_choose_two (d+3*m)
  have htwo : 2*a = 9*m*(m+1) := by nlinarith
  omega

end FRegularity.PaperGeneric

#print axioms FRegularity.PaperGeneric.simultaneousQuotient_surjective
#print axioms FRegularity.PaperGeneric.simultaneousQuotientKernelEquiv
#print axioms FRegularity.PaperGeneric.finrank_simultaneousQuotient_target
