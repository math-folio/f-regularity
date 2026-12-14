module

public import FRegularity.Completion.FRegPaperCompletedDomain
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Free quotients before and after completion

A dual form on a finite module with values in the local completion is
congruent modulo the maximal ideal to a form with values in the original
ring. We prove this by approximating on a presentation and using Krull
intersection on the finite system of relations.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open IsLocalRing TensorProduct
open AdicCompletion (evalOneₐ evalₐ evalₐ_mk factorₐ_evalₐ_one)

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

private theorem vector_mem {d : ℕ} {I : Ideal R} {x : Fin d → R}
    (hx : ∀ i, x i ∈ I) : x ∈ I • (⊤ : Submodule R (Fin d → R)) := by
  rw [← (Pi.basisFun R (Fin d)).sum_repr x]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem_smul _ Submodule.mem_top
  simpa only [Pi.basisFun_repr] using hx i

private theorem residual {I : Ideal R} {n : ℕ} (hn : 0 < n) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_self hn.ne') (evalₐ I n x) = evalOneₐ I x := by
  obtain ⟨f,rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [← factorₐ_evalₐ_one, evalₐ_mk, evalₐ_mk]
  change Ideal.Quotient.mk I (f n) = Ideal.Quotient.mk I (f 1)
  rw [← sub_eq_zero, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h := SModEq.sub_mem.mp (f.property hn).symm
  simpa only [pow_one, smul_eq_mul, Ideal.mul_top] using h

variable [IsNoetherianRing R] [IsLocalRing R]

private theorem solve {d : ℕ} (A : M →ₗ[R] (Fin d → R)) (b : Fin d → R)
    (h : ∀ n : ℕ, 0 < n → ∃ v : M, ∀ i, b i - A v i ∈ maximalIdeal R ^ n) :
    ∃ v : M, A v = b := by
  let q := A.range.mkQ
  have hq : q b ∈ (⨅ n : ℕ, maximalIdeal R ^ n • ⊤ :
      Submodule R ((Fin d → R) ⧸ A.range)) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨v,hv⟩ := h (n+1) (Nat.succ_pos _)
      have hz : q (A v) = 0 := (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨v,rfl⟩
      have he : b - A v ∈ maximalIdeal R ^ (n+1) •
          (⊤ : Submodule R (Fin d → R)) := vector_mem hv
      have hm := Submodule.mem_map_of_mem (f := q) he
      rw [Submodule.map_smul'', map_sub, hz, sub_zero] at hm
      exact Submodule.smul_mono le_rfl le_top hm
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hq
  exact (Submodule.Quotient.mk_eq_zero A.range).mp ((Submodule.mem_bot R).mp hq)

/-- Residues of completed forms on a finite module are attained before completion. -/
theorem descend_form [Module.Finite R M] (f : M →ₗ[R] LocalCompletion R) :
    ∃ g : M →ₗ[R] R, ∀ x, Ideal.Quotient.mk (maximalIdeal R) (g x) =
      evalOneₐ (maximalIdeal R) (f x) := by
  classical
  let I := maximalIdeal R
  obtain ⟨m,π,hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨r,z,hz⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian π.ker)
  have hy (i : Fin r) : π (z i) = 0 := LinearMap.mem_ker.mp
    (hz ▸ Submodule.subset_span (Set.mem_range_self i))
  have hlift (n : ℕ) : ∃ v : (Fin m → R) →ₗ[R] R,
      ∀ x, Ideal.Quotient.mk (I^n) (v x) = evalₐ I n (f (π x)) := by
    obtain ⟨v,hv⟩ := Module.projective_lifting_property (Algebra.linearMap R (R ⧸ I^n))
      (((evalₐ I n).toLinearMap.comp f).comp π)
      (show Function.Surjective (Ideal.Quotient.mk (I^n)) from Ideal.Quotient.mk_surjective)
    exact ⟨v, fun x => LinearMap.congr_fun hv x⟩
  choose v hv using hlift
  have hv' (n : ℕ) (hn : 0 < n) (x : Fin m → R) :
      Ideal.Quotient.mk I (v n x) = evalOneₐ I (f (π x)) := by
    rw [← residual hn]
    exact congrArg (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne')) (hv n x)
  let W := (LinearMap.compRight (M := Fin m → R) R (Algebra.linearMap R (R ⧸ I))).ker
  let A : W →ₗ[R] (Fin r → R) :=
    { toFun := fun w i => w.val (z i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let b : Fin r → R := fun i => v 1 (z i)
  have he (n : ℕ) (hn : 0 < n) :
      ∃ w : W, ∀ i, b i - A w i ∈ I ^ n := by
    have hw : v 1 - v n ∈ W := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      change Ideal.Quotient.mk I (v 1 x - v n x) = 0
      rw [map_sub, hv' 1 Nat.one_pos, hv' n hn, sub_self]
    refine ⟨⟨v 1 - v n, hw⟩,fun i => ?_⟩
    change v 1 (z i) - (v 1 (z i) - v n (z i)) ∈ I ^ n
    rw [sub_sub_cancel]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [hv, hy, map_zero, map_zero]
  obtain ⟨w,hw⟩ := solve (M := ↥W) A b he
  let h := v 1 - w.val
  have hk : π.ker ≤ h.ker := by
    rw [← hz]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrFun hw i).symm)
  let e := π.quotKerEquivOfSurjective hπ
  refine ⟨(π.ker.liftQ h hk).comp e.symm.toLinearMap, ?_⟩
  intro x
  obtain ⟨u,rfl⟩ := hπ x
  have heq : e.symm (π u) = Submodule.Quotient.mk u := e.symm_apply_eq.mpr
    (π.quotKerEquivOfSurjective_apply_mk hπ u).symm
  change Ideal.Quotient.mk I ((π.ker.liftQ h hk) (e.symm (π u))) = _
  rw [heq]
  change Ideal.Quotient.mk I (v 1 u - w.val u) = _
  have hw' : Ideal.Quotient.mk I (w.val u) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp w.property) u
  rw [map_sub, hw', sub_zero, hv' 1 Nat.one_pos]


/-- The completion cannot create a new free quotient of a finite module. -/
theorem descend_quotient [Module.Finite R M] {a : ℕ}
    (F : (LocalCompletion R ⊗[R] M) →ₗ[LocalCompletion R] (Fin a → LocalCompletion R))
    (hF : Function.Surjective F) :
    ∃ G : M →ₗ[R] (Fin a → R), Function.Surjective G := by
  let I := maximalIdeal R
  let S := LocalCompletion R
  let f (i : Fin a) : M →ₗ[R] S :=
    (((LinearMap.proj i).comp F).restrictScalars R).comp (TensorProduct.mk R S M 1)
  choose g hg using fun i => descend_form (f i)
  let G := LinearMap.pi g
  have lift (y : S ⊗[R] M) : ∃ x : M,
      ∀ i, Ideal.Quotient.mk I (G x i) = evalOneₐ I (F y i) := by
    induction y using TensorProduct.inductionOn with
    | add u v hu hv =>
      obtain ⟨x,hx⟩ := hu
      obtain ⟨z,hz⟩ := hv
      exact ⟨x+z,fun i => by rw [map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, map_add,
        hx, hz]⟩
    | tmul u v =>
      obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (evalOneₐ I u)
      refine ⟨r • v,fun i => ?_⟩
      have hu : u ⊗ₜ[R] v = u • ((1 : S) ⊗ₜ[R] v) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hu, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        map_mul, map_mul, hr]
      exact congrArg ((evalOneₐ I u) * ·) (hg i v)
  refine ⟨G,LinearMap.range_eq_top.mp (top_unique ?_)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (I := I)
    (IsNoetherian.noetherian _) (ringJacobson_eq_maximalIdeal R).ge
  intro y _
  obtain ⟨z,hz⟩ := hF (fun i => algebraMap R S (y i))
  obtain ⟨x,hx⟩ := lift z
  refine Submodule.mem_sup.mpr ⟨G x, ⟨x,rfl⟩, y - G x, vector_mem ?_, add_sub_cancel ..⟩
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [Pi.sub_apply, map_sub, hx, hz]
  exact sub_self _

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- The reverse implication holds for arbitrary base change. -/
theorem ascend_quotient (S : Type*) [CommRing S] [Algebra R S] {a : ℕ}
    (G : M →ₗ[R] (Fin a → R)) (hG : Function.Surjective G) :
    ∃ F : (S ⊗[R] M) →ₗ[S] (Fin a → S), Function.Surjective F := by
  let E := TensorProduct.piScalarRight R S S (Fin a)
  exact ⟨E.toLinearMap.comp (G.baseChange S),
    E.surjective.comp (LinearMap.baseChange_surjective S hG)⟩

/-- The full set of possible free ranks in a Frobenius twist is unchanged
by completion. No normality or Cohen--Macaulay assumption is needed. -/
theorem quotient_iff {p : ℕ} [ExpChar R p] [ExpChar (LocalCompletion R) p]
    (hf : (frobenius R p).Finite) (e a : ℕ) :
    (∃ F : FrobeniusSpace p e (LocalCompletion R) →ₗ[LocalCompletion R]
      (Fin a → LocalCompletion R), Function.Surjective F) ↔
    (∃ G : FrobeniusSpace p e R →ₗ[R] (Fin a → R), Function.Surjective G) := by
  let : Module.Finite R (FrobeniusSpace p e R) := finite_iterate hf e
  obtain ⟨E,_⟩ := exists_completion_twist_tensor_equiv (maximalIdeal R) p e hf
  constructor
  · rintro ⟨F,hF⟩
    exact descend_quotient (F.comp E.symm.toLinearMap) (hF.comp E.symm.surjective)
  · rintro ⟨G,hG⟩
    obtain ⟨F,hF⟩ := ascend_quotient (LocalCompletion R) G hG
    exact ⟨F.comp E.toLinearMap, hF.comp E.surjective⟩

end FRegularity.PaperFree
