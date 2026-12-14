module

public import FRegularity.TestIdeals.FRegPaperTestsExact
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace FRegularity.PaperTests

universe u
variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p]

/-- Existence of a surjection onto a free summand of the specified rank. -/
@[expose] def HasFrobeniusQuotient (p e : ℕ) (R : Type u) [CommRing R] [ExpChar R p]
    (a : ℕ) : Prop :=
  ∃ F : FrobeniusSpace p e R →ₗ[R] (Fin a → R), Function.Surjective F

/-- If every class modulo a compatible ideal has a fixed list of (b)
Frobenius generators, reduction modulo the maximal ideal bounds the splitting
rank by (b). -/
theorem frobeniusQuotient_rank_le_of_generation [IsLocalRing R]
    {e a b : ℕ} (he : 0<e) {P : Ideal R}
    (hP : P≤IsLocalRing.maximalIdeal R) (hc : Compatible p P) (g : Fin b → R)
    (hgen : ∀ x : R, ∃ c : Fin b → R, x - ∑ j, c j ^ (p^e) * g j ∈ P)
    (h : HasFrobeniusQuotient p e R a) : a≤b := by
  classical
  obtain ⟨F,hF⟩ := h
  let k := IsLocalRing.ResidueField R
  let ρ := IsLocalRing.residue R
  let v (j : Fin b) : Fin a → k := fun i => ρ (F (pushF p e (g j)) i)
  let L : (Fin b → k) →ₗ[k] (Fin a → k) :=
    ∑ j : Fin b, (LinearMap.toSpanSingleton k _ (v j)).comp (LinearMap.proj j)
  have hL : Function.Surjective L := by
    intro w
    let w' : Fin a → R := fun i => (IsLocalRing.residue_surjective (R := R) (w i)).choose
    have hw' (i : Fin a) : ρ (w' i)=w i :=
      (IsLocalRing.residue_surjective (R := R) (w i)).choose_spec
    obtain ⟨x,hx⟩ := hF w'
    have hxx : F (pushF p e (x:R))=w' := hx
    obtain ⟨c,hc'⟩ := hgen (x:R)
    refine ⟨fun j => ρ (c j), ?_⟩
    funext i
    let φ : R →+ R := ((LinearMap.proj i).comp F).toAddMonoidHom.comp (pushF p e)
    have hp : IsFrobeniusInverseLinear p e φ := by
      intro r y
      change F (pushF p e (r^(p^e)*y)) i = r * F (pushF p e y) i
      rw [pushF_smul, map_smul]
      rfl
    have hm := hP (hc e he φ hp _ hc')
    have hzero := (IsLocalRing.residue_eq_zero_iff _).mpr hm
    rw [map_sub, map_sub, sub_eq_zero] at hzero
    have hev (j : Fin b) : φ (c j ^ (p^e) * g j) = c j * φ (g j) := hp (c j) (g j)
    have hsum : ρ (φ (x:R)) = ∑ j, ρ (c j) * ρ (φ (g j)) := by
      rw [hzero, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hev, map_mul]
    have hleft : ρ (φ (x:R))=w i := by
      change ρ (F (pushF p e (x:R)) i) = _
      rw [hxx, hw']
    rw [hleft] at hsum
    change (L (fun j => ρ (c j))) i = w i
    simpa [L, v, φ, LinearMap.sum_apply] using hsum.symm
  have hle := LinearMap.finrank_le_finrank_of_surjective hL
  simpa only [Module.finrank_fin_fun] using hle

theorem frobeniusQuotient_rank_at_least_of_sections (e : ℕ) (t : R)
    (sect : ∀ j<p^e, ∃ ψ : R →+ R, IsFrobeniusInverseLinear p e ψ ∧
      ∀ i<p^e, ψ (t^i) = if i=j then 1 else 0) :
    HasFrobeniusQuotient p e R (p^e) := by
  obtain ⟨F,G,h⟩ := split_frobeniusSpace_of_traceSections e t sect
  exact ⟨F,fun w => ⟨G w, DFunLike.congr_fun h w⟩⟩

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.frobeniusQuotient_rank_le_of_generation

