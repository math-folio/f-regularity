module

public import FRegularity.HilbertKunz.FRegPaperHilbertKunzGrowth
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Almost-monotonicity estimate from a dual Frobenius frame

The dual frame gives a surjection onto a space containing a copies of
the image of multiplication by d in R/I. This leaves only a principal
defect in the comparison across all pairs of exponents.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree

variable {R : Type*} [CommRing R] {p e a : ℕ} [Fact p.Prime] [ExpChar R p]

theorem Frame.prime_step [Algebra (ZMod p) R] {d : R} (h : Frame p e a d)
    (I : Ideal R) :
    (a : ℕ∞) * Module.length (ZMod p) (R ⧸ I) ≤
      Module.length (ZMod p) (R ⧸ frobeniusPower p e I) +
      (a : ℕ∞) * Module.length (ZMod p) (R ⧸ (I ⊔ Ideal.span {d})) := by
  classical
  obtain ⟨x,φ,hφ,hx⟩ := h
  let k := ZMod p
  let J := I ⊔ Ideal.span {d}
  let Q := frobeniusPower p e I
  let F₀ : R →ₗ[k] (Fin a → R ⧸ I) :=
    { toFun := fun y i => Ideal.Quotient.mk I (φ i y)
      map_add' := by intro y z; funext i; simp
      map_smul' := by
        intro c y
        funext i
        change Ideal.Quotient.mk I (φ i (c • y)) = c • Ideal.Quotient.mk I (φ i y)
        have hc : algebraMap k R c ^ (p^e) = algebraMap k R c :=
          (map_pow _ _ _).symm.trans (congrArg (algebraMap k R) (ZMod.pow_card_pow c))
        have hi (r w : R) : φ i (r^(p^e) * w) = r * φ i w := hφ i r w
        have hi' : φ i (c • y) = c • φ i y := by
          rw [Algebra.smul_def, ← hc, hi, Algebra.smul_def]
        rw [hi']
        exact map_smul (Ideal.Quotient.mkₐ k I).toLinearMap c (φ i y) }
  let π := (Ideal.Quotient.mkₐ k Q).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : π.ker ≤ F₀.ker := by
    intro y hy
    have hy' : y ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hy
    apply LinearMap.mem_ker.mpr
    funext i
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using
      mem_map_of_mem_frobeniusPower (hφ i) hy'
  let F : (R ⧸ Q) →ₗ[k] (Fin a → R ⧸ I) := π.liftOfSurjective hπ ⟨F₀,hker⟩
  have hIJ : I ≤ J := le_sup_left
  let G := (Ideal.Quotient.factorₐ k hIJ).toLinearMap
  have hs : Function.Surjective G := Ideal.Quotient.factor_surjective hIJ
  have hex (u : G.ker) : ∃ z : R, Ideal.Quotient.mk I (z*d) = u.val := by
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective u.val
    have hw' : w ∈ J := by
      have hz := LinearMap.mem_ker.mp u.property
      rw [← hw] at hz
      exact Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hw'
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add, mul_comm d z] at hw
    exact ⟨z,hw⟩
  let L : (Fin a → G.ker) →ₗ[k] (Fin a → R ⧸ I) :=
    { toFun := fun u i => (u i).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    intro u v huv
    exact funext fun i => Subtype.ext (congrFun huv i)
  have hL (u : Fin a → G.ker) : L u ∈ F.range := by
    choose z hz using fun i => hex (u i)
    refine ⟨π (∑ j, (z j)^(p^e) * x j), ?_⟩
    dsimp only [F]
    rw [LinearMap.equivOfSurjective_apply]
    funext i
    change Ideal.Quotient.mk I (φ i (∑ j, (z j)^(p^e) * x j)) = (u i).val
    have hi (r w : R) : φ i (r^(p^e) * w) = r * φ i w := hφ i r w
    rw [map_sum]
    simp only [hi, hx, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact hz i
  have hsur : Function.Surjective F.rangeRestrict := by
    intro v
    obtain ⟨u,hu⟩ := v.property
    exact ⟨u,Subtype.ext hu⟩
  have hle := (Module.length_le_of_injective (L.codRestrict _ hL)
    (fun _ _ heq => hinj (congrArg Subtype.val heq))).trans
      (Module.length_le_of_surjective F.rangeRestrict hsur)
  rw [Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
  have heq := Module.length_eq_add_of_exact G.ker.subtype G
    G.ker.subtype_injective hs (LinearMap.exact_subtype_ker_map G)
  rw [heq, mul_add]
  exact add_le_add hle le_rfl

theorem Frame.step [IsLocalRing R] {d : R} (h : Frame p e a d) (hr : PrimeResidue R)
    (I : Ideal R) :
    (a : ℕ∞) * Module.length R (R ⧸ I) ≤
      Module.length R (R ⧸ frobeniusPower p e I) +
      (a : ℕ∞) * Module.length R (R ⧸ (I ⊔ Ideal.span {d})) := by
  let : CharP R p := (expChar_prime_iff R (Fact.out : p.Prime)).mp inferInstance
  let : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  have hle := h.prime_step I
  rwa [hr.length (ZMod p) _, hr.length (ZMod p) _, hr.length (ZMod p) _] at hle

end FRegularity.PaperFree
