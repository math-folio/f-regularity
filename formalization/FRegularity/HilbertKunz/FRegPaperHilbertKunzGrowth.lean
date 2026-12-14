module

public import FRegularity.HilbertKunz.FRegPaperDualFrame
public import FRegularity.Construction.FRegPaperPrimeResidue

/-!
# A direct lower bound on Hilbert--Kunz differences

A dual frame with fixed multiplier d gives independent residue-field
vectors in the Frobenius-power quotient after any exponent at which
the corresponding multiplier times the element survives.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open IsLocalRing

variable {R : Type*} [CommRing R] {p e a : ℕ} [Fact p.Prime] [ExpChar R p]

/-- A frame of size a gives at least a dimensions over the prime field.
This statement does not require the ideals to have finite colength. -/
theorem Frame.prime_length_le [Algebra (ZMod p) R] {d : R} (h : Frame p e a d)
    {U V : Ideal R} (hUV : U ≤ V) {z : R} (hz : z ∈ V) (hd : d * z ∉ U) :
    (a : ℕ∞) + Module.length (ZMod p) (R ⧸ frobeniusPower p e V) ≤
      Module.length (ZMod p) (R ⧸ frobeniusPower p e U) := by
  classical
  obtain ⟨x,φ,hφ,hx⟩ := h
  let I := frobeniusPower p e U
  let J := frobeniusPower p e V
  let k := ZMod p
  let y (i : Fin a) := z ^ (p^e) * x i
  let L : (Fin a → k) →ₗ[k] R :=
    ∑ i : Fin a, (LinearMap.toSpanSingleton k R (y i)).comp (LinearMap.proj i)
  have heval (c : Fin a → k) (i : Fin a) :
      φ i (L c) = algebraMap k R (c i) * (d * z) := by
    have he (j : Fin a) :
        φ i (c j • y j) = algebraMap k R (c j) * (z * (if i = j then d else 0)) := by
      have hc : algebraMap k R (c j) ^ (p ^ e) = algebraMap k R (c j) :=
        (map_pow _ _ _).symm.trans (congrArg (algebraMap k R) (ZMod.pow_card_pow (c j)))
      have hi (r w : R) : φ i (r^(p^e) * w) = r * φ i w := hφ i r w
      rw [Algebra.smul_def, ← hc, hi, hc]
      change _ * φ i (z ^ (p^e) * x j) = _
      rw [hi, hx]
    have heq : L c = ∑ j, c j • y j := by simp [L, LinearMap.sum_apply]
    rw [heq, map_sum]
    simp only [he, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm z d]
  let F := (Ideal.Quotient.mkₐ k I).toLinearMap.comp L
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro c hc
    have hmem : L c ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hc
    funext i
    change c i = 0
    by_contra hne
    have hmem' : φ i (L c) ∈ U := by
      simpa only [Algebra.algebraMap_self, Ideal.map_id] using
        mem_map_of_mem_frobeniusPower (hφ i) hmem
    rw [heval] at hmem'
    exact hd ((U.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hne).map (algebraMap k R))).mp hmem')
  have hIJ : I ≤ J := Ideal.map_mono hUV
  let G := (Ideal.Quotient.factorₐ k hIJ).toLinearMap
  have hG : Function.Surjective G := Ideal.Quotient.factor_surjective hIJ
  have hker (c : Fin a → k) : F c ∈ G.ker := by
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I (L c)) = 0
    rw [Ideal.Quotient.factor_mk]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have heq : L c = ∑ j, c j • y j := by simp [L, LinearMap.sum_apply]
    rw [heq]
    apply J.sum_mem
    intro j _
    rw [Algebra.smul_def]
    exact J.mul_mem_left _ (J.mul_mem_right (x j) (Ideal.mem_map_of_mem (iterateFrobenius R p e) hz))
  have hlen : (a : ℕ∞) ≤ Module.length k G.ker := by
    have hle := Module.length_le_of_injective (F.codRestrict _ hker)
      (fun _ _ hxy => hinj (congrArg Subtype.val hxy))
    rwa [Module.length_eq_finrank k (Fin a → k), Module.finrank_fin_fun] at hle
  have hsum := Module.length_eq_add_of_exact G.ker.subtype G
    G.ker.subtype_injective hG (LinearMap.exact_subtype_ker_map G)
  exact (add_le_add_left hlen _).trans_eq hsum.symm


section Local
variable [IsLocalRing R]

/-- Over a local ring with prime residue field the vector count is a
lower bound on the difference of module lengths. -/
theorem Frame.length_le {d : R} (h : Frame p e a d) (hr : PrimeResidue R)
    {U V : Ideal R} (hUV : U ≤ V) {z : R} (hz : z ∈ V) (hd : d * z ∉ U) :
    (a : ℕ∞) + Module.length R (R ⧸ frobeniusPower p e V) ≤
      Module.length R (R ⧸ frobeniusPower p e U) := by
  let : CharP R p := (expChar_prime_iff R (Fact.out : p.Prime)).mp inferInstance
  let : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  have hle := h.prime_length_le hUV hz hd
  rwa [hr.length (ZMod p) _, hr.length (ZMod p) _] at hle

/-- Colength of a Frobenius power. -/
def frobeniusColength (p : ℕ) [ExpChar R p] (I : Ideal R) (e : ℕ) : ℕ∞ :=
  Module.length R (R ⧸ frobeniusPower p e I)

/-- Weak F-regularity supplies the starting exponent. No convergence
or finiteness of the colengths is needed in this extended-natural version. -/
theorem frame_growth (hr : PrimeResidue R) (hw : WeaklyFRegular p R)
    (hF : ∃ d : R, d ≠ 0 ∧ ∀ e : ℕ, Frame p e ((p ^ e) ^ 4) d)
    {U V : Ideal R} (hUV : U < V) :
    ∃ m : ℕ, ∀ n : ℕ, (↑((p ^ n) ^ 4) : ℕ∞) + frobeniusColength p V (n+m) ≤
      frobeniusColength p U (n+m) := by
  obtain ⟨d,hd,hF⟩ := hF
  obtain ⟨z,hz,hout⟩ := IsConcreteLE.exists_of_lt hUV
  have hex : ∃ m : ℕ, d * z ^ (p^m) ∉ frobeniusPower p m U := by
    by_contra! h
    exact hout (hw _ _ ⟨d,hd,0,fun i _ => h i⟩)
  obtain ⟨m,hm⟩ := hex
  refine ⟨m,fun n => ?_⟩
  have hz' : z ^ (p^m) ∈ frobeniusPower p m V :=
    Ideal.mem_map_of_mem (iterateFrobenius R p m) hz
  have hle : frobeniusPower p m U ≤ frobeniusPower p m V := Ideal.map_mono hUV.le
  have hb := (hF n).length_le hr hle hz' hm
  have hcomp (I : Ideal R) :
      frobeniusPower p n (frobeniusPower p m I) = frobeniusPower p (n+m) I := by
    simp only [frobeniusPower, Ideal.map_map, ← iterateFrobenius_add]
  rw [hcomp V, hcomp U] at hb
  exact hb

variable [IsNoetherianRing R]

theorem PrimeResidue.frobeniusColength_finite (hr : PrimeResidue R)
    {U : Ideal R} (hU : maximalIdeal R ≤ U.radical) (n : ℕ) :
    frobeniusColength p U n ≠ ⊤ := by
  apply hr.finite_colength (p := p)
  intro x hx
  obtain ⟨j,hj⟩ := hU hx
  refine ⟨j * p^n, ?_⟩
  rw [pow_mul]
  exact Ideal.mem_map_of_mem (iterateFrobenius R p n) hj

/-- When U contains a power of the maximal ideal, every term is finite.
For k=m+n this gives a uniform positive lower bound p^(-4m) after
normalization by (p^k)^4. -/
theorem frame_growth_nat (hr : PrimeResidue R) (hw : WeaklyFRegular p R)
    (hF : ∃ d : R, d ≠ 0 ∧ ∀ e : ℕ, Frame p e ((p ^ e) ^ 4) d)
    {U V : Ideal R} (hU : maximalIdeal R ≤ U.radical) (hUV : U < V) :
    ∃ m : ℕ, ∀ n : ℕ, (p ^ n) ^ 4 + (frobeniusColength p V (n+m)).toNat ≤
      (frobeniusColength p U (n+m)).toNat := by
  obtain ⟨m,hm⟩ := frame_growth hr hw hF hUV
  refine ⟨m,fun n => ?_⟩
  have h₁ := hr.frobeniusColength_finite (p := p) hU (n+m)
  have h₂ := hr.frobeniusColength_finite (p := p)
    (hU.trans (Ideal.radical_mono hUV.le)) (n+m)
  apply (Nat.cast_le (α := ℕ∞)).mp
  rw [Nat.cast_add, ENat.natCast_toNat h₁, ENat.natCast_toNat h₂]
  exact hm n

end Local
end FRegularity.PaperFree
