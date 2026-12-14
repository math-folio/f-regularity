module

public import FRegularity.Foundations.FRegularWeak
public import Mathlib.RingTheory.Localization.Ideal

/-!
# Obstructions to strong Frobenius regularity from localization

In a domain, if `x` enters the tight closure of `I` after inverting `t`, a
nonzero tight closure witness may obstruct every Frobenius splitting of `R`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p]

/-- Strong Frobenius regularity in the splitting formulation for a domain. -/
@[expose] def StronglyFRegular (p : ℕ) (R : Type u) [CommRing R] [ExpChar R p] : Prop :=
  ∀ d : R, d ≠ 0 → ∃ e : ℕ, 0 < e ∧ ∃ φ : R →+ R,
    IsFrobeniusInverseLinear p e φ ∧ φ d = 1

/-- An inverse-linear map with a prescribed value is a linear map with that
value from the source whose scalar action is restricted along Frobenius. -/
theorem exists_frobeniusInverseLinear_iff_exists_linearMap {M : Type v}
    [AddCommGroup M] [Module R M] {e : ℕ} {x : R} {y : M} :
    (∃ φ : R →+ M, IsFrobeniusInverseLinear p e φ ∧ φ x = y) ↔
    ∃ φ : @LinearMap R R _ _ (RingHom.id R) R M _ _
        (Module.compHom R (iterateFrobenius R p e)) _, φ x = y :=
  let twisted := Module.compHom R (iterateFrobenius R p e)
  ⟨fun ⟨φ, hφ, hy⟩ => ⟨@LinearMap.mk R R _ _ (RingHom.id R) R M _ _ twisted _
      φ.toAddHom hφ, hy⟩,
    fun ⟨φ, hy⟩ => ⟨@LinearMap.toAddMonoidHom R R R M _ _ _ _ twisted _ _ φ,
      fun r h => @LinearMap.map_smul R R M _ _ _ twisted _ φ r h, hy⟩⟩

/-- A Frobenius power membership after clearing denominators obstructs a splitting
whenever no power of `t` sends `x` into `I`. -/
theorem no_splitting_of_pow_mul_mem_frobeniusPower {I : Ideal R} {t δ x : R} {e : ℕ}
    (nonmem : ∀ n : ℕ, t ^ n * x ∉ I)
    (membership : ∃ n : ℕ, t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I)
    {φ : R →+ R} (hφ : IsFrobeniusInverseLinear p e φ) : φ δ ≠ 1 := by
  exact
    fun hδ =>
      let ⟨n, hn⟩ := membership
      have hle : n ≤ n * p ^ e := Nat.le_mul_of_pos_right n (expChar_pow_pos R p e)
      have hexp : t ^ (n * p ^ e) = t ^ (n * p ^ e - n) * t ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hmul : (t ^ n * x) ^ (p ^ e) * δ =
          t ^ (n * p ^ e - n) * (t ^ n * δ * x ^ (p ^ e)) := by
        simp only [mul_pow, ← pow_mul, hexp, mul_assoc, mul_left_comm, mul_comm]
      have hin : (t ^ n * x) ^ (p ^ e) * δ ∈ frobeniusPower p e I :=
        hmul ▸ (frobeniusPower p e I).mul_mem_left _ hn
      have himage : φ ((t ^ n * x) ^ (p ^ e) * δ) ∈ I := by
        simpa only [Algebra.algebraMap_self, Ideal.map_id] using
          mem_map_of_mem_frobeniusPower hφ hin
      have heval : φ ((t ^ n * x) ^ (p ^ e) * δ) = t ^ n * x := by
        simpa [hδ] using hφ (t ^ n * x) δ
      nonmem n (heval ▸ himage)

/-- If the cleared membership holds at every positive exponent, `δ` witnesses
the failure of strong Frobenius regularity. -/
theorem not_stronglyFRegular_of_pow_mul_mem_frobeniusPower [IsDomain R]
    {I : Ideal R} {t δ x : R} (hδ : δ ≠ 0)
    (nonmem : ∀ n : ℕ, t ^ n * x ∉ I)
    (membership : ∀ e : ℕ, 0 < e → ∃ n : ℕ,
      t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) : ¬ StronglyFRegular p R :=
  fun h =>
    let ⟨e, he, φ, hφ, hsplit⟩ := h δ hδ
    no_splitting_of_pow_mul_mem_frobeniusPower nonmem (membership e he) (φ := φ) hφ hsplit

section Localization

variable {S : Type v} [CommRing S] [Algebra R S] [ExpChar S p] {t : R}
  [IsLocalization (Submonoid.powers t) S]

private theorem algebraMap_mem_map_iff_exists_pow_mul_mem {I : Ideal R} {z : R} :
    algebraMap R S z ∈ I.map (algebraMap R S) ↔ ∃ n : ℕ, t ^ n * z ∈ I :=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers t) S I z).trans
    ⟨fun ⟨_, ⟨n, rfl⟩, hm⟩ => ⟨n, hm⟩,
      fun ⟨n, hn⟩ => ⟨t ^ n, ⟨n, rfl⟩, hn⟩⟩

/-- Frobenius power membership on the principal open set is equivalent to
membership after multiplication by a power of the inverted element. -/
theorem algebraMap_mul_pow_mem_frobeniusPower_iff {I : Ideal R} {δ x : R} {e : ℕ} :
    algebraMap R S δ * (algebraMap R S x) ^ (p ^ e) ∈
      frobeniusPower p e (I.map (algebraMap R S)) ↔
      ∃ n : ℕ, t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I := by
  exact
    let f := algebraMap R S
    have hmap : (frobeniusPower p e I).map f = frobeniusPower p e (I.map f) :=
      calc
        (frobeniusPower p e I).map f = I.map (f.comp (iterateFrobenius R p e)) :=
          Ideal.map_map _ _
        _ = I.map ((iterateFrobenius S p e).comp f) :=
          congrArg I.map (f.iterateFrobenius_comm p e)
        _ = frobeniusPower p e (I.map f) := (Ideal.map_map _ _).symm
    by
      simpa only [← hmap, ← map_pow, ← map_mul, mul_assoc, f] using
        (algebraMap_mem_map_iff_exists_pow_mul_mem (S := S) (t := t)
          (I := frobeniusPower p e I) (z := δ * x ^ (p ^ e)))

/-- A fixed nonzero witness for Frobenius power membership on the principal
open set obstructs strong Frobenius regularity of the original domain. -/
theorem not_stronglyFRegular_of_localization [IsDomain R]
    (t : R) [IsLocalization (Submonoid.powers t) S] {I : Ideal R} {δ x : R} (hδ : δ ≠ 0)
    (nonmem : algebraMap R S x ∉ I.map (algebraMap R S))
    (membership : ∀ e : ℕ, 0 < e → algebraMap R S δ * (algebraMap R S x) ^ (p ^ e) ∈
      frobeniusPower p e (I.map (algebraMap R S))) : ¬ StronglyFRegular p R :=
  not_stronglyFRegular_of_pow_mul_mem_frobeniusPower hδ
    (fun n hn => nonmem ((algebraMap_mem_map_iff_exists_pow_mul_mem (t := t)).mpr ⟨n, hn⟩))
    (fun e he => (algebraMap_mul_pow_mem_frobeniusPower_iff (t := t)).mp (membership e he))

/-- The same cleared memberships put the image of `x` in the tight closure
of the extended ideal, outside the extended ideal itself. -/
theorem tightClosureWitness_away_of_pow_mul_mem_frobeniusPower [IsDomain R]
    {I : Ideal R} {δ x : R} (ht : t ≠ 0) (hδ : δ ≠ 0)
    (nonmem : ∀ n : ℕ, t ^ n * x ∉ I)
    (membership : ∀ e : ℕ, 0 < e → ∃ n : ℕ,
      t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) :
    memTightClosure p (I.map (algebraMap R S)) (algebraMap R S x) ∧
      algebraMap R S x ∉ I.map (algebraMap R S) :=
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  ⟨⟨algebraMap R S δ, fun h => hδ (hinj (h.trans (map_zero _).symm)),
    1, fun e he => (algebraMap_mul_pow_mem_frobeniusPower_iff (t := t)).mpr (membership e he)⟩,
    fun hx =>
      let ⟨n, hn⟩ := (algebraMap_mem_map_iff_exists_pow_mul_mem (t := t)).mp hx
      nonmem n hn⟩

/-- The cleared memberships and nonmembership obstruct weak Frobenius
regularity of the principal localization. -/
theorem not_weaklyFRegular_away_of_pow_mul_mem_frobeniusPower [IsDomain R]
    {I : Ideal R} {δ x : R} (ht : t ≠ 0) (hδ : δ ≠ 0)
    (nonmem : ∀ n : ℕ, t ^ n * x ∉ I)
    (membership : ∀ e : ℕ, 0 < e → ∃ n : ℕ,
      t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) : ¬ WeaklyFRegular p S :=
  fun h =>
    let ⟨hx, hnot⟩ := tightClosureWitness_away_of_pow_mul_mem_frobeniusPower (S := S)
      ht hδ nonmem membership
    hnot (h _ _ hx)

end Localization

end FRegularity
