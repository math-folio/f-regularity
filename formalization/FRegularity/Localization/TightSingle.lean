module

public import FRegularity.Foundations.FRegularity

/-!
# Tight closure at a single element

We use actual ideals on both sides. The unconditional counterexample uses
the interpolation ring. The separate denominator criterion matches the
quantifiers of the two-cone construction, without presupposing weak regularity.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

variable {R : Type} [CommRing R] [IsDomain R] (p : ℕ) [ExpChar R p]

/-- The ideal with the usual eventual, fixed-coefficient membership predicate. -/
@[expose] def tightIdeal (I : Ideal R) : Ideal R where
  carrier := {z | memTightClosure p I z}
  zero_mem' := memTightClosure_of_mem I.zero_mem
  add_mem' := fun {x y} hx hy =>
    let ⟨c, hc, a, ha⟩ := (show memTightClosure p I x from hx)
    let ⟨d, hd, b, hb⟩ := (show memTightClosure p I y from hy)
    ⟨c*d, mul_ne_zero hc hd, max a b, fun e he =>
      let J := frobeniusPower p e I
      have h := J.add_mem (J.mul_mem_left d (ha e (le_trans (le_max_left _ _) he)))
        (J.mul_mem_left c (hb e (le_trans (le_max_right _ _) he)))
      by simpa only [add_pow_expChar_pow, mul_add, mul_left_comm d c, mul_assoc, J] using h⟩
  smul_mem' := fun r x hx =>
    let ⟨c, hc, a, ha⟩ := (show memTightClosure p I x from hx)
    ⟨c, hc, a, fun e he => by
      simpa only [smul_eq_mul, mul_pow, mul_left_comm (r ^ (p ^ e)) c] using
        (frobeniusPower p e I).mul_mem_left (r ^ (p ^ e)) (ha e he)⟩

variable {S : Type} [CommRing S] [IsDomain S] [Algebra R S] [ExpChar S p]
  {f : R} [IsLocalization.Away f S]

/-- A fixed coefficient remains nonzero, and the denominator may depend on e. -/
theorem map_tightIdeal_le (hf : f ≠ 0) (I : Ideal R) :
    (tightIdeal p I).map (algebraMap R S) ≤ tightIdeal p (I.map (algebraMap R S)) :=
  Ideal.map_le_iff_le_comap.mpr fun x hx =>
    let ⟨c, hc, a, ha⟩ := (show memTightClosure p I x from hx)
    have hinj := IsLocalization.injective (M := Submonoid.powers f) S
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
    ⟨algebraMap R S c, fun h => hc (hinj (h.trans (map_zero _).symm)), a,
      fun e he => (algebraMap_mul_pow_mem_frobeniusPower_iff (t := f)).mpr
        ⟨0, by simpa only [pow_zero, one_mul] using ha e he⟩⟩

/-- Equations (1) and (2) imply strict containment. No regularity of R is required. -/
theorem strict_of_denominators {c₀ g : R} {I : Ideal R} (hf : f ≠ 0) (hc₀ : c₀ ≠ 0)
    (upper : ∀ e : ℕ, let q := p ^ e
      c₀ * f ^ (q ^ 2 + 1) * g ^ q ∈ frobeniusPower p e I)
    (lower : ∀ N : ℕ, ∀ c : R, c ≠ 0 → ∃ a : ℕ, ∀ e ≥ a,
      c * f ^ (N * p ^ e) * g ^ (p ^ e) ∉ frobeniusPower p e I) :
    (tightIdeal p I).map (algebraMap R S) < tightIdeal p (I.map (algebraMap R S)) :=
  have hinj := IsLocalization.injective (M := Submonoid.powers f) S
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  have mem : algebraMap R S g ∈ tightIdeal p (I.map (algebraMap R S)) :=
    ⟨algebraMap R S c₀, fun h => hc₀ (hinj (h.trans (map_zero _).symm)), 0,
      fun e _ => (algebraMap_mul_pow_mem_frobeniusPower_iff (t := f)).mpr
        ⟨(p ^ e) ^ 2 + 1, by simpa only [mul_comm c₀ (f ^ _)] using upper e⟩⟩
  lt_of_le_not_ge (map_tightIdeal_le p hf I) fun rev =>
    let ⟨_, ⟨N, rfl⟩, hm⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers f) S
        (tightIdeal p I) g).mp (rev mem)
    let ⟨c, hc, a, ha⟩ := (show memTightClosure p I (f ^ N * g) from hm)
    let ⟨b, hb⟩ := lower N c hc
    hb (max a b) (le_max_right _ _) (by
      simpa only [pow_mul, mul_pow, mul_assoc] using ha (max a b) (le_max_left _ _))

/-- Brenner, Problem 8.2, in each prime characteristic. -/
theorem singleElementCounterexample [Fact p.Prime] :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsNoetherianRing A)
      (_ : IsLocalRing A) (_ : ExpChar A p), CharP A p ∧
      (∃ f : ZMod p →+* A, f.EssFiniteType) ∧
      ∃ (t x : A) (I : Ideal A), t ≠ 0 ∧
      ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T) (_ : IsLocalization.Away t T)
        (_ : IsDomain T) (_ : ExpChar T p),
        algebraMap A T x ∈ tightIdeal p (I.map (algebraMap A T)) ∧
        algebraMap A T x ∉ (tightIdeal p I).map (algebraMap A T) :=
  let ⟨A, ca, da, na, la, ea, ch, fin, _, eqI, _, _, t, _, x, I, ht, _, _,
    T, ct, alg, loc, et, _, mem, non⟩ := counterexample p
  have eq : tightIdeal p I = I := Ideal.ext (eqI I)
  have dt : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers t) T (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  ⟨A, ca, da, na, la, ea, ch, fin, t, x, I, ht, T, ct, alg, loc, dt, et, mem,
    fun h => non (eq ▸ h)⟩

end FRegularity
