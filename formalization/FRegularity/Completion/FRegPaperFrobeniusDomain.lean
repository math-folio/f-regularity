module

public import FRegularity.TestIdeals.FRegPaperTraceFree
public import FRegularity.Completion.FRegPaperCompletedWitness

/-!
# Integral domains from one principal open and normalized Frobenius operators

The principal open need not itself be local or known in advance to be a domain.
For a zero product, freeness of Frobenius and general Krull intersection on
the open give complementary annihilators whose sum contains a power of the
denominator. Sending this power to 1 modulo arbitrarily deep parameter
ideals then shows that one of the two factors must vanish in the local ring.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity
open IsLocalRing
open scoped nonZeroDivisors

variable {p : ℕ} {R : Type*} [CommRing R]

theorem IsFrobeniusInverseLinear.annihilator {V : Type*} [AddCommGroup V] [Module R V]
    (hp : 0 < p) {e : ℕ} {φ : R →+ V} (hφ : IsFrobeniusInverseLinear p e φ)
    {b x : R} (hb : b * x = 0) : b • φ x = 0 := by
  rw [← hφ]
  have h : b ^ (p ^ e) * x = 0 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos hp e).ne'
    rw [hn, pow_succ, mul_assoc, hb, mul_zero]
  rw [h, map_zero]

/-- Noetherian and free twists force complementary annihilators, even
before any local or domain hypothesis. -/
theorem complementary_annihilators [IsNoetherianRing R] [Fact p.Prime] [ExpChar R p]
    (hf : ∀ e : ℕ, Module.Free R (FrobeniusSpace p e R))
    {a b : R} (hab : a * b = 0) : ∃ r : R, b * r = 0 ∧ a * r = a := by
  let J : Ideal R := {
    carrier := {x | b * x = 0}
    zero_mem' := mul_zero _
    add_mem' := fun {x y} hx hy => (mul_add b x y).trans ((congrArg₂ (·+·) hx hy).trans (zero_add _))
    smul_mem' := fun c x hx => (mul_left_comm b c x).trans
      ((congrArg (c * ·) hx).trans (mul_zero _)) }
  have hp : p.Prime := Fact.out
  have hle (e : ℕ) : traceValues p e a ≤ J := by
    intro y hy
    obtain ⟨φ,hφ,rfl⟩ := mem_traceValues.mp hy
    exact hφ.annihilator hp.pos (show b * a = 0 by rw [mul_comm, hab])
  have ha : a ∈ (⨅ i : ℕ, J ^ i • ⊤ : Submodule R R) := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    let := hf i
    have hi : i ≤ p ^ i := (Nat.lt_two_pow_self (n := i)).le.trans
      (Nat.pow_le_pow_left hp.two_le i)
    exact Ideal.pow_le_pow_right hi
      (Ideal.pow_right_mono (hle i) _ (mem_traceValues_pow_of_free i a))
  obtain ⟨r,hr⟩ := (J.mem_iInf_smul_pow_eq_bot_iff a).mp ha
  exact ⟨r, r.property, (mul_comm a (r : R)).trans hr⟩

/-- Clearing the denominator uses its regularity, not an assumption that
the local ring or the open is a domain. -/
theorem complementary_annihilators_away [Fact p.Prime]
    {δ : R} (hδ : δ ∈ R⁰)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away δ S]
    [IsNoetherianRing S] [ExpChar S p]
    (hf : ∀ e : ℕ, Module.Free S (FrobeniusSpace p e S))
    {a b : R} (hab : a * b = 0) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ c d : R, b * c = 0 ∧ a * d = 0 ∧ c + d = δ ^ ℓ := by
  have hinj := IsLocalization.injective S (Submonoid.powers_le.mpr hδ)
  have hab' : algebraMap R S a * algebraMap R S b = 0 := by rw [← map_mul, hab, map_zero]
  obtain ⟨r,hr₁,hr₂⟩ := complementary_annihilators hf hab'
  obtain ⟨n,z,hz⟩ := IsLocalization.Away.surj δ r
  have h₁ : b * z = 0 := hinj (by rw [map_mul, map_zero, ← hz, ← mul_assoc, hr₁, zero_mul])
  have h₂ : a * z = a * δ ^ n := hinj (by
    rw [map_mul, map_mul, map_pow, ← hz, ← mul_assoc, hr₂])
  refine ⟨n+1, Nat.succ_pos n, z * δ, (δ ^ n - z) * δ, ?_, ?_, ?_⟩
  · rw [← mul_assoc, h₁, zero_mul]
  · rw [← mul_assoc, mul_sub, h₂, sub_self, zero_mul]
  · rw [← add_mul, add_sub_cancel, pow_succ]

/-- If a sum of two annihilators maps to 1 in a quotient, one of the
two original factors already vanishes there, by locality. -/
theorem annihilator_or_mem [IsLocalRing R] (hp : 0 < p)
    {J : Ideal R} {a b c d : R} (hbc : b * c = 0) (had : a * d = 0)
    {e : ℕ} {φ : R →+ (R ⧸ J)} (hφ : IsFrobeniusInverseLinear p e φ)
    (h : φ (c + d) = 1) : b ∈ J ∨ a ∈ J := by
  rw [map_add] at h
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (φ c)
  have hy : Ideal.Quotient.mk J (1 - x) = φ d := by
    rw [map_sub, map_one, hx]
    exact sub_eq_of_eq_add' h.symm
  rcases isUnit_or_isUnit_one_sub_self x with hu | hu
  · left
    have hu' : IsUnit (φ c) := hx ▸ hu.map (Ideal.Quotient.mk J)
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (hu'.mul_left_eq_zero.mp (hφ.annihilator hp hbc))
  · right
    have hu' : IsUnit (φ d) := hy ▸ hu.map (Ideal.Quotient.mk J)
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (hu'.mul_left_eq_zero.mp (hφ.annihilator hp had))

/-- Domain criterion requiring only the stated normalized operators on
the original local ring and free Frobenius on a principal open. -/
theorem isDomain_of_free_open_of_approximations [IsNoetherianRing R] [IsLocalRing R]
    [Fact p.Prime] {δ t : R} (hδ : δ ∈ R⁰) (ht : t ∈ maximalIdeal R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away δ S] [ExpChar S p]
    (hf : ∀ e : ℕ, Module.Free S (FrobeniusSpace p e S))
    (happ : ∀ ℓ n : ℕ, 0 < ℓ → 0 < n → ∃ e : ℕ,
      ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R)^n),
        IsFrobeniusInverseLinear p e φ ∧ φ (δ^ℓ) = 1) : IsDomain R := by
  have : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers δ) S inferInstance
  refine (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr ⟨⟨?_⟩,inferInstance⟩
  intro a b hab
  obtain ⟨ℓ,hℓ,c,d,hc,hd,hsum⟩ := complementary_annihilators_away hδ S hf hab
  let I := (Ideal.span {t} : Ideal R)
  have he : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have hsep (y : R) (hy : y ≠ 0) : ∃ n : ℕ, y ∉ I ^ n := by
    by_contra! h
    apply hy
    apply Ideal.mem_bot.mp
    rw [← I.iInf_pow_eq_bot_of_isLocalRing he]
    exact (Submodule.mem_iInf _).mpr h
  by_contra! h
  obtain ⟨i,hi⟩ := hsep a h.1
  obtain ⟨j,hj⟩ := hsep b h.2
  obtain ⟨e,φ,hφ,h1⟩ := happ ℓ (i+j+1) hℓ (Nat.succ_pos _)
  rw [← hsum] at h1
  rcases annihilator_or_mem (Fact.out : p.Prime).pos hc hd hφ h1 with h' | h'
  · exact hj (Ideal.pow_le_pow_right (by omega : j ≤ i+j+1) h')
  · exact hi (Ideal.pow_le_pow_right (by omega : i ≤ i+j+1) h')

end FRegularity
