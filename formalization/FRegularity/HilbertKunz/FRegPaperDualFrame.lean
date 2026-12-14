module

public import FRegularity.Completion.FRegPaperCompletedDomain
public import FRegularity.TestIdeals.FRegPaperTestsExact

/-!
# Frobenius dual frames with a fixed multiplier

A size-b dual frame in exponent one with nonzero multiplier d gives a
size-b^e frame with the *same* multiplier d² for every e. This is weaker
than a free summand and can hold even when the F-signature vanishes.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open IsLocalRing CompletedTwist

variable {R S : Type*} [CommRing R] [CommRing S] {p e a : ℕ} {d : R}

/-- Inverse-linear forms with diagonal evaluation matrix d times the identity. -/
def Frame (p e a : ℕ) (d : R) : Prop :=
  ∃ (x : Fin a → R) (φ : Fin a → R →+ R),
    (∀ i, IsFrobeniusInverseLinear p e (φ i)) ∧
    ∀ i j, φ i (x j) = if i = j then d else 0

theorem Frame.ringEquiv (h : Frame p e a d) (g : R ≃+* S) :
    Frame p e a (g d) := by
  obtain ⟨x,φ,hφ,hx⟩ := h
  let ψ (i : Fin a) := g.toAddMonoidHom.comp ((φ i).comp g.symm.toAddMonoidHom)
  refine ⟨g ∘ x,ψ,fun i r y => ?_,fun i j => ?_⟩
  · change g (φ i (g.symm (r ^ (p ^ e) * y))) = r * g (φ i (g.symm y))
    rw [map_mul, map_pow, hφ, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]
  · change g (φ i (g.symm (g (x j)))) = _
    rw [RingEquiv.symm_apply_apply, hx, apply_ite g, map_zero]

theorem Frame.localization [ExpChar R p] [Algebra R S]
    (h : Frame p e a d) (M : Submonoid R) [IsLocalization M S] :
    Frame p e a (algebraMap R S d) := by
  obtain ⟨x,φ,hφ,hx⟩ := h
  refine ⟨algebraMap R S ∘ x,
    fun i => localizeFrobeniusInverseLinear (M := M) (S := S) (hφ i),
    fun i => isFrobeniusInverseLinear_localize (hφ i),fun i j => ?_⟩
  rw [Function.comp_apply, localizeFrobeniusInverseLinear_algebraMap, hx,
    apply_ite (algebraMap R S), map_zero]

theorem Frame.localization_one [ExpChar R p] [Algebra R S]
    (h : Frame p e a (1 : R)) (M : Submonoid R) [IsLocalization M S] :
    Frame p e a (1 : S) := by
  simpa only [map_one] using h.localization (S := S) M

theorem Frame.completion [ExpChar R p] (h : Frame p e a d) (I : Ideal R) (hI : I.FG) :
    Frame p e a (algebraMap R (AdicCompletion I R) d) := by
  obtain ⟨x,φ,hφ,hx⟩ := h
  choose ψ hψ hy using fun i => (hφ i).exists_completion I hI
  refine ⟨algebraMap R (AdicCompletion I R) ∘ x, ψ, hψ, fun i j => ?_⟩
  rw [Function.comp_apply, hy, hx, apply_ite (AdicCompletion.of I R), map_zero]
  rfl

/-- One exponent suffices to give a family with bounded multiplier.
The power d^(p-2) repairs the exponent in a single composition step. -/
theorem Frame.iterate {b : ℕ} (h : Frame p 1 b d) (hp : 2 ≤ p) (n : ℕ) :
    Frame p n (b ^ n) (d ^ 2) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨fun _ => 1,fun _ => AddMonoidHom.mulLeft (d^2), fun i r y => ?_,fun i j => ?_⟩
    · change d^2 * (r^(p^0)*y) = r * (d^2 * y)
      rw [pow_zero, pow_one, mul_left_comm]
    · simp [Subsingleton.elim i j]
  | succ n ih =>
    obtain ⟨x,φ,hφ,hx⟩ := ih
    obtain ⟨y,ψ,hψ,hy⟩ := h
    rw [pow_succ]
    let E : Fin (b ^ n * b) ≃ Fin (b ^ n) × Fin b := finProdFinEquiv.symm
    let v (i : Fin (b ^ n * b)) := (y (E i).2)^(p^n) * x (E i).1
    let L (i : Fin (b ^ n * b)) :=
      (ψ (E i).2).comp ((AddMonoidHom.mulLeft (d^(p-2))).comp (φ (E i).1))
    have hψ' (i : Fin b) (r z : R) : ψ i (r^p * z) = r * ψ i z := by
      simpa only [pow_one, smul_eq_mul] using hψ i r z
    refine ⟨v,L,fun i r z => ?_,fun i j => ?_⟩
    · change ψ (E i).2 (d^(p-2) * φ (E i).1 (r ^ (p ^ (n+1)) * z)) =
        r * ψ (E i).2 (d^(p-2) * φ (E i).1 z)
      rw [pow_succ' p, pow_mul, hφ, smul_eq_mul, mul_left_comm, hψ']
    · change ψ (E i).2 (d^(p-2) * φ (E i).1 ((y (E j).2)^(p^n) * x (E j).1)) = _
      rw [hφ, smul_eq_mul, hx]
      by_cases he : (E i).1 = (E j).1
      · rw [ite_eq_left he, mul_left_comm, ← pow_add, Nat.sub_add_cancel hp, mul_comm _ (d ^ p), hψ', hy]
        have hij : i = j ↔ (E i).2 = (E j).2 :=
          ⟨fun hij => hij ▸ rfl, fun hh => E.injective (Prod.ext he hh)⟩
        simp only [hij, mul_ite, mul_zero, sq]
      · have hij : i ≠ j := fun e => he (e ▸ rfl)
        rw [ite_eq_right he, mul_zero, mul_zero, map_zero, ite_eq_right hij]

section Descend

variable [Algebra R S] [ExpChar R p]

private theorem clear_form (M : Submonoid R) [IsLocalization M S]
    (hi : Function.Injective (algebraMap R S)) (hf : (frobenius R p).Finite)
    {φ : S →+ S} (hφ : IsFrobeniusInverseLinear p e φ) :
    ∃ (c : M) (ψ : R →+ R), IsFrobeniusInverseLinear p e ψ ∧
      ∀ z, algebraMap R S (ψ z) = algebraMap R S (c:R) * φ (algebraMap R S z) := by
  let f := algebraMap R S
  let L : FrobeniusSpace p e R →ₗ[R] S :=
    { toFun := fun z => φ (f (forgetF p e z))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := by
        intro r z
        change φ (f (r^(p^e)*forgetF p e z)) = r • φ (f (forgetF p e z))
        rw [map_mul, map_pow, hφ]
        exact (Algebra.smul_def r _).symm }
  let : Module.Finite R (FrobeniusSpace p e R) := finite_iterate hf e
  obtain ⟨c,L',hL'⟩ := PaperTests.clear_linear_at_monoid M hi L
  refine ⟨c,L'.toAddMonoidHom.comp (pushF p e),?_,fun z => hL' (pushF p e z)⟩
  intro a b
  change L' (pushF p e (a^(p^e)*b)) = a • L' (pushF p e b)
  rw [pushF_smul,map_smul]

/-- Clear a unit frame on an injective localization to a frame on the
original F-finite ring with multiplier in the given submonoid. -/
theorem Frame.clear (M : Submonoid R) [IsLocalization M S]
    (hi : Function.Injective (algebraMap R S)) (hf : (frobenius R p).Finite)
    (h : Frame p e a (1:S)) : ∃ d : M, Frame p e a (d:R) := by
  classical
  obtain ⟨x,φ,hφ,hx⟩ := h
  let f := algebraMap R S
  have denom (i : Fin a) : ∃ (s : M) (z : R), f z = f (s:R)^(p^e) * x i := by
    obtain ⟨⟨z,s⟩,hs⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p) e (x i)
    change IsLocalization.mk' S z (s^(p^e)) = x i at hs
    refine ⟨s,z,?_⟩
    rw [← hs, mul_comm, ← map_pow]
    exact (IsLocalization.mk'_spec S z (s^(p^e))).symm
  choose s z hz using denom
  choose c ψ hψ hclear using fun i => clear_form M hi hf (hφ i)
  let u (i : Fin a) := c i * s i
  let d := ∏ i, u i
  let k (i : Fin a) := ∏ j ∈ Finset.univ.erase i, u j
  have hd (i : Fin a) : k i * u i = d := Finset.prod_erase_mul _ u (Finset.mem_univ _)
  refine ⟨d,z,fun i => (k i : R) • ψ i,fun i r y => ?_,fun i j => ?_⟩
  · simp only [AddMonoidHom.smul_apply, hψ i r y, smul_comm (k i : R) r]
  · apply hi
    change f ((k i : R) * ψ i (z j)) = f _
    rw [map_mul, hclear, hz, hφ, smul_eq_mul, hx]
    split
    · next he =>
        subst j
        rw [mul_one, ← map_mul, ← map_mul]
        exact congrArg (fun a : M => f (a:R)) (hd i)
    · rw [mul_zero, mul_zero, mul_zero, map_zero]

end Descend
end FRegularity.PaperFree
