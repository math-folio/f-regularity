module

public import FRegularity.Foundations.FRegularStrong

/-! Clearing the denominators of a localized Frobenius splitting and combining
the weak and strong criteria for the same ring. -/

public section
set_option warningAsError true
set_option autoImplicit false
namespace FRegularity
universe u v w
variable {R : Type u} [CommRing R] [IsDomain R] {δ : R}
  {S : Type v} [CommRing S] [Algebra R S] [IsLocalization (Submonoid.powers δ) S]

/-- Finite generation and injectivity of the localization map suffice.
One strictly positive exponent clears all values of the linear map. -/
theorem clear_linear {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hδ : δ ≠ 0) (φ : M →ₗ[R] S) (x : M) (hx : φ x = 1) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ ψ : M →ₗ[R] R, ψ x = δ ^ ℓ :=
  let f := algebraMap R S
  have hi : Function.Injective f :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have denom (m : M) : ∃ n : ℕ, ∃ a : R, f a = f (δ ^ n) * φ m :=
    let ⟨⟨a,b⟩, h⟩ := IsLocalization.surj (Submonoid.powers δ) (φ m)
    let ⟨n, hn⟩ := b.property
    ⟨n, a, h.symm.trans ((mul_comm _ _).trans (congrArg (fun d => f d * φ m) hn.symm))⟩
  let ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
  let ℓ := t.sup (fun m => (denom m).choose) + 1
  let g := δ ^ ℓ • φ
  have gen (m : M) (hm : m ∈ t) : ∃ a, f a = g m :=
    let n := (denom m).choose
    let ⟨a, ha⟩ := (denom m).choose_spec
    have hn : n ≤ ℓ := Nat.le_succ_of_le (Finset.le_sup (f := fun m => (denom m).choose) hm)
    ⟨δ ^ (ℓ - n) * a,
      calc f (δ ^ (ℓ - n) * a) = f (δ ^ (ℓ - n)) * f a := map_mul _ _ _
           _ = f (δ ^ (ℓ - n)) * (f (δ ^ n) * φ m) := congrArg (_ * ·) ha
           _ = f (δ ^ (ℓ - n) * δ ^ n) * φ m := (mul_assoc _ _ _).symm.trans
             (congrArg (· * φ m) (map_mul f _ _).symm)
           _ = f (δ ^ ℓ) * φ m := congrArg (fun r => f r * φ m)
             ((pow_add δ _ _).symm.trans (congrArg (δ ^ ·) (Nat.sub_add_cancel hn)))
           _ = g m := (Algebra.smul_def (δ ^ ℓ) (φ m)).symm⟩
  let a := Algebra.linearMap R S
  have hall : LinearMap.range g ≤ LinearMap.range a :=
    LinearMap.range_le_iff_comap.mpr (top_unique (ht ▸ Submodule.span_le.mpr (fun m hm => gen m hm)))
  let ψ := (LinearEquiv.ofInjective a hi).symm.toLinearMap.comp (g.codRestrict _
    (fun m => hall ⟨m,rfl⟩))
  have hp : f (ψ x) = g x := congrArg Subtype.val
    ((LinearEquiv.ofInjective a hi).apply_symm_apply ⟨g x, hall ⟨x,rfl⟩⟩)
  ⟨ℓ, Nat.succ_pos _, ψ, hi (hp.trans ((Algebra.smul_def (δ ^ ℓ) (φ x)).trans
    ((congrArg (f (δ ^ ℓ) * ·) hx).trans (mul_one _))))⟩

variable {p : ℕ} [ExpChar R p]

omit [IsDomain R] in
theorem finite_iterate (hf : (frobenius R p).Finite) (e : ℕ) :
    (iterateFrobenius R p e).Finite :=
  Nat.rec (motive := fun n => (iterateFrobenius R p n).Finite)
    ((iterateFrobenius_zero R p).symm ▸ RingHom.Finite.id R)
    (fun n ih => (iterateFrobenius_add R p n 1).symm ▸
      ih.comp ((iterateFrobenius_one R p).symm ▸ hf)) e

/-- A splitting after inverting δ replaces every nonzero witness by a fixed
positive power of δ before localization. -/
theorem power_maps [ExpChar S p] (hf : (frobenius R p).Finite)
    (hδ : δ ≠ 0) (hs : StronglyFRegular p S) (d : R) (hd : d ≠ 0) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ e : ℕ, ∃ ψ : R →+ R,
      IsFrobeniusInverseLinear p e ψ ∧ ψ d = δ ^ ℓ :=
  let f := algebraMap R S
  have hi : Function.Injective f :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  let ⟨e, _, φ, hφ, he⟩ := hs (f d) (fun h => hd (hi (h.trans (map_zero _).symm)))
  have hlin : IsFrobeniusInverseLinear p e (φ.comp f.toAddMonoidHom) :=
    fun r h => calc
      φ (f (r ^ (p ^ e) * h)) = φ (f r ^ (p ^ e) * f h) :=
        congrArg φ ((map_mul f _ _).trans (congrArg (· * f h) (map_pow f r _)))
      _ = f r * φ (f h) := hφ (f r) (f h)
      _ = r • φ (f h) := (Algebra.smul_def _ _).symm
  let ⟨g, hg⟩ := (exists_frobeniusInverseLinear_iff_exists_linearMap
    (p := p) (e := e) (x := d) (y := (1 : S))).mp ⟨_, hlin, he⟩
  let ⟨ℓ, hℓ, ψ, hψ⟩ := @clear_linear R _ _ δ S _ _ _ R _
    (Module.compHom R (iterateFrobenius R p e)) (finite_iterate hf e) hδ g d hg
  ⟨ℓ, hℓ, e, (exists_frobeniusInverseLinear_iff_exists_linearMap).mpr ⟨ψ, hψ⟩⟩

/-- Conditional joint conclusion for a single Noetherian local domain.
S inverts δ, whereas T inverts t. The approximation exponent may depend on
the precision. The construction of the inputs is separate. -/
theorem joint_criterion [IsNoetherianRing R] [IsLocalRing R] [ExpChar S p]
    {T : Type w} [CommRing T] [Algebra R T] [ExpChar T p] {t : R}
    [IsLocalization (Submonoid.powers t) T]
    (hf : (frobenius R p).Finite) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (ht0 : t ≠ 0) (hδ : δ ≠ 0) (hs : StronglyFRegular p S)
    (approximation : ∀ ℓ M : ℕ, 0 < ℓ → 0 < M → ∀ N : ℕ,
      ∃ e ≥ N, ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
        IsFrobeniusInverseLinear p e φ ∧ φ (δ ^ ℓ) = 1)
    {I : Ideal R} {x : R} (nonmem : ∀ n : ℕ, t ^ n * x ∉ I)
    (membership : ∀ e : ℕ, 0 < e → ∃ n : ℕ,
      t ^ n * δ * x ^ (p ^ e) ∈ frobeniusPower p e I) :
    WeaklyFRegular p R ∧ ¬ StronglyFRegular p R ∧ ¬ WeaklyFRegular p T :=
  ⟨weaklyFRegular_of_approximations ht
     (fun _ _ hz => exists_pow_isTightClosureWitness (power_maps hf hδ hs) hz) approximation,
   not_stronglyFRegular_of_pow_mul_mem_frobeniusPower hδ nonmem membership,
   not_weaklyFRegular_away_of_pow_mul_mem_frobeniusPower ht0 hδ nonmem membership⟩

end FRegularity
