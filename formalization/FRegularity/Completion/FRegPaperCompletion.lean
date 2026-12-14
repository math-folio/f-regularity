module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.CharP.Algebra
public import FRegularity.Foundations.FRegularStrong
public import FRegularity.Completion.FRegPaperInverseCompletion
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import FRegularity.Upstream.AdicNoetherian
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperCompletion

open IsLocalRing

universe u v

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

/-! ## Completion and extension of Frobenius powers -/

/-- Extension commutes with the Frobenius power, including at exponent zero. -/
theorem map_frobeniusPower (f : R →+* S) (p e : ℕ) [ExpChar R p] [ExpChar S p]
    (I : Ideal R) :
    (frobeniusPower p e I).map f = frobeniusPower p e (I.map f) := by
  unfold frobeniusPower
  rw [Ideal.map_map, Ideal.map_map, f.iterateFrobenius_comm p e]

theorem mem_map_iff [Algebra R S] [Module.FaithfullyFlat R S] (I : Ideal R) (x : R) :
    algebraMap R S x ∈ I.map (algebraMap R S) ↔ x ∈ I := by
  change x ∈ (I.map (algebraMap R S)).comap (algebraMap R S) ↔ _
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- For every exponent and denominator, extension to a faithfully flat algebra
neither creates nor destroys the cleared membership. -/
theorem cleared_iff [Algebra R S] [Module.FaithfullyFlat R S]
    (p e n : ℕ) [ExpChar R p] [ExpChar S p] (I : Ideal R) (t δ w : R) :
    (algebraMap R S t) ^ n * algebraMap R S δ * (algebraMap R S w) ^ (p ^ e) ∈
        frobeniusPower p e (I.map (algebraMap R S)) ↔
      t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I := by
  rw [← map_frobeniusPower, ← map_pow, ← map_pow, ← map_mul, ← map_mul, mem_map_iff]

section Completion

variable [IsNoetherianRing R] [IsLocalRing R]

/-- The actual maximal-ideal completion, without any extra flatness hypothesis. -/
abbrev Hat (R : Type u) [CommRing R] [IsLocalRing R] :=
  AdicCompletion (maximalIdeal R) R

theorem hat_flat : Module.FaithfullyFlat R (Hat R) :=
  Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem hat_injective : Function.Injective (algebraMap R (Hat R)) := by
  let := hat_flat (R := R)
  exact FaithfulSMul.algebraMap_injective R (Hat R)

theorem hat_expChar (p : ℕ) [ExpChar R p] : ExpChar (Hat R) p :=
  expChar_of_injective_ringHom hat_injective p

/-- Completion version of the denominator identity, with characteristic transferred. -/
theorem cleared_hat_iff (p e n : ℕ) [ExpChar R p] (I : Ideal R) (t δ w : R) :
    letI := hat_expChar (R := R) p
    let f := algebraMap R (Hat R)
    (f t) ^ n * f δ * (f w) ^ (p ^ e) ∈ frobeniusPower p e (I.map f) ↔
      t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I := by
  let := hat_flat (R := R)
  let := hat_expChar (R := R) p
  exact cleared_iff (S := Hat R) p e n I t δ w

/-- The two witness conditions and nonvanishing of the multiplier survive completion. -/
theorem witnesses_hat {p : ℕ} [ExpChar R p] {I : Ideal R} {t δ w : R}
    (hδ : δ ≠ 0) (hw : ∀ i : ℕ, t ^ i * w ∉ I)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I) :
    letI := hat_expChar (R := R) p
    let f := algebraMap R (Hat R)
    f δ ≠ 0 ∧ (∀ i : ℕ, (f t) ^ i * f w ∉ I.map f) ∧
      ∀ e : ℕ, 0 < e → ∃ n : ℕ,
        (f t) ^ n * f δ * (f w) ^ (p ^ e) ∈ frobeniusPower p e (I.map f) := by
  let := hat_flat (R := R)
  refine ⟨fun h => hδ (hat_injective (h.trans (map_zero _).symm)), ?_, ?_⟩
  · intro i
    simpa only [← map_pow, ← map_mul, mem_map_iff] using hw i
  · intro e he
    obtain ⟨n, hn⟩ := hc e he
    exact ⟨n, (cleared_hat_iff p e n I t δ w).mpr hn⟩

end Completion

/-! ## The least exponent killing zeroth local cohomology -/

section LocalCohomology

variable (m : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

/-- The elements killed by some power of the ideal. -/
def hZero : Submodule R M :=
  ⨆ i : ℕ, Submodule.torsionBySet R M (m ^ i : Ideal R)

/-- The ascending chain of annihilators stabilizes, so there is a finite bound. -/
theorem exists_hZero_bound [IsNoetherian R M] :
    ∃ n : ℕ, hZero m M ≤ Submodule.torsionBySet R M (m ^ n : Ideal R) := by
  let F : ℕ →o Submodule R M :=
    ⟨fun i => Submodule.torsionBySet R M (m ^ i : Ideal R),
      fun i j h => Submodule.torsionBySet_le_torsionBySet_pow i j h m⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R M) F
  refine ⟨n, iSup_le fun i => ?_⟩
  change F i ≤ F n
  rcases le_total i n with hi | hi
  · exact F.monotone hi
  · exact (hn i hi).ge

/-- Least exponent killing the whole zeroth local cohomology. -/
noncomputable def lcIndex [IsNoetherian R M] : ℕ := by
  classical
  exact Nat.find (exists_hZero_bound m M)

theorem lcIndex_spec [IsNoetherian R M] :
    hZero m M ≤ Submodule.torsionBySet R M (m ^ lcIndex m M : Ideal R) := by
  classical
  exact Nat.find_spec (exists_hZero_bound m M)

theorem lcIndex_le [IsNoetherian R M] {n : ℕ}
    (h : hZero m M ≤ Submodule.torsionBySet R M (m ^ n : Ideal R)) : lcIndex m M ≤ n := by
  classical
  exact Nat.find_min' (exists_hZero_bound m M) h

end LocalCohomology

theorem quotient_mem_hZero [IsNoetherianRing R] {m I : Ideal R} {t z : R}
    (hr : m ≤ (I ⊔ Ideal.span {t}).radical) (hc : ∃ n : ℕ, t ^ n * z ∈ I) :
    Ideal.Quotient.mk I z ∈ hZero m (R ⧸ I) := by
  obtain ⟨n, hn⟩ := hc
  let C := I.colon ({z} : Set R)
  have hIC : I ≤ C := by
    intro a ha
    exact Submodule.mem_colon_singleton.mpr (I.mul_mem_right z ha)
  have ht : t ∈ C.radical := by
    refine ⟨n, ?_⟩
    exact Submodule.mem_colon_singleton.mpr hn
  have hle : m ≤ C.radical := by
    have h : I ⊔ Ideal.span {t} ≤ C.radical :=
      sup_le (hIC.trans Ideal.le_radical) ((Ideal.span_singleton_le_iff_mem _).mpr ht)
    exact hr.trans ((Ideal.radical_mono h).trans (Ideal.radical_idem C).le)
  obtain ⟨s, hs⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (IsNoetherian.noetherian m)
  refine (le_iSup (fun i : ℕ => Submodule.torsionBySet R (R ⧸ I) (m ^ i : Ideal R)) s) ?_
  rw [Submodule.mem_torsionBySet_iff]
  intro a
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact (Submodule.mem_colon.mp (hs a.property)) z rfl

/-- An annihilator of the entire H⁰ must in particular clear the chosen denominator. -/
theorem lcIndex_clears [IsNoetherianRing R] {m I : Ideal R} {t z : R}
    (ht : t ∈ m) (hr : m ≤ (I ⊔ Ideal.span {t}).radical)
    (hc : ∃ n : ℕ, t ^ n * z ∈ I) :
    t ^ lcIndex m (R ⧸ I) * z ∈ I := by
  have hz := lcIndex_spec m (R ⧸ I) (quotient_mem_hZero hr hc)
  have h := (Submodule.mem_torsionBySet_iff _ _).mp hz
    ⟨_, Ideal.pow_mem_pow ht (lcIndex m (R ⧸ I))⟩
  simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] using h

section HZeroTransfer

/-- The original one-parameter radical condition works at every Frobenius level. -/
theorem parameter_frobenius {m I : Ideal R} {t : R}
    (p e : ℕ) [ExpChar R p] (hr : m ≤ (I ⊔ Ideal.span {t}).radical) :
    m ≤ (frobeniusPower p e I ⊔ Ideal.span {t}).radical := by
  apply hr.trans
  apply Ideal.radical_le_radical_iff.mpr
  refine sup_le ?_ (le_sup_right.trans Ideal.le_radical)
  intro x hx
  exact Ideal.mem_radical_iff.mpr
    ⟨p ^ e, Ideal.mem_sup_left (Ideal.mem_map_of_mem (iterateFrobenius R p e) hx)⟩

variable [IsNoetherianRing R] [IsLocalRing R]

theorem parameter_hat {t : R} {I : Ideal R}
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical) :
    let f := algebraMap R (Hat R)
    maximalIdeal (Hat R) ≤ (I.map f ⊔ Ideal.span {f t}).radical := by
  let f := algebraMap R (Hat R)
  have h := (Ideal.map_mono (f := f) hr).trans (Ideal.map_radical_le f)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at h
  exact AdicCompletion.maximalIdeal_eq_map.le.trans h

/-- The least H⁰ exponent on the completed quotient. -/
noncomputable def hatIndex (p e : ℕ) [ExpChar R p] (I : Ideal R) : ℕ :=
  letI := hat_expChar (R := R) p
  let f := algebraMap R (Hat R)
  lcIndex (maximalIdeal (Hat R)) (Hat R ⧸ frobeniusPower p e (I.map f))

/-- For the *original* ideal rather than an enlarged primary ideal, the least
annihilator exponent in the completion already clears denominators in R. -/
theorem hatIndex_clears {p : ℕ} [ExpChar R p] {I : Ideal R} {t δ w : R} {e : ℕ}
    (ht : t ∈ maximalIdeal R) (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hc : ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I) :
    t ^ hatIndex p e I * δ * w ^ (p ^ e) ∈ frobeniusPower p e I := by
  let := hat_expChar (R := R) p
  let f := algebraMap R (Hat R)
  have ht' : f t ∈ maximalIdeal (Hat R) :=
    AdicCompletion.maximalIdeal_eq_map.ge (Ideal.mem_map_of_mem f ht)
  obtain ⟨n, hn⟩ := hc
  have hx := (cleared_hat_iff p e n I t δ w).mpr hn
  apply (cleared_hat_iff p e (hatIndex p e I) I t δ w).mp
  rw [mul_assoc]
  exact lcIndex_clears ht' (parameter_frobenius p e (parameter_hat hr))
    ⟨n, by simpa only [mul_assoc] using hx⟩

/-- A numerical lower bound on *every* clearing denominator transfers unchanged:
there is no loss of constants or exponents upon passing to H⁰ of the completion. -/
theorem le_hatIndex {p : ℕ} [ExpChar R p] {I : Ideal R} {t δ w : R} {e b : ℕ}
    (ht : t ∈ maximalIdeal R) (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hc : ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I)
    (hb : ∀ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I → b ≤ n) :
    b ≤ hatIndex p e I :=
  hb _ (hatIndex_clears ht hr hc)

end HZeroTransfer

/-! ## The finite inequality behind the Koszul kernel rate -/

/-- A single colon-stabilization index, independent of all Frobenius and parameter
exponents. This does not require t to be a nonzerodivisor. -/
theorem exists_colon_index [IsNoetherianRing R] (J : Ideal R) (t : R) :
    ∃ a : ℕ, ∀ M ≥ a, ∀ x : R, t ^ M * x ∈ J → t ^ a * x ∈ J := by
  let C (n : ℕ) := J.colon ({t ^ n} : Set R)
  have hm : Monotone C := by
    intro i j hij x hx
    have hx' : x * t ^ i ∈ J := Submodule.mem_colon_singleton.mp hx
    apply Submodule.mem_colon_singleton.mpr
    change x * t ^ j ∈ J
    rw [← Nat.add_sub_of_le hij, pow_add, ← mul_assoc]
    exact J.mul_mem_right _ hx'
  obtain ⟨a, ha⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) ⟨C, hm⟩
  refine ⟨a, fun M hM x hx => ?_⟩
  have h : x ∈ C M := Submodule.mem_colon_singleton.mpr
    (show x * t ^ M ∈ J from (mul_comm (t ^ M) x) ▸ hx)
  have h' : x ∈ C a := (ha M hM).ge h
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp h'

/-- Applying a normalized inverse-Frobenius functional to a relation, and using
the *fixed* colon bound, excludes t^(M-a) from the parameter ideal. -/
theorem precision_exclusion {p : ℕ} [ExpChar R p] {e M a : ℕ}
    {J Q : Ideal R} {t δ u : R}
    (ha : ∀ k ≥ a, ∀ x : R, t ^ k * x ∈ J → t ^ a * x ∈ J)
    (hM : a ≤ M) (hu : u ∈ J) (hnot : u ∉ Q * J)
    (hrel : δ * u ^ (p ^ e) ∈ frobeniusPower p e (Q * J))
    {φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M)}
    (hφ : IsFrobeniusInverseLinear p e φ) (hδ : φ δ = 1) :
    t ^ (M - a) ∉ Q := by
  let K := (Ideal.span {t} : Ideal R) ^ M
  let f := Ideal.Quotient.mk K
  have huφ : φ (δ * u ^ (p ^ e)) = f u :=
    calc
      _ = u • φ δ := (congrArg φ (mul_comm _ _)).trans (hφ u δ)
      _ = f u := by rw [hδ, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
  have hmem : f u ∈ (Q * J).map f := huφ ▸ mem_map_of_mem_frobeniusPower hφ hrel
  obtain ⟨y, hy, heq⟩ := (Ideal.mem_map_iff_of_surjective f
    Ideal.Quotient.mk_surjective).mp hmem
  have hsub : u - y ∈ K := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp heq.symm
  rw [show K = Ideal.span {t ^ M} from Ideal.span_singleton_pow t M,
    Ideal.mem_span_singleton] at hsub
  obtain ⟨x, hx⟩ := hsub
  have hmx : t ^ M * x ∈ J := hx ▸ J.sub_mem hu (Ideal.mul_le_right hy)
  intro ht
  have hd : u - y ∈ Q * J := by
    rw [hx, ← Nat.sub_add_cancel hM, pow_add, mul_assoc]
    exact Ideal.mul_mem_mul ht (ha M hM x hmx)
  exact hnot ((sub_add_cancel u y) ▸ (Q * J).add_mem hd hy)

/-- Sharp two-block pigeonhole bound for powers of an ideal sum. -/
theorem sup_pow_succ_le (I J : Ideal R) (n m : ℕ) :
    (I ⊔ J) ^ (n + m + 1) ≤ I ^ (n + 1) ⊔ J ^ (m + 1) := by
  rw [← Ideal.add_eq_sup, ← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i _
  rcases le_or_gt (n + 1) i with h | h
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right h).trans le_sup_left))
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
      ((Ideal.pow_le_pow_right (by omega)).trans le_sup_right))

/-- The four-parameter ideal with the r-th power taken on *each* parameter. -/
def parameters (x y z v : R) (r : ℕ) : Ideal R :=
  Ideal.span {x ^ r, y ^ r, z ^ r, v ^ r}

/-- The sharp exponent 4(r-1)+1, not an asymptotic replacement. -/
theorem parameters_power_le (x y z v : R) {r : ℕ} (hr : 1 ≤ r) :
    parameters x y z v 1 ^ (4 * (r - 1) + 1) ≤ parameters x y z v r := by
  let A (u : R) := (Ideal.span {u} : Ideal R)
  have hfour :
      (A x ⊔ (A y ⊔ (A z ⊔ A v))) ^ (4 * (r - 1) + 1) ≤
      A x ^ r ⊔ (A y ^ r ⊔ (A z ^ r ⊔ A v ^ r)) := by
    have hs : r - 1 + 1 = r := Nat.sub_add_cancel hr
    rw [show 4 * (r - 1) + 1 = (r - 1) + ((r - 1) + ((r - 1) + (r - 1))) + 1
      from by omega]
    refine (sup_pow_succ_le _ _ _ _).trans (sup_le_sup ?_ ?_)
    · rw [hs]
    refine (sup_pow_succ_le _ _ _ _).trans (sup_le_sup ?_ ?_)
    · rw [hs]
    exact (sup_pow_succ_le _ _ _ _).trans (by rw [hs])
  simpa only [parameters, Ideal.span_insert, pow_one, A, Ideal.span_singleton_pow] using hfour

/-- All parameters: a finite, integral form of the growth bound. No choice of a
canonical ideal, regular sequence or duality is hidden in this arithmetic step. -/
theorem four_parameter_rate {x y z v t : R} {a M c r : ℕ}
    (hr : 1 ≤ r) (ht : t ^ c ∈ parameters x y z v 1)
    (hex : t ^ (M - a) ∉ parameters x y z v r) :
    M - a < c * (4 * (r - 1) + 1) := by
  by_contra! h
  have hmem := parameters_power_le x y z v hr (Ideal.pow_mem_pow ht _)
  rw [← pow_mul] at hmem
  exact hex (by
    rw [← Nat.add_sub_of_le h, pow_add]
    exact Ideal.mul_mem_right _ _ hmem)

/-- The sharper bound when t is the first parameter. -/
theorem first_parameter_rate {y z v t : R} {a M r : ℕ}
    (hex : t ^ (M - a) ∉ parameters t y z v r) : M - a < r := by
  by_contra! h
  apply hex
  rw [← Nat.add_sub_of_le h, pow_add]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))

/-! ## The actual kernel chain in the first quotient

Index k below means the paper's r = k+1.  Working in the ambient quotient
R / (Q₁ J)^[q] identifies J^[q] / (Q₁ J)^[q] with its image ideal.
This avoids any unnecessary identification of the tensor of J with J^[q].
-/

section Kernels

/-- The elementary containment used for the transition between consecutive stages. -/
theorem parameters_step (x y z v : R) (r : ℕ) :
    Ideal.span {x * y * z * v} * parameters x y z v r ≤ parameters x y z v (r + 1) := by
  let b := x * y * z * v
  have h (a : R) (hd : a ∣ b) :
      Ideal.span {b * a ^ r} ≤ Ideal.span {a ^ (r + 1)} := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [Ideal.mem_span_singleton, pow_succ', mul_comm b]
    obtain ⟨w, hw⟩ := hd
    exact ⟨w, by rw [hw]; ac_rfl⟩
  simp only [parameters, Ideal.span_insert, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
  exact sup_le_sup (h x ⟨y * z * v, by unfold b; ac_rfl⟩)
    (sup_le_sup (h y ⟨x * z * v, by unfold b; ac_rfl⟩)
      (sup_le_sup (h z ⟨x * y * v, by unfold b; ac_rfl⟩)
        (h v ⟨x * y * z, by unfold b; ac_rfl⟩)))

theorem parameters_frobenius (p e : ℕ) [ExpChar R p] (x y z v : R) (r : ℕ) :
    frobeniusPower p e (parameters x y z v r) = parameters x y z v (r * p ^ e) := by
  simp only [frobeniusPower, parameters, Ideal.map_span, Set.image_insert_eq,
    Set.image_singleton, iterateFrobenius_def, pow_mul]

variable (p e : ℕ) [ExpChar R p] (J : Ideal R) (Q : ℕ → Ideal R) (b : R)

/-- The preimage in R of the kernel at stage k+1. -/
def liftKernel (k : ℕ) : Ideal R :=
  frobeniusPower p e J ⊓ (frobeniusPower p e (Q (k + 1) * J)).colon
    ({(b ^ k) ^ (p ^ e)} : Set R)

/-- The kernel represented in the ambient quotient of the source. -/
def thetaKernel (k : ℕ) : Ideal (R ⧸ frobeniusPower p e (Q 1 * J)) :=
  (liftKernel p e J Q b k).map (Ideal.Quotient.mk _)

variable {p e J Q b}

theorem mem_liftKernel_iff {a : R} {k : ℕ} :
    a ∈ liftKernel p e J Q b k ↔
      a ∈ frobeniusPower p e J ∧ a * (b ^ k) ^ (p ^ e) ∈ frobeniusPower p e (Q (k + 1) * J) :=
  and_congr_right fun _ => Submodule.mem_colon_singleton

theorem liftKernel_mono (p e : ℕ) [ExpChar R p] (J : Ideal R)
    (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1)) :
    Monotone (liftKernel p e J Q b) := by
  apply monotone_nat_of_le_succ
  intro k a ha
  obtain ⟨ha₁, ha₂⟩ := mem_liftKernel_iff.mp ha
  apply mem_liftKernel_iff.mpr
  refine ⟨ha₁, ?_⟩
  have hstep : Ideal.span {b} * (Q (k + 1) * J) ≤ Q (k + 1 + 1) * J := by
    rw [← mul_assoc]
    exact Ideal.mul_mono_left (hQ _)
  have hpow := Ideal.map_mono (f := iterateFrobenius R p e) hstep
  rw [Ideal.map_mul] at hpow
  have hb : b ^ (p ^ e) ∈ (Ideal.span {b}).map (iterateFrobenius R p e) :=
    Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  rw [pow_succ, mul_pow, ← mul_assoc, mul_comm _ (b ^ (p ^ e))]
  exact hpow (Ideal.mul_mem_mul hb ha₂)

theorem thetaKernel_mono (p e : ℕ) [ExpChar R p] (J : Ideal R)
    (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1)) :
    Monotone (thetaKernel p e J Q b) :=
  fun _ _ h => Ideal.map_mono (liftKernel_mono p e J hQ h)

/-- In particular the quotient condition is independent of the chosen representative. -/
theorem mem_thetaKernel_iff {a : R} {k : ℕ}
    (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1)) :
    Ideal.Quotient.mk _ a ∈ thetaKernel p e J Q b k ↔
      a ∈ frobeniusPower p e J ∧ a * (b ^ k) ^ (p ^ e) ∈ frobeniusPower p e (Q (k + 1) * J) := by
  let K := frobeniusPower p e (Q 1 * J)
  have hz : K ≤ liftKernel p e J Q b 0 := by
    intro x hx
    apply mem_liftKernel_iff.mpr
    exact ⟨Ideal.map_mono Ideal.mul_le_right hx, by simpa only [pow_zero, one_pow, mul_one] using hx⟩
  have hle : K ≤ liftKernel p e J Q b k :=
    hz.trans (liftKernel_mono p e J hQ (Nat.zero_le k))
  change a ∈ ((liftKernel p e J Q b k).map (Ideal.Quotient.mk K)).comap
    (Ideal.Quotient.mk K) ↔ _
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    sup_eq_left.mpr hle]
  exact mem_liftKernel_iff

theorem delta_mem_thetaKernel_iff {z δ : R} {k : ℕ}
    (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1)) (hz : z ∈ J) :
    Ideal.Quotient.mk _ (δ * z ^ (p ^ e)) ∈ thetaKernel p e J Q b k ↔
      δ * (b ^ k * z) ^ (p ^ e) ∈ frobeniusPower p e (Q (k + 1) * J) := by
  have hs : δ * z ^ (p ^ e) ∈ frobeniusPower p e J :=
    Ideal.mul_mem_left _ δ (Ideal.mem_map_of_mem (iterateFrobenius R p e) hz)
  rw [mem_thetaKernel_iff hQ, and_iff_right hs, mul_pow, mul_assoc, mul_comm (z ^ (p ^ e))]

/-- The duality and direct-limit step only needs to produce one z satisfying
hnon and hhit. The later strict kernel increase follows algebraically at a
Frobenius exponent beyond any prescribed threshold N. -/
theorem exists_strict_kernel_of_hits (hw : WeaklyFRegular p R)
    (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1))
    {z δ : R} (hz : z ∈ J) (hδ : δ ≠ 0)
    (hnon : ∀ k : ℕ, b ^ k * z ∉ Q (k + 1) * J)
    (hhit : ∀ e : ℕ, 0 < e → ∃ k : ℕ,
      δ * (b ^ k * z) ^ (p ^ e) ∈ frobeniusPower p e (Q (k + 1) * J))
    (k₀ N : ℕ) :
    ∃ e ≥ N, 0 < e ∧ ∃ k > k₀, thetaKernel p e J Q b k₀ < thetaKernel p e J Q b k := by
  obtain ⟨e, he, hx⟩ : ∃ e ≥ max N 1,
      δ * (b ^ k₀ * z) ^ (p ^ e) ∉ frobeniusPower p e (Q (k₀ + 1) * J) := by
    by_contra! h
    exact hnon k₀ (hw _ _ ⟨δ, hδ, max N 1, h⟩)
  have he' : 0 < e := (le_max_right N 1).trans he
  obtain ⟨k, hk⟩ := hhit e he'
  have hm := thetaKernel_mono p e J hQ
  have hh : Ideal.Quotient.mk _ (δ * z ^ (p ^ e)) ∈ thetaKernel p e J Q b k :=
    (delta_mem_thetaKernel_iff hQ hz).mpr hk
  have hn : Ideal.Quotient.mk _ (δ * z ^ (p ^ e)) ∉ thetaKernel p e J Q b k₀ :=
    mt (delta_mem_thetaKernel_iff hQ hz).mp hx
  have hlt : k₀ < k := lt_of_not_ge (fun h => hn (hm h hh))
  exact ⟨e, (le_max_left _ _).trans he, he', k, hlt, hm hlt.le, fun h => hn (h hh)⟩

end Kernels

section Stabilization

variable [IsNoetherianRing R] (p e : ℕ) [ExpChar R p] (J : Ideal R)
  {Q : ℕ → Ideal R} {b : R}

/-- For a fixed e the kernels do eventually stabilize. -/
theorem exists_stable_kernel
    (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1)) :
    ∃ k : ℕ, ∀ j : ℕ, thetaKernel p e J Q b j ≤ thetaKernel p e J Q b k := by
  let K := frobeniusPower p e (Q 1 * J)
  let F : ℕ →o Ideal (R ⧸ K) := ⟨thetaKernel p e J Q b, thetaKernel_mono p e J hQ⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing (R ⧸ K)) F
  refine ⟨k, fun j => ?_⟩
  rcases le_total j k with h | h
  · exact F.monotone h
  · exact (hk j h).ge

/-- The least stable index in zero-based coordinates.  Thus rₑ = stableOffset + 1. -/
noncomputable def stableOffset (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1)) : ℕ := by
  classical
  exact Nat.find (exists_stable_kernel p e J hQ)

theorem stableOffset_spec (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1)) (j : ℕ) :
    thetaKernel p e J Q b j ≤ thetaKernel p e J Q b (stableOffset p e J hQ) := by
  classical
  exact Nat.find_spec (exists_stable_kernel p e J hQ) j

theorem stableOffset_le (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1)) {k : ℕ}
    (hs : ∀ j ≥ k, thetaKernel p e J Q b k = thetaKernel p e J Q b j) :
    stableOffset p e J hQ ≤ k := by
  classical
  apply Nat.find_min' (exists_stable_kernel p e J hQ)
  intro j
  rcases le_total j k with h | h
  · exact thetaKernel_mono p e J hQ h
  · exact (hs j h).ge

variable {p e J}

/-- One colon threshold works simultaneously for every e, every precision M,
and every available normalized functional. The assumptions on z are exactly
persistence before Frobenius and eventual killing in the direct system after it. -/
theorem exists_uniform_precision_exclusion
    (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1))
    {z δ : R} (t : R) (hz : z ∈ J)
    (hnon : ∀ k : ℕ, b ^ k * z ∉ Q (k + 1) * J)
    (hhit : ∀ e : ℕ, 0 < e → ∃ k : ℕ,
      δ * (b ^ k * z) ^ (p ^ e) ∈ frobeniusPower p e (Q (k + 1) * J)) :
    ∃ a : ℕ, ∀ e : ℕ, 0 < e → ∀ M ≥ a,
      ∀ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
        IsFrobeniusInverseLinear p e φ → φ δ = 1 →
          t ^ (M - a) ∉ Q (stableOffset p e J hQ + 1) := by
  obtain ⟨a, ha⟩ := exists_colon_index J t
  refine ⟨a, fun e he M hM φ hφ hδ => ?_⟩
  obtain ⟨k, hk⟩ := hhit e he
  have h : Ideal.Quotient.mk _ (δ * z ^ (p ^ e)) ∈ thetaKernel p e J Q b k :=
    (delta_mem_thetaKernel_iff hQ hz).mpr hk
  have hu := (delta_mem_thetaKernel_iff hQ hz).mp (stableOffset_spec p e J hQ k h)
  exact precision_exclusion ha hM (J.mul_mem_left _ hz) (hnon _) hu hφ hδ

/-- The finite inequalities giving both versions of the rate in Corollary 10.6.
Here the stable index is k+1, and the power in the conclusion is 4k+1. -/
theorem exists_uniform_kernel_rate
    {x y z v t w δ : R} {c : ℕ} (ht : t ^ c ∈ parameters x y z v 1)
    (hw : w ∈ J)
    (hnon : ∀ k : ℕ, (x * y * z * v) ^ k * w ∉ parameters x y z v (k + 1) * J)
    (hhit : ∀ e : ℕ, 0 < e → ∃ k : ℕ,
      δ * ((x * y * z * v) ^ k * w) ^ (p ^ e) ∈
        frobeniusPower p e (parameters x y z v (k + 1) * J)) :
    ∃ a : ℕ, ∀ e : ℕ, 0 < e → ∀ M ≥ a,
      ∀ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
        IsFrobeniusInverseLinear p e φ → φ δ = 1 →
          let k := stableOffset p e J (parameters_step x y z v)
          M - a < c * (4 * k + 1) ∧ (x = t → M - a < k + 1) := by
  obtain ⟨a, ha⟩ := exists_uniform_precision_exclusion (parameters_step x y z v) t hw hnon hhit
  refine ⟨a, fun e he M hM φ hφ hδ => ?_⟩
  have hx := ha e he M hM φ hφ hδ
  constructor
  · exact four_parameter_rate (Nat.succ_pos _) ht hx
  · intro heq
    subst t
    exact first_parameter_rate hx

end Stabilization

/-! ## Obtaining Frobenius hits without commuting Frobenius with a direct limit

For each cleared exponent n we use a *different* extension R/L → E sending
the nonzero class of t^n w to the same socle element.  No extension has to
work simultaneously for different n.  In particular this proof of the kernel
obstruction uses neither an identification of the injective hull with a
specific module of fractions nor an injectivity assertion about Frobenius.
-/

section InjectiveTarget

variable [IsLocalRing R] {E : Type u} [AddCommGroup E] [Module R E]

/-- A fixed socle element is attainable from any nonzero element of a module. -/
theorem exists_map_to_socle [inj : Module.Injective R E]
    {M : Type u} [AddCommGroup M] [Module R M] {x : M} (hx : x ≠ 0)
    {η : E} (hs : ∀ a ∈ maximalIdeal R, a • η = 0) :
    ∃ g : M →ₗ[R] E, g x = η := by
  let f := LinearMap.toSpanSingleton R M x
  let d := LinearMap.toSpanSingleton R E η
  have hp : (LinearMap.ker f : Ideal R) ≠ ⊤ := by
    intro he
    have h : (1 : R) ∈ LinearMap.ker f := he.symm ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R))
    exact hx ((LinearMap.toSpanSingleton_apply_one R M x).symm.trans (LinearMap.mem_ker.mp h))
  have hl : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker d := by
    rw [LinearMap.ker_rangeRestrict]
    intro a ha
    exact LinearMap.mem_ker.mpr (hs a (le_maximalIdeal hp ha))
  let d' := (f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict) ⟨d, hl⟩
  obtain ⟨g, hg⟩ := inj.out f.range.subtype f.range.injective_subtype d'
  have hh : g (f 1) = d 1 := (hg (f.rangeRestrict 1)).trans
    (LinearMap.equivOfSurjective_apply f.surjective_rangeRestrict hl)
  exact ⟨g, by simpa only [f, d, LinearMap.toSpanSingleton_apply_one] using hh⟩

/-- Elementary form of the ordinary local-duality input: a presentation of E by
the quotients J/QᵢJ with injective transitions.  It contains no Frobenius data. -/
structure StagePresentation (J : Ideal R) (Q : ℕ → Ideal R) (b : R)
    (E : Type u) [AddCommGroup E] [Module R E] where
  stage : ℕ → (J →ₗ[R] E)
  zero_iff : ∀ k : ℕ, ∀ u : J, stage k u = 0 ↔ (u : R) ∈ Q (k + 1) * J
  step : ∀ k : ℕ, ∀ u : J, stage (k + 1) (b • u) = stage k u
  exhaust : ∀ η : E, ∃ k : ℕ, ∃ u : J, stage k u = η

variable {J L : Ideal R} {Q : ℕ → Ideal R} {b : R}

omit [IsLocalRing R] in
theorem StagePresentation.transport (D : StagePresentation J Q b E) (k : ℕ) (u : J) :
    D.stage k (b ^ k • u) = D.stage 0 u := by
  induction k with
  | zero => rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ', mul_smul, D.step, ih]

omit [IsLocalRing R] in
theorem StagePresentation.persists (D : StagePresentation J Q b E) {z : J}
    (hz : D.stage 0 z ≠ 0) (k : ℕ) : b ^ k * (z : R) ∉ Q (k + 1) * J := by
  intro h
  exact hz ((D.transport k z).symm.trans ((D.zero_iff k (b ^ k • z)).mpr h))

theorem StagePresentation.lift_relation [Module.Injective R E]
    (D : StagePresentation J Q b E) {z : J}
    (hs : ∀ a ∈ maximalIdeal R, a • D.stage 0 z = 0) {x : R} (hx : x ∉ L) :
    ∃ k : ℕ, ∃ u : J, (∀ l ∈ L, l * (u : R) ∈ Q (k + 1) * J) ∧
      b ^ k * (z : R) - x * (u : R) ∈ Q (k + 1) * J := by
  have hx' : Ideal.Quotient.mk L x ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨g, hg⟩ := exists_map_to_socle hx' hs
  obtain ⟨k, u, hu⟩ := D.exhaust (g 1)
  refine ⟨k, u, ?_, ?_⟩
  · intro l hl
    apply (D.zero_iff k (l • u)).mp
    rw [map_smul, hu, ← map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hl, zero_mul, map_zero]
  · apply (D.zero_iff k (b ^ k • z - x • u)).mp
    rw [map_sub, D.transport, map_smul, hu, ← map_smul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, mul_one, hg, sub_self]

omit [IsLocalRing R] in
theorem frobenius_mul_of_annihilation {p : ℕ} [ExpChar R p] {e : ℕ} {y u : R}
    {K : Ideal R} (ha : ∀ l ∈ L, l * u ∈ K) (hy : y ∈ frobeniusPower p e L) :
    y * u ^ (p ^ e) ∈ frobeniusPower p e K := by
  have h : L * Ideal.span {u} ≤ K := by
    rw [Ideal.mul_le]
    intro l hl v hv
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [← mul_assoc]
    exact K.mul_mem_right a (ha l hl)
  have hmap := Ideal.map_mono (f := iterateFrobenius R p e) h
  rw [Ideal.map_mul] at hmap
  exact hmap (Ideal.mul_mem_mul hy
    (Ideal.mem_map_of_mem (iterateFrobenius R p e) (Ideal.mem_span_singleton_self u)))

/-- Direct Frobenius hit at a finite stage, using only one denominator at e. -/
theorem StagePresentation.hit [Module.Injective R E] (D : StagePresentation J Q b E)
    {z : J} (hs : ∀ a ∈ maximalIdeal R, a • D.stage 0 z = 0)
    {p : ℕ} [ExpChar R p] {e : ℕ} {w δ t : R} (hw : ∀ n : ℕ, t ^ n * w ∉ L)
    (hc : ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e L) :
    ∃ k : ℕ, δ * (b ^ k * (z : R)) ^ (p ^ e) ∈ frobeniusPower p e (Q (k + 1) * J) := by
  obtain ⟨n, hn⟩ := hc
  obtain ⟨k, u, ha, hd⟩ := D.lift_relation hs (hw n)
  have hle : n ≤ n * p ^ e := Nat.le_mul_of_pos_right n (expChar_pow_pos R p e)
  have hleft : δ * (t ^ n * w) ^ (p ^ e) ∈ frobeniusPower p e L := by
    have hpow : t ^ (n * p ^ e) = t ^ (n * p ^ e - n) * t ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [mul_pow, ← pow_mul, hpow]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      (frobeniusPower p e L).mul_mem_left (t ^ (n * p ^ e - n)) hn
  have hright : δ * (t ^ n * w * (u : R)) ^ (p ^ e) ∈
      frobeniusPower p e (Q (k + 1) * J) := by
    rw [mul_pow, ← mul_assoc]
    exact frobenius_mul_of_annihilation ha hleft
  have hdiff := Ideal.mem_map_of_mem (iterateFrobenius R p e) hd
  rw [map_sub, iterateFrobenius_def, iterateFrobenius_def] at hdiff
  have hδ := (frobeniusPower p e (Q (k + 1) * J)).mul_mem_left δ hdiff
  rw [mul_sub] at hδ
  refine ⟨k, ?_⟩
  simpa only [sub_add_cancel] using
    (frobeniusPower p e (Q (k + 1) * J)).add_mem hδ hright

end InjectiveTarget

section Consequences

variable [IsLocalRing R] [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {J L : Ideal R} {Q : ℕ → Ideal R} {b : R}

/-- Nakayama followed by the last nonzero maximal-ideal power in J/Q₁J.
No essentiality assumption on the embedding into E is required. -/
theorem StagePresentation.exists_socle (D : StagePresentation J Q b E)
    (hJ : J ≠ ⊥) (hr : (Q 1).radical = maximalIdeal R) :
    ∃ z : J, D.stage 0 z ≠ 0 ∧ ∀ a ∈ maximalIdeal R, a • D.stage 0 z = 0 := by
  classical
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr.ge
    (IsNoetherian.noetherian (maximalIdeal R))
  have h : ∃ d : ℕ, maximalIdeal R ^ d * J ≤ Q 1 * J :=
    ⟨n, Ideal.mul_mono_left hn⟩
  let d := Nat.find h
  have hd : maximalIdeal R ^ d * J ≤ Q 1 * J := Nat.find_spec h
  have hdpos : 0 < d := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, pow_zero, one_mul] at hd
    have hq : Q 1 ≤ Ring.jacobson R :=
      Ideal.le_radical.trans (hr.le.trans (ringJacobson_eq_maximalIdeal R).ge)
    exact hJ (Submodule.eq_bot_of_le_smul_of_le_jacobson (Q 1) J
      (IsNoetherian.noetherian J) hd hq)
  have hl : ¬ maximalIdeal R ^ (d - 1) * J ≤ Q 1 * J :=
    Nat.find_min h (show d - 1 < d by omega)
  obtain ⟨z, hz, hz'⟩ := IsConcreteLE.not_le_iff_exists.mp hl
  let w : J := ⟨z, Ideal.mul_le_right hz⟩
  refine ⟨w, fun he => hz' ((D.zero_iff 0 w).mp he), fun a ha => ?_⟩
  rw [← map_smul]
  apply (D.zero_iff 0 (a • w)).mpr
  have hmem := Ideal.mul_mem_mul ha hz
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hdpos] at hmem
  exact hd hmem

variable [Module.Injective R E] {p : ℕ} [ExpChar R p]

/-- The nonuniform kernel theorem directly from the ordinary cleared witness,
weak F-regularity, and the injective presentation.  k₀ and k use zero-based
offsets, i.e. the corresponding parameter powers are k₀+1 and k+1. -/
theorem StagePresentation.strict_kernel (D : StagePresentation J Q b E)
    (hJ : J ≠ ⊥) (hr : (Q 1).radical = maximalIdeal R)
    (hQ : ∀ r : ℕ, Ideal.span {b} * Q r ≤ Q (r + 1))
    (hweak : WeaklyFRegular p R) {w δ t : R} (hδ : δ ≠ 0)
    (hw : ∀ n : ℕ, t ^ n * w ∉ L)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e L)
    (k₀ N : ℕ) :
    ∃ e ≥ N, 0 < e ∧ ∃ k > k₀, thetaKernel p e J Q b k₀ < thetaKernel p e J Q b k := by
  obtain ⟨z, hz, hs⟩ := D.exists_socle hJ hr
  exact exists_strict_kernel_of_hits hweak hQ z.property hδ (D.persists hz)
    (fun e he => D.hit hs hw (hc e he)) k₀ N

/-- The corresponding quantitative assertion, not requiring weak F-regularity:
one fixed colon index suffices for all e and all normalized maps. -/
theorem StagePresentation.kernel_rate {x y z v : R}
    (D : StagePresentation J (parameters x y z v) (x * y * z * v) E)
    (hJ : J ≠ ⊥) (hr : (parameters x y z v 1).radical = maximalIdeal R)
    {w δ t : R} (hw : ∀ n : ℕ, t ^ n * w ∉ L)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e L)
    {c : ℕ} (ht : t ^ c ∈ parameters x y z v 1) :
    ∃ a : ℕ, ∀ e : ℕ, 0 < e → ∀ M ≥ a,
      ∀ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
        IsFrobeniusInverseLinear p e φ → φ δ = 1 →
          let k := stableOffset p e J (parameters_step x y z v)
          M - a < c * (4 * k + 1) ∧ (x = t → M - a < k + 1) := by
  obtain ⟨u, hu, hs⟩ := D.exists_socle hJ hr
  exact exists_uniform_kernel_rate ht u.property (D.persists hu)
    (fun e he => D.hit hs hw (hc e he))

end Consequences

section CompletedKernel

variable [IsNoetherianRing R] [IsLocalRing R] {p : ℕ} [ExpChar R p]
  {E : Type u} [AddCommGroup E] [Module (Hat R) E] [Module.Injective (Hat R) E]

/-- The parameters and the ideal J can be chosen in the completion itself.
The original affine witness is needed only in R.  The two local-duality/weak
F-regularity inputs are explicit; neither is asserted as a theorem here. -/
theorem strict_kernel_hat {I : Ideal R} {t δ w : R}
    (hδ : δ ≠ 0) (hw : ∀ n : ℕ, t ^ n * w ∉ I)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I)
    (hweak : letI := hat_expChar (R := R) p; WeaklyFRegular p (Hat R))
    {J : Ideal (Hat R)} {x y z v : Hat R} (hJ : J ≠ ⊥)
    (hr : (parameters x y z v 1).radical = maximalIdeal (Hat R))
    (D : StagePresentation J (parameters x y z v) (x * y * z * v) E)
    (k₀ N : ℕ) :
    letI := hat_expChar (R := R) p
    let K := fun e => thetaKernel p e J (parameters x y z v) (x * y * z * v)
    ∃ e ≥ N, 0 < e ∧ ∃ k > k₀, K e k₀ < K e k := by
  let := hat_expChar (R := R) p
  obtain ⟨hd, hn, hh⟩ := witnesses_hat hδ hw hc
  exact D.strict_kernel hJ hr (parameters_step x y z v) hweak hd hn hh k₀ N


/-- Quantitative bounds for arbitrary parameters of the completion, using only
normalized inverse-linear maps on R before completion.  No weak F-regularity
hypothesis on the completion is required for this version. -/
theorem kernel_rate_hat {I : Ideal R} {t δ w : R}
    (hδ : δ ≠ 0) (hw : ∀ n : ℕ, t ^ n * w ∉ I)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I)
    {J : Ideal (Hat R)} {x y z v : Hat R} (hJ : J ≠ ⊥)
    (hr : (parameters x y z v 1).radical = maximalIdeal (Hat R))
    (D : StagePresentation J (parameters x y z v) (x * y * z * v) E)
    {c : ℕ} (ht : (algebraMap R (Hat R) t) ^ c ∈ parameters x y z v 1) :
    letI := hat_expChar (R := R) p
    ∃ a : ℕ, ∀ e : ℕ, 0 < e → ∀ M ≥ a,
      ∀ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
        IsFrobeniusInverseLinear p e φ → φ δ = 1 →
          let k := stableOffset p e J (parameters_step x y z v)
          M - a < c * (4 * k + 1) ∧ (x = algebraMap R (Hat R) t → M - a < k + 1) := by
  let := hat_expChar (R := R) p
  obtain ⟨_, hn, hh⟩ := witnesses_hat hδ hw hc
  obtain ⟨a, ha⟩ := D.kernel_rate hJ hr hn hh ht
  refine ⟨a, fun e he M hM φ hφ hφδ => ?_⟩
  obtain ⟨ψ, hψ, hψδ⟩ := hφ.exists_completion_mod_pow (maximalIdeal R) hφδ
  exact ha e he M hM ψ hψ hψδ

end CompletedKernel

section UnboundedPrecision

variable [IsNoetherianRing R] [IsLocalRing R] {p : ℕ} [ExpChar R p]
  {E : Type u} [AddCommGroup E] [Module (Hat R) E] [Module.Injective (Hat R) E]

/-- An alternative to the weak F-regularity input: if the available precision
tends to infinity on the original ring, every fixed stage misses a later
strict increase for *all* sufficiently large Frobenius exponents. -/
theorem eventually_strict_kernel_hat {I : Ideal R} {t δ w : R}
    (hδ : δ ≠ 0) (hw : ∀ n : ℕ, t ^ n * w ∉ I)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I)
    {J : Ideal (Hat R)} {x y z v : Hat R} (hJ : J ≠ ⊥)
    (hr : (parameters x y z v 1).radical = maximalIdeal (Hat R))
    (D : StagePresentation J (parameters x y z v) (x * y * z * v) E)
    (ht : t ∈ maximalIdeal R)
    (hprec : ∀ A : ℕ, ∃ N : ℕ, ∀ e ≥ N, ∃ M ≥ A,
      ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
        IsFrobeniusInverseLinear p e φ ∧ φ δ = 1)
    (k₀ : ℕ) :
    letI := hat_expChar (R := R) p
    let K := fun e => thetaKernel p e J (parameters x y z v) (x * y * z * v)
    ∃ N : ℕ, ∀ e ≥ N, ∃ k > k₀, K e k₀ < K e k := by
  let := hat_expChar (R := R) p
  have ht' : algebraMap R (Hat R) t ∈ (parameters x y z v 1).radical := by
    rw [hr, AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem _ ht
  obtain ⟨c, hc'⟩ := Ideal.mem_radical_iff.mp ht'
  obtain ⟨a, ha⟩ := kernel_rate_hat hδ hw hc hJ hr D hc'
  obtain ⟨N, hN⟩ := hprec (a + c * (4 * k₀ + 1))
  refine ⟨N + 1, fun e he => ?_⟩
  obtain ⟨M, hM, φ, hφ, hφδ⟩ := hN e (by omega)
  let H := parameters_step x y z v
  let k := stableOffset p e J H
  have hk : k₀ < k := by
    have hlt : M - a < c * (4 * k + 1) := (ha e (by omega) M (by omega) φ hφ hφδ).1
    by_contra! hle
    have : c * (4 * k + 1) ≤ c * (4 * k₀ + 1) := Nat.mul_le_mul_left c (by omega)
    omega
  have hmono := thetaKernel_mono p e J H
  refine ⟨k, hk, hmono hk.le, fun hle => hk.not_ge ?_⟩
  apply stableOffset_le p e J H
  intro j hj
  exact le_antisymm (hmono hj) ((stableOffset_spec p e J H j).trans hle)

end UnboundedPrecision

end FRegularity.PaperCompletion
