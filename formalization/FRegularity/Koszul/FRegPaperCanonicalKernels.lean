module

public import FRegularity.Koszul.FRegPaperCanonicalModel
public import FRegularity.Completion.FRegPaperRealVertexRates

/-!
# All canonical ideals, arbitrary parameters, and the stabilization rate

[Source: Theorem koszul and Corollary kernel-rate](../../../english/sec-completion.tex#L150).
The paper uses positive stages r. Internally the kernel at stage r is
stored at offset r-1. In particular the numerator of the lower limit is
the one-based stage. We obtain failure at every sufficiently large e.
-/

public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperDual
open PaperCompletion PaperPrecision IsLocalRing Filter

universe u

section Kernels

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {p : ℕ} [ExpChar R p] [Fact p.Prime] {t : R}
local notation "T" => Hat R

/-- Statement for a single ideal. The ordinary injective model is no
longer a hypothesis of this statement. -/
@[expose] def KoszulStatement (p : ℕ) [ExpChar R p] (t : R) (J : Ideal T) : Prop :=
  letI := hat_expChar (R := R) p
  ∀ x y z v : T, (parameters x y z v 1).radical = maximalIdeal T →
    let K := fun e => thetaKernel p e J (parameters x y z v) (x * y * z * v)
    let r := fun e => stableOffset (R := T) p e J (parameters_step x y z v) + 1
    let L := liminf (fun e => (((r e : ℝ) / Real.sqrt ((p : ℝ)^e)) : EReal)) atTop
    (∀ r₀ : ℕ, 1 ≤ r₀ → ∃ E : ℕ, 1 ≤ E ∧ ∀ e ≥ E, ∃ r > r₀, K e (r₀ - 1) < K e (r - 1)) ∧
    (∀ c : ℕ, 0 < c → (algebraMap R T t) ^ c ∈ parameters x y z v 1 →
      ((Real.sqrt (2/27) / (4*(c : ℝ)) : ℝ) : EReal) ≤ L ∧
        (x = algebraMap R T t → ((Real.sqrt (2/27) : ℝ) : EReal) ≤ L))


theorem koszul_of_ordinary
    (ht : t ∈ maximalIdeal R) (h : KernelTarget p t)
    {J : Ideal T} (hJ : J ≠ ⊥) (ho : Ordinary J) : KoszulStatement p t J := by
  let := hat_expChar (R := R) p
  intro x y z v hr
  obtain ⟨U, _, _, _, ⟨D⟩⟩ := ho x y z v hr
  constructor
  · intro r₀ hr₀
    have ht' : algebraMap R T t ∈ (parameters x y z v 1).radical := by
      rw [hr, AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem _ ht
    obtain ⟨c, hc⟩ := Ideal.mem_radical_iff.mp ht'
    obtain ⟨C, E, hE⟩ := h hJ hr D hc
    let B := 27 * (4 * c * r₀ + C) ^ 2
    refine ⟨max 1 (max E B), le_max_left _ _, ?_⟩
    intro e he
    have he' := (le_max_right 1 _).trans he
    let k := stableOffset (R := T) p e J (parameters_step x y z v)
    have hk : r₀ ≤ k := by
      by_contra! hn
      have hu : 2 * p ^ e ≤ B :=
        (hE e ((le_max_left _ _).trans he')).1.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show k + 1 ≤ r₀ from hn)) _) _))
      have hh : B ≤ e := (le_max_right _ _).trans he'
      have : e < p ^ e := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
      omega
    have hk' : r₀ - 1 < k := by omega
    refine ⟨k + 1, by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    let hQ := parameters_step x y z v
    have hm := thetaKernel_mono p e J hQ
    refine ⟨hm hk'.le, ?_⟩
    intro hle
    apply hk'.not_ge
    apply stableOffset_le p e J hQ
    exact fun j hj => le_antisymm (hm hj) ((stableOffset_spec p e J hQ j).trans hle)
  · exact fun c hc htc => h.liminf hJ hr D hc htc

end Kernels


section Body

variable {P B : Type u} [CommRing P] [CommRing B] [Algebra P B]
  (rs : List P) {R : Type u} [CommRing R] [Algebra B R] [IsLocalRing R] [IsNoetherianRing R]
  {p : ℕ} [ExpChar R p] [Fact p.Prime] {t : R}
local notation "I" => Ideal.ofList rs
local notation "A" => AdicCompletion I P
local notation "T" => Hat R

/-- Every realization of Hom_A(T,A) as an ideal, not just a chosen one. -/
@[expose] def CanonicalKernels (p : ℕ) [ExpChar R p] (t : R) (b : Module.Basis (Fin 7) P B) :
    Prop :=
  let f := (algebraMap R T).comp (algebraMap B R)
  ∃ F : A →+* T,
    (∀ a : P, F (algebraMap P A a) = f (algebraMap P B a)) ∧
    (((I).map (algebraMap P A)).map F).radical = maximalIdeal T ∧
    (letI := F.toAlgebra
     (∃ e : Module.Basis (Fin 7) A T, ∀ i, e i = f (b i)) ∧
       OrdinaryDuality A T ∧
       (∀ J : Ideal T, Nonempty (IdealDual A T J) → KoszulStatement p t J))

theorem canonical_kernels (b : Module.Basis (Fin 7) P B)
    (ht : t ∈ maximalIdeal R) (h : KernelTarget p t) (D : CanonicalChart rs R b) :
    CanonicalKernels rs p t b := by
  obtain ⟨F, hF, hr, HD⟩ := D
  let := F.toAlgebra
  obtain ⟨he, hdual⟩ := HD
  refine ⟨F, hF, hr, he, hdual, fun J hJ => ?_⟩
  obtain ⟨hn, ho⟩ := hdual.2 J hJ
  exact koszul_of_ordinary ht h hn ho

end Body

end FRegularity.PaperDual
