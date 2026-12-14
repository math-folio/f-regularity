module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The inverse divisorial tower

For a nonzero element a of an ideal J, the degree-n component used here is
(a^n : J^n). This realizes Hom(J^n,B) by evaluating a homomorphism at a^n.
The tools in this file do not postulate that a chosen ideal is canonical.
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperAnti
open scoped Pointwise
open Polynomial

variable {B : Type*} [CommRing B]

noncomputable def level (J : Ideal B) (a : B) (n : ℕ) : Ideal B :=
  (Ideal.span {a^n}).colon (↑(J^n) : Set B)

theorem mem_level {J : Ideal B} {a x : B} {n : ℕ} :
    x ∈ level J a n ↔ ∀ y ∈ J^n, a^n ∣ x*y := by
  simp only [level,Submodule.mem_colon,SetLike.mem_coe,smul_eq_mul,Ideal.mem_span_singleton]

theorem level_le_criterion {J : Ideal B} {a x : B} {n : ℕ} :
    x ∈ level J a n ↔ J^n ≤ (Ideal.span {a^n}).colon ({x} : Set B) := by
  rw [mem_level]
  constructor
  · intro h y hy
    rw [Submodule.mem_colon_singleton,smul_eq_mul,Ideal.mem_span_singleton,mul_comm]
    exact h y hy
  · intro h y hy
    have e := h hy
    rw [Submodule.mem_colon_singleton,smul_eq_mul,Ideal.mem_span_singleton,mul_comm] at e
    exact e

theorem level_zero (J : Ideal B) (a : B) : level J a 0 = ⊤ := by
  exact top_unique fun x _ ↦ mem_level.mpr fun _ _ ↦ by simp

theorem level_mul {J : Ideal B} {a x y : B} {m n : ℕ}
    (hx : x ∈ level J a m) (hy : y ∈ level J a n) :
    x*y ∈ level J a (m+n) := by
  rw [level_le_criterion,pow_add]
  apply Ideal.mul_le.mpr
  intro u hu v hv
  rw [Submodule.mem_colon_singleton,smul_eq_mul,Ideal.mem_span_singleton,
    pow_add,mul_mul_mul_comm,mul_comm u x,mul_comm v y]
  exact mul_dvd_mul (mem_level.mp hx u hu) (mem_level.mp hy v hv)

theorem level_span {ι : Type*} {g : ι → B} {a x : B} {n : ℕ} :
    x ∈ level (Ideal.span (Set.range g)) a n ↔
      ∀ v : Fin n → ι, a^n ∣ x * ∏ i, g (v i) := by
  classical
  have hpow (d : ℕ) : (Ideal.span (Set.range g))^d = Ideal.span (Set.range g ^ d) := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,ih,Ideal.span_mul_span,pow_succ]
  rw [level_le_criterion,hpow,Ideal.span_le]
  constructor
  · intro h v
    have hm : (∏ i, g (v i)) ∈ Set.range g ^ n :=
      Set.mem_pow_iff_prod.mpr ⟨_,fun i ↦ ⟨v i,rfl⟩,rfl⟩
    have he : (∏ i, g (v i)) ∈ (Ideal.span {a^n}).colon ({x} : Set B) := h hm
    rw [Submodule.mem_colon_singleton,smul_eq_mul,Ideal.mem_span_singleton,mul_comm] at he
    exact he
  · intro h y hy
    obtain ⟨f,hf,rfl⟩ := Set.mem_pow_iff_prod.mp hy
    choose v hv using hf
    change (∏ i, f i) ∈ (Ideal.span {a^n}).colon ({x} : Set B)
    rw [Submodule.mem_colon_singleton,smul_eq_mul,Ideal.mem_span_singleton,mul_comm]
    simpa only [hv] using h v

noncomputable def inverseRing (J : Ideal B) (a : B) : Subalgebra B (Polynomial B) where
  carrier := {p | ∀ n, p.coeff n ∈ level J a n}
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul]
    refine Submodule.sum_mem _ (fun i hi ↦ ?_)
    have h := level_mul (hp i.1) (hq i.2)
    rw [Finset.mem_antidiagonal.mp hi] at h
    exact h
  add_mem' := by
    intro p q hp hq n
    rw [coeff_add]
    exact Ideal.add_mem _ (hp n) (hq n)
  algebraMap_mem' := by
    intro r n
    change (C r).coeff n ∈ _
    by_cases hn : n = 0
    · rw [hn,level_zero]; exact Submodule.mem_top
    · rw [coeff_C,ite_eq_right hn]; exact Ideal.zero_mem _
  zero_mem' := by intro n; rw [coeff_zero]; exact Ideal.zero_mem _
  one_mem' := by
    intro n
    by_cases hn : n = 0
    · rw [hn,level_zero]; exact Submodule.mem_top
    · rw [coeff_one,ite_eq_right hn]; exact Ideal.zero_mem _


noncomputable def term (J : Ideal B) (a : B) (n : ℕ) (x : B) (hx : x ∈ level J a n) :
    inverseRing J a := by
  refine ⟨monomial n x,fun j ↦ ?_⟩
  by_cases h : j = n
  · rw [h,coeff_monomial_same]
    exact hx
  · rw [coeff_monomial,Finsupp.single_eq_of_ne h]
    exact Ideal.zero_mem _

section Dual
variable (J : Ideal B) {a : B} (ha : a ∈ J) (n : ℕ)

private theorem dual_exchange (I : Ideal B) (f : I →ₗ[B] B) (x y : I) :
    x.val * f y = y.val * f x := by
  have e : x.val • y = y.val • x := Subtype.ext (mul_comm _ _)
  rw [← smul_eq_mul, ← smul_eq_mul, ← f.map_smul, ← f.map_smul, e]

/-- The dual J^{-n}, realized inside B by multiplying by a^n. -/
noncomputable def evalLevel : (↥(J^n) →ₗ[B] B) →ₗ[B] level J a n where
  toFun f := ⟨f ⟨a^n,Ideal.pow_mem_pow ha n⟩, by
    apply mem_level.mpr
    intro x hx
    refine ⟨f ⟨x,hx⟩,?_⟩
    rw [mul_comm]
    exact dual_exchange _ f ⟨x,hx⟩ ⟨a^n,Ideal.pow_mem_pow ha n⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalLevel_bijective [IsDomain B] (hne : a ≠ 0) : Function.Bijective (evalLevel J ha n) := by
  have h := pow_ne_zero n hne
  let u : ↥(J^n) := ⟨a^n,Ideal.pow_mem_pow ha n⟩
  constructor
  · intro f g he
    have hf : f u = g u := congrArg Subtype.val he
    apply LinearMap.ext
    intro x
    apply mul_left_cancel₀ h
    change u.val * f x = u.val * g x
    rw [dual_exchange,dual_exchange _ g, hf]
  · intro w
    have he (x : ↥(J^n)) : ∃ y : B, w.val * x.val = a^n*y :=
      mem_level.mp w.property x.val x.property
    choose f hf using he
    let g : ↥(J^n) →ₗ[B] B := {
      toFun := f
      map_add' := by
        intro x y
        apply mul_left_cancel₀ h
        rw [← hf,mul_add,← hf,← hf]
        exact mul_add _ _ _
      map_smul' := by
        intro r x
        apply mul_left_cancel₀ h
        change a^n * f (r • x) = a^n * (r * f x)
        rw [← hf,mul_left_comm (a^n) r (f x),← hf]
        exact mul_left_comm _ _ _ }
    refine ⟨g,Subtype.ext ?_⟩
    change f u = w.val
    apply mul_left_cancel₀ h
    rw [← hf]
    exact mul_comm _ _

end Dual

section Chain
variable {J : Ideal B} {a : B} {E : Type*} [AddCommGroup E]
local notation "A" => inverseRing J a

theorem strict_span (w : ℕ → B) (hw : ∀ i, w i ∈ level J a i)
    (m : ℕ) (χ : B →+ E) (s : B) (hn : χ (s*w m) ≠ 0)
    (hz : ∀ i < m, ∀ x ∈ level J a (m-i), χ (x*w i) = 0) :
    algebraMap B A s * term J a m (w m) (hw m) ∉
      Ideal.span ((fun i ↦ term J a i (w i) (hw i)) '' Set.Iio m) := by
  let W (i : ℕ) := term J a i (w i) (hw i)
  let D : Ideal A := {
    carrier := {p | ∀ q : A, χ ((q.val * p.val).coeff m) = 0}
    zero_mem' := by
      intro q
      change χ ((q.val * 0).coeff m) = 0
      rw [mul_zero,coeff_zero,map_zero]
    add_mem' := by
      intro p r hp hr q
      change χ ((q.val * (p.val + r.val)).coeff m) = 0
      rw [mul_add,coeff_add,map_add,hp q,hr q,add_zero]
    smul_mem' := by
      intro x p hp q
      change χ ((q.val * (x.val * p.val)).coeff m) = 0
      rw [← mul_assoc]
      exact hp (q*x) }
  have hD : Ideal.span (W '' Set.Iio m) ≤ D := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩ q
    have h : i < m := hi
    change χ ((q.val * monomial i (w i)).coeff m) = 0
    have he := coeff_mul_monomial q.val i (m-i) (w i)
    rw [Nat.sub_add_cancel h.le] at he
    rw [he]
    exact hz i h _ (q.property _)
  intro h
  have he := hD h (1 : A)
  change χ (((1 : Polynomial B) * (C s * monomial m (w m))).coeff m) = 0 at he
  rw [one_mul,coeff_C_mul,coeff_monomial_same] at he
  exact hn he

theorem localized_obstruction (M : Submonoid B) (L : Type*) [CommRing L] [Algebra A L]
    [IsLocalization (M.map (algebraMap B A)) L]
    (w : ℕ → B) (hw : ∀ i, w i ∈ level J a i)
    (χ : ℕ → B →+ E)
    (hn : ∀ m, ∀ s ∈ M, χ m (s*w m) ≠ 0)
    (hz : ∀ m, ∀ i < m, ∀ x ∈ level J a (m-i), χ m (x*w i) = 0) :
    ¬ IsNoetherianRing L := by
  let W (i : ℕ) := term J a i (w i) (hw i)
  let I (m : ℕ) := Ideal.span (W '' Set.Iio m)
  let D : ℕ →o Ideal L := {
    toFun := fun m ↦ (I m).map (algebraMap A L)
    monotone' := fun _ _ h ↦ Ideal.map_mono
      (Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio h))) }
  intro h
  obtain ⟨m,hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian L L) D
  have he : algebraMap A L (W m) ∈ (I m).map (algebraMap A L) := by
    change _ ∈ D m
    rw [hm (m+1) (Nat.le_succ m)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m,Nat.lt_succ_self m,rfl⟩)
  obtain ⟨_,⟨s,hs,rfl⟩,hrel⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (M.map (algebraMap B A)) L (I m) (W m)).mp he
  exact strict_span w hw m (χ m) s (hn m s hs) (hz m) hrel

end Chain
end FRegularity.PaperAnti
