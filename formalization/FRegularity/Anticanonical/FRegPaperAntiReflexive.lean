module

public import FRegularity.Anticanonical.FRegPaperAntiAlgebra
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Reflexive powers and inverse powers

The evaluation ideal (b : H) represents H^∨ when b is a nonzero
element of H. Twice the same construction gives H^∨∨. In a normal
Noetherian domain, the tower indexed by J is exactly the sequence
of reflexive powers of (a : J), with ordinary multiplication in R.
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
namespace FRegularity.PaperAnti
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R]

noncomputable def complement (a : R) (H : Ideal R) : Ideal R :=
  (Ideal.span {a}).colon (↑H : Set R)

noncomputable def reflexivePower (J : Ideal R) (a : R) (n : ℕ) : Ideal R :=
  complement (a^n) (level J a n)

theorem mem_complement {a x : R} {H : Ideal R} :
    x ∈ complement a H ↔ ∀ y ∈ H, a ∣ x*y := by
  simp only [complement,Submodule.mem_colon,SetLike.mem_coe,smul_eq_mul,Ideal.mem_span_singleton]

theorem complement_contains (a : R) (H : Ideal R) : a ∈ complement a H :=
  mem_complement.mpr fun _ _ ↦ dvd_mul_right _ _

theorem complement_le {a : R} {G H : Ideal R} (h : G ≤ H) :
    complement a H ≤ complement a G :=
  fun _ hx ↦ mem_complement.mpr fun y hy ↦ mem_complement.mp hx y (h hy)

theorem double_contains (a : R) (H : Ideal R) : H ≤ complement a (complement a H) := by
  intro x hx
  exact mem_complement.mpr fun y hy ↦ mul_comm y x ▸ mem_complement.mp hy x hx

theorem triple (a : R) (H : Ideal R) :
    complement a (complement a (complement a H)) = complement a H :=
  le_antisymm (complement_le (double_contains a H)) (double_contains _ _)

theorem complement_principal [IsDomain R] {a : R} {H : Ideal R} (ha : a ∈ H) (hne : a ≠ 0)
    (h : H.IsPrincipal) : (complement a H).IsPrincipal := by
  let b := Submodule.IsPrincipal.generator H
  obtain ⟨c,hc⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd H).mp ha
  change a = b*c at hc
  have hb : b ≠ 0 := fun h0 ↦ hne (by rw [hc,h0,zero_mul])
  have he : complement a H = Ideal.span {c} := by
    ext x
    rw [mem_complement,Ideal.mem_span_singleton,hc]
    constructor
    · intro hy
      have h' := hy b (Submodule.IsPrincipal.generator_mem H)
      rw [mul_comm x b] at h'
      exact (mul_dvd_mul_iff_left hb).mp h'
    · intro hx y hy
      rw [mul_comm x y]
      exact mul_dvd_mul ((Submodule.IsPrincipal.mem_iff_generator_dvd H).mp hy) hx
  rw [he]
  infer_instance

theorem nonprincipal_reflexive [IsDomain R] {J : Ideal R} {a : R} {n : ℕ} (ha : a ∈ J)
    (hne : a ≠ 0) (h : ¬ (level J a n).IsPrincipal) :
    ¬ (reflexivePower J a n).IsPrincipal := by
  intro hp
  have he : complement (a^n) (reflexivePower J a n) = level J a n := triple _ (J^n)
  have hh : a^n ∈ reflexivePower J a n := double_contains (a^n) (J^n) (Ideal.pow_mem_pow ha n)
  exact h (he ▸ complement_principal hh (pow_ne_zero _ hne) hp)

theorem dual_complement [IsDomain R] (H : Ideal R) {b : R} (hb : b ∈ H) (hne : b ≠ 0) :
    Nonempty (Module.Dual R (↥H) ≃ₗ[R] complement b H) := by
  have h : Nonempty ((↥(H^1) →ₗ[R] R) ≃ₗ[R] level H b 1) :=
    ⟨LinearEquiv.ofBijective (evalLevel H hb 1) (evalLevel_bijective H hb 1 hne)⟩
  have h' : Nonempty (Module.Dual R (↥(H^1)) ≃ₗ[R] complement (b^1) (H^1)) := h
  rw [pow_one H,pow_one b] at h'
  exact h'

theorem double_dual [IsDomain R] (J : Ideal R) {a : R} (ha : a ∈ J) (hne : a ≠ 0) (n : ℕ) :
    Nonempty (Module.Dual R (Module.Dual R (↥(J^n))) ≃ₗ[R] reflexivePower J a n) := by
  let e := LinearEquiv.ofBijective (evalLevel J ha n) (evalLevel_bijective J ha n hne)
  have h : a^n ∈ level J a n := complement_contains _ _
  obtain ⟨u⟩ := dual_complement (level J a n) h (pow_ne_zero n hne)
  exact ⟨e.symm.dualMap.trans u⟩

section Normal
variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

theorem stable_quotient {J : Ideal R} {a b x : R} (ha : a ≠ 0) (hb : b ∈ J) (hb0 : b ≠ 0)
    (h : ∀ y ∈ J, ∃ z ∈ J, x*y = a*z) : a ∣ x := by
  let K := FractionRing R
  let f := algebraMap R K
  let q := f x / f a
  have hf : Function.Injective f := IsFractionRing.injective R K
  have hfa : f a ≠ 0 := (map_ne_zero_iff f hf).mpr ha
  let T : Subalgebra R K := {
    carrier := {u | ∀ y ∈ J, ∃ z ∈ J, u * f y = f z}
    add_mem' := by
      intro u v hu hv y hy
      obtain ⟨y₁,hy₁,e₁⟩ := hu y hy
      obtain ⟨y₂,hy₂,e₂⟩ := hv y hy
      exact ⟨y₁+y₂,J.add_mem hy₁ hy₂,by rw [add_mul,e₁,e₂,map_add]⟩
    mul_mem' := by
      intro u v hu hv y hy
      obtain ⟨y₁,hy₁,e₁⟩ := hv y hy
      obtain ⟨y₂,hy₂,e₂⟩ := hu y₁ hy₁
      exact ⟨y₂,hy₂,by rw [mul_assoc,e₁,e₂]⟩
    algebraMap_mem' := by
      intro r y hy
      exact ⟨r*y,J.mul_mem_left r hy,(map_mul f r y).symm⟩
    zero_mem' := by intro y _; exact ⟨0,J.zero_mem,by rw [zero_mul,map_zero]⟩
    one_mem' := by intro y hy; exact ⟨y,hy,one_mul _⟩ }
  have hq : q ∈ T := by
    intro y hy
    obtain ⟨z,hz,e⟩ := h y hy
    refine ⟨z,hz,?_⟩
    unfold q
    rw [div_mul_eq_mul_div,div_eq_iff hfa,← map_mul,e,map_mul,mul_comm]
  have hb' (u : T) : ∃ z : R, u.val*f b = f z := by
    obtain ⟨z,_,hz⟩ := u.property b hb
    exact ⟨z,hz⟩
  choose g hg using hb'
  let l : T →ₗ[R] R := {
    toFun := g
    map_add' := by
      intro u v
      apply hf
      rw [map_add,← hg,← hg,← hg]
      exact add_mul _ _ _
    map_smul' := by
      intro r u
      apply hf
      change f (g (r • u)) = f (r * g u)
      rw [map_mul,← hg,← hg]
      change (r • u.val)*f b = f r * (u.val * f b)
      rw [Algebra.smul_def,mul_assoc] }
  have hl : Function.Injective l := by
    intro u v he
    have hh := congrArg f (show g u = g v from he)
    rw [← hg, ← hg] at hh
    exact Subtype.ext (mul_right_cancel₀ ((map_ne_zero_iff f hf).mpr hb0) hh)
  have ht : Module.Finite R T := Module.Finite.of_injective l hl
  have hi : IsIntegral R q := IsIntegral.of_mem_of_fg T (Module.Finite.iff_fg.mp ht) q hq
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hmul := (eq_div_iff hfa).mp hu
  refine ⟨u,hf ?_⟩
  rw [map_mul,mul_comm (f a)]
  exact hmul.symm


theorem one_cancel (J : Ideal R) {a : R} (ha : a ∈ J) (hne : a ≠ 0)
    {x : R} {n : ℕ} (h : ∀ y ∈ J * complement a J, a^(n+1) ∣ x*y) :
    a^n ∣ x := by
  apply stable_quotient (pow_ne_zero n hne) (complement_contains a J) hne
  intro y hy
  have hy' := h (a*y) (Ideal.mul_mem_mul ha hy)
  rw [pow_succ',mul_left_comm x,mul_dvd_mul_iff_left hne] at hy'
  obtain ⟨z,hz⟩ := hy'
  refine ⟨z,mem_complement.mpr fun u hu ↦ ?_,hz⟩
  have he := h (y*u) (mul_comm u y ▸ Ideal.mul_mem_mul hu hy)
  rwa [pow_succ,← mul_assoc,hz,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero n hne)] at he

theorem iter_cancel (J : Ideal R) {a : R} (ha : a ∈ J) (hne : a ≠ 0)
    {x : R} {n m : ℕ} (h : ∀ y ∈ (J * complement a J)^m, a^(n+m) ∣ x*y) :
    a^n ∣ x := by
  induction m with
  | zero => simpa using h 1 (by simp)
  | succ m ih =>
    apply ih
    intro y hy
    apply one_cancel J ha hne (n := n+m)
    intro z hz
    rw [mul_assoc]
    exact h (y*z) (by rw [pow_succ];exact Ideal.mul_mem_mul hy hz)

theorem inverse_power (J : Ideal R) {a : R} (ha : a ∈ J) (hne : a ≠ 0) (n : ℕ) :
    level J a n = reflexivePower (complement a J) a n := by
  have hp : (complement a J)^n ≤ level J a n := by
    induction n with
    | zero => rw [level_zero]; exact le_top
    | succ n ih =>
      rw [pow_succ]
      apply Ideal.mul_le.mpr
      intro x hx y hy
      have hy' : y ∈ level J a 1 := by simpa only [level,pow_one,complement] using hy
      exact level_mul (ih hx) hy'
  apply le_antisymm
  · intro x hx
    refine mem_complement.mpr fun y hy ↦ iter_cancel J ha hne (m := n) ?_
    rw [mul_pow]
    have hcolon : J^n * (complement a J)^n ≤
        (Ideal.span {a^(n+n)}).colon ({x*y} : Set R) := by
      apply Ideal.mul_le.mpr
      intro u hu v hv
      rw [Submodule.mem_colon_singleton,smul_eq_mul,Ideal.mem_span_singleton,
        pow_add,mul_mul_mul_comm,mul_comm u x,mul_comm v y]
      exact mul_dvd_mul (mem_level.mp hx u hu) (mem_level.mp hy v hv)
    intro z hz
    have he := hcolon hz
    rwa [Submodule.mem_colon_singleton,smul_eq_mul,Ideal.mem_span_singleton,mul_comm] at he
  · have h := complement_le (a := a^n) (complement_le (a := a^n) hp)
    exact h.trans (triple (a^n) (J^n)).le

end Normal
end FRegularity.PaperAnti
