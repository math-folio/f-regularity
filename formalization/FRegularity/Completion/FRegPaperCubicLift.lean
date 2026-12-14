module

public import FRegularity.Localization.FRegPaperCubicIso
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Lifting three-term coordinates over a formal parameter

A single nonvanishing test on the top power detects all coefficient
relations. Generation is lifted from the closed fibre using completeness
of the source and separatedness of the target, without presupposing
finite generation of the target over the coefficient ring.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperQuotientIso

open Ideal
variable {A E : Type*} [CommRing A] [CommRing E] [Algebra A E]

/-- Data needed to recognize a cubic section and its reduced quotient. -/
structure CubicPresentation (A E : Type*) [CommRing A] [CommRing E] [Algebra A E]
    (x : E) : Prop where
  cube : x^3 = 0
  top : ∀ a : A, algebraMap A E a * x^2 = 0 → a = 0
  span : ∀ y : E, ∃ a b c : A, y =
    algebraMap A E a + algebraMap A E b * x + algebraMap A E c * x^2

theorem CubicPresentation.marked {x : E} (h : CubicPresentation A E x) :
    ∃ e : (Polynomial A ⧸ cubicIdeal A) ≃ₐ[A] E,
      e (Ideal.Quotient.mk _ Polynomial.X) = x :=
  ⟨_, cubic_quotient_equiv_X x h.cube
    (fun _ _ _ => cubic_three_terms_unique x h.cube h.top) h.span⟩

private theorem precomplete_fin (I : Ideal A) [IsPrecomplete I A] (n : ℕ) :
    IsPrecomplete I (Fin n → A) := by
  apply AdicCompletion.of_surjective_iff.mp
  intro y
  let e := AdicCompletion.piEquivFin I n
  choose a ha using fun i => AdicCompletion.of_surjective I A (e y i)
  refine ⟨a, e.injective ?_⟩
  funext i
  change (AdicCompletion.piEquivFin I n (AdicCompletion.of I _ a)) i = e y i
  rw [AdicCompletion.piEquivFin_apply]
  change AdicCompletion.map I (LinearMap.proj i) (AdicCompletion.of I _ a) = e y i
  rw [AdicCompletion.map_of]
  exact ha i

private theorem cubic_span_lift (I : Ideal A) [IsPrecomplete I A] [IsHausdorff I E]
    (x : E) (hs : ∀ y : E, ∃ a b c : ℕ, y - (a + b * x + c * x^2) ∈
      I.map (algebraMap A E)) :
    ∀ y : E, ∃ a b c : A, y =
      algebraMap A E a + algebraMap A E b * x + algebraMap A E c * x^2 := by
  let := precomplete_fin I 3
  let f : (Fin 3 → A) →ₗ[A] E :=
    (LinearMap.proj 0).smulRight (1 : E) + (LinearMap.proj 1).smulRight x +
    (LinearMap.proj 2).smulRight (x^2)
  have hf (v : Fin 3 → A) : f v = algebraMap A E (v 0) +
      algebraMap A E (v 1) * x + algebraMap A E (v 2) * x^2 := by
    simp only [f, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Algebra.smul_def, mul_one]
  have hsur : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro z
    let V := (I • ⊤ : Submodule A E)
    obtain ⟨y, rfl⟩ := V.mkQ_surjective z
    obtain ⟨a,b,c,h⟩ := hs y
    let v : Fin 3 → A := fun i => if i = 0 then a else if i = 1 then b else c
    refine ⟨v, ?_⟩
    change V.mkQ (f v) = V.mkQ y
    rw [eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change y - f v ∈ I • (⊤ : Submodule A E)
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hf]
    simpa [v] using h
  intro y
  obtain ⟨v, rfl⟩ := hsur y
  exact ⟨v 0, v 1, v 2, hf v⟩

section Series
variable {k : Type*} [Field k] [Algebra (PowerSeries k) E]
local notation "V" => PowerSeries k
local notation "π" => (PowerSeries.X : V)

theorem cubic_presentation_of_reduction [IsHausdorff (Ideal.span {π}) E]
    (x : E) (hx : x^3 = 0)
    (ht : ∀ n : ℕ, algebraMap V E π ^ n * x^2 ≠ 0)
    (hs : ∀ y : E, ∃ a b c : ℕ,
      y - (a + b * x + c * x^2) ∈ Ideal.span {algebraMap V E π}) :
    CubicPresentation V E x := by
  refine ⟨hx, ?_, cubic_span_lift (Ideal.span {π}) x ?_⟩
  · intro f hf
    by_contra hne
    have hu := (PowerSeries.isUnit_divided_by_X_pow_order hne).map (algebraMap V E)
    apply ht f.order.toNat
    apply hu.mul_right_inj.mp
    rw [mul_zero, ← mul_assoc, mul_comm _ (_ ^ f.order.toNat), ← map_pow, ← map_mul,
      PowerSeries.X_pow_order_mul_divXPowOrder]
    exact hf
  · rw [Ideal.map_span, Set.image_singleton]
    exact hs

end Series
end FRegularity.PaperQuotientIso

namespace FRegularity.PaperQuotientIso

variable {A E : Type*} [CommRing A] [IsDomain A] [CommRing E] [Algebra A E]

private theorem scalar_reg {x : E} (h : CubicPresentation A E x) {a : A} (ha : a ≠ 0)
    {y : E} (hy : algebraMap A E a * y = 0) : y = 0 := by
  obtain ⟨b,c,d,rfl⟩ := h.span y
  have hz : algebraMap A E (a*b) + algebraMap A E (a*c) * x +
      algebraMap A E (a*d) * x^2 = 0 := by
    simpa only [map_mul, mul_add, ← mul_assoc] using hy
  obtain ⟨hb,hc,hd⟩ := cubic_three_terms_unique x h.cube h.top hz
  simp only [(mul_eq_zero.mp hb).resolve_left ha, (mul_eq_zero.mp hc).resolve_left ha,
    (mul_eq_zero.mp hd).resolve_left ha, map_zero, zero_mul, add_zero]

/-- A non-nilpotent element of the cubic algebra is regular. -/
theorem CubicPresentation.regular {x : E} (h : CubicPresentation A E x)
    {u y : E} (hy : y^3 ≠ 0) (hu : u*y = 0) : u = 0 := by
  obtain ⟨a,b,c,hv⟩ := h.span y
  let v := algebraMap A E b + algebraMap A E c * x
  have h' : y = algebraMap A E a + x*v := by
    rw [hv]
    dsimp [v]
    ring
  have ha : a ≠ 0 := by
    intro he
    apply hy
    rw [h', he, map_zero, zero_add, mul_pow, h.cube, zero_mul]
  rw [h'] at hu
  have hw : ∀ z : E, z * (x*u) = 0 → z * u = 0 := by
    intro z hz
    apply scalar_reg h ha
    linear_combination z * hu - v * hz
  have ht : x^2*u = 0 := hw _ (by rw [← mul_assoc, ← pow_succ, h.cube, zero_mul])
  have hx : x*u = 0 := hw _ (by rwa [← mul_assoc, ← sq])
  simpa only [one_mul] using hw 1 (by rw [one_mul, hx])

section Main
open Ideal

variable {S : Type*} [CommRing S] [Algebra A S]
variable {K P : Ideal S} {x : S}

omit [IsDomain A] in
private theorem reduced_bijective
    (h : CubicPresentation A (S ⧸ K) (Ideal.Quotient.mk K x))
    (hp : P = K ⊔ Ideal.span {x}) :
    Function.Bijective (algebraMap A (S ⧸ P)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro a ha
    have ha' : algebraMap A S a ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp ha
    rw [hp] at ha'
    obtain ⟨b,hb,c,hc,hbc⟩ := Submodule.mem_sup.mp ha'
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hc
    apply h.top a
    change Ideal.Quotient.mk K (algebraMap A S a) * Ideal.Quotient.mk K x ^ 2 = 0
    rw [← hbc, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add, map_mul,
      mul_comm (Ideal.Quotient.mk K x) _, mul_assoc, ← pow_succ', h.cube, mul_zero]
  · intro w
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨a,b,c,hv⟩ := h.span (Ideal.Quotient.mk K v)
    have hkp : K ≤ P := by rw [hp]; exact le_sup_left
    have hx : Ideal.Quotient.mk P x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((show Ideal.span {x} ≤ P by rw [hp]; exact le_sup_right)
        (Ideal.mem_span_singleton_self x))
    have hh := congrArg (Ideal.Quotient.factorₐ A hkp) hv
    refine ⟨a, ?_⟩
    rw [map_add, map_add, AlgHom.commutes] at hh
    simpa [hx] using hh.symm

theorem CubicPresentation.primary
    (h : CubicPresentation A (S ⧸ K) (Ideal.Quotient.mk K x))
    (hp : P = K ⊔ Ideal.span {x}) :
    Nonempty (A ≃ₐ[A] (S ⧸ P)) ∧ P.IsPrime ∧ K.radical = P ∧ K.IsPrimary := by
  let e : A ≃ₐ[A] S ⧸ P :=
    AlgEquiv.ofBijective (Algebra.ofId A _) (reduced_bijective h hp)
  have hprime : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).mp (e.toRingEquiv.isDomain_iff.mp inferInstance)
  have hkp : K ≤ P := by rw [hp]; exact le_sup_left
  refine ⟨⟨e⟩, hprime, le_antisymm (hprime.radical_le_iff.mpr hkp) ?_, ?_⟩
  · rw [hp, sup_le_iff, span_singleton_le_iff_mem]
    exact ⟨le_radical, 3, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_pow, h.cube])⟩
  · apply Ideal.isPrimary_iff.mpr
    refine ⟨ne_top_of_le_ne_top hprime.ne_top hkp, ?_⟩
    intro u v huv
    by_cases hv : v^3 ∈ K
    · exact .inr ⟨3,hv⟩
    left
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply h.regular (y := Ideal.Quotient.mk K v)
    · rwa [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem]
    · rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem]

end Main

end FRegularity.PaperQuotientIso

#print axioms FRegularity.PaperQuotientIso.CubicPresentation.primary

#print axioms FRegularity.PaperQuotientIso.CubicPresentation.marked
#print axioms FRegularity.PaperQuotientIso.cubic_presentation_of_reduction
