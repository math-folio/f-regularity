module

public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-! Recognition of an algebra with basis (1,x,x^2) as truncated polynomials. -/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperQuotientIso

open Polynomial
variable {A E : Type*} [CommRing A] [CommRing E] [Algebra A E]

@[expose] noncomputable def cubicIdeal (A : Type*) [CommRing A] : Ideal (Polynomial A) :=
  Ideal.span {(Polynomial.X : Polynomial A) ^ 3}

/-- Faithful action of scalars on the top term suffices for uniqueness of all
three coefficients. -/
theorem cubic_three_terms_unique (x : E) (hx : x^3 = 0)
    (hreg : ∀ a : A, algebraMap A E a * x^2 = 0 → a = 0)
    {a b c : A}
    (h : algebraMap A E a + algebraMap A E b * x + algebraMap A E c * x^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha' : algebraMap A E a * x^2 = 0 := by
    linear_combination x^2 * h - algebraMap A E b * hx - (algebraMap A E c * x) * hx
  have ha := hreg a ha'
  have h' : algebraMap A E b * x + algebraMap A E c * x^2 = 0 := by
    simpa only [ha,map_zero,zero_add] using h
  have hb' : algebraMap A E b * x^2 = 0 := by
    linear_combination x * h' - algebraMap A E c * hx
  have hb := hreg b hb'
  have hc := hreg c (by simpa only [hb,map_zero,zero_mul,zero_add] using h')
  exact ⟨ha,hb,hc⟩

/-- In particular, over a field it is enough that the top power is nonzero. -/
theorem cubic_scalar_faithful_of_field {K : Type*} [Field K] [Algebra K E]
    {x : E} (h : x^2 ≠ 0) (a : K) (ha : algebraMap K E a * x^2 = 0) : a = 0 := by
  by_contra a0
  have hh := congrArg (fun z : E ↦ algebraMap K E a⁻¹ * z) ha
  exact h (by
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ a0, map_one, one_mul, mul_zero] using hh)

/-- The kernel of evaluation equals `(X^3)` given cubic nilpotence
and unique three-term expansion. -/
theorem cubic_aeval_ker (x : E) (hx : x^3 = 0)
    (huniq : ∀ a b c : A, algebraMap A E a + algebraMap A E b * x +
      algebraMap A E c * x^2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    RingHom.ker (Polynomial.aeval x : Polynomial A →ₐ[A] E) = cubicIdeal A := by
  ext p
  rw [RingHom.mem_ker,cubicIdeal,Ideal.mem_span_singleton]
  let f : Polynomial A →ₐ[A] E := Polynomial.aeval x
  have fX : f Polynomial.X = x := Polynomial.aeval_X x
  have fC (a : A) : f (Polynomial.C a) = algebraMap A E a := Polynomial.aeval_C x a
  refine ⟨?_,?_⟩
  · intro hp
    let r : Polynomial A := Polynomial.C (p.coeff 0) +
      Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 2) * Polynomial.X^2
    have hdiv : Polynomial.X^3 ∣ p-r := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      interval_cases d <;> simp [r, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    obtain ⟨g,hg⟩ := hdiv
    have he : f (p-r) = 0 := by rw [hg,map_mul,map_pow,fX,hx,zero_mul]
    have hr : f r = 0 := by
      rw [map_sub, sub_eq_zero] at he
      exact he.symm.trans hp
    have hcoeff := huniq (p.coeff 0) (p.coeff 1) (p.coeff 2)
      (by simpa only [r,map_add,map_mul,map_pow,fX,fC] using hr)
    exact ⟨g, by simpa [r,hcoeff.1,hcoeff.2.1,hcoeff.2.2] using hg⟩
  · rintro ⟨g,rfl⟩
    change f (Polynomial.X^3 * g) = 0
    rw [map_mul,map_pow,fX,hx,zero_mul]

/-- Actual algebra isomorphism, sending the class of the indeterminate
to the specified cubic element. -/
noncomputable def cubic_quotient_equiv (x : E) (hx : x^3 = 0)
    (huniq : ∀ a b c : A, algebraMap A E a + algebraMap A E b * x +
      algebraMap A E c * x^2 = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hspan : ∀ y : E, ∃ a b c : A, y = algebraMap A E a + algebraMap A E b * x +
      algebraMap A E c * x^2) :
    (Polynomial A ⧸ cubicIdeal A) ≃ₐ[A] E := by
  let f : Polynomial A →ₐ[A] E := Polynomial.aeval x
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a,b,c,rfl⟩ := hspan y
    refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X^2,?_⟩
    simp [f]
  exact (Ideal.quotientEquivAlgOfEq A (cubic_aeval_ker x hx huniq).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hf)

theorem cubic_quotient_equiv_X (x : E) (hx : x^3 = 0)
    (huniq : ∀ a b c : A, algebraMap A E a + algebraMap A E b * x +
      algebraMap A E c * x^2 = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hspan : ∀ y : E, ∃ a b c : A, y = algebraMap A E a + algebraMap A E b * x +
      algebraMap A E c * x^2) :
    cubic_quotient_equiv x hx huniq hspan (Ideal.Quotient.mk _ Polynomial.X) = x := by
  simp only [cubic_quotient_equiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk _ _).trans (Polynomial.aeval_X x)

#print axioms cubic_three_terms_unique
#print axioms cubic_scalar_faithful_of_field
#print axioms cubic_aeval_ker
#print axioms cubic_quotient_equiv
#print axioms cubic_quotient_equiv_X


/-- Translate coefficient independence and spanning stated as ideal
memberships to the exact marked quotient isomorphism. -/
theorem cubic_quotient_iso_of_membership {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] (I : Ideal R) (x : R)
    (hc : x^3 ∈ I)
    (hI : ∀ a b c : A, algebraMap A R a + algebraMap A R b * x + algebraMap A R c * x^2 ∈ I →
      a = 0 ∧ b = 0 ∧ c = 0)
    (hs : ∀ y : R, ∃ a b c : A,
      y - (algebraMap A R a + algebraMap A R b * x + algebraMap A R c * x^2) ∈ I) :
    ∃ e : (Polynomial A ⧸ cubicIdeal A) ≃ₐ[A] (R ⧸ I),
      e (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk I x := by
  let q := Ideal.Quotient.mk I
  have hnil : (q x)^3 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
  have huniq (a b c : A) (h : algebraMap A (R ⧸ I) a + algebraMap A (R ⧸ I) b * q x +
      algebraMap A (R ⧸ I) c * (q x)^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
    apply hI
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_add,map_mul,map_pow,Ideal.Quotient.mk_algebraMap] using h
  have hspan (y : R ⧸ I) : ∃ a b c : A, y = algebraMap A (R ⧸ I) a +
      algebraMap A (R ⧸ I) b * q x + algebraMap A (R ⧸ I) c * (q x)^2 := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a,b,c,h⟩ := hs z
    refine ⟨a,b,c,?_⟩
    have hq := Ideal.Quotient.eq_zero_iff_mem.mpr h
    simpa only [map_sub,map_add,map_mul,map_pow,Ideal.Quotient.mk_algebraMap,sub_eq_zero] using hq
  exact ⟨cubic_quotient_equiv (q x) hnil huniq hspan, cubic_quotient_equiv_X (q x) hnil huniq hspan⟩

#print axioms cubic_quotient_iso_of_membership

end FRegularity.PaperQuotientIso
