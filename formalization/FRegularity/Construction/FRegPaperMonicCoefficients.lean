import FRegularity.GenericFiber.FGenericFiberQuotientArithmetic
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000

namespace FRegularity.PaperMonic
noncomputable section
universe u
variable {C : Type u} [CommRing C]

/-- Exact power-ideal criterion in one distinguished indeterminate. -/
theorem polynomial_pair_power_iff (c : C) (n : ℕ) (p : Polynomial C) :
    p ∈ (Ideal.span {Polynomial.X,Polynomial.C c} : Ideal (Polynomial C))^n ↔
      ∀ i<n, c^(n-i) ∣ p.coeff i := by
  induction n generalizing p with
  | zero =>
    simp
  | succ n ih =>
    constructor
    · intro hp i hi
      rw [fiber_pair_power_succ,Submodule.mem_sup] at hp
      obtain ⟨a,ha,b,hb,hw⟩ := hp
      obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
      have he (j : ℕ) : (((Polynomial.C c)^(n+1))*u).coeff j =
          c^(n+1)*u.coeff j := by
        rw [← map_pow,Polynomial.coeff_C_mul]
      cases i with
      | zero =>
        rw [← hw,Polynomial.coeff_add,he,Polynomial.coeff_X_mul_zero,add_zero,Nat.sub_zero]
        exact dvd_mul_right _ _
      | succ i =>
        rw [← hw,Polynomial.coeff_add,he,Polynomial.coeff_X_mul,Nat.succ_sub_succ_eq_sub]
        apply dvd_add
        · exact dvd_mul_of_dvd_left (pow_dvd_pow c (by omega)) _
        · exact (ih v).mp hv i (by omega)
    · intro hp
      have hv : p.divX ∈ (Ideal.span {Polynomial.X,Polynomial.C c} : Ideal (Polynomial C))^n := by
        apply (ih _).mpr
        intro i hi
        rw [Polynomial.coeff_divX]
        simpa only [Nat.succ_sub_succ_eq_sub] using hp (i+1) (by omega)
      have hc0 := hp 0 (by omega)
      rw [Nat.sub_zero] at hc0
      obtain ⟨q,hq⟩ := hc0
      have hC : Polynomial.C (p.coeff 0) ∈ Ideal.span {((Polynomial.C c)^(n+1))} := by
        apply Ideal.mem_span_singleton.mpr
        exact ⟨Polynomial.C q, by rw [hq,map_mul,map_pow]⟩
      rw [fiber_pair_power_succ,← Polynomial.X_mul_divX_add p]
      apply Ideal.add_mem _
      · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_mul.mpr ⟨p.divX,hv,rfl⟩)
      · exact Ideal.mem_sup_left hC

variable {A : Type u} [CommRing A]
local notation "S" => InterpolationPolynomialRing A
local notation "U" => MvPolynomial (Fin 2) A
local notation "Fₓ" => MvPolynomial.finSuccEquiv A 2

def edgeCubic (t : A) : U :=
    (MvPolynomial.X 0)^3 - (MvPolynomial.C t)*(MvPolynomial.X 1)^3

theorem finSuccEquiv_difference_zero (t : A) :
    Fₓ (interpolationDifference t (MvPolynomial.X : Fin 3 → S) 0) =
      Polynomial.C (edgeCubic t) := by
  have hc : Fₓ (MvPolynomial.C t) = Polynomial.C (MvPolynomial.C t) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  have h1 : Fₓ (MvPolynomial.X (1:Fin 3)) = Polynomial.C (MvPolynomial.X (0:Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (R := A) (n := 2) (j := 0)
  have h2 : Fₓ (MvPolynomial.X (2:Fin 3)) = Polynomial.C (MvPolynomial.X (1:Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (R := A) (n := 2) (j := 1)
  change Fₓ ((MvPolynomial.X (1:Fin 3))^3 - MvPolynomial.C t*(MvPolynomial.X (2:Fin 3))^3) = _
  simp only [map_sub,map_pow,map_mul,hc,h1,h2,edgeCubic]

/-- The paper's undeformed (x^α) coefficient divisibility test for
  the actual cyclic ideal in the three-variable polynomial ring. -/
theorem interpolationIdeal_zero_mem_iff_coeff (t : A) (n : ℕ) (f : S) :
    f ∈ interpolationIdeal t (MvPolynomial.X : Fin 3 → S) 0 ^ n ↔
      ∀ i<n, (edgeCubic t)^(n-i) ∣ (Fₓ f).coeff i := by
  let G : S →+* Polynomial U := (Fₓ).toRingHom
  have hg : (interpolationIdeal t (MvPolynomial.X : Fin 3 → S) 0 ^ n).map G =
      (Ideal.span {Polynomial.X,Polynomial.C (edgeCubic t)} : Ideal (Polynomial U))^n := by
    rw [Ideal.map_pow,interpolationIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    change (Ideal.span {Fₓ (MvPolynomial.X 0),Fₓ (interpolationDifference t (MvPolynomial.X : Fin 3 → S) 0)})^n = _
    rw [MvPolynomial.finSuccEquiv_X_zero,finSuccEquiv_difference_zero]
  rw [← polynomial_pair_power_iff,← hg]
  change f ∈ interpolationIdeal t (MvPolynomial.X : Fin 3 → S) 0 ^ n ↔
    G f ∈ Ideal.map G (interpolationIdeal t (MvPolynomial.X : Fin 3 → S) 0 ^ n)
  constructor
  · exact Ideal.mem_map_of_mem G
  · intro h
    obtain ⟨x,hx,he⟩ := Ideal.mem_image_of_mem_map_of_surjective G (Fₓ).surjective h
    exact (Fₓ).injective he ▸ hx

#print axioms polynomial_pair_power_iff
#print axioms interpolationIdeal_zero_mem_iff_coeff
end
end FRegularity.PaperMonic
