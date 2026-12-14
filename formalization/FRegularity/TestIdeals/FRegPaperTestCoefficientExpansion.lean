module

public import FRegularity.TestIdeals.FRegPaperTestsExact

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace FRegularity.PaperTests

private theorem primeField_pow_iterate (p e : ℕ) [Fact p.Prime] (c : ZMod p) :
    c ^ (p^e)=c := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ p e, pow_mul, ih, ZMod.pow_card]

/-- Powers (1,t,\ldots,t^{q-1}) generate the inverse Frobenius module of
the actual localized coefficient ring. -/
theorem coefficientRing_frobenius_generate (p e : ℕ) [Fact p.Prime]
    (x : InterpolationCoefficientRing p) :
    ∃ c : Fin (p^e) → InterpolationCoefficientRing p,
      x = ∑ j, c j ^ (p^e) * (interpolationCoefficientParameter p)^j.val := by
  classical
  let D := Polynomial (ZMod p)
  let A := InterpolationCoefficientRing p
  let t := interpolationCoefficientParameter p
  let q := p^e
  let f := algebraMap D A
  let M := (interpolationCoefficientPrime p).primeCompl
  have hq : 0<q := Nat.pow_pos (Fact.out : p.Prime).pos
  have hpoly (a : D) : ∃ c : Fin q → A, f a = ∑ j, c j ^ q * t^j.val := by
    induction a using Polynomial.induction_on' with
    | add u v hu hv =>
        obtain ⟨a,ha⟩ := hu
        obtain ⟨b,hb⟩ := hv
        refine ⟨fun j => a j+b j, ?_⟩
        rw [map_add, ha,hb, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hh : (a j+b j)^q = (a j)^q+(b j)^q :=
          (iterateFrobenius A p e).map_add _ _
        rw [hh, add_mul]
    | monomial n c =>
        let i : Fin q := ⟨n%q,Nat.mod_lt n hq⟩
        let a : A := f (Polynomial.C c) * t^(n/q)
        refine ⟨fun j => if j=i then a else 0, ?_⟩
        rw [Finset.sum_eq_single i]
        · change f ((Polynomial.monomial n) c) = (if i=i then a else 0)^q*t^i.val
          rw [ite_eq_left rfl, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          change f (Polynomial.C c) * t^n = a^q*t^i.val
          dsimp only [a, i]
          rw [mul_pow, ← map_pow, ← map_pow, primeField_pow_iterate, ← pow_mul, mul_assoc, ← pow_add,
            Nat.add_comm, Nat.mul_comm (n/q) q, Nat.mod_add_div]
        · intro j _ hj
          simp only [ite_eq_right hj, zero_pow hq.ne', zero_mul]
        · intro hi
          exact (hi (Finset.mem_univ _)).elim
  obtain ⟨⟨r,s⟩,h⟩ := mk'_frobeniusDenominator_surjective
    (S := A) (M := M) (p := p) e x
  obtain ⟨c,hc⟩ := hpoly r
  let a := IsLocalization.mk' A (1:D) s
  refine ⟨fun j => a*c j, ?_⟩
  change x = ∑ j, (a*c j)^q*t^j.val
  calc
    _ = IsLocalization.mk' A r (s^q) := h.symm
    _ = a^q * f r := by
      change IsLocalization.mk' A r (s^q) = (IsLocalization.mk' A (1:D) s)^q * f r
      rw [← IsLocalization.mk'_pow, one_pow, ← IsLocalization.mk'_one (M := M) (S := A) r,
        ← IsLocalization.mk'_mul, one_mul, mul_one]
    _ = _ := by
      rw [hc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_pow, mul_assoc]

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.coefficientRing_frobenius_generate

