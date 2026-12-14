module

public import FRegularity.Interpolation.FInterpolationPolynomialGrading

/-!
# Projection to the degree class selected by the trace
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {A : Type u} [CommRing A]

local notation "S" => InterpolationPolynomialRing A

open Finsupp in
/-- Keep the monomials whose ordinary degree is `4 * (3 * ell)` modulo `4 * q`. -/
@[expose] noncomputable def interpolationDegreeGate (q ell : ℕ) : S →ₗ[A] S :=
  (AddMonoidAlgebra.coeffLinearEquiv A).symm.toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ
    Finsupp.restrictDom _ _ {d : Fin 3 →₀ ℕ | d.degree % (4 * q) = (4 * (3 * ell)) % (4 * q)} ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap

theorem interpolationDegreeGate_coeff (q ell : ℕ) (f : S) (d : Fin 3 →₀ ℕ) :
    (interpolationDegreeGate q ell f).coeff d =
      if d.degree % (4 * q) = (4 * (3 * ell)) % (4 * q) then f.coeff d else 0 := by
  simp [interpolationDegreeGate, Finsupp.filter_apply]

theorem interpolationDegreeGate_homogeneous {q ell n : ℕ} {f : S}
    (hf : f.IsHomogeneous (4 * n)) :
    interpolationDegreeGate q ell f = if n % q = (3 * ell) % q then f else 0 := by
  ext1 d
  rw [interpolationDegreeGate_coeff]
  by_cases hcoeff : f.coeff d = 0
  · by_cases h : n % q = (3 * ell) % q <;> simp [hcoeff, h]
  · have hdegree : d.degree = 4 * n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf hcoeff
    have he : (4 * n) % (4 * q) = (4 * (3 * ell)) % (4 * q) ↔
        n % q = (3 * ell) % q := by
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      omega
    simp only [hdegree, he]
    split <;> simp

private theorem interpolationDegreeGate_homogeneous_mul_pow {q ell m n : ℕ} {r f : S}
    (hr : r.IsHomogeneous (4 * m)) (hf : f.IsHomogeneous (4 * n)) :
    interpolationDegreeGate q ell (r ^ q * f) = r ^ q * interpolationDegreeGate q ell f := by
  have hrf : (r ^ q * f).IsHomogeneous (4 * (m * q + n)) := by
    simpa only [Nat.mul_add, Nat.mul_assoc] using (hr.pow q).mul hf
  rw [interpolationDegreeGate_homogeneous hrf, interpolationDegreeGate_homogeneous hf]
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  split <;> simp

/-- The degree gate commutes with multiplication by (q)-th powers in (B). -/
theorem interpolationDegreeGate_mul_frobenius {p : ℕ} [ExpChar S p] (hp : 0 < p)
    {t : A} (ell e : ℕ) {r f : S} (hr : r ∈ interpolationAlgebra t)
    (hf : f ∈ interpolationAlgebra t) :
    interpolationDegreeGate (p ^ e) ell (r ^ (p ^ e) * f) =
      r ^ (p ^ e) * interpolationDegreeGate (p ^ e) ell f := by
  let q := p ^ e
  let D : S →ₗ[A] S := interpolationDegreeGate q ell
  refine Submodule.iSup_induction (interpolationPiece t)
    (motive := fun r ↦ D (r ^ q * f) = r ^ q * D f) hr ?_ ?_ ?_
  · intro m r hrm
    refine Submodule.iSup_induction (interpolationPiece t)
      (motive := fun f ↦ D (r ^ q * f) = r ^ q * D f) hf ?_ ?_ ?_
    · intro n f hfn
      exact interpolationDegreeGate_homogeneous_mul_pow
        (mem_interpolationPiece.mp hrm).1 (mem_interpolationPiece.mp hfn).1
    · simp
    · intro a b ha hb
      simp only [mul_add, map_add, ha, hb]
  · have hq : q ≠ 0 := (Nat.pow_pos hp).ne'
    rw [zero_pow hq, zero_mul, map_zero, zero_mul]
  · intro a b ha hb
    have hpow : (a + b) ^ q = a ^ q + b ^ q := (iterateFrobenius S p e).map_add a b
    simp only [hpow, add_mul, map_add, ha, hb]

end FRegularity
