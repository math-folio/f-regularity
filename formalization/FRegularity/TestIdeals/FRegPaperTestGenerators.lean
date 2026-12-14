module

public import FRegularity.TestIdeals.FRegPaperTests

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

namespace FRegularity.PaperTests
open MvPolynomial

section Multiplier
universe u
variable {A : Type u} [CommRing A]
local notation "S" => InterpolationPolynomialRing A

private theorem direction_cases : ∀ i d : Fin 3, d=i ∨ d=i+1 ∨ d=i+1+1 := by decide

private theorem delta_direction (i : Fin 3) :
    (interpolationDelta : S) = X i * X (i+1) * X (i+1+1) := by
  fin_cases i <;> simp [interpolationDelta, Fin.prod_univ_three] <;> ring

/-- The uncalibrated trace multiplier for moving a small generator to the
large generator in the same cyclic direction. -/
private noncomputable def largeMultiplier (t : A) (i : Fin 3) (q l : ℕ) : S :=
  let T : S := C t
  let x : S := X i
  let y : S := X (i+1)
  let z : S := X (i+1+1)
  x^(2*q-3) * y^(q-2) * z^(q-2) *
    (T^l * (z^3 - T*x^3 + T^2*y^3)^q -
      (1+T^3)^q*y^(3*l)*z^(3*(q-l)))

private theorem largeMultiplier_homogeneous (t : A) (i : Fin 3) {q l : ℕ}
    (hq : 7≤q) (hl : l≤q) :
    (largeMultiplier t i q l).IsHomogeneous (7*q-7) := by
  change ((X i : S)^(2*q-3) * X (i+1)^(q-2) * X (i+1+1)^(q-2) *
    ((C t)^l * ((X (i+1+1):S)^3 - C t*X i^3 + (C t)^2*X (i+1)^3)^q -
      (1+(C t)^3)^q * X (i+1)^(3*l) * X (i+1+1)^(3*(q-l)))).IsHomogeneous (7*q-7)
  have hx := isHomogeneous_X A i
  have hy := isHomogeneous_X A (i+1)
  have hz := isHomogeneous_X A (i+1+1)
  have ht := isHomogeneous_C (σ := Fin 3) t
  have he : ((1 + (C t)^3) : S).IsHomogeneous 0 :=
    (isHomogeneous_one (σ := Fin 3) (R := A)).add (by simpa using ht.pow 3)
  have hf₁ : (C t*X i^3 : S).IsHomogeneous 3 := by
    simpa only [one_mul, zero_add] using ht.mul (hx.pow 3)
  have hf₂ : ((C t)^2*X (i+1)^3 : S).IsHomogeneous 3 := by
    simpa only [one_mul, zero_add, zero_mul] using (ht.pow 2).mul (hy.pow 3)
  have hF : ((X (i+1+1):S)^3 - C t*X i^3 + (C t)^2*X (i+1)^3).IsHomogeneous 3 :=
    ((hz.pow 3).sub hf₁).add hf₂
  have hsum : 3*l + 3*(q-l) = 3*q := by omega
  have hh : ((1+(C t)^3)^q * X (i+1)^(3*l) * X (i+1+1)^(3*(q-l)) : S).IsHomogeneous (3*q) := by
    simpa only [zero_mul, one_mul, zero_add, hsum] using
      ((he.pow q).mul (hy.pow (3*l))).mul (hz.pow (3*(q-l)))
  have hf : ((C t)^l * ((X (i+1+1):S)^3 - C t*X i^3 + (C t)^2*X (i+1)^3)^q).IsHomogeneous (3*q) := by
    simpa only [zero_mul, zero_add] using (ht.pow l).mul (hF.pow q)
  have hdeg : 1*(2*q-3) + 1*(q-2) + 1*(q-2) + 3*q = 7*q-7 := by omega
  simpa only [hdeg] using (((hx.pow (2*q-3)).mul (hy.pow (q-2))).mul (hz.pow (q-2))).mul
    (hf.sub hh)

private theorem largeMultiplier_mem (t : A) (i d : Fin 3) {q l : ℕ}
    (hq : 7≤q) (hl₁ : q≤3*l) (hl₂ : 3*l≤2*q) :
    largeMultiplier t i q l ∈ interpolationIdeal t (X : Fin 3 → S) d ^ (2*q-2) := by
  let T : S := C t
  let x : S := X i
  let y : S := X (i+1)
  let z : S := X (i+1+1)
  let η : S := 1+T^3
  let F : S := z^3 - T*x^3 + T^2*y^3
  let J := interpolationIdeal t (X : Fin 3 → S) d
  change x^(2*q-3)*y^(q-2)*z^(q-2)*(T^l*F^q-η^q*y^(3*l)*z^(3*(q-l))) ∈ J^(2*q-2)
  have hl : l ≤ q := by omega
  have hx (r : Fin 3) : (X r : S) ∈ interpolationIdeal t X r := Ideal.subset_span (by simp)
  rcases direction_cases i d with hd | hd | hd
  · have hxJ : x ∈ J := by simpa only [J, hd] using hx i
    have hD : y^3-T*z^3 ∈ J := by
      rw [show J=interpolationIdeal t X i by simp [J, hd]]
      apply Ideal.subset_span
      right
      simp only [interpolationDifference, MvPolynomial.algebraMap_eq, y, z, T, Set.mem_singleton_iff]
    let P := Ideal.Quotient.mk J
    have hxp : P x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxJ
    have hyp : (P y)^3 = P T*(P z)^3 := by
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hD
      simpa only [P, map_sub, map_mul, map_pow, sub_eq_zero] using hh
    have hFp : P F = P η * (P z)^3 := by
      simp only [F, η, map_add, map_sub, map_mul, map_pow, map_one, hxp,
        zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, hyp]
      ring
    have hbr : T^l*F^q - η^q*y^(3*l)*z^(3*(q-l)) ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change P (T^l*F^q - η^q*y^(3*l)*z^(3*(q-l)))=0
      rw [map_sub, sub_eq_zero]
      simp only [map_mul, map_pow, hFp, mul_pow, pow_mul]
      rw [hyp, mul_pow, show ((P z)^3)^q = ((P z)^3)^l * ((P z)^3)^(q-l) by
        rw [← pow_add, Nat.add_sub_of_le hl]]
      ring
    have hh : x^(2*q-3) * (T^l*F^q - η^q*y^(3*l)*z^(3*(q-l))) ∈ J^(2*q-2) := by
      rw [show 2*q-2 = (2*q-3)+1 by omega, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hxJ _) hbr
    rw [show x^(2*q-3)*y^(q-2)*z^(q-2)*(T^l*F^q-η^q*y^(3*l)*z^(3*(q-l))) =
      (y^(q-2)*z^(q-2))*(x^(2*q-3)*(T^l*F^q-η^q*y^(3*l)*z^(3*(q-l)))) by ac_rfl]
    exact Ideal.mul_mem_left _ _ hh
  · have hyJ : y∈J := by simpa only [J, hd] using hx (i+1)
    have hXJ : x*F∈J := by
      have hh := (mem_interpolationPiece.mp (fiberLargePolynomial_mem_piece t i)).2 (i+1)
      rw [pow_one] at hh
      simpa only [J, hd, fiberLargePolynomial, x, F, T, y, z, map_pow] using hh
    rw [mul_sub]
    apply Ideal.sub_mem
    · have hh : y^(q-2)*(x*F)^q ∈ J^(2*q-2) := by
        rw [show 2*q-2=(q-2)+q by omega, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hyJ _) (Ideal.pow_mem_pow hXJ _)
      rw [show x^(2*q-3)*y^(q-2)*z^(q-2)*(T^l*F^q) =
           (x^(q-3)*z^(q-2)*T^l)*(y^(q-2)*(x*F)^q) by
          rw [mul_pow, show 2*q-3=(q-3)+q by omega, pow_add]
          ring]
      exact Ideal.mul_mem_left _ _ hh
    · have hh : y^((q-2)+3*l) ∈ J^(2*q-2) :=
        (Ideal.pow_le_pow_right (by omega : 2*q-2≤(q-2)+3*l))
          (Ideal.pow_mem_pow hyJ _)
      rw [show x^(2*q-3)*y^(q-2)*z^(q-2)*(η^q*y^(3*l)*z^(3*(q-l))) =
           (x^(2*q-3)*z^(q-2)*η^q*z^(3*(q-l)))*y^((q-2)+3*l) by
          rw [pow_add]
          ac_rfl]
      exact Ideal.mul_mem_left _ _ hh
  · have hzJ : z∈J := by simpa only [J, hd] using hx (i+1+1)
    have hXJ : x*F∈J := by
      have hh := (mem_interpolationPiece.mp (fiberLargePolynomial_mem_piece t i)).2 (i+1+1)
      rw [pow_one] at hh
      simpa only [J, hd, fiberLargePolynomial, x, F, T, y, z, map_pow] using hh
    rw [mul_sub]
    apply Ideal.sub_mem
    · have hh : z^(q-2)*(x*F)^q ∈ J^(2*q-2) := by
        rw [show 2*q-2=(q-2)+q by omega, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hzJ _) (Ideal.pow_mem_pow hXJ _)
      rw [show x^(2*q-3)*y^(q-2)*z^(q-2)*(T^l*F^q) =
           (x^(q-3)*y^(q-2)*T^l)*(z^(q-2)*(x*F)^q) by
           rw [mul_pow, show 2*q-3=(q-3)+q by omega, pow_add]
           ring]
      exact Ideal.mul_mem_left _ _ hh
    · have hh : z^((q-2)+3*(q-l)) ∈ J^(2*q-2) :=
        (Ideal.pow_le_pow_right (by omega : 2*q-2≤(q-2)+3*(q-l)))
          (Ideal.pow_mem_pow hzJ _)
      rw [show x^(2*q-3)*y^(q-2)*z^(q-2)*(η^q*y^(3*l)*z^(3*(q-l))) =
           (x^(2*q-3)*y^(q-2)*η^q*y^(3*l))*z^((q-2)+3*(q-l)) by
          rw [pow_add]
          ac_rfl]
      exact Ideal.mul_mem_left _ _ hh

end Multiplier

section DegreeGate
universe u
variable {A : Type u} [CommRing A]
local notation "S" => InterpolationPolynomialRing A
open Finsupp in
/-- Keep the monomials whose ordinary degree is `4 * ell` modulo `4 * q`. -/
private noncomputable def residueGate (q ell : ℕ) : S →ₗ[A] S :=
  (AddMonoidAlgebra.coeffLinearEquiv A).symm.toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ
    Finsupp.restrictDom _ _ {d : Fin 3 →₀ ℕ | d.degree % (4 * q) = (4 * ell) % (4 * q)} ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap

private theorem residueGate_coeff (q ell : ℕ) (f : S) (d : Fin 3 →₀ ℕ) :
    (residueGate q ell f).coeff d =
      if d.degree % (4 * q) = (4 * ell) % (4 * q) then f.coeff d else 0 := by
  simp [residueGate, Finsupp.filter_apply]

private theorem residueGate_homogeneous {q ell n : ℕ} {f : S}
    (hf : f.IsHomogeneous (4 * n)) :
    residueGate q ell f = if n % q = ell % q then f else 0 := by
  ext1 d
  rw [residueGate_coeff]
  by_cases hcoeff : f.coeff d = 0
  · by_cases h : n % q = ell % q <;> simp [hcoeff, h]
  · have hdegree : d.degree = 4 * n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf hcoeff
    have he : (4 * n) % (4 * q) = (4 * ell) % (4 * q) ↔
        n % q = ell % q := by
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      omega
    simp only [hdegree, he]
    split <;> simp

private theorem residueGate_homogeneous_mul_pow {q ell m n : ℕ} {r f : S}
    (hr : r.IsHomogeneous (4 * m)) (hf : f.IsHomogeneous (4 * n)) :
    residueGate q ell (r ^ q * f) = r ^ q * residueGate q ell f := by
  have hrf : (r ^ q * f).IsHomogeneous (4 * (m * q + n)) := by
    simpa only [Nat.mul_add, Nat.mul_assoc] using (hr.pow q).mul hf
  rw [residueGate_homogeneous hrf, residueGate_homogeneous hf]
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  split <;> simp

/-- The degree gate commutes with multiplication by (q)-th powers in (B). -/
private theorem residueGate_mul_frobenius {p : ℕ} [ExpChar S p] (hp : 0 < p)
    {t : A} (ell e : ℕ) {r f : S} (hr : r ∈ interpolationAlgebra t)
    (hf : f ∈ interpolationAlgebra t) :
    residueGate (p ^ e) ell (r ^ (p ^ e) * f) =
      r ^ (p ^ e) * residueGate (p ^ e) ell f := by
  let q := p ^ e
  let D : S →ₗ[A] S := residueGate q ell
  refine Submodule.iSup_induction (interpolationPiece t)
    (motive := fun r ↦ D (r ^ q * f) = r ^ q * D f) hr ?_ ?_ ?_
  · intro m r hrm
    refine Submodule.iSup_induction (interpolationPiece t)
      (motive := fun f ↦ D (r ^ q * f) = r ^ q * D f) hf ?_ ?_ ?_
    · intro n f hfn
      exact residueGate_homogeneous_mul_pow
        (mem_interpolationPiece.mp hrm).1 (mem_interpolationPiece.mp hfn).1
    · simp
    · intro a b ha hb
      simp only [mul_add, map_add, ha, hb]
  · have hq : q ≠ 0 := (Nat.pow_pos hp).ne'
    rw [zero_pow hq, zero_mul, map_zero, zero_mul]
  · intro a b ha hb
    have hpow : (a + b) ^ q = a ^ q + b ^ q := (iterateFrobenius S p e).map_add a b
    simp only [hpow, add_mul, map_add, ha, hb]

end DegreeGate

section Trace
local notation "Aₚ" p => InterpolationCoefficientRing p
local notation "Sₚ" p => InterpolationPolynomialRing (Aₚ p)

private noncomputable def affineCoefficientTrace (p e : ℕ) [Fact p.Prime] : (Aₚ p) →+ (Aₚ p) :=
  localizedUnivariateFrobeniusTrace (Aₚ p) (interpolationCoefficientPrime p).primeCompl e

private noncomputable def affineTrace (p e : ℕ) [Fact p.Prime] : (Sₚ p) →+ (Sₚ p) :=
  polynomialProjectionWithCoefficients (p^e) (Nat.pow_pos (Fact.out : p.Prime).pos)
    (frobeniusTopExponent p e) (affineCoefficientTrace p e)

private theorem affineTrace_inverseLinear (p e : ℕ) [Fact p.Prime] :
    IsFrobeniusInverseLinear p e (affineTrace p e) :=
  isFrobeniusInverseLinear_polynomialProjectionWithCoefficients e (frobeniusTopExponent p e)
    (fun i => by rw [frobeniusTopExponent_apply]
                 exact Nat.sub_lt (Nat.pow_pos (Fact.out : p.Prime).pos) Nat.one_pos)
    (isFrobeniusInverseLinear_localizedUnivariateFrobeniusTrace
      (Aₚ p) (interpolationCoefficientPrime p).primeCompl e)

private theorem affineTrace_homogeneous (p e N : ℕ) [Fact p.Prime]
    (f : Sₚ p) (hf : f.IsHomogeneous (p^e*N+3*(p^e-1))) :
    (affineTrace p e f).IsHomogeneous N := by
  intro b hb
  have hin : f.coeff (p^e • b + frobeniusTopExponent p e) ≠ 0 := by
    intro h
    apply hb
    simp only [affineTrace, coeff_polynomialProjectionWithCoefficients, h, map_zero]
  have hdeg : (p ^ e • b + frobeniusTopExponent p e : Fin 3 →₀ ℕ).degree =
      p^e*N+3*(p^e-1) := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf hin
  have htop : (frobeniusTopExponent p e : Fin 3 →₀ ℕ).degree = 3*(p^e-1) := by
    rw [Finsupp.degree_eq_sum]
    simp
  rw [map_add, map_nsmul, htop] at hdeg
  change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) b = N
  rw [← Finsupp.degree_eq_weight_one]
  exact Nat.mul_left_cancel (Nat.pow_pos (Fact.out : p.Prime).pos)
    (Nat.add_right_cancel hdeg)

private theorem affineTrace_top (p e : ℕ) [Fact p.Prime] :
    let T : Sₚ p := C (interpolationCoefficientParameter p)
    affineTrace p e (T ^ (p^e-1) * interpolationDelta ^ (p^e-1)) = 1 := by
  dsimp only
  have htop : Finsupp.indicator (Finset.univ : Finset (Fin 3)) (fun _ _ => p^e-1) =
      frobeniusTopExponent p e := by
    ext k
    simp [Finsupp.indicator]
  rw [← map_pow, interpolationDelta, ← Finset.prod_pow, MvPolynomial.prod_X_pow, htop,
    C_mul_monomial, mul_one]
  have h := polynomialProjectionWithCoefficients_monomial (p^e)
    (Nat.pow_pos (Fact.out : p.Prime).pos)
    (frobeniusTopExponent p e : Fin 3 →₀ ℕ) 0 (affineCoefficientTrace p e)
    ((interpolationCoefficientParameter p)^(p^e-1))
  simp only [nsmul_zero, zero_add, monomial_zero'] at h
  unfold affineTrace
  rw [h]
  unfold affineCoefficientTrace
  rw [interpolationCoefficientParameter, localizedUnivariateFrobeniusTrace_X_pow, map_one]

private theorem affineTrace_monomial_zero (p e : ℕ) [Fact p.Prime]
    (a : Fin 3 →₀ ℕ) (c : Aₚ p) (i : Fin 3)
    (ha : a i % (p^e) ≠ p^e-1) :
    affineTrace p e (monomial a c) = 0 := by
  apply MvPolynomial.ext
  intro b
  rw [affineTrace, coeff_polynomialProjectionWithCoefficients, coeff_monomial, ite_eq_right]
  · simp
  · intro he
    have hv := congrArg (fun s : Fin 3 →₀ ℕ => s i) he
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      frobeniusTopExponent_apply] at hv
    apply ha
    rw [hv, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pow_pos (Fact.out : p.Prime).pos) Nat.one_pos)]

/-- A shifted degree gate preserves the interpolation ring whenever the
multiplier satisfies the homogeneous and three edge-ideal conditions. -/
private theorem trace_of_homogeneous_multiplier (p e ell shift : ℕ) [Fact p.Prime]
    (hellq : ell<p^e) (hell : ell≤(p^e)*shift) (g : Sₚ p)
    (hG : g.IsHomogeneous (4*((p^e)*shift-ell)+3*(p^e-1)))
    (hJ : ∀ d : Fin 3, g ∈ interpolationIdeal (interpolationCoefficientParameter p) X d ^
      ((p^e)*shift-ell+(p^e-1))) :
    let t := interpolationCoefficientParameter p
    let B := interpolationAlgebra t
    ∃ φ : B →+ B, IsFrobeniusInverseLinear p e φ ∧
      ∀ h : B, (φ h : Sₚ p) =
        affineTrace p e (g * residueGate (p^e) ell (h : Sₚ p)) := by
  let A := Aₚ p
  let S := Sₚ p
  let t := interpolationCoefficientParameter p
  let q := p^e
  have hq : 0<q := Nat.pow_pos (Fact.out : p.Prime).pos
  have hellq' : ell<q := hellq
  let B := interpolationAlgebra t
  let tr := affineTrace p e
  have htr := affineTrace_inverseLinear p e
  let D : S →ₗ[A] S := residueGate q ell
  let F : S →+ S := (tr.comp (AddMonoidHom.mulLeft g)).comp D.toAddMonoidHom
  have hm : ∀ {y : S}, y ∈ B → F y ∈ B := by
    intro y hy
    refine Submodule.iSup_induction (interpolationPiece t)
      (motive := fun y => F y ∈ B) hy ?_ ?_ ?_
    · intro n y hy
      change tr (g * D y) ∈ B
      by_cases hn : n%q=ell
      · have hh : D y = y := by
          change residueGate q ell y = y
          rw [residueGate_homogeneous (mem_interpolationPiece.mp hy).1,
            Nat.mod_eq_of_lt hellq', ite_eq_left hn]
        rw [hh]
        have heq : ell+q*(n/q)=n := by rw [← hn, Nat.mod_add_div]
        have hidx : q*(n/q+shift) = n + (q*shift-ell) := by
          rw [Nat.mul_add]
          change ell ≤ q*shift at hell
          omega
        refine mem_interpolationAlgebra_of_piece (n := n/q+shift)
          (mem_interpolationPiece.mpr ⟨?_, ?_⟩)
        · apply affineTrace_homogeneous
          change (g*y).IsHomogeneous (q*(4*(n/q+shift))+3*(q-1))
          rw [show q*(4*(n/q+shift))+3*(q-1) =
            (4*(q*shift-ell)+3*(q-1))+4*n by
            calc
              _ = 4*(q*(n/q+shift))+3*(q-1) := by ring
              _ = _ := by rw [hidx]; ring]
          exact hG.mul (mem_interpolationPiece.mp hy).1
        · intro d
          let J : Ideal S := interpolationIdeal t (X : Fin 3 → S) d
          have hj : g * y ∈ J^(q*(n/q+shift)+q-1) := by
            rw [show q*(n/q+shift)+q-1 = (q*shift-ell+(q-1))+n by rw [hidx]; omega, pow_add]
            exact Ideal.mul_mem_mul (hJ d) ((mem_interpolationPiece.mp hy).2 d)
          have hin := span_pair_pow_le_frobeniusPower (p := p) (Fact.out : p.Prime).pos
            (X d : S) (interpolationDifference t X d) e (n/q+shift) hj
          rw [interpolationIdeal]
          simpa only [Algebra.algebraMap_self, Ideal.map_id] using
            mem_map_of_mem_frobeniusPower htr hin
      · have hh : D y = 0 := by
          change residueGate q ell y = 0
          rw [residueGate_homogeneous (mem_interpolationPiece.mp hy).1,
            Nat.mod_eq_of_lt hellq', ite_eq_right hn]
        rw [hh, mul_zero, map_zero]
        exact B.zero_mem
    · rw [map_zero]
      exact B.zero_mem
    · intro y z hy hz
      rw [map_add]
      exact B.add_mem hy hz
  let Φ : B →+ B := {
    toFun := fun y => ⟨F y, hm y.property⟩
    map_zero' := Subtype.ext (map_zero F)
    map_add' := fun y z => Subtype.ext (map_add F _ _) }
  refine ⟨Φ, ?_, fun _ => rfl⟩
  intro r y
  apply Subtype.ext
  change tr (g * D ((r : S) ^ q * (y : S))) = (r : S) * tr (g * D (y : S))
  rw [show D ((r : S)^q * (y : S)) = (r : S)^q*D (y:S) from
    residueGate_mul_frobenius (p := p) (Fact.out : p.Prime).pos
      ell e r.property y.property]
  rw [show g * ((r : S)^q*D (y:S)) = (r:S)^q*(g*D (y:S)) by ac_rfl, htr, smul_eq_mul]

private theorem affineTrace_reject_of_coordinate (p e : ℕ) [Fact p.Prime]
    (c : Aₚ p) (i j k : Fin 3) (hi : i≠j) (hk : k≠j)
    (r s t : ℕ) (hb : s%(p^e)≠p^e-1) :
    affineTrace p e (C c * X i^r * X j^s * X k^t) = 0 := by
  simp only [← monomial_zero', X_pow_eq_monomial, monomial_mul_monomial, zero_add, mul_one]
  apply affineTrace_monomial_zero p e _ _ j
  simpa only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi.symm,
    Finsupp.single_eq_of_ne hk.symm, zero_add, add_zero] using hb

private theorem third_frobenius_power_large (p : ℕ) [Fact p.Prime] : 7≤p^3 := by
  have hp := (Fact.out : p.Prime).two_le
  exact (by decide : 7≤2^3).trans (Nat.pow_le_pow_left hp 3)

private theorem half_mod_ne_top {q : ℕ} (hq : 7≤q) :
    (q-1+3*(q/2))%q ≠ q-1 := by
  have hl : q<3*(q/2) ∧ 3*(q/2)<2*q := by omega
  have he : q-1+3*(q/2) = q + (3*(q/2)-1) := by omega
  rw [he, Nat.add_mod_left]
  have he' : 3*(q/2)-1 = q + (3*(q/2)-1-q) := by omega
  rw [he', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- An exact positive-exponent Frobenius coefficient map sends each small
generator to the corresponding large generator, without inverting (t). -/
theorem interpolationAlgebra_small_to_large (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    let t := interpolationCoefficientParameter p
    let B := interpolationAlgebra t
    ∃ φ : B →+ B, IsFrobeniusInverseLinear p 3 φ ∧
      φ (fiberSmallGenerator t i) = fiberLargeGenerator t i := by
  let A := Aₚ p
  let S := Sₚ p
  let t := interpolationCoefficientParameter p
  let T : S := C t
  let B := interpolationAlgebra t
  let q := p^3
  let l := q/2
  let W : S := largeMultiplier t i q l
  let g : S := T^(q-1-l)*W
  have hq : 7≤q := third_frobenius_power_large p
  have hl : q<3*l ∧ 3*l<2*q := by dsimp only [l]; omega
  have hT := isHomogeneous_C (σ := Fin 3) t
  have hG : g.IsHomogeneous (4*(p^3*1-1)+3*(p^3-1)) := by
    change (T^(q-1-l)*W).IsHomogeneous (4*(q*1-1)+3*(q-1))
    rw [show 4*(q*1-1)+3*(q-1)=0*(q-1-l)+(7*q-7) by omega]
    exact (hT.pow (q-1-l)).mul (largeMultiplier_homogeneous t i hq (by omega))
  have hJ (d : Fin 3) : g ∈ interpolationIdeal t X d ^ (p^3*1-1+(p^3-1)) := by
    change T^(q-1-l)*W ∈ interpolationIdeal t X d ^ (q*1-1+(q-1))
    rw [show q*1-1+(q-1)=2*q-2 by omega]
    exact Ideal.mul_mem_left _ _ (largeMultiplier_mem t i d hq hl.1.le hl.2.le)
  obtain ⟨φ,hφ,hev⟩ := trace_of_homogeneous_multiplier p 3 1 1
    (by change 1<q; omega) (by change 1≤q*1; omega) g hG hJ
  refine ⟨φ,hφ,?_⟩
  apply Subtype.ext
  rw [hev]
  have hD : residueGate q 1 (fiberSmallPolynomial (K := A) i) =
      fiberSmallPolynomial i := by
    rw [residueGate_homogeneous (mem_interpolationPiece.mp (fiberSmallPolynomial_mem_piece t i)).1,
      ite_eq_left rfl]
  change affineTrace p 3 (g * residueGate q 1 (fiberSmallPolynomial i)) =
    fiberLargePolynomial t i
  rw [hD]
  let x : S := X i
  let y : S := X (i+1)
  let z : S := X (i+1+1)
  let η : S := 1+T^3
  let L : S := fiberLargePolynomial t i
  let F : S := z^3-T*x^3+T^2*y^3
  have hL : L=x*F := by simp only [L, fiberLargePolynomial, F, T, x, y, z, map_pow]
  have hδ : (interpolationDelta:S)=x*y*z := delta_direction i
  have hW : W * fiberSmallPolynomial i =
      (L^q)*(T^l*interpolationDelta^(q-1)) -
        η^q*x^(2*q-1)*y^(q-1+3*l)*z^(q-1+3*(q-l)) := by
    rw [hL, hδ]
    change x^(2*q-3)*y^(q-2)*z^(q-2)*(T^l*F^q-η^q*y^(3*l)*z^(3*(q-l))) *
        (x*(interpolationDelta:S)) = _
    rw [hδ, mul_sub, sub_mul, mul_pow x F, mul_pow (x*y) z, mul_pow x y,
      show 2*q-1=(2*q-3)+2 by omega, show q-1=(q-2)+1 by omega,
      show 2*q-3=(q-3)+q by omega, show q-2=(q-3)+1 by omega]
    simp only [pow_add, pow_one]
    ring
  have hcalc : g * fiberSmallPolynomial i =
      L^q*(T^(q-1)*interpolationDelta^(q-1)) -
       (T^(q-1-l)*η^q)*x^(2*q-1)*y^(q-1+3*l)*z^(q-1+3*(q-l)) := by
    change ((T^(q-1-l)*W) * fiberSmallPolynomial i) = _
    rw [mul_assoc, hW, mul_sub, show T^(q-1)=T^(q-1-l)*T^l by
      rw [← pow_add, Nat.sub_add_cancel (by omega : l≤q-1)]]
    ring
  rw [hcalc, map_sub, affineTrace_inverseLinear p 3, smul_eq_mul, affineTrace_top, mul_one]
  have hC : (T^(q-1-l)*η^q) = C (t^(q-1-l)*(1+t^3)^q) := by
    simp only [T, η, map_mul, map_pow, map_add, map_one]
  rw [hC, affineTrace_reject_of_coordinate p 3 _
    i (i+1) (i+1+1) (fiber_next_ne_self i).symm (fiber_next_ne_last i).symm
    (2*q-1) (q-1+3*l) (q-1+3*(q-l)) (half_mod_ne_top hq), sub_zero]

/-- The distinguished witness can be sent to every small generator by a
positive-exponent Frobenius coefficient map on the actual graded algebra. -/
theorem interpolationAlgebra_delta_to_small (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    let t := interpolationCoefficientParameter p
    let B := interpolationAlgebra t
    ∃ φ : B →+ B, IsFrobeniusInverseLinear p 3 φ ∧
      φ (fiberDistinguishedWitness t) = -(fiberSmallGenerator t i) := by
  let A := Aₚ p
  let S := Sₚ p
  let t := interpolationCoefficientParameter p
  let T : S := C t
  let B := interpolationAlgebra t
  let q := p^3
  let a := fiberSmallGenerator t i
  let L := fiberLargeGenerator t i
  let m := a^(q-4)*L
  let g : S := T^(q-2)*interpolationDelta^(q-1)
  have hq : 7≤q := third_frobenius_power_large p
  have hT := isHomogeneous_C (σ := Fin 3) t
  have hG : g.IsHomogeneous (4*(p^3*0-0)+3*(p^3-1)) := by
    simpa only [g, Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.zero_mul] using
      (hT.pow (q-2)).mul (interpolationDelta_homogeneous.pow (q-1))
  have hJ (d : Fin 3) : g ∈ interpolationIdeal t X d ^ (p^3*0-0+(p^3-1)) := by
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (interpolationDelta_mem_ideal t d) _)
  obtain ⟨φ,hφ,hev⟩ := trace_of_homogeneous_multiplier p 3 0 0 (by change 0<q; omega) (by simp) g hG hJ
  let Ψ := φ.comp (AddMonoidHom.mulLeft m)
  refine ⟨Ψ, ?_, ?_⟩
  · intro r w
    change φ (m*(r^q*w)) = r • φ (m*w)
    rw [show m*(r^q*w)=r^q*(m*w) by ring, hφ]
  · apply Subtype.ext
    change (φ (m*fiberDistinguishedWitness t) : S) = -(a:S)
    rw [hev]
    have hm : ((m*fiberDistinguishedWitness t:B) : S).IsHomogeneous (4*q) := by
      have ha := (mem_interpolationPiece.mp (fiberSmallPolynomial_mem_piece t i)).1
      have hL := (mem_interpolationPiece.mp (fiberLargePolynomial_mem_piece t i)).1
      have hδ := (mem_interpolationPiece.mp (interpolationWitness_mem_piece t)).1
      rw [show 4*q=(4*(q-4)+4)+4*3 by omega]
      exact ((ha.pow (q-4)).mul hL).mul hδ
    have hD : residueGate q 0 ((m*fiberDistinguishedWitness t:B) : S) =
        ((m*fiberDistinguishedWitness t:B) : S) := by
      rw [residueGate_homogeneous hm, Nat.mod_self, Nat.zero_mod, ite_eq_left rfl]
    rw [hD]
    let x : S := X i
    let y : S := X (i+1)
    let z : S := X (i+1+1)
    let Δ : S := interpolationDelta
    have ha : (a:S)=x*Δ := rfl
    have hL : (L:S)=x*(z^3-T*x^3+T^2*y^3) := by
      simp only [L, fiberLargeGenerator, fiberLargePolynomial, T, x, y, z, map_pow]
    have hδ : (fiberDistinguishedWitness t:S)=Δ^4 := rfl
    have hcalc : g*((m*fiberDistinguishedWitness t:B):S) =
        T^(q-2)*Δ^(2*q-1)*x^(q-3)*z^3 -
          (a:S)^q*(T^(q-1)*Δ^(q-1)) +
          T^q * Δ^(2*q-1)*x^(q-3)*y^3 := by
      have hv : (T^(q-2)*Δ^(q-1))*((x^(q-4)*Δ^(q-4)*x)*Δ^4) =
          T^(q-2)*Δ^(2*q-1)*x^(q-3) := by
        rw [show Δ^(2*q-1)=Δ^(q-1)*Δ^(q-4)*Δ^4 by
          rw [← pow_add, ← pow_add, show (q-1)+(q-4)+4=2*q-1 by omega],
          show x^(q-3)=x^(q-4)*x by rw [← pow_succ, show (q-4)+1=q-3 by omega]]
        ring
      have hmain : T^(q-2)*Δ^(2*q-1)*x^(q-3)*(T*x^3) =
          (a:S)^q*(T^(q-1)*Δ^(q-1)) := by
        rw [ha, mul_pow, show x^q=x^(q-3)*x^3 by
          rw [← pow_add, show (q-3)+3=q by omega],
          show T^(q-1)=T^(q-2)*T by rw [← pow_succ, show (q-2)+1=q-1 by omega],
          show Δ^(2*q-1)=Δ^q*Δ^(q-1) by rw [← pow_add, show q+(q-1)=2*q-1 by omega]]
        ring
      have hbonus : T^(q-2)*Δ^(2*q-1)*x^(q-3)*(T^2*y^3) =
          T^q*Δ^(2*q-1)*x^(q-3)*y^3 := by
        rw [show T^q=T^(q-2)*T^2 by rw [← pow_add, show (q-2)+2=q by omega]]
        ring
      calc
        _ = ((T^(q-2)*Δ^(q-1))*((x^(q-4)*Δ^(q-4)*x)*Δ^4)) *
            (z^3-T*x^3+T^2*y^3) := by
          simp only [g, m, Subalgebra.coe_mul, Subalgebra.coe_pow, ha, hL, hδ, mul_pow]
          change (T^(q-2)*Δ^(q-1))*((x^(q-4)*Δ^(q-4)*(x*(z^3-T*x^3+T^2*y^3)))*Δ^4) = _
          ring
        _ = T^(q-2)*Δ^(2*q-1)*x^(q-3)*(z^3-T*x^3+T^2*y^3) := by rw [hv]
        _ = _ := by rw [mul_add, mul_sub, hmain, hbonus]
    rw [hcalc, map_add, map_sub, affineTrace_inverseLinear p 3, smul_eq_mul,
      show T^(q-1)*Δ^(q-1) = (C t)^(p^3-1)*interpolationDelta^(p^3-1) by rfl,
      affineTrace_top, mul_one]
    have hδ' : Δ=x*y*z := delta_direction i
    have hqX : (3*q-4)%q≠q-1 := by
      rw [show 3*q-4=q+(q+(q-4)) by omega, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hdead (c : A) (j k : ℕ) :
        affineTrace p 3 (C c * x^(3*q-4)*y^j*z^k) = 0 := by
      rw [show C c*x^(3*q-4)*y^j*z^k = C c*y^j*x^(3*q-4)*z^k by ring]
      exact affineTrace_reject_of_coordinate p 3 c (i+1) i (i+1+1)
        (fiber_next_ne_self i) (fiber_last_ne_self i) j (3*q-4) k hqX
    have hn₁ : T^(q-2)*Δ^(2*q-1)*x^(q-3)*z^3 =
        C (t^(q-2))*x^(3*q-4)*y^(2*q-1)*z^(2*q+2) := by
      rw [hδ', mul_pow, mul_pow, map_pow, show 3*q-4=(2*q-1)+(q-3) by omega,
        show 2*q+2=(2*q-1)+3 by omega, pow_add, pow_add]
      ring
    have hn₂ : T^q*Δ^(2*q-1)*x^(q-3)*y^3 =
        C (t^q)*x^(3*q-4)*y^(2*q+2)*z^(2*q-1) := by
      rw [hδ', mul_pow, mul_pow, map_pow, show 3*q-4=(2*q-1)+(q-3) by omega,
        show 2*q+2=(2*q-1)+3 by omega, pow_add, pow_add]
      ring
    rw [hn₁, hn₂, hdead, hdead, zero_sub, add_zero]

/-- The two exact generator-producing maps extend to the actual vertex local
ring, with no hypotheses from the regular-away argument. -/
theorem closedRing_generator_trace_chain (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    let f := algebraMap (interpolationAlgebra t) R
    (∃ φ : R →+ R, IsFrobeniusInverseLinear (R := R) (M := R) p 3 φ ∧
      φ (interpolationVertexWitness t) = -(f (fiberSmallGenerator t i))) ∧
    (∃ φ : R →+ R, IsFrobeniusInverseLinear (R := R) (M := R) p 3 φ ∧
      φ (f (fiberSmallGenerator t i)) = f (fiberLargeGenerator t i)) := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let M := (interpolationVertex t).primeCompl
  constructor
  · obtain ⟨φ,hφ,h⟩ := interpolationAlgebra_delta_to_small p i
    refine ⟨localizeFrobeniusInverseLinear (S := R) (M := M) hφ,
      isFrobeniusInverseLinear_localize (S := R) (M := M) hφ, ?_⟩
    change localizeFrobeniusInverseLinear (S := R) (M := M) hφ
      (algebraMap (interpolationAlgebra t) R (fiberDistinguishedWitness t)) = _
    rw [localizeFrobeniusInverseLinear_algebraMap, h, map_neg]
  · obtain ⟨φ,hφ,h⟩ := interpolationAlgebra_small_to_large p i
    refine ⟨localizeFrobeniusInverseLinear (S := R) (M := M) hφ,
      isFrobeniusInverseLinear_localize (S := R) (M := M) hφ, ?_⟩
    rw [localizeFrobeniusInverseLinear_algebraMap, h]

end Trace

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.interpolationAlgebra_small_to_large
#print axioms FRegularity.PaperTests.interpolationAlgebra_delta_to_small
#print axioms FRegularity.PaperTests.closedRing_generator_trace_chain

