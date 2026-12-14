module

public import FRegularity.Frobenius.FPolynomialTrace
public import FRegularity.Interpolation.FInterpolationPolynomialGate
public import FRegularity.Interpolation.FInterpolationIntersectionBasis

/-!
# Strong F-regularity on the graded special fibre

The degree gate and the coefficient projection are computed over the prime
field. No characteristic is excluded and no averaging by a group order
is used. The passage to the actual local quotient is in a separate module.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FRegularity.PaperSpecialFiber

open MvPolynomial Finsupp

local notation "E" => Fin 3 →₀ ℕ
local notation "S" => InterpolationPolynomialRing

/-- The exponent condition of the original special-fibre remark. -/
def GoodExponent (a : E) : Prop :=
  ∃ n : ℕ, a.degree = 4*n ∧ ∀ i : Fin 3, 3*a i+a (i+1) ≥ 3*n

private theorem monomial_mem_zero {A : Type*} [CommRing A] {a : E}
    (c : A) (ha : GoodExponent a) :
    (monomial a c : S A) ∈ interpolationAlgebra (0 : A) := by
  classical
  obtain ⟨n,hd,hi⟩ := ha
  apply mem_interpolationAlgebra_of_piece (n := n)
  rw [mem_interpolationPiece]
  refine ⟨?_,fun i ↦ ?_⟩
  · exact isHomogeneous_monomial c hd
  · rw [interpolationIdeal_mem_iff_adapted]
    intro b hb
    simp only [neg_zero, interpolationDeform_zero]
    have hne : a ≠ b := by
      intro h
      subst b
      have h := hi i
      omega
    simp [coeff_monomial,hne]

/-- A literal coefficient-by-coefficient description of the graded ring at t=0. -/
theorem mem_zero_iff_support {A : Type*} [CommRing A] (f : S A) :
    f ∈ interpolationAlgebra (0 : A) ↔ ∀ a : E, f.coeff a ≠ 0 → GoodExponent a := by
  classical
  constructor
  · intro hf
    refine Submodule.iSup_induction (interpolationPiece (0 : A))
      (motive := fun g ↦ ∀ a : E, g.coeff a ≠ 0 → GoodExponent a) hf ?_ ?_ ?_
    · intro n g hg a ha
      rcases mem_interpolationPiece.mp hg with ⟨hg₁,hg₂⟩
      refine ⟨n,?_ ,fun i ↦ ?_⟩
      · rw [Finsupp.degree_eq_weight_one]
        exact hg₁ ha
      · by_contra! h
        have hz := (interpolationIdeal_mem_iff_adapted (0 : A) i n g).mp (hg₂ i) a
          (by omega)
        exact ha (by simpa only [neg_zero, interpolationDeform_zero] using hz)
    · simp
    · intro a b ha hb c hc
      by_cases h : a.coeff c = 0
      · apply hb c
        simpa only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h,zero_add] using hc
      · exact ha c h
  · intro h
    rw [as_sum f]
    exact (interpolationAlgebra (0 : A)).sum_mem (fun a ha ↦
      monomial_mem_zero (f.coeff a) (h a (MvPolynomial.mem_support_iff.mp ha)))

/-- Keep degrees congruent to the chosen degree 4n modulo 4q. -/
private def gate {A : Type*} [CommRing A] (q n : ℕ) : S A →ₗ[A] S A :=
  (AddMonoidAlgebra.coeffLinearEquiv A).symm.toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ
    Finsupp.restrictDom _ _ {a : E | a.degree % (4*q) = (4*n) % (4*q)} ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap

private theorem gate_coeff {A : Type*} [CommRing A] (q n : ℕ) (f : S A) (a : E) :
    (gate q n f).coeff a =
      if a.degree % (4*q) = (4*n) % (4*q) then f.coeff a else 0 := by
  simp [gate, Finsupp.filter_apply]

private theorem gate_homogeneous {A : Type*} [CommRing A] {q n j : ℕ} {f : S A}
    (hf : f.IsHomogeneous (4*j)) :
    gate q n f = if j % q = n % q then f else 0 := by
  ext1 a
  rw [gate_coeff]
  by_cases h : f.coeff a = 0
  · by_cases h' : j % q = n % q <;> simp [h,h']
  · have hd : a.degree = 4*j := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf h
    have he : (4*j) % (4*q) = (4*n) % (4*q) ↔ j % q = n % q := by
      rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
      omega
    simp only [hd, he]
    split <;> simp

private theorem gate_homogeneous_mul_pow {A : Type*} [CommRing A]
    {q n j k : ℕ} {r f : S A}
    (hr : r.IsHomogeneous (4*j)) (hf : f.IsHomogeneous (4*k)) :
    gate q n (r^q*f) = r^q*gate q n f := by
  have hrf : (r^q*f).IsHomogeneous (4*(j*q+k)) := by
    simpa only [Nat.mul_add,Nat.mul_assoc] using (hr.pow q).mul hf
  rw [gate_homogeneous hrf, gate_homogeneous hf]
  rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
  split <;> simp

private theorem gate_mul_frobenius {A : Type*} [CommRing A] {p : ℕ}
    [ExpChar (S A) p] (hp : 0 < p) (n e : ℕ) {r f : S A}
    (hr : r ∈ interpolationAlgebra (0 : A))
    (hf : f ∈ interpolationAlgebra (0 : A)) :
    gate (p^e) n (r^(p^e)*f) = r^(p^e)*gate (p^e) n f := by
  let q := p^e
  let D : S A →ₗ[A] S A := gate q n
  refine Submodule.iSup_induction (interpolationPiece (0 : A))
    (motive := fun r ↦ D (r^q*f) = r^q*D f) hr ?_ ?_ ?_
  · intro j r hrj
    refine Submodule.iSup_induction (interpolationPiece (0 : A))
      (motive := fun f ↦ D (r^q*f) = r^q*D f) hf ?_ ?_ ?_
    · intro k f hfk
      exact gate_homogeneous_mul_pow
        (mem_interpolationPiece.mp hrj).1 (mem_interpolationPiece.mp hfk).1
    · simp
    · intro a b ha hb
      simp only [mul_add,map_add,ha,hb]
  · have hq : q ≠ 0 := (Nat.pow_pos hp).ne'
    rw [zero_pow hq,zero_mul,map_zero,zero_mul]
  · intro a b ha hb
    have hpow : (a+b)^q = a^q+b^q := (iterateFrobenius (S A) p e).map_add a b
    simp only [hpow,add_mul,map_add,ha,hb]

private theorem degree_scale_add (q : ℕ) (a b : E) :
    (q • b+a).degree = q*b.degree+a.degree := by
  simp only [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_id]

/-- Dividing every exponent after the selected residue does not run outside
the cone. The chosen q exceeds each of the original slacks; the degree gate
ensures the divisibility by 4 even when p divides 4. -/
private theorem good_of_shift {q n : ℕ} {a b : E}
    (hq : 0 < q) (hbig : 3*a.degree < q) (ha : a.degree = 4*n)
    (hgate : (q • b+a).degree % (4*q) = (4*n) % (4*q))
    (hgood : GoodExponent (q • b+a)) : GoodExponent b := by
  have hde := degree_scale_add q a b
  have hmb : (q*b.degree) % (4*q) = 0 := by
    have hm : q*b.degree + 4*n ≡ 0 + 4*n [MOD 4*q] := by
      simpa only [Nat.ModEq,hde,ha,zero_add] using hgate
    have hh := Nat.ModEq.add_right_cancel' (4*n) hm
    simpa only [Nat.ModEq,Nat.zero_mod] using hh
  have h4 : b.degree % 4 = 0 := by
    rw [Nat.mul_comm 4 q, Nat.mul_mod_mul_left] at hmb
    exact (mul_eq_zero.mp hmb).resolve_left hq.ne'
  let j := b.degree / 4
  have hj : b.degree = 4*j := by dsimp [j]; omega
  obtain ⟨k,hk,hik⟩ := hgood
  have heq : k = q*j+n := by
    rw [hde,ha,hj, Nat.mul_left_comm q 4, ← Nat.mul_add] at hk
    omega
  refine ⟨j,hj,fun i ↦ ?_⟩
  have hh := hik i
  change 3*(q*b i+a i)+(q*b (i+1)+a (i+1)) ≥ 3*k at hh
  rw [heq] at hh
  have hlinear : q*(3*j)+3*n ≤ q*(3*b i+b (i+1))+(3*a i+a (i+1)) := by
    simpa only [Nat.mul_add,Nat.mul_left_comm 3 q,Nat.add_assoc,
      Nat.add_left_comm,Nat.add_comm] using hh
  have haLt : 3*a i+a (i+1) < q := by
    have hd := interpolationCyclicDegree a i
    omega
  by_contra! hbad
  have hmul : q*(3*b i+b (i+1))+q ≤ q*(3*j) := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left q (Nat.succ_le_of_lt hbad)
  omega

abbrev SpecialGraded (p : ℕ) := interpolationAlgebra (0 : ZMod p)

instance specialGraded_expChar (p : ℕ) [Fact p.Prime] : ExpChar (SpecialGraded p) p :=
  (SpecialGraded p).val.toRingHom.expChar Subtype.val_injective p

set_option maxHeartbeats 360000 in
/-- Strong F-regularity of the actual zero-parameter graded algebra for every prime. -/
theorem stronglyFRegular_specialGraded (p : ℕ) [Fact p.Prime] :
    StronglyFRegular p (SpecialGraded p) := by
  classical
  let B := SpecialGraded p
  let P := S (ZMod p)
  intro d hd
  let f : P := d.val
  have hf : f ≠ 0 := fun h ↦ hd (Subtype.ext h)
  obtain ⟨a,hca⟩ := exists_coeff_ne_zero hf
  obtain ⟨n,ha,_⟩ := (mem_zero_iff_support f).mp d.property a hca
  let e := f.totalDegree+3*a.degree+1
  let q := p^e
  have hq : 0 < q := Nat.pow_pos (Fact.out : p.Prime).pos
  have hlarge : e < q := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hslack : 3*a.degree < q := by dsimp only [e] at hlarge; omega
  have hfDeg (i : Fin 3) : f.degreeOf i < q :=
    (degreeOf_le_totalDegree f i).trans_lt (by dsimp only [e] at hlarge; omega)
  let G := gate (A := ZMod p) q n
  let Pₐ := polynomialFrobeniusProjection (p := p) e a
  have hP := isFrobeniusInverseLinear_polynomialFrobeniusProjection (p := p) e a
      (fun i ↦ (monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hca)).trans_lt (hfDeg i))
  have hmem (z : B) : Pₐ (G z.val) ∈ B := by
    apply (mem_zero_iff_support _).mpr
    intro b hb
    change (polynomialFrobeniusProjection (p := p) e a (gate q n z.val)).coeff b ≠ 0 at hb
    rw [coeff_polynomialFrobeniusProjection,gate_coeff] at hb
    split_ifs at hb with hg
    · exact good_of_shift hq hslack ha hg ((mem_zero_iff_support _).mp z.property _ hb)
    · exact (hb rfl).elim
  let Ψ : B →+ B :=
    (Pₐ.comp (G.toAddMonoidHom.comp B.val.toRingHom.toAddMonoidHom)).codRestrict
      B.toSubsemiring.toAddSubmonoid hmem
  have hΨ : IsFrobeniusInverseLinear p e Ψ := by
    intro r z
    apply Subtype.ext
    change Pₐ (G (r.val^(p^e)*z.val)) = r.val*Pₐ (G z.val)
    rw [gate_mul_frobenius (Fact.out : p.Prime).pos n e r.property z.property,
      hP,smul_eq_mul]
  have hconst : Pₐ f = C (f.coeff a) :=
    polynomialFrobeniusProjection_eq_C_of_degreeOf_lt e a hfDeg
  have heval : (Ψ d).val = C (f.coeff a) := by
    change Pₐ (G f) = C (f.coeff a)
    ext b
    change (polynomialFrobeniusProjection (p := p) e a (gate q n f)).coeff b = _
    rw [coeff_polynomialFrobeniusProjection,gate_coeff]
    by_cases hb : b = 0
    · subst b
      simp [ha,coeff_C]
    · have hz : f.coeff (q • b+a) = 0 := by
        rw [← coeff_polynomialFrobeniusProjection]
        change (Pₐ f).coeff b = 0
        rw [hconst,coeff_C_of_ne_zero hb]
      change (if (q • b+a).degree % (4*q) = (4*n) % (4*q) then f.coeff (q • b+a) else 0) = _
      rw [hz,ite_self,coeff_C_of_ne_zero hb]
  let u : B := algebraMap (ZMod p) B (f.coeff a)⁻¹
  refine ⟨e,by dsimp [e]; omega,(AddMonoidHom.mulLeft u).comp Ψ,?_,?_⟩
  · intro r z
    change u*Ψ (r^(p^e)*z) = r*(u*Ψ z)
    rw [hΨ,smul_eq_mul,mul_left_comm]
  · apply Subtype.ext
    change C (f.coeff a)⁻¹ * (Ψ d).val = 1
    rw [heval,← map_mul,inv_mul_cancel₀ hca,map_one]

end FRegularity.PaperSpecialFiber

#print axioms FRegularity.PaperSpecialFiber.mem_zero_iff_support
#print axioms FRegularity.PaperSpecialFiber.stronglyFRegular_specialGraded
