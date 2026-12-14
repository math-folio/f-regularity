module

public import FRegularity.TestIdeals.FRegPaperTestCoefficientExpansion
public import FRegularity.Frobenius.FRegPaperTwistLocalization
public import FRegularity.Frobenius.FPolynomialTraceInterpolation
import all FRegularity.TestIdeals.FRegPaperTests
import all FRegularity.Frobenius.FPolynomialTraceInterpolation
import all FRegularity.Frobenius.FPolynomialTraceInterpolationCoefficients

/-!
# Literal residue basis and trace grading over the localized polynomial ring

The coefficient ring is A = F_p[t]_(t), and S is exactly A[x,y,z].
The index lists the residue of the t exponent and all three outer
exponents. Local coefficient expansion proves spanning, and independent
coefficient projections give the Kronecker pairings. The paper's
localized trace is the top coordinate of this explicit basis.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace FRegularity.PaperResidues

open MvPolynomial
open FormalSeries
open PaperTests
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

local notation "A" => InterpolationCoefficientRing p
local notation "S" => InterpolationPolynomialRing A
local notation "t" => interpolationCoefficientParameter p

/-- The residue of the exponent of t, and of the exponents of x,y,z. -/
abbrev ResidueIndex (p e : ℕ) := Fin (p^e) × (Fin 3 → Fin (p^e))

/-- The actual residue monomial with these four exponents. -/
noncomputable def residueMonomial (e : ℕ) (a : ResidueIndex p e) : S :=
  monomial (exponent a.2) (t^a.1.val)

theorem residueMonomial_eq_product (e : ℕ) (a : ResidueIndex p e) :
    residueMonomial p e a = (algebraMap A S t)^a.1.val * ∏ i : Fin 3, (X i : S)^(a.2 i).val := by
  have h : Finsupp.indicator (Finset.univ : Finset (Fin 3))
      (fun i _ ↦ (a.2 i).val) = exponent a.2 := by
    ext i
    simp [Finsupp.indicator]
  rw [residueMonomial, ← map_pow, MvPolynomial.algebraMap_eq,
    MvPolynomial.prod_X_pow, h, C_mul_monomial, mul_one]

private noncomputable def coefficientResidueMap (e : ℕ) (j : Fin (p^e)) : A →+ A :=
  (paperCoefficientTrace p e).comp (AddMonoidHom.mulLeft (t^(p^e-1-j.val)))

private theorem coefficientResidueMap_inverseLinear (e : ℕ) (j : Fin (p^e)) :
    IsFrobeniusInverseLinear p e (coefficientResidueMap p e j) := by
  intro r a
  let w := t^(p^e-1-j.val)
  change paperCoefficientTrace p e (w*(r^p^e*a)) = r • paperCoefficientTrace p e (w*a)
  rw [show w*(r^p^e*a) = r^p^e*(w*a) by ac_rfl]
  exact isFrobeniusInverseLinear_localize (paperUnivariateTrace_inverseLinear p e) r (w*a)

private theorem coefficientResidueMap_power (e : ℕ) (j i : Fin (p^e)) :
    coefficientResidueMap p e j (t^i.val) = if i=j then 1 else 0 := by
  change paperCoefficientTrace p e (t^(p^e-1-j.val)*t^i.val) = _
  rw [← pow_add, closedCoefficientTrace_pow_lt_twice]
  · have hiff : p^e-1-j.val+i.val=p^e-1 ↔ i=j := by
      constructor
      · intro h
        exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
      · intro h
        subst i
        have := j.isLt
        omega
    by_cases h : i=j
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  · have := i.isLt
    have := j.isLt
    omega

private theorem exp_lt {q : ℕ} (a : Fin 3 → Fin q) (i : Fin 3) : exponent a i < q := by
  rw [exponent_apply]
  exact (a i).isLt

private theorem exponent_inj {q : ℕ} :
    Function.Injective (exponent (σ := Fin 3) (q := q)) := by
  intro a b h
  funext i
  apply Fin.ext
  rw [← exponent_apply, ← exponent_apply, h]

private theorem index_eq_of_exponents {q : ℕ} (a b : Fin 3 → Fin q) (c : Fin 3 →₀ ℕ)
    (h : q • c + exponent b = exponent a) : b = a := by
  apply exponent_inj
  ext i
  have hi := congrArg (fun (x : Fin 3 →₀ ℕ) ↦ x i) h
  change q*c i+exponent b i = exponent a i at hi
  have ha := exp_lt a i
  have hb : c i = 0 := by
    by_contra hn
    have hq := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hn)
    omega
  simpa only [hb, mul_zero, zero_add] using hi

private noncomputable def residueProjection (e : ℕ) (a : ResidueIndex p e) : S →+ S :=
  polynomialProjectionWithCoefficients (p^e) (Nat.pow_pos (Fact.out : p.Prime).pos)
    (exponent a.2) (coefficientResidueMap p e a.1)

private theorem residueProjection_inverseLinear (e : ℕ) (a : ResidueIndex p e) :
    IsFrobeniusInverseLinear p e (residueProjection p e a) :=
  isFrobeniusInverseLinear_polynomialProjectionWithCoefficients e _ (exp_lt a.2)
    (coefficientResidueMap_inverseLinear p e a.1)

private theorem residueProjection_eval (e : ℕ) (a b : ResidueIndex p e) :
    residueProjection p e b (residueMonomial p e a) = if a=b then 1 else 0 := by
  classical
  by_cases h : b.2=a.2
  · have he := polynomialProjectionWithCoefficients_monomial (p^e)
      (Nat.pow_pos (Fact.out : p.Prime).pos) (exponent b.2) 0
        (coefficientResidueMap p e b.1) (t^a.1.val)
    simp only [nsmul_zero, zero_add, monomial_zero', h, coefficientResidueMap_power] at he
    rw [residueProjection, residueMonomial, h, he]
    by_cases h₁ : a.1=b.1
    · have hab : a=b := Prod.ext h₁ h.symm
      simp [hab]
    · have hab : a≠b := fun h' ↦ h₁ (congrArg Prod.fst h')
      simp [h₁, hab]
  · have hab : a≠b := fun h' ↦ h (congrArg Prod.snd h'.symm)
    rw [ite_eq_right hab]
    apply MvPolynomial.eq_zero_iff.mpr
    intro c
    have hne : exponent a.2 ≠ p^e • c + exponent b.2 := fun eq ↦
      h (index_eq_of_exponents a.2 b.2 c eq.symm)
    simp [residueProjection, residueMonomial, coeff_monomial, hne]

/-- The residue projections, viewed as maps on the actual Frobenius module. -/
private noncomputable def residueLinearProjection (e : ℕ) (a : ResidueIndex p e) :
    FrobeniusSpace p e S →ₗ[S] S where
  toFun := residueProjection p e a
  map_add' := map_add _
  map_smul' := residueProjection_inverseLinear p e a

private theorem residue_independent (e : ℕ) :
    LinearIndependent S (fun a : ResidueIndex p e ↦ pushF p e (residueMonomial p e a)) := by
  classical
  let v (a : ResidueIndex p e) := pushF p e (residueMonomial p e a)
  have pair (a b : ResidueIndex p e) : residueLinearProjection p e b (v a) = if a=b then 1 else 0 :=
    residueProjection_eval p e a b
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have h' := congrArg (residueLinearProjection p e i) h
  simpa only [v, map_sum, map_smul, pair, smul_eq_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero] using h'

private theorem residue_spans (e : ℕ) :
    ⊤ ≤ Submodule.span S (Set.range (fun a : ResidueIndex p e ↦ pushF p e (residueMonomial p e a))) := by
  classical
  let v (a : ResidueIndex p e) := pushF p e (residueMonomial p e a)
  intro z _
  let f : S := z
  change pushF p e f ∈ Submodule.span S (Set.range v)
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨a,b,rfl⟩ := exists_index (q := p^e) (Nat.pow_pos (Fact.out : p.Prime).pos) m
    obtain ⟨r,hr⟩ := coefficientRing_frobenius_generate p e c
    have he : pushF p e (monomial (p^e • b + exponent a) c) =
        ∑ j : Fin (p^e), (monomial b (r j) : S) • v (j,a) := by
      rw [hr, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [v]
      rw [← pushF_smul]
      congr 1
      rw [monomial_pow, residueMonomial, monomial_mul_monomial]
    rw [he]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,a),rfl⟩)
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- F_*^e S has the exact monomial residue basis printed in the paper. -/
noncomputable def localizedMonomialBasis (e : ℕ) :
    Module.Basis (ResidueIndex p e) S (FrobeniusSpace p e S) :=
  Module.Basis.mk (residue_independent p e) (residue_spans p e)

theorem localizedMonomialBasis_apply_monomial (e : ℕ) (a : ResidueIndex p e) :
    localizedMonomialBasis p e a = pushF p e (residueMonomial p e a) := by
  rw [localizedMonomialBasis, Module.Basis.mk_apply]

theorem localizedMonomialBasis_apply (e : ℕ) (a : ResidueIndex p e) :
    localizedMonomialBasis p e a =
      pushF p e ((algebraMap A S t)^a.1.val * ∏ i : Fin 3, (X i : S)^(a.2 i).val) := by
  rw [localizedMonomialBasis, Module.Basis.mk_apply, residueMonomial_eq_product]

/-- The index of (txyz)^(q−1) in the four-variable residue basis. -/
def topResidueIndex (e : ℕ) : ResidueIndex p e :=
  let j : Fin (p^e) := ⟨p^e-1, Nat.sub_lt (Nat.pow_pos (Fact.out : p.Prime).pos) Nat.one_pos⟩
  (j, fun _ ↦ j)

theorem localizedMonomialBasis_top (e : ℕ) :
    localizedMonomialBasis p e (topResidueIndex p e) =
      pushF p e (((algebraMap A S t) * interpolationDelta)^(p^e-1)) := by
  rw [localizedMonomialBasis_apply, mul_pow, interpolationDelta, ← Finset.prod_pow]
  rfl

noncomputable def localizedTrace (e : ℕ) : S →+ S := paperPolynomialTrace p e

/-- This is also the concrete trace used by the fixed-exponent interpolation. -/
theorem localizedTrace_eq_localized_polynomial_projection (e : ℕ) :
    localizedTrace p e = interpolationTracePolynomialLocalization
      (p := p) (interpolationCoefficientPrime p).primeCompl e := by
  unfold localizedTrace paperPolynomialTrace interpolationTracePolynomialLocalization
    interpolationTraceFromCoefficients paperCoefficientTrace localizedUnivariateFrobeniusTrace
    paperUnivariateTrace univariateFrobeniusTrace paperUnivEquiv univariateEquiv
  rfl

private theorem trace_eq_residueProjection (e : ℕ) :
    localizedTrace p e = residueProjection p e (topResidueIndex p e) := by
  have hα : exponent (topResidueIndex p e).2 = frobeniusTopExponent p e := by
    ext i
    simp [topResidueIndex]
  have hψ : coefficientResidueMap p e (topResidueIndex p e).1 = paperCoefficientTrace p e := by
    ext a
    change paperCoefficientTrace p e (t^(p^e-1-(p^e-1))*a) = _
    rw [Nat.sub_self, pow_zero, one_mul]
  rw [residueProjection, hα, hψ]
  rfl

/-- The chosen manuscript trace really is the coefficient of the top
monomial, not just some map normalizing that monomial. -/
theorem concreteTrace_eq_top_basis_coordinate (e : ℕ) (f : S) :
    localizedTrace p e f = (localizedMonomialBasis p e).repr (pushF p e f) (topResidueIndex p e) := by
  classical
  let B := localizedMonomialBasis p e
  let j := topResidueIndex p e
  have h : residueLinearProjection p e j = B.coord j := by
    apply B.ext
    intro a
    have hbas : B a = pushF p e (residueMonomial p e a) :=
      localizedMonomialBasis_apply_monomial p e a
    rw [hbas]
    change residueProjection p e j (residueMonomial p e a) =
      B.repr (pushF p e (residueMonomial p e a)) j
    rw [residueProjection_eval, ← hbas, Module.Basis.repr_self_apply]
  rw [trace_eq_residueProjection p e]
  exact DFunLike.congr_fun h (pushF p e f)

/-- On a compatible homogeneous degree, the concrete trace has the degree
specified in the manuscript. -/
theorem concreteTrace_homogeneous (e N : ℕ) (f : S)
    (hf : f.IsHomogeneous (p^e*N+3*(p^e-1))) : (localizedTrace p e f).IsHomogeneous N :=
  paperPolynomialTrace_homogeneous p e N f hf

/-- The trace vanishes when the manuscript's degree is not a nonnegative
integer. Expressing that condition without division also covers D<3(q−1). -/
theorem concreteTrace_zero_of_off_degree (e D : ℕ) (f : S) (hf : f.IsHomogeneous D)
    (hD : ∀ N : ℕ, D ≠ p^e*N+3*(p^e-1)) : localizedTrace p e f = 0 := by
  apply MvPolynomial.eq_zero_iff.mpr
  intro b
  change (paperPolynomialTrace p e f).coeff b = 0
  rw [paperPolynomialTrace, coeff_polynomialProjectionWithCoefficients]
  have htop : (frobeniusTopExponent p e : Fin 3 →₀ ℕ).degree = 3*(p^e-1) := by
    rw [Finsupp.degree_eq_sum]
    simp
  have hdeg : (p^e • b + frobeniusTopExponent p e : Fin 3 →₀ ℕ).degree ≠ D := by
    rw [map_add, map_nsmul, htop]
    exact (hD b.degree).symm
  have hz : f.coeff (p^e • b + frobeniusTopExponent p e) = 0 :=
    hf.coeff_eq_zero (by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hdeg)
  rw [hz, map_zero]

end FRegularity.PaperResidues

#print axioms FRegularity.PaperResidues.localizedMonomialBasis_apply
#print axioms FRegularity.PaperResidues.localizedMonomialBasis_top
#print axioms FRegularity.PaperResidues.localizedTrace_eq_localized_polynomial_projection
#print axioms FRegularity.PaperResidues.concreteTrace_eq_top_basis_coordinate
#print axioms FRegularity.PaperResidues.concreteTrace_homogeneous
#print axioms FRegularity.PaperResidues.concreteTrace_zero_of_off_degree
