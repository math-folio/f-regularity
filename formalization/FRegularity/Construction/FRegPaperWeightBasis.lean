import FRegularity.Construction.FRegPaperFreeBasis
import Mathlib.RingTheory.AlgebraTower

/-!
# The weight-n monomial basis of the integral graded piece

Restrict the rank-seven polynomial basis by the actual homogeneous
projection, without specialization, division, or a rank comparison.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FRegularity.PaperFreeBasis

open MvPolynomial

private theorem projected_basis
    {A V S ι : Type*} [CommRing A]
    [AddCommGroup V] [Module A V] [AddCommGroup S] [Module A S]
    (b : Module.Basis ι A V) (keep : ι → Prop) (Y : Submodule A S)
    (i : V →ₗ[A] S) (inj : Function.Injective i)
    (π : S →ₗ[A] S) (v : {a // keep a} → Y)
    (hv : ∀ a, (v a).val = i (b a.val))
    (hon : ∀ a, keep a → π (i (b a)) = i (b a))
    (hoff : ∀ a, ¬ keep a → π (i (b a)) = 0)
    (hex : ∀ y : Y, ∃ x : V, π (i x) = y.val) :
    LinearIndependent A v ∧ ⊤ ≤ Submodule.span A (Set.range v) := by
  constructor
  · apply LinearIndependent.of_comp Y.subtype
    have h := (b.linearIndependent.comp (fun a : {a // keep a} ↦ a.val)
      Subtype.val_injective).map' i (LinearMap.ker_eq_bot.mpr inj)
    have he : Y.subtype ∘ v = i ∘ b ∘ (fun a : {a // keep a} ↦ a.val) := funext hv
    rw [he]
    exact h
  · let W := Submodule.span A (Set.range v)
    have h : (⊤ : Submodule A V) ≤ (W.map Y.subtype).comap (π.comp i) := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change π (i (b a)) ∈ W.map Y.subtype
      by_cases ha : keep a
      · rw [hon a ha]
        exact ⟨v ⟨a,ha⟩,Submodule.subset_span (Set.mem_range_self _),hv ⟨a,ha⟩⟩
      · rw [hoff a ha]
        exact zero_mem _
    intro y _
    obtain ⟨x,hx⟩ := hex y
    have hw : π (i x) ∈ W.map Y.subtype := h (show x ∈ (⊤ : Submodule A V) from Submodule.mem_top)
    obtain ⟨z,hz,hzy⟩ := hw
    exact (show z = y from Subtype.ext (hzy.trans hx)) ▸ hz

/-- Degrees of (1,a,b,c,ab,bc,ca), in that order. -/
def letterDegree : Fin 7 → ℕ := ![0,1,1,1,2,2,2]

/-- Exactly the exponent triples and basis labels of total degree n. -/
abbrev WeightIndex (n : ℕ) :=
  {u : (Fin 3 →₀ ℕ) × Fin 7 // u.1.degree + letterDegree u.2 = n}

variable {A : Type*} [CommRing A] (t : A)
local notation "S" => InterpolationPolynomialRing A
local notation "B" => interpolationAlgebra t
local notation "Q₀" => MvPolynomial (Fin 3) A
local notation "a₀" => fiberSmallGenerator t 0
local notation "b₀" => fiberSmallGenerator t 1
local notation "c₀" => fiberSmallGenerator t 2

private theorem unitPiece : (1 : S) ∈ interpolationPiece t 0 := by
  rw [mem_interpolationPiece]
  simp only [mul_zero, pow_zero, Ideal.one_eq_top, Submodule.mem_top, implies_true, and_true]
  simpa using isHomogeneous_C (Fin 3) (1 : A)

private theorem letterPiece (j : Fin 7) :
    (basisVals a₀ b₀ c₀ j : B).val ∈ interpolationPiece t (letterDegree j) := by
  fin_cases j
  · exact unitPiece t
  · exact fiberSmallPolynomial_mem_piece t 0
  · exact fiberSmallPolynomial_mem_piece t 1
  · exact fiberSmallPolynomial_mem_piece t 2
  · exact interpolationPiece_mul (fiberSmallPolynomial_mem_piece t 0)
      (fiberSmallPolynomial_mem_piece t 1)
  · exact interpolationPiece_mul (fiberSmallPolynomial_mem_piece t 1)
      (fiberSmallPolynomial_mem_piece t 2)
  · exact interpolationPiece_mul (fiberSmallPolynomial_mem_piece t 2)
      (fiberSmallPolynomial_mem_piece t 0)

private theorem powerPiece (i : Fin 3) (n : ℕ) :
    (fiberLargeGenerator t i ^ n : B).val ∈ interpolationPiece t n := by
  induction n with
  | zero => rw [pow_zero]; exact unitPiece t
  | succ k ih =>
    rw [pow_succ]
    exact interpolationPiece_mul ih (fiberLargePolynomial_mem_piece t i)

def basisWord (u : (Fin 3 →₀ ℕ) × Fin 7) : B :=
  fiberLargeGenerator t 0 ^ u.1 0 * fiberLargeGenerator t 1 ^ u.1 1 *
    fiberLargeGenerator t 2 ^ u.1 2 * basisVals a₀ b₀ c₀ u.2

theorem basisWord_piece (u : (Fin 3 →₀ ℕ) × Fin 7) :
    (basisWord t u).val ∈ interpolationPiece t (u.1.degree + letterDegree u.2) := by
  rw [interpolationCyclicDegree _ 0]
  exact interpolationPiece_mul (interpolationPiece_mul
    (interpolationPiece_mul (powerPiece t 0 (u.1 0)) (powerPiece t 1 (u.1 1)))
    (powerPiece t 2 (u.1 2))) (letterPiece t u.2)

def gradedWord (n : ℕ) (u : WeightIndex n) : interpolationPiece t n :=
  ⟨(basisWord t u.val).val, by
    have h := basisWord_piece t u.val
    rw [u.property] at h
    exact h⟩

variable [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
  (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)

local instance weightTower : IsScalarTower A Q₀ B :=
  IsScalarTower.of_algebraMap_eq fun d ↦ by
    change algebraMap A B d = MvPolynomial.aeval (fiberLargeGenerator t) (MvPolynomial.C d)
    simp

private def polynomialBasis :
    Module.Basis ((Fin 3 →₀ ℕ) × Fin 7) A B :=
  (MvPolynomial.basisMonomials (Fin 3) A).smulTower (interpolationPaperBasis t ht hm)

private theorem polynomialBasis_apply (u : (Fin 3 →₀ ℕ) × Fin 7) :
    polynomialBasis t ht hm u = basisWord t u := by
  rw [polynomialBasis, Module.Basis.smulTower_apply, MvPolynomial.coe_basisMonomials,
    interpolationPaperBasis_apply, Algebra.smul_def, qAlgebraMap,
    MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  rfl

include ht hm in
private theorem gradedWord_spec (n : ℕ) :
    LinearIndependent A (gradedWord t n) ∧
      ⊤ ≤ Submodule.span A (Set.range (gradedWord t n)) := by
  let i : B →ₗ[A] S := (interpolationAlgebra t).val.toLinearMap
  have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext h
  refine projected_basis (polynomialBasis t ht hm)
    (fun u ↦ u.1.degree + letterDegree u.2 = n) _ i hi
    (homogeneousComponent (4*n)) _ ?_ ?_ ?_ ?_
  · intro u
    rw [polynomialBasis_apply]
    rfl
  · intro u hu
    rw [polynomialBasis_apply]
    have hp := (mem_interpolationPiece.mp (basisWord_piece t u)).1
    change homogeneousComponent (4*n) (basisWord t u).val = (basisWord t u).val
    rw [hu] at hp
    exact homogeneousComponent_eq_self hp
  · intro u hu
    rw [polynomialBasis_apply]
    have hp := (mem_interpolationPiece.mp (basisWord_piece t u)).1
    change homogeneousComponent (4*n) (basisWord t u).val = 0
    rw [homogeneousComponent_of_mem (n := 4*(u.1.degree + letterDegree u.2)) hp,
      ite_eq_right (by omega)]
  · intro y
    refine ⟨⟨y.val, Submodule.mem_iSup_of_mem n y.property⟩, ?_⟩
    change homogeneousComponent (4*n) y.val = y.val
    exact homogeneousComponent_eq_self (mem_interpolationPiece.mp y.property).1

/-- For every n, the monomials of exactly the displayed total degree are
an integral basis, not merely a spanning family. -/
def weightBasis (n : ℕ) : Module.Basis (WeightIndex n) A (interpolationPiece t n) :=
  Module.Basis.mk (gradedWord_spec t ht hm n).1 (gradedWord_spec t ht hm n).2

theorem weightBasis_apply (n : ℕ) (u : WeightIndex n) :
    (weightBasis t ht hm n u).val =
    (fiberLargeGenerator t 0 ^ u.val.1 0 * fiberLargeGenerator t 1 ^ u.val.1 1 *
      fiberLargeGenerator t 2 ^ u.val.1 2 * basisVals a₀ b₀ c₀ u.val.2 : B).val := by
  rw [weightBasis,Module.Basis.mk_apply]
  rfl

end FRegularity.PaperFreeBasis

#print axioms FRegularity.PaperFreeBasis.weightBasis
#print axioms FRegularity.PaperFreeBasis.weightBasis_apply
