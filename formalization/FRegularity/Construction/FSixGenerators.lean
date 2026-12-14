module

public import FRegularity.GenericFiber.FGenericFiberGenerators
public import FRegularity.Construction.FSixArithmetic
public import FRegularity.Interpolation.FInterpolationIntersectionBasis
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.FiniteType

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity
open MvPolynomial
variable {A : Type*} [CommRing A]

local notation "S" => InterpolationPolynomialRing A
local notation "E" => Fin 3 →₀ ℕ

@[expose] noncomputable def interpolationSix (t : A) : Submodule A S :=
  Submodule.span A (Set.range (fiberSmallPolynomial (K := A)) ∪ Set.range (fiberLargePolynomial t))

private theorem six_le (t : A) :
    interpolationSix t ≤ interpolationPiece t 1 :=
  Submodule.span_le.mpr (fun _ h ↦ h.elim
    (fun ⟨i, hi⟩ ↦ hi ▸ fiberSmallPolynomial_mem_piece t i)
    (fun ⟨i, hi⟩ ↦ hi ▸ fiberLargePolynomial_mem_piece t i))

theorem interpolationSix_pow_le (t : A) (n : ℕ) :
    interpolationSix t ^ n ≤ interpolationPiece t n :=
  Nat.rec (motive := fun j ↦ interpolationSix t ^ j ≤ interpolationPiece t j)
    (show interpolationSix t ^ 0 ≤ interpolationPiece t 0 from
      pow_zero (interpolationSix t) ▸ (Submodule.one_le.mpr
        (mem_interpolationPiece.mpr ⟨isHomogeneous_one _ _, fun d ↦ by simp⟩) :
        (1 : Submodule A S) ≤ interpolationPiece t 0))
    (fun j ih ↦ (pow_succ (interpolationSix t) j).symm ▸
      (Submodule.mul_le.mpr fun _ hf _ hg ↦ interpolationPiece_mul (ih hf) (six_le t hg) :
      interpolationSix t ^ j * interpolationSix t ≤ interpolationPiece t (j+1))) n

private noncomputable abbrev reduceT (t : A) := Ideal.Quotient.mk (Ideal.span {t})

private def HasLift (t : A) (n x y z : ℕ) : Prop :=
  ∃ f ∈ interpolationSix t ^ n, MvPolynomial.map (reduceT t) f =
    X (0 : Fin 3) ^ x * X 1 ^ y * X 2 ^ z

private theorem regroup {R : Type*} [CommMonoid R] (a b c d e f : R) :
    a*b*c*(d*e*f) = a*d*(b*e)*(c*f) := by ac_rfl

private theorem lift_mul {t : A} {n a b c x y z : ℕ}
    (h : HasLift t 1 a b c) (hx : a ≤ x) (hy : b ≤ y) (hz : c ≤ z)
    (ih : HasLift t n (x-a) (y-b) (z-c)) : HasLift t (n+1) x y z :=
  let ⟨f, hf, h₁⟩ := ih
  let ⟨g, hg, h₂⟩ := h
  ⟨f*g, (pow_succ (interpolationSix t) n).symm ▸
    Submodule.mul_mem_mul hf (show g ∈ interpolationSix t from (pow_one (interpolationSix t)) ▸ hg),
    calc
      _ = (X (0 : Fin 3) ^ (x-a) * X 0 ^ a) * (X 1 ^ (y-b) * X 1 ^ b) *
          (X 2 ^ (z-c) * X 2 ^ c) := by rw [map_mul, h₁, h₂, regroup]
      _ = _ := by simp only [← pow_add, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, Nat.sub_add_cancel hz]⟩

private theorem lift0 (t : A) : HasLift t 1 1 0 3 :=
  ⟨fiberLargePolynomial t 0, (pow_one (interpolationSix t)).symm ▸
    (show fiberLargePolynomial t 0 ∈ interpolationSix t from
      Submodule.subset_span (Or.inr ⟨0, rfl⟩)),
    by simp [fiberLargePolynomial, pow_succ, mul_assoc, mul_comm]⟩

private theorem lift1 (t : A) : HasLift t 1 3 1 0 :=
  ⟨fiberLargePolynomial t 1, (pow_one (interpolationSix t)).symm ▸
    (show fiberLargePolynomial t 1 ∈ interpolationSix t from
      Submodule.subset_span (Or.inr ⟨1, rfl⟩)),
    by simp [fiberLargePolynomial, pow_succ, mul_assoc, mul_comm]⟩

private theorem lift2 (t : A) : HasLift t 1 0 3 1 :=
  ⟨fiberLargePolynomial t 2, (pow_one (interpolationSix t)).symm ▸
    (show fiberLargePolynomial t 2 ∈ interpolationSix t from
      Submodule.subset_span (Or.inr ⟨2, rfl⟩)),
    by simp [fiberLargePolynomial, pow_succ, mul_assoc, mul_comm]⟩

private theorem lift3 (t : A) : HasLift t 1 2 1 1 :=
  ⟨fiberSmallPolynomial 0, (pow_one (interpolationSix t)).symm ▸
    (show fiberSmallPolynomial 0 ∈ interpolationSix t from
      Submodule.subset_span (Or.inl ⟨0, rfl⟩)),
    by simp [fiberSmallPolynomial, interpolationDelta, Fin.prod_univ_three, pow_succ, mul_assoc, mul_comm]⟩

private theorem lift4 (t : A) : HasLift t 1 1 2 1 :=
  ⟨fiberSmallPolynomial 1, (pow_one (interpolationSix t)).symm ▸
    (show fiberSmallPolynomial 1 ∈ interpolationSix t from
      Submodule.subset_span (Or.inl ⟨1, rfl⟩)),
    by simp [fiberSmallPolynomial, interpolationDelta, Fin.prod_univ_three, pow_succ, mul_assoc, mul_left_comm, mul_comm]⟩

private theorem lift5 (t : A) : HasLift t 1 1 1 2 :=
  ⟨fiberSmallPolynomial 2, (pow_one (interpolationSix t)).symm ▸
    (show fiberSmallPolynomial 2 ∈ interpolationSix t from
      Submodule.subset_span (Or.inl ⟨2, rfl⟩)),
    by simp [fiberSmallPolynomial, interpolationDelta, Fin.prod_univ_three, pow_succ, mul_assoc, mul_left_comm, mul_comm]⟩

private theorem lift_good (t : A) (n x y z : ℕ) (hd : x+y+z = 4*n)
    (h₁ : 3*x+y ≥ 3*n) (h₂ : 3*y+z ≥ 3*n) (h₃ : 3*z+x ≥ 3*n) :
    HasLift t n x y z := by
  induction n generalizing x y z with
  | zero =>
    exact ⟨1, by simp [Submodule.one_le.mp (le_refl (1 : Submodule A S))],
      by simp [show x = 0 by omega, show y = 0 by omega, show z = 0 by omega]⟩
  | succ n ih =>
    rcases interpolation_subtract_six hd h₁ h₂ h₃ with h|h|h|h|h|h
    · exact lift_mul (lift0 t) (by omega) (by omega) (by omega)
        (ih _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact lift_mul (lift1 t) (by omega) (by omega) (by omega)
        (ih _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact lift_mul (lift2 t) (by omega) (by omega) (by omega)
        (ih _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact lift_mul (lift3 t) (by omega) (by omega) (by omega)
        (ih _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact lift_mul (lift4 t) (by omega) (by omega) (by omega)
        (ih _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact lift_mul (lift5 t) (by omega) (by omega) (by omega)
        (ih _ _ _ (by omega) (by omega) (by omega) (by omega))

private theorem lift_monomial {t : A} {f : S} {n : ℕ} (hf : f ∈ interpolationPiece t n)
    (e : E) (he : e ∈ f.support) :
    ∃ g ∈ interpolationSix t ^ n, MvPolynomial.map (reduceT t) g =
      MvPolynomial.map (reduceT t) (monomial e (f.coeff e)) :=
  open Classical in
  if hz : reduceT t (f.coeff e) = 0 then
    ⟨0, Submodule.zero_mem _, by simp [hz]⟩
  else
    have hd : e.degree = 4*n := (DFunLike.congr_fun Finsupp.degree_eq_weight_one e).trans
      ((mem_interpolationPiece.mp hf).1 (mem_support_iff.mp he))
    have good (d : Fin 3) : 3 * e d + e (d+1) ≥ 3*n :=
      Classical.byContradiction fun h ↦ hz <| calc
        _ = (MvPolynomial.map (reduceT t) (interpolationDeform (-t) d f)).coeff e := by
            simp [interpolationDeform_map, interpolationDeform_zero, coeff_map]
        _ = 0 := by rw [coeff_map, (interpolationIdeal_mem_iff_adapted t d n f).mp
              ((mem_interpolationPiece.mp hf).2 d) e (by omega), map_zero]
    let ⟨g,hg,h⟩ := lift_good t n (e 0) (e 1) (e 2)
      ((interpolationCyclicDegree e 0).symm.trans hd) (good 0) (good 1) (good 2)
    have hmono : monomial e (1 : A ⧸ Ideal.span {t}) =
        X 0 ^ e 0 * X 1 ^ e 1 * X 2 ^ e 2 := by
      simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      exact congrArg (fun m : E ↦ monomial m (1 : A ⧸ Ideal.span {t}))
        (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
    ⟨f.coeff e • g, Submodule.smul_mem _ _ hg, by
      rw [← C_mul', map_mul, map_C, h, ← hmono, C_mul_monomial, mul_one, map_monomial]⟩

private theorem lift_piece {t : A} {f : S} {n : ℕ} (hf : f ∈ interpolationPiece t n) :
    ∃ g ∈ interpolationSix t ^ n, MvPolynomial.map (reduceT t) g = MvPolynomial.map (reduceT t) f :=
  let g (i : f.support) := (lift_monomial hf i.val i.property).choose
  have hg (i : f.support) := (lift_monomial hf i.val i.property).choose_spec
  ⟨∑ i : f.support, g i, Submodule.sum_mem _ (fun i _ ↦ (hg i).1), calc
    _ = ∑ i : f.support, MvPolynomial.map (reduceT t) (monomial i.val (f.coeff i.val)) :=
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ (hg i).2)
    _ = _ := by rw [← map_sum, Finset.sum_coe_sort f.support (fun i ↦ monomial i (f.coeff i)),
        ← as_sum]⟩

private theorem scalar_remainder [IsDomain A] {t : A} (ht : t ≠ 0) {f : S} {n : ℕ}
    (hf : f ∈ interpolationPiece t n) (hz : MvPolynomial.map (reduceT t) f = 0) :
    f ∈ (Ideal.span {t} : Ideal A) • interpolationPiece t n :=
  have hm : f ∈ Ideal.map C (Ideal.span {t}) :=
    mem_map_C_iff.mpr fun e ↦ Ideal.Quotient.eq_zero_iff_mem.mp
      ((coeff_map (reduceT t) f e).symm.trans (by simp [hz]))
  have hd : C t ∣ f := Ideal.mem_span_singleton.mp (by
    simpa only [Ideal.map_span, Set.image_singleton] using hm)
  let ⟨g,hg⟩ := hd
  have h : f = t • g := hg.trans C_mul'
  have hgf : g ∈ interpolationPiece t n :=
    mem_interpolationPiece.mpr
      ⟨fun {e} he ↦ (mem_interpolationPiece.mp hf).1 (show f.coeff e ≠ 0 from
          by rw [hg, coeff_C_mul]; exact mul_ne_zero ht he),
        fun d ↦ interpolationIdeal_cancel_smul (fun _ h0 ↦ (mul_eq_zero.mp h0).resolve_left ht)
          d n g (h ▸ (mem_interpolationPiece.mp hf).2 d)⟩
  h.symm ▸ Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton t)) hgf

variable [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]

theorem interpolationPiece_eq_six_pow {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (n : ℕ) : interpolationPiece t n = interpolationSix t ^ n :=
  have hJ : Ideal.span {t} ≤ Ring.jacobson A :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show t ∈ Ring.jacobson A by
      simpa only [IsLocalRing.ringJacobson_eq_maximalIdeal] using hm))
  have hfg : (interpolationPiece t n).FG :=
    (homogeneousSubmodule_fg (Fin 3) A (4*n)).of_le inf_le_left
  le_antisymm (Submodule.le_of_le_smul_of_le_jacobson hfg hJ (fun f hf ↦
    let ⟨g,hg,h⟩ := lift_piece hf
    Submodule.mem_sup.mpr ⟨g,hg,f-g,
      scalar_remainder ht ((interpolationPiece t n).sub_mem hf (interpolationSix_pow_le t n hg))
        ((map_sub _ _ _).trans (sub_eq_zero.mpr h.symm)), add_sub_cancel _ _⟩))
    (interpolationSix_pow_le t n)

theorem interpolationPiece_one_le_span {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    interpolationPiece t 1 ≤ Submodule.span A
      (Set.range (fiberSmallPolynomial (K := A)) ∪ Set.range (fiberLargePolynomial t)) :=
  le_of_eq ((interpolationPiece_eq_six_pow ht hm 1).trans (pow_one _))

theorem interpolationAlgebra_eq_adjoin {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    interpolationAlgebra t = Algebra.adjoin A
      (Set.range (fiberSmallPolynomial (K := A)) ∪ Set.range (fiberLargePolynomial t)) :=
  let D := Algebra.adjoin A
      (Set.range (fiberSmallPolynomial (K := A)) ∪ Set.range (fiberLargePolynomial t))
  have h₁ : interpolationSix t ≤ D.toSubmodule :=
    Submodule.span_le.mpr Algebra.subset_adjoin
  have h (n : ℕ) : interpolationSix t ^ n ≤ D.toSubmodule :=
    Nat.rec (motive := fun j ↦ interpolationSix t ^ j ≤ D.toSubmodule)
      ((pow_zero (interpolationSix t)).symm ▸ (Submodule.one_le.mpr D.one_mem :
        (1 : Submodule A S) ≤ D.toSubmodule))
      (fun j ih ↦ (pow_succ (interpolationSix t) j).symm ▸
        (Submodule.mul_le.mpr fun _ hf _ hg ↦ D.mul_mem (ih hf) (h₁ hg) :
          interpolationSix t ^ j * interpolationSix t ≤ D.toSubmodule)) n
  le_antisymm (show (⨆ n, interpolationPiece t n) ≤ D.toSubmodule from iSup_le fun n ↦
    le_trans (le_of_eq (interpolationPiece_eq_six_pow ht hm n)) (h n))
    (Algebra.adjoin_le fun _ he ↦
      mem_interpolationAlgebra_of_piece (six_le t (Submodule.subset_span he)))

theorem interpolationAlgebra_finiteType {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    Algebra.FiniteType A (interpolationAlgebra t) :=
  have hfin := (Set.finite_range (fiberSmallPolynomial (K := A))).union
    (Set.finite_range (fiberLargePolynomial t))
  (Subalgebra.fg_iff_finiteType _).mp ⟨hfin.toFinset, by
    rw [Set.Finite.coe_toFinset, interpolationAlgebra_eq_adjoin ht hm]⟩

end FRegularity
