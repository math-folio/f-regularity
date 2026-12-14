module

public import FRegularity.TestIdeals.FRegPaperSplinter
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The dimension of the generic stalk

The upper bound is obtained over the fraction field, while the strict
three-step prime chain already exists over the coefficient domain.
Neither the field nor the coefficient domain needs to be perfect.
-/

public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperSplinter

open WeakLocus TightPlus
/-- A finitely generated subalgebra of a three-variable polynomial ring
over a field has dimension at most three, by Noether normalization. -/
theorem dimension_bound {K : Type} [Field K]
    (B : Subalgebra K (MvPolynomial (Fin 3) K)) [Algebra.FiniteType K B] :
    ringKrullDim B ≤ 3 := by
  obtain ⟨d,f,hf,u⟩ := exists_integral_inj_algHom_of_fg K B
  have h := trdeg_le_of_injective (B.val.comp f) (Subtype.val_injective.comp hf)
  have hd : d ≤ 3 := by
    simpa [MvPolynomial.trdeg_of_isDomain] using h
  let := f.toRingHom.toAlgebra
  let : Algebra.IsIntegral (MvPolynomial (Fin d) K) B := ⟨u⟩
  calc
    ringKrullDim B ≤ ringKrullDim (MvPolynomial (Fin d) K) :=
      Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin d) K) B))
        (fun P Q h ↦ Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin d) K)
          (I := P.asIdeal) (J := Q.asIdeal) h)
    _ = d := by simp [ringKrullDim_eq_zero_of_field]
    _ ≤ 3 := by exact_mod_cast hd

variable {A : Type} [CommRing A] [IsDomain A]

/-- Inverting all nonzero coefficients preserves the height of the
positive-degree prime. Over the fraction field the algebra is affine. -/
theorem line_upper {t : A} (ht : t ≠ 0) : (line t).asIdeal.height ≤ 3 := by
  let K := FractionRing A
  let M := (nonZeroDivisors A).map (algebraMap A (interpolationAlgebra t))
  let G := interpolationAlgebra (algebraMap A K t)
  have hi := IsFractionRing.injective A K
  obtain ⟨p,hp⟩ := ExpChar.exists K
  have hu : IsUnit (algebraMap A K t) := isUnit_iff_ne_zero.mpr (by
    intro e
    exact ht (hi (e.trans (map_zero _).symm)))
  let : Algebra.FiniteType K G := TightPlus.affine p hu
  let : Algebra (interpolationAlgebra t) G :=
    (interpolationBaseChange (algebraMap A K) t).toAlgebra
  let : IsLocalization M G := baseLocalization (nonZeroDivisors A) t hi
  have hd : Disjoint (M : Set (interpolationAlgebra t))
      ((line t).asIdeal : Set (interpolationAlgebra t)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ h
    exact nonZeroDivisors.ne_zero ha ((coeff_base t a).symm.trans (RingHom.mem_ker.mp h))
  let P := (line t).asIdeal.map (algebraMap (interpolationAlgebra t) G)
  have : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M G _ (line t).isPrime hd
  have h := P.height_le_ringKrullDim_of_isPrime.trans (dimension_bound G)
  rw [← IsLocalization.height_map_of_disjoint (S := G) M (line t).asIdeal hd]
  apply WithBot.coe_le_coe.mp
  change (↑P.height : WithBot ENat) ≤ ↑(3 : ENat)
  simpa using h

private theorem constant_erase (i : Fin 3) (x : InterpolationPolynomialRing A) :
    MvPolynomial.constantCoeff (TightPlus.fiberErase i x) = MvPolynomial.constantCoeff x := by
  have h : MvPolynomial.constantCoeff.comp (TightPlus.fiberErase (K := A) i).toRingHom =
      MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro j
      by_cases h : j = i
      · simp [h]
      · simp [TightPlus.fiberErase_X_ne h]
  exact DFunLike.congr_fun h x

/-- Successively setting the variables to zero gives a chain of length
three. Each strict inclusion uses a different large generator. -/
theorem line_lower {t : A} (ht : t ≠ 0) : 3 ≤ (line t).asIdeal.height := by
  let f := (TightPlus.fiberErase 0).toRingHom.comp (interpolationAlgebra t).val.toRingHom
  let g := (TightPlus.fiberErase 1).toRingHom.comp f
  have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have hq : (RingHom.ker g).IsPrime := RingHom.ker_isPrime _
  have h01 : (⊥ : Ideal (interpolationAlgebra t)) < RingHom.ker f := by
    refine lt_of_le_not_ge bot_le fun h ↦ ?_
    have hx : fiberLargeGenerator t 0 ∈ RingHom.ker f := by
      change TightPlus.fiberErase 0 (fiberLargePolynomial t 0) = 0
      simp [fiberLargePolynomial]
    have e := congrArg (fun x : interpolationAlgebra t ↦ TightPlus.fiberVertex 0 x.val)
      ((Submodule.mem_bot _).mp (h hx))
    change TightPlus.fiberVertex 0 (fiberLargePolynomial t 0) = TightPlus.fiberVertex 0 (0 : InterpolationPolynomialRing A) at e
    simp [fiberLargePolynomial, ht] at e
  have h12 : RingHom.ker f < RingHom.ker g := by
    refine lt_of_le_not_ge ?_ fun h ↦ ?_
    · intro a ha
      change TightPlus.fiberErase 1 (f a) = 0
      rw [RingHom.mem_ker.mp ha,map_zero]
    · have hy : fiberLargeGenerator t 1 ∈ RingHom.ker g := by
        change TightPlus.fiberErase 1 (TightPlus.fiberErase 0 (fiberLargePolynomial t 1)) = 0
        simp [fiberLargePolynomial, TightPlus.fiberErase_X_ne (show (1 : Fin 3) ≠ 0 by decide)]
      have e := congrArg (TightPlus.fiberVertex 1) (RingHom.mem_ker.mp (h hy))
      change TightPlus.fiberVertex 1 (TightPlus.fiberErase 0 (fiberLargePolynomial t 1)) = TightPlus.fiberVertex 1
        (0 : InterpolationPolynomialRing A) at e
      simp [fiberLargePolynomial, TightPlus.fiberErase, ht] at e
  have h23 : RingHom.ker g < (line t).asIdeal := by
    refine lt_of_le_not_ge ?_ fun h ↦ ?_
    · intro a ha
      have e := congrArg MvPolynomial.constantCoeff (RingHom.mem_ker.mp ha)
      change MvPolynomial.constantCoeff (TightPlus.fiberErase 1 (TightPlus.fiberErase 0 a.val)) =
        MvPolynomial.constantCoeff (0 : InterpolationPolynomialRing A) at e
      rw [constant_erase,constant_erase,map_zero] at e
      exact e
    · have hz : fiberLargeGenerator t 2 ∈ (line t).asIdeal := by
        change MvPolynomial.constantCoeff (fiberLargePolynomial t 2) = 0
        simp [fiberLargePolynomial]
      have e := congrArg (TightPlus.fiberVertex 2) (RingHom.mem_ker.mp (h hz))
      change TightPlus.fiberVertex 2 (TightPlus.fiberErase 1 (TightPlus.fiberErase 0 (fiberLargePolynomial t 2))) =
        TightPlus.fiberVertex 2 (0 : InterpolationPolynomialRing A) at e
      simp [fiberLargePolynomial, TightPlus.fiberErase, ht] at e
  calc
    3 = (⊥ : Ideal (interpolationAlgebra t)).height + 1 + 1 + 1 := by
      rw [Ideal.height_bot]; norm_num
    _ ≤ (RingHom.ker f).height + 1 + 1 := by
      gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime h01
    _ ≤ (RingHom.ker g).height + 1 := by
      gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime h12
    _ ≤ (line t).asIdeal.height := Ideal.height_add_one_le_of_lt_of_isPrime h23

theorem line_height {t : A} (ht : t ≠ 0) : (line t).asIdeal.height = 3 :=
  (line_upper ht).antisymm (line_lower ht)

set_option backward.isDefEq.respectTransparency false in
theorem vertexPrime_height [IsLocalRing A] {t : A} (ht : t ≠ 0) :
    Ideal.height (R := InterpolationVertexRing t) (vertexPrime t) = 3 := by
  unfold vertexPrime
  rw [IsLocalization.height_map_of_disjoint (interpolationVertex t).primeCompl _
    (line_disjoint t), line_height ht]

set_option backward.isDefEq.respectTransparency false in
theorem vertexPrime_dimension [IsLocalRing A] {t : A} (ht : t ≠ 0)
    (S : Type) [CommRing S] [Algebra (InterpolationVertexRing t) S]
    [IsLocalization.AtPrime S (vertexPrime t)] :
    ringKrullDim S = 3 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (R := InterpolationVertexRing t) (vertexPrime t) S, vertexPrime_height ht]
  norm_num

theorem generic_dimension (p : ℕ) [Fact p.Prime] :
    ringKrullDim (GenericStalk p) = 3 :=
  vertexPrime_dimension (interpolationCoefficientParameter_ne_zero p) (GenericStalk p)

universe v
/-- The full three-dimensional local splinter conclusion, in the same
explicit family for each prime, with no completeness or excellence input. -/
theorem three_dimensional_splinter (p : ℕ) [Fact p.Prime] :
    ∃ _ : ExpChar (GenericStalk p) p, IsLocalRing (GenericStalk p) ∧
      IsDomain (GenericStalk p) ∧ IsNoetherianRing (GenericStalk p) ∧
      ringKrullDim (GenericStalk p) = 3 ∧ Splinter.{0,v} (GenericStalk p) ∧
      ¬ WeaklyFRegular p (GenericStalk p) := by
  obtain ⟨e,l,d,n,h,b⟩ := generic_failure.{v} p
  exact ⟨e,l,d,n,generic_dimension p,h,b⟩

end FRegularity.PaperSplinter
