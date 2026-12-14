module

public import FRegularity.Interpolation.FInterpolationPolynomialQuotient
public import FRegularity.Frobenius.FPolynomialTraceLocalization
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# A polynomial presentation for the open set defined by the witness

The map from an abstract three-variable polynomial ring to the graded
algebra sends each variable to that variable times `Δ`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial

universe u v

variable {A : Type u} [CommRing A]

local notation "S" => InterpolationPolynomialRing A
local notation "B" => interpolationAlgebra

private noncomputable def deltaExponent : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

@[simp]
private theorem deltaExponent_apply (i : Fin 3) : deltaExponent i = 1 := by
  exact congrFun (Finsupp.coe_equivFunOnFinite_symm (fun _ : Fin 3 => (1 : ℕ))) i

private theorem deltaExponent_degree : deltaExponent.degree = 3 := by
  rw [Finsupp.degree_eq_sum]
  simp

private theorem interpolationDelta_eq_monomial :
    (interpolationDelta : S) = monomial deltaExponent 1 := by
  have h : Finsupp.indicator (Finset.univ : Finset (Fin 3)) (fun _ _ => (1 : ℕ)) =
      deltaExponent := by
    ext i
    simp [Finsupp.indicator]
  unfold interpolationDelta
  simpa only [pow_one] using
    (show (∏ i : Fin 3, (X i : S) ^ 1) = monomial deltaExponent 1 from by
      rw [prod_X_pow, h])

private noncomputable def interpolationMonomialIndex : (Fin 3 →₀ ℕ) →+ (Fin 3 →₀ ℕ) where
  toFun a := a + a.degree • deltaExponent
  map_zero' := by simp
  map_add' := by
    intro a b
    simp only [map_add, add_nsmul]
    ac_rfl

private theorem interpolationMonomialIndex_injective :
    Function.Injective interpolationMonomialIndex := by
  intro a b h
  change a + a.degree • deltaExponent = b + b.degree • deltaExponent at h
  have hd := congrArg Finsupp.degree h
  simp only [map_add, map_nsmul, deltaExponent_degree] at hd
  change a.degree + a.degree * 3 = b.degree + b.degree * 3 at hd
  have hab : a.degree = b.degree := by omega
  rw [hab] at h
  exact add_right_cancel h

private noncomputable def interpolationMonomialEmbedding : S →ₐ[A] S :=
  AddMonoidAlgebra.mapDomainAlgHom A A interpolationMonomialIndex

private theorem interpolationMonomialEmbedding_monomial (a : Fin 3 →₀ ℕ) (c : A) :
    interpolationMonomialEmbedding (monomial a c) = monomial (a + a.degree • deltaExponent) c := by
  exact AddMonoidAlgebra.mapDomain_single ..

private theorem interpolationMonomialEmbedding_injective :
    Function.Injective (interpolationMonomialEmbedding : S →ₐ[A] S) :=
  AddMonoidAlgebra.mapDomain_injective interpolationMonomialIndex_injective

private theorem interpolationMonomialEmbedding_X (i : Fin 3) :
    interpolationMonomialEmbedding (X i : S) = X i * interpolationDelta := by
  rw [show (X i : S) = monomial (Finsupp.single i 1) 1 from rfl,
    interpolationMonomialEmbedding_monomial, interpolationDelta_eq_monomial,
    monomial_mul_monomial, one_mul, Finsupp.degree_single, one_nsmul]

private theorem interpolation_X_delta_mem_piece (t : A) (i : Fin 3) :
    (X i * interpolationDelta : S) ∈ interpolationPiece t 1 := by
  rw [mem_interpolationPiece]
  simp only [pow_one]
  exact ⟨by
    simpa using (isHomogeneous_X (R := A) i).mul interpolationDelta_homogeneous,
    fun d => Ideal.mul_mem_left _ _ (interpolationDelta_mem_ideal t d)⟩

/-- A polynomial map into the graded algebra sending the variables to the
three degree-one elements `X i * Δ`. -/
noncomputable def polynomialMapToInterpolationAlgebra (t : A) : S →ₐ[A] B t :=
  MvPolynomial.aeval (fun i => ⟨X i * interpolationDelta,
    mem_interpolationAlgebra_of_piece (interpolation_X_delta_mem_piece t i)⟩)

private theorem polynomialMapToInterpolationAlgebra_comp (t : A) :
    (B t).val.comp (polynomialMapToInterpolationAlgebra t) = interpolationMonomialEmbedding := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, polynomialMapToInterpolationAlgebra, aeval_X]
  exact (interpolationMonomialEmbedding_X i).symm

theorem polynomialMapToInterpolationAlgebra_injective (t : A) :
    Function.Injective (polynomialMapToInterpolationAlgebra t) := by
  intro a b h
  apply interpolationMonomialEmbedding_injective
  rw [← polynomialMapToInterpolationAlgebra_comp t]
  exact congrArg (B t).val h

private theorem interpolationMonomialEmbedding_delta :
    interpolationMonomialEmbedding (interpolationDelta : S) = interpolationDelta ^ 4 := by
  rw [interpolationDelta_eq_monomial, interpolationMonomialEmbedding_monomial,
    monomial_pow, one_pow, deltaExponent_degree]
  congr 1
  rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul, add_comm]

@[simp]
theorem polynomialMapToInterpolationAlgebra_delta (t : A) :
    polynomialMapToInterpolationAlgebra t interpolationDelta = interpolationWitness t := by
  apply Subtype.ext
  change ((B t).val.comp (polynomialMapToInterpolationAlgebra t)) _ = _
  rw [polynomialMapToInterpolationAlgebra_comp]
  exact interpolationMonomialEmbedding_delta

private theorem interpolationMonomialEmbedding_homogeneous {n : ℕ} {f : S}
    (hf : f.IsHomogeneous (4 * n)) :
    interpolationMonomialEmbedding f = (interpolationDelta ^ 4) ^ n * f := by
  rw [f.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a.degree = 4 * n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp ha)
  rw [interpolationMonomialEmbedding_monomial, interpolationDelta_eq_monomial, ← pow_mul,
    monomial_pow, one_pow, monomial_mul_monomial, one_mul, ha', add_comm]

/-- A power of the witness brings any element of the graded algebra into the
image of the three-variable polynomial map. -/
theorem polynomialMapToInterpolationAlgebra_clears (t : A) (f : B t) :
    ∃ n : ℕ, ∃ g : S, polynomialMapToInterpolationAlgebra t g = (interpolationWitness t) ^ n * f := by
  have h : ∃ n : ℕ, ∃ g : S,
      interpolationMonomialEmbedding g = (interpolationDelta ^ 4) ^ n * (f : S) := by
    refine Submodule.iSup_induction (interpolationPiece t)
      (motive := fun f => ∃ n : ℕ, ∃ g : S,
        interpolationMonomialEmbedding g = (interpolationDelta ^ 4) ^ n * f)
      f.property ?_ ?_ ?_
    · intro n f hf
      exact ⟨n, f, interpolationMonomialEmbedding_homogeneous (mem_interpolationPiece.mp hf).1⟩
    · exact ⟨0, 0, by simp⟩
    · rintro f₁ f₂ ⟨n₁, g₁, h₁⟩ ⟨n₂, g₂, h₂⟩
      refine ⟨n₁ + n₂, interpolationDelta ^ n₂ * g₁ + interpolationDelta ^ n₁ * g₂, ?_⟩
      simp only [map_add, map_mul, map_pow, interpolationMonomialEmbedding_delta, h₁, h₂,
        pow_add, mul_add, ← mul_assoc]
      rw [mul_comm ((interpolationDelta ^ 4 : S) ^ n₂) ((interpolationDelta ^ 4 : S) ^ n₁)]
  obtain ⟨n, g, hg⟩ := h
  refine ⟨n, g, Subtype.ext ?_⟩
  change ((B t).val.comp (polynomialMapToInterpolationAlgebra t)) _ = _
  rw [polynomialMapToInterpolationAlgebra_comp]
  exact hg

/-- The witness is nonzero in the graded algebra over a domain. -/
theorem interpolationWitness_ne_zero [IsDomain A] (t : A) :
    interpolationWitness t ≠ 0 := by
  intro h
  have h' : (interpolationDelta : S) ^ 4 = 0 := congrArg Subtype.val h
  have hd : (interpolationDelta : S) ≠ 0 := by
    unfold interpolationDelta
    exact Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
  exact (pow_ne_zero 4 hd) h'

section Localization

variable {L : Type v} [CommRing L]

/-- The algebra structure on the witness localization from the three-variable
polynomial map. -/
@[instance_reducible]
noncomputable def polynomialAlgebraOnInterpolationAway (t : A) [Algebra (B t) L] : Algebra S L :=
  ((algebraMap (B t) L).comp (polynomialMapToInterpolationAlgebra t).toRingHom).toAlgebra

/-- Inverting the witness in the graded algebra is equivalent to localizing
the three-variable polynomial ring at the product of its variables. -/
theorem isLocalization_polynomialAway_interpolationAway [IsDomain A]
    (t : A) [Algebra (B t) L] [IsLocalization.Away (interpolationWitness t) L] :
    @IsLocalization S _ (Submonoid.powers (interpolationDelta : S)) L _
      (polynomialAlgebraOnInterpolationAway t) := by
  let := polynomialAlgebraOnInterpolationAway (L := L) t
  have hdelta : algebraMap S L interpolationDelta = algebraMap (B t) L (interpolationWitness t) := by
    change algebraMap (B t) L (polynomialMapToInterpolationAlgebra t interpolationDelta) = _
    rw [polynomialMapToInterpolationAlgebra_delta]
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    simpa only [map_pow, hdelta] using IsLocalization.map_units L
      (⟨(interpolationWitness t) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (interpolationWitness t))
  · intro z
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (interpolationWitness t)) z
    obtain ⟨k, g, hg⟩ := polynomialMapToInterpolationAlgebra_clears t x
    refine ⟨(g, ⟨(interpolationDelta : S) ^ (n + k), ⟨n + k, rfl⟩⟩), ?_⟩
    change z * algebraMap S L (interpolationDelta ^ (n + k)) =
      algebraMap (B t) L (polynomialMapToInterpolationAlgebra t g)
    have hx' : z * (algebraMap (B t) L (interpolationWitness t)) ^ n = algebraMap (B t) L x := by
      simpa only [map_pow] using hx
    rw [hg, map_mul, map_pow, map_pow, hdelta, pow_add, ← mul_assoc, hx', mul_comm]
  · intro x y hxy
    have hi : Function.Injective (algebraMap (B t) L) :=
      IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors (interpolationWitness_ne_zero t))
    have hxy' : x = y := (polynomialMapToInterpolationAlgebra_injective t) (hi hxy)
    exact ⟨1, congrArg (fun z : S => (1 : S) * z) hxy'⟩

/-- Strong Frobenius regularity of the coefficient polynomial ring implies
strong Frobenius regularity on the witness open set of the graded algebra. -/
theorem stronglyFRegular_interpolationLocalizationAway [IsDomain A]
    {p : ℕ} [ExpChar A p] [ExpChar L p] (t : A) [Algebra (B t) L]
    [IsLocalization.Away (interpolationWitness t) L]
    (hS : StronglyFRegular p S) : StronglyFRegular p L := by
  let := polynomialAlgebraOnInterpolationAway (L := L) t
  let := isLocalization_polynomialAway_interpolationAway (L := L) t
  exact stronglyFRegular_localization (Submonoid.powers (interpolationDelta : S)) hS

end Localization

end FRegularity
