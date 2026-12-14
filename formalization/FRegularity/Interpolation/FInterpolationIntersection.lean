module

public import FRegularity.Interpolation.FInterpolationIntersectionBasis
public import FRegularity.Interpolation.FInterpolationPolynomialQuotient

/-!
# Simultaneous reduction for the three cyclic ideal powers

The forbidden coordinates of the three adapted bases form disjoint sets
in degree `4 * n`. Their coefficient matrix on those monomials reduces to
the identity in the residue field.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

open MvPolynomial

variable {A : Type u} [CommRing A]

local notation "S" => InterpolationPolynomialRing A
local notation "E" => Fin 3 →₀ ℕ

/-- A monomial coordinate of a cyclic quotient in degree `4 * n`. -/
abbrev InterpolationRemainderIndex (n : ℕ) :=
  {i : Fin 3 × E // i.2.degree = 4 * n ∧ i.2 i.1 + i.2 (i.1 + 1) / 3 < n}

instance (n : ℕ) : Finite (InterpolationRemainderIndex n) := by
  let encode (i : InterpolationRemainderIndex n) : Fin 3 × (Fin 3 → Fin (4 * n + 1)) :=
    (i.1.1, fun d ↦ ⟨i.1.2 d, by
      have h := interpolationCyclicDegree i.1.2 d
      rw [i.2.1] at h
      omega⟩)
  apply Finite.of_injective encode
  intro i j hij
  apply Subtype.ext
  refine Prod.ext (congrArg (fun p : Fin 3 × (Fin 3 → Fin (4 * n + 1)) ↦ p.1) hij) ?_
  ext d
  exact congrArg (fun p ↦ (p.2 d).val) hij

noncomputable instance (n : ℕ) : Fintype (InterpolationRemainderIndex n) :=
  Fintype.ofFinite _

private theorem last_next_eq : ∀ d : Fin 3, d + 1 + 1 + 1 = d := by decide

private theorem direction_cases : ∀ d d' : Fin 3, d' = d ∨ d' = d + 1 ∨ d' = d + 1 + 1 :=
  by decide

private theorem remainderIndex_injective {n : ℕ} :
    Function.Injective (fun i : InterpolationRemainderIndex n ↦ i.1.2) := by
  intro i j hij
  have hi := i.2.2
  have hj := j.2.2
  have hsum := interpolationCyclicDegree i.1.2 i.1.1
  rw [i.2.1] at hsum
  have hcycle := last_next_eq i.1.1
  change i.1.2 = j.1.2 at hij
  rw [← hij] at hj
  rcases direction_cases i.1.1 j.1.1 with hd | hd | hd
  · exact Subtype.ext (Prod.ext hd.symm hij)
  · rw [hd] at hj
    omega
  · rw [hd, hcycle] at hj
    omega

/-- The tuple of normal form coordinates of the three ideal quotients. -/
noncomputable def interpolationRemainder (t : A) (n : ℕ) :
    S →ₗ[A] (InterpolationRemainderIndex n → A) :=
  LinearMap.pi fun i ↦ (lcoeff A i.1.2).comp (interpolationDeform (-t) i.1.1)

theorem interpolationRemainder_apply (t : A) (n : ℕ) (f : S)
    (i : InterpolationRemainderIndex n) :
    interpolationRemainder t n f i = (interpolationDeform (-t) i.1.1 f).coeff i.1.2 := by
  simp [interpolationRemainder]

/-- On the source homogeneous piece, the joint coordinate map has kernel
equal to the intersection of the three cyclic ideal powers. -/
theorem interpolationRemainder_eq_zero_iff {t : A} {n : ℕ} {f : S}
    (hf : f.IsHomogeneous (4 * n)) :
    interpolationRemainder t n f = 0 ↔ f ∈ interpolationPiece t n := by
  rw [mem_interpolationPiece]
  refine ⟨fun hz ↦ ⟨hf, ?_⟩, fun hf' ↦ ?_⟩
  · intro d
    rw [interpolationIdeal_mem_iff_adapted]
    intro e he
    by_cases hdeg : e.degree = 4 * n
    · exact congrFun hz (⟨(d, e), hdeg, he⟩ : InterpolationRemainderIndex n)
    · by_contra! hnonzero
      apply hdeg
      rw [Finsupp.degree_eq_weight_one]
      exact interpolationDeform_homogeneous (-t) d hf hnonzero
  · ext i
    exact (interpolationIdeal_mem_iff_adapted _ _ _ _).mp (hf'.2 i.1.1) _ i.2.2

private noncomputable def remainderMatrix (t : A) (n : ℕ) :
    Matrix (InterpolationRemainderIndex n) (InterpolationRemainderIndex n) A :=
  Matrix.of fun i j ↦ interpolationRemainder t n (monomial j.1.2 1) i

private theorem remainderMatrix_residue [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) :
    (IsLocalRing.residue A).mapMatrix (remainderMatrix t n) = 1 := by
  classical
  have hres : IsLocalRing.residue A (-t) = 0 := by
    rw [map_neg, (IsLocalRing.residue_eq_zero_iff _).mpr ht, neg_zero]
  ext i j
  change IsLocalRing.residue A (interpolationRemainder t n (monomial j.1.2 1) i) = _
  rw [interpolationRemainder_apply, ← MvPolynomial.coeff_map,
    interpolationDeform_map, hres, interpolationDeform_zero, MvPolynomial.map_monomial,
    map_one, MvPolynomial.coeff_monomial, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · have hne : j.1.2 ≠ i.1.2 := fun hh ↦ h (remainderIndex_injective hh.symm)
    simp [h, hne]

private theorem remainderMatrix_det_unit [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) : IsUnit (remainderMatrix t n).det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [(IsLocalRing.residue A).map_det, remainderMatrix_residue ht n, Matrix.det_one]
  exact one_ne_zero

private noncomputable def remainderMonomialSum (n : ℕ) :
    (InterpolationRemainderIndex n → A) →ₗ[A] S :=
  ∑ i : InterpolationRemainderIndex n, (monomial i.1.2).comp (LinearMap.proj i)

private theorem remainderMonomialSum_apply (n : ℕ) (v : InterpolationRemainderIndex n → A) :
    remainderMonomialSum n v = ∑ i, monomial i.1.2 (v i) := by
  simp [remainderMonomialSum]

private theorem remainderMonomialSum_homogeneous (n : ℕ)
    (v : InterpolationRemainderIndex n → A) :
    (remainderMonomialSum n v).IsHomogeneous (4 * n) := by
  rw [remainderMonomialSum_apply]
  apply (homogeneousSubmodule (Fin 3) A (4 * n)).sum_mem
  exact fun i _ ↦ MvPolynomial.isHomogeneous_monomial (v i) i.2.1

private theorem remainderMonomialSum_map (t : A) (n : ℕ)
    (v : InterpolationRemainderIndex n → A) :
    interpolationRemainder t n (remainderMonomialSum n v) = (remainderMatrix t n).mulVec v := by
  ext i
  rw [remainderMonomialSum_apply, map_sum, Matrix.mulVec, dotProduct]
  simp only [Finset.sum_apply, remainderMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [show monomial j.1.2 (v j) = v j • (monomial j.1.2 (1 : A)) by
    rw [← map_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The matrix inverse on the selected monomials provides a linear section into degree
`4 * n` for the simultaneous quotient map. -/
noncomputable def interpolationRemainderSection (t : A) (n : ℕ) :
    (InterpolationRemainderIndex n → A) →ₗ[A] homogeneousSubmodule (Fin 3) A (4 * n) :=
  ((remainderMonomialSum n).comp (remainderMatrix t n)⁻¹.mulVecLin).codRestrict _
    (fun v ↦ remainderMonomialSum_homogeneous n ((remainderMatrix t n)⁻¹.mulVec v))

/-- The linear section is a right inverse of the simultaneous quotient map. -/
theorem interpolationRemainder_rightInverse [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ) (v : InterpolationRemainderIndex n → A) :
    interpolationRemainder t n (interpolationRemainderSection t n v : S) = v := by
  classical
  change interpolationRemainder t n (remainderMonomialSum n ((remainderMatrix t n)⁻¹.mulVec v)) = v
  rw [remainderMonomialSum_map, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (remainderMatrix_det_unit ht n), Matrix.one_mulVec]

/-- Every simultaneous tuple of remainders lifts to a homogeneous polynomial of degree `4 * n`. -/
theorem interpolationRemainder_lift [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) (n : ℕ)
    (v : InterpolationRemainderIndex n → A) :
    ∃ f : S, f.IsHomogeneous (4 * n) ∧ interpolationRemainder t n f = v :=
  ⟨interpolationRemainderSection t n v, (interpolationRemainderSection t n v).property,
    interpolationRemainder_rightInverse ht n v⟩

/-- The simultaneous lifting assertion of Lemma 1, valid for every precision. -/
theorem interpolationGluing [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) (M : ℕ) : InterpolationGluing t M := by
  intro n f hf hm
  have hcoordinates (i : InterpolationRemainderIndex n) :
      ∃ a : A, t ^ M * a = interpolationRemainder t n f i := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hm i.1.1)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
    have hpow : (algebraMap A S t) ^ M * w = t ^ M • w := by
      rw [Algebra.smul_def, map_pow]
    have hz := (interpolationIdeal_mem_iff_adapted _ _ _ _).mp hu _ i.2.2
    refine ⟨interpolationRemainder t n w i, ?_⟩
    rw [hpow, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      interpolationRemainder_apply t n u i, hz, zero_add]
  choose a ha using hcoordinates
  obtain ⟨w, hw, hr⟩ := interpolationRemainder_lift ht n a
  let g := f - t ^ M • w
  have hg : g.IsHomogeneous (4 * n) :=
    (homogeneousSubmodule (Fin 3) A (4 * n)).sub_mem hf
      ((homogeneousSubmodule (Fin 3) A (4 * n)).smul_mem _ hw)
  refine ⟨g, (interpolationRemainder_eq_zero_iff hg).mp ?_, ?_⟩
  · ext i
    rw [show g = f - t ^ M • w from rfl, map_sub, map_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hr, ha, sub_self]
    rfl
  · rw [interpolationParameterIdeal, Ideal.mem_span_singleton]
    refine ⟨w, ?_⟩
    dsimp only [g]
    rw [sub_sub_cancel, Algebra.smul_def, map_pow]

/-- Membership in the intersection of the reduced cyclic ideal powers is
equivalent to being the reduction of an element of the given homogeneous piece. -/
theorem interpolationIntersection_mod_pow_iff [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) {M n : ℕ} {f : S}
    (hf : f.IsHomogeneous (4 * n)) :
    (∀ d, f ∈ interpolationIdeal t X d ^ n ⊔ interpolationParameterIdeal t M) ↔
      ∃ g ∈ interpolationPiece t n, f - g ∈ interpolationParameterIdeal t M := by
  refine ⟨interpolationGluing ht M n f hf, ?_⟩
  rintro ⟨g, hg, hfg⟩ d
  exact Submodule.mem_sup.mpr
    ⟨g, (mem_interpolationPiece.mp hg).2 d, f - g, hfg, by abel⟩

end FRegularity
