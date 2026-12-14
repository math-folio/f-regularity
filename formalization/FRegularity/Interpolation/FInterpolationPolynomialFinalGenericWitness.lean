module

public import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericField
public import FRegularity.GenericFiber.FGenericFiberWitness

/-! Transport of the generic-fiber Frobenius membership to the vertex. -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v w

open MvPolynomial

variable {A : Type u} {K : Type v} [CommRing A] [CommRing K]

theorem interpolationBaseChange_small (φ : A →+* K) (t : A) (d : Fin 3) :
    interpolationBaseChange φ t (fiberSmallGenerator t d) = fiberSmallGenerator (φ t) d := by
  apply Subtype.ext
  change MvPolynomial.map φ (fiberSmallPolynomial d) = fiberSmallPolynomial d
  simp [fiberSmallPolynomial, interpolationDelta, map_prod]

theorem interpolationBaseChange_large (φ : A →+* K) (t : A) (d : Fin 3) :
    interpolationBaseChange φ t (fiberLargeGenerator t d) = fiberLargeGenerator (φ t) d := by
  apply Subtype.ext
  change MvPolynomial.map φ (fiberLargePolynomial t d) = fiberLargePolynomial (φ t) d
  simp [fiberLargePolynomial]

theorem interpolationBaseChange_ideal (φ : A →+* K) (t : A) :
    (fiberIdeal t).map (interpolationBaseChange φ t) = fiberIdeal (φ t) := by
  have hsmall : Set.range ((interpolationBaseChange φ t) ∘ fiberSmallGenerator t) =
      Set.range (fiberSmallGenerator (φ t)) := by
    congr 1
    funext d
    exact interpolationBaseChange_small φ t d
  simp only [fiberIdeal, Ideal.map_span, Set.image_union, ← Set.range_comp, hsmall, Set.image_pair,
    fiberDifferenceOne, fiberDifferenceTwo, map_sub, interpolationBaseChange_large]

theorem interpolationBaseChange_witness (φ : A →+* K) (t : A) :
    interpolationBaseChange φ t (interpolationWitness t) = fiberDistinguishedWitness (φ t) := by
  apply Subtype.ext
  change MvPolynomial.map φ (interpolationDelta ^ 4) = interpolationDelta ^ 4
  simp [interpolationDelta, map_prod]

section Vertex

variable [IsLocalRing A] [Algebra A K] {t : A} [IsLocalization.Away t K]
variable {T : Type w} [CommRing T] [Algebra (InterpolationVertexRing t) T]
  [IsLocalization.Away (interpolationVertexParameter t) T]

/-- The generic fiber maps into the localization of the vertex ring away from
the coefficient parameter. -/
@[expose] noncomputable def interpolationGenericFiberToVertexAway
    (hφ : Function.Injective (algebraMap A K)) :
    interpolationAlgebra (algebraMap A K t) →+* T := by
  let B := interpolationAlgebra t
  let F := interpolationBaseChange (algebraMap A K) t
  letI := F.toAlgebra
  letI := interpolationAlgebra_isLocalization (K := K) (t := t) hφ
  let R := InterpolationVertexRing t
  let g := (algebraMap R T).comp (algebraMap B R)
  exact IsLocalization.Away.lift (g := g) (algebraMap A B t)
    (IsLocalization.Away.algebraMap_isUnit (interpolationVertexParameter t))

theorem interpolationGenericFiberToVertexAway_apply (hφ : Function.Injective (algebraMap A K))
    (b : interpolationAlgebra t) :
    interpolationGenericFiberToVertexAway (T := T) hφ
      (interpolationBaseChange (algebraMap A K) t b) =
      algebraMap (InterpolationVertexRing t) T (algebraMap (interpolationAlgebra t) _ b) := by
  let : Algebra (interpolationAlgebra t) (interpolationAlgebra (algebraMap A K t)) :=
    (interpolationBaseChange (algebraMap A K) t).toAlgebra
  let : IsLocalization.Away (algebraMap A (interpolationAlgebra t) t)
      (interpolationAlgebra (algebraMap A K t)) :=
    interpolationAlgebra_isLocalization (K := K) (t := t) hφ
  unfold interpolationGenericFiberToVertexAway
  apply IsLocalization.Away.lift_eq

/-- The ideal of the counterexample in the vertex local ring. -/
@[expose] noncomputable def interpolationVertexFiberIdeal (t : A) : Ideal (InterpolationVertexRing t) :=
  (fiberIdeal t).map (algebraMap (interpolationAlgebra t) (InterpolationVertexRing t))

/-- The image of the generator (X) in the vertex local ring. -/
@[expose] noncomputable def interpolationVertexLargeGenerator (t : A) : InterpolationVertexRing t :=
  algebraMap (interpolationAlgebra t) (InterpolationVertexRing t) (fiberLargeGenerator t 0)

set_option backward.isDefEq.respectTransparency false in
/-- A witness containment in the coefficient-field algebra gives the same
containment on the principal open subset of the vertex local ring. -/
theorem interpolationVertexAway_frobenius_mem {p : ℕ} [ExpChar K p] [ExpChar T p]
    (hφ : Function.Injective (algebraMap A K)) (e : ℕ)
    (hmem : fiberDistinguishedWitness (algebraMap A K t) *
      fiberLargeGenerator (algebraMap A K t) 0 ^ (2 * p ^ e) ∈
        frobeniusPower p e (fiberIdeal (algebraMap A K t))) :
    algebraMap (InterpolationVertexRing t) T (interpolationVertexWitness t) *
      (algebraMap (InterpolationVertexRing t) T (interpolationVertexLargeGenerator t ^ 2)) ^ (p ^ e) ∈
        frobeniusPower p e ((interpolationVertexFiberIdeal t).map (algebraMap (InterpolationVertexRing t) T)) := by
  let F := interpolationBaseChange (algebraMap A K) t
  let L := interpolationGenericFiberToVertexAway (t := t) (T := T) hφ
  let I := fiberIdeal (algebraMap A K t)
  have hI : I.map L = (interpolationVertexFiberIdeal t).map (algebraMap (InterpolationVertexRing t) T) := by
    rw [show I = (fiberIdeal t).map F from (interpolationBaseChange_ideal _ _).symm,
      Ideal.map_map, interpolationVertexFiberIdeal, Ideal.map_map]
    congr 1
    ext b
    exact interpolationGenericFiberToVertexAway_apply (t := t) hφ b
  have hP : (frobeniusPower p e I).map L = frobeniusPower p e (I.map L) := by
    unfold frobeniusPower
    rw [Ideal.map_map, Ideal.map_map, RingHom.iterateFrobenius_comm]
  have hm := Ideal.mem_map_of_mem L hmem
  change L (fiberDistinguishedWitness (algebraMap A K t) *
      fiberLargeGenerator (algebraMap A K t) 0 ^ (2 * p ^ e)) ∈
    (frobeniusPower p e I).map L at hm
  rw [hP, hI, ← interpolationBaseChange_witness (algebraMap A K) t,
    ← interpolationBaseChange_large (algebraMap A K) t 0, map_mul, map_pow] at hm
  simpa only [← pow_mul, map_pow, interpolationVertexWitness, interpolationVertexLargeGenerator, L,
    interpolationGenericFiberToVertexAway_apply] using hm

set_option maxHeartbeats 500000 in
/-- Clear a power of the parameter in a witness membership on the generic fiber. -/
theorem interpolationVertex_pow_mul_mem_of_fiber {p : ℕ} [IsDomain A]
    [ExpChar A p] [ExpChar K p] [ExpChar T p] (hφ : Function.Injective (algebraMap A K))
    (e : ℕ) (hmem : fiberDistinguishedWitness (algebraMap A K t) *
      fiberLargeGenerator (algebraMap A K t) 0 ^ (2 * p ^ e) ∈
        frobeniusPower p e (fiberIdeal (algebraMap A K t))) :
    ∃ n : ℕ, interpolationVertexParameter t ^ n * interpolationVertexWitness t *
      (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) ∈
        frobeniusPower p e (interpolationVertexFiberIdeal t) := by
  have hm := interpolationVertexAway_frobenius_mem (A := A) (t := t) (K := K) (T := T) (p := p)
    hφ e hmem
  have h := algebraMap_mul_pow_mem_frobeniusPower_iff (R := InterpolationVertexRing t)
    (S := T) (p := p) (t := interpolationVertexParameter t) (I := interpolationVertexFiberIdeal t)
    (δ := interpolationVertexWitness t) (x := interpolationVertexLargeGenerator t ^ 2) (e := e)
  exact h.mp hm

end Vertex

end FRegularity
