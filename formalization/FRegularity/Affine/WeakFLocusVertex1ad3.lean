module

public import FRegularity.Affine.WeakFLocusLine1ad3
public import FRegularity.Affine.WeakFLocusAffine1ad3
public import FRegularity.Affine.WeakFLocusTrace1ad3

/-!
# The good closed point over any perfect field

The normalized quotient-valued maps are constructed over the new
coefficient ring. The test for weak F-regularity thus runs over every
ideal of the new stalk.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.WeakLocus

section Perfect

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

theorem finitePerfectFrobenius : (frobenius k p).Finite :=
  RingHom.Finite.of_surjective _ (PerfectRing.bijective_frobenius (R := k) (p := p)).surjective

variable {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [ExpChar A p]
  [Algebra (Polynomial k) A]

/-- For fixed M and ℓ, choose any sufficiently large Frobenius power.
The coefficient projection on the new field is built using its inverse Frobenius. -/
theorem approximations (N : Submonoid (Polynomial k)) [IsLocalization N A]
    (ht : algebraMap (Polynomial k) A Polynomial.X ∈ IsLocalRing.maximalIdeal A)
    (ht0 : algebraMap (Polynomial k) A Polynomial.X ≠ 0)
    (ℓ M : ℕ) (hℓ : 0 < ℓ) :
    let t := algebraMap (Polynomial k) A Polynomial.X
    ∃ E : ℕ, ∀ e ≥ E,
      ∃ ψ : InterpolationVertexRing t →+ InterpolationVertexQuotient t M,
        IsFrobeniusInverseLinear (R := InterpolationVertexRing t)
          (M := InterpolationVertexQuotient t M) p e ψ ∧ ψ (interpolationVertexWitness t ^ ℓ) = 1 :=
  let t := algebraMap (Polynomial k) A Polynomial.X
  have sat : InterpolationSaturation t M :=
    interpolationSaturation (fun _ h ↦ (mul_eq_zero.mp h).resolve_left ht0) M
  let ⟨trace, htrace⟩ := Classical.axiomOfChoice (perfectTrace (A := A) (p := p) N)
  let ⟨E, hE⟩ := exists_interpolation_quotient_projection (Fact.out : p.Prime).one_lt
    ht trace htrace hℓ (interpolationGluing ht M) sat
  ⟨E, fun e he ↦
    let ⟨φ, hφ, hw⟩ := hE e he 0 (Nat.pow_pos (Fact.out : p.Prime).pos)
    interpolationVertex_localize_approximation (φ := φ) (ell := ℓ) hφ
      (by simpa only [pow_zero, one_mul] using hw)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Weak F-regularity at the vertex, with no restriction on cardinality. -/
theorem vertexWeak [IsNoetherianRing A] (N : Submonoid (Polynomial k)) [IsLocalization N A]
    (ht : algebraMap (Polynomial k) A Polynomial.X ∈ IsLocalRing.maximalIdeal A)
    (ht0 : algebraMap (Polynomial k) A Polynomial.X ≠ 0) :
    WeaklyFRegular p (InterpolationVertexRing (algebraMap (Polynomial k) A Polynomial.X)) :=
  let t := algebraMap (Polynomial k) A Polynomial.X
  let B := interpolationAlgebra t
  let R := InterpolationVertexRing t
  letI : Algebra.FiniteType A B := interpolationAlgebra_finiteType ht0 ht
  letI : IsNoetherianRing R := IsLocalization.isNoetherianRing (interpolationVertex t).primeCompl
    R (Algebra.FiniteType.isNoetherianRing A B)
  letI : ExpChar B p := B.val.toRingHom.expChar Subtype.val_injective p
  have hP : (frobenius (Polynomial k) p).Finite :=
    finite_frobenius_of_finiteType (finitePerfectFrobenius (k := k))
  have hA : (frobenius A p).Finite := finite_frobenius_localization N hP
  have hB : (frobenius B p).Finite := finite_frobenius_of_finiteType hA
  have hR : RingHom.Finite (A := R) (B := R) (frobenius R p) :=
    finite_frobenius_localization (interpolationVertex t).primeCompl hB
  let δ : R := interpolationVertexWitness t
  let L := Localization.Away δ
  letI : CommRing L := @OreLocalization.instCommRing R _ (Submonoid.powers δ) _
  have hd : δ ≠ 0 := interpolationVertexWitness_ne_zero t
  letI : ExpChar L p := expChar_of_injective_algebraMap (R := R)
    (IsLocalization.injective (R := R) (M := Submonoid.powers δ) L
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)) p
  letI : IsLocalization.Away (algebraMap B R (interpolationWitness t)) L :=
    inferInstanceAs (IsLocalization.Away δ (Localization.Away δ))
  have hδ : StronglyFRegular p L :=
    stronglyFRegular_localized_interpolationAway (R := R) (L := L) t
      (interpolationVertex t).primeCompl
      (perfectStrong N)
  weaklyFRegular_of_approximations (interpolationVertexParameter_mem_maximalIdeal ht)
    (fun _ _ hz ↦ exists_pow_isTightClosureWitness
      (power_maps (R := R) (S := L) (p := p) hR hd hδ) hz)
    (fun ℓ M hℓ _ n ↦
      let ⟨E, hE⟩ := approximations (p := p) N ht ht0 ℓ M hℓ
      ⟨max n E, le_max_left _ _, hE _ (le_max_right _ _)⟩)

end Perfect

end FRegularity.WeakLocus
