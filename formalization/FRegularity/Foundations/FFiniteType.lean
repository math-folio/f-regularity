module

public import FRegularity.Frobenius.FPolynomialTraceLocalization
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.RingHom.Finite

/-!
# Frobenius finiteness for algebras over the prime field

Frobenius is an integral endomorphism. Over the prime field its composition
with the structural map is the structural map itself.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] {p : ℕ} [ExpChar R p]

/-- Frobenius is integral since the `p`-th power of each element comes from
the coefficient ring with the Frobenius algebra structure. -/
theorem frobenius_isIntegral : (frobenius R p).IsIntegral := by
  let := (frobenius R p).toAlgebra
  intro x
  have hp : 0 < p := by simpa only [pow_one] using expChar_pow_pos R p 1
  apply IsIntegral.of_pow hp
  change IsIntegral R (algebraMap R R x)
  exact isIntegral_algebraMap

/-- A finite-type algebra over the prime field has finite Frobenius. -/
theorem finite_frobenius_of_finiteType_zmod [Fact p.Prime] [Algebra (ZMod p) R]
    [Algebra.FiniteType (ZMod p) R] : (frobenius R p).Finite := by
  have hcomp : (frobenius R p).comp (algebraMap (ZMod p) R) = algebraMap (ZMod p) R := by
    ext x
    change algebraMap (ZMod p) R x ^ p = algebraMap (ZMod p) R x
    exact ((map_pow (algebraMap (ZMod p) R) x p).symm.trans
      (congrArg (algebraMap (ZMod p) R) (ZMod.pow_card x)))
  exact frobenius_isIntegral.to_finite
    (RingHom.FiniteType.of_comp_finiteType (hcomp.symm ▸ RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType (ZMod p) R)))

/-- In particular, Frobenius is finite on a finite-variable polynomial ring
over the prime field. -/
theorem finite_frobenius_mvPolynomial_zmod {σ : Type u} [Finite σ] [Fact p.Prime] :
    (frobenius (MvPolynomial σ (ZMod p)) p).Finite :=
  finite_frobenius_of_finiteType_zmod

/-- Frobenius finiteness descends through any surjective ring map of equal
exponential characteristic. -/
theorem finite_frobenius_of_surjective [ExpChar S p] (f : R →+* S)
    (hf : Function.Surjective f) (hR : (frobenius R p).Finite) : (frobenius S p).Finite := by
  apply RingHom.Finite.of_comp_finite (f := f)
  rw [← f.frobenius_comm p]
  exact (RingHom.Finite.of_surjective f hf).comp hR

section Localization

variable {A : Type u} [CommRing A] [Algebra R A] (M : Submonoid R) [IsLocalization M A]

/-- Inverting the images under iterated Frobenius inverts the same elements
as inverting the original submonoid. -/
theorem isLocalization_map_iterateFrobenius (e : ℕ) :
    IsLocalization (M.map (iterateFrobenius R p e)) A := by
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    exact IsLocalization.map_units A (⟨x ^ (p ^ e), M.pow_mem hx _⟩ : M)
  · intro z
    obtain ⟨⟨x, s⟩, hs⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p) e z
    refine ⟨(x, ⟨(s : R) ^ (p ^ e), s, s.2, rfl⟩), ?_⟩
    exact (IsLocalization.eq_mk'_iff_mul_eq (M := M)).mp hs.symm
  · intro x y h
    obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := M) h
    refine ⟨⟨(s : R) ^ (p ^ e), s, s.2, rfl⟩, ?_⟩
    change (s : R) ^ (p ^ e) * x = (s : R) ^ (p ^ e) * y
    simpa only [← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_of_lt (expChar_pow_pos R p e))] using
        congrArg (fun z : R => (s : R) ^ (p ^ e - 1) * z) hs

/-- Finiteness of an iterated Frobenius descends to a localization. -/
theorem finite_iterateFrobenius_localization (N : Submonoid R) [IsLocalization N A]
    [ExpChar A p] (e : ℕ)
    (hR : (iterateFrobenius R p e).Finite) : (iterateFrobenius A p e).Finite := by
  let := isLocalization_map_iterateFrobenius (A := A) (p := p) N e
  have hmap : IsLocalization.map A (iterateFrobenius R p e) (Submonoid.le_comap_map N) =
      iterateFrobenius A p e := by
    apply IsLocalization.ringHom_ext N
    rw [IsLocalization.map_comp, (algebraMap R A).iterateFrobenius_comm p e]
  rw [← hmap]
  exact RingHom.finite_localizationPreserves (iterateFrobenius R p e) N A A hR

/-- Finite Frobenius is preserved by localization. -/
theorem finite_frobenius_localization (N : Submonoid R) [IsLocalization N A]
    [ExpChar A p] (hR : (frobenius R p).Finite) :
    (frobenius A p).Finite := by
  rw [← iterateFrobenius_one A p]
  exact finite_iterateFrobenius_localization N 1 (iterateFrobenius_one R p ▸ hR)

end Localization

end FRegularity
