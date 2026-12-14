module

public import FRegularity.Foundations.FFiniteType
public import Mathlib.RingTheory.FiniteType

/-!
# Frobenius finiteness over a Frobenius-finite base
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

/-- A finite-type algebra over a ring with finite Frobenius has finite Frobenius. -/
theorem finite_frobenius_of_finiteType {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] {p : ℕ} [ExpChar A p] [ExpChar B p]
    [Algebra A B] [Algebra.FiniteType A B] (hA : (frobenius A p).Finite) :
    (frobenius B p).Finite := by
  let f := algebraMap A B
  have hf : f.FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have hcomp : (f.comp (frobenius A p)).FiniteType := hf.comp hA.to_finiteType
  rw [f.frobenius_comm p] at hcomp
  exact frobenius_isIntegral.to_finite (RingHom.FiniteType.of_comp_finiteType hcomp)

/-- A localization of the one-variable prime-field polynomial ring has finite
Frobenius. -/
theorem finite_frobenius_of_polynomialLocalization {p : ℕ} [Fact p.Prime]
    {A : Type u} [CommRing A] [ExpChar A p] [Algebra (Polynomial (ZMod p)) A]
    (M : Submonoid (Polynomial (ZMod p))) [IsLocalization M A] :
    (frobenius A p).Finite := by
  let T := Localization M
  let e := IsLocalization.algEquiv M T A
  let : ExpChar T p := e.toRingHom.expChar e.injective p
  exact finite_frobenius_of_surjective e.toRingHom e.surjective
    (finite_frobenius_localization M (finite_frobenius_of_finiteType_zmod (R := Polynomial (ZMod p))))

end FRegularity
