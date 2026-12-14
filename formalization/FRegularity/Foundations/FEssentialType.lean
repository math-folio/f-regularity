module

public import FRegularity.Interpolation.FInterpolationPolynomialFinal
public import Mathlib.RingTheory.EssentialFiniteness

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

private theorem essential_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hf : f.EssFiniteType) (hg : g.EssFiniteType) :
    (g.comp f).EssFiniteType :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.EssFiniteType R S := hf
  letI : Algebra.EssFiniteType S T := hg
  Algebra.EssFiniteType.comp R S T

set_option backward.isDefEq.respectTransparency false in
@[expose] def HasPrimeFieldPresentation (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] : Prop :=
  ∃ f : ZMod p →+* R, f.EssFiniteType

set_option backward.isDefEq.respectTransparency false in
/-- The local domain is essentially of finite type over its prime field. -/
theorem interpolationClosedRing_essFiniteType (p : ℕ) [Fact p.Prime] :
    HasPrimeFieldPresentation p (InterpolationClosedRing p) :=
  let A := InterpolationCoefficientRing p
  let P := Polynomial (ZMod p)
  let t := interpolationCoefficientParameter p
  let B := interpolationAlgebra t
  let R := InterpolationClosedRing p
  letI : Algebra.FiniteType A B := finiteType_interpolationAlgebra_at_parameter p
  have h₁ : (algebraMap (ZMod p) P).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr inferInstance
  have h₂ : (algebraMap P A).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr
      (Algebra.EssFiniteType.of_isLocalization A (interpolationCoefficientPrime p).primeCompl)
  have h₃ : (algebraMap A B).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr inferInstance
  have h₄ : (algebraMap B R).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr
      (Algebra.EssFiniteType.of_isLocalization R (interpolationVertex t).primeCompl)
  ⟨_,essential_comp (essential_comp (essential_comp h₁ h₂) h₃) h₄⟩

end FRegularity
