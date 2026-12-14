module

public import FRegularity.Completion.FRegPaperCompletedDomain
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.LocalRing.Quotient

/-!
# Residue fields and colengths at the interpolation vertex

Both the local vertex and its completion have prime residue field. Thus
the length of a module there can be measured over the prime field.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity.PaperFree
open IsLocalRing

variable {R : Type*} [CommRing R]

/-- A formulation independent of choices of coefficient embeddings. -/
def PrimeResidue (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ x : R, ∃ n : ℕ, x - n ∈ maximalIdeal R

theorem PrimeResidue.atMaximal (I : Ideal R) [I.IsMaximal]
    (h : ∀ x : R, ∃ n : ℕ, x - n ∈ I) :
    PrimeResidue (Localization.AtPrime I) := by
  let S := Localization.AtPrime I
  intro y
  obtain ⟨x,hx⟩ := I.algebraMap_residueField_surjective (residue S y)
  obtain ⟨n,hn⟩ := h x
  have h₁ := (IsLocalization.AtPrime.to_map_mem_maximal_iff S I _).mpr hn
  refine ⟨n, (residue_eq_zero_iff _).mp ?_⟩
  have h₂ := (residue_eq_zero_iff _).mpr h₁
  rw [map_sub, map_natCast, map_sub, map_natCast] at h₂
  have hh : residue S (algebraMap R S x) = residue S y := hx
  rw [map_sub, map_natCast, ← hh]
  exact h₂

theorem PrimeResidue.completion [IsLocalRing R] [IsNoetherianRing R]
    (h : PrimeResidue R) : PrimeResidue (LocalCompletion R) := by
  let I := maximalIdeal R
  intro y
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I y)
  obtain ⟨n,hn⟩ := h x
  refine ⟨n,?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map,
    ← AdicCompletion.ker_evalOneₐ_eq_map I I.fg_of_isNoetherianRing, RingHom.mem_ker]
  change AdicCompletion.evalOneₐ I (y - n) = 0
  rw [map_sub, map_natCast, ← hx, ← map_natCast (Ideal.Quotient.mk I), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hn

theorem coefficient_prime_residue (p : ℕ) [Fact p.Prime] :
    PrimeResidue (InterpolationCoefficientRing p) := by
  let I := interpolationCoefficientPrime p
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.prime_X.irreducible
  apply PrimeResidue.atMaximal I
  intro f
  refine ⟨(f.eval 0).val, ?_⟩
  change f - _ ∈ (Ideal.span {Polynomial.X} : Ideal (Polynomial (ZMod p)))
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_sub, Polynomial.eval_natCast, ZMod.natCast_zmod_val, sub_self]

set_option backward.isDefEq.respectTransparency false in
theorem closedVertex_prime_residue (p : ℕ) [Fact p.Prime] :
    PrimeResidue (InterpolationClosedRing p) := by
  let t := interpolationCoefficientParameter p
  apply PrimeResidue.atMaximal (interpolationVertex t)
  intro x
  let g := MvPolynomial.constantCoeff.comp (interpolationAlgebra t).val.toRingHom
  obtain ⟨n,hn⟩ := coefficient_prime_residue p (g x)
  refine ⟨n,?_⟩
  change g (x - n) ∈ maximalIdeal (InterpolationCoefficientRing p)
  rw [map_sub, map_natCast]
  exact hn

theorem completedVertex_prime_residue (p : ℕ) [Fact p.Prime] :
    letI : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
    PrimeResidue (InterpolationVertexCompletion p) := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  exact (closedVertex_prime_residue p).completion

section Length
variable [IsLocalRing R]

theorem PrimeResidue.nat_surjective (h : PrimeResidue R) (x : ResidueField R) :
    ∃ n : ℕ, (n : ResidueField R) = x := by
  obtain ⟨y,rfl⟩ := residue_surjective x
  obtain ⟨n,hn⟩ := h y
  have hy := (residue_eq_zero_iff _).mpr hn
  rw [map_sub, map_natCast, sub_eq_zero] at hy
  exact ⟨n,hy.symm⟩

theorem PrimeResidue.finite_residue (h : PrimeResidue R) {p : ℕ}
    [Fact p.Prime] [ExpChar R p] : Finite (ResidueField R) := by
  let : CharP R p := (expChar_prime_iff R (Fact.out : p.Prime)).mp inferInstance
  let g := (residue R).comp (ZMod.castHom (dvd_refl p) R)
  apply Finite.of_surjective g
  intro x
  obtain ⟨n,hn⟩ := h.nat_surjective x
  exact ⟨n,(map_natCast g n).trans hn⟩

theorem PrimeResidue.length (h : PrimeResidue R)
    (k : Type*) [Field k] [Algebra k R] (M : Type*) [AddCommGroup M]
    [Module R M] [Module k M] [IsScalarTower k R M] :
    Module.length k M = Module.length R M := by
  have : IsLocalHom (algebraMap k R) := ⟨fun x hx => isUnit_iff_ne_zero.mpr
    (fun hz => hx.ne_zero (by rw [hz,map_zero]))⟩
  have hs : Function.Surjective (algebraMap (ResidueField k) (ResidueField R)) := by
    intro x
    obtain ⟨n,hn⟩ := h.nat_surjective x
    exact ⟨n,(map_natCast _ n).trans hn⟩
  rw [IsLocalRing.length_restrictScalars k R M, Module.length_eq_of_surjective hs,
    Module.length_eq_one (ResidueField R) (ResidueField R), mul_one]

theorem PrimeResidue.finite_colength (h : PrimeResidue R) [IsNoetherianRing R]
    {p : ℕ} [Fact p.Prime] [ExpChar R p] {I : Ideal R} (hI : maximalIdeal R ≤ I.radical) :
    Module.length R (R ⧸ I) ≠ ⊤ := by
  have : Finite (ResidueField R) := h.finite_residue (p := p)
  have : Finite (R ⧸ I) := finite_quotient_iff.mpr
    (Ideal.exists_pow_le_of_le_radical_of_fg hI (Ideal.fg_of_isNoetherianRing _))
  let : IsArtinian R (R ⧸ I) := isArtinian_of_finite
  exact Module.length_ne_top

end Length
end FRegularity.PaperFree
