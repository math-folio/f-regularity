module
public import FRegularity.Construction.FRegPaperEdge
public import FRegularity.Localization.FRegPaperQuotient
public import FRegularity.GenericFiber.FRegPaperGenericLocalizations
public import FRegularity.Frobenius.FPolynomialTraceAwayLocalized
public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 40000
namespace FRegularity.PaperEdge
open MvPolynomial
variable {K : Type} [Field K]
local notation "S" => InterpolationPolynomialRing K

theorem fiber_local_power_maps {p : ℕ} [Fact p.Prime] [ExpChar K p] {t : K}
    (ht : t ≠ 0) (hfin : (frobenius K p).Finite) (hS : StronglyFRegular p S)
    {E : Type} [CommRing E] [IsDomain E] [ExpChar E p] [Algebra K E]
    [Algebra (interpolationAlgebra t) E] [IsScalarTower K (interpolationAlgebra t) E]
    (M : Submonoid (interpolationAlgebra t)) [IsLocalization M E]
    (hM : ∀ s ∈ M, (s.val : S).coeff 0 ≠ 0) :
    ∀ d : E, d ≠ 0 → ∃ ell : ℕ, 0 < ell ∧ ∃ e : ℕ, ∃ ψ : E →+ E,
      IsFrobeniusInverseLinear p e ψ ∧ ψ d =
        (algebraMap (interpolationAlgebra t) E (fiberDistinguishedWitness t))^ell := by
  let B := interpolationAlgebra t
  let f := algebraMap B E
  let δ := f (interpolationWitness t)
  have hM0 : M ≤ nonZeroDivisors B := by
    intro s hs
    have hs0 : s ≠ 0 := fun h ↦ hM s hs (by simp [h])
    exact (mem_nonZeroDivisors_iff_ne_zero.mpr hs0)
  have hf : Function.Injective f := IsLocalization.injective E hM0
  let : Algebra.FiniteType K B := TightPlus.affine p (isUnit_iff_ne_zero.mpr ht)
  let : ExpChar B p := B.val.toRingHom.expChar Subtype.val_injective p
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let : IsNoetherianRing E := IsLocalization.isNoetherianRing M E inferInstance
  have hδ : δ ≠ 0 := (map_ne_zero_iff f hf).mpr (interpolationWitness_ne_zero t)
  let G := Localization.Away δ
  let : IsLocalization.Away (algebraMap B E (interpolationWitness t)) G :=
    inferInstanceAs (IsLocalization.Away δ (Localization.Away δ))
  let : ExpChar G p := expChar_of_injective_algebraMap
    (IsLocalization.injective G (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)) p
  have hG : StronglyFRegular p G := stronglyFRegular_localized_interpolationAway
    (R := E) (L := G) t M hS
  have fE : (frobenius E p).Finite :=
    finite_frobenius_localization M (finite_frobenius_of_finiteType hfin)
  have hW : fiberDistinguishedWitness t = interpolationWitness t := by
    apply Subtype.ext
    rfl
  have hfδ : f (fiberDistinguishedWitness t) = δ := congrArg f hW
  intro d hd
  obtain ⟨ell,hell,e,ψ,hψ,he⟩ :=
    power_maps (R := E) («S» := G) (δ := δ) fE hδ hG d hd
  exact ⟨ell,hell,e,ψ,hψ,he.trans (congrArg (fun z : E ↦ z^ell) hfδ).symm⟩

#print axioms fiber_local_power_maps
end FRegularity.PaperEdge
