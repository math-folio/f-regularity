module

public import FRegularity.Interpolation.FInterpolationPolynomialFinal
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Frobenius finiteness after completion

We give a presentation-independent proof of the F-finiteness assertion
of Lemma `complete`, using the already established F-finiteness of the
interpolation vertex. No assertion of commutation of tight closure with
completion is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FRegularity
open IsLocalRing AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem finite_product_precomplete (I : Ideal R) [IsPrecomplete I R] (d : ℕ) :
    IsPrecomplete I (Fin d → R) := by
  apply isPrecomplete_iff.mpr
  intro f hf
  have hex (i : Fin d) : ∃ y : R, ∀ n : ℕ,
      f n i ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] := by
    apply IsPrecomplete.prec (I := I) (M := R) inferInstance (f := fun k => f k i)
    intro m n hmn
    have h := (hf hmn).map (LinearMap.proj i : (Fin d → R) →ₗ[R] R)
    rw [Submodule.map_smul''] at h
    exact h.mono (Submodule.smul_mono le_rfl le_top)
  choose y hy using hex
  refine ⟨y, fun n => SModEq.sub_mem.mpr ?_⟩
  rw [← (Pi.basisFun R (Fin d)).sum_repr (f n - y)]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem_smul _ (Submodule.mem_top : _ ∈ (⊤ : Submodule R (Fin d → R)))
  have h := SModEq.sub_mem.mp (hy i n)
  simpa only [Pi.basisFun_repr, Pi.sub_apply, smul_eq_mul, Ideal.mul_top] using h

/-- Lifting a finite generating family modulo an ideal of definition. -/
theorem finite_of_finite_reduction (I : Ideal R) [IsPrecomplete I R] (φ : R →+* S)
    [hS : IsHausdorff (I.map φ) S]
    (h : ((Ideal.Quotient.mk (I.map φ)).comp φ).Finite) : φ.Finite := by
  let := φ.toAlgebra
  let J := I.map (algebraMap R S)
  let : Module.Finite R (S ⧸ J) := h
  obtain ⟨d, f, hf⟩ := Module.Finite.exists_fin' R (S ⧸ J)
  let b := Pi.basisFun R (Fin d)
  choose a ha using fun i => (Ideal.Quotient.mk_surjective (I := J)) (f (b i))
  let g : (Fin d → R) →ₗ[R] S := b.constr R a
  have heq : (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ g = f := by
    apply b.ext
    intro i
    change Ideal.Quotient.mk J ((b.constr R a) (b i)) = _
    rw [Module.Basis.constr_basis]
    exact ha i
  let := finite_product_precomplete I d
  let : IsHausdorff I S := IsHausdorff.map_algebraMap_iff.mp hS
  apply Module.Finite.of_surjective g
  apply surjective_of_mkQ_comp_surjective (I := I)
  intro y
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨v,hv⟩ := hf (Ideal.Quotient.mk J s)
  refine ⟨v, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  rw [← heq] at hv
  exact Ideal.Quotient.eq.mp hv

/-- The image of the original ring is surjective modulo any ideal containing a
power of the ideal of definition in the completion. -/
theorem completion_surjective_mod (I : Ideal R) (hI : I.FG)
    (J : Ideal (AdicCompletion I R)) {n : ℕ}
    (hn : (I.map (algebraMap R (AdicCompletion I R))) ^ n ≤ J) :
    Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R (AdicCompletion I R))) := by
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ (y.1 n)
  refine ⟨z, Ideal.Quotient.eq.mpr (hn ?_)⟩
  rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
    AdicCompletion.algebraMap_apply, pow_smul_top_eq_ker_eval hI]
  simpa [eval, sub_eq_zero] using hz

/-- F-finiteness passes to completion at any finitely generated ideal. -/
theorem finite_frobenius_adicCompletion {p : ℕ} [Fact p.Prime] [ExpChar R p]
    (I : Ideal R) (hI : I.FG) [ExpChar (AdicCompletion I R) p]
    (hf : (frobenius R p).Finite) :
    (frobenius (AdicCompletion I R) p).Finite := by
  let T := AdicCompletion I R
  let ι := algebraMap R T
  let J := I.map ι
  let φ := frobenius T p
  let K := J.map φ
  have hJK : J ≤ K.radical := by
    intro x hx
    exact ⟨p, Ideal.mem_map_of_mem φ hx⟩
  have hKJ : K ≤ J := Ideal.map_le_iff_le_comap.mpr fun x hx =>
    J.pow_mem_of_mem hx p (Fact.out : p.Prime).pos
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJK (hI.map ι)
  have : IsAdicComplete J T := AdicCompletion.isAdicComplete_self I hI
  have : IsHausdorff K T := by
    refine ⟨fun x h => IsHausdorff.haus (I := J) inferInstance x fun m => ?_⟩
    exact (h m).mono (Submodule.smul_mono (Ideal.pow_right_mono hKJ m) le_rfl)
  apply finite_of_finite_reduction J φ
  apply RingHom.Finite.of_comp_finite (f := ι)
  have heq : ((Ideal.Quotient.mk K).comp φ).comp ι =
      ((Ideal.Quotient.mk K).comp ι).comp (frobenius R p) := by
    ext x
    simp only [RingHom.comp_apply, φ, frobenius_def, map_pow]
  rw [heq]
  exact (RingHom.Finite.of_surjective _ (completion_surjective_mod I hI K hn)).comp hf

/-- Local Noetherian completion is faithfully flat. -/
theorem faithfullyFlat_local_completion [IsLocalRing R] [IsNoetherianRing R] :
    Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
  Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- Completion in the maximal ideal, with the base ring explicit. -/
abbrev LocalCompletion (A : Type*) [CommRing A] [IsLocalRing A] :=
  AdicCompletion (maximalIdeal A) A


theorem expChar_LocalCompletion (p : ℕ) [ExpChar R p] [IsLocalRing R] [IsNoetherianRing R] :
    ExpChar (LocalCompletion R) p := by
  have : Module.FaithfullyFlat R (LocalCompletion R) := faithfullyFlat_local_completion
  exact expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R (LocalCompletion R)) p

theorem finite_frobenius_LocalCompletion (p : ℕ) [Fact p.Prime] [ExpChar R p]
    [IsLocalRing R] [IsNoetherianRing R] [ExpChar (LocalCompletion R) p]
    (hf : (frobenius R p).Finite) : (frobenius (LocalCompletion R) p).Finite :=
  finite_frobenius_adicCompletion (maximalIdeal R) (Ideal.fg_of_isNoetherianRing _) hf

/-- The actual completed interpolation ring from Lemma `complete`. -/
abbrev InterpolationVertexCompletion (p : ℕ) [Fact p.Prime] :=
  LocalCompletion (InterpolationClosedRing p)

set_option backward.isDefEq.respectTransparency false in
theorem faithfullyFlat_interpolationVertexCompletion (p : ℕ) [Fact p.Prime] :
    Module.FaithfullyFlat (InterpolationClosedRing p) (InterpolationVertexCompletion p) := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  exact faithfullyFlat_local_completion (R := InterpolationClosedRing p)

set_option backward.isDefEq.respectTransparency false in
scoped instance interpolationVertexCompletion_expChar (p : ℕ) [Fact p.Prime] :
    ExpChar (InterpolationVertexCompletion p) p := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  exact expChar_LocalCompletion (R := InterpolationClosedRing p) p

set_option backward.isDefEq.respectTransparency false in
/-- Concrete F-finiteness, without a power-series presentation as a hypothesis. -/
theorem finite_frobenius_interpolationVertexCompletion (p : ℕ) [Fact p.Prime] :
    (frobenius (InterpolationVertexCompletion p) p).Finite := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  exact finite_frobenius_LocalCompletion (R := InterpolationClosedRing p) p
    (finite_frobenius_interpolationVertexRing p)

end FRegularity
