module

public import FRegularity.HilbertKunz.FRegPaperClosedSlice
public import FRegularity.Koszul.FRegPaperIdealDual
public import FRegularity.Koszul.FRegPaperParameterBaseChange

/-!
# Ordinary canonical ideal models from a finite free parameter chart

For a finite free extension of a regular local ring A, the canonical
module is represented by the finite relative dual Hom_A(T,A). We use
this concrete model directly. All injectivity and ordinary transition
statements are proved for this model, with no local-duality hypothesis.
-/

public section

set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperDual
open PaperCompletion IsLocalRing RingTheory.Sequence

universe u

section Ordinary

variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
  {J J' : Ideal T}

/-- Representation by the finite relative dual is invariant under any
T-linear isomorphism of ideals. -/
theorem transport_idealDual (E : J ≃ₗ[T] J') (D : IdealDual A T J) :
    Nonempty (IdealDual A T J') := by
  refine ⟨⟨D.equiv.trans (E.restrictScalars A), ?_⟩⟩
  intro b ψ
  have h : D.equiv (ψ.comp (LinearMap.mulLeft A b)) = b • D.equiv ψ :=
    Subtype.ext (D.mult b ψ)
  change (E (D.equiv (ψ.comp (LinearMap.mulLeft A b))) : T) =
    b * (E (D.equiv ψ) : T)
  rw [h, map_smul]
  rfl

theorem dual_ne_bot {ι : Type*} [Fintype ι] [Nonempty ι]
    [IsDomain A] [IsDomain T] (b : Module.Basis ι A T) (D : IdealDual A T J) : J ≠ ⊥ := by
  obtain ⟨K, hK, ⟨D₀⟩⟩ := exists_idealDual b
  let E := D₀.equiv.symm.trans D.equiv
  intro h
  apply hK
  apply le_bot_iff.mp
  intro x hx
  let u : K := ⟨x, hx⟩
  have hu : (E u : T) = 0 := Ideal.mem_bot.mp (h.le (E u).property)
  have hz : u = 0 := E.injective (by rw [map_zero]; exact Subtype.ext hu)
  exact Ideal.mem_bot.mpr (congrArg Subtype.val hz)

variable [IsLocalRing T]

/-- Every four-element system of parameters has the prescribed coherent
ordinary presentation in some injective module. -/
@[expose] def Ordinary (J : Ideal T) : Prop :=
  ∀ x y z v : T, (parameters x y z v 1).radical = maximalIdeal T →
  ∃ (E : Type u) (_a : AddCommGroup E) (_m : Module T E),
    Module.Injective T E ∧ Nonempty (StagePresentation J (parameters x y z v) (x * y * z * v) E)

/-- Existence of a canonical ideal and the universal presentation
statement for arbitrary realizations of the same relative dual. -/
@[expose] def OrdinaryDuality (A T : Type u) [CommRing A] [CommRing T] [Algebra A T]
    [IsLocalRing T] : Prop :=
  (∃ J : Ideal T, J ≠ ⊥ ∧ Nonempty (IdealDual A T J)) ∧
  (∀ J : Ideal T, Nonempty (IdealDual A T J) → J ≠ ⊥ ∧ Ordinary J)


variable [IsNoetherianRing T] [IsDomain T]

theorem ordinary_of_dual {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : Module.Basis ι A T) {k : Type u} [Field k] (σ : k →+* A)
    (ε : A →+* k) (hε : ∀ x : k, ε (σ x) = x)
    {rs : List A} (h4 : rs.length = 4) (reg : IsWeaklyRegular A rs)
    (hk : Ideal.ofList rs = RingHom.ker ε)
    (hr : ((Ideal.ofList rs).map (algebraMap A T)).radical = maximalIdeal T) :
    OrdinaryDuality A T := by
  let : Module.Free A T := Module.Free.of_basis e
  let : IsDomain A := (FaithfulSMul.algebraMap_injective A T).isDomain _
  refine ⟨exists_idealDual e, ?_⟩
  rintro J ⟨D⟩
  refine ⟨dual_ne_bot e D, ?_⟩
  intro x y z v hp
  let := σ.toAlgebra
  let := ((algebraMap A T).comp σ).toAlgebra
  let : IsScalarTower k A T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let π : A →ₐ[k] k := { ε with commutes' := hε }
  rw [hk] at hr
  exact ⟨ContinuousDual k T, inferInstance, inferInstance,
    injective_continuousDual (k := k) (R := T),
    arbitrary_presentation π D.equiv D.mult e reg hk hr h4 hp⟩

end Ordinary

section Chart

variable {P B : Type u} [CommRing P] [CommRing B] [Algebra P B]
  [IsNoetherianRing P] [IsNoetherianRing B]
  {k : Type u} [Field k] (rs : List P)
  (m : Ideal B) [m.IsMaximal]
  (R : Type u) [CommRing R] [Algebra B R] [IsLocalRing R] [IsNoetherianRing R]
  [IsLocalization.AtPrime R m]

local notation "I" => Ideal.ofList rs
local notation "A" => AdicCompletion I P
local notation "T" => Hat R

/-- The actual map, basis, closed fiber and canonical-ideal statement
after vertex localization and completion. -/
@[expose] def CanonicalChart (b : Module.Basis (Fin 7) P B) : Prop :=
  let f := (algebraMap R T).comp (algebraMap B R)
  ∃ F : A →+* T,
    (∀ a : P, F (algebraMap P A a) = f (algebraMap P B a)) ∧
    (((I).map (algebraMap P A)).map F).radical = maximalIdeal T ∧
    (letI := F.toAlgebra
     (∃ e : Module.Basis (Fin 7) A T, ∀ i, e i = f (b i)) ∧ OrdinaryDuality A T)


theorem canonical_chart (b : Module.Basis (Fin 7) P B)
    (h4 : rs.length = 4) (reg : IsWeaklyRegular P rs)
    (hr : ((I).map (algebraMap P B)).radical = m)
    (η : k →+* P) (π : P ⧸ I ≃+* k)
    (hπ : ∀ a : k, π (Ideal.Quotient.mk I (η a)) = a)
    (hT : IsDomain T) : CanonicalChart rs R b := by
  obtain ⟨F,hF,hmax,he⟩ := completed_basis I m R b hr
  refine ⟨F,hF,hmax,he,?_⟩
  let := F.toAlgebra
  obtain ⟨e,_⟩ := he
  let σ := (algebraMap P A).comp η
  let ε := π.toRingHom.comp (AdicCompletion.evalOneₐ I).toRingHom
  have hε (x : k) : ε (σ x) = x := hπ x
  have hk : Ideal.ofList (rs.map (algebraMap P A)) = RingHom.ker ε := by
    rw [← Ideal.map_ofList, ← AdicCompletion.ker_evalOneₐ_eq_map I (IsNoetherian.noetherian I)]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact (map_eq_zero_iff π π.injective).symm
  have hr' : ((Ideal.ofList (rs.map (algebraMap P A))).map F).radical = maximalIdeal T := by
    rwa [← Ideal.map_ofList]
  exact ordinary_of_dual (rs := rs.map (algebraMap P A)) e σ ε hε
    (by rw [List.length_map, h4]) (reg.of_flat (S := A)) hk hr'

end Chart

end FRegularity.PaperDual
