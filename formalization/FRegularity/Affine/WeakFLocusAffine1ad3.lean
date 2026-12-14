module

public import FRegularity.Affine.TightPlusAffine
public import FRegularity.Construction.FSixGenerators
public import FRegularity.Affine.WeakFLocusBase1ad3
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
import Mathlib.RingTheory.Localization.Submodule

/-!
# Finite generation over the parameter line

Section 1, Lemma 2 of the seventh manuscript gives finite generation at `(t)`.
On `D(t)` the parameter is a unit and the first three graded pieces suffice.
For any element the two denominators obtained from these localizations are
coprime, so their Bézout identity gives a global expression.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.WeakLocus

/-- One finite set generates after clearing denominators in `M`. -/
private def GeneratesAfter (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) : Prop :=
  ∃ s : Finset B, ∀ b : B, ∃ m : M, m.val • b ∈ Algebra.adjoin A (s : Set B)

/-- Clear first the coefficients and then the generators of each polynomial
expression. The same finite set of numerators works for every element. -/
private theorem denominators {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) (K C : Type) [CommRing K] [CommRing C]
    [Algebra A K] [Algebra A C] [Algebra B C] [Algebra K C]
    [IsScalarTower A K C] [IsScalarTower A B C]
    [IsLocalization M K] [IsLocalization (M.map (algebraMap A B)) C]
    (hft : Algebra.FiniteType K C) : GeneratesAfter A B M :=
  open Classical in
  let ⟨s, hs⟩ := hft.out
  ⟨IsLocalization.finsetIntegerMultiple (M.map (algebraMap A B)) s, fun b ↦
    have hb : algebraMap B C b ∈ Algebra.adjoin K (s : Set C) :=
      hs.symm ▸ (show algebraMap B C b ∈ (⊤ : Subalgebra K C) from trivial)
    let ⟨m, hm⟩ := multiple_mem_adjoin_of_mem_localization_adjoin M K _ _ hb
    have hm' : algebraMap B C (m.val • b) ∈ Algebra.adjoin A (s : Set C) :=
      (map_smul (IsScalarTower.toAlgHom A B C) m.val b).symm ▸ hm
    let ⟨n, hn⟩ := IsLocalization.lift_mem_adjoin_finsetIntegerMultiple M _ s hm'
    ⟨n * m, (mul_smul n.val m.val b).symm ▸ hn⟩⟩

/-- The two denominators may depend on the element being expressed. -/
private theorem patch {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (M N : Submonoid A) (hc : ∀ m : M, ∀ n : N, IsCoprime m.val n.val)
    (hM : GeneratesAfter A B M) (hN : GeneratesAfter A B N) :
    Algebra.FiniteType A B :=
  open Classical in
  let ⟨s, hs⟩ := hM
  let ⟨t, ht⟩ := hN
  let D := Algebra.adjoin A ((s ∪ t : Finset B) : Set B)
  have left : Algebra.adjoin A (s : Set B) ≤ D :=
    Algebra.adjoin_mono fun _ hx ↦ Finset.mem_union_left _ hx
  have right : Algebra.adjoin A (t : Set B) ≤ D :=
    Algebra.adjoin_mono fun _ hx ↦ Finset.mem_union_right _ hx
  ⟨⟨s ∪ t, eq_top_iff.mpr fun b _ ↦
    let ⟨m, hm⟩ := hs b
    let ⟨n, hn⟩ := ht b
    let ⟨u, v, he⟩ := hc m n
    have heq : u • (m.val • b) + v • (n.val • b) = b := by
      rw [← mul_smul, ← mul_smul, ← add_smul, he, one_smul]
    heq ▸ D.add_mem (D.smul_mem (left hm) u) (D.smul_mem (right hn) v)⟩⟩

private theorem localGenerators {A K : Type} [CommRing A] [CommRing K] [Algebra A K]
    (M : Submonoid A) [IsLocalization M K] (t : A)
    (hinj : Function.Injective (algebraMap A K))
    (hft : Algebra.FiniteType K (interpolationAlgebra (algebraMap A K t))) :
    GeneratesAfter A (interpolationAlgebra t) M :=
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (algebraMap A K t)
  letI : Algebra B C := (interpolationBaseChange (algebraMap A K) t).toAlgebra
  letI : Algebra A C := Algebra.compHom C (algebraMap A K)
  letI : IsScalarTower A K C := IsScalarTower.of_compHom A K C
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a ↦
    (interpolationBaseChange_algebraMap _ _ a).symm
  letI : IsLocalization (M.map (algebraMap A B)) C := baseLocalization M t hinj
  denominators M K C hft

/-- Finite generation over the full parameter line, over any field of positive
characteristic. We patch the two localizations element by element. -/
theorem globalFiniteType (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Algebra.FiniteType (Polynomial k) (interpolationAlgebra (Polynomial.X : Polynomial k)) :=
  let A := Polynomial k
  let t : A := Polynomial.X
  let P : Ideal A := Ideal.span {t}
  have ht : t ≠ 0 := Polynomial.X_ne_zero
  letI : P.IsPrime := (Ideal.span_singleton_prime ht).mpr Polynomial.prime_X
  let K := Localization.Away t
  let L := Localization.AtPrime P
  have hi := IsLocalization.injective K (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hj := IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors P)
  letI : IsDomain K := IsLocalization.Away.isDomain K ht
  letI : IsNoetherianRing K := IsLocalization.isNoetherianRing (Submonoid.powers t) K inferInstance
  letI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  letI : ExpChar K p := expChar_of_injective_algebraMap hi p
  have hm : algebraMap A L t ∈ IsLocalRing.maximalIdeal L :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L P t).mpr
      (Ideal.subset_span (Set.mem_singleton t))
  patch (Submonoid.powers t) P.primeCompl
    (fun m n ↦
      have h : IsCoprime t n.val :=
        Polynomial.irreducible_X.coprime_iff_not_dvd.mpr
          (fun hd ↦ n.property (Ideal.mem_span_singleton.mpr hd))
      let ⟨i, heq⟩ := m.property
      heq ▸ h.pow_left (m := i))
    (localGenerators (Submonoid.powers t) t hi
      (TightPlus.affine p (IsLocalization.Away.algebraMap_isUnit t)))
    (localGenerators P.primeCompl t hj
      (interpolationAlgebra_finiteType ((map_ne_zero_iff _ hj).mpr ht) hm))

end FRegularity.WeakLocus
