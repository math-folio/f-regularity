module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Tactic.Ring

/-!
# A local regularity criterion from transverse equations

No separability hypothesis on the residue fields is imposed.  It suffices
to exhibit independent conormal equations and a relative dimension bound.
-/

public section

set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperCharts
open IsLocalRing

variable {B D : Type*} [CommRing B] [CommRing D] [IsLocalRing D]

section Linear
variable [IsLocalRing B]

/-- A relation in the cotangent space can be checked by a single
ideal membership test before passage to the residue field. -/
lemma cotangent_relation {ι : Type*} [Fintype ι]
    (a : ι → B) (x : ι → maximalIdeal B) :
    (∑ i, residue B (a i) • toCotangentSpace B (x i)) = 0 ↔
    (∑ i, a i * (x i : B)) ∈ maximalIdeal B ^ 2 := by
  simp_rw [← map_smulₛₗ, ← map_sum, toCotangentSpace_apply,
    Ideal.toCotangent_eq_zero]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul]

variable [IsNoetherianRing B] [IsNoetherianRing D]

/-- Independent relations in a local presentation bound the embedding
dimension of its target, even if more relations are present. -/
theorem embedding_codimension (f : B →+* D) (hf : Function.Surjective f)
    {ι : Type*} [Fintype ι] (x : ι → B) (hx : ∀ i, f (x i) = 0)
    (htrans : ∀ a : ι → B, (∑ i, a i * x i) ∈ maximalIdeal B ^ 2 →
      ∀ i, a i ∈ maximalIdeal B) :
    Fintype.card ι + Module.finrank (ResidueField D) (CotangentSpace D) ≤
      Module.finrank (ResidueField B) (CotangentSpace B) := by
  classical
  let := IsLocalHom.of_surjective f hf
  let κ := Fin (Module.finrank (ResidueField D) (CotangentSpace D))
  let b := Module.finBasis (ResidueField D) (CotangentSpace D)
  choose y hy using fun i : κ ↦ (maximalIdeal D).toCotangent_surjective (b i)
  choose z hz using fun i : κ ↦ hf (y i)
  have hm (w : B) (hw : f w ∈ maximalIdeal D) : w ∈ maximalIdeal B :=
    (maximalIdeal_comap f).symm ▸ (show w ∈ (maximalIdeal D).comap f from hw)
  let v : ι ⊕ κ → maximalIdeal B :=
    Sum.elim (fun i ↦ ⟨x i, hm _ (by rw [hx]; exact Ideal.zero_mem _)⟩)
      (fun i ↦ ⟨z i, hm _ ((hz i).symm ▸ (y i).property)⟩)
  have hv : LinearIndependent (ResidueField B) (fun i ↦ toCotangentSpace B (v i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    choose a ha using fun j ↦ residue_surjective (R := B) (c j)
    simp_rw [← ha] at hc
    have ht := (cotangent_relation a v).mp hc
    rw [Fintype.sum_sum_type] at ht
    change (∑ j, a (.inl j) * x j) + (∑ j, a (.inr j) * z j) ∈ maximalIdeal B ^ 2 at ht
    have ht' := Ideal.mem_map_of_mem f ht
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective f hf] at ht'
    simp only [map_add, map_sum, map_mul, hx, hz, mul_zero, Finset.sum_const_zero,
      zero_add] at ht'
    have hs := (cotangent_relation (fun j ↦ f (a (.inr j))) y).mpr ht'
    simp_rw [toCotangentSpace_apply, hy] at hs
    have hne (j : κ) : a (.inr j) ∈ maximalIdeal B := hm _ <|
      (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hs j)
    rw [← ha, residue_eq_zero_iff]
    cases i with
    | inr j => exact hne j
    | inl j =>
      apply htrans (fun k ↦ a (.inl k)) _ j
      refine (Ideal.add_mem_iff_left _ ?_).mp ht
      rw [sq]
      exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_mul (hne k) (v (.inr k)).property
  simpa [κ] using hv.fintype_card_le_finrank

end Linear

/-- A relative dimension bound and at least that many independent equations
give a regular local target, without a presentation theorem for the kernel. -/
theorem regular_of_transverse [IsRegularLocalRing B] [IsNoetherianRing D]
    (f : B →+* D) (hf : Function.Surjective f)
    {ι : Type*} [Fintype ι] (x : ι → B) (hx : ∀ i, f (x i) = 0)
    (htrans : ∀ a : ι → B, (∑ i, a i * x i) ∈ maximalIdeal B ^ 2 →
      ∀ i, a i ∈ maximalIdeal B)
    (hdim : ringKrullDim B ≤ ringKrullDim D + Fintype.card ι) :
    IsRegularLocalRing D := by
  have hc := embedding_codimension f hf x hx htrans
  have hr := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp inferInstance
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  let n := (maximalIdeal D).height.toNat
  have he : ringKrullDim D = (n : WithBot ENat) := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_natCast]
    exact congrArg WithBot.some (ENat.natCast_toNat ((maximalIdeal D).height_lt_top
      (maximalIdeal.isMaximal D).ne_top).ne).symm
  rw [← hr, he, ← Nat.cast_add, Nat.cast_le] at hdim
  rw [he, Nat.cast_le]
  exact le_of_add_le_add_left ((hc.trans hdim).trans_eq (Nat.add_comm _ _))


/-- Relative dimension bound for an ambient polynomial presentation. -/
theorem polynomial_height {R : Type*} [CommRing R] [IsNoetherianRing R]
    {ι : Type*} [Fintype ι] (P : Ideal (MvPolynomial ι R)) [P.IsPrime] :
    P.height ≤ (P.comap MvPolynomial.C).height + Fintype.card ι := by
  let q := P.comap MvPolynomial.C
  let S := MvPolynomial ι (Localization.AtPrime q)
  let M := q.primeCompl.map (MvPolynomial.C (σ := ι))
  let : Algebra (MvPolynomial ι R) S := MvPolynomial.algebraMvPolynomial
  have h : Disjoint (M : Set (MvPolynomial ι R)) (P : Set (MvPolynomial ι R)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ h
    exact ha h
  let : IsLocalization M S := MvPolynomial.isLocalization q.primeCompl (Localization.AtPrime q)
  let P' := P.map (algebraMap _ S)
  have : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S P inferInstance h
  have ht := P'.height_le_ringKrullDim_of_isPrime
  rw [← IsLocalization.height_map_of_disjoint (S := S) M P h]
  apply WithBot.coe_le_coe.mp
  simpa only [S, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    IsLocalization.AtPrime.ringKrullDim_eq_height q, Nat.card_eq_fintype_card,
    WithBot.coe_add, WithBot.coe_natCast] using ht


theorem local_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (Q : Ideal S) [Q.IsPrime] :
    Function.Surjective (Localization.localRingHom (Q.comap f) Q f rfl) := by
  intro z
  let L := Localization.AtPrime (Q.comap f)
  let T := Localization.AtPrime Q
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj Q.primeCompl z
  obtain ⟨b,hb⟩ := hf a
  obtain ⟨t,ht⟩ := hf s
  let t' : (Q.comap f).primeCompl := ⟨t, by
    change f t ∉ Q
    rw [ht]
    exact s.property⟩
  let g := Localization.localRingHom (Q.comap f) Q f rfl
  refine ⟨IsLocalization.mk' L b t', ?_⟩
  apply (IsLocalization.map_units T s).mul_left_inj.mp
  have he := congrArg g (IsLocalization.mk'_spec L b t')
  have hmap (x : R) : g (algebraMap R L x) = algebraMap S T (f x) :=
    Localization.localRingHom_to_map _ _ _ _ _
  simp only [map_mul, hmap, hb, show t'.val = t from rfl, ht] at he
  exact he.trans h.symm

section Presentation
variable {R S ι : Type*} [CommRing R] [CommRing S] [IsRegularRing R]
  [IsNoetherianRing S] [Algebra R S] [Algebra.HasGoingDown R S] [Fintype ι]

/-- Surjective relative presentation: the number of equations tested is
only the number of variables over the normalization, not the total number
of generators over the coefficient field. -/
theorem polynomial_presentation (f : MvPolynomial ι R →ₐ[R] S)
    (hf : Function.Surjective f) (Q : Ideal S) [Q.IsPrime]
    (x : ι → MvPolynomial ι R) (hx : ∀ i, f (x i) = 0)
    (htrans : let P := Q.comap f.toRingHom
              let L := Localization.AtPrime P
              ∀ a : ι → L, (∑ i, a i * algebraMap _ L (x i)) ∈ maximalIdeal L ^ 2 →
                ∀ i, a i ∈ maximalIdeal L) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let P := Q.comap f.toRingHom
  let L := Localization.AtPrime P
  apply regular_of_transverse (Localization.localRingHom P Q f.toRingHom rfl)
    (local_surjective f.toRingHom hf Q) (fun i ↦ algebraMap _ L (x i)) _ htrans
  · have hp : P.comap MvPolynomial.C = Q.under R := by
      ext d
      change f (MvPolynomial.C d) ∈ Q ↔ algebraMap R S d ∈ Q
      rw [← MvPolynomial.algebraMap_eq, f.commutes]
    have up := polynomial_height P
    rw [hp] at up
    have down : (Q.under R).height ≤ Q.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under R) Q]
      exact le_self_add
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,
      IsLocalization.AtPrime.ringKrullDim_eq_height Q]
    have h := up.trans (add_le_add_left down (Fintype.card ι : ENat))
    simpa only [WithBot.coe_add, WithBot.coe_natCast] using
      (WithBot.coe_le_coe.mpr h)
  · intro i
    rw [Localization.localRingHom_to_map]
    change algebraMap S (Localization.AtPrime Q) (f (x i)) = 0
    rw [hx, map_zero]

end Presentation

end FRegularity.PaperCharts
