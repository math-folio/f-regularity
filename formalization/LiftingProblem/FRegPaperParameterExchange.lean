module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# A common last parameter for two partial parameter ideals

The theorem handles possibly nonreduced Noetherian local rings. The
principal ideal theorem bounds the nonmaximal primes above each partial
parameter ideal, and finite prime avoidance supplies a common replacement.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperParameters

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Every nonmaximal prime above a partial parameter ideal with a possible
one-element completion is minimal over that partial ideal. -/
theorem prime_mem_minimalPrimes_of_parameter {K : Ideal R} {x : R}
    (hx : (K ⊔ Ideal.span {x}).radical = maximalIdeal R)
    {P : Ideal R} (hP : P.IsPrime) (hKP : K ≤ P) (hne : P ≠ maximalIdeal R) :
    P ∈ K.minimalPrimes := by
  let := hP
  have hPm : P < maximalIdeal R :=
    (le_maximalIdeal hP.ne_top).lt_of_ne hne
  have hm : maximalIdeal R ∈ (K ⊔ Ideal.span {x}).minimalPrimes := by
    refine ⟨⟨inferInstance, hx ▸ Ideal.le_radical⟩, ?_⟩
    intro Q hQ _
    exact hx ▸ hQ.1.isRadical.radical_le_iff.mpr hQ.2
  have he : Ideal.span (insert x (K : Set R)) = K ⊔ Ideal.span {x} := by
    rw [Ideal.span_insert, Ideal.span_eq, sup_comm]
  have hset : (K : Set R) ⊆ (Ideal.span (insert x (K : Set R))).radical := by
    rw [he]
    exact (le_sup_left : K ≤ K ⊔ Ideal.span {x}).trans Ideal.le_radical
  have h := Ideal.mem_minimalPrimes_span_of_mem_minimalPrimes_span_insert hPm x
    (K : Set R) (he.symm ▸ hm) (K : Set R) hKP hset
  rwa [Ideal.span_eq] at h

/-- A single element completes two partial parameter ideals whenever each
can separately be completed by one element. The common element lies in m. -/
theorem exists_common_parameterIdeal (K L : Ideal R) (x y : R)
    (hx : (K ⊔ Ideal.span {x}).radical = maximalIdeal R)
    (hy : (L ⊔ Ideal.span {y}).radical = maximalIdeal R) :
    ∃ z ∈ maximalIdeal R, (K ⊔ Ideal.span {z}).radical = maximalIdeal R ∧
      (L ⊔ Ideal.span {z}).radical = maximalIdeal R := by
  let m := maximalIdeal R
  let S : Set (Ideal R) := (K.minimalPrimes ∪ L.minimalPrimes) \ {m}
  have hS : S.Finite :=
    (K.finite_minimalPrimes_of_isNoetherianRing.union L.finite_minimalPrimes_of_isNoetherianRing).sdiff
  have hproper (P : Ideal R) (hP : P ∈ S) : P ≠ m := by
    simpa only [S, Set.mem_sdiff, Set.mem_singleton_iff] using hP.2
  have hprime (P : Ideal R) (hP : P ∈ S) : P.IsPrime :=
    hP.1.elim (fun h ↦ h.isPrime) (fun h ↦ h.isPrime)
  have havoid : ¬ (m : Set R) ⊆ ⋃ P ∈ S, (P : Set R) := by
    intro h
    obtain ⟨P, hP, hmP⟩ := (Ideal.subset_union_prime_finite hS m m
      (fun P hP _ _ ↦ hprime P hP)).mp h
    exact hproper P hP (le_antisymm (le_maximalIdeal (hprime P hP).ne_top) hmP)
  obtain ⟨z, hzm, hz⟩ := Set.not_subset.mp havoid
  have hnot (P : Ideal R) (hP : P ∈ S) : z ∉ P :=
    fun hpz ↦ hz (Set.mem_biUnion hP hpz)
  have good (J : Ideal R) (a : R) (ha : (J ⊔ Ideal.span {a}).radical = m)
      (hin : ∀ P ∈ J.minimalPrimes, P ≠ m → P ∈ S) :
      (J ⊔ Ideal.span {z}).radical = m := by
    refine le_antisymm ?_ ?_
    · apply (Ideal.IsPrime.isRadical (show m.IsPrime from inferInstance)).radical_le_iff.mpr
      refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hzm)
      exact (le_sup_left.trans Ideal.le_radical).trans ha.le
    · rw [Ideal.radical_eq_sInf]
      apply le_sInf
      intro Q hQ
      by_cases he : Q = m
      · exact he.ge
      · have hQ' := prime_mem_minimalPrimes_of_parameter ha hQ.2
          (le_sup_left.trans hQ.1) he
        exact False.elim (hnot Q (hin Q hQ' he) (hQ.1 (Ideal.mem_sup_right
          (Ideal.mem_span_singleton_self z))))
  refine ⟨z, hzm, good K x hx ?_, good L y hy ?_⟩
  · exact fun _ hP hn ↦ ⟨Or.inl hP, hn⟩
  · exact fun _ hP hn ↦ ⟨Or.inr hP, hn⟩


omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem ofList_append_singleton (xs : List R) (a : R) :
    Ideal.ofList (xs ++ [a]) = Ideal.ofList xs ⊔ Ideal.span {a} := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    rw [List.cons_append, Ideal.ofList_cons, Ideal.ofList_cons, ih, sup_assoc]

/-- The list form of common replacement in a system of parameters. -/
theorem exists_common_parameter {xs ys : List R} {a b : R}
    (hx : (Ideal.ofList (xs ++ [a])).radical = maximalIdeal R)
    (hy : (Ideal.ofList (ys ++ [b])).radical = maximalIdeal R) :
    ∃ z : R, (Ideal.ofList (xs ++ [z])).radical = maximalIdeal R ∧
      (Ideal.ofList (ys ++ [z])).radical = maximalIdeal R := by
  simp only [ofList_append_singleton] at hx hy ⊢
  obtain ⟨z, _, hzx, hzy⟩ := exists_common_parameterIdeal (Ideal.ofList xs) (Ideal.ofList ys) a b hx hy
  exact ⟨z, hzx, hzy⟩

end FRegularity.PaperParameters

#print axioms FRegularity.PaperParameters.prime_mem_minimalPrimes_of_parameter
#print axioms FRegularity.PaperParameters.exists_common_parameterIdeal
#print axioms FRegularity.PaperParameters.exists_common_parameter
