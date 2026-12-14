module

public import FRegularity.Koszul.FRegPaperSlices
public import FRegularity.Koszul.FRegPaperParameterExchange
import all FRegularity.Completion.FRegPaperCompletion
public import Mathlib.RingTheory.Regular.RegularSequence

/-! Regularity and ordinary duality at all parameter powers. -/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperDual

open PaperCompletion IsLocalRing RingTheory.Sequence

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type u} [AddCommGroup E] [Module R E] [Module.Injective R E] {J : Ideal R}

/-- Weak regularity on the ideal and duality of a single stage. -/
structure Good (J : Ideal R) (E : Type u) [AddCommGroup E] [Module R E] (xs : List R) : Prop where
  reg : IsWeaklyRegular J xs
  rad : (Ideal.ofList xs).radical = maximalIdeal R
  slice : Nonempty (Slice J (Ideal.ofList xs) E)

variable {xs ys : List R} {a b : R}

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem regular_append_singleton :
    IsWeaklyRegular J (xs ++ [a]) ↔
      IsWeaklyRegular J xs ∧ LastRegular J (Ideal.ofList xs) a := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  apply and_congr_right
  intro _
  simp only [Submodule.mem_smul_top_iff, Ideal.smul_eq_mul]
  exact Subtype.forall

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem append_singleton_ideal (xs : List R) (a : R) :
    Ideal.ofList (xs ++ [a]) = Ideal.ofList xs ⊔ Ideal.span {a} := by
  rw [Ideal.ofList_append, Ideal.ofList_singleton]

omit [IsNoetherianRing R] [Module.Injective R E] in
theorem Good.mem (D : Good J E xs) (a : R) (ha : a ∈ xs) : a ∈ maximalIdeal R :=
  D.rad.le (Ideal.le_radical (Ideal.subset_span ha))

omit [Module.Injective R E] in
theorem Good.perm (D : Good J E xs) (p : List.Perm xs ys) : Good J E ys := by
  have h : Ideal.ofList xs = Ideal.ofList ys :=
    congrArg Ideal.span (Set.ext fun _ => p.mem_iff)
  exact ⟨isWeaklyRegular_of_perm_of_subset_maximalIdeal D.reg p D.mem,
    h ▸ D.rad, h ▸ D.slice⟩

omit [IsNoetherianRing R] in
theorem Good.exchange (D : Good J E (xs ++ [a]))
    (h : (Ideal.ofList (xs ++ [b])).radical = maximalIdeal R) :
    Good J E (xs ++ [b]) := by
  obtain ⟨hr, ha⟩ := regular_append_singleton.mp D.reg
  have hm := D.mem a (by simp)
  have h' : a ∈ (Ideal.ofList (xs ++ [b])).radical := h.ge hm
  have hd := D.slice
  rw [append_singleton_ideal] at hd h'
  obtain ⟨hb, hs⟩ := hd.some.exchange ha h'
  refine ⟨regular_append_singleton.mpr ⟨hr, hb⟩, h, ?_⟩
  rwa [append_singleton_ideal]

omit [IsNoetherianRing R] in
theorem Good.raiseLast (D : Good J E (xs ++ [a])) (n : ℕ) :
    Good J E (xs ++ [a ^ (n + 1)]) := by
  apply D.exchange
  rw [append_singleton_ideal, ← Ideal.span_singleton_pow, Ideal.radical_sup,
    Ideal.radical_pow _ (by omega), ← Ideal.radical_sup, ← append_singleton_ideal]
  exact D.rad

omit [IsLocalRing R] [IsNoetherianRing R] [Module.Injective R E] in
theorem Slice.reindex {K L : Ideal R} (D : Slice J K E) (h : K = L) :
    ∃ D' : Slice J L E, ∀ u : J, D.f u = D'.f u := by
  subst L
  exact ⟨D, fun _ => rfl⟩

omit [Module.Injective R E] in
theorem Good.rotate (D : Good J E (a :: xs)) : Good J E (xs ++ [a]) :=
  D.perm (List.perm_append_comm (l₁ := [a]) (l₂ := xs))

theorem Good.powerRotate (D : Good J E (a :: xs)) (n : ℕ) :
    Good J E (xs ++ [a ^ (n + 1)]) :=
  D.rotate.raiseLast n

variable {x y z v : R}

theorem Good.power (D : Good J E [x, y, z, v]) (n : ℕ) :
    Good J E [x ^ (n + 1), y ^ (n + 1), z ^ (n + 1), v ^ (n + 1)] := by
  have D₁ : Good J E [y, z, v, x ^ (n + 1)] := D.powerRotate n
  have D₂ : Good J E [z, v, x ^ (n + 1), y ^ (n + 1)] := D₁.powerRotate n
  have D₃ : Good J E [v, x ^ (n + 1), y ^ (n + 1), z ^ (n + 1)] := D₂.powerRotate n
  exact D₃.powerRotate n

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem parameters_eq_ofList (x y z v : R) (r : ℕ) :
    parameters x y z v r = Ideal.ofList [x ^ r, y ^ r, z ^ r, v ^ r] := by
  simp only [parameters, Ideal.span_insert, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]

omit [Module.Injective R E] in
theorem Good.downRotate {n : ℕ} (D : Good J E (a ^ (n + 2) :: xs))
    (F : Slice J (Ideal.ofList (a ^ (n + 2) :: xs)) E) :
    Good J E (xs ++ [a ^ (n + 1)]) ∧
    ∃ G : Slice J (Ideal.ofList (xs ++ [a ^ (n + 1)])) E, ∀ u : J, F.f (a • u) = G.f u := by
  obtain ⟨hxs, hr⟩ := regular_append_singleton.mp D.rotate.reg
  rw [pow_succ'] at hr
  have hI : Ideal.ofList (a ^ (n + 2) :: xs) =
      Ideal.ofList xs ⊔ Ideal.span {a * a ^ (n + 1)} := by
    rw [Ideal.ofList_cons, sup_comm, ← pow_succ']
  obtain ⟨F', hF⟩ := F.reindex hI
  let D' := F'.restrict hr
  obtain ⟨G, hG⟩ := D'.reindex (append_singleton_ideal xs (a ^ (n + 1))).symm
  refine ⟨⟨regular_append_singleton.mpr ⟨hxs, hr.right⟩, ?_, ⟨G⟩⟩,
    G, fun u => (hF _).trans (hG u)⟩
  have h := D.rotate.rad
  rw [append_singleton_ideal, ← Ideal.span_singleton_pow, Ideal.radical_sup,
    Ideal.radical_pow _ (by omega)] at h ⊢
  exact h


/-- Restricting through all four slots gives the specified product map,
not just an isomorphic direct system. -/
theorem Good.step (D : Good J E [x, y, z, v]) (k : ℕ)
    (F : Slice J (parameters x y z v (k + 2)) E) :
    ∃ G : Slice J (parameters x y z v (k + 1)) E,
      ∀ u : J, F.f ((x * y * z * v) • u) = G.f u := by
  obtain ⟨F₀, h₀⟩ := F.reindex (parameters_eq_ofList _ _ _ _ _)
  have D₀ : Good J E [x ^ (k + 2), y ^ (k + 2), z ^ (k + 2), v ^ (k + 2)] :=
    D.power (k + 1)
  obtain ⟨D₁, F₁, h₁⟩ := D₀.downRotate F₀
  obtain ⟨D₂, F₂, h₂⟩ := Good.downRotate (a := y) (n := k)
    (xs := [z ^ (k + 2), v ^ (k + 2), x ^ (k + 1)]) D₁ F₁
  obtain ⟨D₃, F₃, h₃⟩ := Good.downRotate (a := z) (n := k)
    (xs := [v ^ (k + 2), x ^ (k + 1), y ^ (k + 1)]) D₂ F₂
  obtain ⟨_, F₄, h₄⟩ := Good.downRotate (a := v) (n := k)
    (xs := [x ^ (k + 1), y ^ (k + 1), z ^ (k + 1)]) D₃ F₃
  obtain ⟨G, hG⟩ := F₄.reindex (parameters_eq_ofList x y z v (k + 1)).symm
  refine ⟨G, fun u => ?_⟩
  rw [h₀, mul_smul, mul_smul, mul_smul, h₁, h₂, h₃, h₄, hG]

/-- The duality condition at one ordinary slice yields a presentation
with the correct transition maps at every positive power. -/
theorem Good.presentation (D : Good J E [x, y, z, v])
    (ht : ∀ y : E, ∃ n : ℕ, ∀ a ∈ maximalIdeal R ^ n, a • y = 0) :
    Nonempty (StagePresentation J (parameters x y z v) (x * y * z * v) E) := by
  have hle (k : ℕ) : parameters x y z v (k + 1) ≤ maximalIdeal R ^ (k + 1) := by
    rw [parameters]
    apply Ideal.span_le.mpr
    intro a ha
    rcases ha with (rfl | rfl | rfl | rfl)
    · exact Ideal.pow_mem_pow (D.mem x (by simp)) _
    · exact Ideal.pow_mem_pow (D.mem y (by simp)) _
    · exact Ideal.pow_mem_pow (D.mem z (by simp)) _
    · exact Ideal.pow_mem_pow (D.mem v (by simp)) _
  apply presentation_of_slices ht (fun k =>
    (hle k).trans (Ideal.pow_le_self (by omega)))
    (fun n => ⟨n, (hle n).trans (Ideal.pow_le_pow_right n.le_succ)⟩) _ D.step
  intro k
  rw [parameters_eq_ofList]
  exact (D.power k).slice


/-- Simultaneously replace two parameter lists by a common last
coordinate, then induct. No hypothesis on the cardinality of the
residue field or prior regularity of the target list is needed. -/
theorem Good.transfer_aux {xs ys zs : List R} (D : Good J E (xs ++ zs))
    (hlen : xs.length = ys.length)
    (hr : (Ideal.ofList (ys ++ zs)).radical = maximalIdeal R) :
    Good J E (ys ++ zs) := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => exact D
    | cons b ys => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have hp : List.Perm ((b :: ys) ++ zs) ((ys ++ zs) ++ [b]) :=
        List.perm_append_comm (l₁ := [b]) (l₂ := ys ++ zs)
      have heq : Ideal.ofList ((b :: ys) ++ zs) = Ideal.ofList ((ys ++ zs) ++ [b]) :=
        congrArg Ideal.span (Set.ext fun _ => hp.mem_iff)
      rw [heq] at hr
      have D₁ : Good J E ((xs ++ zs) ++ [a]) := Good.rotate (a := a) (xs := xs ++ zs) D
      obtain ⟨c, hx, hy⟩ := PaperParameters.exists_common_parameter D₁.rad hr
      have D₂ := D₁.exchange hx
      rw [List.append_assoc] at D₂ hy
      have D₃ := ih (ys := ys) (zs := zs ++ [c]) D₂ (by simpa using hlen) hy
      rw [← List.append_assoc] at D₃
      exact (D₃.exchange hr).perm hp.symm

theorem Good.transfer (D : Good J E xs) (hlen : xs.length = ys.length)
    (hr : (Ideal.ofList ys).radical = maximalIdeal R) : Good J E ys := by
  simpa using Good.transfer_aux (xs := xs) (ys := ys) (zs := [])
    (by simpa using D) hlen (by simpa using hr)

end FRegularity.PaperDual
