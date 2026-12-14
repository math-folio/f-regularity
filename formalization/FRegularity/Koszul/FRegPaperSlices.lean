module

public import FRegularity.Completion.FRegPaperCompletion

/-!
# Coherence of ordinary parameter stages

On an m-power-torsion injective module the automorphism of an annihilator
stage covering the socle extends to an automorphism of the ambient module.
This allows the parameter stages to be chosen individually; no compatibility
of those choices is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperDual

open PaperCompletion

universe u
variable {R : Type u} [CommRing R] {E : Type u} [AddCommGroup E] [Module R E]

/-- A single model of J / QJ as the submodule of E killed by Q. -/
structure Slice (J Q : Ideal R) (E : Type u) [AddCommGroup E] [Module R E] where
  f : J →ₗ[R] E
  ker : ∀ u : J, f u = 0 ↔ (u : R) ∈ Q * J
  hit : ∀ y : E, (∀ a ∈ Q, a • y = 0) → ∃ u : J, f u = y

variable {J Q m : Ideal R}

theorem Slice.kill (D : Slice J Q E) (u : J) (a : R) (ha : a ∈ Q) :
    a • D.f u = 0 := by
  rw [← map_smul]
  exact (D.ker _).mpr (Ideal.mul_mem_mul ha u.property)

/-- Detect injectivity on a small submodule containing the socle. -/
theorem injective_of_injective_ann (H : E →ₗ[R] E)
    (ht : ∀ y : E, ∃ n : ℕ, ∀ a ∈ m ^ n, a • y = 0) (hle : Q ≤ m)
    (h : ∀ y : E, (∀ a ∈ Q, a • y = 0) → H y = 0 → y = 0) :
    Function.Injective H := by
  have aux (n : ℕ) (x : E) (hx : H x = 0) (hn : ∀ a ∈ m ^ n, a • x = 0) : x = 0 := by
    induction n generalizing x with
    | zero => simpa only [one_smul] using hn 1 (by simp)
    | succ n ih =>
      refine h x (fun a ha => ih (a • x) (by rw [map_smul, hx, smul_zero]) ?_) hx
      intro r hr
      rw [← mul_smul]
      exact hn _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hr (hle ha))
  apply (injective_iff_map_eq_zero H).mpr
  intro x hx
  obtain ⟨n, hn⟩ := ht x
  exact aux n x hx hn

/-- The comparison isomorphism at one stage extends to the entire target.
The second extension, a left inverse, is injective by the same argument. -/
theorem Slice.automorphism [hinj : Module.Injective R E] (D D' : Slice J Q E)
    (ht : ∀ y : E, ∃ n : ℕ, ∀ a ∈ m ^ n, a • y = 0) (hle : Q ≤ m) :
    ∃ H : E →ₗ[R] E, Function.Bijective H ∧ ∀ u : J, H (D.f u) = D'.f u := by
  have hl : LinearMap.ker D.f.rangeRestrict ≤ LinearMap.ker D'.f := by
    rw [LinearMap.ker_rangeRestrict]
    intro u hu
    exact LinearMap.mem_ker.mpr ((D'.ker u).mpr ((D.ker u).mp (LinearMap.mem_ker.mp hu)))
  let d := (D.f.rangeRestrict.liftOfSurjective D.f.surjective_rangeRestrict) ⟨D'.f, hl⟩
  obtain ⟨H, hH⟩ := hinj.out D.f.range.subtype D.f.range.injective_subtype d
  have he (u : J) : H (D.f u) = D'.f u :=
    (hH (D.f.rangeRestrict u)).trans (LinearMap.equivOfSurjective_apply
      D.f.surjective_rangeRestrict hl)
  have hi : Function.Injective H := by
    apply injective_of_injective_ann H ht hle
    intro y hy hy'
    obtain ⟨u, rfl⟩ := D.hit y hy
    rw [he] at hy'
    exact (D.ker u).mpr ((D'.ker u).mp hy')
  obtain ⟨L, hL⟩ := hinj.out H hi LinearMap.id
  have hli : Function.Injective L := by
    apply injective_of_injective_ann L ht hle
    intro y hy hy'
    obtain ⟨u, rfl⟩ := D'.hit y hy
    rw [← he, hL, LinearMap.id_apply] at hy'
    exact (D'.ker u).mpr ((D.ker u).mp hy')
  exact ⟨H, ⟨hi, fun y => ⟨L y, hli (hL (L y))⟩⟩, he⟩

/-- Postcompose a stage with a linear automorphism. -/
def Slice.conjugate (D : Slice J Q E) (H : E →ₗ[R] E) (h : Function.Bijective H) :
    Slice J Q E where
  f := H.comp D.f
  ker u := by rw [LinearMap.comp_apply, map_eq_zero_iff H h.1, D.ker]
  hit y hy := by
    obtain ⟨x, rfl⟩ := h.2 y
    have hx (a : R) (ha : a ∈ Q) : a • x = 0 :=
      h.1 (by rw [map_smul, hy a ha, map_zero])
    obtain ⟨u, rfl⟩ := D.hit x hx
    exact ⟨u, rfl⟩

/-- A coherent system may be obtained from separate stages and the restriction
of any higher one. In particular no compatibility of the initially chosen
isomorphisms or uniform annihilator exponent enters the hypotheses. -/
theorem presentation_of_slices [Module.Injective R E] {Q : ℕ → Ideal R} {b : R}
    (ht : ∀ y : E, ∃ n : ℕ, ∀ a ∈ m ^ n, a • y = 0)
    (hle : ∀ k : ℕ, Q (k + 1) ≤ m)
    (hcof : ∀ n : ℕ, ∃ k : ℕ, Q (k + 1) ≤ m ^ n)
    (hs : ∀ k : ℕ, Nonempty (Slice J (Q (k + 1)) E))
    (hstep : ∀ k : ℕ, ∀ D' : Slice J (Q (k + 2)) E,
      ∃ D : Slice J (Q (k + 1)) E, ∀ u : J, D'.f (b • u) = D.f u) :
    Nonempty (StagePresentation J Q b E) := by
  have hup (k : ℕ) (D : Slice J (Q (k + 1)) E) :
      ∃ D' : Slice J (Q (k + 2)) E, ∀ u : J, D'.f (b • u) = D.f u := by
    obtain ⟨A⟩ := hs (k + 1)
    obtain ⟨B, hB⟩ := hstep k A
    obtain ⟨H, hH, he⟩ := B.automorphism D ht (hle k)
    exact ⟨A.conjugate H hH, fun u => (congrArg H (hB u)).trans (he u)⟩
  choose U hn using hup
  let S : ∀ k : ℕ, Slice J (Q (k + 1)) E :=
    Nat.rec (motive := fun k => Slice J (Q (k + 1)) E) (Classical.choice (hs 0)) U
  refine ⟨⟨fun k => (S k).f, fun k => (S k).ker, fun k => hn k (S k), ?_⟩⟩
  intro y
  obtain ⟨n, h⟩ := ht y
  obtain ⟨k, hk⟩ := hcof n
  exact ⟨k, (S k).hit y (fun a ha => h a (hk ha))⟩

section Elementary

variable {K : Ideal R} {a b c : R}

/-- Regularity of the last coordinate on J modulo the others. -/
def LastRegular (J K : Ideal R) (a : R) : Prop :=
  ∀ x ∈ J, a * x ∈ K * J → x ∈ K * J

theorem LastRegular.pow (h : LastRegular J K a) (n : ℕ) : LastRegular J K (a ^ n) := by
  induction n with
  | zero =>
    intro x _ hx
    simpa only [pow_zero, one_mul] using hx
  | succ n ih =>
    intro x hx he
    apply ih x hx
    apply h _ (J.mul_mem_left _ hx)
    rwa [pow_succ', mul_assoc] at he

theorem last_mem {x : R} :
    x ∈ (K ⊔ Ideal.span {a}) * J ↔ ∃ u ∈ J, x - a * u ∈ K * J := by
  rw [Ideal.sup_mul]
  constructor
  · intro hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, hu, rfl⟩ := Ideal.mem_span_singleton_mul.mp hw
    exact ⟨u, hu, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨u, hu, he⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup he
      ((Ideal.mem_span_singleton_mul (y := a)).mpr ⟨u, hu, rfl⟩)

theorem last_congr (h : a - b ∈ K) :
    K ⊔ Ideal.span {a} = K ⊔ Ideal.span {b} := by
  apply le_antisymm
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    simpa only [sub_add_cancel] using Submodule.add_mem_sup h (Ideal.mem_span_singleton_self b)
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    simpa only [neg_sub, sub_add_cancel] using Submodule.add_mem_sup (K.neg_mem h)
      (Ideal.mem_span_singleton_self a)

theorem LastRegular.congr (h : LastRegular J K a) (hab : a - b ∈ K) :
    LastRegular J K b := by
  intro x hx hb
  apply h x hx
  have he := (K * J).add_mem (Ideal.mul_mem_mul hab hx) hb
  rwa [sub_mul, sub_add_cancel] at he

theorem LastRegular.left (h : LastRegular J K (a * b)) : LastRegular J K a := by
  intro x hx hax
  apply h x hx
  rw [mul_comm a b, mul_assoc]
  exact (K * J).mul_mem_left _ hax

theorem LastRegular.right (h : LastRegular J K (a * b)) : LastRegular J K b :=
  LastRegular.left (by rwa [mul_comm])

theorem LastRegular.cancel_stage (h : LastRegular J K (c * b)) (x : J) :
    c * (x : R) ∈ (K ⊔ Ideal.span {c * b}) * J ↔
      (x : R) ∈ (K ⊔ Ideal.span {b}) * J := by
  rw [last_mem, last_mem]
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  rw [mul_assoc, ← mul_sub]
  exact ⟨h.left _ (J.sub_mem x.property (J.mul_mem_left _ hu)),
    fun hy => (K * J).mul_mem_left _ hy⟩

/-- A multiplication restriction identifies the smaller annihilator exactly. -/
def Slice.restrict (D : Slice J (K ⊔ Ideal.span {c * b}) E) (h : LastRegular J K (c * b)) :
    Slice J (K ⊔ Ideal.span {b}) E where
  f := D.f.comp (c • (LinearMap.id : J →ₗ[R] J))
  ker x := (D.ker (c • x)).trans (h.cancel_stage x)
  hit y hy := by
    have hle : K ⊔ Ideal.span {c * b} ≤ K ⊔ Ideal.span {b} := by
      refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      exact Ideal.mem_sup_right ((Ideal.span {b} : Ideal R).mul_mem_left _
        (Ideal.mem_span_singleton_self b))
    obtain ⟨x, rfl⟩ := D.hit y (fun a ha => hy a (hle ha))
    have hbx : b * (x : R) ∈ (K ⊔ Ideal.span {c * b}) * J := by
      apply (D.ker (b • x)).mp
      rw [map_smul]
      exact hy _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
    rw [mul_comm c b] at hbx
    have hbc : LastRegular J K (b * c) := by rwa [mul_comm]
    obtain ⟨u, hu, he⟩ := last_mem.mp ((hbc.cancel_stage x).mp hbx)
    refine ⟨⟨u, hu⟩, ?_⟩
    change D.f (c • (⟨u, hu⟩ : J)) = D.f x
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (D.ker _).mpr
    rw [Ideal.sup_mul]
    exact Ideal.mem_sup_left he

end Elementary

section Raise

variable {K : Ideal R} {a : R} {n : ℕ}

theorem Slice.exists_power_extension [hinj : Module.Injective R E]
    (D : Slice J (K ⊔ Ideal.span {a}) E) (ha : LastRegular J K a) (n : ℕ) :
    ∃ F : J →ₗ[R] E, (∀ u : J, (u : R) ∈ K * J → F u = 0) ∧
      ∀ u : J, F (a ^ n • u) = D.f u := by
  let V := Submodule.comap J.subtype (K * J : Ideal R)
  let g := V.mkQ.comp ((a ^ n) • (LinearMap.id : J →ₗ[R] J))
  have hker : LinearMap.ker g.rangeRestrict ≤ LinearMap.ker D.f := by
    rw [LinearMap.ker_rangeRestrict]
    intro x hx
    have hy : a ^ n * (x : R) ∈ K * J :=
      (Submodule.Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp hx)
    apply LinearMap.mem_ker.mpr
    apply (D.ker _).mpr
    rw [Ideal.sup_mul]
    exact Ideal.mem_sup_left (ha.pow n _ x.property hy)
  let d := (g.rangeRestrict.liftOfSurjective g.surjective_rangeRestrict) ⟨D.f, hker⟩
  obtain ⟨H, hH⟩ := hinj.out g.range.subtype g.range.injective_subtype d
  refine ⟨H.comp V.mkQ, ?_, fun x => (hH (g.rangeRestrict x)).trans
    (LinearMap.equivOfSurjective_apply g.surjective_rangeRestrict hker)⟩
  intro x hx
  have hv : V.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hx
  rw [LinearMap.comp_apply, hv, map_zero]

theorem Slice.power_ker (D : Slice J (K ⊔ Ideal.span {a}) E)
    (F : J →ₗ[R] E) (hK : ∀ u : J, (u : R) ∈ K * J → F u = 0)
    (hF : ∀ u : J, F (a ^ n • u) = D.f u) (x : J) :
    F x = 0 ↔ (x : R) ∈ (K ⊔ Ideal.span {a ^ (n + 1)}) * J := by
  constructor
  · intro hx
    have aux (j : ℕ) (hj : j ≤ n + 1) : ∃ v : J, (x : R) - a ^ j * (v : R) ∈ K * J := by
      induction j with
      | zero => exact ⟨x, by simp⟩
      | succ j ih =>
        obtain ⟨v, hv⟩ := ih (by omega)
        have hz := hK (x - a ^ j • v) hv
        rw [map_sub, hx, zero_sub, neg_eq_zero] at hz
        have hd : D.f v = 0 := by
          rw [← hF, show a ^ n = a ^ (n - j) * a ^ j by
            rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_smul, map_smul, hz, smul_zero]
        obtain ⟨u, hu, he⟩ := last_mem.mp ((D.ker _).mp hd)
        refine ⟨⟨u, hu⟩, ?_⟩
        change (x : R) - a ^ (j + 1) * u ∈ K * J
        have hc := (K * J).add_mem hv ((K * J).mul_mem_left (a ^ j) he)
        rw [mul_sub, sub_add_sub_cancel, ← mul_assoc, ← pow_succ] at hc
        exact hc
    obtain ⟨v, hv⟩ := aux (n + 1) le_rfl
    exact last_mem.mpr ⟨v, v.property, hv⟩
  · intro hx
    obtain ⟨v, hv, he⟩ := last_mem.mp hx
    have hz := hK (x - a ^ (n + 1) • (⟨v, hv⟩ : J)) he
    rw [map_sub, pow_succ, mul_smul, hF, map_smul,
      D.kill _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)), sub_zero] at hz
    exact hz

private theorem killed_last {y : E} (hy : ∀ r ∈ K, r • y = 0) (ha : a • y = 0) :
    ∀ r ∈ K ⊔ Ideal.span {a}, r • y = 0 := by
  have h : K ⊔ Ideal.span {a} ≤ Ideal.torsionOf R E y :=
    sup_le (fun r hr => hy r hr) ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  exact fun r hr => h hr

theorem Slice.power_hit (D : Slice J (K ⊔ Ideal.span {a}) E)
    (F : J →ₗ[R] E) (hK : ∀ u : J, (u : R) ∈ K * J → F u = 0)
    (hF : ∀ u : J, F (a ^ n • u) = D.f u) (y : E)
    (hy : ∀ r ∈ K ⊔ Ideal.span {a ^ (n + 1)}, r • y = 0) :
    ∃ u : J, F u = y := by
  have aux (j : ℕ) (hj : j ≤ n) (z : E) (hz : ∀ r ∈ K, r • z = 0)
      (hza : a ^ (j + 1) • z = 0) : ∃ v : J, F (a ^ (n - j) • v) = z := by
    induction j generalizing z with
    | zero =>
      rw [Nat.zero_add, pow_one] at hza
      obtain ⟨u, hu⟩ := D.hit z (killed_last hz hza)
      exact ⟨u, by rwa [Nat.sub_zero, hF]⟩
    | succ j ih =>
      obtain ⟨u, hu⟩ := ih (by omega) (a • z)
        (fun r hr => by rw [smul_comm, hz r hr, smul_zero])
        (by rw [← mul_smul, ← pow_succ]; exact hza)
      let v := a ^ (n - (j + 1)) • u
      have hh : a • (z - F v) = 0 := by
        rw [smul_sub, ← map_smul, show a • v = a ^ (n - j) • u by
          unfold v
          rw [← mul_smul, ← pow_succ', show n - (j + 1) + 1 = n - j by omega], hu, sub_self]
      have hh' (r : R) (hr : r ∈ K) : r • (z - F v) = 0 := by
        rw [smul_sub, hz r hr, ← map_smul, hK _ (Ideal.mul_mem_mul hr v.property), sub_self]
      obtain ⟨w, hw⟩ := D.hit _ (killed_last hh' hh)
      refine ⟨u + a ^ (j + 1) • w, ?_⟩
      rw [smul_add, ← mul_smul, ← pow_add, Nat.sub_add_cancel hj, map_add, hF, hw]
      exact add_sub_cancel _ _
  obtain ⟨x, hx⟩ := aux n le_rfl y (fun r hr => hy r (Ideal.mem_sup_left hr))
    (hy _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  exact ⟨x, by simpa only [Nat.sub_self, pow_zero, one_smul] using hx⟩

/-- A single stage suffices for all positive powers of its last coordinate. -/
theorem Slice.raise [Module.Injective R E] (D : Slice J (K ⊔ Ideal.span {a}) E)
    (ha : LastRegular J K a) (n : ℕ) :
    Nonempty (Slice J (K ⊔ Ideal.span {a ^ (n + 1)}) E) := by
  obtain ⟨F, hK, hF⟩ := D.exists_power_extension ha n
  exact ⟨⟨F, D.power_ker F hK hF, D.power_hit F hK hF⟩⟩

end Raise

/-- Exchange the last parameter through a common multiple modulo the
remaining ones. This uses injectivity only to pass from a to a positive
power; the passage down to b is ordinary coefficient cancellation. -/
theorem Slice.exchange [Module.Injective R E]
    {K : Ideal R} {a b : R} (D : Slice J (K ⊔ Ideal.span {a}) E)
    (ha : LastRegular J K a) (hb : a ∈ (K ⊔ Ideal.span {b}).radical) :
    LastRegular J K b ∧ Nonempty (Slice J (K ⊔ Ideal.span {b}) E) := by
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb
  have hs : a ^ (n + 1) ∈ K ⊔ Ideal.span {b} := by
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ hn
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hs
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have hd : a ^ (n + 1) - c * b ∈ K := by
    rwa [← he, mul_comm c b, add_sub_cancel_right]
  have hreg := (ha.pow (n + 1)).congr hd
  have hn' := D.raise ha n
  rw [last_congr hd] at hn'
  obtain ⟨D'⟩ := hn'
  exact ⟨hreg.right, ⟨D'.restrict hreg⟩⟩

end FRegularity.PaperDual
