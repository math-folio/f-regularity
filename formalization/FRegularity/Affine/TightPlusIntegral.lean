module

public import FRegularity.Foundations.FRegularWeak
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Localization.Integral

/-! # Plus closure, finite extensions and a uniform denominator -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.TightPlus

open scoped nonZeroDivisors

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Membership after some integral extension of domains. The extension may
initially be infinite. See `plus_iff_finite` and `plus_iff_absolute` below. -/
@[expose] def memPlus (I : Ideal R) (x : R) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra R B)
    (_ : Module.IsTorsionFree R B) (_ : Algebra.IsIntegral R B),
    algebraMap R B x ∈ I.map (algebraMap R B)

private theorem smul_induction [Algebra R S] {I : Ideal R} {y : S}
    (h : y ∈ I.map (algebraMap R S)) {P : S → Prop}
    (smul : ∀ a ∈ I, ∀ b : S, P (a • b))
    (add : ∀ b c, P b → P c → P (b+c)) : P y :=
  Submodule.smul_induction_on (p := P) (I := I) (N := (⊤ : Submodule R S))
    (by rw [Ideal.smul_top_eq_map]; exact h) (fun a ha b _ ↦ smul a ha b) add

section Clearing

variable [Algebra R T] [Algebra T S] [Algebra R S] [IsScalarTower R T S]
  {f : R} [IsLocalization.Away f T] [Algebra.IsIntegral T S]

private def Cleared (I : Ideal R) (f : R) (y : S) : Prop :=
  ∃ (n : ℕ) (D : Subalgebra R S) (_ : Module.Finite R D),
    ∀ B : Subalgebra R S, D ≤ B → ∃ b ∈ I.map (algebraMap R B), (b : S) = f^n • y

private theorem clear_add {I : Ideal R} {y z : S} (hy : Cleared I f y) (hz : Cleared I f z) :
    Cleared I f (y+z) :=
  let ⟨m,D,hD,h⟩ := hy
  let ⟨n,E,hE,k⟩ := hz
  ⟨m+n, D ⊔ E, Subalgebra.finite_sup D E, fun B hB ↦
    let ⟨b,hb,eb⟩ := h B (le_sup_left.trans hB)
    let ⟨c,hc,ec⟩ := k B (le_sup_right.trans hB)
    let J := I.map (algebraMap R B)
    ⟨f^n • b + f^m • c, J.add_mem (J.smul_of_tower_mem _ hb) (J.smul_of_tower_mem _ hc),
      by simp only [Subalgebra.coe_add, Subalgebra.coe_smul, eb, ec, smul_smul, pow_add,
        smul_add, mul_comm (f^n) (f^m)]⟩⟩

include T in
private theorem clear_smul {I : Ideal R} {a : R} (ha : a ∈ I) (b : S) :
    Cleared I f (a • b) :=
  let ⟨c,hc⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers f) b
    (Algebra.IsIntegral.isIntegral (R := T) b)
  let ⟨n,hn⟩ := c.property
  have h : IsIntegral R (f^n • b) := by simpa only [Submonoid.smul_def, hn] using hc
  ⟨n, Algebra.adjoin R {f^n • b}, Algebra.finite_adjoin_simple_of_isIntegral h, fun B hB ↦
    let u : B := ⟨f^n • b, hB (Algebra.subset_adjoin (Set.mem_singleton _))⟩
    ⟨algebraMap R B a * u, Ideal.mul_mem_right u _ (Ideal.mem_map_of_mem _ ha),
      (Algebra.smul_def a (f^n • b)).symm.trans (smul_comm a (f^n) b)⟩⟩

include T in
/-- One exponent and a single module-finite subalgebra for the entire expression. -/
theorem clear {I : Ideal R} {x : R} (h : algebraMap R S x ∈ I.map (algebraMap R S)) :
    ∃ (n : ℕ) (D : Subalgebra R S) (_ : Module.Finite R D),
      algebraMap R D (f^n * x) ∈ I.map (algebraMap R D) :=
  have H := smul_induction h (P := Cleared I f) (fun _ ha b ↦ clear_smul (T := T) ha b)
    (fun _ _ ↦ clear_add)
  let ⟨n,D,hD,hd⟩ := H
  let ⟨b,hb,he⟩ := hd D le_rfl
  have eq : b = algebraMap R D (f^n * x) :=
    Subtype.ext (he.trans ((Algebra.smul_def _ _).trans (map_mul _ _ _).symm))
  ⟨n,D,hD,eq ▸ hb⟩

end Clearing

theorem plus_iff_finite {I : Ideal R} {x : R} :
    memPlus I x ↔ ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra R B)
      (_ : Module.IsTorsionFree R B) (_ : Module.Finite R B),
      algebraMap R B x ∈ I.map (algebraMap R B) :=
  ⟨fun ⟨S,_,_,_,_,_,h⟩ ↦
    letI : IsLocalization.Away (1:R) R :=
      IsLocalization.away_of_isUnit_of_bijective R isUnit_one Function.bijective_id
    let ⟨n,D,hD,hd⟩ := clear (T := R) (f := 1) h
    ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,hD,by simpa using hd⟩,
    fun ⟨B,c,d,a,i,_,h⟩ ↦ ⟨B,c,d,a,i,Algebra.IsIntegral.of_finite R B,h⟩⟩

private theorem transport [Algebra R S] [Algebra R T] {I : Ideal R} {x : R}
    (g : S →+* T) (hg : ∀ r, g (algebraMap R S r) = algebraMap R T r)
    (h : algebraMap R S x ∈ I.map (algebraMap R S)) :
    algebraMap R T x ∈ I.map (algebraMap R T) :=
  have eq : g.comp (algebraMap R S) = algebraMap R T := RingHom.ext hg
  by simpa only [Ideal.map_map, eq, hg] using Ideal.mem_map_of_mem g h

private theorem ac_faithful (A : Type) [CommRing A] [IsDomain A] :
    Module.IsTorsionFree A (AlgebraicClosure (FractionRing A)) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (((algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective).comp
      (IsFractionRing.injective A (FractionRing A)))

variable [IsDomain R]

theorem plus_iff_absolute {I : Ideal R} {x : R} :
    let B := integralClosure R (AlgebraicClosure (FractionRing R))
    memPlus I x ↔ algebraMap R B x ∈ I.map (algebraMap R B) :=
  let Ω := AlgebraicClosure (FractionRing R)
  letI := ac_faithful R
  let B := integralClosure R Ω
  ⟨fun ⟨S,_,_,_,_,_,h⟩ ↦
    let φ : S →ₐ[R] Ω := IsAlgClosed.lift
    let g := φ.codRestrict B (fun y ↦ (Algebra.IsIntegral.isIntegral (R := R) y).map φ)
    transport g.toRingHom g.commutes h,
    fun h ↦ ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,h⟩⟩

private theorem integral_map [IsDomain T] (φ : R →+* T) (hφ : Function.Injective φ)
    {I : Ideal R} {x : R} (h : memPlus I x) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra T Ω] (hΩ : Module.IsTorsionFree T Ω) :
    let D := integralClosure T Ω
    algebraMap T D (φ x) ∈ (I.map φ).map (algebraMap T D) :=
  let ⟨B,_,_,_,_,_,hx⟩ := h
  let D := integralClosure T Ω
  letI := φ.toAlgebra
  letI : Algebra R Ω := ((algebraMap T Ω).comp φ).toAlgebra
  letI : IsScalarTower R T Ω := IsScalarTower.of_algebraMap_eq' rfl
  letI : Module.IsTorsionFree R Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((Module.isTorsionFree_iff_algebraMap_injective.mp hΩ).comp hφ)
  let g : B →ₐ[R] Ω := IsAlgClosed.lift
  let k : B →+* D := g.toRingHom.codRestrict D fun b ↦
    ((Algebra.IsIntegral.isIntegral (R := R) b).map g).tower_top (A := T)
  have hk (r : R) : k (algebraMap R B r) = algebraMap T D (φ r) :=
    Subtype.ext (g.commutes r)
  have eq : k.comp (algebraMap R B) = (algebraMap T D).comp φ := RingHom.ext hk
  by simpa only [Ideal.map_map, eq, hk] using Ideal.mem_map_of_mem k hx

/-- Passing to a larger domain preserves plus membership. No separability is used. -/
theorem map_plus [IsDomain T] (φ : R →+* T) (hφ : Function.Injective φ)
    {I : Ideal R} {x : R} (h : memPlus I x) : memPlus (I.map φ) (φ x) :=
  plus_iff_absolute.mpr (integral_map φ hφ h _ (ac_faithful T))

/-- A plus witness after inverting f gives a plus witness before localization. -/
theorem clear_plus [IsDomain T] [Algebra R T] {f : R} [IsLocalization.Away f T]
    (hf : f ≠ 0) {I : Ideal R} {x : R}
    (h : memPlus (I.map (algebraMap R T)) (algebraMap R T x)) :
    ∃ n : ℕ, memPlus I (f^n * x) :=
  let ⟨B,_,_,_,hB,_,hx⟩ := h
  letI : Algebra R B := ((algebraMap T B).comp (algebraMap R T)).toAlgebra
  letI : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq' rfl
  letI : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((Module.isTorsionFree_iff_algebraMap_injective.mp hB).comp
      (IsLocalization.injective (M := Submonoid.powers f) T
        (powers_le_nonZeroDivisors_of_noZeroDivisors hf)))
  have hy : algebraMap R B x ∈ I.map (algebraMap R B) :=
    (Ideal.map_map (I := I) (algebraMap R T) (algebraMap T B)) ▸ hx
  let ⟨n,D,hD,hz⟩ := clear (f := f) (T := T) hy
  ⟨n,plus_iff_finite.mpr ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,hD,hz⟩⟩

/-- A fraction-field projection, with a common denominator for all module generators. -/
theorem separating_form [IsDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    [Module.Finite R S] : ∃ φ : S →ₗ[R] R, φ 1 ≠ 0 :=
  let K := FractionRing R
  let L := FractionRing S
  letI := FractionRing.liftAlgebra R L
  letI := FractionRing.isScalarTower_liftAlgebra R L
  let ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  let ψ := (π.restrictScalars R).comp (IsScalarTower.toAlgHom R S L).toLinearMap
  have hψ : ψ 1 = 1 := (congrArg π (map_one (algebraMap S L))).trans hπ
  let ⟨g,hg⟩ := (Module.Finite.fg_top (R := R) (M := S))
  let ⟨d,hd⟩ := IsLocalization.exist_integer_multiples R⁰ g ψ
  let F : S →ₗ[R] K := (d:R) • ψ
  let j : R →ₗ[R] K := Algebra.linearMap R K
  have hrange : ∀ s, F s ∈ j.range :=
    fun s ↦ Submodule.span_induction (s := (g : Set S)) (p := fun z _ ↦ F z ∈ j.range)
      hd (by rw [map_zero]; exact j.range.zero_mem)
      (fun x y _ _ hx hy ↦ (map_add F x y).symm ▸ j.range.add_mem hx hy)
      (fun a x _ hx ↦ (map_smul F a x).symm ▸ j.range.smul_mem a hx)
      (show s ∈ Submodule.span R (g : Set S) by rw [hg]; trivial)
  let e := LinearEquiv.ofInjective j (IsFractionRing.injective R K)
  let φ := e.symm.toLinearMap.comp (F.codRestrict j.range hrange)
  have hφ : j (φ 1) = F 1 := LinearEquiv.ofInjective_symm_apply j (h := IsFractionRing.injective R K) _
  have h₁ : F 1 = j (d:R) := by simp only [F, LinearMap.smul_apply, hψ, Algebra.smul_def,
      mul_one, j, Algebra.linearMap_apply]
  ⟨φ, (IsFractionRing.injective R K (hφ.trans h₁)).symm ▸ nonZeroDivisors.coe_ne_zero d⟩

/-- The same nonzero coefficient tests all Frobenius powers, even at e = 0. -/
theorem plus_tight (p : ℕ) [ExpChar R p] {I : Ideal R} {x : R} (h : memPlus I x) :
    memTightClosure p I x :=
  let ⟨B,_,_,_,hi,_,hm⟩ := plus_iff_finite.mp h
  letI : ExpChar B p := expChar_of_injective_algebraMap
    (Module.isTorsionFree_iff_algebraMap_injective.mp hi) p
  let ⟨φ,hφ⟩ := separating_form (R := R) (S := B)
  ⟨φ 1,hφ,0,fun e _ ↦
    let J := frobeniusPower p e I
    have hf : algebraMap R B (x^(p^e)) ∈ J.map (algebraMap R B) := by
      simpa only [J, frobeniusPower, Ideal.map_map, RingHom.iterateFrobenius_comm, map_pow,
        iterateFrobenius_def] using Ideal.mem_map_of_mem (iterateFrobenius B p e) hm
    have ht : φ (algebraMap R B (x^(p^e))) ∈ J :=
      smul_induction hf (P := fun b ↦ φ b ∈ J)
        (fun a ha b ↦ (map_smul φ a b).symm ▸ J.mul_mem_right (φ b) ha)
        (fun a b ha hb ↦ (map_add φ a b).symm ▸ J.add_mem ha hb)
    by simpa only [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul,
        mul_comm (φ 1)] using ht⟩

/-- The obstruction supplied by a weakly F-regular domain at its principal open. -/
theorem not_plus [IsDomain T] [Algebra R T] {f : R} [IsLocalization.Away f T]
    {p : ℕ} [ExpChar R p] (hw : WeaklyFRegular p R)
    {I : Ideal R} {x : R} (hf : f ≠ 0) (hn : ∀ n : ℕ, f^n * x ∉ I) :
    ¬ memPlus (I.map (algebraMap R T)) (algebraMap R T x) :=
  fun h ↦
    let ⟨n,hp⟩ := clear_plus hf h
    hn n (hw I _ (plus_tight p hp))

end FRegularity.TightPlus
