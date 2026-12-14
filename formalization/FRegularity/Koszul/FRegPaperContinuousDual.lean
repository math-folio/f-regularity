module

public import FRegularity.Completion.FRegPaperCompletion
import all FRegularity.Completion.FRegPaperCompletion
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Ordinary injective target for the parameter stages

A Baer argument with Artin–Rees proves stability of injectivity under
zeroth local cohomology over a Noetherian ring. Over a coefficient field
we apply this to the coinduced dual, giving the continuous dual directly.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperDual

open PaperCompletion

universe u

variable {R : Type u} [CommRing R]

section Torsion

variable {E : Type u} [AddCommGroup E] [Module R E] (m : Ideal R)

theorem mem_hZero (x : E) :
    x ∈ hZero m E ↔ ∃ n : ℕ, ∀ a ∈ m ^ n, a • x = 0 := by
  let F : ℕ →o Submodule R E :=
    ⟨fun n => Submodule.torsionBySet R E (m ^ n : Ideal R),
      fun i j h => Submodule.torsionBySet_le_torsionBySet_pow i j h m⟩
  change x ∈ (⨆ n : ℕ, F n) ↔ _
  rw [Submodule.mem_iSup_of_chain F x]
  apply exists_congr
  intro n
  rw [show F n = Submodule.torsionBySet R E (m ^ n : Ideal R) from rfl,
    Submodule.mem_torsionBySet_iff]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.val a.property⟩

variable [IsNoetherianRing R]

private theorem uniform_zero {I : Ideal R} (f : I →ₗ[R] E)
    (hf : ∀ x : I, f x ∈ hZero m E) :
    ∃ n : ℕ, ∀ a ∈ m ^ n, ∀ x : I, a • f x = 0 := by
  let F : ℕ →o Submodule R E :=
    ⟨fun n => Submodule.torsionBySet R E (m ^ n : Ideal R),
      fun i j h => Submodule.torsionBySet_le_torsionBySet_pow i j h m⟩
  let G : ℕ →o Submodule R I :=
    ⟨fun n => (F n).comap f, fun _ _ h => Submodule.comap_mono (F.monotone h)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R I) G
  refine ⟨n, fun a ha x => ?_⟩
  obtain ⟨s, hs⟩ := (mem_hZero m (f x)).mp (hf x)
  have hx : x ∈ G s := (Submodule.mem_torsionBySet_iff _ _).mpr
    (fun b => hs _ b.property)
  have he : x ∈ G n := (hn (max n s) (le_max_left _ _)).ge
    (G.monotone (le_max_right _ _) hx)
  exact (Submodule.mem_torsionBySet_iff _ _).mp he ⟨a, ha⟩

private theorem kernel_contains {I : Ideal R} (f : I →ₗ[R] E)
    (hf : ∀ x : I, f x ∈ hZero m E) :
    ∃ N : ℕ, ∀ x : I, (x : R) ∈ m ^ N → f x = 0 := by
  obtain ⟨n, hn⟩ := uniform_zero m f hf
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul m (I : Submodule R R)
  refine ⟨n + k, fun x hx => ?_⟩
  have he := hk (n + k) (by omega)
  rw [Nat.add_sub_cancel] at he
  have hI : (x : R) ∈ m ^ (n + k) • (⊤ : Submodule R R) ⊓ I := by
    refine ⟨?_, x.property⟩
    change (x : R) ∈ (m ^ (n + k)) * (⊤ : Ideal R)
    rwa [Ideal.mul_top]
  rw [he] at hI
  have hle : m ^ n • (m ^ k • (⊤ : Submodule R R) ⊓ I) ≤ (LinearMap.ker f).map I.subtype := by
    apply Submodule.smul_le.mpr
    intro a ha y hy
    exact ⟨a • (⟨y, hy.2⟩ : I), LinearMap.mem_ker.mpr
      ((map_smul f a _).trans (hn a ha _)), rfl⟩
  obtain ⟨y, hy, heq⟩ := hle hI
  have hxy : y = x := Subtype.ext heq
  exact LinearMap.mem_ker.mp (hxy ▸ hy)

/-- Zeroth local cohomology of an injective is injective. The only
finiteness hypothesis is Noetherianness of the base ring, not of E. -/
theorem injective_hZero [hinj : Module.Injective R E] :
    Module.Injective R (hZero m E) := by
  apply Module.Baer.injective
  intro I g
  let f := (hZero m E).subtype.comp g
  obtain ⟨N, hN⟩ := kernel_contains m f (fun x => (g x).property)
  let K := m ^ N
  let q := K.mkQ
  let u := q.comp I.subtype
  have hu : LinearMap.ker u.rangeRestrict ≤ LinearMap.ker f := by
    rw [LinearMap.ker_rangeRestrict]
    intro x hx
    exact LinearMap.mem_ker.mpr (hN x ((Submodule.Quotient.mk_eq_zero _).mp hx))
  let f' := (u.rangeRestrict.liftOfSurjective u.surjective_rangeRestrict) ⟨f, hu⟩
  obtain ⟨h, hh⟩ := hinj.out u.range.subtype u.range.injective_subtype f'
  let H := h.comp q
  have hH (x : R) : H x ∈ hZero m E := by
    refine (mem_hZero m _).mpr ⟨N, fun a ha => ?_⟩
    rw [← map_smul, smul_eq_mul]
    have hz : q (a * x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (K.mul_mem_right x ha)
    exact (congrArg h hz).trans (map_zero h)
  refine ⟨H.codRestrict (hZero m E) hH, fun x hx => Subtype.ext ?_⟩
  exact (hh (u.rangeRestrict ⟨x, hx⟩)).trans
    (LinearMap.equivOfSurjective_apply u.surjective_rangeRestrict hu)

end Torsion

section Coinduction

variable (k : Type u) [Field k] (R) [Algebra k R]

/-- The dual with *precomposition* by R as its scalar structure. -/
@[expose] def CoDual (k R : Type u) [Field k] [CommRing R] [Algebra k R] := R →ₗ[k] k

instance : AddCommGroup (CoDual k R) := inferInstanceAs (AddCommGroup (R →ₗ[k] k))

variable {R k}

@[expose] def form (x : CoDual k R) : R →ₗ[k] k := x

theorem coDual_ext {x y : CoDual k R} (h : ∀ r : R, form x r = form y r) : x = y :=
  LinearMap.ext h

noncomputable instance : Module R (CoDual k R) where
  smul r f := (form f).comp (LinearMap.mulLeft k r)
  one_smul f := by
    apply coDual_ext
    intro r
    change form f (1 * r) = form f r
    rw [one_mul]
  mul_smul r s f := by
    apply coDual_ext
    intro a
    change form f (r * s * a) = form f (s * (r * a))
    rw [mul_comm r s, mul_assoc]
  smul_zero _ := coDual_ext fun _ => rfl
  smul_add _ _ _ := coDual_ext fun _ => rfl
  zero_smul f := by
    apply coDual_ext
    intro a
    change form f (0 * a) = 0
    rw [zero_mul, map_zero]
  add_smul r s f := by
    apply coDual_ext
    intro a
    change form f ((r + s) * a) = form f (r * a) + form f (s * a)
    rw [add_mul, map_add]

theorem form_smul (x : CoDual k R) (r a : R) : form (r • x) a = form x (r * a) := rfl

@[simp] theorem form_zero : form (0 : CoDual k R) = 0 := rfl

@[simp] theorem form_add (x y : CoDual k R) : form (x + y) = form x + form y := rfl

@[simp] theorem form_neg (x : CoDual k R) : form (-x) = -form x := rfl

@[simp] theorem form_sub (x y : CoDual k R) : form (x - y) = form x - form y := rfl

/-- Torsion in the coinduced dual is exactly vanishing on an ideal power. -/
theorem mem_hZero_coDual_iff (m : Ideal R) (x : CoDual k R) :
    x ∈ hZero m (CoDual k R) ↔ ∃ n : ℕ, ∀ a ∈ m ^ n, form x a = 0 := by
  rw [mem_hZero]
  apply exists_congr
  intro n
  constructor
  · intro h a ha
    have he := congrArg (fun f : CoDual k R => form f (1 : R)) (h a ha)
    simpa only [form_smul, mul_one, form_zero, LinearMap.zero_apply] using he
  · intro h a ha
    apply coDual_ext
    intro r
    rw [form_smul, form_zero, LinearMap.zero_apply]
    exact h _ ((m ^ n).mul_mem_right r ha)

variable (k R)

/-- Coinduction from a field: the unrestricted k-dual of R is injective. -/
theorem injective_coDual : Module.Injective R (CoDual k R) := by
  apply Module.Baer.injective
  intro I g
  let d : I.restrictScalars k →ₗ[k] k :=
    { toFun := fun x => form (g x) 1
      map_add' := fun x y => by
        change form (g ((show I from x) + (show I from y))) 1 =
          form (g (show I from x)) 1 + form (g (show I from y)) 1
        rw [map_add]
        rfl
      map_smul' := fun a x => by
        let y : I := x
        change form (g (show I from a • x)) 1 = a • form (g y) 1
        have h : (show I from a • x) = (algebraMap k R a) • y := by
          exact Subtype.ext (Algebra.smul_def a (x : R))
        rw [h, map_smul, form_smul, mul_one]
        exact (congrArg (form (g y)) (show algebraMap k R a = a • (1 : R) by
          rw [Algebra.smul_def, mul_one])).trans (map_smul _ _ _) }
  obtain ⟨d', hd⟩ := d.exists_extend
  refine ⟨LinearMap.toSpanSingleton R (CoDual k R) d', fun x hx => ?_⟩
  apply coDual_ext
  intro r
  change d' (x * r) = form (g ⟨x, hx⟩) r
  rw [mul_comm x r]
  have he : d' (r * x) = form (g (r • (⟨x, hx⟩ : I))) 1 :=
    DFunLike.congr_fun hd (r • (⟨x, hx⟩ : I))
  rw [he, map_smul, form_smul, mul_one]

/-- The m-adically continuous k-dual of R. -/
noncomputable abbrev ContinuousDual (k R : Type u) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] := hZero (IsLocalRing.maximalIdeal R) (CoDual k R)

theorem injective_continuousDual [IsLocalRing R] [IsNoetherianRing R] :
    Module.Injective R (ContinuousDual k R) := by
  let := injective_coDual (k := k) (R := R)
  exact injective_hZero _

end Coinduction

end FRegularity.PaperDual

#print axioms FRegularity.PaperDual.mem_hZero
#print axioms FRegularity.PaperDual.mem_hZero_coDual_iff
#print axioms FRegularity.PaperDual.injective_hZero
#print axioms FRegularity.PaperDual.injective_coDual
#print axioms FRegularity.PaperDual.injective_continuousDual
