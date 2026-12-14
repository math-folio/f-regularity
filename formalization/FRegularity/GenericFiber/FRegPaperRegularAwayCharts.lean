module

public import FRegularity.GenericFiber.FRegPaperGenericHeight
public import FRegularity.Localization.FRegPaperQuotient
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import FRegularity.GenericFiber.FRegPaperChartCriterion
public import FRegularity.GenericFiber.FRegPaperChartJets

/-!
# Regularity away from the generic vertex

After proving finiteness and going-down over the three large variables,
we use three transverse equations in each of two kinds of chart. In the
first chart we permit a first-order variation of the coefficient t itself.
This handles characteristic three without assuming K is perfect. The
last theorem applies this criterion to the actual generic fiber.

Only the cyclic quadrics are needed for finiteness. A product of four
small coordinates has a repeated factor and therefore reduces in degree.
Independence of the large coordinates follows by coordinate erasures.
-/

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

namespace FRegularity.PaperCharts
open MvPolynomial PaperAudit
section Reduction

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
open scoped Pointwise

lemma repeated (i j k l : Fin 3) :
    i=j ∨ i=k ∨ i=l ∨ j=k ∨ j=l ∨ k=l := by
  revert i j k l
  decide

theorem finite_of_three_squares (x : Fin 3 → S) (hg : Algebra.adjoin R (Set.range x) = ⊤)
    (hs : ∀ i, x i ^ 2 ∈ Submodule.span R (insert 1 (Set.range x))) :
    Module.Finite R S := by
  classical
  let G : Set S := insert 1 (Set.range x)
  let V := Submodule.span R G
  have h1 : (1:S) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hx (i : Fin 3) : x i ∈ V := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have hp {a b c : S} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) : a*b*c ∈ V^3 := by
    rw [show 3=2+1 from rfl,pow_succ,sq]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul ha hb) hc
  have reduce : V ^ 4 ≤ V ^ 3 := by
    rw [show V^4 = V*V*V*V by rw [←sq,←pow_succ,←pow_succ]]
    change Submodule.span R G * Submodule.span R G * Submodule.span R G *
      Submodule.span R G ≤ V^3
    rw [Submodule.span_mul_span, Submodule.span_mul_span, Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩,d,hd,rfl⟩
    have ha' : a ∈ V := Submodule.subset_span ha
    have hb' : b ∈ V := Submodule.subset_span hb
    have hc' : c ∈ V := Submodule.subset_span hc
    have hd' : d ∈ V := Submodule.subset_span hd
    rcases ha with (rfl | ⟨i,rfl⟩)
    · simpa using hp hb' hc' hd'
    rcases hb with (rfl | ⟨j,rfl⟩)
    · simpa using hp ha' hc' hd'
    rcases hc with (rfl | ⟨k,rfl⟩)
    · simpa using hp ha' hb' hd'
    rcases hd with (rfl | ⟨l,rfl⟩)
    · simpa using hp ha' hb' hc'
    rcases repeated i j k l with h|h|h|h|h|h
    · subst j; simpa [sq] using hp (hs i) hc' hd'
    · subst k; simpa [sq,mul_assoc,mul_left_comm,mul_comm] using hp (hs i) hb' hd'
    · subst l; simpa [sq,mul_assoc,mul_left_comm,mul_comm] using hp (hs i) hb' hc'
    · subst k; simpa [sq,mul_assoc,mul_left_comm,mul_comm] using hp (hs j) ha' hd'
    · subst l; simpa [sq,mul_assoc,mul_left_comm,mul_comm] using hp (hs j) ha' hc'
    · subst l; simpa [sq,mul_assoc,mul_left_comm,mul_comm] using hp (hs k) ha' hb'
  have he : V^3 = ⊤ := by
    apply top_unique
    intro z hz
    have h : ∀ w ∈ V^3, z*w ∈ V^3 := by
      refine Algebra.adjoin_induction (p := fun a _ ↦ ∀ w ∈ V^3, a*w ∈ V^3)
        ?_ ?_ ?_ ?_ (show z ∈ Algebra.adjoin R (Set.range x) by simp [hg])
      · rintro _ ⟨i,rfl⟩ w hw
        refine reduce ?_
        rw [show 4 = 3+1 from rfl,pow_succ']
        exact Submodule.mul_mem_mul (hx i) hw
      · intro a w hw
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hw
      · intro a b _ _ ha hb w hw
        rw [add_mul]
        exact Submodule.add_mem _ (ha w hw) (hb w hw)
      · intro a b _ _ ha hb w hw
        rw [mul_assoc]
        exact ha _ (hb w hw)
    simpa using h 1 (by simpa using hp h1 h1 h1)
  have hfg : V.FG := Submodule.fg_span ((Set.finite_range x).insert 1)
  exact ⟨he ▸ hfg.pow 3⟩

end Reduction


section Parameters
variable {K : Type} [Field K] {t : K}
local notation "D" => MvPolynomial (Fin 3) K
local notation "G" => (interpolationAlgebra t)

/-- A map into three-variable polynomials is injective as soon as three
successive coordinate erasures strictly increase its kernel. -/
lemma injective_of_erasure (f : D →+* D)
    (a b c : D)
    (ha : TightPlus.fiberErase 0 (f a) = 0)
    (hb : TightPlus.fiberErase 1 (TightPlus.fiberErase 0 (f b)) = 0)
    (hc : TightPlus.fiberErase 2 (TightPlus.fiberErase 1 (TightPlus.fiberErase 0 (f c))) = 0)
    (ha' : f a ≠ 0)
    (hb' : TightPlus.fiberErase 0 (f b) ≠ 0)
    (hc' : TightPlus.fiberErase 1 (TightPlus.fiberErase 0 (f c)) ≠ 0) :
    Function.Injective f := by
  let f₁ := (TightPlus.fiberErase 0).toRingHom.comp f
  let f₂ := (TightPlus.fiberErase 1).toRingHom.comp f₁
  let f₃ := (TightPlus.fiberErase 2).toRingHom.comp f₂
  have step (g : D →+* D) (i : Fin 3) (z : D) (hz : g z ≠ 0)
      (hk : TightPlus.fiberErase i (g z) = 0) :
      RingHom.ker g < RingHom.ker ((TightPlus.fiberErase i).toRingHom.comp g) := by
    refine lt_of_le_not_ge ?_ fun h ↦ hz (RingHom.mem_ker.mp
      (h (show z ∈ RingHom.ker _ from RingHom.mem_ker.mpr hk)))
    intro x hx
    change TightPlus.fiberErase i (g x) = 0
    rw [RingHom.mem_ker.mp hx,map_zero]
  have h₁ : RingHom.ker f < RingHom.ker f₁ := step f 0 a ha' ha
  have h₂ : RingHom.ker f₁ < RingHom.ker f₂ := step f₁ 1 b hb' hb
  have h₃ : RingHom.ker f₂ < RingHom.ker f₃ := step f₂ 2 c hc' hc
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  by_contra hne
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker f₁).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker f₂).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker f₃).IsPrime := RingHom.ker_isPrime _
  have lo : (4 : ENat) ≤ (RingHom.ker f₃).height := by
    calc
      4 = (⊥ : Ideal D).height + 1 + 1 + 1 + 1 := by rw [Ideal.height_bot]; norm_num
      _ ≤ (RingHom.ker f).height + 1 + 1 + 1 := by
        gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne)
      _ ≤ (RingHom.ker f₁).height + 1 + 1 := by
        gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime h₁
      _ ≤ (RingHom.ker f₂).height + 1 := by
        gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime h₂
      _ ≤ (RingHom.ker f₃).height := Ideal.height_add_one_le_of_lt_of_isPrime h₃
  have up : (RingHom.ker f₃).height ≤ (3:ENat) := by
    apply WithBot.coe_le_coe.mp
    simpa [ringKrullDim_eq_zero_of_field] using
      (RingHom.ker f₃).height_le_ringKrullDim_of_isPrime
  exact (by norm_num : ¬ (4 : ENat) ≤ 3) (lo.trans up)

theorem large_independent (ht : t ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := K) (fiberLargeGenerator t)) := by
  let f := (interpolationAlgebra t).val.comp (MvPolynomial.aeval (R := K) (fiberLargeGenerator t))
  have he (i : Fin 3) : f (MvPolynomial.X i) = fiberLargePolynomial t i := by
    simp only [f, AlgHom.comp_apply, aeval_X, fiberLargeGenerator]
    rfl
  have hi : Function.Injective f.toRingHom := by
    refine injective_of_erasure f.toRingHom (MvPolynomial.X 0) (MvPolynomial.X 1)
      (MvPolynomial.X 2) ?_ ?_ ?_ ?_ ?_ ?_
    · simp [he,fiberLargePolynomial]
    · simp [he,fiberLargePolynomial,TightPlus.fiberErase_X_ne (show (1:Fin 3) ≠ 0 by decide)]
    · simp [he,fiberLargePolynomial,TightPlus.fiberErase_X_ne (show (2:Fin 3) ≠ 0 by decide),
        TightPlus.fiberErase_X_ne (show (2:Fin 3) ≠ 1 by decide)]
    · intro h
      have e := congrArg (TightPlus.fiberVertex 0) h
      simp [he,fiberLargePolynomial,ht] at e
    · intro h
      have e := congrArg (TightPlus.fiberVertex 1) h
      simp [he,fiberLargePolynomial,TightPlus.fiberErase,ht] at e
    · intro h
      have e := congrArg (TightPlus.fiberVertex 2) h
      simp [he,fiberLargePolynomial,TightPlus.fiberErase,ht] at e
  intro a b h
  exact hi (congrArg (interpolationAlgebra t).val h)


/-- The cyclic equations in the interpolation algebra, with no field hypothesis. -/
theorem cyclic_quadratic {A : Type*} [CommRing A] (s : A) (i : Fin 3) :
    fiberLargeGenerator s (i+1+1) * fiberSmallGenerator s i +
      algebraMap A (interpolationAlgebra s) s *
        fiberLargeGenerator s i * fiberSmallGenerator s (i+1+1) =
      algebraMap A (interpolationAlgebra s) (1+s^3) * fiberSmallGenerator s (i+1)^2 := by
  apply Subtype.ext
  change fiberLargePolynomial s (i+1+1) * fiberSmallPolynomial i +
    C s * fiberLargePolynomial s i * fiberSmallPolynomial (i+1+1) =
      C (1+s^3) * fiberSmallPolynomial (i+1)^2
  fin_cases i <;>
    simp [fiberLargePolynomial, fiberSmallPolynomial, interpolationDelta,
      Fin.prod_univ_three] <;> ring

section Relative
variable [Algebra (MvPolynomial (Fin 3) K) (interpolationAlgebra t)]

theorem relative_adjoin (hg : Algebra.adjoin K (six t) = ⊤)
    (hK : ∀ z : K, algebraMap D G (C z) = algebraMap K G z)
    (hX : ∀ i, algebraMap D G (X i) = fiberLargeGenerator t i) :
    Algebra.adjoin D (Set.range (fiberSmallGenerator t)) = ⊤ := by
  apply top_unique
  intro z _
  let U := Algebra.adjoin D (Set.range (fiberSmallGenerator t))
  refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ U) ?_ ?_ ?_ ?_
    (show z ∈ Algebra.adjoin K (six t) by simp [hg])
  · rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact Algebra.subset_adjoin ⟨i,rfl⟩
    · rw [← hX]
      exact U.algebraMap_mem _
  · intro z
    rw [← hK]
    exact U.algebraMap_mem _
  · exact fun _ _ _ _ hx hy ↦ U.add_mem hx hy
  · exact fun _ _ _ _ hx hy ↦ U.mul_mem hx hy

theorem relative_finite (he : 1+t^3 ≠ 0) (hg : Algebra.adjoin K (six t) = ⊤)
    (hK : ∀ z : K, algebraMap D G (C z) = algebraMap K G z)
    (hX : ∀ i, algebraMap D G (X i) = fiberLargeGenerator t i) :
    Module.Finite D G := by
  apply finite_of_three_squares _ (relative_adjoin hg hK hX)
  let V := Submodule.span D (insert 1 (Set.range (fiberSmallGenerator t)))
  have hm (i : Fin 3) : fiberSmallGenerator t i ∈ V :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  suffices h : ∀ i : Fin 3, (fiberSmallGenerator t (i+1))^2 ∈ V by
    intro j
    simpa using h (j-1)
  intro i
  have h := V.add_mem (V.smul_mem (X (i+1+1) : D) (hm i))
    (V.smul_mem ((C t * X i) : D) (hm (i+1+1)))
  simp only [Algebra.smul_def, map_mul, hK, hX, cyclic_quadratic] at h
  have hh := V.smul_mem (C (1+t^3)⁻¹ : D) h
  rwa [Algebra.smul_def, hK, ← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one,
    one_mul] at hh

theorem relative_data (ht : t ≠ 0) (he : 1+t^3 ≠ 0) (hg : Algebra.adjoin K (six t) = ⊤)
    (hK : ∀ z : K, algebraMap D G (C z) = algebraMap K G z)
    (hX : ∀ i, algebraMap D G (X i) = fiberLargeGenerator t i) :
    Algebra.HasGoingDown D G ∧
      Function.Surjective (MvPolynomial.aeval (R := D) (fiberSmallGenerator t)) := by
  have hm : Module.Finite D G := relative_finite he hg hK hX
  have hf : FaithfulSMul D G := by
    apply (faithfulSMul_iff_algebraMap_injective D G).mpr
    have e : algebraMap D G = (MvPolynomial.aeval (R := K) (fiberLargeGenerator t)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        exact (hK r).trans (MvPolynomial.aeval_C _ _).symm
      · intro i
        exact (hX i).trans (MvPolynomial.aeval_X _ _).symm
    rw [e]
    exact large_independent ht
  refine ⟨inferInstance, ?_⟩
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact relative_adjoin hg hK hX

end Relative
end Parameters
end FRegularity.PaperCharts

namespace FRegularity.PaperCharts

open IsLocalRing

section Equations
variable {A : Type} [CommRing A]

/-- The three cyclic quadrics and the determinant equation. -/
@[expose] def Equations (t a b c X Y Z : A) : Prop :=
  quad t a b c X Z = 0 ∧ quad t b c a Y X = 0 ∧ quad t c a b Z Y = 0 ∧
  cub t a b c X Y Z = 0

theorem Equations.rotate {t a b c X Y Z : A} (h : Equations t a b c X Y Z) :
    Equations t b c a Y Z X := by
  refine ⟨h.2.1, h.2.2.1, h.1, ?_⟩
  rw [show cub t b c a Y Z X = cub t a b c X Y Z by unfold cub; ring]
  exact h.2.2.2

theorem Equations.map {S : Type} [CommRing S] (f : A →+* S) {t a b c X Y Z : A}
    (h : Equations t a b c X Y Z) :
    Equations (f t) (f a) (f b) (f c) (f X) (f Y) (f Z) := by
  unfold Equations
  rw [← map_quad, ← map_quad, ← map_quad, ← map_cub, h.1, h.2.1, h.2.2.1, h.2.2.2, map_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem missing_pair {t a b c X Y Z : A} (h : Equations t a b c X Y Z)
    (Q : Ideal A) [Q.IsPrime] (he : 1+t^3 ∉ Q) (hb : b ∈ Q) (hc : c ∈ Q) :
    a ∈ Q := by
  have h2 : Y*c + t*Z*b = (1+t^3)*a^2 := sub_eq_zero.mp h.2.2.1
  have ha : (1+t^3)*a^2 ∈ Q := by
    rw [← h2]
    exact Q.add_mem (Q.mul_mem_left _ hc) (Q.mul_mem_left _ hb)
  exact (Ideal.IsPrime.mem_of_pow_mem ‹Q.IsPrime› 2)
    ((Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› ha).resolve_left he)

end Equations

section Charts
variable {R S : Type} [CommRing R] [IsRegularRing R] [CommRing S] [IsNoetherianRing S]
  [Algebra R S] [Algebra.HasGoingDown R S]
local notation "B" => MvPolynomial (Fin 3) R

/-- Local criterion specialized to three equations. -/
theorem regular_three (f : B →ₐ[R] S) (hf : Function.Surjective f) (Q : Ideal S) [Q.IsPrime]
    (x y z : B) (hx : f x = 0) (hy : f y = 0) (hz : f z = 0)
    (hjets : ∀ {F : Type} [Field F] (ρ : B →+* F),
      (∀ r, ρ r = 0 ↔ f r ∈ Q) → ∀ u v w : F,
      (∀ g : B →+* Jet F, (∀ r, (g r).fst = ρ r) →
        u*(g x).snd + v*(g y).snd + w*(g z).snd = 0) →
      u = 0 ∧ v = 0 ∧ w = 0) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let r : Fin 3 → B := ![x,y,z]
  have h : ∀ i, f (r i) = 0 := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  apply polynomial_presentation f hf Q r h
  refine transverse_of_jet _ _ (fun i ↦ ?_) ?_
  · change f (r i) ∈ Q
    rw [h]
    exact Q.zero_mem
  · intro F _ ρ hρ a ha i
    have hh := hjets ρ hρ (a 0) (a 1) (a 2) (by
      intro g hg
      have hsum := ha g hg
      rw [Fin.sum_univ_three] at hsum
      exact hsum)
    fin_cases i
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2

theorem regular_small (f : B →ₐ[R] S) (hf : Function.Surjective f) (Q : Ideal S) [Q.IsPrime]
    {t a b c X Y Z : B} (hm : Movable t a b c X Y Z)
    (h : Equations (f t) (f a) (f b) (f c) (f X) (f Y) (f Z))
    (he : 1 + (f t)^3 ∉ Q) (ha : f a ∉ Q) (hb : f b ∉ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  apply regular_three f hf Q (quad t a b c X Z) (quad t b c a Y X) (quad t c a b Z Y)
  · exact (map_quad f.toRingHom ..).trans h.1
  · exact (map_quad f.toRingHom ..).trans h.2.1
  · exact (map_quad f.toRingHom ..).trans h.2.2.1
  intro F _ ρ hρ u v w hu
  have he' : 1 + (ρ t)^3 ≠ 0 := by
    rw [← map_pow, ← map_one ρ, ← map_add]
    exact mt (hρ _).mp (by simpa using he)
  have h0 : quad (ρ t) (ρ a) (ρ b) (ρ c) (ρ X) (ρ Z) = 0 := by
    rw [← map_quad]
    apply (hρ _).mpr
    exact (show f (quad t a b c X Z) = 0 from (map_quad f.toRingHom ..).trans h.1).symm ▸ Q.zero_mem
  have h2 : quad (ρ t) (ρ c) (ρ a) (ρ b) (ρ Z) (ρ Y) = 0 := by
    rw [← map_quad]
    apply (hρ _).mpr
    exact (show f (quad t c a b Z Y) = 0 from (map_quad f.toRingHom ..).trans h.2.2.1).symm ▸ Q.zero_mem
  apply small_jacobian he' (mt (hρ a).mp ha) (mt (hρ b).mp hb) h0 h2
  intro dt dX dY dZ
  obtain ⟨ψ,hψ,ht,ha',hb',hc',hX,hY,hZ⟩ := hm ρ dt 0 0 0 dX dY dZ
  simpa only [map_quad,quad_snd,hψ,ht,ha',hb',hc',hX,hY,hZ] using hu ψ hψ

theorem regular_large (f : B →ₐ[R] S) (hf : Function.Surjective f) (Q : Ideal S) [Q.IsPrime]
    {t a b c X Y Z : B} (hm : Movable t a b c X Y Z)
    (h : Equations (f t) (f a) (f b) (f c) (f X) (f Y) (f Z))
    (ht : f t ∉ Q) (ha : f a ∈ Q) (hb : f b ∈ Q) (hc : f c ∈ Q) (hX : f X ∉ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  apply regular_three f hf Q (quad t a b c X Z) (quad t b c a Y X) (cub t a b c X Y Z)
  · exact (map_quad f.toRingHom ..).trans h.1
  · exact (map_quad f.toRingHom ..).trans h.2.1
  · exact (map_cub f.toRingHom ..).trans h.2.2.2
  intro F _ ρ hρ u v w hu
  apply large_jacobian (Y := ρ Y) (Z := ρ Z) (mt (hρ t).mp ht) (mt (hρ X).mp hX)
  intro da db dc dY dZ
  obtain ⟨ψ,hψ,ht',ha',hb',hc',hX',hY',hZ'⟩ := hm ρ 0 da db dc 0 dY dZ
  have e := hu ψ hψ
  simp only [map_quad, map_cub, quad_snd] at e
  rw [cub_snd _ _ _ _ _ _ _ ((hψ _).trans ((hρ _).mpr ha))
    ((hψ _).trans ((hρ _).mpr hb)) ((hψ _).trans ((hρ _).mpr hc))] at e
  simpa only [hψ,ht',ha',hb',hc',hX',hY',hZ',(hρ _).mpr ha,(hρ _).mpr hb,
    (hρ _).mpr hc] using e

theorem regular_off_six (f : B →ₐ[R] S) (hf : Function.Surjective f) (Q : Ideal S) [Q.IsPrime]
    {t a b c X Y Z : B} (hm : Movable t a b c X Y Z)
    (h : Equations (f t) (f a) (f b) (f c) (f X) (f Y) (f Z))
    (ht : f t ∉ Q) (he : 1 + (f t)^3 ∉ Q)
    (ho : ¬(f a ∈ Q ∧ f b ∈ Q ∧ f c ∈ Q ∧ f X ∈ Q ∧ f Y ∈ Q ∧ f Z ∈ Q)) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  by_cases ha : f a ∈ Q
  · by_cases hb : f b ∈ Q
    · have hc := missing_pair h.rotate.rotate Q he ha hb
      by_cases hX : f X ∈ Q
      · by_cases hY : f Y ∈ Q
        · exact regular_large f hf Q (Movable.rotate (Movable.rotate hm)) h.rotate.rotate ht hc ha hb
            (fun hZ ↦ ho ⟨ha,hb,hc,hX,hY,hZ⟩)
        · exact regular_large f hf Q hm.rotate h.rotate ht hb hc ha hY
      · exact regular_large f hf Q hm h ht ha hb hc hX
    · exact regular_small f hf Q hm.rotate h.rotate he hb
        (fun hc ↦ hb (missing_pair h.rotate Q he hc ha))
  · by_cases hb : f b ∈ Q
    · exact regular_small f hf Q (Movable.rotate (Movable.rotate hm)) h.rotate.rotate he
        (fun hc ↦ ha (missing_pair h Q he hb hc)) ha
    · exact regular_small f hf Q hm h he ha hb

end Charts
end FRegularity.PaperCharts

namespace FRegularity.PaperCharts
set_option maxHeartbeats 550000


open WeakLocus PaperAudit MvPolynomial

section OverField
variable {K : Type} [Field K] {t : K}
local notation "D" => MvPolynomial (Fin 3) K
local notation "G" => (interpolationAlgebra t)

theorem equations_fiber (s : K) :
    Equations (algebraMap K (interpolationAlgebra s) s) (fiberSmallGenerator s 0)
      (fiberSmallGenerator s 1) (fiberSmallGenerator s 2)
      (fiberLargeGenerator s 0) (fiberLargeGenerator s 1) (fiberLargeGenerator s 2) := by
  have h := cyclic_quadratic s
  have h' := fiber_cubic s
  simp only [map_pow, map_add, map_one] at h h'
  exact ⟨sub_eq_zero.mpr (h 0), sub_eq_zero.mpr (h 1),
    sub_eq_zero.mpr (h 2), sub_eq_zero.mpr h'⟩

theorem if_all_six (hg : Algebra.adjoin K (six t) = ⊤)
    (Q : Ideal G) [Q.IsPrime] (hs : ∀ i, fiberSmallGenerator t i ∈ Q)
    (hl : ∀ i, fiberLargeGenerator t i ∈ Q) : Q = (line t).asIdeal := by
  let π := Ideal.Quotient.mk Q
  let ι := algebraMap K G
  have hπ : ∀ z, π z = π (ι (coeff t z)) := by
    intro z
    refine Algebra.adjoin_induction (p := fun r _ ↦ π r = π (ι (coeff t r))) ?_ ?_ ?_ ?_
      (show z ∈ Algebra.adjoin K (six t) by simp [hg])
    · rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · have hz : coeff t (fiberSmallGenerator t i) = 0 := by
          change constantCoeff (fiberSmallPolynomial i) = (0:K)
          simp [fiberSmallPolynomial]
        rw [hz,map_zero,map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs i)
      · have hz : coeff t (fiberLargeGenerator t i) = 0 := by
          change constantCoeff (fiberLargePolynomial t i) = 0
          simp [fiberLargePolynomial]
        rw [hz,map_zero,map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hl i)
    · intro k
      rw [coeff_base]
    · intro x y _ _ hx hy
      simp only [map_add,hx,hy]
    · intro x y _ _ hx hy
      simp only [map_mul,hx,hy]
  have hm : (line t).asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective (coeff t)
    (fun a ↦ ⟨ι a, coeff_base t a⟩)
  apply (hm.eq_of_le Ideal.IsPrime.ne_top' ?_).symm
  intro z hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π z = 0
  rw [hπ,RingHom.mem_ker.mp hz,map_zero,map_zero]

theorem regular_over_field (ht : t ≠ 0) (he : 1 + t^3 ≠ 0)
    (hm : ParameterDirection t) (hg : Algebra.adjoin K (six t) = ⊤)
    (Q : Ideal G) [Q.IsPrime] (ho : Q ≠ (line t).asIdeal) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let g := MvPolynomial.aeval (R := K) (fiberLargeGenerator t)
  let : Algebra D G := g.toRingHom.toAlgebra
  have hK (z : K) : algebraMap D G (C z) = algebraMap K G z := MvPolynomial.aeval_C _ _
  have hX (i : Fin 3) : algebraMap D G (X i) = fiberLargeGenerator t i := MvPolynomial.aeval_X _ _
  have : Module.Finite D G := relative_finite he hg hK hX
  obtain ⟨p,hp⟩ := ExpChar.exists K
  have : IsNoetherianRing G := isNoetherianRing_of_fg
    ((Subalgebra.fg_iff_finiteType _).mpr (TightPlus.affine p (isUnit_iff_ne_zero.mpr ht)))
  obtain ⟨hd,hf⟩ := relative_data ht he hg hK hX
  let f := MvPolynomial.aeval (R := D) (fiberSmallGenerator t)
  have hk : f (C (C t)) = algebraMap K G t := (MvPolynomial.aeval_C _ _).trans (hK _)
  have hx (i : Fin 3) : f (C (X i)) = fiberLargeGenerator t i :=
    (MvPolynomial.aeval_C _ _).trans (hX _)
  have ha (i : Fin 3) : f (X i) = fiberSmallGenerator t i := MvPolynomial.aeval_X _ _
  apply regular_off_six f hf Q (movable_polynomial hm)
  · simp only [hk,hx,ha]
    exact equations_fiber t
  · rw [hk]
    exact fun h ↦ Ideal.IsPrime.ne_top' (Q.eq_top_of_isUnit_mem h
      ((isUnit_iff_ne_zero.mpr ht).map _))
  · rw [hk, ← map_pow, ← map_one (algebraMap K G), ← map_add]
    exact fun h ↦ Ideal.IsPrime.ne_top' (Q.eq_top_of_isUnit_mem h
      ((isUnit_iff_ne_zero.mpr he).map _))
  · simp only [ha,hx]
    rintro ⟨ha0,ha1,ha2,hx0,hx1,hx2⟩
    apply ho
    apply if_all_six hg
    · intro i
      fin_cases i
      · exact ha0
      · exact ha1
      · exact ha2
    · intro i
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2

end OverField

theorem generic_parameter_direction (p : ℕ) [Fact p.Prime] :
    ParameterDirection (interpolationGenericParameter p) := by
  let A := InterpolationCoefficientRing p
  have h : ParameterDirection (interpolationCoefficientParameter p) :=
    by
      intro F _ ρ dt
      exact ParameterDirection.localization (parameter_X (K := ZMod p))
        (S := A) (interpolationCoefficientPrime p).primeCompl ρ dt
  intro F _ ρ dt
  exact h.localization (S := InterpolationCoefficientFractionField p) (nonZeroDivisors A) ρ dt

theorem generic_eta_ne_zero (p : ℕ) [Fact p.Prime] :
    1 + interpolationGenericParameter p ^ 3 ≠ 0 := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let s := interpolationCoefficientParameter p
  have hm := interpolationCoefficientParameter_mem_maximalIdeal p
  have he : 1 + s ^ 3 ≠ 0 := by
    intro h
    have hc := congrArg (IsLocalRing.residue A) h
    have hs : IsLocalRing.residue A s = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hm
    simp [hs] at hc
  simpa only [map_add,map_pow,map_one,interpolationGenericParameter] using
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr he

/-- The actual generic fiber is regular at every prime other than its
positive-degree vertex. -/
theorem regular_away (p : ℕ) [Fact p.Prime]
    (Q : Ideal (interpolationAlgebra (interpolationGenericParameter p))) [Q.IsPrime]
    (ho : Q ≠ (line (interpolationGenericParameter p)).asIdeal) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let A := InterpolationCoefficientRing p
  let K := InterpolationCoefficientFractionField p
  let : IsLocalization.Away (interpolationCoefficientParameter p) K :=
    interpolationCoefficientFractionField_isLocalization p
  exact regular_over_field (interpolationGenericParameter_ne_zero p) (generic_eta_ne_zero p)
    (generic_parameter_direction p)
    (six_gen_generic (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p)
      (IsFractionRing.injective A K)) Q ho

end FRegularity.PaperCharts
