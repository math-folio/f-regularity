module

public import FRegularity.Affine.WeakFLocusHochster1ad3

/-! The cubic relation and three-term quotient representatives for the interpolation algebra. -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperAudit

open MvPolynomial
variable {A : Type*} [CommRing A]

theorem fiber_cubic (t : A) :
    fiberLargeGenerator t 0 * fiberLargeGenerator t 1 * fiberLargeGenerator t 2 +
      algebraMap A (interpolationAlgebra t) t *
        (fiberLargeGenerator t 0 ^ 2 * fiberSmallGenerator t 0 +
         fiberLargeGenerator t 1 ^ 2 * fiberSmallGenerator t 1 +
         fiberLargeGenerator t 2 ^ 2 * fiberSmallGenerator t 2) =
      algebraMap A (interpolationAlgebra t) ((1+t^3)^2) *
        (fiberSmallGenerator t 0 * fiberSmallGenerator t 1 * fiberSmallGenerator t 2) := by
  apply Subtype.ext
  change fiberLargePolynomial t 0 * fiberLargePolynomial t 1 * fiberLargePolynomial t 2 +
      C t * (fiberLargePolynomial t 0 ^ 2 * fiberSmallPolynomial 0 +
         fiberLargePolynomial t 1 ^ 2 * fiberSmallPolynomial 1 +
         fiberLargePolynomial t 2 ^ 2 * fiberSmallPolynomial 2) =
      C ((1+t^3)^2) * (fiberSmallPolynomial 0 * fiberSmallPolynomial 1 * fiberSmallPolynomial 2)
  simp only [fiberLargePolynomial, fiberSmallPolynomial, interpolationDelta, Fin.prod_univ_three,
    show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, map_pow, map_add, map_one]
  ring

theorem fiber_class_cube_zero (t : A) :
    (Ideal.Quotient.mk (fiberIdeal t) (fiberLargeGenerator t 0)) ^ 3 = 0 := by
  let f := Ideal.Quotient.mk (fiberIdeal t)
  have hs (i : Fin 3) : f (fiberSmallGenerator t i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (fiberSmallGenerator_mem_ideal t i)
  have h01 : f (fiberLargeGenerator t 0) = f (fiberLargeGenerator t 1) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (fiberDifferenceOne_mem_ideal t)
  have h12 : f (fiberLargeGenerator t 1) = f (fiberLargeGenerator t 2) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (fiberDifferenceTwo_mem_ideal t)
  have h := congrArg f (fiber_cubic t)
  simp only [map_add, map_mul, map_pow, hs, mul_zero, add_zero, h12, h01] at h
  change (f (fiberLargeGenerator t 0)) ^ 3 = 0
  rw [h01, h12, pow_succ, pow_succ, pow_one]
  exact h


theorem three_term_of_adjoin_single {B : Type*} [CommRing B] [Algebra A B]
    (x : B) (hx : x^3 = 0) (hg : Algebra.adjoin A {x} = ⊤) (z : B) :
    ∃ a b c : A, z = algebraMap A B a + algebraMap A B b * x + algebraMap A B c * x^2 := by
  let S : Subalgebra A B := {
    carrier := {y | ∃ a b c : A,
      y = algebraMap A B a + algebraMap A B b * x + algebraMap A B c * x^2}
    mul_mem' := by
      rintro u v ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
      refine ⟨a*d, a*e+b*d, a*f+b*e+c*d, ?_⟩
      simp only [map_add, map_mul]
      have h4 : x^4 = 0 := by rw [show 4 = 3+1 by rfl, pow_succ, hx, zero_mul]
      calc
        _ = (algebraMap A B a * algebraMap A B d +
            (algebraMap A B a * algebraMap A B e + algebraMap A B b * algebraMap A B d) * x +
            (algebraMap A B a * algebraMap A B f + algebraMap A B b * algebraMap A B e +
              algebraMap A B c * algebraMap A B d) * x^2) + (algebraMap A B b * algebraMap A B f +
            algebraMap A B c * algebraMap A B e) * x^3 +
            (algebraMap A B c * algebraMap A B f) * x^4 := by ring
        _ = _ := by simp [hx, h4]
    add_mem' := by
      rintro u v ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
      exact ⟨a+d,b+e,c+f, by simp only [map_add]; ring⟩
    algebraMap_mem' := fun a ↦ ⟨a,0,0,by simp⟩
    zero_mem' := ⟨0,0,0,by simp⟩
    one_mem' := ⟨1,0,0,by simp⟩
  }
  have h : Algebra.adjoin A {x} ≤ S :=
    Algebra.adjoin_le (by simp only [Set.singleton_subset_iff]; exact ⟨0,1,0,by simp⟩)
  exact h (hg.symm ▸ (by simp : z ∈ (⊤ : Subalgebra A B)) : z ∈ Algebra.adjoin A {x})


@[expose] noncomputable def six (t : A) : Set (interpolationAlgebra t) :=
  Set.range (fiberSmallGenerator t) ∪ Set.range (fiberLargeGenerator t)

theorem six_gen_local [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] {t : A} (ht : t ≠ 0)
    (hm : t ∈ IsLocalRing.maximalIdeal A) : Algebra.adjoin A (six t) = ⊤ := by
  apply (Subalgebra.map_injective (f := (interpolationAlgebra t).val) Subtype.val_injective)
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  calc
    _ = Algebra.adjoin A (Set.range (fiberSmallPolynomial (K := A)) ∪ Set.range (fiberLargePolynomial t)) := by
      simp only [six, Set.image_union, ← Set.range_comp]
      rfl
    _ = _ := (interpolationAlgebra_eq_adjoin ht hm).symm

theorem six_gen_generic {A₀ : Type} [CommRing A₀] [IsDomain A₀] [IsNoetherianRing A₀] [IsLocalRing A₀] {t : A₀}
    (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A₀)
    {K : Type} [Field K] [Algebra A₀ K] [IsLocalization.Away t K]
    (hφ : Function.Injective (algebraMap A₀ K)) :
    Algebra.adjoin K (six (algebraMap A₀ K t)) = ⊤ := by
  let B := interpolationAlgebra t
  let C := interpolationAlgebra (algebraMap A₀ K t)
  let F := interpolationBaseChange (algebraMap A₀ K) t
  let D := Algebra.adjoin K (six (algebraMap A₀ K t))
  apply top_unique
  intro z _
  change z ∈ D
  obtain ⟨s,a,ha⟩ := WeakLocus.clearAlgebra (Submonoid.powers t) t hφ z
  have haD : F a ∈ D := by
    refine Algebra.adjoin_induction (p := fun r _ ↦ F r ∈ D) ?_ ?_ ?_ ?_
      ((six_gen_local ht hm).symm ▸ (show a ∈ (⊤ : Subalgebra A₀ B) by simp))
    · rintro r (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact (interpolationBaseChange_small (algebraMap A₀ K) t i).symm ▸
          Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩ : fiberSmallGenerator (algebraMap A₀ K t) i ∈ six _)
      · exact (interpolationBaseChange_large (algebraMap A₀ K) t i).symm ▸
          Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩ : fiberLargeGenerator (algebraMap A₀ K t) i ∈ six _)
    · intro b
      rw [show F (algebraMap A₀ B b) = algebraMap K C (algebraMap A₀ K b) from
        interpolationBaseChange_algebraMap (algebraMap A₀ K) t b]
      exact D.algebraMap_mem _
    · intro b c _ _ hb hc
      rw [map_add F]
      exact D.add_mem hb hc
    · intro b c _ _ hb hc
      rw [map_mul F]
      exact D.mul_mem hb hc
  have hs : algebraMap A₀ K (s : A₀) ≠ 0 := (IsLocalization.map_units K s).ne_zero
  have hh := D.mul_mem (D.algebraMap_mem ((algebraMap A₀ K (s : A₀))⁻¹)) haD
  change F a = algebraMap K C (algebraMap A₀ K (s : A₀)) * z at ha
  rwa [ha, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul] at hh

theorem fiber_three_terms_of_six (t : A) (hg : Algebra.adjoin A (six t) = ⊤)
    (z : interpolationAlgebra t ⧸ fiberIdeal t) :
    ∃ a b c : A, z = algebraMap A _ a + algebraMap A _ b *
      Ideal.Quotient.mk (fiberIdeal t) (fiberLargeGenerator t 0) +
        algebraMap A _ c * (Ideal.Quotient.mk (fiberIdeal t) (fiberLargeGenerator t 0))^2 := by
  let q := Ideal.Quotient.mkₐ A (fiberIdeal t)
  let x := q (fiberLargeGenerator t 0)
  change ∃ a b c : A, z = algebraMap A _ a + algebraMap A _ b * x + algebraMap A _ c * x^2
  refine three_term_of_adjoin_single x (fiber_class_cube_zero t) ?_ z
  have htop : Subalgebra.map q (⊤ : Subalgebra A (interpolationAlgebra t)) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective A (fiberIdeal t) y
    exact ⟨r, by simp, rfl⟩
  rw [← hg, AlgHom.map_adjoin] at htop
  apply top_unique
  rw [← htop]
  apply Algebra.adjoin_le
  rintro y ⟨r, hr, rfl⟩
  have hs (i : Fin 3) : q (fiberSmallGenerator t i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (fiberSmallGenerator_mem_ideal t i)
  have h01 : q (fiberLargeGenerator t 0) = q (fiberLargeGenerator t 1) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (fiberDifferenceOne_mem_ideal t)
  have h12 : q (fiberLargeGenerator t 1) = q (fiberLargeGenerator t 2) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (fiberDifferenceTwo_mem_ideal t)
  rcases hr with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [hs]
    exact (Algebra.adjoin A {x}).zero_mem
  · have hx : x ∈ Algebra.adjoin A {x} := Algebra.subset_adjoin (Set.mem_singleton x)
    fin_cases i
    · exact hx
    · exact h01 ▸ hx
    · exact (h01.trans h12) ▸ hx


end FRegularity.PaperAudit
