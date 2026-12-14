module

public import FRegularity.Completion.FRegPaperGradedDomain
public import FRegularity.Completion.FRegPaperCubicLift
public import FRegularity.Completion.FRegPaperCompletion
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# A marked coefficient ring in the completed cubic quotient
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperQuotientIso

open Excellence.DomainCompletion

theorem parameterPowerSeries {k R : Type*} [CommRing k] [CommRing R]
    (I : Ideal R) (g : k →+* R) {t : R} (ht : t ∈ I) :
    ∃ f : PowerSeries k →+* AdicCompletion I R,
      f PowerSeries.X = algebraMap R (AdicCompletion I R) t := by
  let v := MvPolynomial.eval₂Hom g (fun _ : Unit => t)
  have hv : MvPolynomial.idealOfVars Unit k ≤ I.comap v := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    simpa [v] using ht
  refine ⟨(completionMap _ I v hv).comp (MvPowerSeries.toAdicCompletion Unit k).toRingHom, ?_⟩
  change completionMap _ I v hv (MvPowerSeries.toAdicCompletion Unit k
    (MvPowerSeries.X (R := k) ())) = _
  rw [← MvPolynomial.coe_X, MvPowerSeries.toAdicCompletion_coe]
  exact (completionMap_algebraMap _ I v hv (MvPolynomial.X ())).trans (by simp [v])

section Local
variable {k S : Type*} [Field k] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
variable [Algebra (PowerSeries k) S]
local notation "V" => PowerSeries k
local notation "π" => (PowerSeries.X : V)

theorem cubic_of_local_reduction {K : Ideal S} {x : S}
    (ht : algebraMap V S π ∈ IsLocalRing.maximalIdeal S)
    (hx : x^3 ∈ K)
    (hs : ∀ n : ℕ, algebraMap V S π ^ n * x^2 ∉ K)
    (hsp : ∀ y : S, ∃ a b c : ℕ, y - (a + b * x + c * x^2) ∈
      K ⊔ Ideal.span {algebraMap V S π}) :
    CubicPresentation V (S ⧸ K) (Ideal.Quotient.mk K x) := by
  have hle : (Ideal.span {π}).map (algebraMap V S) ≤ IsLocalRing.maximalIdeal S := by
    rwa [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  let : IsHausdorff (Ideal.span {π}) (S ⧸ K) := IsHausdorff.of_map hle
  apply cubic_presentation_of_reduction
  · rwa [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  · intro n
    rw [← Ideal.Quotient.mk_algebraMap, ← map_pow (Ideal.Quotient.mk K),
      ← map_pow (Ideal.Quotient.mk K), ← map_mul,
      Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hs n
  · intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a,b,c,hz⟩ := hsp z
    obtain ⟨s,hs',u,hu,hsu⟩ := Submodule.mem_sup.mp hz
    refine ⟨a,b,c,?_⟩
    have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk K) hu
    rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.mk_algebraMap] at h
    have w := congrArg (Ideal.Quotient.mk K) hsu
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hs', zero_add] at w
    rw [w] at h
    simpa only [map_sub, map_add, map_natCast, map_mul, map_pow] using h

end Local
end FRegularity.PaperQuotientIso

#print axioms FRegularity.PaperQuotientIso.parameterPowerSeries
#print axioms FRegularity.PaperQuotientIso.cubic_of_local_reduction

namespace FRegularity.PaperQuotientIso

open PaperCompletion IsLocalRing AdicCompletion

section Roots

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {I : Ideal R} {x t : R}

theorem cubic_line_of_kernel (f : R →+* A)
    (hs : ∀ a : A, f (algebraMap A R a) = a)
    (hx3 : x^3 ∈ I) (hcol : ∀ y, x^2*y ∈ I → y ∈ RingHom.ker f)
    (hg : ∀ y : R, ∃ a b c : A,
      y - (algebraMap A R a + algebraMap A R b * x + algebraMap A R c * x^2) ∈ I) :
    RingHom.ker f = I ⊔ Ideal.span {x} := by
  have hf : I ≤ RingHom.ker f := fun y hy => hcol y (I.mul_mem_left (x^2) hy)
  have hx : f x = 0 := hcol x (by rwa [← pow_succ])
  refine le_antisymm ?_ (sup_le hf ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  intro y hy
  obtain ⟨a,b,c,hr⟩ := hg y
  have ha := RingHom.mem_ker.mp (hf hr)
  have ha0 : a = 0 := by
    simpa [RingHom.mem_ker.mp hy, hs, hx] using ha
  rw [ha0, _root_.map_zero, zero_add] at hr
  exact Submodule.mem_sup.mpr ⟨_,hr,algebraMap A R b * x + algebraMap A R c * x^2,
    Ideal.mem_span_singleton.mpr
    ⟨algebraMap A R b + algebraMap A R c * x, by ring⟩, sub_add_cancel _ _⟩

theorem cubic_natural_residues (u : A)
    (ht : algebraMap A R u = t)
    (ha : ∀ a : A, ∃ n : ℕ, a - n ∈ Ideal.span {u})
    (hg : ∀ y : R, ∃ a b c : A,
      y - (algebraMap A R a + algebraMap A R b * x + algebraMap A R c * x^2) ∈ I) :
    ∀ y : R, ∃ a b c : ℕ, y - (a + b*x + c*x^2) ∈ I ⊔ Ideal.span {t} := by
  have melt (a : A) : ∃ n : ℕ, algebraMap A R a - n ∈ Ideal.span {t} := by
    obtain ⟨n,hn⟩ := ha a
    have hm := Ideal.mem_map_of_mem (algebraMap A R) hn
    rw [Ideal.map_span, Set.image_singleton, ht, map_sub, map_natCast] at hm
    exact ⟨n,hm⟩
  intro y
  obtain ⟨a,b,c,hh⟩ := hg y
  obtain ⟨i,hi⟩ := melt a
  obtain ⟨j,hj⟩ := melt b
  obtain ⟨k,hk⟩ := melt c
  let M : Ideal R := Ideal.span {t}
  refine ⟨i,j,k,Submodule.mem_sup.mpr ⟨_,hh,_,M.add_mem
    (M.add_mem hi (M.mul_mem_right x hj)) (M.mul_mem_right (x^2) hk),?_⟩⟩
  ring

end Roots

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
local notation "T" => Hat R

private theorem complete_residue_cover (K : Ideal R) (h : maximalIdeal R ≤ K.radical)
    (y : T) : ∃ v : R, y - algebraMap R T v ∈ K.map (algebraMap R T) := by
  let M := maximalIdeal R
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h M.fg_of_isNoetherianRing
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (evalₐ M n y)
  refine ⟨v, Ideal.map_mono hn ?_⟩
  rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (I := maximalIdeal R)
      (maximalIdeal R).fg_of_isNoetherianRing]
  change eval M R n (y - algebraMap R T v) = 0
  let E := Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (M ^ n))
  apply E.injective
  change evalₐ M n (y - AdicCompletion.of M R v) = E 0
  rw [map_sub, AdicCompletion.evalₐ_of, hv, sub_self, _root_.map_zero]

theorem complete_natural_residues {I : Ideal R} {t x : R}
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hg : ∀ y : R, ∃ a b c : ℕ, y - (a + b*x + c*x^2) ∈ I ⊔ Ideal.span {t}) :
    let f := algebraMap R T
    ∀ y : T, ∃ a b c : ℕ, y - (a + b*f x + c*f x^2) ∈
      I.map f ⊔ Ideal.span {f t} := by
  intro f y
  obtain ⟨v,hv⟩ := complete_residue_cover _ hr y
  obtain ⟨a,b,c,h⟩ := hg v
  have hw := Ideal.mem_map_of_mem f h
  rw [map_sub, map_add, map_add, map_mul, map_mul, map_pow, map_natCast, map_natCast,
    map_natCast] at hw
  refine ⟨a,b,c,?_⟩
  have hsum := Ideal.add_mem _ hv hw
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at hsum
  simpa only [f, sub_add_sub_cancel] using hsum

variable (k : Type*) [Field k]

/-- Exact completed coefficient line and cubic thickening, with both
the coefficient parameter and the cubic generator marked. -/
@[expose] def CompletedCubic (I P : Ideal R) (t x : R) : Prop :=
  let f := algebraMap R T
  let L := I.map f
  let N := P.map f
  ∃ g : PowerSeries k →+* T, g PowerSeries.X = f t ∧
    letI := g.toAlgebra
    (∃ e : (Polynomial (PowerSeries k) ⧸ cubicIdeal (PowerSeries k)) ≃ₐ[PowerSeries k] (T ⧸ L),
      e (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk L (f x)) ∧
    Nonempty (PowerSeries k ≃ₐ[PowerSeries k] (T ⧸ N)) ∧ N.IsPrime ∧
    L.radical = N ∧ L.IsPrimary ∧ ringKrullDim (T ⧸ N) = 1

theorem completed_cubic_of_data (g : k →+* R) {I P : Ideal R} {t x : R}
    (ht : t ∈ maximalIdeal R)
    (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical)
    (hx : x^3 ∈ I) (hs : ∀ n : ℕ, t^n*x^2 ∉ I)
    (hg : ∀ y : R, ∃ a b c : ℕ, y - (a + b*x + c*x^2) ∈ I ⊔ Ideal.span {t})
    (hp : P = I ⊔ Ideal.span {x}) :
    CompletedCubic k I P t x := by
  let f := algebraMap R T
  let := hat_flat (R := R)
  obtain ⟨h,hπ⟩ := parameterPowerSeries _ g ht
  let := h.toAlgebra
  have he : algebraMap (PowerSeries k) T PowerSeries.X = f t := hπ
  have hc : CubicPresentation (PowerSeries k) (T ⧸ I.map f) (Ideal.Quotient.mk (I.map f) (f x)) := by
    apply cubic_of_local_reduction
    · rw [he]
      exact fun hu => ht (isUnit_of_map_unit f _ hu)
    · rw [← map_pow]
      exact Ideal.mem_map_of_mem f hx
    · intro n
      rw [he, ← map_pow, ← map_pow, ← map_mul, mem_map_iff]
      exact hs n
    · rw [he]
      exact complete_natural_residues hr hg
  have hP : P.map f = I.map f ⊔ Ideal.span {f x} := by
    rw [hp, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  obtain ⟨⟨e⟩, hprime, heq, hpr⟩ := hc.primary hP
  exact ⟨h,hπ,hc.marked,⟨e⟩,hprime,heq,hpr,
    (ringKrullDim_eq_of_ringEquiv e.toRingEquiv.symm).trans
      (IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries k))⟩

end FRegularity.PaperQuotientIso

#print axioms FRegularity.PaperQuotientIso.completed_cubic_of_data
#print axioms FRegularity.PaperQuotientIso.cubic_natural_residues
#print axioms FRegularity.PaperQuotientIso.cubic_line_of_kernel
