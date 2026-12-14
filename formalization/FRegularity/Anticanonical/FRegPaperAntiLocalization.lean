module

public import FRegularity.Anticanonical.FRegPaperAntiAlgebra
public import Mathlib.Data.Fintype.Pi

/-!
# The inverse divisorial algebra commutes with localization

For the finitely generated ideal given by g, clear denominators on
the finitely many generator words of length n, and then on the finite
support of the polynomial. No Noetherianity of the tower is assumed.
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000

namespace FRegularity.PaperAnti
open Polynomial
variable {R E ι : Type*} [CommRing R] [CommRing E] [Algebra R E]
local notation "φ" => algebraMap R E
local notation "I[" g "]" => Ideal.span (Set.range g)

theorem map_mem_level (g : ι → R) (a : R) {n : ℕ} {x : R}
    (hx : x ∈ level (I[g]) a n) :
    φ x ∈ level ((I[g]).map φ) (φ a) n := by
  rw [Ideal.map_span,← Set.range_comp,level_span]
  intro v
  have h := map_dvd φ (level_span.mp hx v)
  rw [map_pow,map_mul,map_prod] at h
  exact h

theorem localize_level [Fintype ι] (M : Submonoid R) (E : Type*) [CommRing E] [Algebra R E]
    [IsLocalization M E] (g : ι → R) (a : R) (n : ℕ) :
    (level (I[g]) a n).map (algebraMap R E) =
      level ((I[g]).map (algebraMap R E)) (algebraMap R E a) n := by
  classical
  let F := algebraMap R E
  let J := level ((I[g]).map F) (F a) n
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun _ hx ↦ map_mem_level g a hx))
  intro z hz
  obtain ⟨⟨x,d⟩,he⟩ := IsLocalization.surj M z
  change z * F d.val = F x at he
  have hx : F x ∈ J := he ▸ J.mul_mem_right (F d.val) hz
  have hc (v : Fin n → ι) : ∃ s ∈ M, a^n ∣ s * (x * ∏ i, g (v i)) := by
    have hx' := hx
    unfold J at hx'
    rw [Ideal.map_span,← Set.range_comp,level_span] at hx'
    have hi : F (x * ∏ i, g (v i)) ∈ (Ideal.span {a^n}).map F := by
      rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton,map_mul,map_prod,map_pow]
      exact hx' v
    obtain ⟨s,hs,he'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M E _ _).mp hi
    exact ⟨s,hs,Ideal.mem_span_singleton.mp he'⟩
  choose u hu hd using hc
  apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units E d)).mp
  rw [mul_comm,he]
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff M E _ _).mpr
  refine ⟨∏ v, u v, M.prod_mem (fun _ _ ↦ hu _),level_span.mpr fun v ↦ ?_⟩
  rw [mul_assoc]
  exact dvd_trans (hd v) (mul_dvd_mul_right (Finset.dvd_prod_of_mem u (Finset.mem_univ v)) _)

noncomputable def inverseMap (E : Type*) [CommRing E] [Algebra R E]
    (g : ι → R) (a : R) :
    inverseRing (I[g]) a →+* inverseRing ((I[g]).map (algebraMap R E)) (algebraMap R E a) :=
  ((mapRingHom (algebraMap R E)).comp (inverseRing (I[g]) a).val.toRingHom).codRestrict _
    (by
      intro p n
      change (p.val.map (algebraMap R E)).coeff n ∈ _
      rw [coeff_map]
      exact map_mem_level g a (p.property n))

theorem inverseMap_base (g : ι → R) (a r : R) :
    inverseMap E g a (algebraMap R (inverseRing (I[g]) a) r) =
      algebraMap E (inverseRing ((I[g]).map φ) (φ a)) (φ r) := by
  apply Subtype.ext
  change (C r).map φ = C (φ r)
  exact map_C φ

section Localization
variable [Fintype ι] (M : Submonoid R) (E : Type*) [CommRing E] [Algebra R E]
    [IsLocalization M E] (g : ι → R) (a : R)
local notation "F" => algebraMap R E
local notation "U" => inverseRing (I[g]) a
local notation "V" => inverseRing (Ideal.map F (I[g])) (F a)
include M

theorem inverseMap_surj (p : V) :
    ∃ f : U, ∃ s ∈ M, p.val * C (F s) = f.val.map F := by
  classical
  have hc (n : ℕ) :
      ∃ y : (level (I[g]) a n) × M, p.val.coeff n * F y.2 = F y.1 := by
    apply (IsLocalization.mem_map_algebraMap_iff M E).mp
    rw [localize_level M E]
    exact p.property n
  choose y hy using hc
  let d (n : ℕ) := (y n).2.val
  let s : R := ∏ n ∈ p.val.support, d n
  have hs : s ∈ M := M.prod_mem (fun i _ ↦ (y i).2.property)
  have hc' (n : ℕ) : ∃ u : R, n ∈ p.val.support → s = d n * u := by
    by_cases h : n ∈ p.val.support
    · obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem d h
      exact ⟨u,fun _ ↦ hu⟩
    · exact ⟨0, fun hn ↦ (h hn).elim⟩
  choose u hu using hc'
  let v (n : ℕ) := term (I[g]) a n ((y n).1.val * u n)
    (Ideal.mul_mem_right (u n) _ (y n).1.property)
  refine ⟨∑ n ∈ p.val.support, v n,s,hs,?_⟩
  change p.val * C (F s) = mapRingHom F ((U).val (∑ n ∈ p.val.support, v n))
  rw [map_sum,map_sum]
  calc
    _ = (p.val.sum fun n x ↦ monomial n x) * C (F s) := by rw [sum_monomial_eq]
    _ = _ := by
      rw [sum_def, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      change monomial i (p.val.coeff i) * C (F s) =
        (monomial i ((y i).1.val * u i)).map F
      rw [mul_comm (monomial i _),C_mul_monomial,map_monomial,hu i hi,map_mul F,
        mul_comm (F (d i) * _),← mul_assoc,show d i = (y i).2.val from rfl,hy i,map_mul F]

theorem inverseMap_localization (hi : Function.Injective F) :
    ∃ _ : Algebra U V, IsLocalization (M.map (algebraMap R U)) V := by
  let H := inverseMap E g a
  let : Algebra U V := H.toAlgebra
  refine ⟨inferInstance,⟨⟨?_,?_,?_⟩⟩⟩
  · rintro ⟨_,s,hs,rfl⟩
    change IsUnit (inverseMap E g a (algebraMap R U s))
    rw [inverseMap_base]
    exact (IsLocalization.map_units E (⟨s,hs⟩ : M)).map (algebraMap E V)
  · intro p
    obtain ⟨f,s,hs,he⟩ := inverseMap_surj M E g a p
    refine ⟨⟨f,⟨_,s,hs,rfl⟩⟩,?_⟩
    change p * inverseMap E g a (algebraMap R U s) = inverseMap E g a f
    rw [inverseMap_base]
    exact Subtype.ext he
  · intro p q e
    have he : p.val.map F = q.val.map F := congrArg Subtype.val e
    have h : p = q := Subtype.ext (map_injective F hi he)
    exact ⟨1,by rw [h]⟩

end Localization
end FRegularity.PaperAnti
