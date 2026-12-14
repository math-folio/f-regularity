module

public import FRegularity.Anticanonical.FRegPaperAntiLevel
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# No positive inverse level is principal at the generic vertex

This argument only uses that t is nonzero. A generator f=x^m g would
force all three erased restrictions of g nonzero by the twist-two
witness. Divisibility of (x Δ)^m then forces g to divide a polynomial
with nonzero constant term. But the positive part of the graded cone
lies in each of the edge ideals, and x is regular modulo the second.
-/
public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000

namespace FRegularity.PaperAnti
open MvPolynomial WeakLocus

variable {K : Type} [Field K]
local notation "S" => InterpolationPolynomialRing K
local notation "B[" t "]" => interpolationAlgebra t
local notation "J[" t "]" => Ideal.span (Set.range (fiberSmallGenerator t))
local notation "a[" t "]" => fiberSmallGenerator t 0
local notation "L[" t "," m "]" => level (J[t]) (a[t]) m

theorem erase_preserves_const (i : Fin 3) (f : S) :
    constantCoeff (fiberErase i f) = constantCoeff f := by
  have h : (constantCoeff : S →+* K).comp (fiberErase i).toRingHom = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro j
      by_cases hj : j = i
      · simp [hj]
      · simp [fiberErase_X_ne hj]
  exact DFunLike.congr_fun h f

theorem divides_delta_cleared {g s r : S} {m : ℕ} (hg : ∀ i, fiberErase i g ≠ 0)
    (h : s * interpolationDelta^m = g*r) : g ∣ s := by
  induction m generalizing r with
  | zero => exact ⟨r,by simpa using h⟩
  | succ m ih =>
    have her (i : Fin 3) : fiberErase i r = 0 := by
      have hz : fiberErase i (interpolationDelta : S) = 0 := by
        rw [interpolationDelta,prod_fin_three_cyclic _ i]
        simp
      have he := congrArg (fiberErase i) h
      rw [map_mul,map_pow,hz,zero_pow (Nat.succ_ne_zero m),mul_zero,map_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (hg i)
    obtain ⟨u,hu⟩ := fiber_delta_dvd_of_erase_zero her
    have hd : (interpolationDelta : S) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero j
    rw [hu,pow_succ,← mul_assoc,mul_comm (interpolationDelta : S) u,← mul_assoc] at h
    exact ih (mul_right_cancel₀ hd h)

theorem piece_sub_const {t : K} {f : S} (hf : f ∈ B[t]) (i : Fin 3) :
    f - homogeneousComponent 0 f ∈ interpolationIdeal t X i := by
  refine Submodule.iSup_induction (interpolationPiece t)
    (motive := fun f ↦ f - homogeneousComponent 0 f ∈ interpolationIdeal t X i) hf ?_ ?_ ?_
  · intro n f hn
    obtain ⟨h1,h2⟩ := mem_interpolationPiece.mp hn
    rw [homogeneousComponent_of_mem h1]
    split_ifs with he
    · simp
    · rw [sub_zero]
      exact Ideal.pow_le_self (show n ≠ 0 by omega) (h2 i)
  · simp
  · intro a b ha hb
    rw [map_add,add_sub_add_comm]
    exact Ideal.add_mem _ ha hb

theorem factor_const_zero {t : K} {g : S} {m : ℕ} (hm : 0 < m)
    (hg : X 0^m*g ∈ B[t]) : constantCoeff g = 0 := by
  have h := piece_sub_const hg 1
  rw [homogeneousComponent_zero,← constantCoeff_eq,map_mul,map_pow,constantCoeff_X,
    zero_pow hm.ne',zero_mul,map_zero,sub_zero] at h
  have hg' : g ∈ interpolationIdeal t X 1 :=
    pow_one (interpolationIdeal t (X (R := K)) 1) ▸
      power_last_cancel (t := t) (i := 1) (m := 1) (k := m) (f := g) (by rw [pow_one]; exact h)
  have hle : interpolationIdeal t X 1 ≤ RingHom.ker (constantCoeff : S →+* K) := by
    rw [interpolationIdeal,Ideal.span_le]
    rintro _ (rfl|h)
    · simp
    · rcases h with rfl
      simp [interpolationDifference]
  exact RingHom.mem_ker.mp (hle hg')

theorem localized_generator {R : Type*} [CommRing R] (M : Submonoid R)
    (E : Type*) [CommRing E] [Algebra R E] [IsLocalization M E] (I : Ideal R)
    (h : (I.map (algebraMap R E)).IsPrincipal) :
    ∃ f ∈ I, ∀ w ∈ I, ∃ s ∈ M, f ∣ s*w := by
  let P := I.map (algebraMap R E)
  let a := Submodule.IsPrincipal.generator P
  obtain ⟨⟨⟨f,hf⟩,d⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff M E).mp
    (show a ∈ P from Submodule.IsPrincipal.generator_mem P)
  change a * algebraMap R E d.val = algebraMap R E f at he
  refine ⟨f,hf,fun w hw ↦ ?_⟩
  have hw' : algebraMap R E w ∈ (Ideal.span {f}).map (algebraMap R E) := by
    rw [Ideal.map_span,Set.image_singleton,← he]
    rw [Ideal.mem_span_singleton]
    let hu := (IsLocalization.map_units E d).unit
    obtain ⟨r,hr⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd P).mp
      (Ideal.mem_map_of_mem (algebraMap R E) hw)
    refine ⟨↑hu⁻¹ * r,?_⟩
    change algebraMap R E w = a * (hu : E) * (↑hu⁻¹ * r)
    rw [← mul_assoc, mul_assoc a,Units.mul_inv,mul_one]
    exact hr
  obtain ⟨s,hs,he'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M E _ _).mp hw'
  exact ⟨s,hs,Ideal.mem_span_singleton.mp he'⟩

theorem level_nonprincipal {t : K} (ht : t ≠ 0)
    (M : Submonoid (B[t])) (E : Type*) [CommRing E] [Algebra (B[t]) E] [IsLocalization M E]
    (ho : ∀ s ∈ M, s.val.coeff 0 ≠ 0) {m : ℕ} (hm : 0 < m) :
    ¬ ((L[t,m]).map (algebraMap (B[t]) E)).IsPrincipal := by
  intro hp
  obtain ⟨f,hf,hgenerate⟩ := localized_generator M E _ hp
  obtain ⟨g,hfg,hg⟩ := factor_level hf
  obtain ⟨w,hw,_,G,hG,hGe⟩ := witness_all ht m
  obtain ⟨u,hu,v,hev⟩ := hgenerate w hw
  have hX : (X (R := K) (0:Fin 3))^m ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have hgu : u.val * G = g*v.val := by
    have h := congrArg (fun b : B[t] ↦ b.val) hev
    change u.val*w.val = f.val*v.val at h
    rw [hG,hfg,mul_left_comm, mul_assoc] at h
    exact mul_left_cancel₀ hX h
  have hge (i : Fin 3) : fiberErase i g ≠ 0 := by
    have he := congrArg (fiberErase i) hgu
    intro hz
    rw [map_mul,map_mul,hz,zero_mul] at he
    have hu' := (mul_eq_zero.mp he).resolve_right (hGe i)
    apply ho u hu
    change constantCoeff u.val = 0
    rw [← erase_preserves_const i,hu',map_zero]
  have ha : (a[t])^m ∈ L[t,m] := mem_level.mpr fun _ _ ↦ dvd_mul_right _ _
  obtain ⟨s,hs,r,her⟩ := hgenerate _ ha
  have hr : s.val * interpolationDelta^m = g*r.val := by
    have h := congrArg (fun b : B[t] ↦ b.val) her
    change s.val*(X 0 * interpolationDelta)^m = f.val * r.val at h
    rw [mul_pow,hfg,mul_left_comm, mul_assoc] at h
    exact mul_left_cancel₀ hX h
  obtain ⟨r₀,hr₀⟩ := divides_delta_cleared hge hr
  apply ho s hs
  change constantCoeff s.val = 0
  rw [hr₀,map_mul,factor_const_zero hm (hg 0),zero_mul]


theorem vertex_nonprincipal {t : K} (ht : t ≠ 0) {m : ℕ} (hm : 0 < m) :
    ¬ ((L[t,m]).map (algebraMap (B[t]) (Localization.AtPrime (line t).asIdeal))).IsPrincipal :=
  level_nonprincipal ht (line t).asIdeal.primeCompl (Localization.AtPrime (line t).asIdeal)
    (fun _ hs h ↦ hs (RingHom.mem_ker.mpr h)) hm

theorem generic_vertex_nonprincipal (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    let t := interpolationGenericParameter p
    ¬ ((L[t,m]).map (algebraMap (B[t]) (Localization.AtPrime (line t).asIdeal))).IsPrincipal :=
  vertex_nonprincipal (interpolationGenericParameter_ne_zero p) hm

end FRegularity.PaperAnti
