module

public import FRegularity.Anticanonical.FRegPaperAntiEdges
public import FRegularity.Anticanonical.FRegPaperAntiAlgebra
public import FRegularity.Affine.WeakFLocusLine1ad3

/-!
# The concrete inverse divisorial tower is not Noetherian at the vertex

The nth component is (a^n : (a,b,c)^n). Every element has zero
restriction on all three edges in cone degree n. In cone degree n+2 we
produce an element with nonzero restriction at y=0. The functionals
testing these degree-(n+2) restrictions separate an infinite sequence
of ideals even after localization at the generic vertex.
-/
public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

namespace FRegularity.PaperAnti
open MvPolynomial WeakLocus

variable {K : Type} [Field K]
local notation "S" => InterpolationPolynomialRing K
local notation "B[" t "]" => interpolationAlgebra t
local notation "J[" t "]" => Ideal.span (Set.range (fiberSmallGenerator t))
local notation "a[" t "]" => fiberSmallGenerator t 0
local notation "L[" t "," m "]" => level (J[t]) (a[t]) m

theorem component_piece {t : K} {f : S} (hf : f ∈ B[t]) (m : ℕ) :
    homogeneousComponent (4*m) f ∈ interpolationPiece t m := by
  change f ∈ Submodule.comap (homogeneousComponent (4*m)) (interpolationPiece t m)
  apply (show (⨆ n, interpolationPiece t n) ≤ _ from iSup_le fun n ↦ ?_) hf
  intro g hg
  rw [Submodule.mem_comap, homogeneousComponent_of_mem (mem_interpolationPiece.mp hg).1]
  split_ifs with h
  · rwa [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h]
  · exact Submodule.zero_mem _

theorem power_last_cancel {t : K} {i : Fin 3} {f : S} {k m : ℕ}
    (h : X (i+1+1)^k*f ∈ interpolationIdeal t X i ^ m) :
    f ∈ interpolationIdeal t X i ^ m := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (fiber_last_cancel h)

theorem cross {t : K} {m : ℕ} {f : B[t]} (hf : f ∈ L[t,m]) (i : Fin 3) :
    ∃ q : B[t], f.val*X i^m = X 0^m*q.val := by
  have h := mem_level.mp hf ((fiberSmallGenerator t i)^m)
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) m)
  obtain ⟨q,hq⟩ := h
  refine ⟨q,?_⟩
  have e := congrArg (fun y : B[t] ↦ y.val) hq
  change f.val*(X i * interpolationDelta)^m = (X 0 * interpolationDelta)^m*q.val at e
  have hd : (interpolationDelta : S) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero j
  rw [mul_pow,mul_pow,← mul_assoc,mul_right_comm (X 0 ^ m)] at e
  exact mul_right_cancel₀ (pow_ne_zero m hd) e

theorem factor_level {t : K} {m : ℕ} {f : B[t]} (hf : f ∈ L[t,m]) :
    ∃ g : S, f.val = X 0^m*g ∧ ∀ i : Fin 3, X i^m*g ∈ B[t] := by
  have hp : Prime (X (R := K) (0 : Fin 3)) := MvPolynomial.prime_X
  obtain ⟨u,hu⟩ := cross hf 1
  have hy : ¬ (X (R := K) (0 : Fin 3)) ∣ X 1^m :=
    fun e ↦ (show ¬ (X (R := K) (0 : Fin 3)) ∣ X 1 by simp) (hp.dvd_of_dvd_pow e)
  obtain ⟨g,hg⟩ := hp.pow_dvd_of_dvd_mul_right m hy ⟨u.val,hu⟩
  refine ⟨g,hg,fun i ↦ ?_⟩
  obtain ⟨q,hq⟩ := cross hf i
  rw [hg,mul_assoc,mul_comm g] at hq
  rw [mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) hq]
  exact q.property

theorem diagonal_edge {t : K} {m : ℕ} {f : B[t]} (ht : ((-t)^m)^3 ≠ 1)
    (hf : f ∈ L[t,m]) (i : Fin 3) : fiberErase i (homogeneousComponent (4*m) f.val) = 0 := by
  obtain ⟨g,hg,hX⟩ := factor_level hf
  have hG : homogeneousComponent (3*m) g ∈ genericFiberPiece t 0 m := by
    rw [mem_genericFiberPiece,zero_add]
    refine ⟨homogeneousComponent_isHomogeneous _ _,fun j ↦ ?_⟩
    have h := (mem_interpolationPiece.mp (component_piece (hX (j+1+1)) m)).2 j
    rw [show 4*m = m+3*m by omega,
      fiber_homogeneousComponent_mul (isHomogeneous_X_pow _ _)] at h
    exact power_last_cancel h
  rw [hg,show 4*m = m+3*m by omega,
    fiber_homogeneousComponent_mul (isHomogeneous_X_pow _ _),map_mul,zero_edge ht hG i,mul_zero]

theorem witness_all {t : K} (ht : t ≠ 0) (m : ℕ) :
    ∃ w : B[t], w ∈ L[t,m] ∧ w.val.IsHomogeneous (4*(m+2)) ∧
      ∃ g : S, w.val = X 0^m*g ∧ ∀ i, fiberErase i g ≠ 0 := by
  obtain ⟨g,hg,hge⟩ := twist_two ht (m+2)
  obtain ⟨hg1,hg2⟩ := mem_genericFiberPiece.mp hg
  have hpiece {u : S} (hu : u.IsHomogeneous m) : u*g ∈ interpolationPiece t (m+2) := by
    rw [mem_interpolationPiece]
    refine ⟨?_,fun j ↦ Ideal.mul_mem_left _ _ (hg2 j)⟩
    rw [show 4*(m+2) = m+(2+3*(m+2)) by omega]
    exact hu.mul hg1
  have hp := hpiece (isHomogeneous_X_pow 0 m)
  let w : B[t] := ⟨_,mem_interpolationAlgebra_of_piece hp⟩
  refine ⟨w,?_,(mem_interpolationPiece.mp hp).1,g,rfl,hge⟩
  · rw [level_span]
    intro v
    let z : S := ∏ i, X (v i)
    have hz : z.IsHomogeneous m := by
      simpa [z] using IsHomogeneous.prod Finset.univ (fun i ↦ X (R := K) (v i))
        (fun _ ↦ 1) (fun i _ ↦ isHomogeneous_X K (v i))
    refine ⟨⟨z*g,mem_interpolationAlgebra_of_piece (hpiece hz)⟩,Subtype.ext ?_⟩
    change X 0 ^ m * g * ((B[t]).val (∏ i, fiberSmallGenerator t (v i))) =
      (X 0 * interpolationDelta)^m * (z*g)
    rw [map_prod]
    change X 0 ^ m * g * (∏ i, (X (v i) * interpolationDelta)) =
      (X 0 * interpolationDelta)^m * (z*g)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    unfold z
    ring

theorem witness {t : K} (ht : t ≠ 0) (m : ℕ) :
    ∃ w : B[t], w ∈ L[t,m] ∧ w.val.IsHomogeneous (4*(m+2)) ∧ fiberErase 1 w.val ≠ 0 := by
  obtain ⟨w,hw,hdeg,g,hg,hge⟩ := witness_all ht m
  refine ⟨w,hw,hdeg,?_⟩
  rw [hg,map_mul,map_pow,fiberErase_X_ne (show (0:Fin 3) ≠ 1 by decide)]
  exact mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (hge 1)

@[expose] noncomputable def edgeProbe (t : K) (m : ℕ) : B[t] →+ InterpolationPolynomialRing K where
  toFun f := fiberErase 1 (homogeneousComponent (4*(m+2)) f.val)
  map_zero' := by simp
  map_add' f g := by simp

theorem edgeProbe_survives {t : K} {m : ℕ} {w s : B[t]}
    (hw : w.val.IsHomogeneous (4*(m+2))) (he : fiberErase 1 w.val ≠ 0)
    (hs : s ∈ (line t).asIdeal.primeCompl) : edgeProbe t m (s*w) ≠ 0 := by
  have h0 : s.val.coeff 0 ≠ 0 := fun h ↦ hs (RingHom.mem_ker.mpr h)
  change fiberErase 1 (homogeneousComponent (4*(m+2)) (s.val*w.val)) ≠ 0
  rw [mul_comm s.val,← Nat.add_zero (4*(m+2)),fiber_homogeneousComponent_mul hw,
    homogeneousComponent_zero,map_mul,fiberErase_C]
  exact mul_ne_zero he (C_ne_zero.mpr h0)

theorem edgeProbe_vanishes {t : K} {m i : ℕ} (hi : i < m)
    (hc : ((-t)^(m-i))^3 ≠ 1) {w x : B[t]} (hw : w.val.IsHomogeneous (4*(i+2)))
    (hx : x ∈ L[t,m-i]) : edgeProbe t m (x*w) = 0 := by
  change fiberErase 1 (homogeneousComponent (4*(m+2)) (x.val*w.val)) = 0
  rw [mul_comm x.val,show 4*(m+2) = 4*(i+2)+4*(m-i) by omega,
    fiber_homogeneousComponent_mul hw,map_mul,diagonal_edge hc hx,mul_zero]

noncomputable abbrev inverseStalk (t : K) :=
  Localization ((line t).asIdeal.primeCompl.map
    (algebraMap (B[t]) (inverseRing (J[t]) (a[t]))))

theorem inverse_nonNoetherian {t : K} (ht : t ≠ 0) (hc : ∀ n : ℕ, 0 < n → ((-t)^n)^3 ≠ 1) :
    ¬ IsNoetherianRing (inverseStalk t) := by
  choose w hw hwdeg hwe using (witness ht)
  refine localized_obstruction (line t).asIdeal.primeCompl (inverseStalk t) w hw (edgeProbe t) ?_ ?_
  · exact fun m _ hs ↦ edgeProbe_survives (hwdeg m) (hwe m) hs
  · exact fun _ i hi _ hx ↦ edgeProbe_vanishes hi (hc _ (Nat.sub_pos_of_lt hi)) (hwdeg i) hx

theorem generic_vertex_inverse_nonNoetherian (p : ℕ) [Fact p.Prime] :
    ¬ IsNoetherianRing (inverseStalk (interpolationGenericParameter p)) :=
  inverse_nonNoetherian (interpolationGenericParameter_ne_zero p)
    (fun _ hn ↦ parameter_twist_ne p hn)

end FRegularity.PaperAnti
