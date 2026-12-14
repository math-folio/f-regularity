module

public import FRegularity.Localization.FRegPaperAffineRate
public import FRegularity.Completion.FRegPaperRealRates

/-!
# The least affine clearing exponent

Source: [§8, prop:denominator and its following paragraph](../../../english/generic.tex#L249).
We keep the affine and vertex membership tests distinct and prove their
equivalence by homogeneous extraction, including at Frobenius degree zero.
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperPrecision
open MvPolynomial PaperCompletion
universe u

section Homogeneous

variable {A : Type u} [CommRing A] (t : A)
local notation "B" => interpolationAlgebra t
local notation "S" => InterpolationPolynomialRing A

private theorem extract_mul {n d : ℕ} {x y : S} (hy : y.IsHomogeneous d) :
    homogeneousComponent (n + d) (x * y) = homogeneousComponent n x * y := by
  let := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := A)
  simpa only [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    using DirectSum.coe_decompose_mul_add_of_right_mem
      (homogeneousSubmodule (Fin 3) A) (i := n) (j := d) (a := x) hy

/-- The degree 4n projection has image in the affine algebra. -/
private theorem clip (n : ℕ) (x : B) :
    homogeneousComponent (4 * n) (x : S) ∈ B := by
  apply mem_interpolationAlgebra_of_piece (n := n)
  change (x : S) ∈ Submodule.comap (homogeneousComponent (4 * n)) (interpolationPiece t n)
  apply (show (⨆ m, interpolationPiece t m) ≤ _ from iSup_le fun m => ?_) x.property
  intro f hf
  rw [Submodule.mem_comap, homogeneousComponent_of_mem (mem_interpolationPiece.mp hf).1]
  split_ifs with he
  · rwa [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) he]
  · exact (interpolationPiece t n).zero_mem

/-- A homogeneous generator set gives a projection property on its
entire span. The stronger invariant includes arbitrary left multiples. -/
private theorem span_clip {D : Set B} {d : ℕ}
    (hd : ∀ y ∈ D, (y : S).IsHomogeneous d) (n : ℕ)
    {w : B} (hw : w ∈ Ideal.span D) (s : B) :
    ∃ z ∈ Ideal.span D,
      homogeneousComponent (4 * n + d) ((interpolationAlgebra t).val (s * w)) =
        (interpolationAlgebra t).val z := by
  induction hw using Submodule.span_induction generalizing s with
  | mem y hy =>
    let u : B := ⟨_, clip t n s⟩
    refine ⟨u * y, (Ideal.span D).mul_mem_left _ (Ideal.subset_span hy), ?_⟩
    change homogeneousComponent (4 * n + d) ((s : S) * (y : S)) =
      homogeneousComponent (4 * n) (s : S) * (y : S)
    exact extract_mul (n := 4 * n) (hd y hy)
  | zero => exact ⟨0, Ideal.zero_mem _, by rw [mul_zero, map_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, h1⟩ := ha s
    obtain ⟨y, hy, h2⟩ := hb s
    refine ⟨x + y, (Ideal.span D).add_mem hx hy, ?_⟩
    rw [mul_add, map_add, map_add, h1, h2, map_add]
  | smul a b _ hb =>
    rw [smul_eq_mul, ← mul_assoc]
    exact hb (s * a)

/-- A denominator with unit constant term can be removed from a
homogeneous membership by taking the same degree. -/
theorem homogeneous_contract {D : Set B} {d n : ℕ}
    (hd : ∀ y ∈ D, (y : S).IsHomogeneous d)
    {x s : B} (hx : (x : S).IsHomogeneous (4 * n + d))
    (hs : IsUnit (constantCoeff (s : S))) (hm : s * x ∈ Ideal.span D) :
    x ∈ Ideal.span D := by
  obtain ⟨z,hz,he⟩ := span_clip t hd n hm 1
  have h : algebraMap A B (constantCoeff (s : S)) * x = z := by
    apply Subtype.ext
    have hp := extract_mul (n := 0) (x := (s : S)) hx
    rw [zero_add, homogeneousComponent_zero] at hp
    rw [one_mul] at he
    change homogeneousComponent (4 * n + d) ((s : S) * (x : S)) = (z : S) at he
    rw [hp] at he
    exact he
  exact ((Ideal.span D).unit_mul_mem_iff_mem (hs.map (algebraMap A B))).mp (h.symm ▸ hz)

/-- Contraction through B → R for a cleared Frobenius membership.
The source ideal is the original affine ideal, not its saturation. -/
theorem contract_clearing [IsLocalRing A] {p : ℕ} [ExpChar B p] (e n : ℕ)
    {s : B} (hs : s ∈ (interpolationVertex t).primeCompl)
    (hm : s * ((algebraMap A B t) ^ n * fiberDistinguishedWitness t *
      fiberLargeGenerator t 0 ^ (2 * p ^ e)) ∈ frobeniusPower p e (fiberIdeal t)) :
    (algebraMap A B t) ^ n * fiberDistinguishedWitness t *
      fiberLargeGenerator t 0 ^ (2 * p ^ e) ∈ frobeniusPower p e (fiberIdeal t) := by
  have hs' : IsUnit (constantCoeff (s : S)) := IsLocalRing.notMem_maximalIdeal.mp hs
  rw [frobeniusPower, fiberIdeal, Ideal.map_span] at hm ⊢
  refine homogeneous_contract t (n := p ^ e + 3) (d := 4 * p ^ e) ?_ ?_ hs' hm
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    have h : ((interpolationAlgebra t).val z).IsHomogeneous 4 := by
      rcases hz with (⟨i, rfl⟩ | rfl | rfl)
      · exact (mem_interpolationPiece.mp (fiberSmallPolynomial_mem_piece t i)).1
      · exact (mem_interpolationPiece.mp (fiberDifferenceOne_mem_piece t)).1
      · exact (mem_interpolationPiece.mp (fiberDifferenceTwo_mem_piece t)).1
    rw [iterateFrobenius_def]
    change ((interpolationAlgebra t).val (z ^ (p ^ e))).IsHomogeneous _
    rw [map_pow]
    exact h.pow _
  · let V := (interpolationAlgebra t).val
    have ht0 : (V ((algebraMap A B t) ^ n)).IsHomogeneous 0 := by
      rw [← map_pow]
      exact isHomogeneous_C (Fin 3) (t ^ n)
    have hd : (V (fiberDistinguishedWitness t)).IsHomogeneous 12 :=
      (mem_interpolationPiece.mp (interpolationWitness_mem_piece t)).1
    have hx : (V (fiberLargeGenerator t 0)).IsHomogeneous 4 :=
      (mem_interpolationPiece.mp (fiberLargePolynomial_mem_piece t 0)).1
    change (V ((algebraMap A B t) ^ n * fiberDistinguishedWitness t *
      fiberLargeGenerator t 0 ^ (2 * p ^ e))).IsHomogeneous (4 * (p ^ e + 3) + 4 * p ^ e)
    rw [map_mul V, map_mul V, map_pow V (fiberLargeGenerator t 0), show 4 * (p ^ e + 3) + 4 * p ^ e =
      0 + 12 + 4 * (2 * p ^ e) by omega]
    exact (ht0.mul hd).mul (hx.pow _)

variable [IsLocalRing A] [IsDomain A] {p : ℕ} [ExpChar A p]

/-- The affine and localized tests agree *at every n and e*.
No finite-length claim about the homogeneous ideal is used. -/
theorem clearing_local_iff (e n : ℕ) :
    (algebraMap A B t) ^ n * fiberDistinguishedWitness t *
      fiberLargeGenerator t 0 ^ (2 * p ^ e) ∈ frobeniusPower (R := B) p e (fiberIdeal t) ↔
    interpolationVertexParameter t ^ n * interpolationVertexWitness t *
      (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) ∈
        frobeniusPower (R := InterpolationVertexRing t) p e (interpolationVertexFiberIdeal t) := by
  let R := InterpolationVertexRing t
  let f := algebraMap B R
  let M := (interpolationVertex t).primeCompl
  let x : B := (algebraMap A B t) ^ n * fiberDistinguishedWitness t *
    fiberLargeGenerator t 0 ^ (2 * p ^ e)
  have he : f x = interpolationVertexParameter t ^ n * interpolationVertexWitness t *
      (interpolationVertexLargeGenerator t ^ 2) ^ (p ^ e) := by
    dsimp only [x]
    rw [map_mul, map_mul, map_pow, map_pow, pow_mul]
    rfl
  rw [← he, interpolationVertexFiberIdeal, ← map_frobeniusPower]
  constructor
  · exact Ideal.mem_map_of_mem f
  · intro h
    obtain ⟨s, hs, hm⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M R _ x).mp h
    exact contract_clearing t e n hs hm

end Homogeneous

section Least

open Filter

variable (p : ℕ) [Fact p.Prime]
local notation "A₀" => InterpolationCoefficientRing p
local notation "t₀" => interpolationCoefficientParameter p
local notation "B₀" => interpolationAlgebra t₀

/-- Existence of the clearing exponent inside B, not merely inside R. -/
theorem affine_clearing_exists (e : ℕ) :
    ∃ n : ℕ, (algebraMap A₀ B₀ t₀) ^ n * fiberDistinguishedWitness t₀ *
      fiberLargeGenerator t₀ 0 ^ (2 * p ^ e) ∈ frobeniusPower p e (fiberIdeal t₀) := by
  obtain ⟨n, hn⟩ := interpolationClosedRing_pow_mul_mem_frobeniusPower p e
  exact ⟨n, (clearing_local_iff t₀ (p := p) e n).mpr hn⟩

/-- This is s_q in the manuscript, where q = p^e. -/
noncomputable def affineLeast (e : ℕ) : ℕ := by
  classical
  exact Nat.find (affine_clearing_exists p e)

theorem affineLeast_spec (e : ℕ) :
    IsLeast {n : ℕ | (algebraMap A₀ B₀ t₀) ^ n * fiberDistinguishedWitness t₀ *
      fiberLargeGenerator t₀ 0 ^ (2 * p ^ e) ∈ frobeniusPower p e (fiberIdeal t₀)}
      (affineLeast p e) := by
  classical
  exact ⟨Nat.find_spec (affine_clearing_exists p e),
    fun _ h => Nat.find_min' (affine_clearing_exists p e) h⟩

/-- The very same number is the least clearing exponent at the vertex. -/
theorem affineLeast_vertex (e : ℕ) :
    IsLeast {n : ℕ | interpolationVertexParameter t₀ ^ n * interpolationVertexWitness t₀ *
      (interpolationVertexLargeGenerator t₀ ^ 2) ^ (p ^ e) ∈
        frobeniusPower p e (interpolationVertexFiberIdeal t₀)} (affineLeast p e) :=
  ⟨(clearing_local_iff t₀ (p := p) e _).mp (affineLeast_spec p e).1,
    fun n h => (affineLeast_spec p e).2 ((clearing_local_iff t₀ (p := p) e n).mpr h)⟩

theorem affineLeast_integer :
    ∃ E : ℕ, ∀ e ≥ E, 2 * (p ^ e) ^ 3 ≤ 27 * (affineLeast p e + 4 * p ^ e) ^ 2 := by
  obtain ⟨E,hE⟩ := affine_denominator_rate p
  exact ⟨E, fun e he => hE e he _ (affineLeast_spec p e).1⟩

/-- The extended-real lower limit of s_q / q^(3/2) is at least √(2/27). -/
theorem affineLeast_liminf :
    ((Real.sqrt (2/27) : ℝ) : EReal) ≤ liminf
      (fun e => (((affineLeast p e : ℝ) / ((p : ℝ)^e * Real.sqrt ((p : ℝ)^e))) : EReal))
      atTop :=
  liminf_lc_of_cubic (p := p) (f := affineLeast p) (affineLeast_integer p)

end Least

end FRegularity.PaperPrecision
