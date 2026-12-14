module

public import FRegularity.Interpolation.FInterpolationWeights
public import FRegularity.Foundations.FRegularity
public import FRegularity.Completion.FRegPaperCompletion

/-!
# Sharp precision and denominator rates with explicit additive errors

Source: [interpolation](../../../english/interpolation.tex#L321) and [denominator](../../../english/generic.tex#L249)
(`prop:map`, `prop:denominator`) and [completion](../../../english/sec-completion.tex#L58)
(`thm:lc`, `cor:kernel-rate`).

We use the repository's actual T_H = triangular H, Γ_H = interpolationCutoff H,
the maximal H in the paper, and M = Γ_H / q (natural-number quotient).
The squared bounds over ℕ encode the exact leading constants without
division by real numbers: 27 ℓ³ M² ≤ 2q ≤ 27 ℓ³ (M+4)², for instance, states
M ≤ √(2/27) ℓ^(-3/2) √q ≤ M+4.  The inequalities on the interpolation
weight and its floor are unconditional; later applications state their
additional algebraic hypotheses explicitly.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperPrecision

/-- The maximal admissible choice in the proof of the weak-regularity
theorem; the range H ≥ 3 suffices for all large q. -/
structure MaximalCut (ell q H : ℕ) : Prop where
  ell_pos : 0 < ell
  height : 3 ≤ H
  fits : ell * (3 * triangular H + 4) ≤ q - 1
  maximal : ∀ K : ℕ, ell * (3 * triangular K + 4) ≤ q - 1 → K ≤ H

/-- Existence for every sufficiently large integer q and any prescribed lower
threshold on the floor. This calls the existing maximal interpolation theorem. -/
theorem exists_maximal_cut {ell : ℕ} (hell : 0 < ell) (B : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∃ H : ℕ, MaximalCut ell q H ∧ B ≤ interpolationCutoff H / q := by
  obtain ⟨Q, hQ⟩ := exists_interpolation_parameters_maximal (M := B) hell
  refine ⟨Q + 1, fun q hq => ?_⟩
  obtain ⟨H, hH, hfit, hB, hmax⟩ := hQ q (by omega)
  exact ⟨H, ⟨hell, hH, hfit, hmax⟩, (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr hB⟩

private theorem double_tri (h : ℕ) : 2 * triangular h = h * (h + 1) := by
  simpa [triangular, Nat.mul_comm] using (Nat.add_one_mul_choose_eq h 1).symm

variable {ell q H : ℕ}

theorem MaximalCut.q_pos (h : MaximalCut ell q H) : 0 < q := by
  have hh := h.fits
  have hh' : 0 < ell * (3 * triangular H + 4) := Nat.mul_pos h.ell_pos (by omega)
  omega

/-- Tight elementary quadratic comparison of H and q. -/
theorem MaximalCut.height_bounds (h : MaximalCut ell q H) :
    3 * ell * H ^ 2 ≤ 2 * q ∧ 2 * q ≤ 3 * ell * (H + 2) ^ 2 := by
  have hfit := h.fits.trans (Nat.sub_le q 1)
  have hnext : q ≤ ell * (3 * triangular (H + 1) + 4) := by
    have hn : ¬ ell * (3 * triangular (H + 1) + 4) ≤ q - 1 :=
      fun hx => Nat.not_succ_le_self H (h.maximal _ hx)
    omega
  constructor
  · calc
      _ ≤ ell * (2 * (3 * triangular H + 4)) := by
        rw [Nat.mul_comm 3 ell, mul_assoc ell 3]
        apply Nat.mul_le_mul_left
        nlinarith [double_tri H]
      _ = 2 * (ell * (3 * triangular H + 4)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hfit
  · calc
      _ ≤ 2 * (ell * (3 * triangular (H + 1) + 4)) := Nat.mul_le_mul_left _ hnext
      _ = ell * (2 * (3 * triangular (H + 1) + 4)) := by ring
      _ ≤ _ := by
        rw [Nat.mul_comm 3 ell, mul_assoc ell 3]
        apply Nat.mul_le_mul_left
        nlinarith [double_tri (H + 1), h.height]

/-- A first-order bound on the cubic divided by q. -/
theorem MaximalCut.cutoff_linear (h : MaximalCut ell q H) :
    3 * ell * interpolationCutoff H ≤ H * q ∧
    (H + 2) * q ≤ 3 * ell * interpolationCutoff H + 8 * q := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ H from by have := h.height; omega)
  rw [Nat.add_comm] at hk
  subst H
  have hu : 2 * interpolationCutoff (k + 2) = k * (k + 1) * (k + 2) :=
    two_mul_interpolationCutoff k
  constructor
  · have h₁ : 2 * interpolationCutoff (k + 2) ≤ (k + 2) * (k + 2) ^ 2 := by
      rw [hu, mul_comm _ (k + 2), sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    have h₂ := Nat.mul_le_mul_left (3 * ell) h₁
    have h₃ := Nat.mul_le_mul_left (k + 2) h.height_bounds.1
    linarith
  · rcases le_or_gt k 4 with hsmall | hbig
    · have hs := Nat.mul_le_mul_right q (show k + 2 + 2 ≤ 8 by omega)
      exact hs.trans (Nat.le_add_left _ _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hbig.le
    rw [Nat.add_comm] at hm
    subst k
    have hnext : q ≤ ell * (3 * triangular (m + 4 + 2 + 1) + 4) := by
      have hn : ¬ ell * (3 * triangular (m + 4 + 2 + 1) + 4) ≤ q - 1 :=
        fun hx => Nat.not_succ_le_self _ (h.maximal _ hx)
      omega
    have hs : m * (3 * triangular (m + 4 + 2 + 1) + 4) ≤
        3 * interpolationCutoff (m + 4 + 2) := by
      linarith [congrArg (fun a => m * a) (double_tri (m + 4 + 2 + 1))]
    have hl := Nat.mul_le_mul_left m hnext
    have hr := Nat.mul_le_mul_left ell hs
    linarith

/-- Square a pair of positive linear estimates after clearing a common scale d. -/
private theorem MaximalCut.squared {a b d : ℕ} (h : MaximalCut ell q H)
    (ha : 3 * ell * a ≤ H * d) (hb : (H + 2) * d ≤ 3 * ell * b) :
    27 * ell ^ 3 * a ^ 2 ≤ 2 * q * d ^ 2 ∧
    2 * q * d ^ 2 ≤ 27 * ell ^ 3 * b ^ 2 := by
  constructor
  · calc
      _ = 3 * ell * (3 * ell * a) ^ 2 := by ring
      _ ≤ 3 * ell * (H * d) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)
      _ = 3 * ell * H ^ 2 * d ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h.height_bounds.1
  · calc
      _ ≤ 3 * ell * (H + 2) ^ 2 * d ^ 2 := Nat.mul_le_mul_right _ h.height_bounds.2
      _ = 3 * ell * ((H + 2) * d) ^ 2 := by ring
      _ ≤ 3 * ell * (3 * ell * b) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = _ := by ring

/-- Explicit O(q) error on the actual cubic Γ_H; equivalently, the exact real
target √(2/27) ℓ^(-3/2) q^(3/2) lies in [Γ_H, Γ_H + 3q]. -/
theorem MaximalCut.cutoff_bounds (h : MaximalCut ell q H) :
    27 * ell ^ 3 * interpolationCutoff H ^ 2 ≤ 2 * q ^ 3 ∧
    2 * q ^ 3 ≤ 27 * ell ^ 3 * (interpolationCutoff H + 3 * q) ^ 2 := by
  rw [show 2 * q ^ 3 = 2 * q * q ^ 2 by ring]
  apply h.squared h.cutoff_linear.1
  have hq : q ≤ ell * q := Nat.le_mul_of_pos_left q h.ell_pos
  exact h.cutoff_linear.2.trans (by linarith)

/-- The two-sided estimate for the precision M actually selected in the paper.
These same inequalities hold for the maximal choice from
`exists_interpolation_parameters_maximal`, for every fixed ℓ. -/
theorem MaximalCut.precision_bounds (h : MaximalCut ell q H) :
    27 * ell ^ 3 * (interpolationCutoff H / q) ^ 2 ≤ 2 * q ∧
    2 * q ≤ 27 * ell ^ 3 * (interpolationCutoff H / q + 4) ^ 2 := by
  have hl : (interpolationCutoff H / q) * q ≤ interpolationCutoff H :=
    Nat.div_mul_le_self _ _
  have hu : interpolationCutoff H < q * (interpolationCutoff H / q + 1) :=
    Nat.lt_mul_div_succ _ h.q_pos
  have hq : q ≤ ell * q := Nat.le_mul_of_pos_left q h.ell_pos
  rw [show 2 * q = 2 * q * 1 ^ 2 by ring]
  apply h.squared
  · apply Nat.le_of_mul_le_mul_right _ h.q_pos
    linarith [Nat.mul_le_mul_left (3 * ell) hl, h.cutoff_linear.1]
  · apply Nat.le_of_mul_le_mul_right _ h.q_pos
    linarith [Nat.mul_le_mul_left (3 * ell) hu.le, h.cutoff_linear.2]

/-! ## Fixed-exponent normalized projection

The unmodified theorems of FInterpolationPolynomialMultiplier/Trace/Quotient
and FinalLocalization choose q *after* the requested precision M has been fixed.
Here we specialize their construction to a prescribed feasible (q,H,M)
and preserve the normalization for every j < q through localization. The
proofs below adapt those modules and use the same multiplier, gate,
localized trace, and gluing and saturation theorems.
-/

section FixedExponent

universe u

variable {A : Type u} [CommRing A]

section PolynomialOnly

local notation "S" => InterpolationPolynomialRing A

private theorem multiplier_of_cut [IsLocalRing A] {t : A}
    (ht : t ∈ IsLocalRing.maximalIdeal A) {ell M H q : ℕ} (h : MaximalCut ell q H)
    (hprecision : M * q ≤ interpolationCutoff H) :
    ∃ G : MvPolynomial (Fin 3) A,
      4 * ell < q ∧
      G.IsHomogeneous (3 * (q - 1) - 12 * ell) ∧
      (∀ d, G ∈ interpolationIdeal t MvPolynomial.X d ^ (q - 1 - 3 * ell) ⊔
        Ideal.span {algebraMap A (MvPolynomial (Fin 3) A) t ^ (M * q)}) ∧
      (∀ j < q,
        let tS := algebraMap A (MvPolynomial (Fin 3) A) t
        let K := Ideal.span {tS ^ q}
        Ideal.Quotient.mk K (tS ^ (q - 1 - j) * G * (tS ^ j * (interpolationDelta ^ 4) ^ ell)) =
          Ideal.Quotient.mk K ((tS * interpolationDelta) ^ (q - 1))) := by
  have hH := h.height
  have hell := h.ell_pos
  have hfit := h.fits
  obtain ⟨P, hPdeg, hPmod, hPmem⟩ := interpolation_exists_homogeneous_polynomial hH ht
  let U := 3 * triangular H
  let G := interpolationMultiplier P interpolationDelta ell U q
  have hell' : 4 * ell < q := by
    have h₁ : 4 * ell ≤ ell * (3 * triangular H + 4) := by
      simpa only [mul_comm 4 ell] using Nat.mul_le_mul_left ell (show 4 ≤ 3 * triangular H + 4 by omega)
    omega
  refine ⟨G, hell', interpolation_multiplier_homogeneous hPdeg hfit, ?_, ?_⟩
  · intro d
    exact interpolation_multiplier_mem (interpolationDelta_mem_ideal t d) (hPmem d) hfit hprecision
  · intro j hj
    exact interpolation_witness_input_mod_t_pow hfit hj (Ideal.Quotient.eq.mpr hPmod)

private theorem interpolationTrace_premul {p e : ℕ} {φ : S →+ S}
    (hφ : IsFrobeniusInverseLinear p e φ) (g : S) :
    IsFrobeniusInverseLinear p e (φ.comp (AddMonoidHom.mulLeft g)) := by
  intro r f
  change φ (g * (r ^ (p ^ e) * f)) = r • φ (g * f)
  rw [show g * (r ^ (p ^ e) * f) = r ^ (p ^ e) * (g * f) by ac_rfl]
  exact hφ r (g * f)

private theorem interpolationTrace_postmul {p e : ℕ} {φ : S →+ S}
    (hφ : IsFrobeniusInverseLinear p e φ) (g : S) :
    IsFrobeniusInverseLinear p e ((AddMonoidHom.mulLeft g).comp φ) := by
  intro r f
  change g * φ (r ^ (p ^ e) * f) = r • (g * φ f)
  rw [hφ, smul_eq_mul, smul_eq_mul]
  ac_rfl

private theorem normalized_of_cut [IsLocalRing A] {p : ℕ} [ExpChar S p]
    (hp : 1 < p) {t : A} (ht : t ∈ IsLocalRing.maximalIdeal A)
    (trace : ℕ → S →+ S) (htrace : ∀ e, IsInterpolationTrace p e t (trace e))
    {ell M H e : ℕ} (h : MaximalCut ell (p ^ e) H)
    (hprecision : M * p ^ e ≤ interpolationCutoff H) :
    ∀ j < p ^ e, ∃ ψ : S →+ S,
      3 * ell < p ^ e ∧ IsFrobeniusInverseLinear p e ψ ∧
      ψ ((algebraMap A S t) ^ j * (interpolationDelta ^ 4) ^ ell) = 1 ∧
      (∀ n f, f ∈ interpolationPiece t (p ^ e * n + 3 * ell) →
        (ψ f).IsHomogeneous (4 * n) ∧
        ∀ d, ψ f ∈ interpolationIdeal t MvPolynomial.X d ^ n ⊔
          Ideal.span {algebraMap A S t ^ M}) := by
  intro j hj
  let q := p ^ e
  let tS := algebraMap A S t
  obtain ⟨G, hsmall, hGdeg, hGmem, hGmod⟩ := multiplier_of_cut ht h hprecision
  let g := tS ^ (q - 1 - j) * G
  let φ := (trace e).comp (AddMonoidHom.mulLeft g)
  have hlin : IsFrobeniusInverseLinear p e φ := interpolationTrace_premul (htrace e).inverseLinear g
  have htdeg : tS.IsHomogeneous 0 := by
    simpa only [tS, MvPolynomial.algebraMap_eq] using MvPolynomial.isHomogeneous_C (σ := Fin 3) t
  have hgdeg : g.IsHomogeneous (3 * (q - 1) - 12 * ell) := by
    simpa only [zero_mul, zero_add] using (htdeg.pow (q - 1 - j)).mul hGdeg
  have hφdeg (n : ℕ) (f : S) (hf : f.IsHomogeneous (4 * (q * n + 3 * ell))) :
      (φ f).IsHomogeneous (4 * n) := by
    apply (htrace e).homogeneous
    have heq : (3 * (q - 1) - 12 * ell) + 4 * (q * n + 3 * ell) =
        q * (4 * n) + 3 * (q - 1) := by
      rw [Nat.mul_left_comm q 4]
      omega
    rw [← heq]
    exact hgdeg.mul hf
  have hφmem (n : ℕ) (f : S) (hf : f ∈ interpolationPiece t (q * n + 3 * ell))
      (d : Fin 3) :
      φ f ∈ interpolationIdeal t MvPolynomial.X d ^ n ⊔ Ideal.span {tS ^ M} :=
    interpolation_projection_value_of_mem (lt_trans Nat.zero_lt_one hp) (htrace e).inverseLinear
      (by omega) (hGmem d) ((mem_interpolationPiece.mp hf).2 d)
  let w := tS ^ j * (interpolationDelta ^ 4) ^ ell
  have hwdeg : w.IsHomogeneous (4 * (q * 0 + 3 * ell)) := by
    simpa only [zero_mul, zero_add, Nat.mul_zero, Nat.zero_add, ← Nat.mul_assoc] using
      (htdeg.pow j).mul ((interpolationDelta_homogeneous.pow 4).pow ell)
  have h0deg : (φ w).IsHomogeneous 0 := by simpa using hφdeg 0 w hwdeg
  have hc : φ w = MvPolynomial.C ((φ w).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := φ w)).mpr h0deg)
  have hcong : φ w - 1 ∈ Ideal.span {tS} := by
    have hd := Ideal.Quotient.eq.mp (hGmod j hj)
    have hs := frobeniusPower_span_singleton_pow (p := p) tS e 1
    rw [pow_one, one_mul] at hs
    rw [← hs] at hd
    have h := mem_map_of_mem_frobeniusPower (p := p) (htrace e).inverseLinear hd
    rw [map_sub, Algebra.algebraMap_self, Ideal.map_id] at h
    change φ w - (trace e) ((tS * interpolationDelta) ^ (q - 1)) ∈ Ideal.span {tS} at h
    have htop : (trace e) ((tS * interpolationDelta) ^ (q - 1)) = 1 := (htrace e).top
    rwa [htop] at h
  let a := (φ w).coeff 0
  have ha : a - 1 ∈ Ideal.span {t} := by
    have hm := Ideal.mem_map_of_mem (MvPolynomial.constantCoeff (σ := Fin 3) (R := A)) hcong
    rw [map_sub, map_one, Ideal.map_span, Set.image_singleton] at hm
    have ht' : MvPolynomial.constantCoeff tS = t := by
      simp [tS]
    rw [ht'] at hm
    exact hm
  have hz : IsLocalRing.residue A (a - 1) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr <|
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)) ha
  have hr : IsLocalRing.residue A a = 1 := by
    rw [map_sub, map_one, sub_eq_zero] at hz
    exact hz
  obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp (hr.trans_ne one_ne_zero)
  let g₀ : S := MvPolynomial.C (↑(u⁻¹) : A)
  let ψ := (AddMonoidHom.mulLeft g₀).comp φ
  refine ⟨ψ, by omega, interpolationTrace_postmul hlin g₀, ?_, ?_⟩
  · change g₀ * φ w = 1
    rw [hc]
    change MvPolynomial.C (↑(u⁻¹) : A) * MvPolynomial.C a = 1
    rw [← map_mul, ← hu]
    simp
  · intro n f hf
    change (g₀ * φ f).IsHomogeneous (4 * n) ∧ _
    exact ⟨(hφdeg n f (mem_interpolationPiece.mp hf).1).C_mul _,
      fun d ↦ Ideal.mul_mem_left _ _ (hφmem n f hf d)⟩

private theorem interpolationGatedValue_mem_range {t : A} {q ell M : ℕ} (hsmall : 3 * ell < q)
    (hglue : InterpolationGluing t M) (ψ : S →+ S)
    (hval : ∀ n f, f ∈ interpolationPiece t (q * n + 3 * ell) →
      (ψ f).IsHomogeneous (4 * n) ∧
        ∀ d, ψ f ∈ interpolationIdeal t MvPolynomial.X d ^ n ⊔ interpolationParameterIdeal t M)
    {f : S} (hf : f ∈ interpolationAlgebra t) :
    Ideal.Quotient.mk (interpolationParameterIdeal t M) (ψ (interpolationDegreeGate q ell f)) ∈
      (interpolationReduction t M).range := by
  let V : S →+ (S ⧸ interpolationParameterIdeal t M) :=
    (Ideal.Quotient.mk _).toAddMonoidHom.comp (ψ.comp (interpolationDegreeGate q ell).toAddMonoidHom)
  change V f ∈ _
  refine Submodule.iSup_induction (interpolationPiece t)
    (motive := fun f ↦ V f ∈ (interpolationReduction t M).range) hf ?_ ?_ ?_
  · intro n f hn
    have hd := interpolationDegreeGate_homogeneous (q := q) (ell := ell) (mem_interpolationPiece.mp hn).1
    change Ideal.Quotient.mk _ (ψ (interpolationDegreeGate q ell f)) ∈ _
    rw [hd]
    by_cases hc : n % q = (3 * ell) % q
    · rw [ite_eq_left hc]
      have he : n = q * (n / q) + 3 * ell := by
        rw [Nat.mod_eq_of_lt hsmall] at hc
        have h := Nat.mod_add_div n q
        omega
      rw [he] at hn
      obtain ⟨g, hg, hm⟩ := hglue (n / q) (ψ f) (hval (n / q) f hn).1 (hval (n / q) f hn).2
      exact ⟨⟨g, mem_interpolationAlgebra_of_piece hg⟩, (Ideal.Quotient.eq.mpr hm).symm⟩
    · rw [ite_eq_right hc, map_zero, map_zero]
      exact (interpolationReduction t M).range.zero_mem
  · rw [map_zero]
    exact (interpolationReduction t M).range.zero_mem
  · intro f g hf hg
    rw [map_add]
    exact (interpolationReduction t M).range.add_mem hf hg

private theorem quotient_of_cut [IsLocalRing A] {p : ℕ} [ExpChar S p]
    (hp : 1 < p) {t : A} (ht : t ∈ IsLocalRing.maximalIdeal A)
    (trace : ℕ → S →+ S) (htrace : ∀ e, IsInterpolationTrace p e t (trace e))
    {ell M H e : ℕ} (h : MaximalCut ell (p ^ e) H)
    (hprecision : M * p ^ e ≤ interpolationCutoff H) (hglue : InterpolationGluing t M)
    (hsat : InterpolationSaturation t M) :
    ∀ j < p ^ e,
      ∃ φ : interpolationAlgebra t →+ (interpolationAlgebra t ⧸ interpolationAdicIdeal t M),
        IsFrobeniusInverseLinear p e φ ∧
        φ ((algebraMap A (interpolationAlgebra t) t) ^ j * interpolationWitness t ^ ell) = 1 := by
  intro j hj
  obtain ⟨ψ, hsmall, hψ, hψw, hψval⟩ := normalized_of_cut hp ht trace htrace h hprecision j hj
  let B := interpolationAlgebra t
  let Q := S ⧸ interpolationParameterIdeal t M
  let i := interpolationReduction t M
  let D : S →ₗ[A] S := interpolationDegreeGate (p ^ e) ell
  let V : S →+ Q := (Ideal.Quotient.mk _).toAddMonoidHom.comp (ψ.comp D.toAddMonoidHom)
  let N : B →+ i.range :=
    (V.comp B.val.toAddMonoidHom).codRestrict i.range.toAddSubmonoid fun f ↦
      interpolationGatedValue_mem_range hsmall hglue ψ hψval f.property
  let F : (B ⧸ interpolationAdicIdeal t M) ≃+* i.range :=
    (Ideal.quotEquivOfEq (show RingHom.ker i = _ from hsat).symm).trans i.quotientKerEquivRange
  let φ : B →+ (B ⧸ interpolationAdicIdeal t M) := F.symm.toAddMonoidHom.comp N
  have hF (b : B) : ((F (Ideal.Quotient.mk _ b) : i.range) : Q) = i b := by
    simp [F, RingHom.quotientKerEquivRange]
  have hFV (b : B) : ((F (φ b) : i.range) : Q) = V (b : S) := by
    change ((F (F.symm (N b)) : i.range) : Q) = _
    rw [F.apply_symm_apply]
    rfl
  have hVlin (r f : B) : V ((r : S) ^ (p ^ e) * (f : S)) = i r * V (f : S) := by
    change Ideal.Quotient.mk _ (ψ (interpolationDegreeGate (p ^ e) ell ((r : S) ^ (p ^ e) * (f : S)))) = _
    rw [interpolationDegreeGate_mul_frobenius (lt_trans Nat.zero_lt_one hp) ell e r.property f.property,
      hψ, smul_eq_mul, map_mul]
    rfl
  refine ⟨φ, ?_, ?_⟩
  · intro r f
    apply F.injective
    apply Subtype.ext
    change ((F (φ (r ^ (p ^ e) * f)) : i.range) : Q) =
      ((F (Ideal.Quotient.mk _ r * φ f) : i.range) : Q)
    rw [F.map_mul, Subring.coe_mul, hF, hFV, hFV]
    exact hVlin r f
  · apply F.injective
    apply Subtype.ext
    rw [map_one, Subring.coe_one, hFV]
    change Ideal.Quotient.mk _ (ψ (interpolationDegreeGate (p ^ e) ell
      ((algebraMap A S t) ^ j * (interpolationDelta ^ 4) ^ ell))) = 1
    rw [interpolationGate_witness, hψw, map_one]

end PolynomialOnly

private theorem localize_normalized [IsLocalRing A] [IsDomain A] {p : ℕ} [ExpChar A p]
    {t : A} {M ell e j : ℕ}
    {φ : interpolationAlgebra t →+ (interpolationAlgebra t ⧸ interpolationAdicIdeal t M)}
    (hφ : IsFrobeniusInverseLinear p e φ) (hδ : φ ((algebraMap A (interpolationAlgebra t) t) ^ j * interpolationWitness t ^ ell) = 1) :
    ∃ ψ : InterpolationVertexRing t →+ InterpolationVertexQuotient t M,
      IsFrobeniusInverseLinear (R := InterpolationVertexRing t)
        (M := InterpolationVertexQuotient t M) p e ψ ∧ ψ (interpolationVertexParameter t ^ j * interpolationVertexWitness t ^ ell) = 1 := by
  let B := interpolationAlgebra t
  let R := InterpolationVertexRing t
  let f : B →+* R := algebraMap B R
  let : ExpChar B p := B.val.toRingHom.expChar Subtype.val_injective p
  have hm : (interpolationAdicIdeal t M).map f = interpolationVertexAdicIdeal t M := by
    rw [interpolationAdicIdeal, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    rfl
  unfold InterpolationVertexQuotient
  rw [← hm]
  obtain ⟨ψ, hψ, hw⟩ :=
    exists_frobeniusInverseLinear_quotient_localization (S := R) (interpolationVertex t).primeCompl hφ hδ
  refine ⟨ψ, hψ, ?_⟩
  simpa only [map_pow, map_mul, interpolationVertexParameter, interpolationVertexWitness] using hw

end FixedExponent

/-- Actual vertex approximation for the chosen e, H, M and any residue j.
No large-e threshold is hidden, and the floor precision is admissible. -/
theorem vertex_approximation_of_cut {p : ℕ} [Fact p.Prime] {e M : ℕ}
    (h : MaximalCut ell (p ^ e) H) (hprecision : M * p ^ e ≤ interpolationCutoff H)
    {j : ℕ} (hj : j < p ^ e) :
    let t := interpolationCoefficientParameter p
    let R := InterpolationClosedRing p
    ∃ ψ : R →+ InterpolationVertexQuotient t M,
      IsFrobeniusInverseLinear (R := R) (M := InterpolationVertexQuotient t M) p e ψ ∧
      ψ (interpolationVertexParameter t ^ j * interpolationVertexWitness t ^ ell) = 1 := by
  let t := interpolationCoefficientParameter p
  have ht := interpolationCoefficientParameter_mem_maximalIdeal p
  have ht0 := interpolationCoefficientParameter_ne_zero p
  have hg : InterpolationGluing t M := interpolationGluing ht M
  have hs : InterpolationSaturation t M :=
    interpolationSaturation (fun _ h ↦ (mul_eq_zero.mp h).resolve_left ht0) M
  obtain ⟨trace, htrace⟩ := interpolationTrace_at_X p
  obtain ⟨φ, hφ, hw⟩ := quotient_of_cut (Fact.out : p.Prime).one_lt ht trace htrace h
    hprecision hg hs j hj
  exact localize_normalized hφ hw

/-! ## A separation argument not requiring the cubic quotient computation -/

section Separation

variable {R : Type*} [CommRing R] {I : Ideal R} {t δ w : R}

/-- Without assuming a quotient basis, the loss is bounded:
a fixed offset B works simultaneously for all powers h and precisions M.
It follows solely from colon stabilization and Krull intersection. -/
theorem exists_separation_offset [IsNoetherianRing R] [IsLocalRing R]
    (ht : t ∈ IsLocalRing.maximalIdeal R) (hw : ∀ n : ℕ, t ^ n * w ∉ I) :
    ∃ B : ℕ, ∀ h M : ℕ, t ^ h * w ∈ I ⊔ (Ideal.span {t}) ^ M → M ≤ h + B := by
  let K := (Ideal.span {t} : Ideal R)
  have hK : K ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
  obtain ⟨a, ha⟩ := PaperCompletion.exists_colon_index I t
  have hex : ∃ B : ℕ, t ^ a * w ∉ I ⊔ K ^ B := by
    by_contra! hall
    let f := Ideal.Quotient.mk I
    have hm (B : ℕ) : f (t ^ a * w) ∈ (K ^ B • ⊤ : Submodule R (R ⧸ I)) := by
      simpa only [f, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
        Ideal.Quotient.algebraMap_eq, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
        using Ideal.mem_map_of_mem f (hall B)
    have hf := (Submodule.mem_iInf _).mpr hm
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing K hK] at hf
    exact hw a (Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot R).mp hf))
  obtain ⟨B, hB⟩ := hex
  refine ⟨B, fun h M hmem => ?_⟩
  by_contra! hlt
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hmem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
  obtain ⟨u, rfl⟩ := hz
  let v := t ^ (M - h) * u
  have hv : v ∈ K ^ B := by
    exact Ideal.pow_le_pow_right (show B ≤ M - h by omega)
      ((K ^ (M - h)).mul_mem_right u
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) _))
  have hh : t ^ h * (w - v) ∈ I := by
    rw [mul_sub, show t ^ h * v = t ^ M * u by
      rw [show v = t ^ (M - h) * u from rfl, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]]
    rw [← he, add_sub_cancel_right]
    exact hy
  have hh' : t ^ a * (w - v) ∈ I := by
    apply ha (a + h) (by omega)
    rw [pow_add, mul_assoc]
    exact I.mul_mem_left _ hh
  apply hB
  have hplus : t ^ a * (w - v) + t ^ a * v ∈ I ⊔ K ^ B :=
    Submodule.add_mem_sup hh' ((K ^ B).mul_mem_left _ hv)
  simpa only [mul_sub, sub_add_cancel] using hplus

/-- At any given exponent, every cleared membership has a lower bound
measured by M.  Offset zero recovers s_q ≥ q M exactly. -/
theorem denominator_bound_of_normalization {p : ℕ} [ExpChar R p] {e n M B : ℕ}
    (hsep : ∀ h : ℕ, t ^ h * w ∈ I ⊔ (Ideal.span {t}) ^ M → M ≤ h + B)
    (hnorm : ∀ j < p ^ e, ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R) ^ M),
      IsFrobeniusInverseLinear p e φ ∧ φ (t ^ j * δ) = 1)
    (hn : t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I) :
    M * p ^ e ≤ n + B * p ^ e := by
  let q := p ^ e
  let K := (Ideal.span {t} : Ideal R) ^ M
  let f := Ideal.Quotient.mk K
  let v := t ^ (n / q) * w
  obtain ⟨φ, hφ, hφδ⟩ := hnorm (n % q) (Nat.mod_lt n (expChar_pow_pos R p e))
  have he : (t ^ (n % q) * δ) * v ^ (p ^ e) = t ^ n * δ * w ^ (p ^ e) := by
    have htq : t ^ (n % q) * (t ^ (n / q)) ^ q = t ^ n := by
      rw [← pow_mul, Nat.mul_comm (n / q), ← pow_add, Nat.mod_add_div]
    unfold v
    rw [mul_pow, ← mul_assoc, mul_right_comm (t ^ (n % q)) δ, htq]
  have hlin : φ (t ^ n * δ * w ^ (p ^ e)) = f v := by
    rw [← he, mul_comm, hφ, hφδ, Algebra.smul_def, mul_one]
    rfl
  have hmap : f v ∈ I.map f := hlin ▸ mem_map_of_mem_frobeniusPower hφ hn
  have hmem : v ∈ (I.map f).comap f := hmap
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at hmem
  have hle := Nat.mul_le_mul_right q (hsep (n / q) hmem)
  rw [Nat.add_mul] at hle
  exact hle.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

end Separation

end FRegularity.PaperPrecision
