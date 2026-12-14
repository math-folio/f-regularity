module

public import FRegularity.Interpolation.FInterpolationPolynomialGrading

/-!
# Trace estimates and normalization in the interpolation construction

The localized trace is characterized here by the inverse-linearity, degree
and basis-element equations used in §4.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {A : Type u} [CommRing A]

local notation "S" => InterpolationPolynomialRing A

/-- The three properties of the localized trace used by the interpolation argument. -/
structure IsInterpolationTrace (p e : ℕ) (t : A) (φ : S →+ S) : Prop where
  inverseLinear : IsFrobeniusInverseLinear p e φ
  homogeneous (N : ℕ) (f : S) : f.IsHomogeneous (p ^ e * N + 3 * (p ^ e - 1)) →
    (φ f).IsHomogeneous N
  top : φ ((algebraMap A S t * interpolationDelta) ^ (p ^ e - 1)) = 1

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

/-- For each sufficiently large Frobenius exponent, the trace (7) can be
normalized before passing to the quotient. This statement is on each
selected homogeneous piece and retains the three membership estimates. -/
theorem exists_normalized_interpolation_projection [IsLocalRing A] {p : ℕ} [ExpChar S p]
    (hp : 1 < p) {t : A} (ht : t ∈ IsLocalRing.maximalIdeal A)
    (trace : ℕ → S →+ S) (htrace : ∀ e, IsInterpolationTrace p e t (trace e))
    {ell M : ℕ} (hell : 0 < ell) :
    ∃ E : ℕ, ∀ e ≥ E, ∀ j < p ^ e, ∃ ψ : S →+ S,
      3 * ell < p ^ e ∧ IsFrobeniusInverseLinear p e ψ ∧
      ψ ((algebraMap A S t) ^ j * (interpolationDelta ^ 4) ^ ell) = 1 ∧
      (∀ n f, f ∈ interpolationPiece t (p ^ e * n + 3 * ell) →
        (ψ f).IsHomogeneous (4 * n) ∧
        ∀ d, ψ f ∈ interpolationIdeal t MvPolynomial.X d ^ n ⊔
          Ideal.span {algebraMap A S t ^ M}) := by
  obtain ⟨Q, hQ⟩ := exists_interpolation_multiplier (M := M) ht hell
  refine ⟨Q, fun e he j hj ↦ ?_⟩
  let q := p ^ e
  let tS := algebraMap A S t
  obtain ⟨G, hsmall, hGdeg, hGmem, hGmod⟩ := hQ q (he.trans (Nat.lt_pow_self hp).le)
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

end FRegularity
