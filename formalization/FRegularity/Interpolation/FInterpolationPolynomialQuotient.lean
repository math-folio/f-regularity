module

public import FRegularity.Interpolation.FInterpolationPolynomialGate
public import FRegularity.Interpolation.FInterpolationPolynomialTrace

/-!
# The normalized interpolation map with values in the adic quotient of (B)
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u

variable {A : Type u} [CommRing A]

local notation "S" => InterpolationPolynomialRing A

/-- The (t^M) ideal of the polynomial ring. -/
@[expose] noncomputable def interpolationParameterIdeal (t : A) (M : ℕ) : Ideal S :=
  Ideal.span {algebraMap A S t ^ M}

/-- The (t^M) ideal of the graded algebra. -/
@[expose] noncomputable def interpolationAdicIdeal (t : A) (M : ℕ) : Ideal (interpolationAlgebra t) :=
  (Ideal.span {algebraMap A (interpolationAlgebra t) t}) ^ M

/-- Inclusion from the graded algebra followed by polynomial reduction modulo (t^M). -/
@[expose] noncomputable def interpolationReduction (t : A) (M : ℕ) :
    interpolationAlgebra t →+* (S ⧸ interpolationParameterIdeal t M) :=
  (Ideal.Quotient.mk _).comp (interpolationAlgebra t).val.toRingHom

/-- The simultaneous lifting assertion of Lemma 1 for components modulo (t^M). -/
@[expose] def InterpolationGluing (t : A) (M : ℕ) : Prop :=
  ∀ (n : ℕ) (f : S), f.IsHomogeneous (4 * n) →
    (∀ d, f ∈ interpolationIdeal t MvPolynomial.X d ^ n ⊔ interpolationParameterIdeal t M) →
    ∃ g ∈ interpolationPiece t n, f - g ∈ interpolationParameterIdeal t M

/-- The saturation assertion of Lemma 1 for the inclusion of the graded algebra. -/
@[expose] def InterpolationSaturation (t : A) (M : ℕ) : Prop :=
  RingHom.ker (interpolationReduction t M) = interpolationAdicIdeal t M

/-- The element (delta) in the graded algebra. -/
@[expose] noncomputable def interpolationWitness (t : A) : interpolationAlgebra t :=
  ⟨interpolationDelta ^ 4, mem_interpolationAlgebra_of_piece (interpolationWitness_mem_piece t)⟩

theorem interpolationGate_witness (t : A) (q ell j : ℕ) :
    interpolationDegreeGate q ell ((algebraMap A S t) ^ j * (interpolationDelta ^ 4) ^ ell) =
      (algebraMap A S t) ^ j * (interpolationDelta ^ 4) ^ ell := by
  have htdeg : (algebraMap A S t).IsHomogeneous 0 := by
    simpa only [MvPolynomial.algebraMap_eq] using MvPolynomial.isHomogeneous_C (σ := Fin 3) t
  have hdeg : ((algebraMap A S t) ^ j * (interpolationDelta ^ 4) ^ ell).IsHomogeneous
      (4 * (3 * ell)) := by
    simpa only [zero_mul, zero_add, Nat.mul_assoc, Nat.mul_comm 3 4] using
      (htdeg.pow j).mul ((interpolationDelta_homogeneous.pow 4).pow ell)
  rw [interpolationDegreeGate_homogeneous hdeg, ite_eq_left rfl]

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

/-- Equation (7), normalized on (t^j delta^ell) and valued in (B/t^MB).
The lifting and saturation assertions of Lemma 1 are explicit hypotheses. -/
theorem exists_interpolation_quotient_projection [IsLocalRing A] {p : ℕ} [ExpChar S p]
    (hp : 1 < p) {t : A} (ht : t ∈ IsLocalRing.maximalIdeal A)
    (trace : ℕ → S →+ S) (htrace : ∀ e, IsInterpolationTrace p e t (trace e))
    {ell M : ℕ} (hell : 0 < ell) (hglue : InterpolationGluing t M)
    (hsat : InterpolationSaturation t M) :
    ∃ E : ℕ, ∀ e ≥ E, ∀ j < p ^ e,
      ∃ φ : interpolationAlgebra t →+ (interpolationAlgebra t ⧸ interpolationAdicIdeal t M),
        IsFrobeniusInverseLinear p e φ ∧
        φ ((algebraMap A (interpolationAlgebra t) t) ^ j * interpolationWitness t ^ ell) = 1 := by
  obtain ⟨E, hE⟩ := exists_normalized_interpolation_projection hp ht trace htrace (M := M) hell
  refine ⟨E, fun e he j hj ↦ ?_⟩
  obtain ⟨ψ, hsmall, hψ, hψw, hψval⟩ := hE e he j hj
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

end FRegularity
