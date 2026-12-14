module

public import FRegularity.Foundations.FRegularStrong

/-!
# Localizing Frobenius coefficient maps

Writing fractions with a `p ^ e`-th power as denominator gives a direct
extension formula for any inverse Frobenius-linear additive map.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {p : ℕ} [ExpChar R p] {M : Submonoid R} [IsLocalization M S]

open IsLocalization (mk')

/-- Every element of a localization has a fraction presentation in which
the denominator is a `p ^ e`-th power. -/
theorem mk'_frobeniusDenominator_surjective (e : ℕ) :
    Function.Surjective (fun x : R × M => mk' S x.1 (x.2 ^ (p ^ e))) := by
  intro z
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
  refine ⟨(x * (s : R) ^ (p ^ e - 1), s), IsLocalization.mk'_eq_iff_eq'.mpr ?_⟩
  simp only [SubmonoidClass.coe_pow, mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (Nat.one_le_of_lt (expChar_pow_pos R p e))]

/-- Equal fractions with Frobenius-power denominators have equal cross
products after multiplication by a Frobenius-power factor from the submonoid. -/
theorem exists_frobenius_cross_mul_eq_of_mk'_eq {e : ℕ}
    {x y : R} {a b : M} (heq : mk' S x (a ^ (p ^ e)) = mk' S y (b ^ (p ^ e))) :
    ∃ c : M, ((c : R) * b) ^ (p ^ e) * x = ((c : R) * a) ^ (p ^ e) * y := by
  obtain ⟨c, hc⟩ := IsLocalization.eq.mp heq
  refine ⟨c, ?_⟩
  have hpow : (c : R) ^ (p ^ e) = (c : R) ^ (p ^ e - 1) * c := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt (expChar_pow_pos R p e))]
  simpa only [mul_pow, hpow, mul_assoc, SubmonoidClass.coe_pow] using
    congrArg (fun z : R => (c : R) ^ (p ^ e - 1) * z) hc

private theorem mk'_eq_of_mk'_frobeniusDenominator_eq {e : ℕ} {φ : R →+ R}
    (hφ : IsFrobeniusInverseLinear p e φ) {x y : R} {a b : M}
    (heq : mk' S x (a ^ (p ^ e)) = mk' S y (b ^ (p ^ e))) :
    mk' S (φ x) a = mk' S (φ y) b := by
  obtain ⟨c, hreorder⟩ := exists_frobenius_cross_mul_eq_of_mk'_eq (p := p) (e := e) heq
  apply IsLocalization.eq.mpr
  refine ⟨c, ?_⟩
  have hφ' (r z : R) : φ (r ^ (p ^ e) * z) = r * φ z := hφ r z
  simpa only [hφ', mul_assoc] using congrArg φ hreorder

private noncomputable def localizationProjectionFun (e : ℕ) (φ : R →+ R)
    (z : S) : S :=
  let x := mk'_frobeniusDenominator_surjective (M := M) (p := p) e z |>.choose
  mk' S (φ x.1) x.2

private theorem localizationProjectionFun_mk' {e : ℕ} {φ : R →+ R}
    (hφ : IsFrobeniusInverseLinear p e φ) (x : R) (s : M) :
    localizationProjectionFun (S := S) (M := M) (p := p) e φ
      (mk' S x (s ^ (p ^ e))) = mk' S (φ x) s :=
  mk'_eq_of_mk'_frobeniusDenominator_eq hφ
    (mk'_frobeniusDenominator_surjective (M := M) (p := p) e _).choose_spec

/-- Extend an inverse Frobenius-linear map to any localization. -/
noncomputable def localizeFrobeniusInverseLinear {e : ℕ} {φ : R →+ R}
    (hφ : IsFrobeniusInverseLinear p e φ) : S →+ S where
  toFun := localizationProjectionFun (M := M) (p := p) e φ
  map_zero' := by
    simpa only [IsLocalization.mk'_zero, map_zero] using
      localizationProjectionFun_mk' (S := S) hφ 0 (1 : M)
  map_add' := by
    intro z w
    obtain ⟨⟨x, s⟩, rfl⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p) e z
    obtain ⟨⟨y, t⟩, rfl⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p) e w
    rw [← IsLocalization.mk'_add, ← mul_pow, localizationProjectionFun_mk' hφ,
      localizationProjectionFun_mk' hφ, localizationProjectionFun_mk' hφ,
      ← IsLocalization.mk'_add]
    change mk' S (φ (x * (t : R) ^ (p ^ e) + y * (s : R) ^ (p ^ e))) (s * t) =
      mk' S (φ x * t + φ y * s) (s * t)
    rw [map_add, mul_comm x, mul_comm y, hφ t x, hφ s y, smul_eq_mul, smul_eq_mul,
      mul_comm (t : R), mul_comm (s : R)]

/-- The extension evaluates on fractions with a Frobenius-power denominator
by applying the map to the numerator and taking the original denominator. -/
theorem localizeFrobeniusInverseLinear_mk' {e : ℕ} {φ : R →+ R}
    (hφ : IsFrobeniusInverseLinear p e φ) (x : R) (s : M) :
    localizeFrobeniusInverseLinear (S := S) (M := M) hφ (mk' S x (s ^ (p ^ e))) =
      mk' S (φ x) s := by
  exact localizationProjectionFun_mk' hφ x s

@[simp]
theorem localizeFrobeniusInverseLinear_algebraMap {e : ℕ} {φ : R →+ R}
    (hφ : IsFrobeniusInverseLinear p e φ) (x : R) :
    localizeFrobeniusInverseLinear (S := S) (M := M) hφ (algebraMap R S x) =
      algebraMap R S (φ x) := by
  simpa only [one_pow, IsLocalization.mk'_one] using
    localizeFrobeniusInverseLinear_mk' (S := S) hφ x (1 : M)

/-- The extension retains inverse Frobenius linearity over the localized ring. -/
theorem isFrobeniusInverseLinear_localize {e : ℕ} {φ : R →+ R}
    (hφ : IsFrobeniusInverseLinear p e φ) :
    IsFrobeniusInverseLinear p e (localizeFrobeniusInverseLinear (S := S) (M := M) hφ) := by
  intro r z
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M r
  obtain ⟨⟨y, t⟩, rfl⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p) e z
  rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, ← mul_pow,
    localizeFrobeniusInverseLinear_mk' hφ, smul_eq_mul,
    localizeFrobeniusInverseLinear_mk' hφ, ← IsLocalization.mk'_mul]
  exact congrArg (fun a => mk' S a (s * t)) (hφ x y)

/-- Strong Frobenius regularity in the splitting formulation localizes.
A split numerator gives a split fraction by multiplying the argument by
its denominator before applying the localized map. -/
theorem stronglyFRegular_localization (N : Submonoid R) [IsLocalization N S] [ExpChar S p]
    (hR : StronglyFRegular p R) :
    StronglyFRegular p S := by
  intro d hd
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq N d
  obtain ⟨e, he, φ, hφ, hx⟩ := hR x (IsLocalization.ne_zero_of_mk'_ne_zero hd)
  let ψ := localizeFrobeniusInverseLinear (M := N) (S := S) hφ
  have hψ := isFrobeniusInverseLinear_localize (S := S) (M := N) hφ
  refine ⟨e, he, ψ.comp (AddMonoidHom.mulLeft (algebraMap R S s)), ?_, ?_⟩
  · intro r z
    change ψ (algebraMap R S s * (r ^ (p ^ e) * z)) =
      r * ψ (algebraMap R S s * z)
    rw [mul_left_comm, hψ r _, smul_eq_mul]
  · change ψ (algebraMap R S s * mk' S x s) = 1
    rw [IsLocalization.mk'_spec', localizeFrobeniusInverseLinear_algebraMap hφ, hx, map_one]

end FRegularity
