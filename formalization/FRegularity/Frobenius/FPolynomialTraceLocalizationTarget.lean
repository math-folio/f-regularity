module

public import FRegularity.Frobenius.FPolynomialTraceLocalization

/-!
# Localizing inverse Frobenius-linear maps with a module as target
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {p : ℕ} [ExpChar R p] {M : Submonoid R} [IsLocalization M S]
  {T : Type w} [AddCommGroup T] [Module R T] [Module S T] [IsScalarTower R S T]

open IsLocalization (mk')

omit [Module R T] [IsScalarTower R S T] in
private theorem fraction_smul_cancel (s : M) (z : T) :
    algebraMap R S s • (mk' S 1 s • z) = z := by
  rw [smul_smul, IsLocalization.mk'_spec', map_one, one_smul]

private theorem fraction_smul_cross (a b : M) (z : T) :
    algebraMap R S (a * b : M) • (mk' S 1 a • z) = (b : R) • z := by
  rw [smul_smul, Submonoid.coe_mul, map_mul, mul_right_comm,
    IsLocalization.mk'_spec', map_one, one_mul, IsScalarTower.algebraMap_smul]

private theorem coe_frobenius_fraction_eval_eq {e : ℕ} {φ : R →+ T}
    (hφ : IsFrobeniusInverseLinear p e φ) {x y : R} {a b : M}
    (heq : mk' S x (a ^ (p ^ e)) = mk' S y (b ^ (p ^ e))) :
    mk' S 1 a • φ x = mk' S 1 b • φ y := by
  obtain ⟨c, hreorder⟩ := exists_frobenius_cross_mul_eq_of_mk'_eq (p := p) (e := e) heq
  apply (IsLocalization.map_units S (a * (c * b))).smul_left_cancel.mp
  rw [fraction_smul_cross, show a * (c * b) = b * (c * a) by ac_rfl, fraction_smul_cross]
  exact (hφ (c * b : M) x).symm.trans ((congrArg φ hreorder).trans (hφ (c * a : M) y))

private noncomputable def localizationToModuleFun (e : ℕ) (φ : R →+ T)
    (z : S) : T :=
  let x := mk'_frobeniusDenominator_surjective (M := M) (p := p) e z |>.choose
  mk' S 1 x.2 • φ x.1

private theorem localizationToModuleFun_mk' {e : ℕ} {φ : R →+ T}
    (hφ : IsFrobeniusInverseLinear p e φ) (x : R) (s : M) :
    localizationToModuleFun (S := S) (M := M) (p := p) e φ
      (mk' S x (s ^ (p ^ e))) = mk' S 1 s • φ x :=
  coe_frobenius_fraction_eval_eq hφ
    (mk'_frobeniusDenominator_surjective (M := M) (p := p) e _).choose_spec

/-- Extend an inverse Frobenius-linear map whose target is already a module
over the localized ring. -/
noncomputable def localizeFrobeniusInverseLinearToModule {e : ℕ} {φ : R →+ T}
    (hφ : IsFrobeniusInverseLinear p e φ) : S →+ T where
  toFun := localizationToModuleFun (M := M) (p := p) e φ
  map_zero' := by
    simpa only [IsLocalization.mk'_zero, map_zero, smul_zero] using
      localizationToModuleFun_mk' (S := S) hφ 0 (1 : M)
  map_add' := by
    intro z w
    obtain ⟨⟨x, s⟩, rfl⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p) e z
    obtain ⟨⟨y, t⟩, rfl⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p) e w
    rw [← IsLocalization.mk'_add, ← mul_pow, localizationToModuleFun_mk' hφ,
      localizationToModuleFun_mk' hφ, localizationToModuleFun_mk' hφ]
    apply (IsLocalization.map_units S (s * t)).smul_left_cancel.mp
    rw [fraction_smul_cancel, smul_add, fraction_smul_cross, mul_comm s t,
      fraction_smul_cross]
    change φ (x * (t : R) ^ (p ^ e) + y * (s : R) ^ (p ^ e)) =
      (t : R) • φ x + (s : R) • φ y
    rw [map_add, mul_comm x, mul_comm y, hφ t x, hφ s y]

/-- Evaluate the localized map on a fraction with a Frobenius-power denominator. -/
theorem localizeFrobeniusInverseLinearToModule_mk' {e : ℕ} {φ : R →+ T}
    (hφ : IsFrobeniusInverseLinear p e φ) (x : R) (s : M) :
    localizeFrobeniusInverseLinearToModule (S := S) (M := M) hφ (mk' S x (s ^ (p ^ e))) =
      mk' S 1 s • φ x := by
  exact localizationToModuleFun_mk' hφ x s

@[simp]
theorem localizeFrobeniusInverseLinearToModule_algebraMap {e : ℕ} {φ : R →+ T}
    (hφ : IsFrobeniusInverseLinear p e φ) (x : R) :
    localizeFrobeniusInverseLinearToModule (S := S) (M := M) hφ (algebraMap R S x) =
      φ x := by
  simpa only [one_pow, IsLocalization.mk'_one, map_one, one_smul] using
    localizeFrobeniusInverseLinearToModule_mk' (S := S) hφ x (1 : M)

/-- The localized map is inverse Frobenius-linear over the localized ring. -/
theorem isFrobeniusInverseLinear_localize_toModule {e : ℕ} {φ : R →+ T}
    (hφ : IsFrobeniusInverseLinear p e φ) :
    IsFrobeniusInverseLinear p e (localizeFrobeniusInverseLinearToModule (S := S) (M := M) hφ) := by
  intro r z
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M r
  obtain ⟨⟨y, t⟩, rfl⟩ := mk'_frobeniusDenominator_surjective (M := M) (p := p) e z
  rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, ← mul_pow,
    localizeFrobeniusInverseLinearToModule_mk' hφ,
    localizeFrobeniusInverseLinearToModule_mk' hφ]
  rw [hφ x y, ← IsScalarTower.algebraMap_smul S x (φ y), smul_smul, smul_smul]
  congr 1
  rw [mul_comm, ← IsLocalization.mk'_one (M := M) S x, ← IsLocalization.mk'_mul,
    one_mul, mul_one, ← IsLocalization.mk'_mul, mul_one]

/-- Localize an inverse Frobenius-linear map to a quotient, preserving a
specified element sent to one. -/
theorem exists_frobeniusInverseLinear_quotient_localization
    (N : Submonoid R) [IsLocalization N S] {I : Ideal R} {e : ℕ}
    {φ : R →+ (R ⧸ I)} (hφ : IsFrobeniusInverseLinear p e φ) {x : R} (hx : φ x = 1) :
    ∃ ψ : S →+ (S ⧸ I.map (algebraMap R S)),
      IsFrobeniusInverseLinear p e ψ ∧ ψ (algebraMap R S x) = 1 := by
  let J := I.map (algebraMap R S)
  let f := Ideal.quotientMap J (algebraMap R S) Ideal.le_comap_map
  let g := f.toAddMonoidHom.comp φ
  have hg : IsFrobeniusInverseLinear p e g := by
    intro r z
    change f (φ (r ^ (p ^ e) * z)) = r • f (φ z)
    rw [hφ r z, Algebra.smul_def, Algebra.smul_def, map_mul, Ideal.quotientMap_algebraMap,
      Ideal.Quotient.mk_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      IsScalarTower.algebraMap_apply R S (S ⧸ J)]
  refine ⟨localizeFrobeniusInverseLinearToModule (S := S) (M := N) hg,
    isFrobeniusInverseLinear_localize_toModule hg, ?_⟩
  rw [localizeFrobeniusInverseLinearToModule_algebraMap]
  change f (φ x) = 1
  rw [hx, map_one]

end FRegularity
