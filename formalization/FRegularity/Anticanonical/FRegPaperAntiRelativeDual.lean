module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Nakayama
public import FRegularity.Koszul.FRegPaperIdealDual

/-!
# Localizing relative dual ideals

If B is finite free over P, M is the radical of a maximal ideal m
extended from P, and J represents Hom_P(B,P), then B_M is finite free
over P_m and the image of J represents Hom_{P_m}(B_M,P_m).
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
namespace FRegularity.PaperAnti
open scoped Pointwise
open Module PaperDual

universe u
variable {P B : Type u} [CommRing P] [CommRing B] [Algebra P B]

theorem radical_cover (I : Ideal P) [I.IsMaximal] (M : Ideal B) [M.IsMaximal]
    (h : (I.map (algebraMap P B)).radical = M) :
    Algebra.algebraMapSubmonoid B I.primeCompl ≤ M.primeCompl := by
  have hi : I ≤ M.comap (algebraMap P B) :=
    Ideal.map_le_iff_le_comap.mp (Ideal.le_radical.trans_eq h)
  have he := Ideal.IsMaximal.eq_of_le (inferInstance : I.IsMaximal)
    (Ideal.IsPrime.ne_top (inferInstance : (M.comap (algebraMap P B)).IsPrime)) hi
  rintro _ ⟨x,hx,rfl⟩
  exact fun hb ↦ hx (he.symm ▸ (show x ∈ M.comap (algebraMap P B) from hb))

theorem radical_dvd [Module.Finite P B] (I : Ideal P) [I.IsMaximal]
    (M : Ideal B) [M.IsMaximal] (h : (I.map (algebraMap P B)).radical = M)
    (x : B) (hx : x ∈ M.primeCompl) :
    ∃ y ∈ Algebra.algebraMapSubmonoid B I.primeCompl, x ∣ y := by
  let J : Ideal B := Ideal.span {x}
  have htop : J ⊔ I.map (algebraMap P B) = ⊤ := by
    by_contra hne
    obtain ⟨N,hN,hsub⟩ := Ideal.exists_le_maximal _ hne
    have hm : M ≤ N := by
      rw [← h]
      exact hN.isPrime.radical_le_iff.mpr (le_sup_right.trans hsub)
    have he := Ideal.IsMaximal.eq_of_le (inferInstance : M.IsMaximal) hN.ne_top hm
    apply hx
    rw [he]
    exact hsub (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton x)))
  have hs : (⊤ : Submodule P B) ≤ J.restrictScalars P ⊔ I • (⊤ : Submodule P B) := by
    rw [Ideal.smul_top_eq_map,← Submodule.restrictScalars_sup,htop]
    exact le_rfl
  obtain ⟨r,hr,hd⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := P) (M := B)) le_rfl hs
  have hr' : r ∈ I.primeCompl := by
    intro hh
    have he := I.sub_mem hh hr
    rw [sub_sub_cancel] at he
    exact (inferInstance : I.IsMaximal).ne_top (I.eq_top_iff_one.mpr he)
  refine ⟨_,⟨r,hr',rfl⟩,Ideal.mem_span_singleton.mp ?_⟩
  have h1 : r • (1:B) ∈ J := hd (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  rwa [Algebra.smul_def,mul_one] at h1

theorem radical_localization [Module.Finite P B] (I : Ideal P) [I.IsMaximal]
    (M : Ideal B) [M.IsMaximal] (h : (I.map (algebraMap P B)).radical = M)
    (R : Type u) [CommRing R] [Algebra B R] [IsLocalization.AtPrime R M] :
    IsLocalization (Algebra.algebraMapSubmonoid B I.primeCompl) R := by
  exact (IsLocalization.iff_of_le_of_exists_dvd (S := R) _ _ (radical_cover I M h)
    (radical_dvd I M h)).mpr (inferInstance : IsLocalization.AtPrime R M)

section Dual
variable {ι : Type*} [Fintype ι]
variable (S : Submonoid P) (A R : Type u) [CommRing A] [CommRing R]
  [Algebra P A] [Algebra B R] [Algebra P R] [Algebra A R]
  [IsScalarTower P B R] [IsScalarTower P A R] [IsLocalization S A]
  [IsLocalization (Algebra.algebraMapSubmonoid B S) R] (J : Ideal B)
include S

theorem localize_dual (e : Basis ι P B) (d : IdealDual P B J) :
    Nonempty (IdealDual A R (J.map (algebraMap B R))) := by
  classical
  let T := J.map (algebraMap B R)
  let D := (Algebra.idealMap R J).restrictScalars P
  have : IsLocalizedModule S D := IsLocalizedModule.restrictScalars S (Algebra.idealMap R J)
  let E := e.localizationLocalization A S R
  let j := e.dualBasis.map d.equiv
  let W := j.ofIsLocalizedModule A S D
  let L : Module.Dual A R ≃ₗ[A] T := E.dualBasis.repr.trans W.repr.symm
  let F : Module.Dual A R →ₗ[A] R := (T.subtype.restrictScalars A).comp L.toLinearMap
  have hbase (ψ : Module.Dual A R) (φ : Module.Dual P B)
      (hc : ∀ i, ψ (algebraMap B R (e i)) = algebraMap P A (φ (e i))) :
      F ψ = algebraMap B R (d.equiv φ) := by
    suffices h : L ψ = D (d.equiv φ) from congrArg Subtype.val h
    apply W.repr.injective
    ext i
    change W.repr (W.repr.symm (E.dualBasis.repr ψ)) i = _
    rw [LinearEquiv.apply_symm_apply,Basis.dualBasis_repr]
    unfold W E j
    rw [Basis.ofIsLocalizedModule_repr_apply,Basis.map_repr,Basis.localizationLocalization_apply,
      LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,Basis.dualBasis_repr]
    exact hc i
  have hbasic (i : ι) : F (E.dualBasis i) = algebraMap B R (d.equiv (e.dualBasis i)) := by
    apply hbase
    intro j
    rw [Basis.dualBasis_apply,Basis.dualBasis_apply]
    exact Basis.localizationLocalization_repr_algebraMap A S R e _ _
  have hbasis (i : ι) :
      F.comp (LinearMap.mulLeft A (E i)).dualMap = (LinearMap.mulLeft A (E i)).comp F := by
    apply E.dualBasis.ext
    intro l
    change F ((E.dualBasis l).comp (LinearMap.mulLeft A (E i))) = E i * F (E.dualBasis l)
    rw [hbasic]
    have h : F ((E.dualBasis l).comp (LinearMap.mulLeft A (E i))) =
        algebraMap B R (d.equiv ((e.dualBasis l).comp (LinearMap.mulLeft P (e i)))) := by
      apply hbase
      intro j'
      rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulLeft_apply,
        Basis.dualBasis_apply,Basis.dualBasis_apply]
      unfold E
      rw [Basis.localizationLocalization_apply,← map_mul,
        Basis.localizationLocalization_repr_algebraMap]
    rw [h,d.mult,map_mul]
    exact congrArg (· * _) (Basis.localizationLocalization_apply A S R e i).symm
  refine ⟨⟨L,fun b ψ ↦ ?_⟩⟩
  let act : R →ₗ[A] Module.Dual A R := {
    toFun := fun x ↦ ψ.comp (LinearMap.mulLeft A x)
    map_add' := by intro x y; ext w; simp [add_mul]
    map_smul' := by intro c x; ext w; simp }
  have hact : F.comp act = LinearMap.mulRight A (F ψ) := by
    apply E.ext
    intro i
    exact DFunLike.congr_fun (hbasis i) ψ
  exact DFunLike.congr_fun hact b

end Dual
end FRegularity.PaperAnti
