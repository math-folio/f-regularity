module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation

/-!
# Transversality via first-order lifts

The coefficient field need not be perfect: a first-order lift is a ring
map to the dual numbers, not necessarily linear over the coefficient field.
-/

public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
namespace FRegularity.PaperCharts
open IsLocalRing TrivSqZeroExt

abbrev Jet (F : Type*) := TrivSqZeroExt F F

section
variable {R F : Type*} [CommRing R] [Field F]

/-- A first-order lift of a map extends through any localization on
which its reduction is defined. -/
theorem jet_localization {S : Type*} [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S]
    (ρ : S →+* F) (g : R →+* Jet F)
    (h : ∀ x : R, (g x).fst = ρ (algebraMap R S x)) :
    ∃ ψ : S →+* Jet F, (∀ x, (ψ x).fst = ρ x) ∧ ∀ y, ψ (algebraMap R S y) = g y := by
  have hu (m : M) : IsUnit (g m) :=
    isUnit_iff_isUnit_fst.mpr ((h _).symm ▸ (IsLocalization.map_units S m).map ρ)
  let ψ := IsLocalization.lift (S := S) hu
  have hm (x : R) : ψ (algebraMap R S x) = g x := IsLocalization.lift_eq hu x
  refine ⟨ψ, ?_, hm⟩
  have he : (fstHom F F F).toRingHom.comp ψ = ρ := by
    apply IsLocalization.ringHom_ext M
    ext x
    change (ψ (algebraMap R S x)).fst = ρ (algebraMap R S x)
    rw [hm, h]
  intro x
  exact DFunLike.congr_fun he x

/-- First-order lifting with prescribed values of the variables. -/
theorem jet_variables {ι : Type*} (ρ : MvPolynomial ι R →+* F)
    (g : R →+* Jet F) (h : ∀ x : R, (g x).fst = ρ (MvPolynomial.C x))
    (d : ι → F) :
    ∃ ψ : MvPolynomial ι R →+* Jet F, (∀ x, (ψ x).fst = ρ x) ∧
      (∀ y, ψ (MvPolynomial.C y) = g y) ∧ ∀ i, (ψ (MvPolynomial.X i)).snd = d i := by
  let x (i : ι) : Jet F := ⟨ρ (MvPolynomial.X i), d i⟩
  let ψ := MvPolynomial.eval₂Hom g x
  have hm (r : R) : ψ (MvPolynomial.C r) = g r := MvPolynomial.eval₂Hom_C _ _ _
  have hv (i : ι) : ψ (MvPolynomial.X i) = x i := MvPolynomial.eval₂Hom_X' _ _ _
  refine ⟨ψ, ?_, hm, fun i ↦ by rw [hv]; rfl⟩
  have he : (fstHom F F F).toRingHom.comp ψ = ρ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (ψ (MvPolynomial.C r)).fst = ρ (MvPolynomial.C r)
      rw [hm, h]
    · intro i
      change (ψ (MvPolynomial.X i)).fst = ρ (MvPolynomial.X i)
      rw [hv]
      rfl
  intro z
  exact DFunLike.congr_fun he z

/-- Multiplying two elements with vanishing residue kills their jets. -/
theorem jet_square [IsLocalRing R] (ψ : R →+* Jet (ResidueField R))
    (hψ : ∀ z, (ψ z).fst = residue R z) :
    maximalIdeal R ^ 2 ≤ RingHom.ker ψ := by
  rw [sq, Ideal.mul_le]
  intro r hr s hs
  have hr' := (residue_eq_zero_iff r).mpr hr
  have hs' := (residue_eq_zero_iff s).mpr hs
  apply RingHom.mem_ker.mpr
  rw [map_mul]
  ext <;> simp [hψ,hr',hs']

end

/-- Checking conormal independence at an arbitrary prime using field-valued
first-order points. Only lifts to the actual residue field are required. -/
theorem transverse_of_jet {R ι : Type} [CommRing R] [Fintype ι]
    (P : Ideal R) [P.IsPrime] (x : ι → R) (hx : ∀ i, x i ∈ P)
    (ht : ∀ {F : Type} [Field F] (ρ : R →+* F), (∀ z, ρ z = 0 ↔ z ∈ P) →
      ∀ a : ι → F, (∀ g : R →+* Jet F, (∀ z, (g z).fst = ρ z) →
        (∑ i, a i * (g (x i)).snd) = 0) → ∀ i, a i = 0) :
    let L := Localization.AtPrime P
    ∀ a : ι → L, (∑ i, a i * algebraMap _ L (x i)) ∈ maximalIdeal L ^ 2 →
      ∀ i, a i ∈ maximalIdeal L := by
  intro L
  let ρ := (residue L).comp (algebraMap R L)
  have hρ (z : R) : ρ z = 0 ↔ z ∈ P :=
    (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff L P z)
  intro a ha i
  refine (residue_eq_zero_iff _).mp (ht ρ hρ (fun j ↦ residue L (a j)) ?_ i)
  intro g hg
  obtain ⟨ψ,hψ,hs⟩ := jet_localization P.primeCompl (residue L) g hg
  have hz := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp (jet_square ψ hψ ha))
  have hz' (j : ι) : (g (x j)).fst = 0 := (hg _).trans ((hρ _).mpr (hx j))
  simp only [map_sum, map_mul, snd_sum, hs] at hz
  simpa only [snd_mul, hz', hψ, smul_eq_mul, op_smul_eq_smul, zero_mul, add_zero,
    snd_zero] using hz


section Equations

variable {R : Type*} [CommRing R]

/-- One of the three cyclic quadratic equations. -/
@[expose] def quad (t a b c X Z : R) : R := Z*a + t*X*c - (1+t^3)*b^2

/-- The determinant equation, after cancelling its unit factor. -/
@[expose] def cub (t a b c X Y Z : R) : R :=
  X*Y*Z + t*(X^2*a + Y^2*b + Z^2*c) - (1+t^3)^2*(a*b*c)

theorem map_quad {S : Type*} [CommRing S] (f : R →+* S) (t a b c X Z : R) :
    f (quad t a b c X Z) = quad (f t) (f a) (f b) (f c) (f X) (f Z) := by
  simp only [quad, map_sub, map_add, map_pow, map_one, map_mul]

theorem map_cub {S : Type*} [CommRing S] (f : R →+* S) (t a b c X Y Z : R) :
    f (cub t a b c X Y Z) = cub (f t) (f a) (f b) (f c) (f X) (f Y) (f Z) := by
  simp only [cub, map_sub, map_add, map_pow, map_one, map_mul]

end Equations

section Jacobian
variable {F : Type*} [Field F]

/-- The first three equations have independent differentials where
two small generators are nonzero.  When the third vanishes, the
parameter direction supplies the missing pivot in every characteristic. -/
theorem small_rank {t a b c X Y Z u v w : F}
    (he : 1 + t^3 ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : quad t a b c X Z = 0) (h2 : quad t c a b Z Y = 0)
    (hX : u*(t*c) + v*b = 0) (hY : v*(t*a) + w*c = 0) (hZ : u*a + w*(t*b) = 0)
    (hT : u*(X*c-3*t^2*b^2) + v*(Y*a-3*t^2*c^2) + w*(Z*b-3*t^2*a^2) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hu : u*c = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero he ha)
    linear_combination c*hZ - t*b*hY + t^2*a*hX
  have hv : v = 0 := by
    apply mul_right_cancel₀ hb
    linear_combination hX - t*hu
  subst v
  by_cases hc : c = 0
  · subst c
    simp only [quad, mul_zero, add_zero] at h0
    simp only [quad, mul_zero, zero_add] at h2
    have hab : a^3 = t*b^3 := by
      apply mul_left_cancel₀ he
      linear_combination t*b*h0 - a*h2
    have hw : w = 0 := by
      apply mul_right_cancel₀ (mul_ne_zero he (pow_ne_zero 3 hb))
      linear_combination a*hT + 3*t^2*b^2*hZ - w*b*h0 + 3*w*t^2*hab
    subst w
    exact ⟨(mul_eq_zero.mp (by simpa using hZ : u*a=0)).resolve_right ha,rfl,rfl⟩
  · exact ⟨(mul_eq_zero.mp hu).resolve_right hc, rfl,
      (mul_eq_zero.mp (by simpa using hY : w*c=0)).resolve_right hc⟩

/-- At the opposite chart, take the first two quadrics and the cubic.
If both other large variables vanish the cubic pivots on the first
small generator; otherwise it pivots on a large generator. -/
theorem large_rank {t X Y Z u v w : F} (ht : t ≠ 0) (hX : X ≠ 0)
    (ha : u*Z + v*(t*Y) + w*(t*X^2) = 0)
    (hb : v*X + w*(t*Y^2) = 0)
    (hc : u*(t*X) + w*(t*Z^2) = 0)
    (hY : w*(X*Z) = 0) (hZ : w*(X*Y) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hy : w*Y = 0 := by
    apply mul_right_cancel₀ hX
    linear_combination hZ
  have hz : w*Z = 0 := by
    apply mul_right_cancel₀ hX
    linear_combination hY
  have hv : v = 0 := by
    apply mul_right_cancel₀ hX
    linear_combination hb - t*Y*hy
  have hu : u = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero ht hX)
    linear_combination hc - t*Z*hz
  subst u v
  exact ⟨rfl, rfl, (mul_eq_zero.mp (by simpa using ha : w*(t*X^2)=0)).resolve_right
    (mul_ne_zero ht (pow_ne_zero 2 hX))⟩

end Jacobian

section Derivatives

variable {F : Type*} [Field F]

@[expose] def dquad (t a b c X Z dt da db dc dX dZ : F) : F :=
  dZ*a + Z*da + dt*X*c + t*dX*c + t*X*dc - 3*t^2*dt*b^2 - (1+t^3)*2*b*db

@[expose] def dcub (t X Y Z da db dc dX dY dZ : F) : F :=
  dX*Y*Z + X*dY*Z + X*Y*dZ + t*(X^2*da + Y^2*db + Z^2*dc)

lemma quad_snd (t a b c X Z : Jet F) :
    (quad t a b c X Z).snd =
      dquad t.fst a.fst b.fst c.fst X.fst Z.fst t.snd a.snd b.snd c.snd X.snd Z.snd := by
  simp only [quad, dquad, snd_sub, snd_add, fst_add, snd_mul, fst_mul, snd_one,
    fst_one, fst_pow, snd_pow, op_smul_eq_smul, smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

lemma cub_snd (t a b c X Y Z : Jet F) (ha : a.fst=0) (hb : b.fst=0) (hc : c.fst=0) :
    (cub t a b c X Y Z).snd =
      dcub t.fst X.fst Y.fst Z.fst a.snd b.snd c.snd X.snd Y.snd Z.snd := by
  simp only [cub, dcub, snd_sub, snd_add, fst_add, snd_mul, fst_mul, snd_one,
    fst_one, fst_pow, snd_pow, op_smul_eq_smul, smul_eq_mul, nsmul_eq_mul, ha, hb, hc]
  ring

/-- Convert the universal first-order vanishing to four field equalities. -/
theorem small_jacobian {t a b c X Y Z u v w : F}
    (he : 1 + t^3 ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : quad t a b c X Z = 0) (h2 : quad t c a b Z Y = 0)
    (h : ∀ dt dX dY dZ : F,
      u*dquad t a b c X Z dt 0 0 0 dX dZ +
      v*dquad t b c a Y X dt 0 0 0 dY dX +
      w*dquad t c a b Z Y dt 0 0 0 dZ dY = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  apply small_rank (u := u) (v := v) (w := w) he ha hb h0 h2
  · simpa [dquad] using h 0 1 0 0
  · simpa [dquad] using h 0 0 1 0
  · simpa [dquad] using h 0 0 0 1
  · simpa [dquad] using h 1 0 0 0

theorem large_jacobian {t X Y Z u v w : F} (ht : t ≠ 0) (hX : X ≠ 0)
    (h : ∀ da db dc dY dZ : F,
      u*dquad t 0 0 0 X Z 0 da db dc 0 dZ +
      v*dquad t 0 0 0 Y X 0 db dc da dY 0 +
      w*dcub t X Y Z da db dc 0 dY dZ = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  apply large_rank (u := u) (v := v) (w := w) (Y := Y) (Z := Z) ht hX
  · simpa [dquad,dcub] using h 1 0 0 0 0
  · simpa [dquad,dcub] using h 0 1 0 0 0
  · simpa [dquad,dcub] using h 0 0 1 0 0
  · simpa [dquad,dcub] using h 0 0 0 1 0
  · simpa [dquad,dcub] using h 0 0 0 0 1

end Derivatives


section Coordinates
variable {K : Type} [CommRing K]

/-- Arbitrary first-order motion of one coefficient inside the base. -/
@[expose] def ParameterDirection (t : K) : Prop :=
  ∀ {F : Type} [Field F] (ρ : K →+* F) (dt : F),
    ∃ ψ : K →+* Jet F, (∀ x, (ψ x).fst = ρ x) ∧ (ψ t).snd = dt

theorem ParameterDirection.localization {t : K} (ht : ParameterDirection t)
    {S : Type} [CommRing S] [Algebra K S] (M : Submonoid K) [IsLocalization M S] :
    ParameterDirection (algebraMap K S t) := by
  intro F _ ρ dt
  obtain ⟨g,hg,hdt⟩ := ht (ρ.comp (algebraMap K S)) dt
  obtain ⟨ψ,hψ,he⟩ := jet_localization M ρ g hg
  exact ⟨ψ,hψ,by rw [he,hdt]⟩

theorem parameter_X : ParameterDirection (Polynomial.X : Polynomial K) := by
  intro F _ ρ dt
  let ι := (inlHom F F).comp (ρ.comp Polynomial.C)
  let x : Jet F := ⟨ρ Polynomial.X,dt⟩
  let ψ := Polynomial.eval₂RingHom ι x
  have hm (r : K) : ψ (Polynomial.C r) = ι r := by simp [ψ]
  have hx : ψ Polynomial.X = x := by simp [ψ]
  refine ⟨ψ, ?_, by rw [hx]; rfl⟩
  have he : (fstHom F F F).toRingHom.comp ψ = ρ := by
    apply Polynomial.ringHom_ext
    · intro r
      change (ψ (Polynomial.C r)).fst = ρ (Polynomial.C r)
      rw [hm]
      rfl
    · change (ψ Polynomial.X).fst = ρ Polynomial.X
      rw [hx]
      rfl
  exact fun z ↦ DFunLike.congr_fun he z

/-- The seven independent directions used over the prime field. -/
@[expose] def Movable (t a b c X Y Z : K) : Prop :=
  ∀ {F : Type} [Field F] (ρ : K →+* F) (dt da db dc dX dY dZ : F),
    ∃ ψ : K →+* Jet F, (∀ z, (ψ z).fst = ρ z) ∧ (ψ t).snd = dt ∧
      (ψ a).snd = da ∧ (ψ b).snd = db ∧ (ψ c).snd = dc ∧
      (ψ X).snd = dX ∧ (ψ Y).snd = dY ∧ (ψ Z).snd = dZ

theorem Movable.rotate {t a b c X Y Z : K} (h : Movable t a b c X Y Z) :
    Movable t b c a Y Z X := by
  intro F _ ρ dt da db dc dX dY dZ
  obtain ⟨ψ,hψ,ht,hc,ha,hb,hZ,hX,hY⟩ := h ρ dt dc da db dZ dX dY
  exact ⟨ψ,hψ,ht,ha,hb,hc,hX,hY,hZ⟩

open MvPolynomial in
theorem movable_polynomial {t : K} (ht : ParameterDirection t) :
    Movable (K := MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K))
      (C (C t)) (X 0) (X 1) (X 2) (C (X 0)) (C (X 1)) (C (X 2)) := by
  intro F _ ρ dt da db dc dX dY dZ
  let σ := ρ.comp (C (σ := Fin 3))
  obtain ⟨g,hg,gt⟩ := ht (σ.comp C) dt
  obtain ⟨ψ,hψ,he,hv⟩ := jet_variables σ g hg ![dX,dY,dZ]
  obtain ⟨φ,hφ,hb,hw⟩ := jet_variables ρ ψ hψ ![da,db,dc]
  refine ⟨φ,hφ,?_,hw 0,hw 1,hw 2,?_,?_,?_⟩
  · rw [hb,he,gt]
  · rw [hb]; exact hv 0
  · rw [hb]; exact hv 1
  · rw [hb]; exact hv 2

end Coordinates

end FRegularity.PaperCharts
