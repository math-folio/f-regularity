module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.Algebra.CharP.Lemmas

/-! Preliminary components of the geometrically regular formal-fiber proof:
cofinal and scalar-restricted completions, and flat Frobenius after field
base change of a relative Frobenius pushout. The completion Frobenius
pushout is a separate assembly step. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits

open Ideal AdicCompletion
namespace FRegularity.Excellence.GBridge
noncomputable section
variable {R : Type} [CommRing R]
theorem eval_factor (I : Ideal R) {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (evalₐ I n x) = evalₐ I m x := by
  have hh := x.prop h
  let f := (Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (I^m))).toAlgHom
  have w := congrArg f hh
  refine Eq.trans ?_ w
  change Ideal.Quotient.factor _ ((Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (I^n))) (x.val n)) = _
  generalize z : x.val n = y
  refine Quotient.inductionOn' y ?_
  intro a
  rfl
theorem pow_le_at (I J : Ideal R) (k : ℕ) (h : I^k ≤ J) (n : ℕ) : I^(k*n) ≤ J^n := by
  rw [pow_mul]
  exact Ideal.pow_right_mono h n

def compareFn (I J : Ideal R) (k : ℕ) (h : I^k ≤ J) (n : ℕ) :
    AdicCompletion I R →ₐ[R] R ⧸ J^n :=
  (Ideal.Quotient.factorₐ R (pow_le_at I J k h n)).comp (evalₐ I (k*n))
theorem compareCompat (I J : Ideal R) (k : ℕ) (h : I^k ≤ J) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp (compareFn I J k h n)
      = compareFn I J k h m := by
  apply AlgHom.ext
  intro x
  simp only [compareFn,AlgHom.comp_apply]
  rw [← eval_factor I (Nat.mul_le_mul_left k hmn) x]
  generalize y : evalₐ I (k*n) x = z
  refine Quotient.inductionOn' z ?_
  intro a
  rfl
def compare (I J : Ideal R) (k : ℕ) (h : I^k ≤ J) :
    AdicCompletion I R →ₐ[R] AdicCompletion J R :=
  liftAlgHom J (compareFn I J k h) (fun hmn ↦ compareCompat I J k h hmn)
theorem eval_compare (I J : Ideal R) (k : ℕ) (h : I^k ≤ J) (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (compare I J k h x) =
      Ideal.Quotient.factor (pow_le_at I J k h n) (evalₐ I (k*n) x) :=
  evalₐ_liftAlgHom J (compareFn I J k h) (fun hmn ↦ compareCompat I J k h hmn) n x

def compareIdFn (I J : Ideal R) (h : I ≤ J) (n : ℕ) :
    AdicCompletion I R →ₐ[R] R ⧸ J^n :=
  (Ideal.Quotient.factorₐ R (Ideal.pow_right_mono h n)).comp (evalₐ I n)
theorem compareIdCompat (I J : Ideal R) (h : I ≤ J) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp (compareIdFn I J h n)
      = compareIdFn I J h m := by
  apply AlgHom.ext
  intro x
  simp only [compareIdFn,AlgHom.comp_apply]
  rw [← eval_factor I hmn x]
  generalize y : evalₐ I n x = z
  refine Quotient.inductionOn' z ?_
  intro a
  rfl
def compareId (I J : Ideal R) (h : I ≤ J) :
    AdicCompletion I R →ₐ[R] AdicCompletion J R :=
  liftAlgHom J (compareIdFn I J h) (fun hmn ↦ compareIdCompat I J h hmn)
theorem eval_compareId (I J : Ideal R) (h : I ≤ J) (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (compareId I J h x) =
      Ideal.Quotient.factor (Ideal.pow_right_mono h n) (evalₐ I n x) :=
  evalₐ_liftAlgHom J (compareIdFn I J h) (fun hmn ↦ compareIdCompat I J h hmn) n x
theorem cofinal_comp (I J : Ideal R) (k : ℕ) (hk : 1 ≤ k) (h : I^k ≤ J)
    (hJI : J ≤ I) (x : AdicCompletion I R) :
    compareId J I hJI (compare I J k h x) = x := by
  apply ext_evalₐ
  intro n
  rw [eval_compareId, eval_compare]
  rw [← eval_factor I (show n ≤ k * n by simpa using Nat.mul_le_mul_right n hk) x]
  generalize evalₐ I (k*n) x = z
  refine Quotient.inductionOn' z ?_
  intro a
  rfl
theorem cofinal_comp' (I J : Ideal R) (k : ℕ) (hk : 1 ≤ k) (h : I^k ≤ J)
    (hJI : J ≤ I) (x : AdicCompletion J R) :
    compare I J k h (compareId J I hJI x) = x := by
  apply ext_evalₐ
  intro n
  rw [eval_compare, eval_compareId]
  rw [← eval_factor J (show n ≤ k * n by simpa using Nat.mul_le_mul_right n hk) x]
  generalize evalₐ J (k*n) x = z
  refine Quotient.inductionOn' z ?_
  intro a
  rfl
def cofinal (I J : Ideal R) (k : ℕ) (hk : 1 ≤ k) (h : I^k ≤ J) (hJI : J ≤ I) :
    AdicCompletion I R ≃ₐ[R] AdicCompletion J R :=
  AlgEquiv.ofBijective (compare I J k h)
    ⟨Function.LeftInverse.injective (cofinal_comp I J k hk h hJI),
      Function.RightInverse.surjective (cofinal_comp' I J k hk h hJI)⟩
theorem compare_of (I J : Ideal R) (k : ℕ) (h : I^k ≤ J) (a : R) :
    compare I J k h (of I R a) = of J R a := by
  apply ext_evalₐ
  intro n
  rw [eval_compare,evalₐ_of,evalₐ_of,Ideal.Quotient.factor_mk]

section Base
variable {S : Type} [CommRing S] [Algebra R S]
variable (I : Ideal R) (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
def quotientBase (n : ℕ) :
    (M ⧸ (I^n • ⊤ : Submodule R M)) ≃ₗ[R]
      (M ⧸ ((I.map (algebraMap R S))^n • ⊤ : Submodule S M)) :=
  (Submodule.quotEquivOfEq _ _
    (by rw [← Ideal.map_pow,Submodule.restrictScalars_map_smul_eq,Submodule.restrictScalars_top])) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv R _
@[simp] theorem quotientBase_mk (n : ℕ) (m : M) :
    quotientBase (S := S) I M n (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := by
  unfold quotientBase
  simp
@[simp] theorem quotientBase_symm_mk (n : ℕ) (m : M) :
    (quotientBase (S := S) I M n).symm (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := by
  apply (quotientBase (S := S) I M n).injective
  simp
def completionBase :
    AdicCompletion I M ≃ₗ[R] AdicCompletion (I.map (algebraMap R S)) M where
  toFun x := ⟨fun n ↦ quotientBase (S := S) I M n (x.val n), fun {m n} hmn ↦ by
    dsimp only
    rw [← x.prop hmn]
    generalize x.val n = y
    refine Quotient.inductionOn' y ?_
    intro a
    change transitionMap _ M hmn (quotientBase (S := S) I M n (Submodule.Quotient.mk a)) =
      quotientBase (S := S) I M m (Submodule.Quotient.mk a)
    rw [quotientBase_mk,quotientBase_mk]
    rfl⟩
  invFun x := ⟨fun n ↦ (quotientBase (S := S) I M n).symm (x.val n), fun {m n} hmn ↦ by
    dsimp only
    rw [← x.prop hmn]
    generalize x.val n = y
    refine Quotient.inductionOn' y ?_
    intro a
    change transitionMap I M hmn ((quotientBase (S := S) I M n).symm (Submodule.Quotient.mk a)) =
      (quotientBase (S := S) I M m).symm (Submodule.Quotient.mk a)
    rw [quotientBase_symm_mk,quotientBase_symm_mk]
    rfl⟩
  left_inv x := AdicCompletion.ext fun n ↦ (quotientBase (S := S) I M n).symm_apply_apply _
  right_inv x := AdicCompletion.ext fun n ↦ (quotientBase (S := S) I M n).apply_symm_apply _
  map_add' x y := AdicCompletion.ext fun n ↦ (quotientBase (S := S) I M n).map_add _ _
  map_smul' c x := AdicCompletion.ext fun n ↦ (quotientBase (S := S) I M n).map_smul c _
theorem completionBase_of (x : M) :
    completionBase I M (of I M x) = of (I.map (algebraMap R S)) M x := by
  apply AdicCompletion.ext
  intro n
  change quotientBase (S := S) I M n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x
  exact quotientBase_mk (S := S) I M n x
#print axioms completionBase
end Base


theorem relative_pushout_baseChange {C : Type*} [Category C] {R B L D : C}
    {f : R ⟶ B} {g : R ⟶ L} {iB : B ⟶ D} {iL : L ⟶ D}
    {r : R ⟶ R} {b : B ⟶ B} {l : L ⟶ L} {d : D ⟶ D}
    (rel : IsPushout f r b f) (push : IsPushout f g iB iL)
    (hRg : g ≫ l = r ≫ g) (hBD : iB ≫ d = b ≫ iB) (hLD : iL ≫ d = l ≫ iL) :
    IsPushout iL l d iL := by
  let w (s : PushoutCocone iL l) : f ≫ (iB ≫ s.inl) = r ≫ (g ≫ s.inr) := by
    rw [← Category.assoc,push.w,Category.assoc,s.condition,← Category.assoc,hRg,Category.assoc]
  let wB (s : PushoutCocone iL l) := rel.desc (iB ≫ s.inl) (g ≫ s.inr) (w s)
  let v (s : PushoutCocone iL l) : f ≫ wB s = g ≫ s.inr := rel.inr_desc _ _ _
  let wd (s : PushoutCocone iL l) := push.desc (wB s) s.inr (v s)
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hLD wd ?_ ?_ ?_)
  · intro s
    apply push.hom_ext
    · rw [← Category.assoc,hBD,Category.assoc,push.inl_desc]
      exact rel.inl_desc _ _ _
    · rw [← Category.assoc,hLD,Category.assoc,push.inr_desc,s.condition]
  · intro s
    exact push.inr_desc _ _ _
  · intro s t ht ht'
    apply push.hom_ext
    · rw [push.inl_desc]
      apply rel.hom_ext
      · rw [← Category.assoc,← hBD,Category.assoc,ht,rel.inl_desc]
      · rw [← Category.assoc,push.w,Category.assoc,ht',rel.inr_desc]
    · rw [push.inr_desc,ht']

open CommRingCat
open scoped TensorProduct
theorem frob_comm {R S : Type} [CommRing R] [CommRing S] {p : ℕ}
    [ExpChar R p] [ExpChar S p] (f : R →+* S) :
    ofHom f ≫ ofHom (frobenius S p) = ofHom (frobenius R p) ≫ ofHom f := by
  ext x
  exact (RingHom.map_frobenius f p x).symm
theorem tensor_frob_flat {R B L : Type} [CommRing R] [CommRing B] [Field L]
    [Algebra R B] [Algebra R L] {p : ℕ}
    [ExpChar R p] [ExpChar B p] [ExpChar L p] [ExpChar (B ⊗[R] L) p]
    (rel : IsPushout (ofHom (algebraMap R B)) (ofHom (frobenius R p))
      (ofHom (frobenius B p)) (ofHom (algebraMap R B))) :
    (frobenius (B ⊗[R] L) p).Flat := by
  let g := ofHom (algebraMap R L)
  let iB := ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[R] L)
  let iL := ofHom ((Algebra.TensorProduct.includeRight : L →ₐ[R] B ⊗[R] L).toRingHom)
  have push := CommRingCat.isPushout_tensorProduct R B L
  have h := relative_pushout_baseChange rel push (frob_comm (p := p) (algebraMap R L))
    (frob_comm (p := p) iB.hom) (frob_comm (p := p) iL.hom)
  exact (CommRingCat.flat_ofHom_iff _).mp
    (MorphismProperty.of_isPushout (P := CommRingCat.flat) h ((CommRingCat.flat_ofHom_iff _).mpr
      (RingHom.Flat.of_isField (Field.toIsField L) (frobenius L p))))

#print axioms cofinal
#print axioms completionBase
#print axioms relative_pushout_baseChange
#print axioms tensor_frob_flat

end
end FRegularity.Excellence.GBridge
