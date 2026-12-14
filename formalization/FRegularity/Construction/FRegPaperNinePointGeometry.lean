import FRegularity.Construction.FRegPaperMonicCoefficients
import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericContainment
import FRegularity.Affine.WeakFLocusBase1ad3
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The geometric generic edge points of the interpolation construction. -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 150000
namespace FRegularity.PaperNinePointGeometry
open scoped BigOperators Function
noncomputable section
variable {F : Type*} [Field F]

def edgePolynomial (t : F) : Polynomial F := Polynomial.X ^ 3 - Polynomial.C t

theorem edgePolynomial_monic (t : F) : (edgePolynomial t).Monic :=
  Polynomial.monic_X_pow_sub_C t (by decide)

def edgeRoots (t : F) : Finset F := by
  classical
  exact (edgePolynomial t).roots.toFinset

theorem mem_edgeRoots (t a : F) : a ∈ edgeRoots t ↔ a^3=t := by
  classical
  rw [edgeRoots, Multiset.mem_toFinset, Polynomial.mem_roots (edgePolynomial_monic t).ne_zero]
  simp [Polynomial.IsRoot, edgePolynomial, sub_eq_zero]

theorem edgeRoot_ne_zero {t : F} (ht : t ≠ 0) (a : edgeRoots t) : (a:F) ≠ 0 := by
  intro h
  have hr := (mem_edgeRoots t (a:F)).mp a.property
  rw [h,zero_pow (by decide : (3:ℕ) ≠ 0)] at hr
  exact ht hr.symm

variable [IsAlgClosed F]

theorem edgePolynomial_separable {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0) :
    (edgePolynomial t).Separable :=
  Polynomial.separable_X_pow_sub_C t h3 ht

theorem edgeRoots_card {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0) :
    (edgeRoots t).card = 3 := by
  classical
  rw [edgeRoots, Multiset.toFinset_card_of_nodup
    (Polynomial.nodup_roots (edgePolynomial_separable ht h3)),
    ← (IsAlgClosed.splits (edgePolynomial t)).natDegree_eq_card_roots]
  exact Polynomial.natDegree_X_pow_sub_C t

theorem edgePolynomial_factor {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0) :
    edgePolynomial t = ∏ a : edgeRoots t, (Polynomial.X - Polynomial.C (a:F)) := by
  classical
  rw [Finset.prod_coe_sort (edgeRoots t) (fun a : F ↦ Polynomial.X - Polynomial.C a)]
  have hv : (edgeRoots t).val = (edgePolynomial t).roots := by
    rw [edgeRoots, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
      (Polynomial.nodup_roots (edgePolynomial_separable ht h3))]
  change edgePolynomial t = ((edgeRoots t).val.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  rw [hv]
  exact (IsAlgClosed.splits (edgePolynomial t)).eq_prod_roots_of_monic (edgePolynomial_monic t)

def chartPointIdeal (a : F) : Ideal (Polynomial F) :=
  Ideal.span {Polynomial.X - Polynomial.C a}

/-- The dehomogenized edge coordinate ring is the product of the residue
fields of the three distinct geometric points. -/
def edgeChartEquiv {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0) :
    (Polynomial F ⧸ Ideal.span {edgePolynomial t}) ≃+* (edgeRoots t → F) := by
  classical
  let I (a : edgeRoots t) := chartPointIdeal (a:F)
  have hc : Pairwise fun a b : edgeRoots t ↦ IsCoprime
      (Polynomial.X - Polynomial.C (a:F)) (Polynomial.X - Polynomial.C (b:F)) :=
    Polynomial.pairwise_coprime_X_sub_C Subtype.val_injective
  have hI : (⨅ a, I a) = Ideal.span {edgePolynomial t} := by
    change (⨅ a : edgeRoots t, Ideal.span {Polynomial.X - Polynomial.C (a:F)}) = _
    rw [Ideal.iInf_span_singleton (fun a b hab ↦ hc hab), ← edgePolynomial_factor ht h3]
  have hcI : Pairwise (IsCoprime on I) := by
    intro a b hab
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc hab)
  exact (Ideal.quotEquivOfEq hI.symm).trans <|
    (Ideal.quotientInfRingEquivPiQuotient I hcI).trans <|
      RingEquiv.piCongrRight fun a ↦ (Polynomial.quotientSpanXSubCAlgEquiv (a:F)).toRingEquiv


/-- The homogenized linear factor on a coordinate edge. -/
def edgeLine (a : F) : MvPolynomial (Fin 2) F := MvPolynomial.X 0 -
  MvPolynomial.C a * MvPolynomial.X 1

private def scale (a : F) : MvPolynomial (Fin 1) F :=
  MvPolynomial.C a * MvPolynomial.X 0

private theorem scale_injective : Function.Injective (scale (F := F)) := by
  intro a b h
  apply MvPolynomial.C_injective (σ := Fin 1)
  exact mul_right_cancel₀ (MvPolynomial.X_ne_zero 0) h

private theorem edgeLine_map (a : F) :
    MvPolynomial.finSuccEquiv F 1 (edgeLine a) = Polynomial.X - Polynomial.C (scale a) := by
  have hX : MvPolynomial.finSuccEquiv F 1 (MvPolynomial.X (1:Fin 2)) =
      Polynomial.C (MvPolynomial.X (0:Fin 1)) :=
    MvPolynomial.finSuccEquiv_X_succ (R := F) (n := 1) (j := 0)
  have hC : MvPolynomial.finSuccEquiv F 1 (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by simp [MvPolynomial.finSuccEquiv_apply]
  simp only [edgeLine, scale, map_sub, map_mul, MvPolynomial.finSuccEquiv_X_zero,
    hX, hC]

theorem edgeLine_isRelPrime {a b : F} (hab : a ≠ b) :
    IsRelPrime (edgeLine a) (edgeLine b) := by
  let G := MvPolynomial.finSuccEquiv F 1
  have hrel : IsRelPrime (Polynomial.X - Polynomial.C (scale a))
      (Polynomial.X - Polynomial.C (scale b)) := by
    apply (Polynomial.prime_X_sub_C (scale a)).irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have hz : scale a = scale b := by
      simpa only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] using Polynomial.dvd_iff_isRoot.mp h
    exact hab (scale_injective hz)
  intro c hc hd
  have hca : G c ∣ Polynomial.X - Polynomial.C (scale a) := by
    rw [← edgeLine_map a]
    exact map_dvd G hc
  have hcb : G c ∣ Polynomial.X - Polynomial.C (scale b) := by
    rw [← edgeLine_map b]
    exact map_dvd G hd
  have hs := hrel hca hcb
  simpa only [AlgEquiv.symm_apply_apply] using hs.map G.symm

private theorem edgeCubic_map (t : F) :
    MvPolynomial.finSuccEquiv F 1 (PaperMonic.edgeCubic t) =
      Polynomial.X ^ 3 - Polynomial.C (MvPolynomial.C t * (MvPolynomial.X (0:Fin 1))^3) := by
  have hX : MvPolynomial.finSuccEquiv F 1 (MvPolynomial.X (1:Fin 2)) =
      Polynomial.C (MvPolynomial.X (0:Fin 1)) :=
    MvPolynomial.finSuccEquiv_X_succ (R := F) (n := 1) (j := 0)
  have hC : MvPolynomial.finSuccEquiv F 1 (MvPolynomial.C t) =
      Polynomial.C (MvPolynomial.C t) := by simp [MvPolynomial.finSuccEquiv_apply]
  simp only [PaperMonic.edgeCubic, map_sub, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
    hX, hC]


private theorem scale_factor {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0) :
    Polynomial.X ^ 3 - Polynomial.C (MvPolynomial.C t * (MvPolynomial.X (0:Fin 1))^3) =
      ∏ a : edgeRoots t, (Polynomial.X - Polynomial.C (scale (a:F))) := by
  classical
  let U := MvPolynomial (Fin 1) F
  let P (a : edgeRoots t) : Polynomial U := Polynomial.X - Polynomial.C (scale (a:F))
  let D : Polynomial U :=
    Polynomial.X ^ 3 - Polynomial.C (MvPolynomial.C t * (MvPolynomial.X (0:Fin 1))^3)
  have hm (a : edgeRoots t) : (P a).Monic := Polynomial.monic_X_sub_C _
  have hD : D.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hrel : Pairwise (IsRelPrime on P) := by
    intro a b hab
    apply (Polynomial.prime_X_sub_C (scale (a:F))).irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have hz : scale (a:F) = scale (b:F) := by
      simpa only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] using Polynomial.dvd_iff_isRoot.mp h
    exact hab (Subtype.ext (scale_injective hz))
  have he (a : edgeRoots t) : P a ∣ D := by
    change Polynomial.X - Polynomial.C (scale (a:F)) ∣ D
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have ha := (mem_edgeRoots t (a:F)).mp a.property
    simp only [D, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    dsimp only [scale]
    rw [mul_pow, ← (MvPolynomial.C (σ := Fin 1)).map_pow, ha, sub_self]
  have hDiv : (∏ a, P a) ∣ D := Fintype.prod_dvd_of_isRelPrime hrel he
  have hdeg : (∏ a, P a).natDegree = 3 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ ↦ hm a)]
    simp [P, edgeRoots_card ht h3]
  have hdegD : D.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C _
  change D = ∏ a, P a
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_of_monic _ _ (fun a _ ↦ hm a)) hD hDiv (hdegD.trans hdeg.symm).le

theorem edgeCubic_factor {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0) :
    PaperMonic.edgeCubic t = ∏ a : edgeRoots t, edgeLine (a:F) := by
  classical
  apply (MvPolynomial.finSuccEquiv F 1).injective
  rw [edgeCubic_map, map_prod]
  simp only [edgeLine_map]
  exact scale_factor ht h3

/-- The homogeneous point ideal of the normalized edge point. -/
def pointIdeal (d : Fin 3) (a : F) : Ideal (InterpolationPolynomialRing F) :=
  Ideal.span {MvPolynomial.X d, (MvPolynomial.X (d+1) - MvPolynomial.C a * MvPolynomial.X (d+1+1))}

private theorem pointIdeal_zero_iff (a : F) (n : ℕ) (f : InterpolationPolynomialRing F) :
    f ∈ pointIdeal 0 a ^ n ↔
      ∀ i < n, edgeLine a ^ (n-i) ∣ (MvPolynomial.finSuccEquiv F 2 f).coeff i := by
  let E := MvPolynomial.finSuccEquiv F 2
  let G := E.toRingHom
  have hc : E (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
    simp [E, MvPolynomial.finSuccEquiv_apply]
  have h1 : E (MvPolynomial.X (1:Fin 3)) = Polynomial.C (MvPolynomial.X (0:Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (R := F) (n := 2) (j := 0)
  have h2 : E (MvPolynomial.X (2:Fin 3)) = Polynomial.C (MvPolynomial.X (1:Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (R := F) (n := 2) (j := 1)
  have hg : (pointIdeal 0 a ^ n).map G =
      (Ideal.span {Polynomial.X,Polynomial.C (edgeLine a)} :
        Ideal (Polynomial (MvPolynomial (Fin 2) F))) ^ n := by
    rw [Ideal.map_pow, pointIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    change (Ideal.span {E (MvPolynomial.X 0),
      E (MvPolynomial.X (1:Fin 3) - MvPolynomial.C a * MvPolynomial.X (2:Fin 3))}) ^ n = _
    have hx : E (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    simp only [hx, map_sub, map_mul, hc, h1, h2, edgeLine]
  rw [← PaperMonic.polynomial_pair_power_iff, ← hg]
  change f ∈ pointIdeal 0 a ^ n ↔ G f ∈ Ideal.map G (pointIdeal 0 a ^ n)
  constructor
  · exact Ideal.mem_map_of_mem G
  · intro h
    obtain ⟨z,hz,he⟩ := Ideal.mem_image_of_mem_map_of_surjective G E.surjective h
    exact E.injective he ▸ hz

theorem edge_power_zero {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0)
    (n : ℕ) (f : InterpolationPolynomialRing F) :
    f ∈ interpolationIdeal t MvPolynomial.X 0 ^ n ↔
      ∀ a : edgeRoots t, f ∈ pointIdeal 0 (a:F) ^ n := by
  classical
  rw [PaperMonic.interpolationIdeal_zero_mem_iff_coeff, edgeCubic_factor ht h3]
  simp only [pointIdeal_zero_iff]
  constructor
  · intro h a j hj
    apply dvd_trans _ (h j hj)
    exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)) _
  · intro h j hj
    rw [← Finset.prod_pow]
    exact Fintype.prod_dvd_of_isRelPrime
      (fun _ _ hne ↦ (edgeLine_isRelPrime (Subtype.val_injective.ne hne)).pow)
      (fun a ↦ h a j hj)

private def rotateIndex (d : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun := fun i ↦ d+i
  invFun := fun i ↦ i-d
  left_inv := (by decide : ∀ j i : Fin 3, j+i-j=i) d
  right_inv := (by decide : ∀ j i : Fin 3, j+(i-j)=i) d

private abbrev rotate (d : Fin 3) : InterpolationPolynomialRing F ≃ₐ[F]
    InterpolationPolynomialRing F := MvPolynomial.renameEquiv F (rotateIndex d)

private theorem rotate_X (d i : Fin 3) :
    rotate (F := F) d (MvPolynomial.X i) = MvPolynomial.X (d+i) := by
  simp [MvPolynomial.renameEquiv_apply, rotateIndex]


private theorem rotate_C (d : Fin 3) (a : F) :
    rotate (F := F) d (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [MvPolynomial.renameEquiv_apply]

private theorem rotate_ideal (t : F) (d : Fin 3) :
    (interpolationIdeal t MvPolynomial.X 0).map (rotate (F := F) d).toRingHom =
      interpolationIdeal t MvPolynomial.X d := by
  rw [interpolationIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    interpolationIdeal]
  let E := rotate (F := F) d
  change Ideal.span {E (MvPolynomial.X 0),
    E (interpolationDifference t MvPolynomial.X 0)} =
    Ideal.span {MvPolynomial.X d, interpolationDifference t MvPolynomial.X d}
  have h₀ : (0+1 : Fin 3) = 1 := rfl
  have h₁ : (0+1+1 : Fin 3) = 2 := rfl
  simp only [E, interpolationDifference, MvPolynomial.algebraMap_eq, map_sub, map_mul,
    map_pow, rotate_X, rotate_C, zero_add, add_zero, h₀, h₁, add_assoc]

private theorem rotate_point (a : F) (d : Fin 3) :
    (pointIdeal 0 a).map (rotate (F := F) d).toRingHom = pointIdeal d a := by
  rw [pointIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, pointIdeal]
  let E := rotate (F := F) d
  change Ideal.span {E (MvPolynomial.X 0),
    E (MvPolynomial.X (0+1 : Fin 3) - MvPolynomial.C a * MvPolynomial.X (0+1+1 : Fin 3))} =
    Ideal.span {MvPolynomial.X d, (MvPolynomial.X (d+1) - MvPolynomial.C a * MvPolynomial.X (d+1+1))}
  have h₀ : (0+1 : Fin 3) = 1 := rfl
  have h₁ : (0+1+1 : Fin 3) = 2 := rfl
  simp only [E, map_sub, map_mul, rotate_X, rotate_C, zero_add, add_zero, h₀, h₁, add_assoc]

private theorem mem_map_rotate_iff (d : Fin 3) (I : Ideal (InterpolationPolynomialRing F))
    (f : InterpolationPolynomialRing F) :
    f ∈ I.map (rotate (F := F) d).toRingHom ↔ (rotate (F := F) d).symm f ∈ I := by
  let E := rotate (F := F) d
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Ideal.mem_image_of_mem_map_of_surjective E.toRingHom E.surjective h
    have he' : E z = f := he
    rw [← he', E.symm_apply_apply]
    exact hz
  · intro h
    have h' := Ideal.mem_map_of_mem E.toRingHom h
    change E (E.symm f) ∈ I.map E.toRingHom at h'
    simpa only [AlgEquiv.apply_symm_apply] using h'

/-- Intersection of powers of homogeneous point ideals, without alleging
comaximality of those homogeneous ideals. -/
theorem edge_power_points {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0)
    (d : Fin 3) (n : ℕ) :
    interpolationIdeal t MvPolynomial.X d ^ n =
      ⨅ a : edgeRoots t, pointIdeal d (a:F) ^ n := by
  ext f
  rw [Ideal.mem_iInf, ← rotate_ideal t d, ← Ideal.map_pow, mem_map_rotate_iff]
  rw [edge_power_zero ht h3]
  constructor
  · intro h a
    rw [← rotate_point (a:F) d, ← Ideal.map_pow, mem_map_rotate_iff]
    exact h a
  · intro h a
    have hp := h a
    rw [← rotate_point (a:F) d, ← Ideal.map_pow, mem_map_rotate_iff] at hp
    exact hp

/-- The homogeneous interpolation piece over a splitting field is precisely
the degree-4n polynomials belonging to the powers of all nine point ideals. -/
theorem piece_iff_point_powers {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0)
    (n : ℕ) (f : InterpolationPolynomialRing F) :
    f ∈ interpolationPiece t n ↔ f.IsHomogeneous (4*n) ∧
      ∀ (d : Fin 3) (a : edgeRoots t), f ∈ pointIdeal d (a:F) ^ n := by
  rw [mem_interpolationPiece]
  simp only [edge_power_points ht h3, Ideal.mem_iInf]


/-- The normalized edge point has coordinates `0,a,1` in cyclic order. -/
def edgePoint (d : Fin 3) (a : F) : Fin 3 → F :=
  fun i ↦ if i=d then 0 else if i=d+1 then a else 1

private theorem cyc_one_ne (d : Fin 3) : d+1 ≠ d :=
  (by decide : ∀ i : Fin 3, i+1 ≠ i) d

private theorem cyc_two_ne (d : Fin 3) : d+1+1 ≠ d :=
  (by decide : ∀ i : Fin 3, i+1+1 ≠ i) d

private theorem cyc_two_ne_one (d : Fin 3) : d+1+1 ≠ d+1 :=
  cyc_one_ne (d+1)

theorem edgePoint_coordinates (d : Fin 3) (a : F) :
    edgePoint d a d = 0 ∧ edgePoint d a (d+1) = a ∧ edgePoint d a (d+1+1) = 1 := by
  simp [edgePoint, cyc_one_ne, cyc_two_ne, cyc_two_ne_one]

theorem edgePoint_zero_iff {a : F} (ha : a ≠ 0) (d i : Fin 3) :
    edgePoint d a i = 0 ↔ i=d := by
  by_cases h : i=d
  · simp [edgePoint,h]
  · simp [edgePoint,h,ite_eq_iff,ha]

/-- Even projective rescaling cannot identify two different indexed points. -/
theorem edgePoint_projectively_distinct {t : F} (ht : t ≠ 0) (d e : Fin 3)
    (a b : edgeRoots t) {c : F} (hc : c ≠ 0)
    (h : ∀ i, edgePoint d (a:F) i = c*edgePoint e (b:F) i) :
    d=e ∧ a=b := by
  have hd : edgePoint e (b:F) d = 0 :=
    (mul_eq_zero.mp ((h d).symm.trans (edgePoint_coordinates d (a:F)).1)).resolve_left hc
  have hde := (edgePoint_zero_iff (edgeRoot_ne_zero ht b) e d).mp hd
  subst e
  have hOne := (edgePoint_coordinates d (a:F)).2.2
  have hTwo := (edgePoint_coordinates d (b:F)).2.2
  have hc1 : c=1 := by
    have he := h (d+1+1)
    rwa [hOne, hTwo, mul_one, eq_comm] at he
  refine ⟨rfl, Subtype.ext ?_⟩
  simpa only [(edgePoint_coordinates d (a:F)).2.1,
    (edgePoint_coordinates d (b:F)).2.1, hc1, one_mul] using h (d+1)

/-- The nine projective point labels have cardinality nine. -/
theorem edgePoint_index_card {t : F} (ht : t ≠ 0) (h3 : (3:F) ≠ 0) :
    Fintype.card (Fin 3 × edgeRoots t) = 9 := by
  simp [Fintype.card_prod, edgeRoots_card ht h3]

/-- Every nonzero vector on the cyclic edge divisor normalizes to
one of the listed points, since the last cyclic coordinate is nonzero. -/
theorem edgePoint_exhausts (t : F) (d : Fin 3) (x : Fin 3 → F)
    (hx : x ≠ 0) (hz : x d=0) (hD : x (d+1)^3 = t*x (d+1+1)^3) :
    ∃ a : edgeRoots t, ∃ c : F, c ≠ 0 ∧ ∀ i, x i = c*edgePoint d (a:F) i := by
  have hidx : ∀ i : Fin 3, i=d ∨ i=d+1 ∨ i=d+1+1 :=
    (by decide : ∀ d i : Fin 3, i=d ∨ i=d+1 ∨ i=d+1+1) d
  have hc : x (d+1+1) ≠ 0 := by
    intro h
    apply hx
    have h1 : x (d+1) = 0 := by
      have h' := hD
      rw [h, zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero] at h'
      exact eq_zero_of_pow_eq_zero h'
    funext i
    rcases hidx i with hi | hi | hi
    · simpa only [hi,Pi.zero_apply] using hz
    · simpa only [hi,Pi.zero_apply] using h1
    · simpa only [hi,Pi.zero_apply] using h
  let a := x (d+1)/x (d+1+1)
  have ha : a^3=t := by
    dsimp only [a]
    rw [div_pow,hD,mul_div_cancel_right₀ _ (pow_ne_zero _ hc)]
  refine ⟨⟨a,(mem_edgeRoots t a).mpr ha⟩, x (d+1+1),hc,?_⟩
  intro i
  rcases hidx i with hi | hi | hi
  · rw [hi, hz, (edgePoint_coordinates d a).1, mul_zero]
  · rw [hi, (edgePoint_coordinates d a).2.1]
    change x (d+1) = x (d+1+1) * (x (d+1) / x (d+1+1))
    rw [mul_comm, div_mul_cancel₀ _ hc]
  · rw [hi, (edgePoint_coordinates d a).2.2, mul_one]

/-- The exact geometric coefficient field of the paper's generic fiber. -/
noncomputable abbrev GeometricGenericField (p : ℕ) [Fact p.Prime] :=
  AlgebraicClosure (InterpolationCoefficientFractionField p)

def geometricGenericParameter (p : ℕ) [Fact p.Prime] : GeometricGenericField p :=
  algebraMap (InterpolationCoefficientFractionField p) (GeometricGenericField p)
    (interpolationGenericParameter p)

theorem geometricGenericParameter_ne_zero (p : ℕ) [Fact p.Prime] :
    geometricGenericParameter p ≠ 0 := by
  simpa only [geometricGenericParameter, map_zero] using
    (algebraMap (InterpolationCoefficientFractionField p) (GeometricGenericField p)).injective.ne
      (interpolationGenericParameter_ne_zero p)

theorem generic_three_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) :
    (3 : GeometricGenericField p) ≠ 0 := by
  let : CharP (InterpolationCoefficientFractionField p) p :=
    (expChar_prime_iff (InterpolationCoefficientFractionField p) (Fact.out : p.Prime)).mp inferInstance
  let : CharP (GeometricGenericField p) p :=
    charP_of_injective_algebraMap
      (algebraMap (InterpolationCoefficientFractionField p) (GeometricGenericField p)).injective p
  intro h
  have hd : p ∣ 3 := (CharP.cast_eq_zero_iff (GeometricGenericField p) p 3).mp h
  exact hp ((Nat.dvd_prime Nat.prime_three).mp hd |>.resolve_left (Fact.out : p.Prime).ne_one)

theorem generic_edgePoint_index_card (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) :
    Fintype.card (Fin 3 × edgeRoots (geometricGenericParameter p)) = 9 :=
  edgePoint_index_card (geometricGenericParameter_ne_zero p) (generic_three_ne_zero p hp)

/-- A K-coefficient form in the actual generic piece is precisely a degree
4n form whose image over the algebraic closure lies in all nine n-th
point-ideal powers. -/
theorem generic_piece_iff_nine_point_powers (p : ℕ) [Fact p.Prime] (hp : p ≠ 3)
    (n : ℕ) (f : InterpolationPolynomialRing (InterpolationCoefficientFractionField p)) :
    f ∈ interpolationPiece (interpolationGenericParameter p) n ↔
      f.IsHomogeneous (4*n) ∧
      ∀ (d : Fin 3) (a : edgeRoots (geometricGenericParameter p)),
        MvPolynomial.map (algebraMap (InterpolationCoefficientFractionField p) (GeometricGenericField p)) f ∈
          pointIdeal d (a:GeometricGenericField p) ^ n := by
  let φ := algebraMap (InterpolationCoefficientFractionField p) (GeometricGenericField p)
  have he := piece_iff_point_powers (geometricGenericParameter_ne_zero p)
    (generic_three_ne_zero p hp) n (MvPolynomial.map φ f)
  constructor
  · intro h
    exact ⟨(mem_interpolationPiece.mp h).1,(he.mp (WeakLocus.pieceMap φ h)).2⟩
  · rintro ⟨hhom,hpt⟩
    exact WeakLocus.pieceOfMap φ φ.injective (he.mpr ⟨hhom.map φ,hpt⟩)

#print axioms edgeRoots_card
#print axioms edgeChartEquiv
#print axioms edgeCubic_factor
#print axioms piece_iff_point_powers
#print axioms edgePoint_projectively_distinct
#print axioms edgePoint_exhausts
#print axioms generic_edgePoint_index_card
#print axioms generic_piece_iff_nine_point_powers

end
end FRegularity.PaperNinePointGeometry
