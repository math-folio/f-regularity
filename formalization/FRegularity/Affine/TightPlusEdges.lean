module

public import FRegularity.Affine.TightPlusLifts

/-!
# Frobenius decomposition in every degree 2q+1+s

Adapted from the corresponding FGenericFiber and FEdge arguments in this project.
The coefficient is a unit of a domain. In particular no arbitrary polynomial in
the parameter is inverted.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false

namespace FRegularity.TightPlus

universe u

section GenericFiberStep

variable {K : Type u} [CommRing K] [IsDomain K]

local notation "S" => InterpolationPolynomialRing K
local notation "U[" t "]" => (fiberDifferenceOne t : S)
local notation "V[" t "]" => (fiberDifferenceTwo t : S)

/-- After lifting the coefficients `A` and `B` of the edge decomposition,
the vanishing of the residual restrictions gives the factor `Δ`. -/
theorem fiber_step_of_lifted_restrictions {t : K} (ht : IsUnit t) {q k s : ℕ} {f A B : S}
    (hf : f ∈ genericFiberPiece t (2*q+(1+s)) (q+2+k))
    (hA : A ∈ genericFiberPiece t (q+(1+s)) (2+k))
    (hB : B ∈ genericFiberPiece t (q+(1+s)) (2+k))
    (he : ∀ i, fiberErase i f = (fiberErase i U[t])^q * fiberErase i A +
      (fiberErase i V[t])^q * fiberErase i B) :
    ∃ r ∈ genericFiberPiece t (2*q+(1+s)) (q+1+k),
      f = U[t]^q * A + V[t]^q * B + interpolationDelta * r := by
  have hd : q+(q+(1+s)) = 2*q+(1+s) := by omega
  have hm : q+(2+k) = q+2+k := by omega
  have hU : U[t]^q ∈ genericFiberPiece t q q := by
    rw [genericFiberPiece_diag]
    exact fiber_power_mem_piece (fiberDifferenceOne_mem_piece t) q
  have hV : V[t]^q ∈ genericFiberPiece t q q := by
    rw [genericFiberPiece_diag]
    exact fiber_power_mem_piece (fiberDifferenceTwo_mem_piece t) q
  have hUA : U[t]^q * A ∈ genericFiberPiece t (2*q+(1+s)) (q+2+k) := by
    simpa only [hd, hm] using genericFiberPiece_mul hU hA
  have hVB : V[t]^q * B ∈ genericFiberPiece t (2*q+(1+s)) (q+2+k) := by
    simpa only [hd, hm] using genericFiberPiece_mul hV hB
  let R := f - U[t]^q * A - V[t]^q * B
  have hR : R ∈ genericFiberPiece t (2*q+(1+s)) ((q+1+k)+1) := by
    have hsum := (genericFiberPiece t (2*q+(1+s)) (q+2+k)).sub_mem
      ((genericFiberPiece t (2*q+(1+s)) (q+2+k)).sub_mem hf hUA) hVB
    simpa only [show q+1+k+1 = q+2+k by omega] using hsum
  have hres (i : Fin 3) : fiberErase i R = 0 := by
    dsimp only [R]
    rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, he i, add_sub_cancel_left, sub_self]
  obtain ⟨r, hr, hreq⟩ := fiber_restrictions_kernel ht hR hres
  refine ⟨r, hr, ?_⟩
  dsimp only [R] at hreq
  linear_combination hreq

end GenericFiberStep

section GenericFiberContainment

variable {K : Type u} [CommRing K] [IsDomain K]

local notation "S" => InterpolationPolynomialRing K
local notation "D[" t "," i "]" => interpolationDifference t (MvPolynomial.X : Fin 3 → S) i
local notation "U[" t "]" => (fiberDifferenceOne t : S)
local notation "V[" t "]" => (fiberDifferenceTwo t : S)

/-- The edge decomposition before lifting its two coefficient families. -/
@[expose] def FiberEdgeDecomposition (t : K) (q s : ℕ) : Prop :=
  ∀ (k : ℕ) {f : S}, f ∈ genericFiberPiece t (2*q+(1+s)) (q+2+k) →
    ∃ a b : Fin 3 → S,
      (∀ i, (a i).IsHomogeneous (q+(1+s))) ∧ (∀ i, (b i).IsHomogeneous (q+(1+s))) ∧
      (∀ i, fiberErase i (a i) = a i) ∧ (∀ i, fiberErase i (b i) = b i) ∧
      (∀ i j, fiberErase i (D[t,j]^(2+k)*a j) = fiberErase j (D[t,i]^(2+k)*a i)) ∧
      (∀ i j, fiberErase i (D[t,j]^(2+k)*b j) = fiberErase j (D[t,i]^(2+k)*b i)) ∧
      ∀ i, fiberErase i f = (fiberErase i U[t])^q*(D[t,i]^(2+k)*a i) +
        (fiberErase i V[t])^q*(D[t,i]^(2+k)*b i)

/-- Surjectivity of the restriction map in §5 lifts both edge coefficient
families, and its kernel gives the next remainder. -/
theorem fiber_inductiveStep_of_edge_decomposition {t : K} (ht : IsUnit t) {q s : ℕ}
    (hdecomp : FiberEdgeDecomposition t q s) (k : ℕ) {f : S}
    (hf : f ∈ genericFiberPiece t (2*q+(1+s)) (q+2+k)) :
    ∃ a b r : S,
      a ∈ genericFiberPiece t (q+(1+s)) (2+k) ∧ b ∈ genericFiberPiece t (q+(1+s)) (2+k) ∧
        r ∈ genericFiberPiece t (2*q+(1+s)) (q+1+k) ∧
        f = U[t] ^ q * a + V[t] ^ q * b + interpolationDelta * r := by
  obtain ⟨a, b, ha, hb, hae, hbe, hac, hbc, heq⟩ := hdecomp k hf
  obtain ⟨A, hA, hAeq⟩ := fiberRestrictionsSurjective ht (by omega) ha hae hac
  obtain ⟨B, hB, hBeq⟩ := fiberRestrictionsSurjective ht (by omega) hb hbe hbc
  have he (i : Fin 3) : fiberErase i f = (fiberErase i U[t])^q * fiberErase i A +
      (fiberErase i V[t])^q * fiberErase i B := by
    simpa only [hAeq i, hBeq i] using heq i
  obtain ⟨r, hr, hreq⟩ := fiber_step_of_lifted_restrictions ht hf hA hB he
  exact ⟨A, B, r, hA, hB, hr, hreq⟩

end GenericFiberContainment

section EdgeForms

open MvPolynomial

variable {K : Type*} [CommRing K] [IsDomain K]

local notation "S" => InterpolationPolynomialRing K
local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i
local notation "U[" t "]" => (fiberDifferenceOne t : InterpolationPolynomialRing K)
local notation "V[" t "]" => (fiberDifferenceTwo t : InterpolationPolynomialRing K)

/-- The two linear forms obtained after removing the common edge cubic. -/
@[expose] noncomputable def edgeU (t : K) : Fin 3 → S :=
  ![C t * X 1, X 0, -(C t * X 0) - X 1]

@[expose] noncomputable def edgeV (t : K) : Fin 3 → S :=
  ![-(C t * X 1) - X 2, C t * X 2, X 1]

theorem edgeU_hom (t : K) (i : Fin 3) : (edgeU t i).IsHomogeneous 1 := by
  fin_cases i
  · exact (isHomogeneous_X K _).C_mul t
  · exact isHomogeneous_X K _
  · exact ((isHomogeneous_X K _).C_mul t).neg.sub (isHomogeneous_X K _)

theorem edgeV_hom (t : K) (i : Fin 3) : (edgeV t i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((isHomogeneous_X K _).C_mul t).neg.sub (isHomogeneous_X K _)
  · exact (isHomogeneous_X K _).C_mul t
  · exact isHomogeneous_X K _

theorem edge_factors (t : K) (i : Fin 3) :
    fiberErase i U[t] = D[t,i] * edgeU t i ∧
    fiberErase i V[t] = D[t,i] * edgeV t i := by
  change fiberErase i (fiberLargePolynomial t 0 - fiberLargePolynomial t 1) = _ ∧
    fiberErase i (fiberLargePolynomial t 1 - fiberLargePolynomial t 2) = _
  fin_cases i <;> simp [fiberLargePolynomial, interpolationDifference, MvPolynomial.algebraMap_eq,
    edgeU, edgeV, fiberErase, map_pow] <;> constructor <;> ring

theorem edge_vertex_nonzero {t : K} (ht : IsUnit t) (i : Fin 3) :
    fiberVertex i U[t] ≠ 0 ∨ fiberVertex i V[t] ≠ 0 := by
  change fiberVertex i (fiberLargePolynomial t 0 - fiberLargePolynomial t 1) ≠ 0 ∨
    fiberVertex i (fiberLargePolynomial t 1 - fiberLargePolynomial t 2) ≠ 0
  fin_cases i <;> simp [fiberLargePolynomial, ht.ne_zero]

private theorem edge_vertex_units {t : K} (ht : IsUnit t) (i : Fin 3) :
    (fiberVertex i U[t] = 0 → IsUnit (fiberVertex i V[t])) ∧
    (fiberVertex i U[t] ≠ 0 → IsUnit (fiberVertex i U[t])) := by
  change (fiberVertex i (fiberLargePolynomial t 0 - fiberLargePolynomial t 1) = 0 →
    IsUnit (fiberVertex i (fiberLargePolynomial t 1 - fiberLargePolynomial t 2))) ∧
    (fiberVertex i (fiberLargePolynomial t 0 - fiberLargePolynomial t 1) ≠ 0 →
    IsUnit (fiberVertex i (fiberLargePolynomial t 0 - fiberLargePolynomial t 1)))
  fin_cases i <;> simp [fiberLargePolynomial, ht.ne_zero, ht]

private theorem edge_cover {t : K} (ht : IsUnit t) (i j : Fin 3) (hji : j ≠ i) :
    ∃ a b : K, (X j : S) = C a * edgeU t i + C b * edgeV t i := by
  have h : C (↑ht.unit⁻¹ : K) * (C t : S) = 1 := by rw [← map_mul, ht.val_inv_mul, map_one]
  fin_cases i <;> fin_cases j
  · exact False.elim (hji rfl)
  · exact ⟨(↑ht.unit⁻¹ : K), 0, by simp [edgeU, ← mul_assoc, h]⟩
  · exact ⟨-1, -1, by simp [edgeU, edgeV]⟩
  · exact ⟨1, 0, by simp [edgeU]⟩
  · exact False.elim (hji rfl)
  · exact ⟨0, (↑ht.unit⁻¹ : K), by simp [edgeV, ← mul_assoc, h]⟩
  · exact ⟨-(↑ht.unit⁻¹ : K), -(↑ht.unit⁻¹ : K), by simp [edgeU, edgeV, mul_sub, ← mul_assoc, h]⟩
  · exact ⟨0, 1, by simp [edgeV]⟩
  · exact False.elim (hji rfl)

private theorem edge_linear_mul {R : Type*} [CommRing R] (u v a b z : R) :
    (a*u+b*v)*z = u*(a*z)+v*(b*z) := by ring

private theorem edge_monomial {t : K} (ht : IsUnit t) {p : ℕ} [ExpChar K p] (e s : ℕ)
    (i : Fin 3) (d : Fin 3 →₀ ℕ) (hd : d.degree = 2*p^e+(1+s)) (c : K) :
    ∃ a b : S, a.IsHomogeneous (p^e+(1+s)) ∧ b.IsHomogeneous (p^e+(1+s)) ∧
      fiberErase i (monomial d c) = edgeU t i ^ (p^e) * a + edgeV t i ^ (p^e) * b :=
  if hi : d i ≠ 0 then
    have hx : X i ∣ monomial d c := by
      exact ⟨monomial (d - Finsupp.single i 1) c, by
        rw [mul_comm, ← pow_one (X i), ← monomial_add_single,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))]⟩
    ⟨0,0,isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by
      simp [fiberErase_eq_zero_iff.mpr hx]⟩
  else
    have hdeg := interpolationCyclicDegree d i
    have hex : ∃ j, j ≠ i ∧ p^e ≤ d j :=
      if h : p^e ≤ d (i+1) then ⟨_,fiberNext_ne_own i,h⟩
      else ⟨_,fiberLast_ne_own i,by omega⟩
    let ⟨j,hj,hle⟩ := hex
    let ⟨a,b,hab⟩ := edge_cover ht i j hj
    let r := d - Finsupp.single j (p^e)
    have heq : r + Finsupp.single j (p^e) = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hle)
    have hr : r.degree = p^e+(1+s) :=
      have he : r.degree + p^e = 2*p^e+(1+s) := by
        simpa only [map_add,Finsupp.degree_single] using (congrArg Finsupp.degree heq).trans hd
      by omega
    let z := fiberErase i (monomial r c)
    have hz : z.IsHomogeneous (p^e+(1+s)) := fiberErase_homogeneous i (isHomogeneous_monomial c hr)
    ⟨C (a^(p^e))*z, C (b^(p^e))*z, hz.C_mul _, hz.C_mul _, calc
      _ = (X j) ^ (p^e) * z := by
        rw [← heq, monomial_add_single, map_mul, map_pow, fiberErase_X_ne hj, mul_comm]
      _ = _ := by rw [hab, add_pow_expChar_pow _ _ p e, mul_pow, mul_pow, ← map_pow, ← map_pow,
        edge_linear_mul]⟩

theorem edge_decompose_unadjusted {t : K} (ht : IsUnit t) {p : ℕ} [ExpChar K p] (e s : ℕ)
    (i : Fin 3) {f : S} (hf : f.IsHomogeneous (2*p^e+(1+s))) :
    ∃ a b : S, a.IsHomogeneous (p^e+(1+s)) ∧ b.IsHomogeneous (p^e+(1+s)) ∧
      fiberErase i f = edgeU t i ^ (p^e) * a + edgeV t i ^ (p^e) * b :=
  have h (d : f.support) := edge_monomial ht (p := p) e s i d.val
    (show d.val.degree = 2*p^e+(1+s) by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hf (mem_support_iff.mp d.property))
    (f.coeff d.val)
  let a (d : f.support) := (h d).choose
  let b (d : f.support) := (h d).choose_spec.choose
  have h' (d : f.support) := (h d).choose_spec.choose_spec
  ⟨∑ d, a d, ∑ d, b d, (homogeneousSubmodule (Fin 3) K _).sum_mem (fun d _ ↦ (h' d).1),
    (homogeneousSubmodule (Fin 3) K _).sum_mem (fun d _ ↦ (h' d).2.1), calc
      _ = ∑ d : f.support, fiberErase i (monomial d.val (f.coeff d.val)) := by
        rw [← map_sum, Finset.sum_coe_sort f.support (fun d ↦ monomial d (f.coeff d)), ← as_sum]
      _ = _ := by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun d _ ↦ (h' d).2.2⟩

end EdgeForms

section EdgeDecomposition

open MvPolynomial

variable {K : Type*} [CommRing K] [IsDomain K]

local notation "S" => InterpolationPolynomialRing K
local notation "D[" t "," i "]" => interpolationDifference t (X : Fin 3 → S) i
local notation "U[" t "]" => (fiberDifferenceOne t : InterpolationPolynomialRing K)
local notation "V[" t "]" => (fiberDifferenceTwo t : InterpolationPolynomialRing K)

/-- Choose a common convention for the redundant coefficient at each vertex. -/
@[expose] def EdgeAligned (u a b : K) : Prop := (u = 0 → a = 0) ∧ (u ≠ 0 → b = 0)

theorem EdgeAligned.scale {u a b : K} (h : EdgeAligned u a b) (d : K) :
    EdgeAligned u (d*a) (d*b) :=
  ⟨fun h₀ ↦ by rw [h.1 h₀, mul_zero], fun h₀ ↦ by rw [h.2 h₀, mul_zero]⟩

theorem EdgeAligned.unique {u v a b c d : K} (q : ℕ) (hn : u ≠ 0 ∨ v ≠ 0)
    (h : EdgeAligned u a b) (h' : EdgeAligned u c d)
    (he : u^q*a+v^q*b = u^q*c+v^q*d) : a = c ∧ b = d :=
  open Classical in
  if hu : u = 0 then
    have h₁ := (h.1 hu).trans (h'.1 hu).symm
    ⟨h₁, mul_left_cancel₀ (pow_ne_zero q (hn.resolve_left (not_not.mpr hu)))
      (add_left_cancel ((congrArg (fun x ↦ u^q*x+v^q*b) h₁.symm).trans he))⟩
  else
    have h₂ := (h.2 hu).trans (h'.2 hu).symm
    ⟨mul_left_cancel₀ (pow_ne_zero q hu)
      (add_right_cancel (he.trans (congrArg (fun x ↦ u^q*c+v^q*x) h₂.symm))), h₂⟩

private theorem align_scalar {u v x y d : K} (q : ℕ) (a b : K)
    (hn : (u = 0 → IsUnit v) ∧ (u ≠ 0 → IsUnit u))
    (hu : u = d*x) (hv : v = d*y) :
    ∃ l : K, EdgeAligned u (a+y^q*l) (b-x^q*l) :=
  open Classical in
  if h : u = 0 then
    have hy : IsUnit y := isUnit_of_mul_isUnit_right (hv ▸ hn.1 h : IsUnit (d*y))
    let ⟨l,hl⟩ := (show y^q ∣ -a from (hy.pow q).dvd)
    ⟨l, fun _ ↦ by rw [← hl, add_neg_cancel], fun h' ↦ False.elim (h' h)⟩
  else
    have hx : IsUnit x := isUnit_of_mul_isUnit_right (hu ▸ hn.2 h : IsUnit (d*x))
    let ⟨l,hl⟩ := (show x^q ∣ b from (hx.pow q).dvd)
    ⟨l, fun h' ↦ False.elim (h h'), fun _ ↦ by rw [← hl, sub_self]⟩

private noncomputable def edgeLinear (s : ℕ) (v : Fin 3 → K) : S := ∑ j, C (v j)*X j^(1+s)

private theorem edgeLinear_hom (s : ℕ) (v : Fin 3 → K) : (edgeLinear s v).IsHomogeneous (1+s) :=
  (homogeneousSubmodule (Fin 3) K _).sum_mem fun j _ ↦ (isHomogeneous_X_pow j _).C_mul _

private theorem edgeLinear_eval (s : ℕ) (v : Fin 3 → K) (j : Fin 3) :
    fiberVertex j (edgeLinear s v) = v j := by
  simp [edgeLinear, ite_pow, Finset.sum_ite_eq']

private theorem adjust_identity {R : Type*} [CommRing R] (u v a b l : R) :
    u*(a+v*l)+v*(b-u*l) = u*a+v*b := by ring

private theorem edge_adjust {t : K} (ht : IsUnit t) (i : Fin 3) (q s : ℕ) {a b : S}
    (ha : a.IsHomogeneous (q+(1+s))) (hb : b.IsHomogeneous (q+(1+s))) :
    ∃ a' b' : S, a'.IsHomogeneous (q+(1+s)) ∧ b'.IsHomogeneous (q+(1+s)) ∧
      (∀ j, j ≠ i → EdgeAligned (fiberVertex j U[t]) (fiberVertex j a') (fiberVertex j b')) ∧
      edgeU t i ^ q * a' + edgeV t i ^ q * b' = edgeU t i ^ q * a + edgeV t i ^ q * b :=
  have fac := edge_factors t i
  have hs (j : Fin 3) : ∃ l : K, j ≠ i → EdgeAligned (fiberVertex j U[t])
      (fiberVertex j a + fiberVertex j (edgeV t i) ^ q * l)
      (fiberVertex j b - fiberVertex j (edgeU t i) ^ q * l) :=
    if hj : j ≠ i then
      let ⟨l,hl⟩ := align_scalar (d := fiberVertex j D[t,i])
        (x := fiberVertex j (edgeU t i)) (y := fiberVertex j (edgeV t i))
        q (fiberVertex j a) (fiberVertex j b) (edge_vertex_units ht j)
        (by rw [← map_mul, ← fac.1, fiberVertex_erase hj])
        (by rw [← map_mul, ← fac.2, fiberVertex_erase hj])
      ⟨l, fun _ ↦ hl⟩
    else ⟨0, fun h ↦ False.elim (hj h)⟩
  let v (j : Fin 3) := (hs j).choose
  let l := edgeLinear s v
  have hu : (edgeU t i ^ q).IsHomogeneous q := by simpa using (edgeU_hom t i).pow q
  have hv : (edgeV t i ^ q).IsHomogeneous q := by simpa using (edgeV_hom t i).pow q
  ⟨a+edgeV t i^q*l, b-edgeU t i^q*l, ha.add (hv.mul (edgeLinear_hom s v)),
    hb.sub (hu.mul (edgeLinear_hom s v)), fun j hj ↦ by
      simpa only [map_add,map_sub,map_mul,map_pow,l,edgeLinear_eval] using (hs j).choose_spec hj,
    adjust_identity _ _ _ _ _⟩

private theorem edge_multiply {R : Type*} [CommRing R] (d u v a b : R) (q n : ℕ) :
    d^(q+n) * (u^q*a + v^q*b) = (d*u)^q * (d^n*a) + (d*v)^q * (d^n*b) := by
  rw [pow_add, mul_pow, mul_pow]
  ring

theorem fiber_single_edge {t : K} (ht : IsUnit t) {p : ℕ} [ExpChar K p] (e s k : ℕ)
    {f : S} (hf : f ∈ genericFiberPiece t (2*p^e+(1+s)) (p^e+2+k)) (i : Fin 3) :
    ∃ a b : S, a.IsHomogeneous (p^e+(1+s)) ∧ b.IsHomogeneous (p^e+(1+s)) ∧
      fiberErase i a = a ∧ fiberErase i b = b ∧
      (∀ j, j ≠ i → EdgeAligned (fiberVertex j U[t]) (fiberVertex j a) (fiberVertex j b)) ∧
      fiberErase i f = (fiberErase i U[t])^(p^e)*(D[t,i]^(2+k)*a) +
        (fiberErase i V[t])^(p^e)*(D[t,i]^(2+k)*b) :=
  let ⟨h,hh,hi,hf'⟩ := fiber_restriction_exists_normalized hf i
  let ⟨a,b,ha,hb,he⟩ := edge_decompose_unadjusted ht (p := p) e s i hh
  let ⟨c,d,hc,hd,hv,he'⟩ := edge_adjust ht i (p^e) s ha hb
  have hh' : h = edgeU t i ^ (p^e) * c + edgeV t i ^ (p^e) * d :=
    hi.symm.trans (he.trans he'.symm)
  have hraw : fiberErase i f = (fiberErase i U[t])^(p^e)*(D[t,i]^(2+k)*c) +
        (fiberErase i V[t])^(p^e)*(D[t,i]^(2+k)*d) := by
    rw [hf', hh', Nat.add_assoc, edge_multiply, (edge_factors t i).1, (edge_factors t i).2]
  ⟨fiberErase i c, fiberErase i d, fiberErase_homogeneous i hc, fiberErase_homogeneous i hd,
    fiberErase_idem _ _, fiberErase_idem _ _, fun j hj ↦ by
      simpa only [fiberVertex_erase hj] using hv j hj, by
      simpa only [map_add, map_mul, map_pow, fiberErase_idem, fiberErase_difference] using
        congrArg (fiberErase i) hraw⟩

private theorem third_coordinate :
    ∀ i j : Fin 3, i ≠ j → ∃ l : Fin 3, l ≠ i ∧ l ≠ j := by decide

private theorem compatible_at_vertices {n : ℕ} {a : Fin 3 → S}
    (ha : ∀ i, (a i).IsHomogeneous n) (hoe : ∀ i, fiberErase i (a i) = a i)
    (h : ∀ i j l, l ≠ i → l ≠ j → fiberVertex l (a j) = fiberVertex l (a i)) (i j : Fin 3) :
    fiberErase i (a j) = fiberErase j (a i) :=
  if hij : i = j then by rw [hij]
  else
    let ⟨l,hli,hlj⟩ := third_coordinate i j hij
    calc
      _ = C (fiberVertex l (a j)) * X l ^ n :=
        (congrArg (fiberErase i) (hoe j).symm).trans
          (fiberErase_erase_homogeneous hij hlj.symm hli.symm (ha j))
      _ = C (fiberVertex l (a i)) * X l ^ n := by rw [h i j l hli hlj]
      _ = _ := (fiberErase_erase_homogeneous (Ne.symm hij) hli.symm hlj.symm (ha i)).symm.trans
        (congrArg (fiberErase j) (hoe i))

/-- Boundary decomposition in the normalized coordinates of §5. -/
theorem fiber_edge_decomposition {t : K} (ht : IsUnit t) {p : ℕ} [ExpChar K p] (e s : ℕ) :
    FiberEdgeDecomposition t (p^e) s :=
  fun k {f} hf ↦
  let q := p^e
  let sol := fiber_single_edge ht (p := p) e s k hf
  let a (i : Fin 3) := (sol i).choose
  let b (i : Fin 3) := (sol i).choose_spec.choose
  have h (i : Fin 3) := (sol i).choose_spec.choose_spec
  let A (i : Fin 3) := D[t,i]^(2+k)*a i
  let B (i : Fin 3) := D[t,i]^(2+k)*b i
  have hv (i l : Fin 3) (hli : l ≠ i) :
      EdgeAligned (fiberVertex l U[t]) (fiberVertex l (A i)) (fiberVertex l (B i)) := by
    simpa only [A, B, map_mul] using ((h i).2.2.2.2.1 l hli).scale (fiberVertex l (D[t,i]^(2+k)))
  have he (i l : Fin 3) (hli : l ≠ i) :
      fiberVertex l f = (fiberVertex l U[t])^q * fiberVertex l (A i) +
        (fiberVertex l V[t])^q * fiberVertex l (B i) := by
    simpa only [map_add,map_mul,map_pow,fiberVertex_erase hli,A,B,q] using
      congrArg (fiberVertex l) (h i).2.2.2.2.2
  have hmatch (i j l : Fin 3) (hi : l ≠ i) (hj : l ≠ j) :=
    EdgeAligned.unique q (edge_vertex_nonzero ht l) (hv j l hj) (hv i l hi)
      ((he j l hj).symm.trans (he i l hi))
  have hA (i : Fin 3) : (A i).IsHomogeneous (3*(2+k)+(q+(1+s))) :=
    ((fiberDifference_homogeneous t i).pow _).mul (h i).1
  have hB (i : Fin 3) : (B i).IsHomogeneous (3*(2+k)+(q+(1+s))) :=
    ((fiberDifference_homogeneous t i).pow _).mul (h i).2.1
  have eA (i : Fin 3) : fiberErase i (A i) = A i := by
    simp only [A, map_mul, map_pow, fiberErase_difference, a, (h i).2.2.1]
  have eB (i : Fin 3) : fiberErase i (B i) = B i := by
    simp only [B, map_mul, map_pow, fiberErase_difference, b, (h i).2.2.2.1]
  ⟨a,b,fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2.1, fun i ↦ (h i).2.2.2.1,
    compatible_at_vertices hA eA (fun i j l hi hj ↦ (hmatch i j l hi hj).1),
    compatible_at_vertices hB eB (fun i j l hi hj ↦ (hmatch i j l hi hj).2),
    fun i ↦ (h i).2.2.2.2.2⟩

end EdgeDecomposition

end FRegularity.TightPlus
