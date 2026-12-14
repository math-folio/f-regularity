module

public import FRegularity.GenericFiber.FEdgeForms
public import FRegularity.GenericFiber.FGenericFiberContainment

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity

open MvPolynomial

variable {K : Type*} [Field K]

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

private theorem align_scalar {u v x y d : K} (q : ℕ) (a b : K) (hn : u ≠ 0 ∨ v ≠ 0)
    (hu : u = d*x) (hv : v = d*y) :
    ∃ l : K, EdgeAligned u (a+y^q*l) (b-x^q*l) :=
  open Classical in
  if h : u = 0 then
    have hy : y ≠ 0 := fun he ↦ (hn.resolve_left (not_not.mpr h)) (by rw [hv, he, mul_zero])
    ⟨-a/y^q, fun _ ↦ by rw [mul_div_cancel₀ _ (pow_ne_zero q hy), add_neg_cancel],
      fun h' ↦ False.elim (h' h)⟩
  else
    have hx : x ≠ 0 := fun he ↦ h (by rw [hu, he, mul_zero])
    ⟨b/x^q, fun h' ↦ False.elim (h h'), fun _ ↦ by rw [mul_div_cancel₀ _ (pow_ne_zero q hx),
      sub_self]⟩

private noncomputable def edgeLinear (v : Fin 3 → K) : S := ∑ j, C (v j)*X j

private theorem edgeLinear_hom (v : Fin 3 → K) : (edgeLinear v).IsHomogeneous 1 :=
  (homogeneousSubmodule (Fin 3) K 1).sum_mem fun j _ ↦ (isHomogeneous_X K j).C_mul _

private theorem edgeLinear_eval (v : Fin 3 → K) (j : Fin 3) : fiberVertex j (edgeLinear v) = v j := by
  simp [edgeLinear, Finset.sum_ite_eq']

private theorem adjust_identity {R : Type*} [CommRing R] (u v a b l : R) :
    u*(a+v*l)+v*(b-u*l) = u*a+v*b := by ring

private theorem edge_adjust {t : K} (ht : t ≠ 0) (i : Fin 3) (q : ℕ) {a b : S}
    (ha : a.IsHomogeneous (q+1)) (hb : b.IsHomogeneous (q+1)) :
    ∃ a' b' : S, a'.IsHomogeneous (q+1) ∧ b'.IsHomogeneous (q+1) ∧
      (∀ j, j ≠ i → EdgeAligned (fiberVertex j U[t]) (fiberVertex j a') (fiberVertex j b')) ∧
      edgeU t i ^ q * a' + edgeV t i ^ q * b' = edgeU t i ^ q * a + edgeV t i ^ q * b :=
  have fac := edge_factors t i
  have hs (j : Fin 3) : ∃ l : K, j ≠ i → EdgeAligned (fiberVertex j U[t])
      (fiberVertex j a + fiberVertex j (edgeV t i) ^ q * l)
      (fiberVertex j b - fiberVertex j (edgeU t i) ^ q * l) :=
    if hj : j ≠ i then
      let ⟨l,hl⟩ := align_scalar (d := fiberVertex j D[t,i])
        (x := fiberVertex j (edgeU t i)) (y := fiberVertex j (edgeV t i))
        q (fiberVertex j a) (fiberVertex j b) (edge_vertex_nonzero ht j)
        (by rw [← map_mul, ← fac.1, fiberVertex_erase hj])
        (by rw [← map_mul, ← fac.2, fiberVertex_erase hj])
      ⟨l, fun _ ↦ hl⟩
    else ⟨0, fun h ↦ False.elim (hj h)⟩
  let v (j : Fin 3) := (hs j).choose
  let l := edgeLinear v
  have hu : (edgeU t i ^ q).IsHomogeneous q := by simpa using (edgeU_hom t i).pow q
  have hv : (edgeV t i ^ q).IsHomogeneous q := by simpa using (edgeV_hom t i).pow q
  ⟨a+edgeV t i^q*l, b-edgeU t i^q*l, ha.add (hv.mul (edgeLinear_hom v)),
    hb.sub (hu.mul (edgeLinear_hom v)), fun j hj ↦ by
      simpa only [map_add,map_sub,map_mul,map_pow,l,edgeLinear_eval] using (hs j).choose_spec hj,
    adjust_identity _ _ _ _ _⟩

private theorem edge_multiply {R : Type*} [CommRing R] (d u v a b : R) (q n : ℕ) :
    d^(q+n) * (u^q*a + v^q*b) = (d*u)^q * (d^n*a) + (d*v)^q * (d^n*b) := by
  rw [pow_add, mul_pow, mul_pow]
  ring

theorem fiber_single_edge {t : K} (ht : t ≠ 0) {p : ℕ} [ExpChar K p] (e k : ℕ)
    {f : S} (hf : f ∈ genericFiberPiece t (2*p^e+1) (p^e+2+k)) (i : Fin 3) :
    ∃ a b : S, a.IsHomogeneous (p^e+1) ∧ b.IsHomogeneous (p^e+1) ∧
      fiberErase i a = a ∧ fiberErase i b = b ∧
      (∀ j, j ≠ i → EdgeAligned (fiberVertex j U[t]) (fiberVertex j a) (fiberVertex j b)) ∧
      fiberErase i f = (fiberErase i U[t])^(p^e)*(D[t,i]^(2+k)*a) +
        (fiberErase i V[t])^(p^e)*(D[t,i]^(2+k)*b) :=
  let ⟨h,hh,hi,hf'⟩ := fiber_restriction_exists_normalized hf i
  let ⟨a,b,ha,hb,he⟩ := edge_decompose_unadjusted ht (p := p) e i hh
  let ⟨c,d,hc,hd,hv,he'⟩ := edge_adjust ht i (p^e) ha hb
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
theorem fiber_edge_decomposition {t : K} (ht : t ≠ 0) {p : ℕ} [ExpChar K p] (e : ℕ) :
    FiberEdgeDecomposition t (p^e) :=
  fun k {f} hf ↦
  let q := p^e
  let sol := fiber_single_edge ht (p := p) e k hf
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
  have hA (i : Fin 3) : (A i).IsHomogeneous (3*(2+k)+(q+1)) :=
    ((fiberDifference_homogeneous t i).pow _).mul (h i).1
  have hB (i : Fin 3) : (B i).IsHomogeneous (3*(2+k)+(q+1)) :=
    ((fiberDifference_homogeneous t i).pow _).mul (h i).2.1
  have eA (i : Fin 3) : fiberErase i (A i) = A i := by
    simp only [A, map_mul, map_pow, fiberErase_difference, a, (h i).2.2.1]
  have eB (i : Fin 3) : fiberErase i (B i) = B i := by
    simp only [B, map_mul, map_pow, fiberErase_difference, b, (h i).2.2.2.1]
  ⟨a,b,fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2.1, fun i ↦ (h i).2.2.2.1,
    compatible_at_vertices hA eA (fun i j l hi hj ↦ (hmatch i j l hi hj).1),
    compatible_at_vertices hB eB (fun i j l hi hj ↦ (hmatch i j l hi hj).2),
    fun i ↦ (h i).2.2.2.2.2⟩

end FRegularity
