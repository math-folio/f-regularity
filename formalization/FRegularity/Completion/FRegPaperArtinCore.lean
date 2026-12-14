module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import FRegularity.Foundations.FPurity
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# The Artinian obstruction for the single-parameter section

An elementary proof avoiding completion-quotient comparison, the structure
theorem over a DVR and the use of local duality. Source: [§10, prop:artin](../../../english/sec-completion.tex#L93).  A t-primary torsion module
is Artinian as soon as its t-kernel is Artinian.  We apply this to a genuine
localization quotient and use the Frobenius tensor of the repository.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperArtin

open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

section TorsionCriterion

/-- The n-th layer of a submodule N inside W=M[t] is tⁿN ∩ W. -/
def layer (t : R) (n : ℕ) (N : Submodule R M) :
    Submodule R (Submodule.torsionBy R M t) :=
  (N.map ((t ^ n) • (LinearMap.id : M →ₗ[R] M))).comap
    (Submodule.torsionBy R M t).subtype

theorem mem_layer_iff {t : R} {n : ℕ} {N : Submodule R M}
    {x : Submodule.torsionBy R M t} :
    x ∈ layer t n N ↔ ∃ y ∈ N, t ^ n • y = (x : M) := Iff.rfl

theorem layer_le (t : R) {i j : ℕ} {S T : Submodule R M} (hn : i ≤ j)
    (h : S ≤ T) : layer t j S ≤ layer t i T := by
  intro x hx
  obtain ⟨y, hy, he⟩ := mem_layer_iff.mp hx
  refine mem_layer_iff.mpr ⟨t ^ (j - i) • y, T.smul_mem _ (h hy), ?_⟩
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hn, he]

/-- For comparable submodules, the layers detect equality. -/
theorem le_of_layers {t : R} (ht : ∀ x : M, ∃ n : ℕ, t ^ n • x = 0)
    {S T : Submodule R M} (h : T ≤ S) (hl : ∀ n : ℕ, layer t n S ≤ layer t n T) :
    S ≤ T := by
  have aux (n : ℕ) (x : M) (hx : x ∈ S) (hn : t ^ n • x = 0) : x ∈ T := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, one_smul] at hn
      exact hn.symm ▸ T.zero_mem
    | succ n ih =>
      have htx : t ^ n • x ∈ Submodule.torsionBy R M t := by
        rw [Submodule.mem_torsionBy_iff, ← mul_smul, ← pow_succ']
        exact hn
      have hx' : (⟨_, htx⟩ : Submodule.torsionBy R M t) ∈ layer t n S :=
        mem_layer_iff.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, heq⟩ := mem_layer_iff.mp (hl n hx')
      have hxy := ih (x - y) (S.sub_mem hx (h hy))
        (by rw [smul_sub]; exact sub_eq_zero.mpr heq.symm)
      simpa only [sub_add_cancel] using T.add_mem hxy hy
  intro x hx
  obtain ⟨n, hn⟩ := ht x
  exact aux n x hx hn

private theorem anti_stable [IsArtinian R M] (f : ℕ → Submodule R M) (hf : Antitone f) :
    ∃ i : ℕ, ∀ j ≥ i, f i = f j :=
  IsArtinian.monotone_stabilizes (R := R) (M := M)
    ⟨fun i => OrderDual.toDual (f i), fun _ _ h => hf h⟩

/-- An elementary Artinian criterion. The diagonal tⁱNᵢ ∩ M[t] stabilizes;
this handles all high layers at once. Only finitely many lower layers remain. -/
theorem isArtinian_of_torsionBy {t : R} (ht : ∀ x : M, ∃ n : ℕ, t ^ n • x = 0)
    [IsArtinian R (Submodule.torsionBy R M t)] : IsArtinian R M := by
  apply monotone_stabilizes_iff_artinian.mp
  intro F
  let N : ℕ → Submodule R M := fun i => OrderDual.ofDual (F i)
  have hN : Antitone N := fun _ _ h => F.monotone h
  obtain ⟨a, ha⟩ := anti_stable (fun i => layer t i (N i))
    (fun _ _ h => layer_le t h (hN h))
  have hfixed (n : ℕ) : ∃ i : ℕ, ∀ j ≥ i, layer t n (N i) = layer t n (N j) :=
    anti_stable (fun i => layer t n (N i)) (fun _ _ h => layer_le t le_rfl (hN h))
  choose c hc using hfixed
  let k := max a ((Finset.range a).sup c)
  have hak : a ≤ k := le_max_left _ _
  refine ⟨k, fun j hj => ?_⟩
  change N k = N j
  refine le_antisymm (le_of_layers ht (hN hj) ?_) (hN hj)
  intro n
  rcases lt_or_ge n a with hn | hn
  · have hnk : c n ≤ k := (Finset.le_sup (f := c) (Finset.mem_range.mpr hn)).trans
      (le_max_right _ _)
    exact ((hc n k hnk).symm.trans (hc n j (hnk.trans hj))).le
  · have hd : layer t a (N a) = layer t (max n j) (N (max n j)) :=
      ha _ (hn.trans (le_max_left _ _))
    exact (layer_le t hn (hN hak)).trans (hd.le.trans
      (layer_le t (le_max_left _ _) (hN (le_max_right _ _))))

end TorsionCriterion

section Fractions

variable (I : Ideal R) (t : R)

/-- The localization (R/I)[1/t] as an R-module. -/
abbrev Away := LocalizedModule (Submonoid.powers t) (R ⧸ I)

/-- We quotient by the image, so no t-regularity assumption on R/I is needed. -/
noncomputable abbrev Base : Submodule R (Away I t) :=
  (LocalizedModule.mkLinearMap (Submonoid.powers t) (R ⧸ I)).range

abbrev Poles := Away I t ⧸ Base I t

def denom (n : ℕ) : Submonoid.powers t := ⟨t ^ n, n, rfl⟩

/-- The cyclic generator 1/t^n modulo the denominator-free image. -/
noncomputable def point (n : ℕ) : Poles I t :=
  (Base I t).mkQ (LocalizedModule.mk 1 (denom t n))

theorem smul_point (n : ℕ) (u : R) :
    u • point I t n =
      (Base I t).mkQ (LocalizedModule.mk (Ideal.Quotient.mk I u) (denom t n)) := by
  unfold point
  rw [← map_smul, LocalizedModule.smul'_mk, Algebra.smul_def, mul_one]
  rfl

theorem mul_point (h n : ℕ) : t ^ n • point I t (h + n) = point I t h := by
  have hd : denom t (h + n) = denom t h * denom t n :=
    Subtype.ext (pow_add t h n)
  unfold point
  rw [← map_smul, LocalizedModule.smul'_mk, hd]
  change (Base I t).mkQ (LocalizedModule.mk (denom t n • (1 : R ⧸ I))
    (denom t h * denom t n)) = _
  rw [LocalizedModule.mk_cancel_common_right]

theorem pow_point_zero (n : ℕ) : t ^ n • point I t n = 0 := by
  have h := mul_point I t 0 n
  rw [zero_add] at h
  rw [h, point]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨1, by
    rw [LocalizedModule.mkLinearMap_apply, show denom t 0 = 1 from Subtype.ext (pow_zero t)]⟩

theorem ideal_point_zero (n : ℕ) {u : R} (hu : u ∈ I) : u • point I t n = 0 := by
  rw [smul_point, Ideal.Quotient.eq_zero_iff_mem.mpr hu, LocalizedModule.zero_mk, map_zero]

theorem exists_point (x : Poles I t) : ∃ n : ℕ, ∃ u : R, u • point I t n = x := by
  obtain ⟨y, rfl⟩ := (Base I t).mkQ_surjective x
  induction y using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective m
    obtain ⟨s, n, rfl⟩ := s
    exact ⟨n, u, smul_point I t n u⟩

theorem poles_torsion (x : Poles I t) : ∃ n : ℕ, t ^ n • x = 0 := by
  obtain ⟨n, u, rfl⟩ := exists_point I t x
  exact ⟨n, by rw [smul_comm, pow_point_zero, smul_zero]⟩

/-- In fact the entire t^n-kernel is the cyclic stage generated by 1/t^n. -/
theorem pow_kernel_cyclic (n : ℕ) {x : Poles I t} (hx : t ^ n • x = 0) :
    ∃ u : R, u • point I t n = x := by
  obtain ⟨y, rfl⟩ := (Base I t).mkQ_surjective x
  rw [← map_smul] at hx
  have hb : t ^ n • y ∈ Base I t := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨m, hm⟩ := hb
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective m
  refine ⟨u, ?_⟩
  rw [smul_point]
  apply congrArg (Base I t).mkQ
  apply sub_eq_zero.mp
  apply LocalizedModule.eq_zero_of_smul_eq_zero (t ^ n) (show t ^ n ∈ Submonoid.powers t
    from ⟨n, rfl⟩)
  rw [smul_sub, LocalizedModule.smul'_mk]
  change LocalizedModule.mk (denom t n • Ideal.Quotient.mk I u) (denom t n) - t ^ n • y = 0
  rw [LocalizedModule.mk_cancel]
  exact sub_eq_zero.mpr hm

/-- A vanishing fraction would contradict the fixed separation offset at a
large enough denominator. -/
theorem cleared_of_point_zero (n : ℕ) {w : R} (hw : w • point I t n = 0) :
    ∃ a : ℕ, t ^ a * w ∈ I ⊔ (Ideal.span {t} : Ideal R) ^ (a + n) := by
  rw [smul_point] at hw
  have hb : LocalizedModule.mk (Ideal.Quotient.mk I w) (denom t n) ∈ Base I t :=
    (Submodule.Quotient.mk_eq_zero _).mp hw
  obtain ⟨m, hm⟩ := hb
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [LocalizedModule.mkLinearMap_apply] at hm
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := LocalizedModule.mk_eq.mp hm.symm
  rw [one_smul] at ha
  change t ^ a • Ideal.Quotient.mk I w = t ^ a • t ^ n • Ideal.Quotient.mk I b at ha
  rw [← mul_smul, ← pow_add, Algebra.smul_def, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_mul] at ha
  have hI := Ideal.Quotient.eq.mp ha
  have ht : t ^ (a + n) * b ∈ (Ideal.span {t} : Ideal R) ^ (a + n) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) _)
  exact ⟨a, by simpa only [sub_add_cancel] using Submodule.add_mem_sup hI ht⟩

end Fractions

section Artinian

open IsLocalRing

variable [IsNoetherianRing R] [IsLocalRing R]

private theorem artinian_section {J : Ideal R} (hJ : J ≠ ⊤)
    (hr : maximalIdeal R ≤ J.radical) : IsArtinian R (R ⧸ J) := by
  let : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let : IsNoetherianRing (R ⧸ J) := isNoetherianRing_of_surjective R _
    (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hm : (maximalIdeal R).map (Ideal.Quotient.mk J) = maximalIdeal (R ⧸ J) := by
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp [sup_eq_left.mpr (le_maximalIdeal hJ)]
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr
    (IsNoetherian.noetherian (maximalIdeal R))
  have hart : IsArtinianRing (R ⧸ J) := by
    apply (isArtinianRing_iff_isNilpotent_maximalIdeal (R ⧸ J)).mpr
    refine ⟨n, ?_⟩
    rwa [← hm, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact isArtinian_of_surjective_algebraMap (R := R ⧸ J)
    (show Function.Surjective (algebraMap R (R ⧸ J)) from Ideal.Quotient.mk_surjective)

/-- The t-kernel is an actual quotient of R/(I+t); it may be smaller when I
has t-torsion. -/
theorem torsionBy_isArtinian {I : Ideal R} {t : R} (hI : I ≠ ⊤)
    (ht : t ∈ maximalIdeal R) (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical) :
    IsArtinian R (Submodule.torsionBy R (Poles I t) t) := by
  let J := I ⊔ Ideal.span {t}
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (sup_le (le_maximalIdeal hI) ((Ideal.span_singleton_le_iff_mem _).mpr ht))
  have ha : IsArtinian R (R ⧸ J) := artinian_section hJ hr
  let f := LinearMap.toSpanSingleton R (Poles I t) (point I t 1)
  have hf : J ≤ LinearMap.ker f := by
    refine sup_le (fun x hx => LinearMap.mem_ker.mpr (ideal_point_zero I t 1 hx)) ?_
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply LinearMap.mem_ker.mpr
    change t • point I t 1 = 0
    simpa only [pow_one] using pow_point_zero I t 1
  let g := J.liftQ f hf
  apply isArtinian_of_le (t := LinearMap.range g)
  intro x hx
  obtain ⟨u, hu⟩ := pow_kernel_cyclic I t 1 (x := x) (by rw [pow_one]; exact hx)
  exact ⟨J.mkQ u, hu⟩

/-- Artinianness is a consequence of the parameter condition alone. -/
theorem poles_isArtinian {I : Ideal R} {t : R} (hI : I ≠ ⊤)
    (ht : t ∈ maximalIdeal R) (hr : maximalIdeal R ≤ (I ⊔ Ideal.span {t}).radical) :
    IsArtinian R (Poles I t) := by
  have := torsionBy_isArtinian hI ht hr
  exact isArtinian_of_torsionBy (poles_torsion I t)

end Artinian

section Frobenius

variable {p : ℕ} [ExpChar R p]

/-- Tensor definition of zero tight closure in a domain, with the twisted
factor written on the right. No finiteness is imposed on M. -/
def ZeroTight (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p]
    {M : Type v} [AddCommGroup M] [Module R M] (x : M) : Prop :=
  ∃ d : R, d ≠ 0 ∧ ∃ E : ℕ, ∀ e ≥ E, x ⊗ₜ[R] pushF p e d = 0

/-- Finitistic tight closure: the union over the finitely generated submodules. -/
def ZeroFinitistic (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p]
    {M : Type v} [AddCommGroup M] [Module R M] (x : M) : Prop :=
  ∃ N : Submodule R M, N.FG ∧ ∃ hx : x ∈ N, ZeroTight R p (⟨x, hx⟩ : N)

theorem zero_finitistic [Nontrivial R] : ZeroFinitistic R p (0 : M) := by
  refine ⟨⊥, Submodule.fg_bot, Submodule.zero_mem _, 1, one_ne_zero, 0, fun e _ => ?_⟩
  change (0 : (⊥ : Submodule R M)) ⊗ₜ[R] pushF p e (1 : R) = 0
  rw [TensorProduct.zero_tmul]

theorem ZeroTight.map {M' : Type*} [AddCommGroup M'] [Module R M'] {x : M}
    (hx : ZeroTight R p x) (f : M →ₗ[R] M') : ZeroTight R p (f x) := by
  obtain ⟨d, hd, E, hE⟩ := hx
  refine ⟨d, hd, E, fun e he => ?_⟩
  simpa only [LinearMap.rTensor_tmul, map_zero] using
    congrArg (f.rTensor (FrobeniusSpace p e R)) (hE e he)

private theorem pow_mem_of_pushF {I : Ideal R} {e : ℕ} {x : R}
    (hx : pushF p e x ∈ (I • ⊤ : Submodule R (FrobeniusSpace p e R))) :
    x ∈ frobeniusPower p e I := by
  let forget : FrobeniusSpace p e R →+ R := AddMonoidHom.id R
  refine Submodule.smul_induction_on
    (p := fun y => forget y ∈ frobeniusPower p e I) hx ?_ ?_
  · intro r hr y _
    change (iterateFrobenius R p e r) * (forget y) ∈ frobeniusPower p e I
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)
  · intro y z hy hz
    rw [map_add]
    exact Ideal.add_mem _ hy hz

private theorem zero_of_quotient_tight (hw : WeaklyFRegular p R)
    {I : Ideal R} {x : R} (hx : ZeroTight R p (Ideal.Quotient.mk I x)) :
    Ideal.Quotient.mk I x = 0 := by
  obtain ⟨d, hd, E, hE⟩ := hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine hw I x ⟨d, hd, E, fun e he => ?_⟩
  have hz := hE e he
  have hq : Ideal.Quotient.mk I x = x • (1 : R ⧸ I) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hq, TensorProduct.smul_tmul, ← pushF_smul] at hz
  have hc := congrArg (TensorProduct.quotTensorEquivQuotSMul (FrobeniusSpace p e R) I) hz
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at hc
  rw [mul_comm]
  exact pow_mem_of_pushF ((Submodule.Quotient.mk_eq_zero _).mp hc)

theorem zero_of_cyclic_tight (hw : WeaklyFRegular p R) (y : M)
    (hy : ∀ z : M, ∃ r : R, r • y = z) {x : M} (hx : ZeroTight R p x) : x = 0 := by
  let f := LinearMap.toSpanSingleton R M y
  have hf : Function.Surjective f := hy
  let g := (f.quotKerEquivOfSurjective hf).symm
  have hg : ZeroTight R p (g x) := hx.map g.toLinearMap
  apply g.injective
  rw [map_zero]
  let I : Ideal R := LinearMap.ker f
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g x : R ⧸ I)
  rw [← ha] at hg ⊢
  exact zero_of_quotient_tight hw hg

/-- A finite submodule is contained in a single cyclic stage. -/
theorem exists_common_exponent {t : R} (ht : ∀ x : M, ∃ n : ℕ, t ^ n • x = 0)
    (N : Submodule R M) (hN : N.FG) : ∃ n : ℕ, ∀ x ∈ N, t ^ n • x = (0 : M) := by
  induction N, hN using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨n, hn⟩ := ht x
    refine ⟨n, fun y hy => ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm, hn, smul_zero]
  | sup A B _ _ hA hB =>
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨a + b, fun x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add, pow_add, mul_smul, mul_smul, smul_comm _ _ y,
      ha y hy, hb z hz, smul_zero, smul_zero, add_zero]

theorem finitistic_zero (hw : WeaklyFRegular p R) {I : Ideal R} {t : R}
    {x : Poles I t} (hx : ZeroFinitistic R p x) : x = 0 := by
  obtain ⟨N, hN, hxn, hn⟩ := hx
  obtain ⟨n, hkill⟩ := exists_common_exponent (poles_torsion I t) N hN
  let S := Submodule.torsionBy R (Poles I t) (t ^ n)
  have hle : N ≤ S := fun x hx => hkill x hx
  let y : S := ⟨point I t n, pow_point_zero I t n⟩
  have hy : ∀ z : S, ∃ r : R, r • y = z := by
    intro z
    obtain ⟨r, hr⟩ := pow_kernel_cyclic I t n (x := z.val) z.property
    exact ⟨r, Subtype.ext hr⟩
  have hz := zero_of_cyclic_tight hw y hy (hn.map (Submodule.inclusion hle))
  exact congrArg Subtype.val hz

theorem finitistic_iff_zero [Nontrivial R] (hw : WeaklyFRegular p R) {I : Ideal R} {t : R}
    (x : Poles I t) : ZeroFinitistic R p x ↔ x = 0 := by
  refine ⟨finitistic_zero hw, ?_⟩
  rintro rfl
  exact zero_finitistic

/-- An exponent-dependent denominator suffices for every fraction w/t^k.
The killing occurs after tensoring the whole module, not a fixed cyclic stage. -/
theorem point_tight {I : Ideal R} {t δ w : R} (hd : δ ≠ 0)
    (hc : ∀ e : ℕ, 0 < e → ∃ n : ℕ, t ^ n * δ * w ^ (p ^ e) ∈ frobeniusPower p e I)
    (k : ℕ) : ZeroTight R p (w • point I t k) := by
  refine ⟨δ, hd, 1, fun e he => ?_⟩
  obtain ⟨n, hn⟩ := hc e he
  have hle : n ≤ n * p ^ e := Nat.le_mul_of_pos_right n (expChar_pow_pos R p e)
  have hexp : t ^ (n * p ^ e) = t ^ (n * p ^ e - n) * t ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hmul : (t ^ n * w) ^ (p ^ e) * δ =
      t ^ (n * p ^ e - n) * (t ^ n * δ * w ^ (p ^ e)) := by
    simp only [mul_pow, ← pow_mul, hexp, mul_assoc, mul_left_comm, mul_comm]
  have hin : (t ^ n * w) ^ (p ^ e) * δ ∈ frobeniusPower p e I :=
    hmul ▸ (frobeniusPower p e I).mul_mem_left _ hn
  have htop := mem_smul_top_of_mem_frobeniusPower (φ := pushF p e) (pushF_smul e) hin
  rw [← mul_point I t k n, ← mul_smul, mul_comm w, TensorProduct.smul_tmul, ← pushF_smul]
  refine Submodule.smul_induction_on
    (p := fun z => point I t (k + n) ⊗ₜ[R] z = 0) htop ?_ ?_
  · intro a ha z _
    rw [← TensorProduct.smul_tmul, ideal_point_zero I t _ ha, TensorProduct.zero_tmul]
  · intro y z hy hz
    rw [TensorProduct.tmul_add, hy, hz, add_zero]

end Frobenius

end FRegularity.PaperArtin
