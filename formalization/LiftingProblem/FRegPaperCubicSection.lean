module

public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Localization.Basic

/-!
# The section by the interpolation parameter

Source: [§10, lem:complete and prop:artin](../../papers/f-regularity/sec-completion.tex).
Rather than using a completed cubic basis, we prove the exact order of X²
and the radical of the original section on the vertex ring.  Both statements
can then be transported through faithful flatness.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity.PaperPrecision

/-! ## The radical of the section by the parameter -/

section Radical

open IsLocalRing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Elementary radical argument in abstract local rings, isolated from the
implementation of the vertex localization. -/
private theorem mem_of_cubic_shape {A B R : Type*} [CommRing A] [CommRing B]
    [CommRing R] [IsLocalRing A] [IsLocalRing R] (f : B →+* R) (g : A →+* B)
    (K : Ideal R) (hle : K ≤ maximalIdeal R) {t : A} (hgen : maximalIdeal A = Ideal.span {t})
    (ht : f (g t) ∈ K) {x : B} (hx : f x ∈ K) {y : B} (hy' : f y ∈ maximalIdeal R)
    {a b c : A} (hmem : f (y - (g a + g b * x + g c * x ^ 2)) ∈ K) : f y ∈ K := by
  have hd : f y - f (g a + g b * x + g c * x ^ 2) ∈ K := by
    rwa [map_sub] at hmem
  have hsub : f y - f (g a) ∈ K := by
    have hm := K.add_mem (K.add_mem hd (K.mul_mem_left (f (g b)) hx))
      (K.mul_mem_left (f (g c)) (K.pow_mem_of_mem hx 2 (by decide)))
    rw [map_add, map_add, map_mul, map_mul, map_pow] at hm
    convert hm using 1
    ring
  have hu : f (g a) ∈ maximalIdeal R := by
    have hsum := (maximalIdeal R).add_mem hy' ((maximalIdeal R).neg_mem (hle hsub))
    rw [← sub_eq_add_neg, sub_sub_cancel] at hsum
    exact hsum
  have ha : a ∈ maximalIdeal A := by
    rw [mem_maximalIdeal, mem_nonunits_iff] at hu ⊢
    exact fun h => hu ((h.map g).map f)
  rw [hgen, Ideal.mem_span_singleton] at ha
  obtain ⟨u, rfl⟩ := ha
  have hh : f (g (t * u)) ∈ K := by
    rw [map_mul, map_mul]
    exact K.mul_mem_right _ ht
  simpa only [sub_add_cancel] using K.add_mem hsub hh
end Radical

end FRegularity.PaperPrecision

namespace FRegularity.PaperArtin

variable {R : Type*} [CommRing R]

section ExactOrder

set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The residue of X², even after multiplying by a power of the parameter,
does not gain a single order in the localization. Only the three-term spanning
lemma before localizing and nonvanishing of scalar multiples of X² are needed. -/
private theorem separate_cubic [IsDomain A] [IsLocalRing R]
    (f : B →+* R) (g : A →+* B) (J : Ideal B)
    (hsurj : ∀ u : R, ∃ s : R, IsUnit s ∧ ∃ r : B, u * s = f r)
    (t : A) (ht : t ≠ 0) (hm : f (g t) ∈ IsLocalRing.maximalIdeal R)
    (X : B) (hcube : X ^ 3 ∈ J)
    (hfaith : ∀ d : A, d ≠ 0 → f (g d * X ^ 2) ∉ J.map f)
    (hspan : ∀ r : B, ∃ a b c : A, r - (g a + g b * X + g c * X ^ 2) ∈ J)
    (h : ℕ) :
    f (g t) ^ h * f X ^ 2 ∉ J.map f ⊔ (Ideal.span {f (g t)}) ^ (h + 1) := by
  intro hin
  let q := Ideal.Quotient.mk (J.map f)
  let F := q.comp (f.comp g)
  let Y := q (f X)
  let τ := f (g t)
  have htop (d : A) (hd : F d * Y ^ 2 = 0) : d = 0 := by
    by_contra hne
    apply hfaith d hne
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_pow, map_mul, map_pow]
    exact hd
  have hy : Y ^ 3 = 0 := by
    unfold Y
    rw [← map_pow, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f hcube)
  obtain ⟨y, hyI, z, hz, he⟩ := Submodule.mem_sup.mp hin
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
  obtain ⟨u, rfl⟩ := hz
  have he' : q (f (g t) ^ h * f X ^ 2) = q (f (g t) ^ (h + 1) * u) := by
    rw [← he, map_add, show q y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hyI, zero_add]
  obtain ⟨s, hs, r, hru⟩ := hsurj u
  obtain ⟨a, b, c, habc⟩ := hspan r
  have hd : q (f r) = F a + F b * Y + F c * Y ^ 2 := by
    have hq : q (f r) = q (f (g a + g b * X + g c * X ^ 2)) := by
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact Ideal.mem_map_of_mem f habc
    rw [hq, map_add, map_add, map_mul, map_mul, map_pow, map_add, map_add, map_mul,
      map_mul, map_pow]
    rfl
  let v := s - τ * f (g c)
  have hv : IsUnit v := by
    by_contra hnv
    have hvm : v ∈ IsLocalRing.maximalIdeal R := hnv
    have hterm : τ * f (g c) ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.maximalIdeal R).mul_mem_right _ hm
    apply (show s ∉ IsLocalRing.maximalIdeal R from fun h => h hs)
    simpa only [v, sub_add_cancel] using (IsLocalRing.maximalIdeal R).add_mem hvm hterm
  have hrel : q v * (F (t ^ h) * Y ^ 2) =
      F (t ^ (h + 1) * a) + F (t ^ (h + 1) * b) * Y := by
    have heq : q s * q (τ ^ h * f X ^ 2) = q (τ ^ (h + 1)) * q (f r) := by
      change q s * q (f (g t) ^ h * f X ^ 2) = _
      rw [he', ← map_mul, ← map_mul, mul_comm s, mul_assoc, hru]
    rw [map_mul q (τ ^ h), map_pow q, map_pow q, map_pow q] at heq
    rw [hd] at heq
    change q s * (F t ^ h * Y ^ 2) =
      F t ^ (h + 1) * (F a + F b * Y + F c * Y ^ 2) at heq
    rw [show q v = q s - F t * F c by unfold v; rw [map_sub, map_mul]; rfl,
      map_mul F, map_mul F, map_pow F, map_pow F]
    linear_combination heq
  have ha : t ^ (h + 1) * a = 0 := by
    apply htop
    linear_combination -Y ^ 2 * hrel + (q v * F (t ^ h) * Y - F (t ^ (h + 1) * b)) * hy
  rw [ha, map_zero, zero_add] at hrel
  have hb : t ^ (h + 1) * b = 0 := by
    apply htop
    linear_combination -Y * hrel + (q v * F (t ^ h)) * hy
  rw [hb, map_zero, zero_mul] at hrel
  have hz : F (t ^ h) * Y ^ 2 = 0 := (hv.map q).mul_left_cancel (by rwa [mul_zero])
  exact pow_ne_zero h ht (htop _ hz)

end ExactOrder
end FRegularity.PaperArtin

namespace FRegularity.PaperPrecision

section CubicData
open IsLocalRing

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
  [IsDomain A] [IsLocalRing A] [IsLocalRing R] [Algebra A B] [Algebra B R]

theorem cubic_section (J : Ideal B) (M : Submonoid B) [IsLocalization M R]
    (t : A) (ht : t ≠ 0) (hgen : maximalIdeal A = Ideal.span {t})
    (hm : algebraMap B R (algebraMap A B t) ∈ maximalIdeal R)
    (X : B) (hcube : Ideal.Quotient.mk J X ^ 3 = 0)
    (hfaith : ∀ d : A, d ≠ 0 → algebraMap B R (algebraMap A B d * X ^ 2) ∉
      J.map (algebraMap B R))
    (hspan : ∀ z : B ⧸ J, ∃ a b c : A,
       z = algebraMap A _ a + algebraMap A _ b * Ideal.Quotient.mk J X +
        algebraMap A _ c * (Ideal.Quotient.mk J X) ^ 2) :
    let f := algebraMap B R
    let τ := f (algebraMap A B t)
    maximalIdeal R ≤ (J.map f ⊔ Ideal.span {τ}).radical ∧
      ∀ h : ℕ, τ ^ h * f X ^ 2 ∉ J.map f ⊔ (Ideal.span {τ}) ^ (h + 1) := by
  let f := algebraMap B R
  let g := algebraMap A B
  let τ := f (g t)
  let K := (J.map f ⊔ Ideal.span {τ}).radical
  have hs (u : R) : ∃ s : R, IsUnit s ∧ ∃ r : B, u * s = f r := by
    obtain ⟨⟨r, s⟩, hru⟩ := IsLocalization.surj M u
    exact ⟨f s, IsLocalization.map_units R s, r, hru⟩
  have hx3 : X ^ 3 ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rwa [map_pow]
  have hg (y : B) : ∃ a b c : A, y - (g a + g b * X + g c * X ^ 2) ∈ J := by
    obtain ⟨a, b, c, habc⟩ := hspan (Ideal.Quotient.mk J y)
    refine ⟨a, b, c, ?_⟩
    apply Ideal.Quotient.eq.mp
    rw [map_add, map_add, map_mul, map_mul, map_pow]
    exact habc
  refine ⟨?_, PaperArtin.separate_cubic f g J hs t ht hm X hx3 hfaith hg⟩
  by_cases hK : K = ⊤
  · exact le_top.trans hK.ge
  have hle : K ≤ maximalIdeal R := le_maximalIdeal hK
  have hI : J.map f ≤ K := le_sup_left.trans Ideal.le_radical
  have hx : f X ∈ K := by
    apply Ideal.mem_radical_iff.mpr
    exact ⟨3, by rw [← map_pow]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem f hx3)⟩
  have htK : f (g t) ∈ K := Ideal.le_radical (Ideal.mem_sup_right
    (Ideal.mem_span_singleton_self τ))
  intro u hu
  obtain ⟨s, hunit, y, he⟩ := hs u
  obtain ⟨a, b, c, hd⟩ := hg y
  have hy : f y ∈ maximalIdeal R := he ▸ (maximalIdeal R).mul_mem_right s hu
  have hmem : f y ∈ K := mem_of_cubic_shape f g K hle hgen htK
    (x := X) (y := y) (a := a) (b := b) (c := c) hx hy (hI (Ideal.mem_map_of_mem f hd))
  rw [← he] at hmem
  exact (K.mul_unit_mem_iff_mem hunit).mp hmem

end CubicData

end FRegularity.PaperPrecision
