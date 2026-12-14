module

public import FRegularity.Affine.FRegPaperAffine
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The affine algebra itself is not weakly F-regular

Weak F-regularity passes to stalks at maximal ideals: any denominator
is a unit modulo every power of the maximal ideal. This does *not*
assert the corresponding implication at arbitrary primes or principal
opens. In the affine family the closed point over t = 1 is already bad.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

namespace FRegularity.PaperAffine
open WeakLocus

section AtMaximal

variable {R : Type*} [CommRing R]

lemma local_separated [IsNoetherianRing R] [IsLocalRing R]
    {K I : Ideal R} (hK : K ≠ ⊤) (z : R)
    (h : ∀ n : ℕ, z ∈ I ⊔ K ^ n) : z ∈ I := by
  let π := Ideal.Quotient.mk I
  have hp (n : ℕ) : π z ∈ (K ^ n • ⊤ : Submodule R (R ⧸ I)) := by
    simpa only [π, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
      Ideal.Quotient.algebraMap_eq, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
      using Ideal.mem_map_of_mem π (h n)
  have hi : π z ∈ (⨅ n : ℕ, K ^ n • ⊤ : Submodule R (R ⧸ I)) :=
    (Submodule.mem_iInf _).mpr hp
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot R).mp
    ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ I) K hK) ▸ hi))

lemma outside_max_mul (Q I : Ideal R) [hQ : Q.IsMaximal] {a x : R} (ha : a ∉ Q)
    (h : a*x ∈ I) (n : ℕ) (hn : ∀ b ∈ Q, b^n ∈ I) : x ∈ I := by
  have ht : Ideal.span {a} ⊔ Q = ⊤ := by
    by_contra htop
    have he := hQ.eq_of_le htop (show Q ≤ Ideal.span {a} ⊔ Q from le_sup_right)
    exact ha (he.symm ▸ (show a ∈ Ideal.span {a} ⊔ Q from
      (show Ideal.span {a} ≤ Ideal.span {a} ⊔ Q from le_sup_left) (Ideal.subset_span (Set.mem_singleton a))))
  obtain ⟨r,b,hb,he⟩ := Ideal.mem_span_singleton_sup.mp
    (show 1 ∈ Ideal.span {a} ⊔ Q by simp [ht])
  have hc : IsCoprime a b := ⟨r,1,by simpa only [one_mul] using he⟩
  obtain ⟨u,v,hv⟩ := (show IsCoprime a (b^n) from hc.pow_right)
  have heq : x = u * (a*x) + (v*x) * (b^n) := by
    calc
      _ = (u * a + v * b^n) * x := by rw [hv,one_mul]
      _ = _ := by ring
  rw [heq]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ (hn b hb))

/-- Weak regularity at every maximal ideal. The proof clears each
Frobenius denominator separately after thickening the closed point. -/
theorem weak_at_maximal {p : ℕ} [ExpChar R p] [IsDomain R] [IsNoetherianRing R]
    (h : WeaklyFRegular p R) (Q : Ideal R) [Q.IsMaximal] :
    letI : ExpChar (Localization.AtPrime Q) p :=
      expChar_of_injective_algebraMap (IsLocalization.injective _
        (Ideal.primeCompl_le_nonZeroDivisors Q)) p
    WeaklyFRegular p (Localization.AtPrime Q) := by
  let S := Localization.AtPrime Q
  let f := algebraMap R S
  let : ExpChar S p := expChar_of_injective_algebraMap
    (IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors Q)) p
  let : IsNoetherianRing S := IsLocalization.isNoetherianRing Q.primeCompl S inferInstance
  intro J y hy
  obtain ⟨d,hd,N,hw⟩ := hy
  obtain ⟨⟨c,u⟩,hu⟩ := IsLocalization.surj Q.primeCompl d
  obtain ⟨⟨x,v⟩,hv⟩ := IsLocalization.surj Q.primeCompl y
  change d * f u = f c at hu
  change y * f v = f x at hv
  have hc : c ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hu
    exact hd ((IsLocalization.map_units S u).mul_left_inj.mp
      (hu.trans (zero_mul _).symm))
  let I := J.comap f
  have hi : I.map f = J := IsLocalization.map_under Q.primeCompl S J
  have hs (e : ℕ) (he : N ≤ e) :
      ∃ a : R, a ∉ Q ∧ a * (c * x^(p^e)) ∈ frobeniusPower p e I := by
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff
      Q.primeCompl S (frobeniusPower p e I) (c*x^(p^e))).mp
    have hmap : (frobeniusPower p e I).map f = frobeniusPower p e J := by
      change (I.map (iterateFrobenius R p e)).map f = _
      rw [Ideal.map_map, f.iterateFrobenius_comm p e, ← Ideal.map_map, hi]
      rfl
    change f (c*x^(p^e)) ∈ (frobeniusPower p e I).map f
    rw [hmap, map_mul, map_pow, ← hu, ← hv, mul_pow]
    rw [mul_mul_mul_comm]
    exact (frobeniusPower p e J).mul_mem_right _ (hw e he)
  have hx (n : ℕ) : x ∈ I ⊔ Q^n := by
    apply h
    refine ⟨c,hc,N,?_⟩
    intro e he
    obtain ⟨a,ha,ha'⟩ := hs e he
    have hm : a*(c*x^(p^e)) ∈ frobeniusPower p e (I ⊔ Q^n) :=
      Ideal.map_mono (show I ≤ I ⊔ Q^n from le_sup_left) ha'
    apply outside_max_mul Q _ ha hm (n*p^e)
    intro b hb
    rw [pow_mul]
    exact Ideal.mem_map_of_mem (iterateFrobenius R p e)
      (show b^n ∈ I ⊔ Q^n from (show Q^n ≤ I ⊔ Q^n from le_sup_right) (Ideal.pow_mem_pow hb n))
  apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S v)).mp
  rw [mul_comm, hv]
  refine local_separated (K := Q.map f) ?_ (f x) ?_
  · rw [show Q.map f = IsLocalRing.maximalIdeal S from Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.IsMaximal.ne_top (inferInstance)
  · intro n
    simpa only [Ideal.map_sup,Ideal.map_pow,hi] using Ideal.mem_map_of_mem f (hx n)

end AtMaximal

/-- The actual affine example is not weakly F-regular over *any*
field of positive characteristic; perfectness is needed elsewhere
for the good stalk at the origin, not here. -/
theorem affine_not_weak (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    let t := (Polynomial.X : Polynomial k)
    let C := interpolationAlgebra t
    letI : ExpChar C p := C.val.toRingHom.expChar Subtype.val_injective p
    ¬ WeaklyFRegular p C := by
  let t := (Polynomial.X : Polynomial k)
  let C := interpolationAlgebra t
  let : ExpChar C p := C.val.toRingHom.expChar Subtype.val_injective p
  let f := (Polynomial.evalRingHom (1:k)).comp (coeff t)
  have hf : Function.Surjective f := by
    intro z
    refine ⟨algebraMap (Polynomial k) C (Polynomial.C z), ?_⟩
    unfold f
    rw [RingHom.comp_apply,coeff_base t _]
    simp
  have hq : (RingHom.ker f).IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  let Q : PrimeSpectrum C := ⟨RingHom.ker f, hq.isPrime⟩
  have : Q.asIdeal.IsMaximal := hq
  have : IsNoetherianRing C := isNoetherianRing_of_fg
    ((Subalgebra.fg_iff_finiteType _).mpr (globalFiniteType k p))
  have hl : line t ≤ Q := by
    intro z hz
    change f z = 0
    unfold f
    rw [RingHom.comp_apply,RingHom.mem_ker.mp hz,map_zero]
  have ht : algebraMap (Polynomial k) C t ∉ Q.asIdeal := by
    intro h
    have hh : f (algebraMap (Polynomial k) C t) = 0 := RingHom.mem_ker.mp h
    unfold f at hh
    rw [RingHom.comp_apply, coeff_base t _] at hh
    simp [t] at hh
  exact fun h ↦ puncturedLine k p Q hl ht (weak_at_maximal h Q.asIdeal)

end FRegularity.PaperAffine
