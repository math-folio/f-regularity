module

public import FRegularity.TestIdeals.FRegPaperTestIdealIdentities
public import FRegularity.Construction.FRegPaperClosedFiberIndependence
public import FRegularity.Construction.FRegPaperClosedFiberSpan
public import FRegularity.Localization.FRegPaperLocalize

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

namespace FRegularity.PaperTests
open FRegularity.PaperAudit

/-- Normal form and triangular coefficient independence imply contraction
without asking Lean to expand the actual localization ring operations. -/
private theorem saturation_of_cubic_normal_forms {R A : Type} [CommRing R] [CommRing A]
    (f : A →+* R) (x : R) {I P : Ideal R}
    (span : ∀ y : R, ∃ a b c : A, y-(f a+f b*x+f c*x^2)∈I)
    (indep : ∀ {s : R}, s∉P → ∀ {a b c : A},
      s*(f a+f b*x+f c*x^2)∈I → a=0∧b=0∧c=0) :
    ∀ {s y : R}, s∉P → s*y∈I → y∈I := by
  intro s y hs hy
  obtain ⟨a,b,c,h⟩ := span y
  let n := f a+f b*x+f c*x^2
  have hR : y-n∈I := h
  have h₁ : s*y-s*n∈I := by
    simpa only [mul_sub] using I.mul_mem_left s hR
  have hn : s*n∈I := by
    simpa only [sub_sub_cancel] using I.sub_mem hy h₁
  obtain ⟨ha,hb,hc⟩ := indep hs hn
  have hzero : n=0 := by simp [n,ha,hb,hc]
  simpa only [hzero,sub_zero] using hR

/-- The actual cubic witness ideal contracts from the stalk at the
positive-degree prime. -/
theorem closedRing_fiberIdeal_saturated (p : ℕ) [Fact p.Prime]
    {s y : InterpolationClosedRing p}
    (hs : s∉vertexLineIdeal (interpolationCoefficientParameter p))
    (hy : s*y∈interpolationVertexFiberIdeal (interpolationCoefficientParameter p)) :
    y∈interpolationVertexFiberIdeal (interpolationCoefficientParameter p) :=
  saturation_of_cubic_normal_forms
    (R := InterpolationClosedRing p) (A := InterpolationCoefficientRing p)
    (algebraMap (InterpolationCoefficientRing p) (InterpolationClosedRing p))
    (interpolationVertexLargeGenerator (interpolationCoefficientParameter p))
    (closedRing_three_term_spanning p)
    (fun {s'} hs' {a' b' c'} h =>
      closedRing_three_term_annihilated p (s := s') (a := a') (b := b') (c := c') hs' h)
    hs hy

private theorem zero_testExponent_from_pullback {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {p : ℕ} [ExpChar R p] [ExpChar S p] (hweak : WeaklyFRegular p R)
    (f : R →+* S) {I : Ideal R} {d : R}
    (hd : IsUnit (f d)) (contract : ∀ y : R, f y∈I.map f → y∈I)
    (splitOne : ∀ e : ℕ, ∃ ψ : S →+ S, IsFrobeniusInverseLinear p e ψ ∧ ψ 1=1) :
    IsTestExponent p 0 d I := by
  intro e _ z hz
  refine (memTightClosure_iff_mem hweak).mpr (contract z ?_)
  have hF : f d*(f z)^(p^e)∈frobeniusPower p e (I.map f) := by
    rw [← map_frobeniusPower_paper (p := p) f e I, ← map_pow, ← map_mul]
    exact Ideal.mem_map_of_mem f hz
  have h := (Ideal.unit_mul_mem_iff_mem _ hd).mp hF
  obtain ⟨ψ,hψ,h1⟩ := splitOne e
  exact membership_of_splitting hψ h1 (by simpa only [one_mul] using h)

/-- For the single ideal in the counterexample, a coefficient outside the
positive-degree prime works already at exponent zero (equivalently (q_0=1)). -/
theorem fiberIdeal_zero_testExponent_outside_positive (p : ℕ) [Fact p.Prime]
    {d : InterpolationClosedRing p}
    (hd : d∉vertexLineIdeal (interpolationCoefficientParameter p)) :
    IsTestExponent p 0 d (interpolationVertexFiberIdeal (interpolationCoefficientParameter p)) := by
  let t := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let S := InterpolationLineStalk p
  let P := vertexLineIdeal t
  let I := interpolationVertexFiberIdeal t
  let f := algebraMap R S
  apply zero_testExponent_from_pullback (R := R) (S := S)
    (interpolationClosedRing_weaklyFRegular p) f
    (IsLocalization.map_units S (⟨d,hd⟩ : P.primeCompl))
  · intro z hz
    obtain ⟨s,hs,hm⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S I z).mp hz
    exact closedRing_fiberIdeal_saturated p hs hm
  · intro e
    have hq : 0<p^e := Nat.pow_pos (Fact.out : p.Prime).pos
    obtain ⟨ψ,hψ,h⟩ := interpolationClosedRing_exact_traceSections p e 0 hq
    have h1 : ψ 1=1 := by simpa using h 0 hq
    refine ⟨localizeFrobeniusInverseLinear (S := S) (M := P.primeCompl) hψ,
      isFrobeniusInverseLinear_localize (S := S) (M := P.primeCompl) hψ, ?_⟩
    simpa only [map_one, h1] using
      localizeFrobeniusInverseLinear_algebraMap (S := S) (M := P.primeCompl) hψ (1:R)

/-- For every localization whose denominators avoid the positive prime,
the cubic witness ideal is exactly the contraction of its extension. -/
theorem closedRing_fiberIdeal_contract_localization (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] [Algebra (InterpolationClosedRing p) S]
    (M : Submonoid (InterpolationClosedRing p)) [IsLocalization M S]
    (hM : ∀ s∈M, s ∉ vertexLineIdeal (interpolationCoefficientParameter p)) :
    let I := interpolationVertexFiberIdeal (interpolationCoefficientParameter p)
    let f := algebraMap (InterpolationClosedRing p) S
    (I.map f).comap f=I := by
  let I := interpolationVertexFiberIdeal (interpolationCoefficientParameter p)
  let R := InterpolationClosedRing p
  let f := algebraMap R S
  ext x
  constructor
  · intro hx
    have h : f x ∈ I.map f := hx
    obtain ⟨s,hs,hx'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I x).mp h
    exact closedRing_fiberIdeal_saturated p (hM s hs) hx'
  · intro hx
    exact Ideal.mem_map_of_mem f hx

end FRegularity.PaperTests

#print axioms FRegularity.PaperTests.closedRing_fiberIdeal_saturated
#print axioms FRegularity.PaperTests.fiberIdeal_zero_testExponent_outside_positive

