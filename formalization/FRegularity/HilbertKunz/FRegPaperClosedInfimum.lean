module

public import FRegularity.HilbertKunz.FRegPaperLengthOne
public import FRegularity.HilbertKunz.FRegPaperClosedHilbertKunz
public import FRegularity.Localization.FRegPaperAffineLeast
public import FRegularity.Localization.FRegPaperSection
public import Mathlib.RingTheory.Ideal.IsPrimary

/-!
# The Hilbert--Kunz infimum and its nonattainment at the original vertex

Source: [§9, cor:signature](../../../english/sec-tests.tex#L158).
For q₀ = p^f take s = s_{q₀}+1, U = I+(t^(s+1)), V = U+(t^s X²).
Both are primary for the maximal ideal and U is strictly contained in V.
Their normalized ratios are positive and tend to zero. No attainment
theorem or general formula for an infimum of Hilbert--Kunz gaps is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 160000

noncomputable section
namespace FRegularity.PaperFree

open Filter IsLocalRing PaperPrecision
open scoped Topology

/-- The ratios admitted here have *both* endpoints primary for the
maximal ideal, and the denominator is literally the length of V/U. -/
theorem hkRatios_primary (p : ℕ) {A : Type*} [CommRing A] [IsLocalRing A] [ExpChar A p] :
    hkRatios p A = {d | ∃ U V : Ideal A,
      U.IsPrimary ∧ U.radical = maximalIdeal A ∧
      V.IsPrimary ∧ V.radical = maximalIdeal A ∧ U < V ∧
      d = (hkMultiplicity p U - hkMultiplicity p V) / (relativeLength U V).toNat} := by
  ext d
  constructor
  · rintro ⟨U,V,hU,hV,hUV,rfl⟩
    exact ⟨U,V,Ideal.isPrimary_of_isMaximal_radical (by rw [hU]; infer_instance), hU,
      Ideal.isPrimary_of_isMaximal_radical (by rw [hV]; infer_instance), hV, hUV, rfl⟩
  · rintro ⟨U,V,_,hU,_,hV,hUV,rfl⟩
    exact ⟨U,V,hU,hV,hUV,rfl⟩

/-- The full signature statement, including the actual convergence
certificates and denominator finiteness. -/
def SignatureStatement (p : ℕ) (A : Type*) [CommRing A] [ExpChar A p] [IsLocalRing A] : Prop :=
    (∀ e : ℕ, 0 < e → splittingNumber p e A = p^e) ∧
    (∀ U V : Ideal A, U.radical = maximalIdeal A → V.radical = maximalIdeal A → U < V →
      Tendsto (hkSequence ℝ p U) atTop (𝓝 (hkMultiplicity p U)) ∧
      Tendsto (hkSequence ℝ p V) atTop (𝓝 (hkMultiplicity p V)) ∧
      (relativeLength U V ≠ ⊤ ∧ 0 < (relativeLength U V).toNat) ∧
      0 < (hkMultiplicity p U - hkMultiplicity p V) / (relativeLength U V).toNat) ∧
    sInf (hkRatios p A) = signatureFour p A ∧
    signatureFour p A = 0 ∧ signatureFour p A ∉ hkRatios p A

/-- An explicit witness sequence, a literal infimum, and the
length-one assertion within the same ring. -/
structure SignatureData (A : Type*) [CommRing A] [IsLocalRing A] (p : ℕ) [ExpChar A p]
    (I : Ideal A) (t w : A) (a : ℕ → ℕ) : Prop where
  pairs : ExplicitPairs p I t w a
  tends : Tendsto (fun f => hkRatio p (gapLower I t (a f + 1))
    (gapUpper I t w (a f + 1))) atTop (𝓝 0)
  glb : IsGLB (hkRatios p A) 0
  signature : SignatureStatement p A
  length_one : IsGLB (lengthOneRatios p A) 0 ∧ sInf (lengthOneRatios p A) = 0 ∧
    0 ∉ lengthOneRatios p A

theorem signatureData_of_inputs {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] {p : ℕ} [Fact p.Prime] [ExpChar A p]
    {I : Ideal A} {t w δ : A} {a : ℕ → ℕ}
    (hR : PrimeResidue A) (hdim : ringKrullDim A = 4)
    (hr : maximalIdeal A ≤ (I ⊔ Ideal.span {t}).radical)
    (hsep : ∀ n : ℕ, t^n*w ∉ I ⊔ Ideal.span {t} ^ (n+1))
    (hd : δ ≠ 0)
    (ha : ∀ f : ℕ, t^(a f) * δ * w^(p^f) ∈ frobeniusPower p f I)
    (hS : ∀ e : ℕ, 0 < e → splittingNumber p e A = p^e)
    (hSig : Tendsto (fun e => (splittingNumber p e A : ℝ) / ((p : ℝ)^e)^4)
      atTop (𝓝 0)) (H : HKData A p) :
    SignatureData A p I t w a := by
  have hs : signatureFour p A = 0 := hSig.limUnder_eq
  have h := explicit_pairs hR hdim hr hsep hd ha H.limit
  have hpos : ∀ U V : Ideal A, U.radical = maximalIdeal A → V.radical = maximalIdeal A →
      U < V → 0 < hkRatio p U V :=
    fun U V hU _ hUV => H.relativeGap U V hU.ge hUV
  obtain ⟨hl, hg, hi, hn⟩ := h.infimum hpos
  refine ⟨h, hl, hg, ?_, length_one_infimum (h.length_one hR H.limit) hpos⟩
  exact ⟨hS, fun U V hU hV hUV => ⟨H.limit U hU.ge, H.limit V hV.ge,
    (H.finitePair U V hU.ge hUV).1, H.relativeGap U V hU.ge hUV⟩, hi.trans hs.symm, hs,
    fun he => hn (hs ▸ he)⟩

variable (p : ℕ) [Fact p.Prime]
local notation "t₀" => interpolationCoefficientParameter p
local notation "R" => InterpolationClosedRing p
local notation "I" => interpolationVertexFiberIdeal t₀
local notation "t" => interpolationVertexParameter t₀
local notation "δ" => interpolationVertexWitness t₀
local notation "w" => (interpolationVertexLargeGenerator t₀ ^ 2)

/-- Concrete verification: the sequence uses the actual least
denominator from §8, and HKData is a proved property of this R. -/
theorem closedVertex_signature_data : SignatureData R p I t w (affineLeast p) :=
  @signatureData_of_inputs R inferInstance inferInstance
    (isNoetherianRing_interpolationVertexRing p) inferInstance p inferInstance inferInstance
    I t w δ (affineLeast p)
    (closedVertex_prime_residue p) (PaperSplinter.closed_dimension p)
    (closed_parameter_radical p) (closed_separation_exact p)
    (interpolationVertexWitness_ne_zero t₀) (fun f => (affineLeast_vertex p f).1)
    (fun e => closedVertex_splittingNumber p e) (closedVertex_real_signature p)
    (closedVertex_hk_data p)

/-- All assertions of §9, cor:signature, for the actual R. -/
theorem closedVertex_signature_corollary : SignatureStatement p R :=
  (closedVertex_signature_data p).signature

/-- The one-dimensional relative modules in the printed proof are
also attainable with both endpoints proper. -/
theorem closedVertex_length_one_infimum :
    IsGLB (lengthOneRatios p R) 0 ∧ sInf (lengthOneRatios p R) = 0 ∧
      0 ∉ lengthOneRatios p R :=
  (closedVertex_signature_data p).length_one

end FRegularity.PaperFree
