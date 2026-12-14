import FRegularity.Interpolation.FInterpolationIntersectionBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MonoidAlgebra.Module

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Pointwise

namespace FRegularity.PaperMonic
open MvPolynomial
noncomputable section
universe u
variable {A : Type u} [CommRing A]
local notation "S" => InterpolationPolynomialRing A
local notation "E" => Fin 3 →₀ ℕ

def rowBound (d : Fin 3) (a b : ℕ) (f : S) : Prop :=
  ∀ e ∈ f.support, e d = a ∧ e (d+1) ≤ b

private theorem next_ne : ∀ d : Fin 3, d+1 ≠ d := by decide
private theorem last_ne : ∀ d : Fin 3, d+1+1 ≠ d := by decide
private theorem last_ne_next : ∀ d : Fin 3, d+1+1 ≠ d+1 := by decide

theorem rowBound_monomial (d : Fin 3) (e : E) (r : A) :
    rowBound d (e d) (e (d+1)) (MvPolynomial.monomial e r) := by
  classical
  intro e' he
  have h : e' = e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  subst e'
  exact ⟨rfl,le_rfl⟩

theorem rowBound_C (d : Fin 3) (r : A) :
    rowBound d 0 0 (MvPolynomial.C r) := rowBound_monomial d 0 r

theorem rowBound_Xpow (d i : Fin 3) (m : ℕ) :
    rowBound d ((Finsupp.single i m : E) d) ((Finsupp.single i m : E) (d+1))
      ((MvPolynomial.X i : S)^m) := by
  rw [MvPolynomial.X_pow_eq_monomial]
  exact rowBound_monomial d _ _

theorem rowBound_mono {d : Fin 3} {a b c : ℕ} {f : S} (hf : rowBound d a b f) (hbc : b≤c) :
    rowBound d a c f := fun e he ↦ ⟨(hf e he).1,(hf e he).2.trans hbc⟩

theorem rowBound_mul {d : Fin 3} {a b a' b' : ℕ} {f g : S}
    (hf : rowBound d a b f) (hg : rowBound d a' b' g) :
    rowBound d (a+a') (b+b') (f*g) := by
  classical
  intro e he
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g he) with ⟨u,hu,v,hv,rfl⟩
  exact ⟨congrArg₂ (·+·) (hf u hu).1 (hg v hv).1, Nat.add_le_add (hf u hu).2 (hg v hv).2⟩

theorem rowBound_sub {d : Fin 3} {a b : ℕ} {f g : S}
    (hf : rowBound d a b f) (hg : rowBound d a b g) :
    rowBound d a b (f-g) := by
  classical
  intro e he
  rw [sub_eq_add_neg] at he
  have hv := Finset.mem_union.mp (MvPolynomial.support_add he)
  rcases hv with h | h
  · exact hf e h
  · apply hg e
    simpa using h

theorem rowBound_diff (t : A) (d : Fin 3) :
    rowBound d 0 3 (interpolationDifference t (MvPolynomial.X : Fin 3 → S) d) := by
  rw [interpolationDifference]
  apply rowBound_sub
  · simpa [Finsupp.single_eq_of_ne (next_ne d).symm] using
      (rowBound_Xpow (A := A) d (d+1) 3)
  · apply rowBound_mono _ (Nat.zero_le 3)
    have hh : rowBound d 0 0 (MvPolynomial.C t * (MvPolynomial.X (d+1+1) : S)^3) := by
      simpa [Finsupp.single_eq_of_ne (last_ne d).symm,
        Finsupp.single_eq_of_ne (last_ne_next d).symm] using
        rowBound_mul (rowBound_C d t) (rowBound_Xpow (A := A) d (d+1+1) 3)
    exact hh

theorem rowBound_pow {d : Fin 3} {a b : ℕ} {f : S} (h : rowBound d a b f) (m : ℕ) :
    rowBound d (a*m) (b*m) (f^m) := by
  induction m with
  | zero => simpa using rowBound_C (A := A) d 1
  | succ k hk =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact rowBound_mul hk h

theorem deform_monomial_formula (t : A) (d : Fin 3) (e : E) (r : A) :
    interpolationDeform t d (MvPolynomial.monomial e r) =
      r • ((MvPolynomial.X d)^e d * (MvPolynomial.X (d+1))^(e (d+1)%3) *
        (interpolationDifference t MvPolynomial.X d)^(e (d+1)/3) *
        (MvPolynomial.X (d+1+1))^e (d+1+1)) := by
  unfold interpolationDeform
  change Finsupp.linearCombination A _ (Finsupp.single e r) = _
  exact Finsupp.linearCombination_single A r e

theorem deform_monomial_rowBound (t : A) (d : Fin 3) (e : E) (r : A) :
    rowBound d (e d) (e (d+1)) (interpolationDeform t d (MvPolynomial.monomial e r)) := by
  rw [deform_monomial_formula,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  have h0 : rowBound d (e d) 0 ((MvPolynomial.X d : S)^e d) := by
    simpa [Finsupp.single_eq_of_ne (next_ne d)] using rowBound_Xpow (A := A) d d (e d)
  have h1 : rowBound d 0 (e (d+1)%3) ((MvPolynomial.X (d+1) : S)^(e (d+1)%3)) := by
    simpa [Finsupp.single_eq_of_ne (next_ne d).symm] using rowBound_Xpow (A := A) d (d+1) (e (d+1)%3)
  have h2 := rowBound_pow (rowBound_diff t d) (e (d+1)/3)
  have h3 : rowBound d 0 0 ((MvPolynomial.X (d+1+1) : S)^e (d+1+1)) := by
    simpa [Finsupp.single_eq_of_ne (last_ne d).symm,
      Finsupp.single_eq_of_ne (last_ne_next d).symm] using rowBound_Xpow (A := A) d (d+1+1) (e (d+1+1))
  simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mod_add_div] using
    rowBound_mul (rowBound_C d r) (rowBound_mul (rowBound_mul (rowBound_mul h0 h1) h2) h3)

def goodExponents (d : Fin 3) (n : ℕ) : Set E :=
    {e | e d + e (d+1)/3 < n}

theorem mem_goodExponents_iff (d : Fin 3) (n : ℕ) (e : E) :
    e ∈ goodExponents d n ↔ e d < n ∧ e (d+1) < 3*(n-e d) := by
  change e d + e (d+1)/3 < n ↔ _
  omega

def goodSupport (d : Fin 3) (n : ℕ) : Submodule A S :=
    AddMonoidAlgebra.supported A A (goodExponents d n)

theorem goodSupport_span (d : Fin 3) (n : ℕ) :
    goodSupport (A := A) d n =
      Submodule.span A ((fun e : E ↦ monomial e (1:A)) '' goodExponents d n) :=
  AddMonoidAlgebra.supported_eq_span_single A (goodExponents d n)

theorem deform_maps_goodSupport (t : A) (d : Fin 3) (n : ℕ) {f : S}
    (hf : f ∈ goodSupport d n) : interpolationDeform t d f ∈ goodSupport d n := by
  classical
  have h : goodSupport (A := A) d n ≤ (goodSupport d n).comap (interpolationDeform t d) := by
    nth_rw 1 [goodSupport_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    change interpolationDeform t d (MvPolynomial.monomial e 1) ∈ AddMonoidAlgebra.supported A A _
    apply AddMonoidAlgebra.mem_supported.mpr
    intro i hi
    have hbound := deform_monomial_rowBound t d e 1 i hi
    change i d + i (d+1)/3 < n
    change e d + e (d+1)/3 < n at he
    rw [hbound.1]
    have hdiv : i (d+1)/3 ≤ e (d+1)/3 := Nat.div_le_div_right hbound.2
    omega
  exact h hf

local notation "J[" t "," d "," n "]" => interpolationIdeal t (MvPolynomial.X : Fin 3 → S) d ^ n

def goodQuotientMap (t : A) (d : Fin 3) (n : ℕ) :
    goodSupport (A := A) d n →ₗ[A] S ⧸ J[t,d,n] :=
  (Ideal.Quotient.mkₐ A (J[t,d,n])).toLinearMap.comp (goodSupport d n).subtype

theorem goodQuotientMap_injective (t : A) (d : Fin 3) (n : ℕ) :
    Function.Injective (goodQuotientMap t d n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hJ : (x:S) ∈ J[t,d,n] := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hs := deform_maps_goodSupport (-t) d n x.property
  have hw := AddMonoidAlgebra.mem_supported.mp hs
  have hz : interpolationDeform (-t) d (x:S) = 0 := by
    ext e
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases he : e ∈ goodExponents d n
    · exact (interpolationIdeal_mem_iff_adapted t d n x).mp hJ e he
    · have hn : e ∉ (interpolationDeform (-t) d (x:S)).support := fun hh => he (hw hh)
      exact MvPolynomial.notMem_support_iff.mp hn
  apply Subtype.ext
  have hh := interpolationDeform_neg_comp (-t) d (x:S)
  rw [neg_neg, hz, map_zero] at hh
  exact hh.symm

theorem goodQuotientMap_surjective (t : A) (d : Fin 3) (n : ℕ) :
    Function.Surjective (goodQuotientMap t d n) := by
  classical
  intro y
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
  let F := interpolationDeform (-t) d f
  let w : S := AddMonoidAlgebra.ofCoeff (F.coeff.filter (fun e ↦ e ∈ goodExponents d n))
  have hcoeff (e : E) : w.coeff e = if e ∈ goodExponents d n then F.coeff e else 0 :=
    Finsupp.filter_apply _ _ _
  have hw : w ∈ goodSupport d n := by
    apply AddMonoidAlgebra.mem_supported.mpr
    intro e he
    by_contra hn
    have hc : w.coeff e = 0 := by rw [hcoeff,ite_eq_right hn]
    exact (MvPolynomial.mem_support_iff.mp he) hc
  let g := interpolationDeform t d w
  have hdiff : g-f ∈ J[t,d,n] := by
    apply (interpolationIdeal_mem_iff_adapted t d n _).mpr
    intro e he
    change (interpolationDeform (-t) d (interpolationDeform t d w - f)).coeff e = 0
    have he' : e ∈ goodExponents d n := he
    rw [map_sub,interpolationDeform_neg_comp,MvPolynomial.coeff_sub,hcoeff,ite_eq_left he']
    exact sub_self _
  refine ⟨⟨g,deform_maps_goodSupport t d n hw⟩,?_⟩
  exact Ideal.Quotient.eq.mpr hdiff

def goodQuotientEquiv (t : A) (d : Fin 3) (n : ℕ) :
    goodSupport (A := A) d n ≃ₗ[A] S ⧸ J[t,d,n] :=
  LinearEquiv.ofBijective _ ⟨goodQuotientMap_injective t d n,goodQuotientMap_surjective t d n⟩

/-- The literal ordinary (not adapted) monomial basis of each cyclic
  ideal power quotient over the coefficient ring. -/
def quotientMonicBasis (t : A) (d : Fin 3) (n : ℕ) :
    Module.Basis (goodExponents d n) A (S ⧸ J[t,d,n]) where
  repr := (goodQuotientEquiv t d n).symm.trans (AddMonoidAlgebra.supportedEquivFinsupp _)

theorem quotientMonicBasis_apply (t : A) (d : Fin 3) (n : ℕ) (e : goodExponents d n) :
    quotientMonicBasis t d n e =
      Ideal.Quotient.mk (J[t,d,n]) (MvPolynomial.monomial e.val 1) := by
  classical
  rw [← (quotientMonicBasis t d n).repr_symm_single_one]
  let V : goodSupport (A := A) d n ≃ₗ[A] (goodExponents d n →₀ A) :=
    AddMonoidAlgebra.supportedEquivFinsupp _
  change Ideal.Quotient.mk _ (↑(V.symm (Finsupp.single e 1)) : S) = _
  apply congrArg (Ideal.Quotient.mk _)
  apply AddMonoidAlgebra.coeff_injective
  change ((Finsupp.supportedEquivFinsupp (R := A) (goodExponents d n)).symm
    (Finsupp.single e 1)).val = Finsupp.single e.val 1
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _

#print axioms goodQuotientEquiv
#print axioms quotientMonicBasis_apply

#print axioms deform_monomial_rowBound
end
end FRegularity.PaperMonic
