import FRegularity.Localization.FRegPaperQuotient
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-! The exact rank-seven polynomial freeness of the interpolation algebra.
The proof is degree descent followed by distinct exponent tags modulo \(t\) and Krull separation. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open scoped BigOperators
namespace FRegularity.PaperFreeBasis
open scoped BigOperators
noncomputable section
variable {Q B : Type*} [CommRing Q] [CommRing B] [Algebra Q B]
variable (a b c : B)

def basisVals : Fin 7 → B := ![1,a,b,c,a*b,b*c,c*a]

def lowSpan : Submodule Q B := Submodule.span Q (Set.range (basisVals a b c))

theorem basis_mem_lowSpan (e : Fin 7) : basisVals a b c e ∈ lowSpan (Q := Q) a b c :=
  Submodule.subset_span (Set.mem_range_self e)

variable (u v w x y z d₀ d₁ d₂ d₃ : Q)
variable (ha : a^2 = u • c + v • b) (hb : b^2 = w • a + x • c)
  (hc : c^2 = y • b + z • a)
  (hd : a*b*c = d₀ • 1 + d₁ • a + d₂ • b + d₃ • c)

include ha hb hc hd in
theorem powers_mem_lowSpan (i j k : ℕ) : a^i*b^j*c^k ∈ lowSpan (Q := Q) a b c := by
  let H := lowSpan (Q := Q) a b c
  have H1 : (1 : B) ∈ H := basis_mem_lowSpan a b c 0
  have Ha : a ∈ H := basis_mem_lowSpan a b c 1
  have Hb : b ∈ H := basis_mem_lowSpan a b c 2
  have Hc : c ∈ H := basis_mem_lowSpan a b c 3
  have Hab : a*b ∈ H := basis_mem_lowSpan a b c 4
  have Hbc : b*c ∈ H := basis_mem_lowSpan a b c 5
  have Hac : a*c ∈ H := by rw [mul_comm]; exact basis_mem_lowSpan a b c 6
  have Habc : a*b*c ∈ H := by
    rw [hd]
    exact H.add_mem (H.add_mem (H.add_mem (H.smul_mem _ H1) (H.smul_mem _ Ha))
      (H.smul_mem _ Hb)) (H.smul_mem _ Hc)
  have aux (n : ℕ) : ∀ i j k : ℕ, i+j+k=n → a^i*b^j*c^k ∈ H := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j k hn
      by_cases hi : 2 ≤ i
      · have i' : i = (i-2)+2 := by omega
        have eq : a^i*b^j*c^k = u • (a^(i-2)*b^j*c^(k+1)) +
            v • (a^(i-2)*b^(j+1)*c^k) := by
          conv_lhs => rw [i',pow_add,ha]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl))
      by_cases hj : 2 ≤ j
      · have j' : j = (j-2)+2 := by omega
        have eq : a^i*b^j*c^k = w • (a^(i+1)*b^(j-2)*c^k) +
            x • (a^i*b^(j-2)*c^(k+1)) := by
          conv_lhs => rw [j',pow_add,hb]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl))
      by_cases hk : 2 ≤ k
      · have k' : k = (k-2)+2 := by omega
        have eq : a^i*b^j*c^k = y • (a^i*b^(j+1)*c^(k-2)) +
            z • (a^(i+1)*b^j*c^(k-2)) := by
          conv_lhs => rw [k',pow_add,hc]
          simp only [Algebra.smul_def,pow_succ]
          ring
        rw [eq]
        exact H.add_mem (H.smul_mem _ (ih _ (by omega) _ _ _ rfl))
          (H.smul_mem _ (ih _ (by omega) _ _ _ rfl))
      have hi' : i=0 ∨ i=1 := by omega
      have hj' : j=0 ∨ j=1 := by omega
      have hk' : k=0 ∨ k=1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;>
        simp only [pow_zero,pow_one,one_mul,mul_one]
      exacts [H1,Hc,Hb,Hbc,Ha,Hac,Hab,Habc]
  exact aux _ i j k rfl

#print axioms powers_mem_lowSpan
end
end FRegularity.PaperFreeBasis

namespace FRegularity.PaperFreeBasis
open MvPolynomial Ideal
noncomputable section
variable {A : Type*} [CommRing A] [IsLocalRing A]
variable (t : A)
local notation "S" => InterpolationPolynomialRing A
local notation "a" => fiberSmallPolynomial (K := A) 0
local notation "b" => fiberSmallPolynomial (K := A) 1
local notation "c" => fiberSmallPolynomial (K := A) 2
local notation "X₀" => fiberLargePolynomial t 0
local notation "Y₀" => fiberLargePolynomial t 1
local notation "Z₀" => fiberLargePolynomial t 2

theorem quadratic_a :
    Y₀*c + C t*Z₀*b = C (1+t^3)*a^2 := by
  simp only [fiberLargePolynomial,fiberSmallPolynomial,interpolationDelta,Fin.prod_univ_three,
    show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl,map_add,map_pow,map_one]
  ring

theorem quadratic_b :
    Z₀*a + C t*X₀*c = C (1+t^3)*b^2 := by
  simp only [fiberLargePolynomial,fiberSmallPolynomial,interpolationDelta,Fin.prod_univ_three,
    show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl,map_add,map_pow,map_one]
  ring

theorem quadratic_c :
    X₀*b + C t*Y₀*a = C (1+t^3)*c^2 := by
  simp only [fiberLargePolynomial,fiberSmallPolynomial,interpolationDelta,Fin.prod_univ_three,
    show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl,map_add,map_pow,map_one]
  ring

theorem cubic :
    X₀*Y₀*Z₀ + C t*(X₀^2*a+Y₀^2*b+Z₀^2*c) = C ((1+t^3)^2)*(a*b*c) := by
  simp only [fiberLargePolynomial,fiberSmallPolynomial,interpolationDelta,Fin.prod_univ_three,
    show (0 : Fin 3)+1 = 1 from rfl, show (1 : Fin 3)+1 = 2 from rfl,
    show (2 : Fin 3)+1 = 0 from rfl,map_add,map_pow,map_one]
  ring

theorem eta_isUnit (hm : t ∈ IsLocalRing.maximalIdeal A) : IsUnit (1+t^3) := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro h
  have ht3 : t^3 ∈ IsLocalRing.maximalIdeal A := Ideal.pow_mem_of_mem _ hm 3 (by decide)
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    convert Ideal.sub_mem _ h ht3 using 1
    ring
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)


variable [IsDomain A] [IsNoetherianRing A]
local notation "B" => interpolationAlgebra t
local notation "Qₚ" => MvPolynomial (Fin 3) A
local notation "a₀" => fiberSmallGenerator t 0
local notation "b₀" => fiberSmallGenerator t 1
local notation "c₀" => fiberSmallGenerator t 2

/-- The polynomial coefficient ring acts through the three large generators. -/
scoped instance qAction (t : A) : Algebra (MvPolynomial (Fin 3) A) (interpolationAlgebra t) :=
  (MvPolynomial.aeval (fiberLargeGenerator t)).toRingHom.toAlgebra

theorem qAlgebraMap (f : Qₚ) : algebraMap Qₚ B f = MvPolynomial.aeval (fiberLargeGenerator t) f := rfl

local instance qTower : IsScalarTower A Qₚ B :=
  IsScalarTower.of_algebraMap_eq fun d ↦ by
    change algebraMap A B d = MvPolynomial.aeval (fiberLargeGenerator t) (MvPolynomial.C d)
    simp

theorem qsmul_const (d : A) (v : B) :
    (MvPolynomial.C d : Qₚ) • v = algebraMap A B d * v := by
  rw [Algebra.smul_def]
  change MvPolynomial.aeval (fiberLargeGenerator t) (MvPolynomial.C d) * v =
    algebraMap A B d * v
  simp

theorem qsmul_large (i : Fin 3) (v : B) :
    (MvPolynomial.X i : Qₚ) • v = fiberLargeGenerator t i * v := by
  rw [Algebra.smul_def]
  change MvPolynomial.aeval (fiberLargeGenerator t) (MvPolynomial.X i) * v =
    fiberLargeGenerator t i * v
  simp

theorem quadratic_A :
    fiberLargeGenerator t 1*c₀ + algebraMap A B t*(fiberLargeGenerator t 2*b₀) =
      algebraMap A B (1+t^3)*a₀^2 := by
  apply Subtype.ext
  change Y₀*c + C t*(Z₀*b) = C (1+t^3)*a^2
  rw [← mul_assoc]
  exact quadratic_a t

theorem quadratic_B :
    fiberLargeGenerator t 2*a₀ + algebraMap A B t*(fiberLargeGenerator t 0*c₀) =
      algebraMap A B (1+t^3)*b₀^2 := by
  apply Subtype.ext
  change Z₀*a + C t*(X₀*c) = C (1+t^3)*b^2
  rw [← mul_assoc]
  exact quadratic_b t

theorem quadratic_C :
    fiberLargeGenerator t 0*b₀ + algebraMap A B t*(fiberLargeGenerator t 1*a₀) =
      algebraMap A B (1+t^3)*c₀^2 := by
  apply Subtype.ext
  change X₀*b + C t*(Y₀*a) = C (1+t^3)*c^2
  rw [← mul_assoc]
  exact quadratic_c t

theorem quadA_normal (z : A) (hz : z*(1+t^3)=1) :
    a₀^2 = ((MvPolynomial.C z)*(MvPolynomial.X 1) : Qₚ) • c₀ +
      ((MvPolynomial.C z)*(MvPolynomial.C t)*(MvPolynomial.X 2) : Qₚ) • b₀ := by
  have he : a₀^2 = algebraMap A B z *
      (fiberLargeGenerator t 1*c₀+algebraMap A B t*(fiberLargeGenerator t 2*b₀)) := by
    rw [quadratic_A,← mul_assoc,← map_mul,hz,map_one,one_mul]
  rw [he]
  simp only [Algebra.smul_def,qAlgebraMap,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
  ring

theorem quadB_normal (z : A) (hz : z*(1+t^3)=1) :
    b₀^2 = ((MvPolynomial.C z)*(MvPolynomial.X 2) : Qₚ) • a₀ +
      ((MvPolynomial.C z)*(MvPolynomial.C t)*(MvPolynomial.X 0) : Qₚ) • c₀ := by
  have he : b₀^2 = algebraMap A B z *
      (fiberLargeGenerator t 2*a₀+algebraMap A B t*(fiberLargeGenerator t 0*c₀)) := by
    rw [quadratic_B,← mul_assoc,← map_mul,hz,map_one,one_mul]
  rw [he]
  simp only [Algebra.smul_def,qAlgebraMap,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
  ring

theorem quadC_normal (z : A) (hz : z*(1+t^3)=1) :
    c₀^2 = ((MvPolynomial.C z)*(MvPolynomial.X 0) : Qₚ) • b₀ +
      ((MvPolynomial.C z)*(MvPolynomial.C t)*(MvPolynomial.X 1) : Qₚ) • a₀ := by
  have he : c₀^2 = algebraMap A B z *
      (fiberLargeGenerator t 0*b₀+algebraMap A B t*(fiberLargeGenerator t 1*a₀)) := by
    rw [quadratic_C,← mul_assoc,← map_mul,hz,map_one,one_mul]
  rw [he]
  simp only [Algebra.smul_def,qAlgebraMap,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
  ring

theorem cubic_normal (z : A) (hz : z*(1+t^3)=1) :
    a₀*b₀*c₀ = ((MvPolynomial.C (z^2))*(MvPolynomial.X 0)*(MvPolynomial.X 1)*(MvPolynomial.X 2) : Qₚ) • 1
      + ((MvPolynomial.C (z^2))*(MvPolynomial.C t)*(MvPolynomial.X 0)^2 : Qₚ) • a₀
      + ((MvPolynomial.C (z^2))*(MvPolynomial.C t)*(MvPolynomial.X 1)^2 : Qₚ) • b₀
      + ((MvPolynomial.C (z^2))*(MvPolynomial.C t)*(MvPolynomial.X 2)^2 : Qₚ) • c₀ := by
  have hz2 : z^2*(1+t^3)^2 = 1 := by rw [← mul_pow,hz,one_pow]
  have hh := FRegularity.PaperAudit.fiber_cubic t
  have h0 : a₀*b₀*c₀ =
    algebraMap A B (z^2) *
      (fiberLargeGenerator t 0*fiberLargeGenerator t 1*fiberLargeGenerator t 2
       + algebraMap A B t *
        (fiberLargeGenerator t 0^2*a₀+fiberLargeGenerator t 1^2*b₀+fiberLargeGenerator t 2^2*c₀)) := by
    rw [hh,← mul_assoc,← map_mul,hz2,map_one,one_mul]
  rw [h0]
  simp only [Algebra.smul_def,qAlgebraMap,map_mul,map_pow,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
  ring

set_option maxHeartbeats 900000 in
theorem actual_powers_mem_span (hm : t ∈ IsLocalRing.maximalIdeal A) (i j k : ℕ) :
    a₀^i*b₀^j*c₀^k ∈ lowSpan (Q := Qₚ) a₀ b₀ c₀ := by
  obtain ⟨z,hz⟩ := eta_isUnit t hm
  let v : A := ↑z⁻¹
  have hv : v*(1+t^3) = 1 := by
    change (↑z⁻¹ : A)*(1+t^3)=1
    rw [← hz, Units.inv_mul]
  exact powers_mem_lowSpan a₀ b₀ c₀ _ _ _ _ _ _ _ _ _ _
    (quadA_normal t v hv) (quadB_normal t v hv) (quadC_normal t v hv)
    (cubic_normal t v hv) i j k

set_option maxHeartbeats 900000 in
theorem actual_lowSpan_eq_top (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    lowSpan (Q := Qₚ) a₀ b₀ c₀ = ⊤ := by
  let D : Subalgebra Qₚ B := (MvPolynomial.aeval (fiberSmallGenerator t)).range
  have hD : (D.restrictScalars A) = ⊤ := by
    apply top_unique
    rw [← FRegularity.PaperAudit.six_gen_local ht hm]
    apply Algebra.adjoin_le
    rintro g (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
    · change fiberLargeGenerator t i ∈ D
      simpa [qAlgebraMap] using D.algebraMap_mem (MvPolynomial.X i)
  apply top_unique
  intro g hgTop
  clear hgTop
  obtain ⟨f,rfl⟩ : g ∈ D := by
    change g ∈ D.restrictScalars A
    rw [hD]
    trivial
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction f using MvPolynomial.induction_on' with
  | monomial d k₀ =>
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      ← Algebra.smul_def]
    exact (lowSpan (Q := Qₚ) a₀ b₀ c₀).smul_mem _ (actual_powers_mem_span t hm _ _ _)
  | add g₁ g₂ ha hb => rw [map_add]; exact (lowSpan (Q := Qₚ) a₀ b₀ c₀).add_mem ha hb

#print axioms actual_lowSpan_eq_top
end
end FRegularity.PaperFreeBasis


namespace FRegularity.PaperFreeBasis
def offsets (e : Fin 7) : Fin 3 → ℕ :=
  ![![0,0,0], ![2,1,1], ![1,2,1], ![1,1,2], ![3,3,2], ![2,3,3], ![3,2,3]] e

def powersExp (u : Fin 3 → ℕ) : Fin 3 → ℕ :=
  ![u 0 + 3*u 1, u 1 + 3*u 2, 3*u 0 + u 2]

def exp (e : Fin 7) (u : Fin 3 → ℕ) : Fin 3 → ℕ :=
  fun i ↦ offsets e i + powersExp u i

def weight (v : Fin 3 → ℕ) : ℕ := (4*(v 0) + 2*(v 1) + v 2) % 7

theorem weight_exp (e : Fin 7) (u : Fin 3 → ℕ) : weight (exp e u) = weight (offsets e) := by
  change (4*(offsets e 0+(u 0+3*u 1))+2*(offsets e 1+(u 1+3*u 2))+
    (offsets e 2+(3*u 0+u 2)))%7 = (4*offsets e 0+2*offsets e 1+offsets e 2)%7
  omega

theorem weight_offsets_injective : Function.Injective (fun e : Fin 7 ↦ weight (offsets e)) := by
  decide

theorem exponent_injective : Function.Injective (fun eu : Fin 7 × (Fin 3 → ℕ) ↦ exp eu.1 eu.2) := by
  rintro ⟨e,u⟩ ⟨f,v⟩ h
  have he : e = f := weight_offsets_injective (by simpa only [weight_exp] using congrArg weight h)
  subst f
  have h0 := congrFun h (0 : Fin 3)
  have h1 := congrFun h (1 : Fin 3)
  have h2 := congrFun h (2 : Fin 3)
  change offsets e 0 + (u 0+3*u 1) = offsets e 0 + (v 0+3*v 1) at h0
  change offsets e 1 + (u 1+3*u 2) = offsets e 1 + (v 1+3*v 2) at h1
  change offsets e 2 + (3*u 0+u 2) = offsets e 2 + (3*v 0+v 2) at h2
  congr 1
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with h | h | h
  all_goals rw [h]; omega

#print axioms exponent_injective

open MvPolynomial Ideal
noncomputable section

def fs (v : Fin 3 → ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm v

@[simp] theorem fs_apply (v : Fin 3 → ℕ) (i : Fin 3) : fs v i = v i := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply v) i

def exponents (e : Fin 7) (u : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ := fs (exp e u)

theorem exponentFinsupp_injective :
    Function.Injective (fun eu : Fin 7 × (Fin 3 →₀ ℕ) ↦ exponents eu.1 eu.2) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ hh
  have w := congrArg Finsupp.equivFunOnFinite hh
  change Finsupp.equivFunOnFinite (fs (exp i u)) =
    Finsupp.equivFunOnFinite (fs (exp j v)) at w
  have h' : (i,(⇑u)) = (j,(⇑v)) := exponent_injective (by simpa [fs] using w)
  have hi : i = j := congrArg Prod.fst h'
  subst j
  have hf := congrArg Prod.snd h'
  exact congrArg (fun g : Fin 3 →₀ ℕ ↦ (i,g)) (Finsupp.ext (fun d ↦ congrFun hf d))

def bigExp (i : Fin 3) : Fin 3 → ℕ := ![![1,0,3], ![3,1,0], ![0,3,1]] i

def basisPoly {K : Type*} [CommRing K] (i : Fin 7) : InterpolationPolynomialRing K :=
  ![1,fiberSmallPolynomial 0,fiberSmallPolynomial 1,fiberSmallPolynomial 2,
    fiberSmallPolynomial 0*fiberSmallPolynomial 1,
    fiberSmallPolynomial 1*fiberSmallPolynomial 2,
    fiberSmallPolynomial 2*fiberSmallPolynomial 0] i

theorem monomial_one_pow {K : Type*} [CommRing K] (d : Fin 3 →₀ ℕ) (n : ℕ) :
    (MvPolynomial.monomial d (1 : K))^n = MvPolynomial.monomial (n • d) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, MvPolynomial.monomial_mul_monomial, one_mul, succ_nsmul]


private theorem small0_monomial {K : Type*} [CommRing K] :
    (fiberSmallPolynomial 0 : InterpolationPolynomialRing K) =
      MvPolynomial.monomial (fs (offsets 1)) 1 := by
  simp only [fiberSmallPolynomial, interpolationDelta, Fin.prod_univ_three,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  apply congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d (1 : K))
  ext d
  fin_cases d <;> simp [offsets, Finsupp.single_apply]

private theorem small1_monomial {K : Type*} [CommRing K] :
    (fiberSmallPolynomial 1 : InterpolationPolynomialRing K) =
      MvPolynomial.monomial (fs (offsets 2)) 1 := by
  simp only [fiberSmallPolynomial, interpolationDelta, Fin.prod_univ_three,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  apply congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d (1 : K))
  ext d
  fin_cases d <;> simp [offsets, Finsupp.single_apply]

private theorem small2_monomial {K : Type*} [CommRing K] :
    (fiberSmallPolynomial 2 : InterpolationPolynomialRing K) =
      MvPolynomial.monomial (fs (offsets 3)) 1 := by
  simp only [fiberSmallPolynomial, interpolationDelta, Fin.prod_univ_three,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  apply congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d (1 : K))
  ext d
  fin_cases d <;> simp [offsets, Finsupp.single_apply]

theorem basisPoly_monomial {K : Type*} [CommRing K] (i : Fin 7) :
    (basisPoly i : InterpolationPolynomialRing K) = MvPolynomial.monomial (fs (offsets i)) 1 := by
  fin_cases i
  · change 1 = MvPolynomial.monomial (fs (offsets 0)) 1
    have hz : fs (offsets 0) = 0 := by ext d; fin_cases d <;> simp [offsets]
    rw [hz]
    rfl
  · exact small0_monomial
  · exact small1_monomial
  · exact small2_monomial
  · change fiberSmallPolynomial 0 * fiberSmallPolynomial 1 = MvPolynomial.monomial (fs (offsets 4)) 1
    rw [small0_monomial, small1_monomial,MvPolynomial.monomial_mul_monomial,one_mul]
    apply congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d (1 : K))
    ext d
    fin_cases d <;> simp [offsets]
  · change fiberSmallPolynomial 1 * fiberSmallPolynomial 2 = MvPolynomial.monomial (fs (offsets 5)) 1
    rw [small1_monomial, small2_monomial,MvPolynomial.monomial_mul_monomial,one_mul]
    apply congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d (1 : K))
    ext d
    fin_cases d <;> simp [offsets]
  · change fiberSmallPolynomial 2 * fiberSmallPolynomial 0 = MvPolynomial.monomial (fs (offsets 6)) 1
    rw [small2_monomial, small0_monomial,MvPolynomial.monomial_mul_monomial,one_mul]
    apply congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d (1 : K))
    ext d
    fin_cases d <;> simp [offsets]

set_option maxHeartbeats 1000000 in
theorem bigMod_monomial {A : Type*} [CommRing A] (t : A) (i : Fin 3) :
    MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t})) (fiberLargePolynomial t i) =
      MvPolynomial.monomial (fs (bigExp i)) 1 := by
  have hz : Ideal.Quotient.mk (Ideal.span {t}) t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
  simp only [fiberLargePolynomial, map_sub, map_mul, map_add, map_pow,
    MvPolynomial.map_X, MvPolynomial.map_C, hz, zero_pow (by decide : (2 : ℕ) ≠ 0),
    map_zero, zero_mul, sub_zero, add_zero]
  rw [MvPolynomial.X, MvPolynomial.X, monomial_one_pow,
    MvPolynomial.monomial_mul_monomial, one_mul]
  apply congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d (1 : A ⧸ Ideal.span {t}))
  ext d
  fin_cases i <;> fin_cases d <;> simp [bigExp,Finsupp.single_apply]

#print axioms exponentFinsupp_injective
#print axioms basisPoly_monomial
#print axioms bigMod_monomial
theorem finite_product_monomials {K : Type*} [CommRing K] (e : Fin 7)
    (d : Fin 3 →₀ ℕ) (k : K) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ MvPolynomial.monomial (fs (bigExp i)) (1 : K))
      (MvPolynomial.monomial d k) * MvPolynomial.monomial (fs (offsets e)) 1 =
        MvPolynomial.monomial (exponents e d) k := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp only [MvPolynomial.algebraMap_eq, monomial_one_pow, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  apply congrArg (fun h : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial h k)
  ext j
  fin_cases j <;> simp [exponents, exp, powersExp, bigExp] <;> omega

theorem residue_eval_tagged {K : Type*} [CommRing K] (e : Fin 7)
    (q : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ MvPolynomial.monomial (fs (bigExp i)) (1 : K)) q *
        MvPolynomial.monomial (fs (offsets e)) 1 =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain (exponents e) q.coeff) := by
  induction q using MvPolynomial.induction_on' with
  | monomial d k =>
    rw [finite_product_monomials]
    change MvPolynomial.monomial (exponents e d) k =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain (exponents e) (Finsupp.single d k))
    rw [Finsupp.mapDomain_single]
    rfl
  | add u v hu hv =>
    rw [map_add, add_mul, hu, hv, AddMonoidAlgebra.coeff_add, Finsupp.mapDomain_add]
    rfl

#print axioms residue_eval_tagged
end
end FRegularity.PaperFreeBasis

open scoped BigOperators
namespace FRegularity.PaperFreeBasis
open Ideal MvPolynomial
noncomputable section
variable {A σ ι V : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [AddCommGroup V] [Module A V]
variable (t : A) (hm : t ∈ IsLocalRing.maximalIdeal A)

theorem polynomial_div_t {q : MvPolynomial σ A}
    (h : MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t})) q = 0) :
    ∃ r : MvPolynomial σ A, q = t • r := by
  have hmem : q ∈ Ideal.map MvPolynomial.C (Ideal.span {t}) := by
    apply MvPolynomial.mem_map_C_iff.mpr
    intro u
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [MvPolynomial.coeff_map] using congrArg (fun b : MvPolynomial σ (A ⧸ Ideal.span {t}) ↦ b.coeff u) h
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp
    (show q ∈ Ideal.span {MvPolynomial.C t} from by
      simpa only [Ideal.map_span,Set.image_singleton] using hmem)
  exact ⟨r,hr.trans (MvPolynomial.C_mul')⟩

include hm in
theorem tupleMap_injective_of_mod_t (L : (ι → MvPolynomial σ A) →ₗ[A] V)
    (hreg : ∀ y : V, t • y = 0 → y = 0)
    (hmod : ∀ q : ι → MvPolynomial σ A, L q = 0 →
      ∀ i, MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {t})) (q i) = 0) :
    Function.Injective L := by
  classical
  apply (injective_iff_map_eq_zero L).mpr
  intro q hq
  let T : Ideal A := Ideal.span {t}
  have htop : T ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))
  have hpow : ∀ n : ℕ, ∀ (q : ι → MvPolynomial σ A), L q = 0 →
      ∀ i d, (q i).coeff d ∈ T^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro q hq
      choose r hr using fun i ↦ polynomial_div_t t (hmod q hq i)
      have hqr : q = t • r := funext hr
      have hk : L r = 0 := hreg _ (by rw [← map_smul, ← hqr, hq])
      intro i d
      have hh := ih r hk i d
      rw [hr i, MvPolynomial.coeff_smul, smul_eq_mul, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton t)) hh
  funext i
  ext d
  have hx : (q i).coeff d ∈ ⨅ n : ℕ, T^n := Ideal.mem_iInf.mpr fun n ↦ hpow n q hq i d
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing T htop] at hx
  simpa using hx

#print axioms tupleMap_injective_of_mod_t
end
end FRegularity.PaperFreeBasis

namespace FRegularity.PaperFreeBasis
section TaggedSum
variable {K D E : Type*} [CommRing K]
variable (label : Fin 7 × D → E) (hlabel : Function.Injective label)

noncomputable def taggedSum : (Fin 7 → D →₀ K) →ₗ[K] (E →₀ K) :=
  ∑ i, (Finsupp.lmapDomain K K (fun x ↦ label (i,x))).comp (LinearMap.proj i)

include hlabel in
theorem taggedSum_apply_label (q : Fin 7 → D →₀ K) (e : Fin 7) (d : D) :
    taggedSum label q (label (e,d)) = q e d := by
  classical
  simp only [taggedSum, LinearMap.sum_apply, Finset.sum_apply', LinearMap.comp_apply,
    LinearMap.proj_apply, Finsupp.lmapDomain_apply]
  rw [Finset.sum_eq_single e]
  · exact Finsupp.mapDomain_apply_of_injective
      (fun u v h ↦ congrArg Prod.snd (hlabel h)) (q e) d
  · intro i hi hie
    rw [Finsupp.mapDomain_apply]
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro u hu
    have hne : label (i,u) ≠ label (e,d) := fun he ↦ hie (congrArg Prod.fst (hlabel he))
    simp [Finsupp.single_apply,hne]
  · simp

include hlabel in
theorem taggedSum_injective : Function.Injective (taggedSum (K := K) label) := by
  intro q r h
  funext e
  ext d
  exact (taggedSum_apply_label label hlabel q e d).symm.trans
    ((congrArg (fun v ↦ v (label (e,d))) h).trans (taggedSum_apply_label label hlabel r e d))

#print axioms taggedSum_injective
end TaggedSum
end FRegularity.PaperFreeBasis


namespace FRegularity.PaperFreeBasis
open MvPolynomial Ideal
open scoped BigOperators
noncomputable section
variable {A : Type*} [CommRing A] [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
variable (t : A)
local notation "B" => interpolationAlgebra t
local notation "Qₚ" => MvPolynomial (Fin 3) A
local notation "Kₚ" => A ⧸ (Ideal.span (Set.singleton t))
local notation "a₀" => fiberSmallGenerator t 0
local notation "b₀" => fiberSmallGenerator t 1
local notation "c₀" => fiberSmallGenerator t 2

theorem val_basisVals_eq_basisPoly (e : Fin 7) :
    ((basisVals a₀ b₀ c₀ e : B) : MvPolynomial (Fin 3) A) = basisPoly e := by
  fin_cases e <;> rfl

local instance qTowerAssembly : IsScalarTower A Qₚ B :=
  IsScalarTower.of_algebraMap_eq fun d ↦ by
    change algebraMap A B d = MvPolynomial.aeval (fiberLargeGenerator t) (MvPolynomial.C d)
    simp

abbrev reductionCoeffs : A →+* Kₚ := Ideal.Quotient.mk (Ideal.span (Set.singleton t))

def reduction : B →+* MvPolynomial (Fin 3) Kₚ :=
  (MvPolynomial.map (reductionCoeffs t)).comp (interpolationAlgebra t).val.toRingHom

theorem reduction_basisVals (e : Fin 7) :
    reduction t (basisVals a₀ b₀ c₀ e) = MvPolynomial.monomial (fs (offsets e)) 1 := by
  change MvPolynomial.map (reductionCoeffs t)
    (↑(basisVals a₀ b₀ c₀ e : B) : MvPolynomial (Fin 3) A) = _
  rw [val_basisVals_eq_basisPoly, basisPoly_monomial, MvPolynomial.map_monomial, map_one]

theorem reduction_qMap (f : Qₚ) :
    reduction t (algebraMap Qₚ B f) =
      MvPolynomial.aeval (fun i : Fin 3 ↦ MvPolynomial.monomial (fs (bigExp i)) (1 : Kₚ))
        (MvPolynomial.map (reductionCoeffs t) f) := by
  change MvPolynomial.map (reductionCoeffs t) ((interpolationAlgebra t).val (algebraMap Qₚ B f)) = _
  rw [qAlgebraMap, MvPolynomial.comp_aeval_apply, MvPolynomial.map_aeval]
  have hC : (MvPolynomial.map (σ := Fin 3) (reductionCoeffs t)).comp
      (algebraMap A (MvPolynomial (Fin 3) A)) =
        (MvPolynomial.C (σ := Fin 3)).comp (reductionCoeffs t) := by
    ext a
    simp [MvPolynomial.algebraMap_eq]
  rw [hC]
  change MvPolynomial.eval₂ ((MvPolynomial.C (σ := Fin 3)).comp (reductionCoeffs t))
      (fun i ↦ MvPolynomial.map (reductionCoeffs t) (fiberLargePolynomial t i)) f = _
  have hbig (i : Fin 3) :
      MvPolynomial.map (reductionCoeffs t) (fiberLargePolynomial t i) =
        MvPolynomial.monomial (fs (bigExp i)) (1 : Kₚ) := bigMod_monomial t i
  rw [funext hbig]
  exact (MvPolynomial.eval₂_map (reductionCoeffs t) _ MvPolynomial.C f).symm

set_option maxHeartbeats 1200000 in
theorem actual_basisVals_linearIndependent (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent Qₚ (basisVals a₀ b₀ c₀) := by
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  let L := Fintype.linearCombination Qₚ (basisVals a₀ b₀ c₀)
  show Function.Injective (L.restrictScalars A)
  apply tupleMap_injective_of_mod_t t hm
  · intro x hx
    rw [Algebra.smul_def] at hx
    refine (mul_eq_zero.mp hx).resolve_left ?_
    intro h
    apply ht
    apply MvPolynomial.C_injective (σ := Fin 3)
    simpa [MvPolynomial.algebraMap_eq] using congrArg Subtype.val h
  · intro f hf
    change ∑ e, f e • basisVals a₀ b₀ c₀ e = 0 at hf
    have h0 := congrArg (reduction t) hf
    rw [map_sum,map_zero] at h0
    simp only [Algebra.smul_def,map_mul,reduction_qMap,reduction_basisVals,residue_eval_tagged] at h0
    let label (eu : Fin 7 × (Fin 3 →₀ ℕ)) := exponents eu.1 eu.2
    let g (e : Fin 7) := (MvPolynomial.map (reductionCoeffs t) (f e)).coeff
    have hCoeff := congrArg (fun v : MvPolynomial (Fin 3) Kₚ ↦ v.coeff) h0
    simp only [AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_zero] at hCoeff
    have h' : taggedSum label g = 0 := by
      simpa only [taggedSum,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
        Finsupp.lmapDomain_apply] using hCoeff
    have hg : g = 0 := taggedSum_injective label exponentFinsupp_injective
      (h'.trans (map_zero _).symm)
    intro i
    change MvPolynomial.map (reductionCoeffs t) (f i) = 0
    apply AddMonoidAlgebra.coeff_injective
    simpa only [g,Pi.zero_apply,AddMonoidAlgebra.coeff_zero] using congrFun hg i

/-- The exact seven-element basis of the paper over the polynomial ring in the three large generators. -/
def interpolationPaperBasis (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A) :
    Module.Basis (Fin 7) Qₚ B :=
  Module.Basis.mk (actual_basisVals_linearIndependent t ht hm) (by
    change (⊤ : Submodule Qₚ B) ≤ lowSpan a₀ b₀ c₀
    simp [actual_lowSpan_eq_top t ht hm])

theorem interpolationPaperBasis_apply (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (i : Fin 7) : interpolationPaperBasis t ht hm i = basisVals a₀ b₀ c₀ i := by
  rw [interpolationPaperBasis,Module.Basis.mk_apply]

#print axioms interpolationPaperBasis
#print axioms interpolationPaperBasis_apply
end
end FRegularity.PaperFreeBasis