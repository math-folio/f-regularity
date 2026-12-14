module
public import FRegularity.Localization.FRegPaperCubicIso
public import FRegularity.Localization.FRegPaperClosure
public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperQuotientIso

section TopGap

variable {K E : Type*} [Field K] [CommRing E] [Algebra K E]

/-- The square ideal in a cubic quotient is exactly the span of its
single top term, not merely a principal ideal with an unspecified length. -/
theorem cubic_square_ideal_membership (x : E) (hx : x^3 = 0)
    (hsp : ∀ z : E, ∃ a b c : K, z = algebraMap K E a +
      algebraMap K E b*x + algebraMap K E c*x^2) (z : E) :
    z ∈ (Ideal.span {x^2} : Ideal E) ↔ ∃ a : K, z = algebraMap K E a*x^2 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨?_,?_⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨a,b,c,h⟩ := hsp w
    refine ⟨a,?_⟩
    rw [h]
    linear_combination (algebraMap K E b + algebraMap K E c*x) * hx
  · rintro ⟨a,rfl⟩
    exact ⟨algebraMap K E a, mul_comm _ _⟩

theorem cubic_square_ideal_unique_scalar (x : E) (hx : x^3 = 0) (hn : x^2 ≠ 0)
    (hsp : ∀ z : E, ∃ a b c : K, z = algebraMap K E a +
      algebraMap K E b*x + algebraMap K E c*x^2) (z : E)
    (hz : z ∈ (Ideal.span {x^2} : Ideal E)) :
    ∃! a : K, z = algebraMap K E a*x^2 := by
  obtain ⟨a,ha⟩ := (cubic_square_ideal_membership x hx hsp z).mp hz
  refine ⟨a,ha,?_⟩
  intro b hb
  apply sub_eq_zero.mp
  apply cubic_scalar_faithful_of_field hn
  rw [map_sub, sub_mul, ← ha, ← hb, sub_self]

omit [Algebra K E] in
/-- The full quotient defect of tight closure is one-dimensional whenever
the exact closure equality and nonzero top class are known. -/
theorem cubic_tight_defect_unique_scalar {p : ℕ} [IsDomain E] [ExpChar E p] (I : Ideal E) (x : E)
    (hex : tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x^2})
    [Algebra K (E ⧸ I)]
    (hc : (Ideal.Quotient.mk I x)^3 = 0)
    (hn : (Ideal.Quotient.mk I x)^2 ≠ 0)
    (hsp : ∀ z : E ⧸ I, ∃ a b c : K, z = algebraMap K _ a +
      algebraMap K _ b*Ideal.Quotient.mk I x + algebraMap K _ c*(Ideal.Quotient.mk I x)^2)
    (z : E ⧸ I) (hz : z ∈ (tightClosureIdealPaper (p := p) I).map (Ideal.Quotient.mk I)) :
    ∃! a : K, z = algebraMap K _ a*(Ideal.Quotient.mk I x)^2 := by
  rw [hex, Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_span,Set.image_singleton,
    map_pow] at hz
  exact cubic_square_ideal_unique_scalar (Ideal.Quotient.mk I x) hc hn hsp z hz

omit [Algebra K E] in
theorem cubic_tight_defect_all_scalars {p : ℕ} [IsDomain E] [ExpChar E p]
    (I : Ideal E) (x : E)
    (hex : tightClosureIdealPaper (p := p) I = I ⊔ Ideal.span {x^2})
    [Algebra K (E ⧸ I)] (a : K) :
    algebraMap K (E ⧸ I) a * (Ideal.Quotient.mk I x)^2 ∈
      (tightClosureIdealPaper (p := p) I).map (Ideal.Quotient.mk I) := by
  rw [hex, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
    Set.image_singleton, map_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

end TopGap

#print axioms cubic_square_ideal_membership
#print axioms cubic_square_ideal_unique_scalar
#print axioms cubic_tight_defect_unique_scalar
#print axioms cubic_tight_defect_all_scalars
end FRegularity.PaperQuotientIso
