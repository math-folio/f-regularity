module

public import FRegularity.Foundations.FRegularWeak

public section

set_option autoImplicit false
set_option warningAsError true

namespace FRegularity
universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {p : ℕ} [ExpChar R p] [ExpChar S p]

theorem map_frobeniusPower_paper (f : R →+* S) (e : ℕ) (I : Ideal R) :
    (frobeniusPower p e I).map f = frobeniusPower p e (I.map f) := by
  simp only [frobeniusPower, Ideal.map_map]
  congr 1
  ext x
  simp only [RingHom.comp_apply, iterateFrobenius_def, map_pow]

/-- Tight-closure membership persists under injections; no assertion of equality of closures. -/
theorem map_memTightClosure_paper (f : R →+* S) (hf : Function.Injective f)
    {I : Ideal R} {x : R} (hx : memTightClosure p I x) :
    memTightClosure p (I.map f) (f x) := by
  obtain ⟨c, hc, N, hN⟩ := hx
  refine ⟨f c, fun h => hc (hf (h.trans f.map_zero.symm)), N, fun e he => ?_⟩
  rw [← map_frobeniusPower_paper f]
  simpa only [map_mul, map_pow] using Ideal.mem_map_of_mem f (hN e he)

#print axioms map_memTightClosure_paper

end FRegularity
