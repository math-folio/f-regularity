module

public import FRegularity.GenericFiber.FRegPaperGenericHeight
public import FRegularity.GenericFiber.FRegPaperGenericLocalizations
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Four-dimensional affine family and closed vertex

Here the height-three section specializes to the origin, giving the
fourth strict inclusion. The upper bound uses only finite generation
and the explicit subalgebra of the four-variable polynomial ring.
Inverting the parameter preserves dimension four globally, whereas the
principal open of the local counterexample has dimension three.
-/
public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperSplinter
open WeakLocus

variable (k : Type) [Field k]
local notation "A" => Polynomial k
local notation "t" => (Polynomial.X : A)
local notation "C" => (interpolationAlgebra t)


/-- A four-dimensional upper bound for the unlocalized affine algebra.
No algebraic closure or perfection assumption is needed. -/
theorem affine_upper (p : ℕ) [Fact p.Prime] [CharP k p] :
    ringKrullDim C ≤ 4 := by
  let : Algebra.FiniteType k C :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (globalFiniteType k p)
  obtain ⟨d,f,hf,u⟩ := exists_integral_inj_algHom_of_fg k C
  let e := MvPolynomial.optionEquivRight k (Fin 3)
  let g : C →ₐ[k] MvPolynomial (Fin 3) A := (interpolationAlgebra t).val.restrictScalars k
  have hg : Function.Injective g := Subtype.val_injective
  have hn := trdeg_le_of_injective ((e.symm.toAlgHom.comp g).comp f)
    ((e.symm.injective.comp hg).comp hf)
  have hd : d ≤ 4 := by
    simpa [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] using hn
  let := f.toRingHom.toAlgebra
  let : Algebra.IsIntegral (MvPolynomial (Fin d) k) C := ⟨u⟩
  calc
    ringKrullDim C ≤ ringKrullDim (MvPolynomial (Fin d) k) :=
      Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin d) k) C))
        (fun P Q h ↦ Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin d) k)
          (I := P.asIdeal) (J := Q.asIdeal) h)
    _ = d := by simp [ringKrullDim_eq_zero_of_field]
    _ ≤ 4 := by exact_mod_cast hd

theorem origin_height (p : ℕ) [Fact p.Prime] [CharP k p] :
    (origin k).asIdeal.height = 4 := by
  refine le_antisymm ?_ ?_
  · apply WithBot.coe_le_coe.mp
    simpa using (origin k).asIdeal.height_le_ringKrullDim_of_isPrime.trans (affine_upper k p)
  · have h := Ideal.height_add_one_le_of_lt_of_isPrime
      (show (line t).asIdeal < (origin k).asIdeal from specialized k)
    rw [line_height Polynomial.X_ne_zero] at h
    norm_num at h
    exact h

theorem affine_dimension (p : ℕ) [Fact p.Prime] [CharP k p] :
    ringKrullDim C = 4 := by
  refine le_antisymm (affine_upper k p) ?_
  simpa [origin_height k p] using
    (origin k).asIdeal.height_le_ringKrullDim_of_isPrime

local notation "D" => Localization.AtPrime (zeroIdeal k)
local notation "ι" => (algebraMap A D)

/-- Iterated localization at the parameter and the closed vertex does
not change the local ring at the origin. -/
theorem closed_vertex_dimension (p : ℕ) [Fact p.Prime] [CharP k p] :
    ringKrullDim (InterpolationVertexRing (ι t)) = 4 := by
  let e := vertexEquiv (zeroIdeal k).primeCompl t (inject k)
  let P := (interpolationVertex (ι t)).comap (interpolationBaseChange ι t)
  have h := origin_height k p
  rw [origin_eq k] at h
  have hh : P.height = 4 := h
  refine (ringKrullDim_eq_of_ringEquiv e).symm.trans ?_
  refine (IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)).trans ?_
  rw [hh]
  norm_num

/-- The closed ring in the main theorem, for each prime p. -/
theorem closed_dimension (p : ℕ) [Fact p.Prime] :
    ringKrullDim (InterpolationClosedRing p) = 4 :=
  closed_vertex_dimension (ZMod p) p


section Open
variable {B : Type} [CommRing B]

/-- Contraction gives a strict map on chains for any localization. -/
theorem localized_dimension_le (M : Submonoid B) (S : Type) [CommRing S]
    [Algebra B S] [IsLocalization M S] : ringKrullDim S ≤ ringKrullDim B := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B S))
  intro P Q h
  refine lt_of_le_not_ge (Ideal.comap_mono h.le) fun u ↦ h.not_ge ?_
  exact (IsLocalization.map_under M S Q.asIdeal).ge.trans
    ((Ideal.map_mono u).trans (IsLocalization.map_under M S P.asIdeal).le)

/-- A surviving prime gives a lower bound on the dimension of the
principal open, without an equidimensionality theorem. -/
theorem survivor_height (Q : Ideal B) [Q.IsPrime] {s : B} (h : s ∉ Q)
    (S : Type) [CommRing S] [Algebra B S] [IsLocalization.Away s S] :
    (Q.height : WithBot ENat) ≤ ringKrullDim S := by
  have hd : Disjoint ((Submonoid.powers s) : Set B) (Q : Set B) :=
    Set.disjoint_left.mpr fun _ ha hx ↦ (show _ ∈ Q.primeCompl from
      (Submonoid.powers_le.mpr (show s ∈ Q.primeCompl from h)) ha) hx
  have : (Q.map (algebraMap B S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) S Q inferInstance hd
  rw [← IsLocalization.height_map_of_disjoint (S := S) (Submonoid.powers s) Q hd]
  exact Ideal.height_le_ringKrullDim_of_isPrime

/-- The principal open in §11 still has dimension four: the point over
t = 1 remains in the open, and is distinct from the generic vertex. -/
theorem affine_open_dimension (p : ℕ) [Fact p.Prime] [CharP k p]
    (S : Type) [CommRing S] [Algebra C S]
    [IsLocalization.Away (algebraMap A C t) S] :
    ringKrullDim S = 4 := by
  let s := algebraMap A C t
  let f := (Polynomial.evalRingHom (1 : k)).comp (coeff t)
  have fs : f s = 1 := by
    rw [show f s = Polynomial.evalRingHom (1 : k) (coeff t s) from rfl, coeff_base]
    simp
  have hQ : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have hlt : (line t).asIdeal < RingHom.ker f := by
    refine lt_of_le_not_ge ?_ fun u ↦ ?_
    · intro x hx
      exact RingHom.mem_ker.mpr (by
        rw [show f x = Polynomial.evalRingHom (1 : k) (coeff t x) from rfl,
          RingHom.mem_ker.mp hx,map_zero])
    · have hw : s - 1 ∈ RingHom.ker f := RingHom.mem_ker.mpr (by rw [map_sub,fs,map_one,sub_self])
      have e : coeff t (s-1) = 0 := RingHom.mem_ker.mp (u hw)
      rw [map_sub,coeff_base,map_one] at e
      have := congrArg (Polynomial.evalRingHom (0 : k)) e
      simp at this
  have h4 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [line_height Polynomial.X_ne_zero] at h4
  norm_num at h4
  let h := survivor_height (RingHom.ker f)
    (show s ∉ RingHom.ker f from fun e ↦ one_ne_zero (fs.symm.trans (RingHom.mem_ker.mp e))) S
  refine le_antisymm ((localized_dimension_le (Submonoid.powers s) S).trans (affine_upper k p)) ?_
  exact le_trans (by simpa using WithBot.coe_le_coe.mpr h4) h

/-- The principal open *in the local counterexample*, in contrast,
has dimension three. -/
theorem local_open_dimension (p : ℕ) [Fact p.Prime] :
    ringKrullDim (InterpolationParameterLocalization p) = 3 := by
  let a := interpolationCoefficientParameter p
  let R := InterpolationClosedRing p
  let E := InterpolationParameterLocalization p
  have ht := interpolationCoefficientParameter_ne_zero p
  obtain ⟨alg,M,hm,_,_⟩ := away_localization p
  have hu : IsUnit (interpolationGenericParameter p) :=
    isUnit_iff_ne_zero.mpr (interpolationGenericParameter_ne_zero p)
  let : Algebra.FiniteType (InterpolationCoefficientFractionField p)
      (interpolationAlgebra (interpolationGenericParameter p)) := TightPlus.affine p hu
  refine le_antisymm ((localized_dimension_le M E).trans (dimension_bound _)) ?_
  have hv : interpolationVertexParameter a ∉ vertexPrime a := by
    intro e
    have he : algebraMap _ (interpolationAlgebra a) a ∈
        (vertexPrime a).comap (algebraMap (interpolationAlgebra a) R) := e
    rw [vertexPrime_under] at he
    exact parameter_out ht he
  have hd := survivor_height (B := R) (vertexPrime a) hv E
  rw [vertexPrime_height ht] at hd
  simpa using hd

end Open

end FRegularity.PaperSplinter
