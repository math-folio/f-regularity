module

public import FRegularity.TestIdeals.FRegPaperSplinter
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Splinter conventions and normality

Finite surjections on spectra give the same notion over a domain. In
particular the two explicit local splinters are normal and F-finite.
-/

public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperSplinter
universe u v
variable {R : Type u} [CommRing R]

/-- The finite-domain-extension convention agrees with splitting every
finite algebra whose map on prime spectra is surjective. -/
theorem splinter_iff_finite_surjective [IsDomain R] :
    Splinter.{u,v} R ↔
      ∀ (U : Type v) [CommRing U] [Algebra R U] [Module.Finite R U],
        Function.Surjective (PrimeSpectrum.comap (algebraMap R U)) →
        ∃ f : U →ₗ[R] R, f 1 = 1 := by
  constructor
  · intro h U _ _ _ hs
    obtain ⟨Q,hQ⟩ := hs ⟨⊥,inferInstance⟩
    have he : Q.asIdeal.comap (algebraMap R U) = ⊥ := congrArg PrimeSpectrum.asIdeal hQ
    have hi : Function.Injective (algebraMap R (U ⧸ Q.asIdeal)) := by
      apply (RingHom.injective_iff_ker_eq_bot _).mpr
      change RingHom.ker ((Ideal.Quotient.mk Q.asIdeal).comp (algebraMap R U)) = ⊥
      rw [← RingHom.comap_ker, Ideal.mk_ker, he]
    obtain ⟨f,hf⟩ := h (U ⧸ Q.asIdeal) hi
    refine ⟨f.comp (Ideal.Quotient.mkₐ R Q.asIdeal).toLinearMap, ?_⟩
    change f (Ideal.Quotient.mkₐ R Q.asIdeal 1) = 1
    rw [map_one, hf]
  · intro h U _ _ _ _ hi
    let : FaithfulSMul R U := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
    apply h U
    intro P
    obtain ⟨⟨Q,hQ,hP⟩⟩ := Ideal.nonempty_primesOver (S := U) P.asIdeal
    exact ⟨⟨Q,hQ⟩, PrimeSpectrum.ext hP.over.symm⟩


/-- Over a domain, it suffices for normality that principal ideals
be closed under contraction from finite extensions. -/
theorem normal_of_principal_plus [IsDomain R]
    (h : ∀ r a : R, PaperAffine.InPlus.{u,u} (Ideal.span {r}) a →
      a ∈ (Ideal.span {r} : Ideal R)) : IsIntegrallyClosed R := by
  let K := FractionRing R
  refine (isIntegrallyClosed_iff K).mpr ?_
  intro x hx
  let D := Algebra.adjoin R ({x} : Set K)
  let d : D := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  let : Module.Finite R D := Algebra.finite_adjoin_simple_of_isIntegral hx
  have hi : Function.Injective (algebraMap R D) :=
    fun _ _ e ↦ IsFractionRing.injective R K (congrArg (fun y : D ↦ y.val) e)
  obtain ⟨⟨a,m⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hm : algebraMap R D a = algebraMap R D m.val * d := by
    apply Subtype.ext
    change algebraMap R K a = algebraMap R K m.val * x
    rw [mul_comm]
    exact he.symm
  have ha : algebraMap R D a ∈ (Ideal.span {m.val} : Ideal R).map (algebraMap R D) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton.mpr ⟨d,hm⟩
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (h m.val a
    ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,hi,ha⟩)
  refine ⟨y,(IsLocalization.map_units K m).mul_left_inj.mp ?_⟩
  rw [← map_mul,mul_comm,← hy]
  exact he.symm

/-- No finiteness hypothesis on the Frobenius endomorphism is needed. -/
theorem normal_of_weak [IsDomain R] {p : ℕ} [ExpChar R p] (h : WeaklyFRegular p R) :
    IsIntegrallyClosed R :=
  normal_of_principal_plus fun _ _ hx ↦ h _ _ (PaperAffine.plus_tight p hx)

/-- All ideals in a splinter domain are plus-closed. -/
theorem contract_plus [IsDomain R] (h : Splinter.{u,v} R) {I : Ideal R} {x : R}
    (hx : PaperAffine.InPlus.{u,v} I x) : x ∈ I := by
  obtain ⟨T,_,_,_,_,hi,hx⟩ := hx
  obtain ⟨f,hf⟩ := h T hi
  have e : f (algebraMap R T x) = x := by
    rw [← mul_one (algebraMap R T x), ← Algebra.smul_def, map_smul, hf, smul_eq_mul, mul_one]
  exact e ▸ PaperAffine.apply_mem_of_map hx f

/-- A splinter domain is integrally closed. -/
theorem normal [IsDomain R] (h : Splinter.{u,u} R) : IsIntegrallyClosed R :=
  normal_of_principal_plus fun _ _ ↦ contract_plus h


set_option backward.isDefEq.respectTransparency false in
/-- The closed vertex gives a normal F-finite local splinter which is
weakly, but not strongly, F-regular. -/
theorem closed_normal_failure (p : ℕ) [Fact p.Prime] :
    let R := InterpolationClosedRing p
    IsLocalRing R ∧ IsDomain R ∧ IsNoetherianRing R ∧ IsIntegrallyClosed R ∧
      CharP R p ∧ RingHom.Finite (A := R) (B := R) (frobenius R p) ∧ Splinter.{0,v} R ∧
      WeaklyFRegular p R ∧ ¬ StronglyFRegular p R :=
  let R := InterpolationClosedRing p
  ⟨inferInstance,inferInstance,isNoetherianRing_interpolationVertexRing p,
    normal (closed_splinter p), (expChar_prime_iff R (Fact.out : p.Prime)).mp inferInstance,
    finite_frobenius_interpolationVertexRing p, closed_failure p⟩

/-- In contrast the local ring at the generic point
of the vertex section is not even weakly F-regular. -/
theorem generic_normal_failure (p : ℕ) [Fact p.Prime] :
    let S := GenericStalk p
    ∃ _ : ExpChar S p, IsLocalRing S ∧ IsDomain S ∧ IsNoetherianRing S ∧
      IsIntegrallyClosed S ∧ CharP S p ∧ RingHom.Finite (A := S) (B := S) (frobenius S p) ∧
      Splinter.{0,v} S ∧ ¬ WeaklyFRegular p S := by
  let S := GenericStalk p
  obtain ⟨e,l,d,n,s,b⟩ := generic_failure.{v} p
  obtain ⟨_,_,_,_,s',_⟩ := generic_failure.{0} p
  have hf : RingHom.Finite (A := S) (B := S) (frobenius S p) :=
    finite_frobenius_localization (A := S)
      (vertexPrime (interpolationCoefficientParameter p)).primeCompl
      (finite_frobenius_interpolationVertexRing p)
  exact ⟨e,l,d,n,normal s',(expChar_prime_iff S (Fact.out : p.Prime)).mp e,hf,s,b⟩

end FRegularity.PaperSplinter
