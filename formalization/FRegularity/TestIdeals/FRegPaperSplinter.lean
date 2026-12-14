module
public import FRegularity.Affine.FRegPaperAffine
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Finiteness.Cardinality
/-!
# Splittings of finite domain extensions

A single finite system of linear equations has a solution over a Noetherian
local ring if it has a solution modulo every power of a parameter.  No
compatibility of the chosen quotient-valued solutions is needed.
-/
public section
set_option autoImplicit false
set_option warningAsError true
namespace FRegularity.PaperSplinter

universe u v w
variable {R : Type u} [CommRing R]

section Adic
variable [IsNoetherianRing R] [IsLocalRing R]

/-- Krull intersection in the cokernel, for one fixed linear system. -/
theorem linear_solution {V : Type v} [AddCommGroup V] [Module R V]
    {ι : Type w} [Finite ι] (A : V →ₗ[R] (ι → R)) (b : ι → R)
    {t : R} (ht : t ∈ IsLocalRing.maximalIdeal R)
    (h : ∀ n : ℕ, 0 < n → ∃ v : V, ∀ i, b i - A v i ∈ (Ideal.span {t} : Ideal R)^n) :
    ∃ v : V, A v = b := by
  classical
  let K : Ideal R := Ideal.span {t}
  have hK : K ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
  let q := A.range.mkQ
  have hq : q b ∈ (⨅ n : ℕ, K^n • ⊤ : Submodule R ((ι → R) ⧸ A.range)) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨v,hv⟩ := h (n+1) (Nat.succ_pos _)
      have div (i : ι) : ∃ z : R, b i - A v i = t^(n+1)*z := by
        have := hv i
        rw [Ideal.span_singleton_pow] at this
        exact Ideal.mem_span_singleton.mp this
      choose z hz using div
      have he : b - A v = t^(n+1) • z := funext hz
      have hzero : q (A v) = 0 := (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨v,rfl⟩
      have heq : q b = t^(n+1) • q z := by
        rw [← map_smul, ← he, map_sub, hzero, sub_zero]
      rw [heq]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span
        (Set.mem_singleton t)) _) Submodule.mem_top
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing K hK] at hq
  exact (Submodule.Quotient.mk_eq_zero A.range).mp ((Submodule.mem_bot R).mp hq)

/-- Lift a whole family of possibly unrelated adic retractions through one
fixed finite presentation.  The extra equation fixes the value at x. -/
theorem adic_form {U : Type v} [AddCommGroup U] [Module R U] [Module.Finite R U]
    {t : R} (ht : t ∈ IsLocalRing.maximalIdeal R) (x : U)
    (h : ∀ n : ℕ, 0 < n → ∃ f : U →ₗ[R] (R ⧸ (Ideal.span {t} : Ideal R)^n), f x = 1) :
    ∃ f : U →ₗ[R] R, f x = 1 := by
  classical
  obtain ⟨m,π,hπ⟩ := Module.Finite.exists_fin' R U
  obtain ⟨u,hu⟩ := hπ x
  obtain ⟨r,z,hz⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian π.ker)
  let y : Option (Fin r) → Fin m → R := fun i ↦ i.elim u z
  let b : Option (Fin r) → R := fun i ↦ i.elim 1 (fun _ ↦ 0)
  let A : ((Fin m → R) →ₗ[R] R) →ₗ[R] (Option (Fin r) → R) :=
    { toFun := fun f i ↦ f (y i), map_add' := by intros; rfl,
      map_smul' := by intros; rfl }
  have hy (i : Fin r) : π (z i) = 0 := LinearMap.mem_ker.mp
    (hz ▸ Submodule.subset_span (Set.mem_range_self i))
  have hs (n : ℕ) (hn : 0 < n) :
      ∃ v : (Fin m → R) →ₗ[R] R, ∀ i, b i - A v i ∈ (Ideal.span {t} : Ideal R)^n := by
    let I := (Ideal.span {t} : Ideal R)^n
    obtain ⟨f,hf⟩ := h n hn
    obtain ⟨v,hv⟩ := Module.projective_lifting_property (Algebra.linearMap R (R ⧸ I))
      (f.comp π) (show Function.Surjective (Ideal.Quotient.mk I) from Ideal.Quotient.mk_surjective)
    have he (a : Fin m → R) : Ideal.Quotient.mk I (v a) = f (π a) := LinearMap.congr_fun hv a
    refine ⟨v, fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change Ideal.Quotient.mk I (b i - v (y i)) = 0
    rw [map_sub, he, sub_eq_zero]
    cases i with
    | none => exact (map_one _).trans ((congrArg f hu).trans hf).symm
    | some i => exact (map_zero _).trans ((congrArg f (hy i)).trans (map_zero f)).symm
  obtain ⟨v,hv⟩ := linear_solution A b ht hs
  have hk : π.ker ≤ v.ker := by
    rw [← hz]
    exact Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun hv (some i)))
  let e := π.quotKerEquivOfSurjective hπ
  refine ⟨(π.ker.liftQ v hk).comp e.symm.toLinearMap, ?_⟩
  have he : e.symm x = Submodule.Quotient.mk u := e.symm_apply_eq.mpr
    (hu.symm.trans (π.quotKerEquivOfSurjective_apply_mk hπ u).symm)
  change (π.ker.liftQ v hk) (e.symm x) = 1
  rw [he]
  exact congrFun hv none

end Adic

/-- The finite-domain-extension convention used in the paper.
For an R-linear form, the identity f(1)=1 is equivalent to being a retraction. -/
@[expose] def Splinter (R : Type u) [CommRing R] : Prop :=
  ∀ (U : Type v) [CommRing U] [IsDomain U] [Algebra R U] [Module.Finite R U],
    Function.Injective (algebraMap R U) → ∃ f : U →ₗ[R] R, f 1 = 1

section Frobenius

variable {p : ℕ} [ExpChar R p]

omit [ExpChar R p] in
/-- Compose an ordinary form with a Frobenius-inverse-linear operator after
taking powers in the source extension. This stays linear over the base. -/
theorem compose_form {U : Type v} [CommRing U] [Algebra R U] [ExpChar U p]
    {V : Type w} [AddCommGroup V] [Module R V] {e : ℕ} {φ : R →+ V}
    (hφ : IsFrobeniusInverseLinear p e φ) (f : U →ₗ[R] R) :
    ∃ g : U →ₗ[R] V, g 1 = φ (f 1) := by
  let g : U →ₗ[R] V :=
    { toFun := fun u ↦ φ (f (u ^ (p ^ e)))
      map_add' := fun x y ↦ by rw [add_pow_expChar_pow, map_add, map_add]
      map_smul' := fun r u ↦ by
        rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul]
        exact hφ _ _ }
  exact ⟨g,by change φ (f ((1 : U) ^ (p ^ e))) = φ (f 1); rw [one_pow]⟩

/-- The two approximation inputs for the weak-regularity proof already
suffice to split all finite domain extensions of the fixed base ring. -/
theorem splinter_of_approximations [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    {t δ : R} (ht : t ∈ IsLocalRing.maximalIdeal R)
    (power : ∀ d : R, d ≠ 0 → ∃ ℓ : ℕ, 0 < ℓ ∧ ∃ e : ℕ, ∃ ψ : R →+ R,
      IsFrobeniusInverseLinear p e ψ ∧ ψ d = δ ^ ℓ)
    (approx : ∀ ℓ n : ℕ, 0 < ℓ → 0 < n → ∃ e : ℕ,
      ∃ φ : R →+ (R ⧸ (Ideal.span {t} : Ideal R)^n),
        IsFrobeniusInverseLinear p e φ ∧ φ (δ^ℓ) = 1) :
    Splinter.{u,v} R := by
  intro U _ _ _ _ hi
  let : ExpChar U p := expChar_of_injective_algebraMap hi p
  obtain ⟨f,hf⟩ := PaperAffine.finite_form hi
  obtain ⟨ℓ,hℓ,e,ψ,hψ,he⟩ := power _ hf
  obtain ⟨g,hg⟩ := compose_form hψ f
  refine adic_form ht (1 : U) (fun n hn ↦ ?_)
  obtain ⟨a,φ,hφ,ha⟩ := approx ℓ n hℓ hn
  obtain ⟨b,hb⟩ := compose_form hφ g
  exact ⟨b,hb.trans ((congrArg φ (hg.trans he)).trans ha)⟩

end Frobenius

set_option backward.isDefEq.respectTransparency false in
/-- Unconditional splitting at the actual closed vertex, in every prime
characteristic.  The extension does not have to be separable. -/
theorem closed_splinter (p : ℕ) [Fact p.Prime] :
    Splinter.{0,v} (InterpolationClosedRing p) := by
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  let t := interpolationCoefficientParameter p
  have ht := interpolationVertexParameter_mem_maximalIdeal
    (interpolationCoefficientParameter_mem_maximalIdeal p)
  have hd := interpolationVertexWitness_ne_zero t
  have hs := stronglyFRegular_interpolationVertexWitnessLocalization
    (L := InterpolationWitnessLocalization p) p
  refine splinter_of_approximations (p := p) ht
    (power_maps (finite_frobenius_interpolationVertexRing p) hd hs) ?_
  intro ℓ n hℓ _
  obtain ⟨E,hE⟩ := exists_interpolationVertex_approximations p (M := n) hℓ
  exact ⟨E,hE _ le_rfl⟩

/-- A concrete weakly F-regular local splinter which is not strongly
F-regular.  Both conclusions concern this very same ring. -/
theorem closed_failure (p : ℕ) [Fact p.Prime] :
    Splinter.{0,v} (InterpolationClosedRing p) ∧
      WeaklyFRegular p (InterpolationClosedRing p) ∧
      ¬ StronglyFRegular p (InterpolationClosedRing p) :=
  ⟨closed_splinter p, interpolationClosedRing_weaklyFRegular p, interpolationClosedRing_notStrong p⟩

section Localization
variable (M : Submonoid R) (S : Type w) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- Spread a finite extension of S out to a finite subalgebra over R.
The inclusion into the original extension is a module localization at M. -/
theorem spread (U : Type v) [CommRing U] [Algebra R U] [Algebra S U] [IsScalarTower R S U]
    [Module.Finite S U] :
    ∃ D : Subalgebra R U, Module.Finite R D ∧ IsLocalizedModule M D.val.toLinearMap := by
  classical
  obtain ⟨n,u,hu⟩ := Module.Finite.exists_fin (R := S) (M := U)
  obtain ⟨c,hc⟩ := PaperAffine.integral_denominator (S := S) M u
    (fun i ↦ Algebra.IsIntegral.isIntegral (u i))
  let z (i : Fin n) := c.val • u i
  let D := Algebra.adjoin R (Set.range z)
  have hfin : Module.Finite R D := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range z) (by rintro _ ⟨i,rfl⟩; exact hc i)
  have hmul (y : U) : ∃ m : M, m.val • y ∈ D := by
    have h : y ∈ Submodule.span S (Set.range u) := hu.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ ↦ ∃ m : M, m.val • y ∈ D)
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨i,rfl⟩
      exact ⟨c,Algebra.subset_adjoin (Set.mem_range_self i)⟩
    · exact ⟨1,by rw [smul_zero]; exact D.zero_mem⟩
    · rintro y y' _ _ ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a*b,?_⟩
      rw [Submonoid.coe_mul, smul_add, mul_smul, mul_smul, smul_comm a.val b.val]
      exact D.add_mem (D.smul_mem ha b.val) (D.smul_mem hb a.val)
    · rintro s y _ ⟨a,ha⟩
      obtain ⟨b,r,hr⟩ := IsLocalization.exists_integer_multiple M s
      refine ⟨b*a,?_⟩
      rw [Submonoid.coe_mul, mul_smul, smul_comm a.val s, ← smul_assoc, ← hr, algebraMap_smul]
      exact D.smul_mem ha r
  let : IsLocalizedModule M (LinearMap.id : U →ₗ[R] U) := isLocalizedModule_id M U S
  refine ⟨D,hfin,(isLocalizedModule_iff M _).mpr ⟨?_,?_,?_⟩⟩
  · exact IsLocalizedModule.map_units (LinearMap.id : U →ₗ[R] U)
  · intro y
    obtain ⟨m,hm⟩ := hmul y
    exact ⟨⟨⟨m.val • y,hm⟩,m⟩,rfl⟩
  · intro x y h
    exact ⟨1, by rw [show x = y from Subtype.ext h]⟩

include M in
/-- Splitting for module-finite domain extensions is stable under
injective localization, without a Noetherian hypothesis. -/
theorem localize (hi : Function.Injective (algebraMap R S)) (h : Splinter.{u,v} R) :
    Splinter.{w,v} S := by
  intro U _ _ _ _ hU
  let : Algebra R U := ((algebraMap S U).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hRU : Function.Injective (algebraMap R U) := hU.comp hi
  obtain ⟨D,hfin,hD⟩ := spread M S U
  have hinj : Function.Injective (algebraMap R D) :=
    fun a b e ↦ hRU (congrArg (fun d : D ↦ d.val) e)
  obtain ⟨f,hf⟩ := h D hinj
  let g := Algebra.linearMap R S
  let F := D.val.toLinearMap
  refine ⟨IsLocalizedModule.mapExtendScalars M F g S f, ?_⟩
  rw [IsLocalizedModule.mapExtendScalars_apply_apply]
  change IsLocalizedModule.map M F g f (F 1) = 1
  rw [IsLocalizedModule.map_apply,hf]
  exact map_one (algebraMap R S)

end Localization

section Vertex
open WeakLocus
variable {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]

/-- The image of the positive-degree ideal of the graded interpolation
algebra in the local ring at the closed vertex. -/
@[expose] noncomputable def vertexPrime (t : A) : Ideal (InterpolationVertexRing t) :=
  (line t).asIdeal.map (algebraMap (interpolationAlgebra t) (InterpolationVertexRing t))

theorem line_disjoint (t : A) :
    Disjoint ((interpolationVertex t).primeCompl : Set (interpolationAlgebra t))
      ((line t).asIdeal : Set (interpolationAlgebra t)) := by
  apply Set.disjoint_left.mpr
  intro g hg h
  have he : coeff t g = 0 := RingHom.mem_ker.mp h
  exact hg (show coeff t g ∈ IsLocalRing.maximalIdeal A from
    he.symm ▸ (IsLocalRing.maximalIdeal A).zero_mem)

instance vertexPrime_prime (t : A) : (vertexPrime t).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (interpolationVertex t).primeCompl _
    _ (line t).isPrime (line_disjoint t)

noncomputable instance vertex_stalk_commRing (t : A) :
    CommRing (Localization.AtPrime (vertexPrime t)) :=
  @OreLocalization.instCommRing (InterpolationVertexRing t) inferInstance
    (vertexPrime t).primeCompl inferInstance

theorem vertexPrime_under (t : A) :
    (vertexPrime t).comap (algebraMap (interpolationAlgebra t) (InterpolationVertexRing t)) =
      (line t).asIdeal :=
  IsLocalization.under_map_of_isPrime_disjoint (interpolationVertex t).primeCompl _
    (line t).isPrime (line_disjoint t)

private theorem atPrime_congr {D E : Type} [CommRing D] [CommRing E] [Algebra D E]
    {P Q : Ideal D} [P.IsPrime] [Q.IsPrime] (e : P = Q)
    (h : IsLocalization.AtPrime E P) : IsLocalization.AtPrime E Q := by
  subst Q
  exact h

/-- The generic point on the vertex line, localized after the closed point,
has the same local ring as before localizing at the closed point. -/
theorem vertexPrime_localization (t : A) :
    IsLocalization.AtPrime (Localization.AtPrime (vertexPrime t)) (line t).asIdeal := by
  have h := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (interpolationVertex t).primeCompl (Localization.AtPrime (vertexPrime t)) (vertexPrime t)
  exact atPrime_congr (vertexPrime_under t) h

/-- Weak regularity fails at the specific extended prime, not just at an
unspecified point of the principal open subset. -/
theorem vertexPrime_not_weak [IsNoetherianRing A] (p : ℕ) [ExpChar A p]
    {t : A} (ht : t ≠ 0) (hm : t ∈ IsLocalRing.maximalIdeal A)
    (V : Type) [CommRing V] [Algebra (interpolationAlgebra t) V]
    [IsLocalization.AtPrime V (line t).asIdeal] [ExpChar V p] :
    ¬ WeaklyFRegular p V := by
  let B := interpolationAlgebra t
  let : ExpChar B p := B.val.toRingHom.expChar Subtype.val_injective p
  let W := Localization.AtPrime (line t).asIdeal
  let : ExpChar W p := expChar_of_injective_algebraMap (R := B)
    (IsLocalization.injective W (Ideal.primeCompl_le_nonZeroDivisors (line t).asIdeal)) p
  intro h
  have bad := punctured (p := p) ht (RingHom.id A) Function.injective_id hm
    (line t) le_rfl (parameter_out ht)
  exact bad (ofEquiv (p := p) (IsLocalization.algEquiv (line t).asIdeal.primeCompl W V).toRingEquiv h)

end Vertex

/-- Miscellaneous properties at any localization of a splinter domain. -/
private theorem splinter_at_prime [IsDomain R] [IsNoetherianRing R] (p : ℕ) [ExpChar R p]
    (P : Ideal R) [P.IsPrime] (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S P] (h : Splinter.{u,v} R) :
    ∃ _ : ExpChar S p, IsLocalRing S ∧ IsDomain S ∧ IsNoetherianRing S ∧ Splinter.{0,v} S := by
  have hi : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors P)
  exact ⟨expChar_of_injective_algebraMap hi p, IsLocalization.AtPrime.isLocalRing S P,
    IsLocalization.isDomain_of_le_nonZeroDivisors S (Ideal.primeCompl_le_nonZeroDivisors P),
    IsLocalization.isNoetherianRing P.primeCompl S inferInstance,
    localize P.primeCompl S hi h⟩

noncomputable abbrev GenericStalk (p : ℕ) [Fact p.Prime] :=
  Localization.AtPrime (vertexPrime (interpolationCoefficientParameter p))

/-- The generic stalk is simultaneously local, a splinter, and not weakly
F-regular.  This assertion does not use a dimension calculation. -/
theorem generic_failure (p : ℕ) [Fact p.Prime] :
    ∃ _ : ExpChar (GenericStalk p) p, IsLocalRing (GenericStalk p) ∧
      IsDomain (GenericStalk p) ∧ IsNoetherianRing (GenericStalk p) ∧
      Splinter.{0,v} (GenericStalk p) ∧ ¬ WeaklyFRegular p (GenericStalk p) := by
  let t := interpolationCoefficientParameter p
  let : IsNoetherianRing (InterpolationClosedRing p) := isNoetherianRing_interpolationVertexRing p
  obtain ⟨e,l,d,n,s⟩ := splinter_at_prime p (vertexPrime t) (GenericStalk p) (closed_splinter.{v} p)
  let : IsLocalization.AtPrime (GenericStalk p) (WeakLocus.line t).asIdeal := vertexPrime_localization t
  exact ⟨e,l,d,n,s,vertexPrime_not_weak p (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p) (GenericStalk p)⟩

end FRegularity.PaperSplinter
