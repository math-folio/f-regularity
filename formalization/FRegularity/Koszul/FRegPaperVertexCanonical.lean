import FRegularity.Koszul.FRegPaperCanonicalKernels
import FRegularity.Koszul.FRegPaperParameters
import FRegularity.Completion.FRegPaperCompletedParameters
import FRegularity.Completion.FRegPaperCompletedDomain

/-!
# Canonical ideals and Koszul stabilization for the actual completed vertex

Source: [§10, thm:koszul and cor:kernel-rate](../../../english/sec-completion.tex#L150).
The canonical ideal means an ideal isomorphic to the ordinary
finite-free relative dual over the completed regular parameter ring,
with multiplication on the dual by precomposition. No particular
choice of that ideal or of the parameters is required.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 110000

namespace FRegularity.PaperDual
open PaperCompletion PaperPrecision PaperCM PaperPresentation PaperParameters
open scoped FRegularity.PaperFreeBasis

private theorem prime_compatibility (p : ℕ) [Fact p.Prime]
    {P : Type} [CommRing P] (I : Ideal P)
    (η : ZMod p →+* P) (π : P ⧸ I ≃+* ZMod p) (x : ZMod p) :
    π (Ideal.Quotient.mk I (η x)) = x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]

variable (p : ℕ) [Fact p.Prime]
local notation "A₀" => InterpolationCoefficientRing p
local notation "t₀" => interpolationCoefficientParameter p
local notation "P₀" => MvPolynomial (Fin 3) A₀
local notation "rs₀" => polynomialParameters t₀
local notation "I₀" => Ideal.ofList rs₀
local notation "B₀" => interpolationAlgebra t₀
local notation "R₀" => InterpolationClosedRing p
local notation "m₀" => interpolationVertex t₀
local notation "A₁" => AdicCompletion I₀ P₀
local notation "τ₀" => interpolationVertexParameter t₀
attribute [local instance] isNoetherianRing_interpolationVertexRing
attribute [local instance] isNoetherianRing_interpolationAlgebra_at_parameter

noncomputable def prime_parameter_constants : ZMod p →+* P₀ :=
  MvPolynomial.C.comp ((algebraMap (Polynomial (ZMod p)) A₀).comp Polynomial.C)

noncomputable def vertex_basis : Module.Basis (Fin 7) P₀ B₀ :=
  PaperFreeBasis.interpolationPaperBasis t₀
    (interpolationCoefficientParameter_ne_zero p)
    (interpolationCoefficientParameter_mem_maximalIdeal p)

/-- All hypotheses of the ordinary canonical chart construction hold
for the specified vertex. No hypothesis besides primality of p. -/
theorem vertex_canonical_chart :
    @CanonicalChart P₀ B₀ inferInstance inferInstance (PaperFreeBasis.qAction t₀) rs₀
      R₀ inferInstance OreLocalization.instAlgebra inferInstance
      (isNoetherianRing_interpolationVertexRing p) (vertex_basis p) :=
  @canonical_chart P₀ B₀ inferInstance inferInstance (PaperFreeBasis.qAction t₀)
    inferInstance (isNoetherianRing_interpolationAlgebra_at_parameter p)
    (ZMod p) inferInstance rs₀ m₀ (interpolationVertex_isMaximal t₀)
    R₀ inferInstance OreLocalization.instAlgebra inferInstance
    (isNoetherianRing_interpolationVertexRing p)
    (Localization.isLocalization (M := (m₀).primeCompl)) (vertex_basis p)
    rfl (polynomialParams_weaklyRegular t₀ (interpolationCoefficientParameter_ne_zero p))
    (parameterImage_radical t₀ (interpolationCoefficientParameter_ne_zero p)
      (interpolationCoefficientParameter_mem_maximalIdeal p) (coefficientMaximal_eq_t p))
    (prime_parameter_constants p) (parameterResidueEquiv p)
    (prime_compatibility p I₀ (prime_parameter_constants p) (parameterResidueEquiv p))
    (isDomain_interpolationVertexCompletion_of_operators p)

/-- The actual four-dimensional regular coefficient ring, and the
completed vertex with the exact stage and liminf conclusions for all
its canonical ideals and all four-element systems of parameters. -/
theorem vertex_canonical_kernels :
    (IsRegularLocalRing A₁ ∧ ringKrullDim A₁ = 4) ∧
      @CanonicalKernels P₀ B₀ inferInstance inferInstance (PaperFreeBasis.qAction t₀) rs₀
        R₀ inferInstance OreLocalization.instAlgebra inferInstance
        (isNoetherianRing_interpolationVertexRing p) p inferInstance τ₀ (vertex_basis p) :=
  ⟨PaperCompletedParameters.parameter_regular_dimension p,
   @canonical_kernels P₀ B₀ inferInstance inferInstance (PaperFreeBasis.qAction t₀)
    rs₀ R₀ inferInstance OreLocalization.instAlgebra inferInstance
    (isNoetherianRing_interpolationVertexRing p) p inferInstance inferInstance τ₀
    (vertex_basis p)
    (interpolationVertexParameter_mem_maximalIdeal
      (interpolationCoefficientParameter_mem_maximalIdeal p))
    (vertex_kernel_rate p) (vertex_canonical_chart p)⟩

end FRegularity.PaperDual
