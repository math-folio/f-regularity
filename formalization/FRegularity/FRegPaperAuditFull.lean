import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import FRegularity.GenericFiber.FEdgeDecomposition
import FRegularity.GenericFiber.FEdgeForms
import FRegularity.Foundations.FEssentialType
import FRegularity.Foundations.FExcellent
import FRegularity.Foundations.FFiniteType
import FRegularity.GenericFiber.FGenericFiberComplete
import FRegularity.GenericFiber.FGenericFiberContainment
import FRegularity.GenericFiber.FGenericFiberCoordinates
import FRegularity.GenericFiber.FGenericFiberCorrection
import FRegularity.GenericFiber.FGenericFiberGenerators
import FRegularity.GenericFiber.FGenericFiberLifting
import FRegularity.GenericFiber.FGenericFiberPiece
import FRegularity.GenericFiber.FGenericFiberQuotientArithmetic
import FRegularity.GenericFiber.FGenericFiberQuotientStable
import FRegularity.GenericFiber.FGenericFiberRestrictionKernel
import FRegularity.GenericFiber.FGenericFiberSimultaneousEdges
import FRegularity.GenericFiber.FGenericFiberSimultaneousLift
import FRegularity.GenericFiber.FGenericFiberStep
import FRegularity.GenericFiber.FGenericFiberWitness
import FRegularity.Interpolation.FInterpolationIntersection
import FRegularity.Interpolation.FInterpolationIntersectionBasis
import FRegularity.Interpolation.FInterpolationIntersectionSaturation
import FRegularity.Interpolation.FInterpolationMatrix
import FRegularity.Interpolation.FInterpolationMatrixGeometry
import FRegularity.Interpolation.FInterpolationMatrixSystem
import FRegularity.Interpolation.FInterpolationPolynomial
import FRegularity.Interpolation.FInterpolationPolynomialFinal
import FRegularity.Interpolation.FInterpolationPolynomialFinalGeneric
import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericContainment
import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericField
import FRegularity.Interpolation.FInterpolationPolynomialFinalGenericWitness
import FRegularity.Interpolation.FInterpolationPolynomialFinalLocalization
import FRegularity.Interpolation.FInterpolationPolynomialGate
import FRegularity.Interpolation.FInterpolationPolynomialGeometry
import FRegularity.Interpolation.FInterpolationPolynomialGrading
import FRegularity.Interpolation.FInterpolationPolynomialHomogeneous
import FRegularity.Interpolation.FInterpolationPolynomialLocalized
import FRegularity.Interpolation.FInterpolationPolynomialMultiplier
import FRegularity.Interpolation.FInterpolationPolynomialQuotient
import FRegularity.Interpolation.FInterpolationPolynomialRow
import FRegularity.Interpolation.FInterpolationPolynomialTrace
import FRegularity.Interpolation.FInterpolationRow
import FRegularity.Interpolation.FInterpolationValues
import FRegularity.Interpolation.FInterpolationWeights
import FRegularity.Localization.FNonmembership
import FRegularity.Localization.FNonmembershipBoundary
import FRegularity.Localization.FNonmembershipGrading
import FRegularity.Frobenius.FPolynomialTrace
import FRegularity.Frobenius.FPolynomialTraceAway
import FRegularity.Frobenius.FPolynomialTraceAwayConcrete
import FRegularity.Frobenius.FPolynomialTraceAwayFinite
import FRegularity.Frobenius.FPolynomialTraceAwayLocalized
import FRegularity.Frobenius.FPolynomialTraceInterpolation
import FRegularity.Frobenius.FPolynomialTraceInterpolationCoefficients
import FRegularity.Frobenius.FPolynomialTraceLocalization
import FRegularity.Frobenius.FPolynomialTraceLocalizationTarget
import FRegularity.Foundations.FPurity
import FRegularity.Localization.FRegPaperActualDefect
import FRegularity.Affine.FRegPaperAffine
import FRegularity.Affine.FRegPaperAffineAllQ
import FRegularity.Completion.FRegPaperAffineClass
import FRegularity.Affine.FRegPaperAffineComponents
import FRegularity.Affine.FRegPaperAffineDimension
import FRegularity.Affine.FRegPaperAffineGlobal
import FRegularity.Localization.FRegPaperAffineLeast
import FRegularity.Localization.FRegPaperAffineRate
import FRegularity.Anticanonical.FRegPaperAntiAlgebra
import FRegularity.Anticanonical.FRegPaperAntiCanonical
import FRegularity.Anticanonical.FRegPaperAntiClosedDual
import FRegularity.Anticanonical.FRegPaperAntiEdges
import FRegularity.Anticanonical.FRegPaperAntiHorizontal
import FRegularity.Anticanonical.FRegPaperAntiLevel
import FRegularity.Anticanonical.FRegPaperAntiLocalization
import FRegularity.Anticanonical.FRegPaperAntiObstruction
import FRegularity.Anticanonical.FRegPaperAntiPeriodicity
import FRegularity.Anticanonical.FRegPaperAntiReflexive
import FRegularity.Anticanonical.FRegPaperAntiRelativeDual
import FRegularity.Completion.FRegPaperArtin
import FRegularity.Completion.FRegPaperArtinCore
import FRegularity.Completion.FRegPaperArtinTransfer
import FRegularity.FRegPaperAudit
import FRegularity.Construction.FRegPaperCM
import FRegularity.Koszul.FRegPaperCanonicalApplication
import FRegularity.Koszul.FRegPaperCanonicalBasis
import FRegularity.Koszul.FRegPaperCanonicalGenericBasis
import FRegularity.Koszul.FRegPaperCanonicalKernels
import FRegularity.Koszul.FRegPaperCanonicalModel
import FRegularity.Koszul.FRegPaperCanonicalPairing
import FRegularity.GenericFiber.FRegPaperChartCriterion
import FRegularity.GenericFiber.FRegPaperChartJets
import FRegularity.Construction.FRegPaperClosedFiberIndependence
import FRegularity.Construction.FRegPaperClosedFiberSpan
import FRegularity.HilbertKunz.FRegPaperClosedHilbertKunz
import FRegularity.HilbertKunz.FRegPaperClosedInfimum
import FRegularity.HilbertKunz.FRegPaperClosedSlice
import FRegularity.Localization.FRegPaperClosure
import FRegularity.TestIdeals.FRegPaperCompatibility
import FRegularity.Completion.FRegPaperCompletedCM
import FRegularity.Completion.FRegPaperCompletedCubic
import FRegularity.Completion.FRegPaperCompletedDimension
import FRegularity.Completion.FRegPaperCompletedDomain
import FRegularity.Completion.FRegPaperCompletedFrames
import FRegularity.Completion.FRegPaperCompletedFreeRank
import FRegularity.Completion.FRegPaperCompletedParameters
import FRegularity.Completion.FRegPaperCompletedSignature
import FRegularity.Completion.FRegPaperCompletedWeak
import FRegularity.Completion.FRegPaperCompletedWitness
import FRegularity.Completion.FRegPaperCompletion
import FRegularity.Koszul.FRegPaperContinuousDual
import FRegularity.Localization.FRegPaperCubicDefect
import FRegularity.Localization.FRegPaperCubicIso
import FRegularity.Localization.FRegPaperCubicIsoClosed
import FRegularity.Localization.FRegPaperCubicIsoConcrete
import FRegularity.Completion.FRegPaperCubicLift
import FRegularity.Completion.FRegPaperCubicParameter
import FRegularity.Completion.FRegPaperCubicSection
import FRegularity.Localization.FRegPaperCutBounds
import FRegularity.HilbertKunz.FRegPaperDualFrame
import FRegularity.Construction.FRegPaperEdge
import FRegularity.Construction.FRegPaperEmbeddingDimension
import FRegularity.Sheaves.FRegPaperEpsteinAffineCover
import FRegularity.Sheaves.FRegPaperEpsteinGluing
import FRegularity.Sheaves.FRegPaperEpsteinNoncoherence
import FRegularity.Sheaves.FRegPaperEpsteinPrincipal
import FRegularity.Sheaves.FRegPaperEpsteinRelative
import FRegularity.Sheaves.FRegPaperEpsteinScheme
import FRegularity.Sheaves.FRegPaperEpsteinSections
import FRegularity.Sheaves.FRegPaperEpsteinSubsheaf
import FRegularity.TestIdeals.FRegPaperFixedTestExponent
import FRegularity.HilbertKunz.FRegPaperFrameEstimate
import FRegularity.Construction.FRegPaperFreeBasis
import FRegularity.Completion.FRegPaperFrobeniusCompletion
import FRegularity.Completion.FRegPaperFrobeniusDomain
import FRegularity.Foundations.FRegPaperGApplications
import FRegularity.Foundations.FRegPaperGBridge
import FRegularity.Foundations.FRegPaperGCompletion
import FRegularity.GenericFiber.FRegPaperGenericDescent
import FRegularity.GenericFiber.FRegPaperGenericEdgeKernel
import FRegularity.GenericFiber.FRegPaperGenericEdgeLinear
import FRegularity.GenericFiber.FRegPaperGenericEdges
import FRegularity.GenericFiber.FRegPaperGenericHeight
import FRegularity.GenericFiber.FRegPaperGenericLocalizations
import FRegularity.GenericFiber.FRegPaperGenericOpenCharts
import FRegularity.GenericFiber.FRegPaperGenericPositive
import FRegularity.GenericFiber.FRegPaperGenericQuotientDimensions
import FRegularity.GenericFiber.FRegPaperGenericVDimensions
import FRegularity.Interpolation.FRegPaperGradedApproximation
import FRegularity.Completion.FRegPaperGradedCubicQuotient
import FRegularity.Completion.FRegPaperGradedDomain
import FRegularity.HilbertKunz.FRegPaperHilbertKunzBounds
import FRegularity.HilbertKunz.FRegPaperHilbertKunzGrowth
import FRegularity.HilbertKunz.FRegPaperHilbertKunzLimit
import FRegularity.HilbertKunz.FRegPaperHilbertKunzRecurrence
import FRegularity.Koszul.FRegPaperIdealDual
import FRegularity.Construction.FRegPaperIntegralRank
import FRegularity.Construction.FRegPaperIntegralSplit
import FRegularity.Interpolation.FRegPaperInterpolation
import FRegularity.Completion.FRegPaperInverseCompletion
import FRegularity.Koszul.FRegPaperKernelRate
import FRegularity.Foundations.FRegPaperKunzCatenary
import FRegularity.HilbertKunz.FRegPaperLengthOne
import FRegularity.Construction.FRegPaperLiteralStructure
import FRegularity.Localization.FRegPaperLocalLocus
import FRegularity.Frobenius.FRegPaperLocalPowerMaps
import FRegularity.Localization.FRegPaperLocalize
import FRegularity.Localization.FRegPaperLocalizedClosure
import FRegularity.Localization.FRegPaperLocalizedDenominators
import FRegularity.Frobenius.FRegPaperLocalizedResidueBasis
import FRegularity.Localization.FRegPaperLocalizedSquareNonmembership
import FRegularity.FRegPaperMain
import FRegularity.TestIdeals.FRegPaperModuleTightClosure
import FRegularity.Construction.FRegPaperMonicBasis
import FRegularity.Construction.FRegPaperMonicCoefficients
import FRegularity.Construction.FRegPaperMonomialDimensions
import FRegularity.Construction.FRegPaperNinePointGeometry
import FRegularity.Localization.FRegPaperOpenLoci
import FRegularity.Koszul.FRegPaperParameterBaseChange
import FRegularity.Koszul.FRegPaperParameterCompletion
import FRegularity.Koszul.FRegPaperParameterExchange
import FRegularity.Koszul.FRegPaperParameterResidue
import FRegularity.Koszul.FRegPaperParameterStages
import FRegularity.Koszul.FRegPaperParameters
import FRegularity.HilbertKunz.FRegPaperPolstraTucker
import FRegularity.Completion.FRegPaperPowerSeries
import FRegularity.Completion.FRegPaperPrecisionRate
import FRegularity.Construction.FRegPaperPresentation
import FRegularity.Construction.FRegPaperPrimeResidue
import FRegularity.Localization.FRegPaperQuotient
import FRegularity.HilbertKunz.FRegPaperRatioBound
import FRegularity.Completion.FRegPaperRealRates
import FRegularity.Completion.FRegPaperRealVertexRates
import FRegularity.Interpolation.FRegPaperReduction
import FRegularity.GenericFiber.FRegPaperRegularAwayCharts
import FRegularity.Construction.FRegPaperRegularQuotient
import FRegularity.Localization.FRegPaperSection
import FRegularity.Koszul.FRegPaperSeriesBase
import FRegularity.Koszul.FRegPaperSeriesCanonical
import FRegularity.Construction.FRegPaperSixVariablePresentation
import FRegularity.Koszul.FRegPaperSlices
import FRegularity.Construction.FRegPaperSpecialFiberClosed
import FRegularity.Construction.FRegPaperSpecialFiberLift
import FRegularity.Construction.FRegPaperSpecialFiberStrong
import FRegularity.TestIdeals.FRegPaperSplinter
import FRegularity.TestIdeals.FRegPaperSplinterNormal
import FRegularity.TestIdeals.FRegPaperTestCoefficientExpansion
import FRegularity.TestIdeals.FRegPaperTestCoefficients
import FRegularity.TestIdeals.FRegPaperTestExponentCriterion
import FRegularity.TestIdeals.FRegPaperTestExponentExample
import FRegularity.TestIdeals.FRegPaperTestGenerators
import FRegularity.TestIdeals.FRegPaperTestIdealFinitistic
import FRegularity.TestIdeals.FRegPaperTestIdealIdentities
import FRegularity.TestIdeals.FRegPaperTestRank
import FRegularity.TestIdeals.FRegPaperTestRankExact
import FRegularity.TestIdeals.FRegPaperTestSharpThreshold
import FRegularity.TestIdeals.FRegPaperTests
import FRegularity.TestIdeals.FRegPaperTestsExact
import FRegularity.Koszul.FRegPaperThetaMap
import FRegularity.Construction.FRegPaperTorus
import FRegularity.Construction.FRegPaperTorusCoordinates
import FRegularity.TestIdeals.FRegPaperTraceFree
import FRegularity.Completion.FRegPaperTwistCompletion
import FRegularity.Frobenius.FRegPaperTwistLocalization
import FRegularity.Koszul.FRegPaperVertexCanonical
import FRegularity.Localization.FRegPaperVertexRate
import FRegularity.Koszul.FRegPaperVertexTheta
import FRegularity.Construction.FRegPaperWeightBasis
import FRegularity.GenericFiber.FRegPaperWeightedEdgeDimensions
import FRegularity.Foundations.FRegularCriterion
import FRegularity.Foundations.FRegularStrong
import FRegularity.Foundations.FRegularWeak
import FRegularity.Foundations.FRegularity
import FRegularity.Construction.FSixArithmetic
import FRegularity.Construction.FSixGenerators
import FRegularity.Foundations.LCWeak1ad3
import FRegularity.Affine.TightPlusAffine
import FRegularity.Affine.TightPlusEdges
import FRegularity.Affine.TightPlusFinite
import FRegularity.Affine.TightPlusIntegral
import FRegularity.Affine.TightPlusLifts
import FRegularity.Affine.TightPlusUnit
import FRegularity.Localization.TightSingle
import FRegularity.Upstream.AdicNoetherian
import FRegularity.Affine.WeakFLocus1ad3
import FRegularity.Affine.WeakFLocusAffine1ad3
import FRegularity.Affine.WeakFLocusBase1ad3
import FRegularity.Affine.WeakFLocusHochster1ad3
import FRegularity.Affine.WeakFLocusLine1ad3
import FRegularity.Affine.WeakFLocusTensor1ad3
import FRegularity.Affine.WeakFLocusTrace1ad3
import FRegularity.Affine.WeakFLocusVertex1ad3

/-!
# Fresh proof and statement audit for the F-regularity paper

Source snapshot (before this new harness): 8e6d9ebc92df4cca6a9ead28935d1b63aac0da36
SHA-256 of sorted project-source checksums: 5011a216c83912826c0eac380e803edfaff2e8f35ccf8ecd15bcaf856d947132

The targeted graph has 250 repository modules. The all-declaration
audit includes all 169 new mathematical modules plus 77 historical modules.
The older test harness and three historical modules are omitted as whole
targets. Two of those historical sources declare literature assumptions.
This file checks four named historical results explicitly, as well as
all historical declarations transitively reached by audited targets.
It does not assert that the entire library is free of such assumptions.

We run both Lean's axiom collector and a second traversal of constant types
and bodies in the private kernel environment. We seed the traversal from
all per-module declaration bodies before deduplicating names (e.g. the
historical fiberDifference_homogeneous occurs twice). This check uses
no lookup of precomputed axiom lists in the second traversal. The latter
is a dependency audit, not a replacement for proof checking. Statement
and definition prints below expose assumptions built into the claims.
-/

set_option autoImplicit false
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option warningAsError true
set_option maxHeartbeats 120000000

open Lean in
run_elab do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let expected : Array Name := #[
    `FRegularity.GenericFiber.FEdgeDecomposition,
    `FRegularity.GenericFiber.FEdgeForms,
    `FRegularity.Foundations.FEssentialType,
    `FRegularity.Foundations.FExcellent,
    `FRegularity.Foundations.FFiniteType,
    `FRegularity.GenericFiber.FGenericFiberComplete,
    `FRegularity.GenericFiber.FGenericFiberContainment,
    `FRegularity.GenericFiber.FGenericFiberCoordinates,
    `FRegularity.GenericFiber.FGenericFiberCorrection,
    `FRegularity.GenericFiber.FGenericFiberGenerators,
    `FRegularity.GenericFiber.FGenericFiberLifting,
    `FRegularity.GenericFiber.FGenericFiberPiece,
    `FRegularity.GenericFiber.FGenericFiberQuotientArithmetic,
    `FRegularity.GenericFiber.FGenericFiberQuotientStable,
    `FRegularity.GenericFiber.FGenericFiberRestrictionKernel,
    `FRegularity.GenericFiber.FGenericFiberSimultaneousEdges,
    `FRegularity.GenericFiber.FGenericFiberSimultaneousLift,
    `FRegularity.GenericFiber.FGenericFiberStep,
    `FRegularity.GenericFiber.FGenericFiberWitness,
    `FRegularity.Interpolation.FInterpolationIntersection,
    `FRegularity.Interpolation.FInterpolationIntersectionBasis,
    `FRegularity.Interpolation.FInterpolationIntersectionSaturation,
    `FRegularity.Interpolation.FInterpolationMatrix,
    `FRegularity.Interpolation.FInterpolationMatrixGeometry,
    `FRegularity.Interpolation.FInterpolationMatrixSystem,
    `FRegularity.Interpolation.FInterpolationPolynomial,
    `FRegularity.Interpolation.FInterpolationPolynomialFinal,
    `FRegularity.Interpolation.FInterpolationPolynomialFinalGeneric,
    `FRegularity.Interpolation.FInterpolationPolynomialFinalGenericContainment,
    `FRegularity.Interpolation.FInterpolationPolynomialFinalGenericField,
    `FRegularity.Interpolation.FInterpolationPolynomialFinalGenericWitness,
    `FRegularity.Interpolation.FInterpolationPolynomialFinalLocalization,
    `FRegularity.Interpolation.FInterpolationPolynomialGate,
    `FRegularity.Interpolation.FInterpolationPolynomialGeometry,
    `FRegularity.Interpolation.FInterpolationPolynomialGrading,
    `FRegularity.Interpolation.FInterpolationPolynomialHomogeneous,
    `FRegularity.Interpolation.FInterpolationPolynomialLocalized,
    `FRegularity.Interpolation.FInterpolationPolynomialMultiplier,
    `FRegularity.Interpolation.FInterpolationPolynomialQuotient,
    `FRegularity.Interpolation.FInterpolationPolynomialRow,
    `FRegularity.Interpolation.FInterpolationPolynomialTrace,
    `FRegularity.Interpolation.FInterpolationRow,
    `FRegularity.Interpolation.FInterpolationValues,
    `FRegularity.Interpolation.FInterpolationWeights,
    `FRegularity.Localization.FNonmembership,
    `FRegularity.Localization.FNonmembershipBoundary,
    `FRegularity.Localization.FNonmembershipGrading,
    `FRegularity.Frobenius.FPolynomialTrace,
    `FRegularity.Frobenius.FPolynomialTraceAway,
    `FRegularity.Frobenius.FPolynomialTraceAwayConcrete,
    `FRegularity.Frobenius.FPolynomialTraceAwayFinite,
    `FRegularity.Frobenius.FPolynomialTraceAwayLocalized,
    `FRegularity.Frobenius.FPolynomialTraceInterpolation,
    `FRegularity.Frobenius.FPolynomialTraceInterpolationCoefficients,
    `FRegularity.Frobenius.FPolynomialTraceLocalization,
    `FRegularity.Frobenius.FPolynomialTraceLocalizationTarget,
    `FRegularity.Foundations.FPurity,
    `FRegularity.Localization.FRegPaperActualDefect,
    `FRegularity.Affine.FRegPaperAffine,
    `FRegularity.Affine.FRegPaperAffineAllQ,
    `FRegularity.Completion.FRegPaperAffineClass,
    `FRegularity.Affine.FRegPaperAffineComponents,
    `FRegularity.Affine.FRegPaperAffineDimension,
    `FRegularity.Affine.FRegPaperAffineGlobal,
    `FRegularity.Localization.FRegPaperAffineLeast,
    `FRegularity.Localization.FRegPaperAffineRate,
    `FRegularity.Anticanonical.FRegPaperAntiAlgebra,
    `FRegularity.Anticanonical.FRegPaperAntiCanonical,
    `FRegularity.Anticanonical.FRegPaperAntiClosedDual,
    `FRegularity.Anticanonical.FRegPaperAntiEdges,
    `FRegularity.Anticanonical.FRegPaperAntiHorizontal,
    `FRegularity.Anticanonical.FRegPaperAntiLevel,
    `FRegularity.Anticanonical.FRegPaperAntiLocalization,
    `FRegularity.Anticanonical.FRegPaperAntiObstruction,
    `FRegularity.Anticanonical.FRegPaperAntiPeriodicity,
    `FRegularity.Anticanonical.FRegPaperAntiReflexive,
    `FRegularity.Anticanonical.FRegPaperAntiRelativeDual,
    `FRegularity.Completion.FRegPaperArtin,
    `FRegularity.Completion.FRegPaperArtinCore,
    `FRegularity.Completion.FRegPaperArtinTransfer,
    `FRegularity.FRegPaperAudit,
    `FRegularity.Construction.FRegPaperCM,
    `FRegularity.Koszul.FRegPaperCanonicalApplication,
    `FRegularity.Koszul.FRegPaperCanonicalBasis,
    `FRegularity.Koszul.FRegPaperCanonicalGenericBasis,
    `FRegularity.Koszul.FRegPaperCanonicalKernels,
    `FRegularity.Koszul.FRegPaperCanonicalModel,
    `FRegularity.Koszul.FRegPaperCanonicalPairing,
    `FRegularity.GenericFiber.FRegPaperChartCriterion,
    `FRegularity.GenericFiber.FRegPaperChartJets,
    `FRegularity.Construction.FRegPaperClosedFiberIndependence,
    `FRegularity.Construction.FRegPaperClosedFiberSpan,
    `FRegularity.HilbertKunz.FRegPaperClosedHilbertKunz,
    `FRegularity.HilbertKunz.FRegPaperClosedInfimum,
    `FRegularity.HilbertKunz.FRegPaperClosedSlice,
    `FRegularity.Localization.FRegPaperClosure,
    `FRegularity.TestIdeals.FRegPaperCompatibility,
    `FRegularity.Completion.FRegPaperCompletedCM,
    `FRegularity.Completion.FRegPaperCompletedCubic,
    `FRegularity.Completion.FRegPaperCompletedDimension,
    `FRegularity.Completion.FRegPaperCompletedDomain,
    `FRegularity.Completion.FRegPaperCompletedFrames,
    `FRegularity.Completion.FRegPaperCompletedFreeRank,
    `FRegularity.Completion.FRegPaperCompletedParameters,
    `FRegularity.Completion.FRegPaperCompletedSignature,
    `FRegularity.Completion.FRegPaperCompletedWeak,
    `FRegularity.Completion.FRegPaperCompletedWitness,
    `FRegularity.Completion.FRegPaperCompletion,
    `FRegularity.Koszul.FRegPaperContinuousDual,
    `FRegularity.Localization.FRegPaperCubicDefect,
    `FRegularity.Localization.FRegPaperCubicIso,
    `FRegularity.Localization.FRegPaperCubicIsoClosed,
    `FRegularity.Localization.FRegPaperCubicIsoConcrete,
    `FRegularity.Completion.FRegPaperCubicLift,
    `FRegularity.Completion.FRegPaperCubicParameter,
    `FRegularity.Completion.FRegPaperCubicSection,
    `FRegularity.Localization.FRegPaperCutBounds,
    `FRegularity.HilbertKunz.FRegPaperDualFrame,
    `FRegularity.Construction.FRegPaperEdge,
    `FRegularity.Construction.FRegPaperEmbeddingDimension,
    `FRegularity.Sheaves.FRegPaperEpsteinAffineCover,
    `FRegularity.Sheaves.FRegPaperEpsteinGluing,
    `FRegularity.Sheaves.FRegPaperEpsteinNoncoherence,
    `FRegularity.Sheaves.FRegPaperEpsteinPrincipal,
    `FRegularity.Sheaves.FRegPaperEpsteinRelative,
    `FRegularity.Sheaves.FRegPaperEpsteinScheme,
    `FRegularity.Sheaves.FRegPaperEpsteinSections,
    `FRegularity.Sheaves.FRegPaperEpsteinSubsheaf,
    `FRegularity.TestIdeals.FRegPaperFixedTestExponent,
    `FRegularity.HilbertKunz.FRegPaperFrameEstimate,
    `FRegularity.Construction.FRegPaperFreeBasis,
    `FRegularity.Completion.FRegPaperFrobeniusCompletion,
    `FRegularity.Completion.FRegPaperFrobeniusDomain,
    `FRegularity.Foundations.FRegPaperGApplications,
    `FRegularity.Foundations.FRegPaperGBridge,
    `FRegularity.Foundations.FRegPaperGCompletion,
    `FRegularity.GenericFiber.FRegPaperGenericDescent,
    `FRegularity.GenericFiber.FRegPaperGenericEdgeKernel,
    `FRegularity.GenericFiber.FRegPaperGenericEdgeLinear,
    `FRegularity.GenericFiber.FRegPaperGenericEdges,
    `FRegularity.GenericFiber.FRegPaperGenericHeight,
    `FRegularity.GenericFiber.FRegPaperGenericLocalizations,
    `FRegularity.GenericFiber.FRegPaperGenericOpenCharts,
    `FRegularity.GenericFiber.FRegPaperGenericPositive,
    `FRegularity.GenericFiber.FRegPaperGenericQuotientDimensions,
    `FRegularity.GenericFiber.FRegPaperGenericVDimensions,
    `FRegularity.Interpolation.FRegPaperGradedApproximation,
    `FRegularity.Completion.FRegPaperGradedCubicQuotient,
    `FRegularity.Completion.FRegPaperGradedDomain,
    `FRegularity.HilbertKunz.FRegPaperHilbertKunzBounds,
    `FRegularity.HilbertKunz.FRegPaperHilbertKunzGrowth,
    `FRegularity.HilbertKunz.FRegPaperHilbertKunzLimit,
    `FRegularity.HilbertKunz.FRegPaperHilbertKunzRecurrence,
    `FRegularity.Koszul.FRegPaperIdealDual,
    `FRegularity.Construction.FRegPaperIntegralRank,
    `FRegularity.Construction.FRegPaperIntegralSplit,
    `FRegularity.Interpolation.FRegPaperInterpolation,
    `FRegularity.Completion.FRegPaperInverseCompletion,
    `FRegularity.Koszul.FRegPaperKernelRate,
    `FRegularity.Foundations.FRegPaperKunzCatenary,
    `FRegularity.HilbertKunz.FRegPaperLengthOne,
    `FRegularity.Construction.FRegPaperLiteralStructure,
    `FRegularity.Localization.FRegPaperLocalLocus,
    `FRegularity.Frobenius.FRegPaperLocalPowerMaps,
    `FRegularity.Localization.FRegPaperLocalize,
    `FRegularity.Localization.FRegPaperLocalizedClosure,
    `FRegularity.Localization.FRegPaperLocalizedDenominators,
    `FRegularity.Frobenius.FRegPaperLocalizedResidueBasis,
    `FRegularity.Localization.FRegPaperLocalizedSquareNonmembership,
    `FRegularity.FRegPaperMain,
    `FRegularity.TestIdeals.FRegPaperModuleTightClosure,
    `FRegularity.Construction.FRegPaperMonicBasis,
    `FRegularity.Construction.FRegPaperMonicCoefficients,
    `FRegularity.Construction.FRegPaperMonomialDimensions,
    `FRegularity.Construction.FRegPaperNinePointGeometry,
    `FRegularity.Localization.FRegPaperOpenLoci,
    `FRegularity.Koszul.FRegPaperParameterBaseChange,
    `FRegularity.Koszul.FRegPaperParameterCompletion,
    `FRegularity.Koszul.FRegPaperParameterExchange,
    `FRegularity.Koszul.FRegPaperParameterResidue,
    `FRegularity.Koszul.FRegPaperParameterStages,
    `FRegularity.Koszul.FRegPaperParameters,
    `FRegularity.HilbertKunz.FRegPaperPolstraTucker,
    `FRegularity.Completion.FRegPaperPowerSeries,
    `FRegularity.Completion.FRegPaperPrecisionRate,
    `FRegularity.Construction.FRegPaperPresentation,
    `FRegularity.Construction.FRegPaperPrimeResidue,
    `FRegularity.Localization.FRegPaperQuotient,
    `FRegularity.HilbertKunz.FRegPaperRatioBound,
    `FRegularity.Completion.FRegPaperRealRates,
    `FRegularity.Completion.FRegPaperRealVertexRates,
    `FRegularity.Interpolation.FRegPaperReduction,
    `FRegularity.GenericFiber.FRegPaperRegularAwayCharts,
    `FRegularity.Construction.FRegPaperRegularQuotient,
    `FRegularity.Localization.FRegPaperSection,
    `FRegularity.Koszul.FRegPaperSeriesBase,
    `FRegularity.Koszul.FRegPaperSeriesCanonical,
    `FRegularity.Construction.FRegPaperSixVariablePresentation,
    `FRegularity.Koszul.FRegPaperSlices,
    `FRegularity.Construction.FRegPaperSpecialFiberClosed,
    `FRegularity.Construction.FRegPaperSpecialFiberLift,
    `FRegularity.Construction.FRegPaperSpecialFiberStrong,
    `FRegularity.TestIdeals.FRegPaperSplinter,
    `FRegularity.TestIdeals.FRegPaperSplinterNormal,
    `FRegularity.TestIdeals.FRegPaperTestCoefficientExpansion,
    `FRegularity.TestIdeals.FRegPaperTestCoefficients,
    `FRegularity.TestIdeals.FRegPaperTestExponentCriterion,
    `FRegularity.TestIdeals.FRegPaperTestExponentExample,
    `FRegularity.TestIdeals.FRegPaperTestGenerators,
    `FRegularity.TestIdeals.FRegPaperTestIdealFinitistic,
    `FRegularity.TestIdeals.FRegPaperTestIdealIdentities,
    `FRegularity.TestIdeals.FRegPaperTestRank,
    `FRegularity.TestIdeals.FRegPaperTestRankExact,
    `FRegularity.TestIdeals.FRegPaperTestSharpThreshold,
    `FRegularity.TestIdeals.FRegPaperTests,
    `FRegularity.TestIdeals.FRegPaperTestsExact,
    `FRegularity.Koszul.FRegPaperThetaMap,
    `FRegularity.Construction.FRegPaperTorus,
    `FRegularity.Construction.FRegPaperTorusCoordinates,
    `FRegularity.TestIdeals.FRegPaperTraceFree,
    `FRegularity.Completion.FRegPaperTwistCompletion,
    `FRegularity.Frobenius.FRegPaperTwistLocalization,
    `FRegularity.Koszul.FRegPaperVertexCanonical,
    `FRegularity.Localization.FRegPaperVertexRate,
    `FRegularity.Koszul.FRegPaperVertexTheta,
    `FRegularity.Construction.FRegPaperWeightBasis,
    `FRegularity.GenericFiber.FRegPaperWeightedEdgeDimensions,
    `FRegularity.Foundations.FRegularCriterion,
    `FRegularity.Foundations.FRegularStrong,
    `FRegularity.Foundations.FRegularWeak,
    `FRegularity.Foundations.FRegularity,
    `FRegularity.Construction.FSixArithmetic,
    `FRegularity.Construction.FSixGenerators,
    `FRegularity.Foundations.LCWeak1ad3,
    `FRegularity.Affine.TightPlusAffine,
    `FRegularity.Affine.TightPlusEdges,
    `FRegularity.Affine.TightPlusFinite,
    `FRegularity.Affine.TightPlusIntegral,
    `FRegularity.Affine.TightPlusLifts,
    `FRegularity.Affine.TightPlusUnit,
    `FRegularity.Localization.TightSingle,
    `FRegularity.Upstream.AdicNoetherian,
    `FRegularity.Affine.WeakFLocus1ad3,
    `FRegularity.Affine.WeakFLocusAffine1ad3,
    `FRegularity.Affine.WeakFLocusBase1ad3,
    `FRegularity.Affine.WeakFLocusHochster1ad3,
    `FRegularity.Affine.WeakFLocusLine1ad3,
    `FRegularity.Affine.WeakFLocusTensor1ad3,
    `FRegularity.Affine.WeakFLocusTrace1ad3,
    `FRegularity.Affine.WeakFLocusVertex1ad3]
  let skipWhole : Array Name := #[
    `FRegularity.Foundations.LCWeak1ad3,
    `FRegularity.Foundations.FExcellent,
    `FRegularity.Affine.WeakFLocusHochster1ad3,
    `FRegularity.FRegPaperAudit]
  let historical : Array Name := #[
    `FRegularity.counterexample,
    `FRegularity.singleElementCounterexample,
    `FRegularity.affineStalkFailure,
    `FRegularity.WeakLocus.affineQ6]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut graphSize := 0
  for mod in env.header.moduleNames do
    if (`FRegularity : Name).isPrefixOf mod then
      unless expected.contains mod do throwError "unexpected project import: {mod}"
      graphSize := graphSize + 1
  if graphSize != expected.size then
    throwError "wrong number of project modules: {graphSize} instead of {expected.size}"
  let mut pending := historical
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  let mut targets : Nat := 0
  let mut paperTotal : Nat := 0
  let mut paperProofs : Nat := 0
  let mut paperCount : Nat := 0
  for mod in expected do
    let some idx := env.getModuleIdx? mod
      | throwError "module not imported: {mod}"
    let some md := env.header.moduleData[idx.toNat]?
      | throwError "missing declaration list: {mod}"
    for im in md.imports do
      if (`FRegularity : Name).isPrefixOf im.module then
        logInfo m!"PROJECT_IMPORT {mod} {im.module}"
    if skipWhole.contains mod then continue
    if md.constNames.isEmpty || md.constants.size != md.constNames.size then
      throwError "empty or incomplete declaration list: {mod}"
    let mut count : Nat := 0
    for c in md.constants, n in md.constNames do
      unless c.name == n do throwError "constant-table mismatch: {n} in {mod}"
      if (kernel.find? n).isNone then throwError "unknown declaration: {n} in {mod}"
      if c.isAxiom && !allowed.contains n then
        throwError "unexpected project axiom: {n} in {mod}"
      pending := pending.push n
      -- Do not lose a distinct proof body when the same proposition and
      -- name occurred in two historical modules before they were joined.
      for dep in c.getUsedConstantsAsSet do
        pending := pending.push dep
      for ax in (← collectAxioms n) do
        unless allowed.contains ax do
          throwError "unexpected axiom {ax}: {n} in {mod}"
      if c.isTheorem then count := count + 1
    targets := targets + 1
    total := total + md.constants.size
    proofs := proofs + count
    if mod.getString!.startsWith "FRegPaper" then
      paperTotal := paperTotal + md.constants.size
      paperProofs := paperProofs + count
      paperCount := paperCount + 1
    logInfo m!"{mod}: {count} theorem constants, {md.constants.size} declarations"
  for n in historical do
    let some c := kernel.find? n | throwError "missing historical root: {n}"
    unless c.isTheorem do throwError "not a historical theorem: {n}"
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "unexpected axiom {ax}: {n}"
  let mut seen : NameHashSet := {}
  let mut rawAxioms : NameSet := {}
  let mut visited : Nat := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    visited := visited + 1
    let some c := kernel.find? n | throwError "missing kernel dependency: {n}"
    if c.isAxiom then
      unless allowed.contains n do throwError "unexpected transitive axiom: {n}"
      rawAxioms := rawAxioms.insert n
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  if paperCount != 169 || targets != 246 then
    throwError "unexpected audit scope: {targets} modules, {paperCount} paper modules"
  logInfo m!"PASS all declarations: {targets} modules, {total} declarations, {proofs} theorem constants"
  logInfo m!"PASS paper subset: {paperCount} modules, {paperTotal} declarations, {paperProofs} theorem constants"
  logInfo m!"PASS named historical roots: {historical.size}"
  logInfo m!"PASS kernel traversal: {visited} distinct constants"
  for ax in rawAxioms do logInfo m!"reachable axiom: {ax}"

-- Read the definitions that determine the scope of the displayed claims.
#print FRegularity.WeaklyFRegular
#print FRegularity.StronglyFRegular
#print FRegularity.RegularObstruction
#print FRegularity.PaperTests.HasFrobeniusQuotient
#print FRegularity.PaperTests.Compatible
#print FRegularity.PaperTests.bigTestIntersection
#print FRegularity.PaperTests.finitisticTestIdeal
#print FRegularity.PaperQuotientIso.CompletedCubic
#print FRegularity.PaperPrecision.ClassExponent
#print FRegularity.PaperPrecision.IndexLimitTarget
#print FRegularity.PaperArtin.CompletedArtinClaim
#print FRegularity.PaperArtin.HasArtinObstruction
#print FRegularity.PaperArtin.ZeroFinitistic
#print FRegularity.PaperArtin.ZeroTight
#print FRegularity.PaperDual.IdealDual
#print FRegularity.PaperDual.OrdinaryDuality
#print FRegularity.PaperDual.SeriesCanonicalKernels
#print FRegularity.PaperDual.LinearKoszulStatement
#print FRegularity.PaperCompletion.thetaDen
#print FRegularity.PaperCompletion.thetaMap
#print FRegularity.PaperCompletion.StagePresentation
#print FRegularity.memTightClosure
#print FRegularity.IsTightClosureWitness
#print FRegularity.IsFrobeniusInverseLinear
#print FRegularity.HasPrimeFieldPresentation
#print FRegularity.WeakLocus.excellent
#print FRegularity.WeakLocus.geometricFormalFibers
#print FRegularity.WeakLocus.catenary
#print FRegularity.JointFailure
#print FRegularity.WitnessFailure
#print FRegularity.PaperAffine.InPlus
#print FRegularity.TightPlus.memPlus
#print FRegularity.PaperSplinter.Splinter
#print FRegularity.PaperAffine.AffineSeparation
#print FRegularity.PaperCompletion.hatIndex
#print FRegularity.PaperCompletion.stableOffset
#print FRegularity.PaperArtin.Poles
#print FRegularity.PaperArtin.point
#print FRegularity.PaperFree.signatureFour
#print FRegularity.PaperFree.splittingNumber
#print FRegularity.PaperFree.hkSequence
#print FRegularity.PaperFree.hkMultiplicity
#print FRegularity.PaperFree.relativeLength
#print FRegularity.PaperDual.SeriesCoordinates
#print FRegularity.PaperCompletion.hZero
#print FRegularity.PaperCompletion.parameters
#print FRegularity.PaperAudit.vertexLineIdeal
#print FRegularity.PaperSplinter.vertexPrime
#print FRegularity.InterpolationVertexCompletion
#print FRegularity.InterpolationClosedRing
#print FRegularity.PaperTests.IsTestExponent
#print FRegularity.PaperQuotientIso.cubicIdeal
#print FRegularity.FrobeniusSpace
#print FRegularity.frobeniusTestMap
#print FRegularity.PaperFree.lengthOneRatios
#print FRegularity.PaperFree.ExplicitPairs
#print FRegularity.PaperFree.hkRatio
#print FRegularity.PaperFree.hkRatios
#print FRegularity.PaperFree.HKData
#print FRegularity.PaperFree.SignatureStatement
#print FRegularity.PaperFree.SignatureData
#print FRegularity.PaperSplinter.GenericStalk
#print FRegularity.InterpolationParameterLocalization
#print FRegularity.InterpolationCoefficientFractionField
#print FRegularity.InterpolationCoefficientRing
#print FRegularity.interpolationVertexFiberIdeal
#print FRegularity.interpolationVertexWitness
#print FRegularity.interpolationVertexLargeGenerator
#print FRegularity.interpolationVertexParameter
#print FRegularity.interpolationCoefficientParameter
#print FRegularity.PaperModuleTests.ModuleTightClosureData
#print FRegularity.PaperModuleTests.MemModuleTightClosure
#print FRegularity.interpolationCoefficientPrime
#print FRegularity.InterpolationVertexRing
#print FRegularity.interpolationVertex
#print FRegularity.interpolationAlgebra
#print FRegularity.interpolationPiece
#print FRegularity.InterpolationRemainderIndex
#print FRegularity.WeakLocus.AffineFailure
#print FRegularity.PaperCharts.PuncturedLoci
#print FRegularity.PaperIntegral.cyclicMap
#print FRegularity.PaperIntegral.simultaneous
#print FRegularity.PaperIntegral.sectionMap
#print FRegularity.PaperIntegral.splitCoordinates
#print FRegularity.PaperTorus.LaurentSubalgebra
#print FRegularity.PaperFreeBasis.WeightIndex
#print FRegularity.PaperFreeBasis.letterDegree
#print FRegularity.PaperFreeBasis.basisVals
#print FRegularity.PaperAnti.localInverseFailure
#print FRegularity.PaperEpstein.onPrincipal
#print FRegularity.PaperEpstein.finitePrincipalLocallyTight
#print FRegularity.PaperEpstein.principalTightGenerators
#print FRegularity.PaperAnti.level
#print FRegularity.PaperAnti.inverseRing
#print FRegularity.PaperAnti.complement
#print FRegularity.PaperAnti.reflexivePower
#print FRegularity.PaperAnti.closedJ
#print FRegularity.PaperAnti.closedSmall
#print FRegularity.fiberIdeal
#print FRegularity.fiberSmallPolynomial
#print FRegularity.fiberLargePolynomial
#print FRegularity.fiberLargeGenerator
#print FRegularity.fiberSmallGenerator
#print FRegularity.interpolationDelta
#print FRegularity.interpolationWitness
#print FRegularity.interpolationIdeal
#print FRegularity.interpolationDifference
#print FRegularity.interpolationAdicIdeal
#print FRegularity.InterpolationGluing
#print FRegularity.InterpolationSaturation
#print FRegularity.PaperCM.vertexParameterSequence
#print FRegularity.PaperCM.polynomialParameters
#print FRegularity.PaperDual.Ordinary
#print FRegularity.pushF
#print FRegularity.PaperPrecision.affineLeast
#print FRegularity.PaperCanonicalIdeal.smallIdeal
#print FRegularity.tightClosureIdealPaper
#print FRegularity.frobeniusPower
#print FRegularity.PaperAnti.noTrivialPower
#print FRegularity.PaperAnti.noPrincipalPower
#print FRegularity.PaperAnti.powerFailure
#print FRegularity.PaperAnti.negativeSetup
#print FRegularity.PaperAnti.negativeLevels
#print FRegularity.PaperPresentation.sixVariableRelations
#print FRegularity.PaperPresentation.sixVariableIdeal
#print FRegularity.interpolationGenericParameter
#print FRegularity.WeakLocus.coeff
#print FRegularity.PaperMain.WitnessFailureAt
#print FRegularity.PaperMain.MarkedCubicAt
#print FRegularity.PaperMain.LinearCartierAt
#print FRegularity.PaperMain.OrdinarySplitsAt
#print FRegularity.PaperMain.LocalizedAt
#print FRegularity.PaperEpstein.sectionRestrict
#print FRegularity.PaperEpstein.affineTight
#print FRegularity.PaperEpstein.localAffineTight
#print FRegularity.PaperEpstein.PrincipalCoordinates
#print FRegularity.PaperEpstein.epsteinIdealSubfunctor
#print FRegularity.PaperEpstein.epsteinIdealSheaf
#print FRegularity.PaperEpstein.MarkedDefectLine
#print FRegularity.PaperSpecialFiber.GoodExponent
#print FRegularity.PaperSpecialFiber.SpecialGraded
#print FRegularity.PaperNinePointGeometry.edgePolynomial
#print FRegularity.PaperNinePointGeometry.edgeRoots
#print FRegularity.PaperNinePointGeometry.chartPointIdeal
#print FRegularity.PaperNinePointGeometry.edgeLine
#print FRegularity.PaperNinePointGeometry.pointIdeal
#print FRegularity.PaperNinePointGeometry.edgePoint
#print FRegularity.PaperNinePointGeometry.GeometricGenericField
#print FRegularity.PaperNinePointGeometry.geometricGenericParameter
#print FRegularity.PaperSpecialFiber.gradedReduction
#print FRegularity.PaperSpecialFiber.SpecialDenoms
#print FRegularity.PaperSpecialFiber.SpecialLocalized
#print FRegularity.PaperSpecialFiber.SpecialClosed
#print FRegularity.PaperSpecialFiber.closedReduction
#print FRegularity.PaperSpecialFiber.closedQuotientMk

-- Selected concrete theorem statements and the kernel's axiom reports.
#check FRegularity.counterexample
#print axioms FRegularity.counterexample
#check FRegularity.singleElementCounterexample
#print axioms FRegularity.singleElementCounterexample
#check FRegularity.affineStalkFailure
#print axioms FRegularity.affineStalkFailure
#check FRegularity.WeakLocus.affineQ6
#print axioms FRegularity.WeakLocus.affineQ6
#check FRegularity.Excellence.GBridge.excellentCounterexample_verified
#print axioms FRegularity.Excellence.GBridge.excellentCounterexample_verified
#check FRegularity.Excellence.GBridge.negativeWeakImpliesPure_verified
#print axioms FRegularity.Excellence.GBridge.negativeWeakImpliesPure_verified
#check FRegularity.Excellence.GBridge.negativeQ6_verified
#print axioms FRegularity.Excellence.GBridge.negativeQ6_verified
#check FRegularity.Excellence.GBridge.completedInterpolation_G_J2
#print axioms FRegularity.Excellence.GBridge.completedInterpolation_G_J2
#check FRegularity.TightPlus.plus_iff_absolute
#print axioms FRegularity.TightPlus.plus_iff_absolute
#check FRegularity.TightPlus.plus_iff_finite
#print axioms FRegularity.TightPlus.plus_iff_finite
#check FRegularity.TightPlus.laurent_obstruction
#print axioms FRegularity.TightPlus.laurent_obstruction
#check FRegularity.TightPlus.counterexample
#print axioms FRegularity.TightPlus.counterexample
#check FRegularity.PaperAffine.brenner83
#print axioms FRegularity.PaperAffine.brenner83
#check FRegularity.completedVertex_dimension
#print axioms FRegularity.completedVertex_dimension
#check FRegularity.completedVertex_counterexample
#print axioms FRegularity.completedVertex_counterexample
#check FRegularity.completedVertex_complete
#print axioms FRegularity.completedVertex_complete
#check FRegularity.PaperFree.completedVertex_normal
#print axioms FRegularity.PaperFree.completedVertex_normal
#check FRegularity.completedVertex_regularObstruction
#print axioms FRegularity.completedVertex_regularObstruction
#check FRegularity.PaperFree.completedVertex_quotient_exact
#print axioms FRegularity.PaperFree.completedVertex_quotient_exact
#check FRegularity.PaperFree.completedVertex_real_signature
#print axioms FRegularity.PaperFree.completedVertex_real_signature
#check FRegularity.PaperFree.completedVertex_hk_limit
#print axioms FRegularity.PaperFree.completedVertex_hk_limit
#check FRegularity.PaperFree.completedVertex_hk_gap
#print axioms FRegularity.PaperFree.completedVertex_hk_gap
#check FRegularity.PaperFree.completedVertex_real_PT73
#print axioms FRegularity.PaperFree.completedVertex_real_PT73
#check FRegularity.PaperFree.completedVertex_no_PT_pair
#print axioms FRegularity.PaperFree.completedVertex_no_PT_pair
#check FRegularity.PaperPrecision.closed_parameter_radical
#print axioms FRegularity.PaperPrecision.closed_parameter_radical
#check FRegularity.PaperPrecision.closed_separation_exact
#print axioms FRegularity.PaperPrecision.closed_separation_exact
#check FRegularity.PaperCompletion.strict_kernel_hat
#print axioms FRegularity.PaperCompletion.strict_kernel_hat
#check FRegularity.PaperCompletion.kernel_rate_hat
#print axioms FRegularity.PaperCompletion.kernel_rate_hat
#check FRegularity.interpolationClosedRing_failures
#print axioms FRegularity.interpolationClosedRing_failures
#check FRegularity.interpolationClosedRing_weaklyFRegular
#print axioms FRegularity.interpolationClosedRing_weaklyFRegular
#check FRegularity.interpolationClosedRing_notStrong
#print axioms FRegularity.interpolationClosedRing_notStrong
#check FRegularity.interpolationClosedRing_essFiniteType
#print axioms FRegularity.interpolationClosedRing_essFiniteType
#check FRegularity.finite_frobenius_interpolationVertexRing
#print axioms FRegularity.finite_frobenius_interpolationVertexRing
#check FRegularity.PaperSplinter.closed_dimension
#print axioms FRegularity.PaperSplinter.closed_dimension
#check FRegularity.PaperCM.closed_parameter_certificate
#print axioms FRegularity.PaperCM.closed_parameter_certificate
#check FRegularity.PaperEmbeddingDimension.closed_embeddingDimension
#print axioms FRegularity.PaperEmbeddingDimension.closed_embeddingDimension
#check FRegularity.PaperSplinter.vertexPrime_height
#print axioms FRegularity.PaperSplinter.vertexPrime_height
#check FRegularity.PaperQuotientIso.interpolation_closed_cubic_quotient
#print axioms FRegularity.PaperQuotientIso.interpolation_closed_cubic_quotient
#check FRegularity.PaperQuotientIso.interpolation_away_cubic_quotient
#print axioms FRegularity.PaperQuotientIso.interpolation_away_cubic_quotient
#check FRegularity.PaperQuotientIso.interpolation_stalk_cubic_quotient
#print axioms FRegularity.PaperQuotientIso.interpolation_stalk_cubic_quotient
#check FRegularity.PaperQuotientIso.interpolation_generic_cubic_quotient
#print axioms FRegularity.PaperQuotientIso.interpolation_generic_cubic_quotient
#check FRegularity.PaperEdge.interpolation_generic_algebra_exact
#print axioms FRegularity.PaperEdge.interpolation_generic_algebra_exact
set_option synthInstance.maxHeartbeats 200000 in
#check FRegularity.PaperEdge.interpolation_away_exact
#print axioms FRegularity.PaperEdge.interpolation_away_exact
set_option synthInstance.maxHeartbeats 200000 in
#check FRegularity.PaperEdge.interpolation_stalk_exact
#print axioms FRegularity.PaperEdge.interpolation_stalk_exact
#check FRegularity.interpolationIdeal_mem_iff_adapted
#print axioms FRegularity.interpolationIdeal_mem_iff_adapted
#check FRegularity.interpolationRemainder_rightInverse
#print axioms FRegularity.interpolationRemainder_rightInverse
#check FRegularity.interpolationRemainder_eq_zero_iff
#print axioms FRegularity.interpolationRemainder_eq_zero_iff
#check FRegularity.interpolationIntersection_mod_pow_iff
#print axioms FRegularity.interpolationIntersection_mod_pow_iff
#check FRegularity.interpolationSaturation
#print axioms FRegularity.interpolationSaturation
#check FRegularity.interpolationPiece_eq_six_pow
#print axioms FRegularity.interpolationPiece_eq_six_pow
#check FRegularity.PaperFreeBasis.interpolationPaperBasis
#print axioms FRegularity.PaperFreeBasis.interpolationPaperBasis
#check FRegularity.PaperFreeBasis.interpolationPaperBasis_apply
#print axioms FRegularity.PaperFreeBasis.interpolationPaperBasis_apply
#check FRegularity.PaperPresentation.sixVariablePresentation
#print axioms FRegularity.PaperPresentation.sixVariablePresentation
#check FRegularity.PaperReduction.delta_power_witness_localization
#print axioms FRegularity.PaperReduction.delta_power_witness_localization
#check FRegularity.PaperReduction.weaklyFRegular_of_graded_approximations
#print axioms FRegularity.PaperReduction.weaklyFRegular_of_graded_approximations
#check FRegularity.interpolation_exists_homogeneous_polynomial
#print axioms FRegularity.interpolation_exists_homogeneous_polynomial
#check FRegularity.PaperInterpolation.unique_solution
#print axioms FRegularity.PaperInterpolation.unique_solution
#check FRegularity.interpolation_row_dvd_of_coeff_zero
#print axioms FRegularity.interpolation_row_dvd_of_coeff_zero
#check FRegularity.PaperGeneric.finrank_genericFiberPiece
#print axioms FRegularity.PaperGeneric.finrank_genericFiberPiece
#check FRegularity.PaperGeneric.finrank_weightedEdgeSpace
#print axioms FRegularity.PaperGeneric.finrank_weightedEdgeSpace
#check FRegularity.PaperGeneric.weightedRestriction_surjective
#print axioms FRegularity.PaperGeneric.weightedRestriction_surjective
#check FRegularity.PaperGeneric.weightedRestriction_succ_ker
#print axioms FRegularity.PaperGeneric.weightedRestriction_succ_ker
#check FRegularity.PaperGeneric.zero_order_restriction_kernel
#print axioms FRegularity.PaperGeneric.zero_order_restriction_kernel
#check FRegularity.PaperGeneric.simultaneousQuotient_surjective
#print axioms FRegularity.PaperGeneric.simultaneousQuotient_surjective
#check FRegularity.PaperGeneric.finrank_simultaneousQuotient_target
#print axioms FRegularity.PaperGeneric.finrank_simultaneousQuotient_target
#check FRegularity.PaperGeneric.weightedEdgeLinearMap_surjective
#print axioms FRegularity.PaperGeneric.weightedEdgeLinearMap_surjective
#check FRegularity.PaperGeneric.finrank_weightedEdgeLinearMap_kernel
#print axioms FRegularity.PaperGeneric.finrank_weightedEdgeLinearMap_kernel
#check FRegularity.PaperGeneric.generic_descent_iff
#print axioms FRegularity.PaperGeneric.generic_descent_iff
#check FRegularity.fiber_final_inclusion
#print axioms FRegularity.fiber_final_inclusion
#check FRegularity.fiber_generic_piece_mem_frobeniusPower
#print axioms FRegularity.fiber_generic_piece_mem_frobeniusPower
#check FRegularity.fiber_generic_witness_mul_square_pow_mem
#print axioms FRegularity.fiber_generic_witness_mul_square_pow_mem
#check FRegularity.PaperPrecision.affineLeast_liminf
#print axioms FRegularity.PaperPrecision.affineLeast_liminf
#check FRegularity.PaperPrecision.affineLeast_integer
#print axioms FRegularity.PaperPrecision.affineLeast_integer
#check FRegularity.PaperAudit.vertex_compatible
#print axioms FRegularity.PaperAudit.vertex_compatible
#check FRegularity.PaperEpstein.no_compatible_tightClosure_sections
#print axioms FRegularity.PaperEpstein.no_compatible_tightClosure_sections
#check FRegularity.PaperQuotientIso.cubic_tight_defect_unique_scalar
#print axioms FRegularity.PaperQuotientIso.cubic_tight_defect_unique_scalar
#check FRegularity.PaperTests.closedRing_big_test_exact
#print axioms FRegularity.PaperTests.closedRing_big_test_exact
#check FRegularity.PaperTests.parameterLocalization_big_test_exact
#print axioms FRegularity.PaperTests.parameterLocalization_big_test_exact
#check FRegularity.PaperTests.lineStalk_big_test_exact
#print axioms FRegularity.PaperTests.lineStalk_big_test_exact
#check FRegularity.PaperTests.localized_finitistic_test_exact
#print axioms FRegularity.PaperTests.localized_finitistic_test_exact
#check FRegularity.PaperTests.parameterLocalization_finitistic_test_exact
#print axioms FRegularity.PaperTests.parameterLocalization_finitistic_test_exact
#check FRegularity.PaperTests.lineStalk_finitistic_test_exact
#print axioms FRegularity.PaperTests.lineStalk_finitistic_test_exact
#check FRegularity.PaperCharts.open_regular_away
#print axioms FRegularity.PaperCharts.open_regular_away
#check FRegularity.PaperTests.interpolationClosedRing_exact_traceSections
#print axioms FRegularity.PaperTests.interpolationClosedRing_exact_traceSections
#check FRegularity.PaperTests.closedRing_frobeniusQuotient_exact
#print axioms FRegularity.PaperTests.closedRing_frobeniusQuotient_exact
#check FRegularity.PaperFree.closedVertex_real_signature
#print axioms FRegularity.PaperFree.closedVertex_real_signature
#check FRegularity.PaperTests.fiberIdeal_testExponent_iff
#print axioms FRegularity.PaperTests.fiberIdeal_testExponent_iff
#check FRegularity.PaperTests.uniform_testExponent_iff
#print axioms FRegularity.PaperTests.uniform_testExponent_iff
#check FRegularity.PaperSplinter.three_dimensional_splinter
#print axioms FRegularity.PaperSplinter.three_dimensional_splinter
#check FRegularity.PaperCM.completed_parameter_certificate
#print axioms FRegularity.PaperCM.completed_parameter_certificate
#check FRegularity.completedVertex_weaklyFRegular
#print axioms FRegularity.completedVertex_weaklyFRegular
#check FRegularity.finite_frobenius_interpolationVertexCompletion
#print axioms FRegularity.finite_frobenius_interpolationVertexCompletion
#check FRegularity.PaperQuotientIso.completedVertex_cubic
#print axioms FRegularity.PaperQuotientIso.completedVertex_cubic
#check FRegularity.PaperFree.completedVertex_signatureFour
#print axioms FRegularity.PaperFree.completedVertex_signatureFour
#check FRegularity.PaperPrecision.affineLeast_completedClass
#print axioms FRegularity.PaperPrecision.affineLeast_completedClass
#check FRegularity.PaperPrecision.vertex_hatIndex_liminf
#print axioms FRegularity.PaperPrecision.vertex_hatIndex_liminf
#check FRegularity.PaperPrecision.vertex_hatIndex_superlinear
#print axioms FRegularity.PaperPrecision.vertex_hatIndex_superlinear
#check FRegularity.PaperArtin.completedVertex_artinian_obstruction
#print axioms FRegularity.PaperArtin.completedVertex_artinian_obstruction
#check FRegularity.PaperDual.exists_idealDual
#print axioms FRegularity.PaperDual.exists_idealDual
#check FRegularity.PaperDual.vertex_series_kernels
#print axioms FRegularity.PaperDual.vertex_series_kernels
#check FRegularity.PaperCompletion.thetaMap_mk
#print axioms FRegularity.PaperCompletion.thetaMap_mk
#check FRegularity.PaperCompletion.thetaMap_ker_image
#print axioms FRegularity.PaperCompletion.thetaMap_ker_image
#check FRegularity.PaperCompletion.thetaMap_isLeast
#print axioms FRegularity.PaperCompletion.thetaMap_isLeast
#check FRegularity.PaperDual.vertex_linear_canonical_kernels
#print axioms FRegularity.PaperDual.vertex_linear_canonical_kernels
#check FRegularity.PaperAffine.affine_separation
#print axioms FRegularity.PaperAffine.affine_separation
#check FRegularity.PaperAffine.affine_not_weak
#print axioms FRegularity.PaperAffine.affine_not_weak
#check FRegularity.PaperSplinter.closed_vertex_locus_exact
#print axioms FRegularity.PaperSplinter.closed_vertex_locus_exact
#check FRegularity.PaperSplinter.closed_vertex_strong_locus_exact
#print axioms FRegularity.PaperSplinter.closed_vertex_strong_locus_exact
#check FRegularity.PaperCharts.open_exact_loci
#print axioms FRegularity.PaperCharts.open_exact_loci
#check FRegularity.PaperSplinter.affine_open_dimension
#print axioms FRegularity.PaperSplinter.affine_open_dimension
#check FRegularity.PaperAnti.generic_vertex_inverse_nonNoetherian
#print axioms FRegularity.PaperAnti.generic_vertex_inverse_nonNoetherian
#check FRegularity.PaperAnti.generic_vertex_nonprincipal
#print axioms FRegularity.PaperAnti.generic_vertex_nonprincipal
#check FRegularity.PaperCanonicalIdeal.closedExplicitIdealDual
#print axioms FRegularity.PaperCanonicalIdeal.closedExplicitIdealDual
#check FRegularity.PaperCanonicalIdeal.genericExplicitIdealDual
#print axioms FRegularity.PaperCanonicalIdeal.genericExplicitIdealDual
#check FRegularity.PaperSplinter.closed_failure
#print axioms FRegularity.PaperSplinter.closed_failure
#check FRegularity.PaperSplinter.generic_dimension
#print axioms FRegularity.PaperSplinter.generic_dimension
#check FRegularity.PaperTests.closedRing_finitisticTestIdeal_eq_top
#print axioms FRegularity.PaperTests.closedRing_finitisticTestIdeal_eq_top
#check FRegularity.PaperTests.closedRing_finitisticTestIdeal_does_not_localize
#print axioms FRegularity.PaperTests.closedRing_finitisticTestIdeal_does_not_localize
#check FRegularity.PaperTests.closedRing_bigTestIntersection_ne_finitistic
#print axioms FRegularity.PaperTests.closedRing_bigTestIntersection_ne_finitistic
#check FRegularity.interpolationVertexWitness_ne_zero
#print axioms FRegularity.interpolationVertexWitness_ne_zero
#check FRegularity.PaperRegularQuotient.closed_regular_quotient
#print axioms FRegularity.PaperRegularQuotient.closed_regular_quotient
#check FRegularity.PaperSplinter.closed_normal_failure
#print axioms FRegularity.PaperSplinter.closed_normal_failure
#check FRegularity.PaperQuotientIso.cubic_tight_defect_all_scalars
#print axioms FRegularity.PaperQuotientIso.cubic_tight_defect_all_scalars
#check FRegularity.WeakLocus.tight_domain
#print axioms FRegularity.WeakLocus.tight_domain
#check FRegularity.PaperMonic.mem_goodExponents_iff
#print axioms FRegularity.PaperMonic.mem_goodExponents_iff
#check FRegularity.PaperMonic.quotientMonicBasis_apply
#print axioms FRegularity.PaperMonic.quotientMonicBasis_apply
#check FRegularity.PaperMonic.interpolationIdeal_zero_mem_iff_coeff
#print axioms FRegularity.PaperMonic.interpolationIdeal_zero_mem_iff_coeff
#check FRegularity.PaperResidues.localizedMonomialBasis_apply
#print axioms FRegularity.PaperResidues.localizedMonomialBasis_apply
#check FRegularity.PaperResidues.concreteTrace_eq_top_basis_coordinate
#print axioms FRegularity.PaperResidues.concreteTrace_eq_top_basis_coordinate
#check FRegularity.PaperResidues.concreteTrace_homogeneous
#print axioms FRegularity.PaperResidues.concreteTrace_homogeneous
#check FRegularity.PaperResidues.concreteTrace_zero_of_off_degree
#print axioms FRegularity.PaperResidues.concreteTrace_zero_of_off_degree
#check FRegularity.PaperFree.explicit_pairs
#print axioms FRegularity.PaperFree.explicit_pairs
#check FRegularity.PaperFree.ExplicitPairs.infimum
#print axioms FRegularity.PaperFree.ExplicitPairs.infimum
#check FRegularity.PaperFree.ExplicitPairs.length_one
#print axioms FRegularity.PaperFree.ExplicitPairs.length_one
#check FRegularity.PaperAnti.localize_dual
#print axioms FRegularity.PaperAnti.localize_dual
#check FRegularity.span_pair_pow_le_frobeniusPower
#print axioms FRegularity.span_pair_pow_le_frobeniusPower
#check FRegularity.PaperPrecision.graded_approximation_of_feasible_cut
#print axioms FRegularity.PaperPrecision.graded_approximation_of_feasible_cut
#check FRegularity.interpolation_weight_lower
#print axioms FRegularity.interpolation_weight_lower
#check FRegularity.interpolation_weight_pos
#print axioms FRegularity.interpolation_weight_pos
#check FRegularity.interpolation_row_compare_y
#print axioms FRegularity.interpolation_row_compare_y
#check FRegularity.interpolation_row_compare_z
#print axioms FRegularity.interpolation_row_compare_z
#check FRegularity.interpolation_weight_truncated_y
#print axioms FRegularity.interpolation_weight_truncated_y
#check FRegularity.interpolation_weight_truncated_z
#print axioms FRegularity.interpolation_weight_truncated_z
#check FRegularity.interpolation_coordinate_bounds
#print axioms FRegularity.interpolation_coordinate_bounds
#check FRegularity.interpolation_selected_rows_disjoint
#print axioms FRegularity.interpolation_selected_rows_disjoint
#check FRegularity.interpolationAlgebra_eq_adjoin
#print axioms FRegularity.interpolationAlgebra_eq_adjoin
#check FRegularity.PaperFree.closedVertex_hk_limit
#print axioms FRegularity.PaperFree.closedVertex_hk_limit
#check FRegularity.PaperFree.closedVertex_hk_gap
#print axioms FRegularity.PaperFree.closedVertex_hk_gap
#check FRegularity.PaperFree.closedVertex_hk_relative_gap_strictly_above_signature
#print axioms FRegularity.PaperFree.closedVertex_hk_relative_gap_strictly_above_signature
#check FRegularity.PaperTorus.large_crossed
#print axioms FRegularity.PaperTorus.large_crossed
#check FRegularity.PaperTorus.torusDenominator_eq_witness
#print axioms FRegularity.PaperTorus.torusDenominator_eq_witness
#check FRegularity.interpolationG_monotone
#print axioms FRegularity.interpolationG_monotone
#check FRegularity.interpolationG_at_cutoff
#print axioms FRegularity.interpolationG_at_cutoff
#check FRegularity.interpolation_step
#print axioms FRegularity.interpolation_step
#check FRegularity.PaperFree.closedVertex_signature_corollary
#print axioms FRegularity.PaperFree.closedVertex_signature_corollary
#check FRegularity.PaperFree.closedVertex_signature_data
#print axioms FRegularity.PaperFree.closedVertex_signature_data
#check FRegularity.PaperFree.closedVertex_length_one_infimum
#print axioms FRegularity.PaperFree.closedVertex_length_one_infimum
#check FRegularity.PaperAnti.closed_relative_canonical
#print axioms FRegularity.PaperAnti.closed_relative_canonical
#check FRegularity.PaperModuleTests.closedVertex_module_data
#print axioms FRegularity.PaperModuleTests.closedVertex_module_data
#check FRegularity.PaperModuleTests.closedVertex_moduleTightClosure_iff_mem
#print axioms FRegularity.PaperModuleTests.closedVertex_moduleTightClosure_iff_mem
#check FRegularity.PaperModuleTests.closedVertex_module_test_element
#print axioms FRegularity.PaperModuleTests.closedVertex_module_test_element
#check FRegularity.PaperIntegral.integral_rank
#print axioms FRegularity.PaperIntegral.integral_rank
#check FRegularity.PaperIntegral.twice_card_remainders
#print axioms FRegularity.PaperIntegral.twice_card_remainders
#check FRegularity.PaperSplinter.closed_splinter
#print axioms FRegularity.PaperSplinter.closed_splinter
#check FRegularity.PaperTests.compatible_bigTestIntersection
#print axioms FRegularity.PaperTests.compatible_bigTestIntersection
#check FRegularity.PaperTests.compatible_contains_distinguished_localization
#print axioms FRegularity.PaperTests.compatible_contains_distinguished_localization
#check FRegularity.PaperAnti.inverseRing_fg
#print axioms FRegularity.PaperAnti.inverseRing_fg
#check FRegularity.WeakLocus.onLine
#print axioms FRegularity.WeakLocus.onLine
#check FRegularity.WeakLocus.nonopen
#print axioms FRegularity.WeakLocus.nonopen
#check FRegularity.WeakLocus.affineCounterexample
#print axioms FRegularity.WeakLocus.affineCounterexample
#check FRegularity.PaperCharts.regular_away
#print axioms FRegularity.PaperCharts.regular_away
#check FRegularity.PaperSplinter.vertexPrime_dimension
#print axioms FRegularity.PaperSplinter.vertexPrime_dimension
#check FRegularity.PaperSplinter.splinter_iff_finite_surjective
#print axioms FRegularity.PaperSplinter.splinter_iff_finite_surjective
#check FRegularity.PaperIntegral.integral_split
#print axioms FRegularity.PaperIntegral.integral_split
#check FRegularity.PaperIntegral.tupleMap_bijective
#print axioms FRegularity.PaperIntegral.tupleMap_bijective
#check FRegularity.PaperAffine.affine_all_powers
#print axioms FRegularity.PaperAffine.affine_all_powers
#check FRegularity.PaperEpstein.interpolation_away_square_tight_membership
#print axioms FRegularity.PaperEpstein.interpolation_away_square_tight_membership
#check FRegularity.PaperEpstein.interpolation_no_compatible_principal_sections
#print axioms FRegularity.PaperEpstein.interpolation_no_compatible_principal_sections
#check FRegularity.PaperEpstein.exists_no_compatible_principal_sections
#print axioms FRegularity.PaperEpstein.exists_no_compatible_principal_sections
#check FRegularity.PaperEpstein.interpolation_principal_open_not_weak
#print axioms FRegularity.PaperEpstein.interpolation_principal_open_not_weak
#check FRegularity.PaperTorus.LaurentSubalgebra_eq_top
#print axioms FRegularity.PaperTorus.LaurentSubalgebra_eq_top
#check FRegularity.PaperFreeBasis.weightBasis
#print axioms FRegularity.PaperFreeBasis.weightBasis
#check FRegularity.PaperFreeBasis.weightBasis_apply
#print axioms FRegularity.PaperFreeBasis.weightBasis_apply
#check FRegularity.PaperAnti.horizontal_punctured
#print axioms FRegularity.PaperAnti.horizontal_punctured
#check FRegularity.PaperAnti.horizontal_obstruction
#print axioms FRegularity.PaperAnti.horizontal_obstruction
#check FRegularity.PaperAnti.closed_nonprincipal
#print axioms FRegularity.PaperAnti.closed_nonprincipal
#check FRegularity.PaperAnti.local_inverse_nonNoetherian
#print axioms FRegularity.PaperAnti.local_inverse_nonNoetherian
#check FRegularity.PaperEpstein.memTightClosure_of_finite_principal_clearing
#print axioms FRegularity.PaperEpstein.memTightClosure_of_finite_principal_clearing
#check FRegularity.PaperEpstein.memTightClosure_iff_finite_basicOpen
#print axioms FRegularity.PaperEpstein.memTightClosure_iff_finite_basicOpen
#check FRegularity.PaperEpstein.memTightClosure_iff_cover_by_principalTightGenerators
#print axioms FRegularity.PaperEpstein.memTightClosure_iff_cover_by_principalTightGenerators
#check FRegularity.PaperAnti.nonprincipal_reflexive
#print axioms FRegularity.PaperAnti.nonprincipal_reflexive
#check FRegularity.PaperAnti.inverse_power
#print axioms FRegularity.PaperAnti.inverse_power
#check FRegularity.PaperAnti.dual_complement
#print axioms FRegularity.PaperAnti.dual_complement
#check FRegularity.PaperAnti.double_dual
#print axioms FRegularity.PaperAnti.double_dual
#check FRegularity.PaperAffine.affine_components
#print axioms FRegularity.PaperAffine.affine_components
#check FRegularity.PaperAffine.laurent_components
#print axioms FRegularity.PaperAffine.laurent_components
#check FRegularity.PaperEpstein.basicOpen_cover_away_iff
#print axioms FRegularity.PaperEpstein.basicOpen_cover_away_iff
#check FRegularity.PaperEpstein.memTightClosure_iff_relative_finite_basicOpen
#print axioms FRegularity.PaperEpstein.memTightClosure_iff_relative_finite_basicOpen
#check FRegularity.PaperEpstein.memTightClosure_iff_cover_by_relativeTightGenerators
#print axioms FRegularity.PaperEpstein.memTightClosure_iff_cover_by_relativeTightGenerators
#check FRegularity.PaperEpstein.memTightClosure_map_ringEquiv_iff
#print axioms FRegularity.PaperEpstein.memTightClosure_map_ringEquiv_iff
#check FRegularity.PaperAnti.closed_not_QGorenstein
#print axioms FRegularity.PaperAnti.closed_not_QGorenstein
#check FRegularity.PaperAnti.closed_anti_puncture
#print axioms FRegularity.PaperAnti.closed_anti_puncture
#check FRegularity.PaperAnti.closed_canonical
#print axioms FRegularity.PaperAnti.closed_canonical
#check FRegularity.PaperAnti.closed_anti_ideal
#print axioms FRegularity.PaperAnti.closed_anti_ideal
#check FRegularity.PaperAnti.closed_inverse_ring_mem
#print axioms FRegularity.PaperAnti.closed_inverse_ring_mem
#check FRegularity.PaperAnti.closed_canonical_nonprincipal
#print axioms FRegularity.PaperAnti.closed_canonical_nonprincipal
#check FRegularity.PaperAnti.closed_anticanonical_nonprincipal
#print axioms FRegularity.PaperAnti.closed_anticanonical_nonprincipal
#check FRegularity.PaperAnti.natural_double_dual
#print axioms FRegularity.PaperAnti.natural_double_dual
#check FRegularity.PaperAnti.level_periodic
#print axioms FRegularity.PaperAnti.level_periodic
#check FRegularity.PaperInterpolation.homogeneous_polynomial
#print axioms FRegularity.PaperInterpolation.homogeneous_polynomial
#check FRegularity.interpolation_row_dvd
#print axioms FRegularity.interpolation_row_dvd
#check FRegularity.PaperAnti.closed_inverse_power
#print axioms FRegularity.PaperAnti.closed_inverse_power
#check FRegularity.PaperAnti.closed_negative_levels
#print axioms FRegularity.PaperAnti.closed_negative_levels
#check FRegularity.PaperAnti.closed_setup
#print axioms FRegularity.PaperAnti.closed_setup
#check FRegularity.PaperAudit.fiber_one_mul_witness_pow
#print axioms FRegularity.PaperAudit.fiber_one_mul_witness_pow
#check FRegularity.PaperAudit.fiber_ker_mul_witness_pow
#print axioms FRegularity.PaperAudit.fiber_ker_mul_witness_pow
#check FRegularity.PaperAudit.fiber_ker_pow_mem_clear
#print axioms FRegularity.PaperAudit.fiber_ker_pow_mem_clear
#check FRegularity.PaperAudit.vertex_p_pow_mem_clear
#print axioms FRegularity.PaperAudit.vertex_p_pow_mem_clear
#check FRegularity.interpolationAlgebra_clear_parameter
#print axioms FRegularity.interpolationAlgebra_clear_parameter
#check FRegularity.PaperAudit.generic_positive_mul_square
#print axioms FRegularity.PaperAudit.generic_positive_mul_square
#check FRegularity.PaperAudit.interpolation_generic_containments
#print axioms FRegularity.PaperAudit.interpolation_generic_containments
#check FRegularity.interpolationClosedRing_excellent
#print axioms FRegularity.interpolationClosedRing_excellent
#check FRegularity.PaperMain.closed_vertex_main
#print axioms FRegularity.PaperMain.closed_vertex_main
#check FRegularity.PaperMain.closed_vertex_cartier
#print axioms FRegularity.PaperMain.closed_vertex_cartier
#check FRegularity.PaperMain.closed_vertex_frobenius_splits
#print axioms FRegularity.PaperMain.closed_vertex_frobenius_splits
#check FRegularity.PaperLiteralStructure.large_algebraicIndependent
#print axioms FRegularity.PaperLiteralStructure.large_algebraicIndependent
#check FRegularity.PaperLiteralStructure.graded_cubic_quotient_isLocalRing
#print axioms FRegularity.PaperLiteralStructure.graded_cubic_quotient_isLocalRing
#check FRegularity.Excellence.GBridge.excellent_of_finite_frobenius_of_universalCatenary
#print axioms FRegularity.Excellence.GBridge.excellent_of_finite_frobenius_of_universalCatenary
#check FRegularity.PaperEpstein.sectionRestrict_comp_apply
#print axioms FRegularity.PaperEpstein.sectionRestrict_comp_apply
#check FRegularity.PaperEpstein.affineTight_restrict
#print axioms FRegularity.PaperEpstein.affineTight_restrict
#check FRegularity.PaperEpstein.localAffineTight_restrict
#print axioms FRegularity.PaperEpstein.localAffineTight_restrict
#check FRegularity.PaperEpstein.affineTight_basicOpen_iff
#print axioms FRegularity.PaperEpstein.affineTight_basicOpen_iff
#check FRegularity.PaperEpstein.localAffineTight_iff_affineTight
#print axioms FRegularity.PaperEpstein.localAffineTight_iff_affineTight
#check FRegularity.PaperEpstein.no_idealSheafData_of_basicOpen_mismatch
#print axioms FRegularity.PaperEpstein.no_idealSheafData_of_basicOpen_mismatch
#check FRegularity.PaperEpstein.no_idealSheafData_in_ring_coordinates
#print axioms FRegularity.PaperEpstein.no_idealSheafData_in_ring_coordinates
#check FRegularity.PaperEpstein.no_idealSheafData_with_tight_section_predicates
#print axioms FRegularity.PaperEpstein.no_idealSheafData_with_tight_section_predicates
#check FRegularity.PaperEpstein.no_idealSheafData_with_intrinsic_tight_sections
#print axioms FRegularity.PaperEpstein.no_idealSheafData_with_intrinsic_tight_sections
#check FRegularity.PaperEpstein.principalCoordinatesSpec
#print axioms FRegularity.PaperEpstein.principalCoordinatesSpec
#check FRegularity.PaperEpstein.localAffineTightIdeal
#print axioms FRegularity.PaperEpstein.localAffineTightIdeal
#check FRegularity.PaperEpstein.epsteinIdealSubfunctor_isSheaf
#print axioms FRegularity.PaperEpstein.epsteinIdealSubfunctor_isSheaf
#check FRegularity.PaperEpstein.epsteinIdealSheaf
#print axioms FRegularity.PaperEpstein.epsteinIdealSheaf
#check FRegularity.PaperEpstein.epsteinIdealSubfunctor_affine_sections
#print axioms FRegularity.PaperEpstein.epsteinIdealSubfunctor_affine_sections
#check FRegularity.PaperEpstein.spec_open_expChar
#print axioms FRegularity.PaperEpstein.spec_open_expChar
#check FRegularity.PaperEpstein.no_idealSheafData_represents_epstein_subfunctor
#print axioms FRegularity.PaperEpstein.no_idealSheafData_represents_epstein_subfunctor
#check FRegularity.PaperEpstein.interpolation_epstein_ideal_subsheaf_not_quasiCoherent
#print axioms FRegularity.PaperEpstein.interpolation_epstein_ideal_subsheaf_not_quasiCoherent
#check FRegularity.PaperEpstein.markedDefectLine_of_data
#print axioms FRegularity.PaperEpstein.markedDefectLine_of_data
#check FRegularity.PaperEpstein.interpolation_away_defect_line
#print axioms FRegularity.PaperEpstein.interpolation_away_defect_line
#check FRegularity.PaperSpecialFiber.mem_zero_iff_support
#print axioms FRegularity.PaperSpecialFiber.mem_zero_iff_support
#check FRegularity.PaperSpecialFiber.stronglyFRegular_specialGraded
#print axioms FRegularity.PaperSpecialFiber.stronglyFRegular_specialGraded
#check FRegularity.PaperSpecialFiber.parameterReduction_lifts_monomial
#print axioms FRegularity.PaperSpecialFiber.parameterReduction_lifts_monomial
#check FRegularity.PaperNinePointGeometry.mem_edgeRoots
#print axioms FRegularity.PaperNinePointGeometry.mem_edgeRoots
#check FRegularity.PaperNinePointGeometry.edgeRoots_card
#print axioms FRegularity.PaperNinePointGeometry.edgeRoots_card
#check FRegularity.PaperNinePointGeometry.edgeChartEquiv
#print axioms FRegularity.PaperNinePointGeometry.edgeChartEquiv
#check FRegularity.PaperNinePointGeometry.edgeCubic_factor
#print axioms FRegularity.PaperNinePointGeometry.edgeCubic_factor
#check FRegularity.PaperNinePointGeometry.edge_power_points
#print axioms FRegularity.PaperNinePointGeometry.edge_power_points
#check FRegularity.PaperNinePointGeometry.piece_iff_point_powers
#print axioms FRegularity.PaperNinePointGeometry.piece_iff_point_powers
#check FRegularity.PaperNinePointGeometry.edgePoint_coordinates
#print axioms FRegularity.PaperNinePointGeometry.edgePoint_coordinates
#check FRegularity.PaperNinePointGeometry.edgePoint_projectively_distinct
#print axioms FRegularity.PaperNinePointGeometry.edgePoint_projectively_distinct
#check FRegularity.PaperNinePointGeometry.edgePoint_exhausts
#print axioms FRegularity.PaperNinePointGeometry.edgePoint_exhausts
#check FRegularity.PaperNinePointGeometry.generic_edgePoint_index_card
#print axioms FRegularity.PaperNinePointGeometry.generic_edgePoint_index_card
#check FRegularity.PaperNinePointGeometry.generic_piece_iff_nine_point_powers
#print axioms FRegularity.PaperNinePointGeometry.generic_piece_iff_nine_point_powers
#check FRegularity.interpolationClosedRing_nonmem
#print axioms FRegularity.interpolationClosedRing_nonmem
#check FRegularity.interpolationClosedRing_pow_mul_mem_frobeniusPower
#print axioms FRegularity.interpolationClosedRing_pow_mul_mem_frobeniusPower
#check FRegularity.PaperEdge.interpolation_away_square_nonmem
#print axioms FRegularity.PaperEdge.interpolation_away_square_nonmem
#check FRegularity.PaperEdge.interpolation_stalk_square_nonmem
#print axioms FRegularity.PaperEdge.interpolation_stalk_square_nonmem
#check FRegularity.PaperSpecialFiber.coefficientAug_parameter
#print axioms FRegularity.PaperSpecialFiber.coefficientAug_parameter
#check FRegularity.PaperSpecialFiber.gradedReduction_apply
#print axioms FRegularity.PaperSpecialFiber.gradedReduction_apply
#check FRegularity.PaperSpecialFiber.gradedReduction_surjective
#print axioms FRegularity.PaperSpecialFiber.gradedReduction_surjective
#check FRegularity.PaperSpecialFiber.gradedReduction_ker
#print axioms FRegularity.PaperSpecialFiber.gradedReduction_ker
#check FRegularity.PaperSpecialFiber.gradedQuotientEquiv
#print axioms FRegularity.PaperSpecialFiber.gradedQuotientEquiv
#check FRegularity.PaperSpecialFiber.gradedQuotientEquiv_mk
#print axioms FRegularity.PaperSpecialFiber.gradedQuotientEquiv_mk
#check FRegularity.PaperSpecialFiber.gradedReduction_mem_vertex
#print axioms FRegularity.PaperSpecialFiber.gradedReduction_mem_vertex
#check FRegularity.PaperSpecialFiber.specialDenoms_eq_vertex
#print axioms FRegularity.PaperSpecialFiber.specialDenoms_eq_vertex
#check FRegularity.PaperSpecialFiber.specialLocalized_isLocalizationAtVertex
#print axioms FRegularity.PaperSpecialFiber.specialLocalized_isLocalizationAtVertex
#check FRegularity.PaperSpecialFiber.closedReduction_on_algebraMap
#print axioms FRegularity.PaperSpecialFiber.closedReduction_on_algebraMap
#check FRegularity.PaperSpecialFiber.closedReduction_surjective
#print axioms FRegularity.PaperSpecialFiber.closedReduction_surjective
#check FRegularity.PaperSpecialFiber.closedReduction_ker
#print axioms FRegularity.PaperSpecialFiber.closedReduction_ker
#check FRegularity.PaperSpecialFiber.closedSpecialFiberEquiv
#print axioms FRegularity.PaperSpecialFiber.closedSpecialFiberEquiv
#check FRegularity.PaperSpecialFiber.closedSpecialFiberEquiv_mk
#print axioms FRegularity.PaperSpecialFiber.closedSpecialFiberEquiv_mk
#check FRegularity.PaperSpecialFiber.closedSpecialFiberEquiv_on_algebraMap
#print axioms FRegularity.PaperSpecialFiber.closedSpecialFiberEquiv_on_algebraMap
#check FRegularity.PaperSpecialFiber.stronglyFRegular_closedSpecialFiber
#print axioms FRegularity.PaperSpecialFiber.stronglyFRegular_closedSpecialFiber
#check FRegularity.PaperSpecialFiber.closedSpecialFiber_jump
#print axioms FRegularity.PaperSpecialFiber.closedSpecialFiber_jump
