import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import LiftingProblem.FEdgeDecomposition
import LiftingProblem.FEdgeForms
import LiftingProblem.FEssentialType
import LiftingProblem.FExcellent
import LiftingProblem.FFiniteType
import LiftingProblem.FGenericFiberComplete
import LiftingProblem.FGenericFiberContainment
import LiftingProblem.FGenericFiberCoordinates
import LiftingProblem.FGenericFiberCorrection
import LiftingProblem.FGenericFiberGenerators
import LiftingProblem.FGenericFiberLifting
import LiftingProblem.FGenericFiberPiece
import LiftingProblem.FGenericFiberQuotientArithmetic
import LiftingProblem.FGenericFiberQuotientStable
import LiftingProblem.FGenericFiberRestrictionKernel
import LiftingProblem.FGenericFiberSimultaneousEdges
import LiftingProblem.FGenericFiberSimultaneousLift
import LiftingProblem.FGenericFiberStep
import LiftingProblem.FGenericFiberWitness
import LiftingProblem.FInterpolationIntersection
import LiftingProblem.FInterpolationIntersectionBasis
import LiftingProblem.FInterpolationIntersectionSaturation
import LiftingProblem.FInterpolationMatrix
import LiftingProblem.FInterpolationMatrixGeometry
import LiftingProblem.FInterpolationMatrixSystem
import LiftingProblem.FInterpolationPolynomial
import LiftingProblem.FInterpolationPolynomialFinal
import LiftingProblem.FInterpolationPolynomialFinalGeneric
import LiftingProblem.FInterpolationPolynomialFinalGenericContainment
import LiftingProblem.FInterpolationPolynomialFinalGenericField
import LiftingProblem.FInterpolationPolynomialFinalGenericWitness
import LiftingProblem.FInterpolationPolynomialFinalLocalization
import LiftingProblem.FInterpolationPolynomialGate
import LiftingProblem.FInterpolationPolynomialGeometry
import LiftingProblem.FInterpolationPolynomialGrading
import LiftingProblem.FInterpolationPolynomialHomogeneous
import LiftingProblem.FInterpolationPolynomialLocalized
import LiftingProblem.FInterpolationPolynomialMultiplier
import LiftingProblem.FInterpolationPolynomialQuotient
import LiftingProblem.FInterpolationPolynomialRow
import LiftingProblem.FInterpolationPolynomialTrace
import LiftingProblem.FInterpolationRow
import LiftingProblem.FInterpolationValues
import LiftingProblem.FInterpolationWeights
import LiftingProblem.FNonmembership
import LiftingProblem.FNonmembershipBoundary
import LiftingProblem.FNonmembershipGrading
import LiftingProblem.FPolynomialTrace
import LiftingProblem.FPolynomialTraceAway
import LiftingProblem.FPolynomialTraceAwayConcrete
import LiftingProblem.FPolynomialTraceAwayFinite
import LiftingProblem.FPolynomialTraceAwayLocalized
import LiftingProblem.FPolynomialTraceInterpolation
import LiftingProblem.FPolynomialTraceInterpolationCoefficients
import LiftingProblem.FPolynomialTraceLocalization
import LiftingProblem.FPolynomialTraceLocalizationTarget
import LiftingProblem.FPurity
import LiftingProblem.FRegPaperActualDefect
import LiftingProblem.FRegPaperAffine
import LiftingProblem.FRegPaperAffineAllQ
import LiftingProblem.FRegPaperAffineClass
import LiftingProblem.FRegPaperAffineComponents
import LiftingProblem.FRegPaperAffineDimension
import LiftingProblem.FRegPaperAffineGlobal
import LiftingProblem.FRegPaperAffineLeast
import LiftingProblem.FRegPaperAffineRate
import LiftingProblem.FRegPaperAntiAlgebra
import LiftingProblem.FRegPaperAntiCanonical
import LiftingProblem.FRegPaperAntiClosedDual
import LiftingProblem.FRegPaperAntiEdges
import LiftingProblem.FRegPaperAntiHorizontal
import LiftingProblem.FRegPaperAntiLevel
import LiftingProblem.FRegPaperAntiLocalization
import LiftingProblem.FRegPaperAntiObstruction
import LiftingProblem.FRegPaperAntiPeriodicity
import LiftingProblem.FRegPaperAntiReflexive
import LiftingProblem.FRegPaperAntiRelativeDual
import LiftingProblem.FRegPaperArtin
import LiftingProblem.FRegPaperArtinCore
import LiftingProblem.FRegPaperArtinTransfer
import LiftingProblem.FRegPaperAudit
import LiftingProblem.FRegPaperCM
import LiftingProblem.FRegPaperCanonicalApplication
import LiftingProblem.FRegPaperCanonicalBasis
import LiftingProblem.FRegPaperCanonicalGenericBasis
import LiftingProblem.FRegPaperCanonicalKernels
import LiftingProblem.FRegPaperCanonicalModel
import LiftingProblem.FRegPaperCanonicalPairing
import LiftingProblem.FRegPaperChartCriterion
import LiftingProblem.FRegPaperChartJets
import LiftingProblem.FRegPaperClosedFiberIndependence
import LiftingProblem.FRegPaperClosedFiberSpan
import LiftingProblem.FRegPaperClosedHilbertKunz
import LiftingProblem.FRegPaperClosedInfimum
import LiftingProblem.FRegPaperClosedSlice
import LiftingProblem.FRegPaperClosure
import LiftingProblem.FRegPaperCompatibility
import LiftingProblem.FRegPaperCompletedCM
import LiftingProblem.FRegPaperCompletedCubic
import LiftingProblem.FRegPaperCompletedDimension
import LiftingProblem.FRegPaperCompletedDomain
import LiftingProblem.FRegPaperCompletedFrames
import LiftingProblem.FRegPaperCompletedFreeRank
import LiftingProblem.FRegPaperCompletedParameters
import LiftingProblem.FRegPaperCompletedSignature
import LiftingProblem.FRegPaperCompletedWeak
import LiftingProblem.FRegPaperCompletedWitness
import LiftingProblem.FRegPaperCompletion
import LiftingProblem.FRegPaperContinuousDual
import LiftingProblem.FRegPaperCubicDefect
import LiftingProblem.FRegPaperCubicIso
import LiftingProblem.FRegPaperCubicIsoClosed
import LiftingProblem.FRegPaperCubicIsoConcrete
import LiftingProblem.FRegPaperCubicLift
import LiftingProblem.FRegPaperCubicParameter
import LiftingProblem.FRegPaperCubicSection
import LiftingProblem.FRegPaperCutBounds
import LiftingProblem.FRegPaperDualFrame
import LiftingProblem.FRegPaperEdge
import LiftingProblem.FRegPaperEmbeddingDimension
import LiftingProblem.FRegPaperEpsteinAffineCover
import LiftingProblem.FRegPaperEpsteinGluing
import LiftingProblem.FRegPaperEpsteinNoncoherence
import LiftingProblem.FRegPaperEpsteinPrincipal
import LiftingProblem.FRegPaperEpsteinRelative
import LiftingProblem.FRegPaperEpsteinScheme
import LiftingProblem.FRegPaperEpsteinSections
import LiftingProblem.FRegPaperEpsteinSubsheaf
import LiftingProblem.FRegPaperFixedTestExponent
import LiftingProblem.FRegPaperFrameEstimate
import LiftingProblem.FRegPaperFreeBasis
import LiftingProblem.FRegPaperFrobeniusCompletion
import LiftingProblem.FRegPaperFrobeniusDomain
import LiftingProblem.FRegPaperGApplications
import LiftingProblem.FRegPaperGBridge
import LiftingProblem.FRegPaperGCompletion
import LiftingProblem.FRegPaperGenericDescent
import LiftingProblem.FRegPaperGenericEdgeKernel
import LiftingProblem.FRegPaperGenericEdgeLinear
import LiftingProblem.FRegPaperGenericEdges
import LiftingProblem.FRegPaperGenericHeight
import LiftingProblem.FRegPaperGenericLocalizations
import LiftingProblem.FRegPaperGenericOpenCharts
import LiftingProblem.FRegPaperGenericPositive
import LiftingProblem.FRegPaperGenericQuotientDimensions
import LiftingProblem.FRegPaperGenericVDimensions
import LiftingProblem.FRegPaperGradedApproximation
import LiftingProblem.FRegPaperGradedCubicQuotient
import LiftingProblem.FRegPaperGradedDomain
import LiftingProblem.FRegPaperHilbertKunzBounds
import LiftingProblem.FRegPaperHilbertKunzGrowth
import LiftingProblem.FRegPaperHilbertKunzLimit
import LiftingProblem.FRegPaperHilbertKunzRecurrence
import LiftingProblem.FRegPaperIdealDual
import LiftingProblem.FRegPaperIntegralRank
import LiftingProblem.FRegPaperIntegralSplit
import LiftingProblem.FRegPaperInterpolation
import LiftingProblem.FRegPaperInverseCompletion
import LiftingProblem.FRegPaperKernelRate
import LiftingProblem.FRegPaperKunzCatenary
import LiftingProblem.FRegPaperLengthOne
import LiftingProblem.FRegPaperLiteralStructure
import LiftingProblem.FRegPaperLocalLocus
import LiftingProblem.FRegPaperLocalPowerMaps
import LiftingProblem.FRegPaperLocalize
import LiftingProblem.FRegPaperLocalizedClosure
import LiftingProblem.FRegPaperLocalizedDenominators
import LiftingProblem.FRegPaperLocalizedResidueBasis
import LiftingProblem.FRegPaperLocalizedSquareNonmembership
import LiftingProblem.FRegPaperMain
import LiftingProblem.FRegPaperModuleTightClosure
import LiftingProblem.FRegPaperMonicBasis
import LiftingProblem.FRegPaperMonicCoefficients
import LiftingProblem.FRegPaperMonomialDimensions
import LiftingProblem.FRegPaperNinePointGeometry
import LiftingProblem.FRegPaperOpenLoci
import LiftingProblem.FRegPaperParameterBaseChange
import LiftingProblem.FRegPaperParameterCompletion
import LiftingProblem.FRegPaperParameterExchange
import LiftingProblem.FRegPaperParameterResidue
import LiftingProblem.FRegPaperParameterStages
import LiftingProblem.FRegPaperParameters
import LiftingProblem.FRegPaperPolstraTucker
import LiftingProblem.FRegPaperPowerSeries
import LiftingProblem.FRegPaperPrecisionRate
import LiftingProblem.FRegPaperPresentation
import LiftingProblem.FRegPaperPrimeResidue
import LiftingProblem.FRegPaperQuotient
import LiftingProblem.FRegPaperRatioBound
import LiftingProblem.FRegPaperRealRates
import LiftingProblem.FRegPaperRealVertexRates
import LiftingProblem.FRegPaperReduction
import LiftingProblem.FRegPaperRegularAwayCharts
import LiftingProblem.FRegPaperRegularQuotient
import LiftingProblem.FRegPaperSection
import LiftingProblem.FRegPaperSeriesBase
import LiftingProblem.FRegPaperSeriesCanonical
import LiftingProblem.FRegPaperSixVariablePresentation
import LiftingProblem.FRegPaperSlices
import LiftingProblem.FRegPaperSpecialFiberClosed
import LiftingProblem.FRegPaperSpecialFiberLift
import LiftingProblem.FRegPaperSpecialFiberStrong
import LiftingProblem.FRegPaperSplinter
import LiftingProblem.FRegPaperSplinterNormal
import LiftingProblem.FRegPaperTestCoefficientExpansion
import LiftingProblem.FRegPaperTestCoefficients
import LiftingProblem.FRegPaperTestExponentCriterion
import LiftingProblem.FRegPaperTestExponentExample
import LiftingProblem.FRegPaperTestGenerators
import LiftingProblem.FRegPaperTestIdealFinitistic
import LiftingProblem.FRegPaperTestIdealIdentities
import LiftingProblem.FRegPaperTestRank
import LiftingProblem.FRegPaperTestRankExact
import LiftingProblem.FRegPaperTestSharpThreshold
import LiftingProblem.FRegPaperTests
import LiftingProblem.FRegPaperTestsExact
import LiftingProblem.FRegPaperThetaMap
import LiftingProblem.FRegPaperTorus
import LiftingProblem.FRegPaperTorusCoordinates
import LiftingProblem.FRegPaperTraceFree
import LiftingProblem.FRegPaperTwistCompletion
import LiftingProblem.FRegPaperTwistLocalization
import LiftingProblem.FRegPaperVertexCanonical
import LiftingProblem.FRegPaperVertexRate
import LiftingProblem.FRegPaperVertexTheta
import LiftingProblem.FRegPaperWeightBasis
import LiftingProblem.FRegPaperWeightedEdgeDimensions
import LiftingProblem.FRegularCriterion
import LiftingProblem.FRegularStrong
import LiftingProblem.FRegularWeak
import LiftingProblem.FRegularity
import LiftingProblem.FSixArithmetic
import LiftingProblem.FSixGenerators
import LiftingProblem.LCWeak1ad3
import LiftingProblem.TightPlusAffine
import LiftingProblem.TightPlusEdges
import LiftingProblem.TightPlusFinite
import LiftingProblem.TightPlusIntegral
import LiftingProblem.TightPlusLifts
import LiftingProblem.TightPlusUnit
import LiftingProblem.TightSingle
import LiftingProblem.Upstream.AdicNoetherian
import LiftingProblem.WeakFLocus1ad3
import LiftingProblem.WeakFLocusAffine1ad3
import LiftingProblem.WeakFLocusBase1ad3
import LiftingProblem.WeakFLocusHochster1ad3
import LiftingProblem.WeakFLocusLine1ad3
import LiftingProblem.WeakFLocusTensor1ad3
import LiftingProblem.WeakFLocusTrace1ad3
import LiftingProblem.WeakFLocusVertex1ad3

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
    `LiftingProblem.FEdgeDecomposition,
    `LiftingProblem.FEdgeForms,
    `LiftingProblem.FEssentialType,
    `LiftingProblem.FExcellent,
    `LiftingProblem.FFiniteType,
    `LiftingProblem.FGenericFiberComplete,
    `LiftingProblem.FGenericFiberContainment,
    `LiftingProblem.FGenericFiberCoordinates,
    `LiftingProblem.FGenericFiberCorrection,
    `LiftingProblem.FGenericFiberGenerators,
    `LiftingProblem.FGenericFiberLifting,
    `LiftingProblem.FGenericFiberPiece,
    `LiftingProblem.FGenericFiberQuotientArithmetic,
    `LiftingProblem.FGenericFiberQuotientStable,
    `LiftingProblem.FGenericFiberRestrictionKernel,
    `LiftingProblem.FGenericFiberSimultaneousEdges,
    `LiftingProblem.FGenericFiberSimultaneousLift,
    `LiftingProblem.FGenericFiberStep,
    `LiftingProblem.FGenericFiberWitness,
    `LiftingProblem.FInterpolationIntersection,
    `LiftingProblem.FInterpolationIntersectionBasis,
    `LiftingProblem.FInterpolationIntersectionSaturation,
    `LiftingProblem.FInterpolationMatrix,
    `LiftingProblem.FInterpolationMatrixGeometry,
    `LiftingProblem.FInterpolationMatrixSystem,
    `LiftingProblem.FInterpolationPolynomial,
    `LiftingProblem.FInterpolationPolynomialFinal,
    `LiftingProblem.FInterpolationPolynomialFinalGeneric,
    `LiftingProblem.FInterpolationPolynomialFinalGenericContainment,
    `LiftingProblem.FInterpolationPolynomialFinalGenericField,
    `LiftingProblem.FInterpolationPolynomialFinalGenericWitness,
    `LiftingProblem.FInterpolationPolynomialFinalLocalization,
    `LiftingProblem.FInterpolationPolynomialGate,
    `LiftingProblem.FInterpolationPolynomialGeometry,
    `LiftingProblem.FInterpolationPolynomialGrading,
    `LiftingProblem.FInterpolationPolynomialHomogeneous,
    `LiftingProblem.FInterpolationPolynomialLocalized,
    `LiftingProblem.FInterpolationPolynomialMultiplier,
    `LiftingProblem.FInterpolationPolynomialQuotient,
    `LiftingProblem.FInterpolationPolynomialRow,
    `LiftingProblem.FInterpolationPolynomialTrace,
    `LiftingProblem.FInterpolationRow,
    `LiftingProblem.FInterpolationValues,
    `LiftingProblem.FInterpolationWeights,
    `LiftingProblem.FNonmembership,
    `LiftingProblem.FNonmembershipBoundary,
    `LiftingProblem.FNonmembershipGrading,
    `LiftingProblem.FPolynomialTrace,
    `LiftingProblem.FPolynomialTraceAway,
    `LiftingProblem.FPolynomialTraceAwayConcrete,
    `LiftingProblem.FPolynomialTraceAwayFinite,
    `LiftingProblem.FPolynomialTraceAwayLocalized,
    `LiftingProblem.FPolynomialTraceInterpolation,
    `LiftingProblem.FPolynomialTraceInterpolationCoefficients,
    `LiftingProblem.FPolynomialTraceLocalization,
    `LiftingProblem.FPolynomialTraceLocalizationTarget,
    `LiftingProblem.FPurity,
    `LiftingProblem.FRegPaperActualDefect,
    `LiftingProblem.FRegPaperAffine,
    `LiftingProblem.FRegPaperAffineAllQ,
    `LiftingProblem.FRegPaperAffineClass,
    `LiftingProblem.FRegPaperAffineComponents,
    `LiftingProblem.FRegPaperAffineDimension,
    `LiftingProblem.FRegPaperAffineGlobal,
    `LiftingProblem.FRegPaperAffineLeast,
    `LiftingProblem.FRegPaperAffineRate,
    `LiftingProblem.FRegPaperAntiAlgebra,
    `LiftingProblem.FRegPaperAntiCanonical,
    `LiftingProblem.FRegPaperAntiClosedDual,
    `LiftingProblem.FRegPaperAntiEdges,
    `LiftingProblem.FRegPaperAntiHorizontal,
    `LiftingProblem.FRegPaperAntiLevel,
    `LiftingProblem.FRegPaperAntiLocalization,
    `LiftingProblem.FRegPaperAntiObstruction,
    `LiftingProblem.FRegPaperAntiPeriodicity,
    `LiftingProblem.FRegPaperAntiReflexive,
    `LiftingProblem.FRegPaperAntiRelativeDual,
    `LiftingProblem.FRegPaperArtin,
    `LiftingProblem.FRegPaperArtinCore,
    `LiftingProblem.FRegPaperArtinTransfer,
    `LiftingProblem.FRegPaperAudit,
    `LiftingProblem.FRegPaperCM,
    `LiftingProblem.FRegPaperCanonicalApplication,
    `LiftingProblem.FRegPaperCanonicalBasis,
    `LiftingProblem.FRegPaperCanonicalGenericBasis,
    `LiftingProblem.FRegPaperCanonicalKernels,
    `LiftingProblem.FRegPaperCanonicalModel,
    `LiftingProblem.FRegPaperCanonicalPairing,
    `LiftingProblem.FRegPaperChartCriterion,
    `LiftingProblem.FRegPaperChartJets,
    `LiftingProblem.FRegPaperClosedFiberIndependence,
    `LiftingProblem.FRegPaperClosedFiberSpan,
    `LiftingProblem.FRegPaperClosedHilbertKunz,
    `LiftingProblem.FRegPaperClosedInfimum,
    `LiftingProblem.FRegPaperClosedSlice,
    `LiftingProblem.FRegPaperClosure,
    `LiftingProblem.FRegPaperCompatibility,
    `LiftingProblem.FRegPaperCompletedCM,
    `LiftingProblem.FRegPaperCompletedCubic,
    `LiftingProblem.FRegPaperCompletedDimension,
    `LiftingProblem.FRegPaperCompletedDomain,
    `LiftingProblem.FRegPaperCompletedFrames,
    `LiftingProblem.FRegPaperCompletedFreeRank,
    `LiftingProblem.FRegPaperCompletedParameters,
    `LiftingProblem.FRegPaperCompletedSignature,
    `LiftingProblem.FRegPaperCompletedWeak,
    `LiftingProblem.FRegPaperCompletedWitness,
    `LiftingProblem.FRegPaperCompletion,
    `LiftingProblem.FRegPaperContinuousDual,
    `LiftingProblem.FRegPaperCubicDefect,
    `LiftingProblem.FRegPaperCubicIso,
    `LiftingProblem.FRegPaperCubicIsoClosed,
    `LiftingProblem.FRegPaperCubicIsoConcrete,
    `LiftingProblem.FRegPaperCubicLift,
    `LiftingProblem.FRegPaperCubicParameter,
    `LiftingProblem.FRegPaperCubicSection,
    `LiftingProblem.FRegPaperCutBounds,
    `LiftingProblem.FRegPaperDualFrame,
    `LiftingProblem.FRegPaperEdge,
    `LiftingProblem.FRegPaperEmbeddingDimension,
    `LiftingProblem.FRegPaperEpsteinAffineCover,
    `LiftingProblem.FRegPaperEpsteinGluing,
    `LiftingProblem.FRegPaperEpsteinNoncoherence,
    `LiftingProblem.FRegPaperEpsteinPrincipal,
    `LiftingProblem.FRegPaperEpsteinRelative,
    `LiftingProblem.FRegPaperEpsteinScheme,
    `LiftingProblem.FRegPaperEpsteinSections,
    `LiftingProblem.FRegPaperEpsteinSubsheaf,
    `LiftingProblem.FRegPaperFixedTestExponent,
    `LiftingProblem.FRegPaperFrameEstimate,
    `LiftingProblem.FRegPaperFreeBasis,
    `LiftingProblem.FRegPaperFrobeniusCompletion,
    `LiftingProblem.FRegPaperFrobeniusDomain,
    `LiftingProblem.FRegPaperGApplications,
    `LiftingProblem.FRegPaperGBridge,
    `LiftingProblem.FRegPaperGCompletion,
    `LiftingProblem.FRegPaperGenericDescent,
    `LiftingProblem.FRegPaperGenericEdgeKernel,
    `LiftingProblem.FRegPaperGenericEdgeLinear,
    `LiftingProblem.FRegPaperGenericEdges,
    `LiftingProblem.FRegPaperGenericHeight,
    `LiftingProblem.FRegPaperGenericLocalizations,
    `LiftingProblem.FRegPaperGenericOpenCharts,
    `LiftingProblem.FRegPaperGenericPositive,
    `LiftingProblem.FRegPaperGenericQuotientDimensions,
    `LiftingProblem.FRegPaperGenericVDimensions,
    `LiftingProblem.FRegPaperGradedApproximation,
    `LiftingProblem.FRegPaperGradedCubicQuotient,
    `LiftingProblem.FRegPaperGradedDomain,
    `LiftingProblem.FRegPaperHilbertKunzBounds,
    `LiftingProblem.FRegPaperHilbertKunzGrowth,
    `LiftingProblem.FRegPaperHilbertKunzLimit,
    `LiftingProblem.FRegPaperHilbertKunzRecurrence,
    `LiftingProblem.FRegPaperIdealDual,
    `LiftingProblem.FRegPaperIntegralRank,
    `LiftingProblem.FRegPaperIntegralSplit,
    `LiftingProblem.FRegPaperInterpolation,
    `LiftingProblem.FRegPaperInverseCompletion,
    `LiftingProblem.FRegPaperKernelRate,
    `LiftingProblem.FRegPaperKunzCatenary,
    `LiftingProblem.FRegPaperLengthOne,
    `LiftingProblem.FRegPaperLiteralStructure,
    `LiftingProblem.FRegPaperLocalLocus,
    `LiftingProblem.FRegPaperLocalPowerMaps,
    `LiftingProblem.FRegPaperLocalize,
    `LiftingProblem.FRegPaperLocalizedClosure,
    `LiftingProblem.FRegPaperLocalizedDenominators,
    `LiftingProblem.FRegPaperLocalizedResidueBasis,
    `LiftingProblem.FRegPaperLocalizedSquareNonmembership,
    `LiftingProblem.FRegPaperMain,
    `LiftingProblem.FRegPaperModuleTightClosure,
    `LiftingProblem.FRegPaperMonicBasis,
    `LiftingProblem.FRegPaperMonicCoefficients,
    `LiftingProblem.FRegPaperMonomialDimensions,
    `LiftingProblem.FRegPaperNinePointGeometry,
    `LiftingProblem.FRegPaperOpenLoci,
    `LiftingProblem.FRegPaperParameterBaseChange,
    `LiftingProblem.FRegPaperParameterCompletion,
    `LiftingProblem.FRegPaperParameterExchange,
    `LiftingProblem.FRegPaperParameterResidue,
    `LiftingProblem.FRegPaperParameterStages,
    `LiftingProblem.FRegPaperParameters,
    `LiftingProblem.FRegPaperPolstraTucker,
    `LiftingProblem.FRegPaperPowerSeries,
    `LiftingProblem.FRegPaperPrecisionRate,
    `LiftingProblem.FRegPaperPresentation,
    `LiftingProblem.FRegPaperPrimeResidue,
    `LiftingProblem.FRegPaperQuotient,
    `LiftingProblem.FRegPaperRatioBound,
    `LiftingProblem.FRegPaperRealRates,
    `LiftingProblem.FRegPaperRealVertexRates,
    `LiftingProblem.FRegPaperReduction,
    `LiftingProblem.FRegPaperRegularAwayCharts,
    `LiftingProblem.FRegPaperRegularQuotient,
    `LiftingProblem.FRegPaperSection,
    `LiftingProblem.FRegPaperSeriesBase,
    `LiftingProblem.FRegPaperSeriesCanonical,
    `LiftingProblem.FRegPaperSixVariablePresentation,
    `LiftingProblem.FRegPaperSlices,
    `LiftingProblem.FRegPaperSpecialFiberClosed,
    `LiftingProblem.FRegPaperSpecialFiberLift,
    `LiftingProblem.FRegPaperSpecialFiberStrong,
    `LiftingProblem.FRegPaperSplinter,
    `LiftingProblem.FRegPaperSplinterNormal,
    `LiftingProblem.FRegPaperTestCoefficientExpansion,
    `LiftingProblem.FRegPaperTestCoefficients,
    `LiftingProblem.FRegPaperTestExponentCriterion,
    `LiftingProblem.FRegPaperTestExponentExample,
    `LiftingProblem.FRegPaperTestGenerators,
    `LiftingProblem.FRegPaperTestIdealFinitistic,
    `LiftingProblem.FRegPaperTestIdealIdentities,
    `LiftingProblem.FRegPaperTestRank,
    `LiftingProblem.FRegPaperTestRankExact,
    `LiftingProblem.FRegPaperTestSharpThreshold,
    `LiftingProblem.FRegPaperTests,
    `LiftingProblem.FRegPaperTestsExact,
    `LiftingProblem.FRegPaperThetaMap,
    `LiftingProblem.FRegPaperTorus,
    `LiftingProblem.FRegPaperTorusCoordinates,
    `LiftingProblem.FRegPaperTraceFree,
    `LiftingProblem.FRegPaperTwistCompletion,
    `LiftingProblem.FRegPaperTwistLocalization,
    `LiftingProblem.FRegPaperVertexCanonical,
    `LiftingProblem.FRegPaperVertexRate,
    `LiftingProblem.FRegPaperVertexTheta,
    `LiftingProblem.FRegPaperWeightBasis,
    `LiftingProblem.FRegPaperWeightedEdgeDimensions,
    `LiftingProblem.FRegularCriterion,
    `LiftingProblem.FRegularStrong,
    `LiftingProblem.FRegularWeak,
    `LiftingProblem.FRegularity,
    `LiftingProblem.FSixArithmetic,
    `LiftingProblem.FSixGenerators,
    `LiftingProblem.LCWeak1ad3,
    `LiftingProblem.TightPlusAffine,
    `LiftingProblem.TightPlusEdges,
    `LiftingProblem.TightPlusFinite,
    `LiftingProblem.TightPlusIntegral,
    `LiftingProblem.TightPlusLifts,
    `LiftingProblem.TightPlusUnit,
    `LiftingProblem.TightSingle,
    `LiftingProblem.Upstream.AdicNoetherian,
    `LiftingProblem.WeakFLocus1ad3,
    `LiftingProblem.WeakFLocusAffine1ad3,
    `LiftingProblem.WeakFLocusBase1ad3,
    `LiftingProblem.WeakFLocusHochster1ad3,
    `LiftingProblem.WeakFLocusLine1ad3,
    `LiftingProblem.WeakFLocusTensor1ad3,
    `LiftingProblem.WeakFLocusTrace1ad3,
    `LiftingProblem.WeakFLocusVertex1ad3]
  let skipWhole : Array Name := #[
    `LiftingProblem.LCWeak1ad3,
    `LiftingProblem.FExcellent,
    `LiftingProblem.WeakFLocusHochster1ad3,
    `LiftingProblem.FRegPaperAudit]
  let historical : Array Name := #[
    `FRegularity.counterexample,
    `FRegularity.singleElementCounterexample,
    `FRegularity.affineStalkFailure,
    `FRegularity.WeakLocus.affineQ6]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut graphSize := 0
  for mod in env.header.moduleNames do
    if (`LiftingProblem : Name).isPrefixOf mod then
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
      if (`LiftingProblem : Name).isPrefixOf im.module then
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
    if mod.toString.startsWith "LiftingProblem.FRegPaper" then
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
#check FRegularity.PaperEdge.interpolation_away_exact
#print axioms FRegularity.PaperEdge.interpolation_away_exact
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
