import Lean.Util.CollectAxioms
import LiftingProblem.FRegularity
import LiftingProblem.TightSingle
import LiftingProblem.FExcellent
import LiftingProblem.WeakFLocusHochster1ad3
import LiftingProblem.FRegPaperAffine
import LiftingProblem.FRegPaperAffineDimension
import LiftingProblem.FRegPaperAffineGlobal
import LiftingProblem.FRegPaperArtinCore
import LiftingProblem.FRegPaperArtinTransfer
import LiftingProblem.FRegPaperCM
import LiftingProblem.FRegPaperChartCriterion
import LiftingProblem.FRegPaperChartJets
import LiftingProblem.FRegPaperClosedFiberIndependence
import LiftingProblem.FRegPaperClosure
import LiftingProblem.FRegPaperCompatibility
import LiftingProblem.FRegPaperCompletedCM
import LiftingProblem.FRegPaperCompletedDimension
import LiftingProblem.FRegPaperCompletedDomain
import LiftingProblem.FRegPaperCompletedFrames
import LiftingProblem.FRegPaperCompletedFreeRank
import LiftingProblem.FRegPaperCompletedSignature
import LiftingProblem.FRegPaperCompletedWeak
import LiftingProblem.FRegPaperCompletedWitness
import LiftingProblem.FRegPaperCompletion
import LiftingProblem.FRegPaperCubicDefect
import LiftingProblem.FRegPaperCubicIso
import LiftingProblem.FRegPaperCubicSection
import LiftingProblem.FRegPaperCutBounds
import LiftingProblem.FRegPaperDualFrame
import LiftingProblem.FRegPaperEdge
import LiftingProblem.FRegPaperFrameEstimate
import LiftingProblem.FRegPaperFreeBasis
import LiftingProblem.FRegPaperFrobeniusCompletion
import LiftingProblem.FRegPaperFrobeniusDomain
import LiftingProblem.FRegPaperGApplications
import LiftingProblem.FRegPaperGBridge
import LiftingProblem.FRegPaperGCompletion
import LiftingProblem.FRegPaperGenericHeight
import LiftingProblem.FRegPaperGenericLocalizations
import LiftingProblem.FRegPaperGenericOpenCharts
import LiftingProblem.FRegPaperGradedCubicQuotient
import LiftingProblem.FRegPaperGradedDomain
import LiftingProblem.FRegPaperHilbertKunzBounds
import LiftingProblem.FRegPaperHilbertKunzGrowth
import LiftingProblem.FRegPaperHilbertKunzLimit
import LiftingProblem.FRegPaperHilbertKunzRecurrence
import LiftingProblem.FRegPaperInverseCompletion
import LiftingProblem.FRegPaperKunzCatenary
import LiftingProblem.FRegPaperLocalLocus
import LiftingProblem.FRegPaperLocalPowerMaps
import LiftingProblem.FRegPaperLocalize
import LiftingProblem.FRegPaperLocalizedDenominators
import LiftingProblem.FRegPaperPolstraTucker
import LiftingProblem.FRegPaperPowerSeries
import LiftingProblem.FRegPaperPrimeResidue
import LiftingProblem.FRegPaperQuotient
import LiftingProblem.FRegPaperRegularAwayCharts
import LiftingProblem.FRegPaperSection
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
import LiftingProblem.FRegPaperTests
import LiftingProblem.FRegPaperTestsExact
import LiftingProblem.FRegPaperTraceFree
import LiftingProblem.FRegPaperTwistCompletion
import LiftingProblem.FRegPaperTwistLocalization
import LiftingProblem.TightPlusFinite
import LiftingProblem.TightPlusIntegral

/-!
# Integration audit for the private F-regularity paper modules

Source snapshot: f403813e6680cbd06af0539430ff01499e3123b0
Compared with: 389be928a2bb094dfbcc0f05f5dea00f9e26c19d
Targets: 70 added paper modules plus TightPlusIntegral and TightPlusFinite.
Selected preexisting roots are checked separately. No whole-library
assertion of axiom-freedom is intended: some unselected historical statements use
named literature assumptions.

This file proves no new mathematical claim. Its import list fixes the
audited module set. The command checks every constant recorded for those
modules by Lean, rejecting any nonstandard transitive axiom. Statement
prints below expose hypotheses that axiom checks alone cannot detect.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000

open Lean in
run_elab do
  let env ← getEnv
  let targets : Array Name := #[
    `LiftingProblem.FRegPaperAffine,
    `LiftingProblem.FRegPaperAffineDimension,
    `LiftingProblem.FRegPaperAffineGlobal,
    `LiftingProblem.FRegPaperArtinCore,
    `LiftingProblem.FRegPaperArtinTransfer,
    `LiftingProblem.FRegPaperCM,
    `LiftingProblem.FRegPaperChartCriterion,
    `LiftingProblem.FRegPaperChartJets,
    `LiftingProblem.FRegPaperClosedFiberIndependence,
    `LiftingProblem.FRegPaperClosure,
    `LiftingProblem.FRegPaperCompatibility,
    `LiftingProblem.FRegPaperCompletedCM,
    `LiftingProblem.FRegPaperCompletedDimension,
    `LiftingProblem.FRegPaperCompletedDomain,
    `LiftingProblem.FRegPaperCompletedFrames,
    `LiftingProblem.FRegPaperCompletedFreeRank,
    `LiftingProblem.FRegPaperCompletedSignature,
    `LiftingProblem.FRegPaperCompletedWeak,
    `LiftingProblem.FRegPaperCompletedWitness,
    `LiftingProblem.FRegPaperCompletion,
    `LiftingProblem.FRegPaperCubicDefect,
    `LiftingProblem.FRegPaperCubicIso,
    `LiftingProblem.FRegPaperCubicSection,
    `LiftingProblem.FRegPaperCutBounds,
    `LiftingProblem.FRegPaperDualFrame,
    `LiftingProblem.FRegPaperEdge,
    `LiftingProblem.FRegPaperFrameEstimate,
    `LiftingProblem.FRegPaperFreeBasis,
    `LiftingProblem.FRegPaperFrobeniusCompletion,
    `LiftingProblem.FRegPaperFrobeniusDomain,
    `LiftingProblem.FRegPaperGApplications,
    `LiftingProblem.FRegPaperGBridge,
    `LiftingProblem.FRegPaperGCompletion,
    `LiftingProblem.FRegPaperGenericHeight,
    `LiftingProblem.FRegPaperGenericLocalizations,
    `LiftingProblem.FRegPaperGenericOpenCharts,
    `LiftingProblem.FRegPaperGradedCubicQuotient,
    `LiftingProblem.FRegPaperGradedDomain,
    `LiftingProblem.FRegPaperHilbertKunzBounds,
    `LiftingProblem.FRegPaperHilbertKunzGrowth,
    `LiftingProblem.FRegPaperHilbertKunzLimit,
    `LiftingProblem.FRegPaperHilbertKunzRecurrence,
    `LiftingProblem.FRegPaperInverseCompletion,
    `LiftingProblem.FRegPaperKunzCatenary,
    `LiftingProblem.FRegPaperLocalLocus,
    `LiftingProblem.FRegPaperLocalPowerMaps,
    `LiftingProblem.FRegPaperLocalize,
    `LiftingProblem.FRegPaperLocalizedDenominators,
    `LiftingProblem.FRegPaperPolstraTucker,
    `LiftingProblem.FRegPaperPowerSeries,
    `LiftingProblem.FRegPaperPrimeResidue,
    `LiftingProblem.FRegPaperQuotient,
    `LiftingProblem.FRegPaperRegularAwayCharts,
    `LiftingProblem.FRegPaperSection,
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
    `LiftingProblem.FRegPaperTests,
    `LiftingProblem.FRegPaperTestsExact,
    `LiftingProblem.FRegPaperTraceFree,
    `LiftingProblem.FRegPaperTwistCompletion,
    `LiftingProblem.FRegPaperTwistLocalization,
    `LiftingProblem.TightPlusFinite,
    `LiftingProblem.TightPlusIntegral]
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  for mod in targets do
    let some idx := env.getModuleIdx? mod
      | throwError "module not imported: {mod}"
    let some md := env.header.moduleData[idx.toNat]?
      | throwError "missing declaration list: {mod}"
    if md.constNames.isEmpty then
      throwError "empty declaration list: {mod}"
    if md.constants.size != md.constNames.size then
      throwError "incomplete constant table: {mod}"
    let mut count : Nat := 0
    for c in md.constants do
      if (env.find? c.name).isNone then
        throwError "declaration not in environment: {c.name} from {mod}"
      let axs ← collectAxioms c.name
      for ax in axs do
        unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
          throwError "unexpected axiom {ax}: {c.name} in {mod}"
      if c.isTheorem then count := count + 1
    total := total + md.constants.size
    proofs := proofs + count
    logInfo m!"{mod}: {count} theorem constants, {md.constants.size} declarations"
  let roots : Array Name := #[
    `FRegularity.counterexample,
    `FRegularity.singleElementCounterexample,
    `FRegularity.affineStalkFailure,
    `FRegularity.WeakLocus.affineQ6]
  for n in roots do
    let some c := env.find? n | throwError "missing historical root {n}"
    unless c.isTheorem do throwError "expected a theorem: {n}"
    for ax in (← collectAxioms n) do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "unexpected axiom {ax} in {n}"
  logInfo m!"Historical theorem roots: {roots.size}"
  logInfo m!"PASS: {targets.size} modules, {total} declarations, {proofs} theorem constants"

#print FRegularity.RegularObstruction
#print FRegularity.PaperCompletion.StagePresentation
#print FRegularity.PaperCompletion.thetaKernel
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
#check FRegularity.PaperCM.completed_parameter_certificate
#print axioms FRegularity.PaperCM.completed_parameter_certificate
#check FRegularity.isDomain_interpolationVertexCompletion_graded
#print axioms FRegularity.isDomain_interpolationVertexCompletion_graded
#check FRegularity.faithfullyFlat_interpolationVertexCompletion
#print axioms FRegularity.faithfullyFlat_interpolationVertexCompletion
#check FRegularity.RegularObstruction.away
#print axioms FRegularity.RegularObstruction.away
#check FRegularity.PaperTests.closedCoefficient_ker
#print axioms FRegularity.PaperTests.closedCoefficient_ker
#check FRegularity.PaperTests.closedRing_three_term_independence
#print axioms FRegularity.PaperTests.closedRing_three_term_independence
#check FRegularity.PaperQuotientIso.cubic_quotient_iso_of_membership
#print axioms FRegularity.PaperQuotientIso.cubic_quotient_iso_of_membership
#check FRegularity.PaperTests.closedRing_frobeniusQuotient_exact
#print axioms FRegularity.PaperTests.closedRing_frobeniusQuotient_exact
#check FRegularity.PaperFree.quotient_iff
#print axioms FRegularity.PaperFree.quotient_iff
#check FRegularity.PaperFree.completedVertex_recurrence
#print axioms FRegularity.PaperFree.completedVertex_recurrence
#check FRegularity.PaperCompletion.lcIndex_spec
#print axioms FRegularity.PaperCompletion.lcIndex_spec
#check FRegularity.PaperCompletion.hatIndex_clears
#print axioms FRegularity.PaperCompletion.hatIndex_clears
#check FRegularity.PaperCompletion.le_hatIndex
#print axioms FRegularity.PaperCompletion.le_hatIndex
#check FRegularity.PaperPrecision.MaximalCut.precision_bounds
#print axioms FRegularity.PaperPrecision.MaximalCut.precision_bounds
#check FRegularity.PaperPrecision.denominator_bound_of_normalization
#print axioms FRegularity.PaperPrecision.denominator_bound_of_normalization
#check FRegularity.PaperArtin.poles_isArtinian
#print axioms FRegularity.PaperArtin.poles_isArtinian
#check FRegularity.PaperArtin.finitistic_iff_zero
#print axioms FRegularity.PaperArtin.finitistic_iff_zero
#check FRegularity.PaperArtin.point_tight
#print axioms FRegularity.PaperArtin.point_tight
#check FRegularity.PaperCompletion.exists_stable_kernel
#print axioms FRegularity.PaperCompletion.exists_stable_kernel
#check FRegularity.IsFrobeniusInverseLinear.exists_completion_mod_pow
#print axioms FRegularity.IsFrobeniusInverseLinear.exists_completion_mod_pow
#check FRegularity.PaperFreeBasis.interpolationPaperBasis
#print axioms FRegularity.PaperFreeBasis.interpolationPaperBasis
#check FRegularity.PaperArtin.completedClaim_of_inputs
#print axioms FRegularity.PaperArtin.completedClaim_of_inputs
#check FRegularity.PaperQuotientIso.interpolation_graded_cubic_quotient
#print axioms FRegularity.PaperQuotientIso.interpolation_graded_cubic_quotient
#check FRegularity.PaperQuotientIso.cubic_tight_defect_unique_scalar
#print axioms FRegularity.PaperQuotientIso.cubic_tight_defect_unique_scalar
#check FRegularity.PaperCharts.open_regular_away
#print axioms FRegularity.PaperCharts.open_regular_away
#check FRegularity.PaperEdge.interpolation_generic_square_not_mem_localization
#print axioms FRegularity.PaperEdge.interpolation_generic_square_not_mem_localization
