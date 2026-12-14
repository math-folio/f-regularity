import Lean.Util.CollectAxioms
import FRegularity.Foundations.FRegularity
import FRegularity.Localization.TightSingle
import FRegularity.Foundations.FExcellent
import FRegularity.Affine.WeakFLocusHochster1ad3
import FRegularity.Affine.FRegPaperAffine
import FRegularity.Affine.FRegPaperAffineDimension
import FRegularity.Affine.FRegPaperAffineGlobal
import FRegularity.Completion.FRegPaperArtinCore
import FRegularity.Completion.FRegPaperArtinTransfer
import FRegularity.Construction.FRegPaperCM
import FRegularity.GenericFiber.FRegPaperChartCriterion
import FRegularity.GenericFiber.FRegPaperChartJets
import FRegularity.Construction.FRegPaperClosedFiberIndependence
import FRegularity.Localization.FRegPaperClosure
import FRegularity.TestIdeals.FRegPaperCompatibility
import FRegularity.Completion.FRegPaperCompletedCM
import FRegularity.Completion.FRegPaperCompletedDimension
import FRegularity.Completion.FRegPaperCompletedDomain
import FRegularity.Completion.FRegPaperCompletedFrames
import FRegularity.Completion.FRegPaperCompletedFreeRank
import FRegularity.Completion.FRegPaperCompletedSignature
import FRegularity.Completion.FRegPaperCompletedWeak
import FRegularity.Completion.FRegPaperCompletedWitness
import FRegularity.Completion.FRegPaperCompletion
import FRegularity.Localization.FRegPaperCubicDefect
import FRegularity.Localization.FRegPaperCubicIso
import FRegularity.Completion.FRegPaperCubicSection
import FRegularity.Localization.FRegPaperCutBounds
import FRegularity.HilbertKunz.FRegPaperDualFrame
import FRegularity.Construction.FRegPaperEdge
import FRegularity.HilbertKunz.FRegPaperFrameEstimate
import FRegularity.Construction.FRegPaperFreeBasis
import FRegularity.Completion.FRegPaperFrobeniusCompletion
import FRegularity.Completion.FRegPaperFrobeniusDomain
import FRegularity.Foundations.FRegPaperGApplications
import FRegularity.Foundations.FRegPaperGBridge
import FRegularity.Foundations.FRegPaperGCompletion
import FRegularity.GenericFiber.FRegPaperGenericHeight
import FRegularity.GenericFiber.FRegPaperGenericLocalizations
import FRegularity.GenericFiber.FRegPaperGenericOpenCharts
import FRegularity.Completion.FRegPaperGradedCubicQuotient
import FRegularity.Completion.FRegPaperGradedDomain
import FRegularity.HilbertKunz.FRegPaperHilbertKunzBounds
import FRegularity.HilbertKunz.FRegPaperHilbertKunzGrowth
import FRegularity.HilbertKunz.FRegPaperHilbertKunzLimit
import FRegularity.HilbertKunz.FRegPaperHilbertKunzRecurrence
import FRegularity.Completion.FRegPaperInverseCompletion
import FRegularity.Foundations.FRegPaperKunzCatenary
import FRegularity.Localization.FRegPaperLocalLocus
import FRegularity.Frobenius.FRegPaperLocalPowerMaps
import FRegularity.Localization.FRegPaperLocalize
import FRegularity.Localization.FRegPaperLocalizedDenominators
import FRegularity.HilbertKunz.FRegPaperPolstraTucker
import FRegularity.Completion.FRegPaperPowerSeries
import FRegularity.Construction.FRegPaperPrimeResidue
import FRegularity.Localization.FRegPaperQuotient
import FRegularity.GenericFiber.FRegPaperRegularAwayCharts
import FRegularity.Localization.FRegPaperSection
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
import FRegularity.TestIdeals.FRegPaperTests
import FRegularity.TestIdeals.FRegPaperTestsExact
import FRegularity.TestIdeals.FRegPaperTraceFree
import FRegularity.Completion.FRegPaperTwistCompletion
import FRegularity.Frobenius.FRegPaperTwistLocalization
import FRegularity.Affine.TightPlusFinite
import FRegularity.Affine.TightPlusIntegral

/-!
# Earlier integration audit for the F-regularity paper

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
    `FRegularity.Affine.FRegPaperAffine,
    `FRegularity.Affine.FRegPaperAffineDimension,
    `FRegularity.Affine.FRegPaperAffineGlobal,
    `FRegularity.Completion.FRegPaperArtinCore,
    `FRegularity.Completion.FRegPaperArtinTransfer,
    `FRegularity.Construction.FRegPaperCM,
    `FRegularity.GenericFiber.FRegPaperChartCriterion,
    `FRegularity.GenericFiber.FRegPaperChartJets,
    `FRegularity.Construction.FRegPaperClosedFiberIndependence,
    `FRegularity.Localization.FRegPaperClosure,
    `FRegularity.TestIdeals.FRegPaperCompatibility,
    `FRegularity.Completion.FRegPaperCompletedCM,
    `FRegularity.Completion.FRegPaperCompletedDimension,
    `FRegularity.Completion.FRegPaperCompletedDomain,
    `FRegularity.Completion.FRegPaperCompletedFrames,
    `FRegularity.Completion.FRegPaperCompletedFreeRank,
    `FRegularity.Completion.FRegPaperCompletedSignature,
    `FRegularity.Completion.FRegPaperCompletedWeak,
    `FRegularity.Completion.FRegPaperCompletedWitness,
    `FRegularity.Completion.FRegPaperCompletion,
    `FRegularity.Localization.FRegPaperCubicDefect,
    `FRegularity.Localization.FRegPaperCubicIso,
    `FRegularity.Completion.FRegPaperCubicSection,
    `FRegularity.Localization.FRegPaperCutBounds,
    `FRegularity.HilbertKunz.FRegPaperDualFrame,
    `FRegularity.Construction.FRegPaperEdge,
    `FRegularity.HilbertKunz.FRegPaperFrameEstimate,
    `FRegularity.Construction.FRegPaperFreeBasis,
    `FRegularity.Completion.FRegPaperFrobeniusCompletion,
    `FRegularity.Completion.FRegPaperFrobeniusDomain,
    `FRegularity.Foundations.FRegPaperGApplications,
    `FRegularity.Foundations.FRegPaperGBridge,
    `FRegularity.Foundations.FRegPaperGCompletion,
    `FRegularity.GenericFiber.FRegPaperGenericHeight,
    `FRegularity.GenericFiber.FRegPaperGenericLocalizations,
    `FRegularity.GenericFiber.FRegPaperGenericOpenCharts,
    `FRegularity.Completion.FRegPaperGradedCubicQuotient,
    `FRegularity.Completion.FRegPaperGradedDomain,
    `FRegularity.HilbertKunz.FRegPaperHilbertKunzBounds,
    `FRegularity.HilbertKunz.FRegPaperHilbertKunzGrowth,
    `FRegularity.HilbertKunz.FRegPaperHilbertKunzLimit,
    `FRegularity.HilbertKunz.FRegPaperHilbertKunzRecurrence,
    `FRegularity.Completion.FRegPaperInverseCompletion,
    `FRegularity.Foundations.FRegPaperKunzCatenary,
    `FRegularity.Localization.FRegPaperLocalLocus,
    `FRegularity.Frobenius.FRegPaperLocalPowerMaps,
    `FRegularity.Localization.FRegPaperLocalize,
    `FRegularity.Localization.FRegPaperLocalizedDenominators,
    `FRegularity.HilbertKunz.FRegPaperPolstraTucker,
    `FRegularity.Completion.FRegPaperPowerSeries,
    `FRegularity.Construction.FRegPaperPrimeResidue,
    `FRegularity.Localization.FRegPaperQuotient,
    `FRegularity.GenericFiber.FRegPaperRegularAwayCharts,
    `FRegularity.Localization.FRegPaperSection,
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
    `FRegularity.TestIdeals.FRegPaperTests,
    `FRegularity.TestIdeals.FRegPaperTestsExact,
    `FRegularity.TestIdeals.FRegPaperTraceFree,
    `FRegularity.Completion.FRegPaperTwistCompletion,
    `FRegularity.Frobenius.FRegPaperTwistLocalization,
    `FRegularity.Affine.TightPlusFinite,
    `FRegularity.Affine.TightPlusIntegral]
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
