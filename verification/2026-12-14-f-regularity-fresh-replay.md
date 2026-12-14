# Lean verification of the F-regularity paper

The [main theorem](../formalization/FRegularity/FRegPaperMain.lean) is `FRegularity.PaperMain.closed_vertex_main`. The [audit module](../formalization/FRegularity/FRegPaperAuditFull.lean) imports 250 project modules, checks axiom dependencies and displays selected statements and definitions. The correspondence below supplements Appendix A of the [paper](../english/f-regularity-en.pdf).

## Recorded checks

The original run used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and [mathlib](../formalization/lake-manifest.json) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It rebuilt the project modules with warnings treated as errors and reused the pinned external dependencies.

**Kernel replay.** The [ledger](2026-12-14-f-regularity-kernel-ledger.tsv) records a separate successful `leanchecker` process for each of the 250 imported modules and the audit module. It lists each target, its exit status, artifact digests, source revision and UTC interval. Each process replayed the module against its imports using Lean’s kernel.

**Axiom audit.** The audit used both `collectAxioms` and a separate traversal of constant types and bodies in the kernel environment. The counts include compiler-generated declarations.

```text
PASS all declarations: 246 modules, 5783 declarations, 3738 theorem constants
PASS paper subset: 169 modules, 4109 declarations, 2559 theorem constants
PASS named historical roots: 4
PASS kernel traversal: 58734 distinct constants
reachable axiom: Quot.sound
reachable axiom: Classical.choice
reachable axiom: propext
```

The 246 modules comprise 169 mathematical modules for this paper and 77 earlier modules. Four other modules were included in kernel replay but excluded from the whole-module axiom check. They are the earlier audit `FRegPaperAudit`, the modules `LCWeak1ad3` and `WeakFLocusHochster1ad3` declaring the literature assumptions `Literature.hh_completion` and `Literature.affineStalkExcellent`, and `FExcellent`, which uses the latter assumption in an earlier proof.

The audit also checked `FRegularity.counterexample`, `FRegularity.singleElementCounterexample`, `FRegularity.affineStalkFailure` and `FRegularity.WeakLocus.affineQ6`. It followed dependencies into all modules. No audited declaration depended on either literature assumption or `sorryAx`. This conclusion applies to the stated targets and their dependencies. Comparing the Lean statements with the text, interpreting references and assessing priority require separate review.

## Rechecking this repository

The [first public version](https://github.com/math-folio/f-regularity/tree/1ecd8e9b84a423682e1e98874b3ff0711984b3fe) used the module prefix `LiftingProblem` inherited from the original workspace. The [ledger](2026-12-14-f-regularity-kernel-ledger.tsv) preserves those names and the original hashes. Its source revision IDs predate the public repository. The [current Lean files](../formalization/FRegularity) use the prefix `FRegularity` and are grouped by topic. Every target retains its unique filename. The statement names in Appendix A are unchanged.

For example, the ledger entry `LiftingProblem.FRegPaperGenericEdgeKernel` now corresponds to [`FRegularity.GenericFiber.FRegPaperGenericEdgeKernel`](../formalization/FRegularity/GenericFiber/FRegPaperGenericEdgeKernel.lean). Each of the 249 mathematical files has the same proof text as in the first public version. Only imports and manuscript links changed in those files. The two audit modules use the new paths. The full audit selects the 169 paper modules by filename and raises the typeclass search limit locally for two `#check` displays.

**Results after reorganization.** With the same Lean and mathlib versions, `lake build FRegularity` reproduced all four counts above and the same three axioms. Separate `leanchecker` processes succeeded for all 251 renamed targets, including the full audit. Lake recommended adding a `module` header to 21 files that import mathlib. These warnings did not affect the checks. The ledger records the original run, so its hashes refer to the original files.

Run these commands in Bash from the root of a fresh checkout with elan installed. The build runs the axiom audit. The loop finds each target by its filename and starts one `leanchecker` process per module. The top-level [library entry point](../formalization/FRegularity.lean) imports the full audit and has no separate row in the ledger.

```bash
set -e
cd formalization
lake exe cache get
lake build FRegularity
lake env bash -e <<'REPLAY'
export LEAN_NUM_THREADS=1
checker="$(lean --print-prefix)/bin/leanchecker"
ledger=../verification/2026-12-14-f-regularity-kernel-ledger.tsv
count=0
while IFS=$'\t' read -r revision target rest; do
  if [ "$target" = target ]; then continue; fi
  file=$(find FRegularity -type f -name "${target##*.}.lean")
  test -f "$file"
  module=${file%.lean}
  "$checker" --verbose "${module//\//.}" </dev/null
  count=$((count + 1))
done < "$ledger"
test "$count" -eq 251
REPLAY
```

## Which modules support the paper?

The [main theorem file](../formalization/FRegularity/FRegPaperMain.lean#L235) imports 122 project modules directly or transitively. Following the constants used in the type and proof of `FRegularity.PaperMain.closed_vertex_main` reaches declarations in 102 project modules, including the theorem's own file. Repeating this traversal from the 282 names selected by `#check` in the full audit reaches 244 of the 249 mathematical modules. The counts use Lean's `getUsedConstantsAsSet` and `getModuleIdxFor?` on the compiled declarations. They describe dependencies of these particular proofs.

The other five mathematical modules are included in the whole-module axiom audit. Four give additional statements from the text. The fifth provides an auxiliary scalar extension result for the setting of §11.

| Paper | Additional Lean result |
| --- | --- |
| [§6, kernel of the edge map](../english/generic.tex#L92) | [Description of the kernel by a unique triple of linear forms](../formalization/FRegularity/GenericFiber/FRegPaperGenericEdgeKernel.lean#L109) |
| [§9, sufficient test threshold](../english/sec-tests.tex#L216) | [A single test for every ideal at each positive exponent with q greater than the order of the coefficient](../formalization/FRegularity/TestIdeals/FRegPaperTestSharpThreshold.lean#L64) |
| [§9, the distinguished ideal](../english/sec-tests.tex#L226) | [Threshold one for the fixed ideal](../formalization/FRegularity/TestIdeals/FRegPaperFixedTestExponent.lean#L72) |
| [§9, failure of a common threshold of one](../english/sec-tests.tex#L230) | [The example with coefficient tᵖ](../formalization/FRegularity/TestIdeals/FRegPaperTestExponentExample.lean#L40) |
| [§11, perfect coefficient fields](../english/sec-affine.tex#L97) | [Extension of Frobenius inverse-linear maps to a quotient after scalar extension](../formalization/FRegularity/Affine/WeakFLocusTensor1ad3.lean#L145) |

The [earlier audit](../formalization/FRegularity/FRegPaperAudit.lean) and [full audit](../formalization/FRegularity/FRegPaperAuditFull.lean) account for the two remaining ledger entries.

## Statement correspondence

Names below generally omit the common prefix `FRegularity.`. Let `p : ℕ` have the single hypothesis `[Fact p.Prime]`, `A = InterpolationCoefficientRing p`, `K = InterpolationCoefficientFractionField p`, `R = InterpolationClosedRing p`, `T = InterpolationVertexCompletion p`, and `q = p^e`. The presentation uses the localization of the one-variable polynomial ring over `ZMod p` at the prime spanned by its variable, the fraction field of that localization, and the specified vertex localization. The completion is at the maximal ideal. The audit includes 282 selected Lean constants and 155 explicitly printed definitions or structures.

### Main claim and §2

* `PaperMain.closed_vertex_main p` is the single actual-ring statement. It fixes the same coefficient embedding, prime, fiber ideal, generator, and witness throughout. The hypotheses are not an arbitrary ring satisfying an unproved excellence, approximation or smoothness assumption. The Cohen–Macaulay certificate is a regular list of length four together with Krull dimension four; the embedding dimension is the residue-field dimension of the cotangent space. The coefficient parameter maps to the chosen vertex parameter. `InterpolationParameterLocalization` and `PaperSplinter.GenericStalk` abbreviate, respectively, `Localization.Away` on that element and `Localization.AtPrime` at the specified prime.
* `interpolationClosedRing_excellent` uses `Excellence.GBridge.excellent_of_finite_frobenius_of_universalCatenary` and the dimension-theoretic ranking argument for this actual essentially finite-type algebra. The definition `WeakLocus.excellent` is printed, including the geometric formal-fiber condition. The statements `Excellence.GBridge.negativeWeakImpliesPure_verified` and `Excellence.GBridge.negativeQ6_verified` do not invoke either historical literature axiom.
* `PaperMain.WitnessFailureAt` and `PaperMain.MarkedCubicAt` are declared predicates, both printed explicitly along with `LinearCartierAt` and `OrdinarySplitsAt`. The maps sending 1 to the distinguished nonzero δ in the Frobenius twist fail injectivity after tensoring by the **specific** quotient R/I, and there is no linear functional sending this element to 1. The quantifier covers all natural exponents (hence every positive one). This is **not** a claim that ordinary Frobenius is impure: `PaperMain.closed_vertex_frobenius_splits` gives a left inverse for the element 1. `PaperMain.closed_vertex_cartier` gives compatibility of the specified prime with every positive-degree linear Frobenius functional.
* The quotient R/I is given by a marked A-algebra isomorphism; the two localized cubic models are marked ring isomorphisms. For each of the two localizations, the tight closure is the extended ideal plus the square of the marked generator, strictly larger than the extended ideal and than the extension of the original tight closure. This simultaneously supplies the non-weak-regularity conclusions. `interpolationClosedRing_nonmem p n` is the all-n nonmembership of tⁿX² in the original ideal. Together with the closure identity on R this is the obstruction to extending the square from the basic open after any power of the parameter.
* `PaperMonic.interpolationIdeal_zero_mem_iff_coeff`, `PaperMonic.quotientMonicBasis_apply`, and `PaperMonic.mem_goodExponents_iff` give the coefficient and normal-monomial tests. `PaperIntegral.integral_split` uses the images of degree-4n forms inside all three ideal-power quotients and an explicit linear section. `PaperIntegral.integral_rank` gives finiteness and freeness of the kernel over the coefficient ring itself, with rank `(7*n^2+3*n+2)/2`, including n=0. The mod-power lifting and saturation assertions use `interpolationIntersection_mod_pow_iff` and `interpolationSaturation`.
* `interpolationPiece_eq_six_pow` and `interpolationAlgebra_eq_adjoin` identify the generators. `PaperFreeBasis.interpolationPaperBasis` and its evaluation theorem give the ordered seven basis elements over the polynomial ring. `PaperFreeBasis.weightBasis_apply` identifies the degree-n basis indexed by exponent triples and labels of total degree n. `PaperLiteralStructure.large_algebraicIndependent` asserts algebraic independence of the actual large generators over A, and `graded_cubic_quotient_isLocalRing` asserts locality of B/I before vertex localization. `PaperPresentation.sixVariablePresentation` verifies the ideal of relations. `PaperTorus.torusDenominator_eq_witness` and `PaperTorus.LaurentSubalgebra_eq_top` identify the indicated subalgebra generated by the three small elements and their inverses with the whole localization. This is an equality of generated subalgebras, not just a claim that the displayed rational formulas hold.

* `PaperNinePointGeometry.edgeChartEquiv` is a dehomogenized chart equivalence over an algebraically closed field with nonzero parameter and nonzero 3. `edgePoint_projectively_distinct`, `edgePoint_exhausts`, `edge_power_points`, and `piece_iff_point_powers` give distinctness, exhaustiveness, the point-ideal power test, and its homogeneous form. For the actual generic parameter when p ≠ 3, `generic_edgePoint_index_card` gives nine points and `generic_piece_iff_nine_point_powers` tests a degree-4n form over K by its image over K̄. This formulation does not require or assert a separate tensor-base-change isomorphism for the entire graded algebra.
* `PaperSpecialFiber.mem_zero_iff_support` identifies the monomial conditions directly; `parameterReduction_lifts_monomial`, `gradedReduction_ker`, `gradedQuotientEquiv_mk`, and `specialDenoms_eq_vertex` realize reduction by the parameter on the graded algebra with the marked vertex. `closedSpecialFiberEquiv_on_algebraMap` matches the induced local quotient map on elements coming from the graded algebra. `SpecialClosed` is the actual vertex ring modulo the principal ideal of the vertex parameter, with quotient map `closedQuotientMk`. `closedSpecialFiber_jump` gives strong F-regularity on that quotient and its failure on the original local ring for **every** prime, without a prime-to-7 restriction. The proof on the monomial ring uses a Frobenius coefficient projection with a degree condition (`stronglyFRegular_specialGraded`), not a formal proof of a general normal-semigroup direct-summand theorem.

The extra §1.4 statements do not infer the canonical-class restrictions by assuming the conjecture. `PaperAnti.closed_canonical` exhibits the concrete ideal as a relative dual over a four-dimensional regular local parameter ring with a seven-element free basis for the algebra. `closed_anti_ideal` identifies its dual with the complementary ideal; `closed_inverse_power` and `closed_inverse_ring_mem` identify the graded pieces, including the polynomial coefficient membership test. `closed_anti_puncture` asserts non-Noetherianity of that algebra after localizing the base at the specified height-three nonmaximal prime. `closed_not_QGorenstein` means that for every positive n, the module double dual of the nth ordinary ideal power is **not** R-linearly isomorphic to R, as made explicit by `noTrivialPower`. The auxiliary non-principality results are distinguished from this double-dual formulation.

### Sections 3–9

`PaperAudit.interpolation_generic_containments p e` is the literal statement of both inclusions in `thm:generic` and the particular δ membership in the specified generic fiber, including e=0. Its positive-ideal quantifier ranges over **all** generic elements in the kernel of the constant coefficient map. `generic_positive_mul_square` clears a power of the parameter, uses injectivity to show that the numerator has zero constant coefficient as well, then cancels the invertible power in the generic algebra. It is not restricted to elements already in the image before localization.

The audit covers the integral row/weight bounds, unique solution, homogeneous polynomial and quantitative trace construction, the simultaneous quotient and weighted edge dimensions, generic descent, closure defects and denominator bounds. In particular the exact graded approximation uses the numerical feasibility conditions, not an assumed infinite sequence of successful approximations. The small worked example or informal explanations in the manuscript are not separate library theorems.

* `PaperEpstein.interpolation_principal_open_not_weak` exhibits the failed principal-localization condition for semi F-regularity in the particular ring. This is a direct failure at the specified element, not a conjectural implication between regularity notions.
* `PaperTests.closedRing_big_test_exact`, `closedRing_finitisticTestIdeal_eq_top`, the two localized big/finitistic identities, and the test-exponent if-and-only-if statements distinguish the compatible-ideal intersection from the finitistic colon intersection. `PaperModuleTests.closedVertex_module_data` checks the concrete module-use claim, not the general cited theorem.
* `PaperFree.closedVertex_signature_corollary` and `closedVertex_signature_data` provide the actual ring's positive-exponent splitting numbers, existence of the normalized Hilbert–Kunz limits, strict positivity for each pair, and infimum 0 by an explicit sequence. It is not an inference from vanishing signature alone; `closedVertex_length_one_infimum` also treats length one. `PaperSplinter.closed_splinter` and `PaperSplinter.three_dimensional_splinter` identify the original ring and its dimension-three line stalk.
* `PaperEpstein.localAffineTight_iff_affineTight` derives the affine test from the local one. `epsteinIdealSubfunctor_isSheaf` and `epsteinIdealSubfunctor_affine_sections` give an actual Type-valued subsheaf with ideal fibers and the tight-closure section formula on nonempty affines. `interpolation_epstein_ideal_subsheaf_not_quasiCoherent` rules out a mathlib `IdealSheafData` model for these sections on the actual spectrum. This is the ideal-subsheaf formulation, not a claim about a separate `Scheme.Modules` comparison. `principalCoordinatesSpec` identifies the restriction from the whole spectrum to the distinguished basic open with the actual localization map. In those ring coordinates `interpolation_away_defect_line` computes the quotient as the image of localized-ring tight closure modulo the extended original ideal. The theorem proves that this ideal in the denominator is the extension of the whole-space closure, the coefficient-field action extends the given coefficient map uniquely, the cubic isomorphism preserves the marked X, and the K-linear isomorphism takes a scalar to that scalar times the marked square.

### Sections 10–11

* `completedVertex_counterexample`, `completedVertex_complete`, `PaperCM.completed_parameter_certificate`, `PaperFree.completedVertex_normal`, and `PaperQuotientIso.completedVertex_cubic` concern the actual completion. The last prints the marked Fₚ[[t]] quotient and monic cubic, primality, primaryness, radical and dimension data through `CompletedCubic`. The independent graded irreducibility proof is separate from the Frobenius proof. `PaperFree.completedVertex_real_PT73`, `completedVertex_no_PT_pair`, and the positive real Hilbert–Kunz gap apply to that completion.
* `PaperPrecision.affineLeast_completedClass` identifies the least clearing exponent with the power killing the specified completed class. `vertex_hatIndex_liminf` concerns the least maximal-ideal power killing the entire zeroth local torsion module, normalized by q√q, in the extended reals with lower bound √(2/27). `PaperArtin.completedVertex_artinian_obstruction` exhibits the actual nonzero Artin-module class with vanishing finitistic tight closure of zero and membership in ordinary tight closure of zero.
* `PaperDual.vertex_series_kernels` uses the four-variable power-series coefficient ring and ordinary dual characterization, not just a conditional assumption of a stage presentation. The ideal version of the canonical module is represented by an isomorphism with the relative dual of the finite free algebra, including compatibility with the T-action. `OrdinaryDuality` includes existence of at least one nonzero such ideal, not just a universal implication. The universal statement runs over all such ideals and all parameter quadruples. `thetaMap_mk`, `thetaMap_ker_image`, and `thetaMap_isLeast` transport the ambient-ideal stabilizer to literal quotient-module maps with index r=k+1. `LinearKoszulStatement` is eventual strictness (every sufficiently large e for each r₀), not just one e. For any positive c with τ^c in the parameter ideal, the extended-real liminf after normalization by √q is bounded below by √(2/27)/(4c), or by √(2/27) when the first parameter is τ.
* `WeakLocus.affineQ6` and the exact-locus lemmas concern the affine family and the closed-point obstruction. `TightPlus.plus_iff_absolute` and `TightPlus.plus_iff_finite` bridge the integral formulation and the finite-extension one. `PaperAffine.brenner83` and the baseline `TightPlus.counterexample` give the stated prime-field separation claim; `PaperAffine.affine_separation` also applies over arbitrary perfect fields of characteristic p. `PaperAffine.affine_all_powers` proves the fixed nonzero coefficient inclusion on the given Laurent localization over each field of characteristic p, for every exponent including zero. `affine_components` and `laurent_components` prove the displayed large-degree identity for d ≥ 2q + 1. The broader scope for this membership or decomposition alone is not a claim about plus closure over arbitrary bases.

## Record integrity

The SHA-256 digests below identify the original ledger and the [audit source before the module rename](https://github.com/math-folio/f-regularity/blob/1ecd8e9b84a423682e1e98874b3ff0711984b3fe/formalization/LiftingProblem/FRegPaperAuditFull.lean). The ledger is unchanged. The current audit file has a different digest because its imports and checks use the reorganized modules.

```text
95894d9da9fa88fe9c3e59e21d2b6c89ca09f12b92f84958faff2036492d0ddc  2026-12-14-f-regularity-kernel-ledger.tsv
f4133bf793cfbaae89a4671030d3b86933439804c16628caa48586b84f45fb22  FRegPaperAuditFull.lean
```

The ledger records digests for each module’s source and compiled artifacts, its transitive project dependencies and the external artifacts used during replay. Those digests identify the original build. Rebuilding on another platform can produce different artifact hashes.
