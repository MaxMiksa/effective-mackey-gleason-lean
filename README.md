# Effective quantitative Mackey-Gleason bounds

[![Verification](https://github.com/MaxMiksa/effective-mackey-gleason-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/MaxMiksa/effective-mackey-gleason-lean/actions/workflows/ci.yml)

**Author:** Zheyuan Kong. The badge targets the configured repository; it is not evidence of a remote build.

## Scope and coverage boundary

This library checks **3728 named results**. The audit verifies the declarations with their stated hypotheses. It does not assert that every operator-algebra interface is inhabited.

- **Scalar fits.** The real plane, pole geometry, compact motion groups, stabilizer integrals, complex coordinates, the Borel calculation and the unrestricted envelope are constructed. On the actual three-dimensional complex rays the inputs are boundedness and the frame estimate, with Borel measurability only for the smaller constant.
- **Boolean correction.** Iterated double covers start at the complete bipartite graph on two sets of seven vertices. The signing theorem is proved here, from real-rooted polynomials through interlacing and selection. The lift preserves simplicity and balance. A separate matching argument colors all edges. Matching, cut inequalities, integral routing, port costs, passage to real relations and extension to a charge are proved here.
- **Rectangles.** The projection, paired flip paths and row assembly are constructed. The matrix result in dimensions at least nine uses pair fits, not row estimates. Smaller dimensions use three-dimensional corner fits. The general results state support, comparison, spare-copy and reducing-projection requirements separately.
- **Compression.** For complex matrices of arbitrary finite dimension at least two the cut, spectral laws and grid contraction are proved together. The general central argument uses trace, dimension, spectral, averaging and fiber realization data. It does not assume normality of center characters.
- **Examples.** Finite matrix stages, the embeddings, dyadic traces, cylinder events and their independence are explicit. The ambient tower representation, trace and increasing suprema are inputs. The two dual classes for the cylinder example are not identified here with the full von Neumann predual.
- **Global boundary.** The pair model, spectral extension interface, central support and comparison laws, quotient realization and full operator-tree realization remain separate obligations. In particular, `Operator.Reduction.compress` is not derived solely from the one-step results. The main estimates are conditional implications, not unconditional theorems about every von Neumann algebra.

- **Sharpened estimates.** The two charge budgets are 41 and 24. The signed-root comparison and graph estimates, angular absorptions, odd row costs, mirror grid and spectral estimates, penalized corner inequalities and synchronized elimination have separate entry points. For complex matrices of order at least 63, signed permutation symmetries and their normalized centered trace bound are constructed directly. The mirror proof checks every integer certificate in the kernel. The real and complex ledgers retain different costs.
- **Scope of the sharper results.** The four final bounds are proved from the band models in `EMG.Sharp.Bands`. The finite-band input consists of compatible spectral trials on each finite list, with tail and trace moment data, odd and pair fits and terminal estimates. The kernel derives expected decay, a common cut, a mesh plan and the limit bound. The infinite-band input includes orthogonal images with individual odd fits and fixed column data. The local lemmas do not by themselves furnish all of these inputs for an arbitrary algebra. The supplied endpoints do not require any regular graph hypothesis. In general spaces one still needs dual transport, field data and the exceptional Jordan cover. The constants alone do not supply these constructions.

## Complex matrices of every order at least three

For a bounded scalar datum on **all projections** with binary orthogonal defect at most `ε` and value zero at zero, the finite plane argument constructs a continuous real functional on the self-adjoint matrices. It uses no cut, transport, chart-fit, or realization hypothesis. The local Borel branch additionally tests measurability on three-dimensional charts.

The projection error is at most `C(n,c) ε`, and the norm is at most `2 (B + C(n,c) ε)`, where

- `C(n,c) = n (1 + c (2 + 6 n (1 + sqrt(2 n))))`;
- `c = 1379/4` without regularity, or `65/8` in the local Borel case.

The construction combines three-dimensional chart fits, real polarization on the underlying vector space, and spectral rank expansion. Zero defect gives a unique exact extension. The resulting cuts and even approximations hold with noise `max(ε, C(n,c) ε / 290)`. This is a consequence of the direct estimate, **not** a dimension-independent proof at the original scale.

## Joint seven-stage estimates

| Setting | Unrestricted | Local Borel |
|---|---:|---:|
| Complex | 17,884 | 16,028 |
| Real | 18,670 | 16,502 |
| Jordan | 25,460 | 19,972 |
| Complex single pair | 1,085 | 483 |
| Real single pair | 2,113 | 751 |

These are **conditional full-dual bounds**. The branch flag selects local costs; the flag is not a proof of measurability or of the corresponding local tests. No normality or countability condition is imposed.

- The kernel checks seven backward tables with 512 cells each, a shared multiplier at both ends of each cell, midpoint corrections and the peak `1374197/4194304 < 0.328`. The sampled tail inequality is used in each central selection. The finite part costs at most `14043 ε` when its rectangle budget is at most 147.
- The two-tail rectangle and the even comparison cost 147 and 92 under their stated geometric and spectral inputs. Three blocks give 282 plus mesh error. The shared-line calculation uses 19 and 4 under the incidence and distribution laws. Joined rectangle fits yield budgets 148 and 149; weighing them gives an extra cost of 28, rather than paying three independent maxima.
- The five-band argument still needs compatible local coordinates and signed threshold tests, peeling meshes, simultaneous rectangle fits, residual trial and terminal digit realizations, and orthogonal copies with column splits. The exceptional part needs an Albert field decomposition with common chart tests. The component lemmas do not construct all of these witnesses for arbitrary algebras, including arbitrary finite matrices. The numerical certificates alone do not discharge them.

## Direct results and remaining interfaces

- **Regular graphs.** The network modules prove the bipartite Ramanujan family for every degree at least three, together with a decomposition into perfect matchings. The seven-regular and twenty-four-regular instances supply the routing and variance arguments. Neither existence nor edge coloring is an external input.
- **Mixed degrees.** The permutation model counts labeled slots and estimates the cut failure sum. A geometric estimate handles small cuts; the remaining cuts use the binomial mode, a two-variable generating function, concavity and a strictly positive logarithmic margin. This proves the mixed family independently of the regular construction. Both charge bounds (29 and 18) and all six five-band endpoints now have no graph premise.
- **Matrix linearization.** The derivative argument uses rotated divided differences, a finite atomic heat kernel and a norming sign matrix. The full dual transport and a real contractive retraction give a common constant strictly below 16.38710 for every positive dimension. This is a result on homogeneous maps, not a projection extension theorem.
- **Projection fits.** For a single complex matrix algebra of order three the two entry points below require only the bounded projection datum, and in the measurable case the local Borel condition. The bounds are 4145/4 and 211/8. The proof extends the ray fit to all ranks. The product result uses orthogonal copies with spanning range; it does not construct arbitrary continuous fields.
- **Realization.** In complex matrices the trial law, common cut and rank splitting are explicit. Equal-rank commuting projections are exchanged by an explicit symmetry. The dimension-independent elimination argument still needs sharp cut and even approximation estimates at the original noise scale. The direct complex matrix theorem below takes a different route. General central decompositions, infinite copies, low-order coordinates and Jordan models have additional compatibility requirements; these are not all classical structure theorems.

## Earlier five-band estimates

| Setting | Unrestricted | Local Borel |
|---|---:|---:|
| Complex | 84,049 | 57,451 |
| Real | 161,215 | 68,875 |
| Jordan | 245,440 | 85,647 |

The earlier entry points are in `FinalBands.lean` and `FinalJordan.lean`. The two branches index distinct local estimates. The full dual is used, without a normality or countability hypothesis. The proofs separate the numerical ledger from realization of the operator data.

- The one-step envelope uses a square mesh of side 1024. The integer witnesses are checked by kernel reduction. Five such steps and two quadratic steps give the seven-round bound. The one- and four-round results use different large-corner regimes. The single-step obstruction is specific to the original potential and accounting convention.
- The matrix proof constructs actual signed symmetries, proves the normalized trace estimate, pairs complementary eigenvalues, integrates the closed spectral counts, and selects a common cut for a finite table. The center argument uses characterwise order only on finite sums.
- The five-band theorem uses local peeling, a list-dependent trial family with spectral and odd/even estimates, corner comparison and digit witnesses, and infinite geometry. It derives the pointwise terminal bound, the common-cut iteration, elimination of the mesh error, and absorption. The Jordan theorem constructs the exceptional cover from composition algebra laws, scalar chart fits and topological data.
- These are conditional results. The numerical and local theorems do not construct the entire band model from an arbitrary algebra, or deduce all chart tests from measurability alone. Inputs include operator comparison, spectral realization, general dual trace calculus, and Jordan structure. Remaining local obligations include coherent trials, axis and column data, and simultaneous scalar tests. The finite complex matrix trace calculus and full dual transport have no external hypotheses.

## Proof architecture

![Capacity and Jordan estimates with their hypotheses](docs/proof-architecture.svg)

1. Transfer a finite family of dual potentials, route its loads and linearize a homogeneous map. The finite approximation is for the full dual.
2. Fit the scalar copies, correct the common coordinates and combine two field blocks and four atoms. The unrestricted branch uses a continuous envelope; local measurability is a separate input in the other branch.
3. Compare and match projections, bound the spectral extension on the generated pair, and use separate records for finite compression and infinite replication. The tree estimate absorbs the unknown defect before rescaling by the maximum norm.
4. Combine the two estimates in `EMG.Capacity.unrestricted` and `EMG.Capacity.local_borel`. Neither conclusion restricts the approximating functional to the predual. The equivalence, quotient and closure results have separate entry points.

## Reproduce the verification

Lean 4.19.0 and Mathlib v4.19.0. In a Lake checkout with access to the dependencies:

```sh
lake exe cache get && lake build && lake env lean Audit.lean
```

For an offline check, use a matching cached Mathlib build, including its dependencies. Prepend a fresh output directory to `LEAN_PATH`, compile the modules in import order with `lean -o` into that directory, compile the aggregate module the same way, then run `lean Audit.lean`. The [audit](Audit.lean) checks the type and prints dependencies for each of the 3728 declarations. To keep the audit within the per-process limit, each dependency print runs in a Lean snapshot task. The input is the original command, and Lean reports all diagnostics in order. The permitted set is `propext`, `Classical.choice`, `Quot.sound`.

## Paper result ↔ Lean declaration and file

| Paper result | Lean declaration | File and line |
|---|---|---|
| Matrix dual transport | `EMG.MatrixTransport.perfect` | [MatrixTransport.lean:72](EffectiveMackeyGleason/MatrixTransport.lean#L72) |
| Matrix dual transport | `EMG.MatrixTransport.dominance` | [MatrixTransport.lean:93](EffectiveMackeyGleason/MatrixTransport.lean#L93) |
| Matrix dual transport | `EMG.MatrixTransport.transport` | [MatrixTransport.lean:110](EffectiveMackeyGleason/MatrixTransport.lean#L110) |
| Matrix dual transport | `EMG.MatrixTransport.strict` | [MatrixTransport.lean:129](EffectiveMackeyGleason/MatrixTransport.lean#L129) |
| Charge and field calibration | `EMG.TightCharge.route` | [TightChargeGraph.lean:112](EffectiveMackeyGleason/TightChargeGraph.lean#L112) |
| Charge and field calibration | `EMG.TightCharge.fit` | [TightCharge.lean:146](EffectiveMackeyGleason/TightCharge.lean#L146) |
| Charge and field calibration | `EMG.TightCharge.Balanced.fit` | [TightChargeBalanced.lean:51](EffectiveMackeyGleason/TightChargeBalanced.lean#L51) |
| Charge and field calibration | `EMG.TightCharge.Balanced.correction` | [TightCharge.lean:294](EffectiveMackeyGleason/TightCharge.lean#L294) |
| Charge and field calibration | `EMG.TightField.real_fit` | [TightFieldFit.lean:16](EffectiveMackeyGleason/TightFieldFit.lean#L16) |
| Charge and field calibration | `EMG.TightField.complex_fit` | [TightFieldFit.lean:96](EffectiveMackeyGleason/TightFieldFit.lean#L96) |
| Charge and field calibration | `EMG.Final.local_costs` | [FinalCosts.lean:57](EffectiveMackeyGleason/FinalCosts.lean#L57) |
| Rectangles and axes | `EMG.ConvexRows.rectangle` | [ConvexRowsFit.lean:88](EffectiveMackeyGleason/ConvexRowsFit.lean#L88) |
| Rectangles and axes | `EMG.FiveAxes.even` | [FiveAxesEven.lean:118](EffectiveMackeyGleason/FiveAxesEven.lean#L118) |
| Rectangles and axes | `EMG.CornerPrice.terminal` | [CornerPrice.lean:156](EffectiveMackeyGleason/CornerPrice.lean#L156) |
| Rectangles and axes | `EMG.Final.row_costs` | [FinalCosts.lean:64](EffectiveMackeyGleason/FinalCosts.lean#L64) |
| Uniform spectral trials | `EMG.Reflected.weights` | [ReflectionSpectrum.lean:75](EffectiveMackeyGleason/ReflectionSpectrum.lean#L75) |
| Uniform spectral trials | `EMG.Reflected.trace_law` | [MatrixTrials.lean:80](EffectiveMackeyGleason/MatrixTrials.lean#L80) |
| Uniform spectral trials | `EffectiveMackeyGleason.Matching.projection_average_degree` | [MatrixMatching.lean:101](EffectiveMackeyGleason/MatrixMatching.lean#L101) |
| Uniform spectral trials | `EffectiveMackeyGleason.FineMatrix.common_cut` | [FineMatrix.lean:161](EffectiveMackeyGleason/FineMatrix.lean#L161) |
| Mirror envelope | `EffectiveMackeyGleason.FineGrid.grid_bound_strict` | [FineGrid.lean:205](EffectiveMackeyGleason/FineGrid.lean#L205) |
| Mirror envelope | `EffectiveMackeyGleason.FineGrid.unique_peak` | [FineGrid.lean:201](EffectiveMackeyGleason/FineGrid.lean#L201) |
| Mirror envelope | `EffectiveMackeyGleason.FineMirror.maximum_integral_verified` | [FineLink.lean:124](EffectiveMackeyGleason/FineLink.lean#L124) |
| Mirror envelope | `EffectiveMackeyGleason.FineMirror.common_cut_verified` | [FineLink.lean:186](EffectiveMackeyGleason/FineLink.lean#L186) |
| Mixed potential and depth | `EffectiveMackeyGleason.TerminalMix.mix_bound` | [TerminalMix.lean:88](EffectiveMackeyGleason/TerminalMix.lean#L88) |
| Mixed potential and depth | `EffectiveMackeyGleason.TerminalMix.penultimate` | [TerminalMix.lean:96](EffectiveMackeyGleason/TerminalMix.lean#L96) |
| Mixed potential and depth | `EffectiveMackeyGleason.TerminalMix.last` | [TerminalMix.lean:106](EffectiveMackeyGleason/TerminalMix.lean#L106) |
| Mixed potential and depth | `EMG.Cascade.average` | [Phases.lean:79](EffectiveMackeyGleason/Phases.lean#L79) |
| Mixed potential and depth | `EMG.Cascade.expected` | [TrialCenter.lean:54](EffectiveMackeyGleason/TrialCenter.lean#L54) |
| Mixed potential and depth | `EMG.Cascade.path` | [UniformTrials.lean:66](EffectiveMackeyGleason/UniformTrials.lean#L66) |
| Mixed potential and depth | `EMG.Cascade.absorption` | [UniformTrials.lean:122](EffectiveMackeyGleason/UniformTrials.lean#L122) |
| Mixed potential and depth | `EMG.Cascade.seven_rounds` | [BandElimination.lean:42](EffectiveMackeyGleason/BandElimination.lean#L42) |
| Mixed potential and depth | `EMG.Cascade.one_round` | [BandElimination.lean:48](EffectiveMackeyGleason/BandElimination.lean#L48) |
| Mixed potential and depth | `EMG.Cascade.four_rounds` | [BandElimination.lean:52](EffectiveMackeyGleason/BandElimination.lean#L52) |
| Mixed potential and depth | `EMG.Final.ceiling` | [FinalCosts.lean:78](EffectiveMackeyGleason/FinalCosts.lean#L78) |
| Single-step obstruction | `EffectiveMackeyGleason.Barrier.ratio_limit` | [Barrier.lean:172](EffectiveMackeyGleason/Barrier.lean#L172) |
| Single-step obstruction | `EffectiveMackeyGleason.Barrier.Line.obstruction` | [BarrierMatrix.lean:136](EffectiveMackeyGleason/BarrierMatrix.lean#L136) |
| Single-step obstruction | `EffectiveMackeyGleason.Barrier.optimal_line` | [BarrierAttainment.lean:101](EffectiveMackeyGleason/BarrierAttainment.lean#L101) |
| Types and reassembly | `EMG.Codes.diagonal` | [Codes.lean:118](EffectiveMackeyGleason/Codes.lean#L118) |
| Types and reassembly | `EMG.Peeling.low` | [PeelingBands.lean:153](EffectiveMackeyGleason/PeelingBands.lean#L153) |
| Types and reassembly | `EMG.Peeling.middle` | [PeelingBands.lean:160](EffectiveMackeyGleason/PeelingBands.lean#L160) |
| Types and reassembly | `EMG.Peeling.three_four` | [Peeling.lean:192](EffectiveMackeyGleason/Peeling.lean#L192) |
| Types and reassembly | `EMG.Peeling.five_six` | [Peeling.lean:186](EffectiveMackeyGleason/Peeling.lean#L186) |
| Types and reassembly | `EMG.InfiniteFit.direct_fit` | [InfiniteFit.lean:99](EffectiveMackeyGleason/InfiniteFit.lean#L99) |
| Types and reassembly | `EMG.InfiniteFit.infinite` | [InfiniteFit.lean:114](EffectiveMackeyGleason/InfiniteFit.lean#L114) |
| Types and reassembly | `EMG.Final.global_fit` | [FinalBands.lean:55](EffectiveMackeyGleason/FinalBands.lean#L55) |
| Types and reassembly | `EMG.Final.spectral` | [FinalBands.lean:38](EffectiveMackeyGleason/FinalBands.lean#L38) |
| Projection bounds | `EMG.Final.complex_unrestricted` | [FinalBands.lean:90](EffectiveMackeyGleason/FinalBands.lean#L90) |
| Projection bounds | `EMG.Final.complex_local_borel` | [FinalBands.lean:97](EffectiveMackeyGleason/FinalBands.lean#L97) |
| Projection bounds | `EMG.Final.real_unrestricted` | [FinalBands.lean:104](EffectiveMackeyGleason/FinalBands.lean#L104) |
| Projection bounds | `EMG.Final.real_local_borel` | [FinalBands.lean:111](EffectiveMackeyGleason/FinalBands.lean#L111) |
| Exceptional cover and Jordan bounds | `EMG.Jordan.Albert.scalarFit` | [AlbertReduction.lean:43](EffectiveMackeyGleason/AlbertReduction.lean#L43) |
| Exceptional cover and Jordan bounds | `EMG.Jordan.Albert.matrixFit` | [AlbertReduction.lean:48](EffectiveMackeyGleason/AlbertReduction.lean#L48) |
| Exceptional cover and Jordan bounds | `EMG.Final.jordan_unrestricted` | [FinalJordan.lean:60](EffectiveMackeyGleason/FinalJordan.lean#L60) |
| Exceptional cover and Jordan bounds | `EMG.Final.jordan_local_borel` | [FinalJordan.lean:65](EffectiveMackeyGleason/FinalJordan.lean#L65) |
| Exceptional cover and Jordan bounds | `EMG.Jordan.Spin.sharpLower` | [SpinDistance.lean:19](EffectiveMackeyGleason/SpinDistance.lean#L19) |
| Main bounds, unrestricted and local Borel | `EMG.Capacity.unrestricted` | [Capacity.lean:93](EffectiveMackeyGleason/Capacity.lean#L93) |
| Main bounds, unrestricted and local Borel | `EMG.Capacity.local_borel` | [Capacity.lean:98](EffectiveMackeyGleason/Capacity.lean#L98) |
| Properly infinite bound | `EMG.Operator.proper_estimate` | [MackeyGleason.lean:166](EffectiveMackeyGleason/MackeyGleason.lean#L166) |
| Properly infinite bound | `EMG.infinite_bound_dual` | [Main.lean:83](EffectiveMackeyGleason/Main.lean#L83) |
| Constant table and common exponent | `EMG.Constants.G₁_eq` | [Constants.lean:33](EffectiveMackeyGleason/Constants.lean#L33) |
| Constant table and common exponent | `EMG.Constants.boot_max` | [Constants.lean:105](EffectiveMackeyGleason/Constants.lean#L105) |
| Constant table and common exponent | `EMG.Constants.c_eq` | [Constants.lean:36](EffectiveMackeyGleason/Constants.lean#L36) |
| Constant table and common exponent | `EMG.Constants.kappa_bounds` | [Constants.lean:62](EffectiveMackeyGleason/Constants.lean#L62) |
| Constant table and common exponent | `EMG.unrestricted_cap` | [Scales.lean:79](EffectiveMackeyGleason/Scales.lean#L79) |
| Constant table and common exponent | `EMG.borel_cap` | [Scales.lean:82](EffectiveMackeyGleason/Scales.lean#L82) |
| Constant table and common exponent | `EMG.Constants.infinite_G₁_lt` | [Constants.lean:186](EffectiveMackeyGleason/Constants.lean#L186) |
| Constant table and common exponent | `EMG.Constants.infinite_G₀_lt` | [Constants.lean:183](EffectiveMackeyGleason/Constants.lean#L183) |
| Constant table and common exponent | `EMG.huge_cap` | [Scales.lean:102](EffectiveMackeyGleason/Scales.lean#L102) |
| Excluded two-dimensional factor | `EMG.Exception.counterexample` | [Exception.lean:248](EffectiveMackeyGleason/Exception.lean#L248) |
| Excluded two-dimensional factor | `EMG.Exception.dual_error_lower_bound` | [Exception.lean:231](EffectiveMackeyGleason/Exception.lean#L231) |
| I.1. Finite trace estimate | `EMG.Potentials.cut_estimate` | [Potentials.lean:208](EffectiveMackeyGleason/Potentials.lean#L208) |
| I.1. Finite trace estimate | `EMG.Potentials.calculus_of_cuts` | [Potentials.lean:213](EffectiveMackeyGleason/Potentials.lean#L213) |
| I.1. Finite trace estimate | `EMG.Potentials.finite_poincare` | [Potentials.lean:343](EffectiveMackeyGleason/Potentials.lean#L343) |
| I.2. Finite tuples and dual transfer | `EMG.Potentials.corner_limit` | [Potentials.lean:392](EffectiveMackeyGleason/Potentials.lean#L392) |
| I.2. Finite tuples and dual transfer | `EMG.Potentials.finite_corners` | [Potentials.lean:520](EffectiveMackeyGleason/Potentials.lean#L520) |
| I.2. Finite tuples and dual transfer | `EMG.Capacity.poincare` | [Capacity.lean:63](EffectiveMackeyGleason/Capacity.lean#L63) |
| I.3. Flow and linearization | `EMG.Separation.flow_exact` | [Separation.lean:310](EffectiveMackeyGleason/Separation.lean#L310) |
| I.3. Flow and linearization | `EMG.Separation.flow_eta` | [Separation.lean:200](EffectiveMackeyGleason/Separation.lean#L200) |
| I.3. Flow and linearization | `EMG.Flow.routing` | [Flow.lean:243](EffectiveMackeyGleason/Flow.lean#L243) |
| I.3. Flow and linearization | `EMG.graph_balance` | [Linearization.lean:122](EffectiveMackeyGleason/Linearization.lean#L122) |
| I.3. Flow and linearization | `EMG.Capacity.linearization` | [Capacity.lean:86](EffectiveMackeyGleason/Capacity.lean#L86) |
| II.1. Scalar radial fit | `EMG.Constants.radial_affine` | [Constants.lean:379](EffectiveMackeyGleason/Constants.lean#L379) |
| II.1. Scalar radial fit | `EMG.Radial.reproduce` | [Radial.lean:18](EffectiveMackeyGleason/Radial.lean#L18) |
| II.1. Scalar radial fit | `EMG.Radial.borel_estimate` | [Radial.lean:59](EffectiveMackeyGleason/Radial.lean#L59) |
| II.1. Scalar radial fit | `EMG.Operator.centered_borel` | [Projection.lean:174](EffectiveMackeyGleason/Projection.lean#L174) |
| II.2. Poles, envelope and real slices | `EMG.Constants.latitude_iterate` | [Constants.lean:467](EffectiveMackeyGleason/Constants.lean#L467) |
| II.2. Poles, envelope and real slices | `EMG.Constants.pole_optimized` | [Constants.lean:551](EffectiveMackeyGleason/Constants.lean#L551) |
| II.2. Poles, envelope and real slices | `EMG.Constants.real_bootstrap` | [Constants.lean:572](EffectiveMackeyGleason/Constants.lean#L572) |
| II.2. Poles, envelope and real slices | `EMG.Constants.envelope_spec` | [Constants.lean:591](EffectiveMackeyGleason/Constants.lean#L591) |
| II.2. Poles, envelope and real slices | `EMG.Radial.unrestricted_estimate` | [Radial.lean:78](EffectiveMackeyGleason/Radial.lean#L78) |
| II.2. Poles, envelope and real slices | `EMG.Radial.residual_fit` | [Radial.lean:146](EffectiveMackeyGleason/Radial.lean#L146) |
| II.3. Boolean correction and field estimate | `EMG.Constants.boolean_cut` | [Constants.lean:197](EffectiveMackeyGleason/Constants.lean#L197) |
| II.3. Boolean correction and field estimate | `EMG.Fields.boolean_fit` | [Fields.lean:510](EffectiveMackeyGleason/Fields.lean#L510) |
| II.3. Boolean correction and field estimate | `EMG.Fields.common_correction` | [Fields.lean:71](EffectiveMackeyGleason/Fields.lean#L71) |
| II.3. Boolean correction and field estimate | `EMG.Fields.best_exists` | [Fields.lean:124](EffectiveMackeyGleason/Fields.lean#L124) |
| II.3. Boolean correction and field estimate | `EMG.Fields.product_estimate` | [Fields.lean:265](EffectiveMackeyGleason/Fields.lean#L265) |
| II.3. Boolean correction and field estimate | `EMG.Fields.field_estimate` | [Fields.lean:367](EffectiveMackeyGleason/Fields.lean#L367) |
| II.3. Boolean correction and field estimate | `EMG.Fields.net_input_of_charge` | [Fields.lean:528](EffectiveMackeyGleason/Fields.lean#L528) |
| III.1. Structural statements | `EMG.Corners.residualCorner` | [Corners.lean:1054](EffectiveMackeyGleason/Corners.lean#L1054) |
| III.1. Structural statements | `EMG.Corners.masaHalving` | [Corners.lean:1063](EffectiveMackeyGleason/Corners.lean#L1063) |
| III.2. Comparison and corners | `EMG.Corners.bernstein` | [Corners.lean:155](EffectiveMackeyGleason/Corners.lean#L155) |
| III.2. Comparison and corners | `EMG.Corners.comparison` | [Corners.lean:211](EffectiveMackeyGleason/Corners.lean#L211) |
| III.2. Comparison and corners | `EMG.Corners.abEmb` | [Corners.lean:248](EffectiveMackeyGleason/Corners.lean#L248) |
| III.2. Comparison and corners | `EMG.Corners.fullSplit` | [Corners.lean:494](EffectiveMackeyGleason/Corners.lean#L494) |
| III.3. Doubling and absorption | `EMG.Corners.largeDoubles` | [Corners.lean:742](EffectiveMackeyGleason/Corners.lean#L742) |
| III.3. Doubling and absorption | `EMG.Corners.absorb` | [Corners.lean:671](EffectiveMackeyGleason/Corners.lean#L671) |
| III.4. Finite and infinite pairing | `EMG.Corners.finiteLocalPairing` | [Corners.lean:628](EffectiveMackeyGleason/Corners.lean#L628) |
| III.4. Finite and infinite pairing | `EMG.Corners.transfinitePack` | [Corners.lean:917](EffectiveMackeyGleason/Corners.lean#L917) |
| III.4. Finite and infinite pairing | `EMG.Corners.infiniteLocalPairing` | [Corners.lean:1030](EffectiveMackeyGleason/Corners.lean#L1030) |
| III.5. Maximal pairing | `EMG.Corners.maximalPairs` | [Corners.lean:342](EffectiveMackeyGleason/Corners.lean#L342) |
| III.5. Maximal pairing | `EMG.Corners.maximalPartition` | [Corners.lean:1058](EffectiveMackeyGleason/Corners.lean#L1058) |
| III.6. Third copies | `EMG.Operator.no_two` | [MackeyGleason.lean:33](EffectiveMackeyGleason/MackeyGleason.lean#L33) |
| III.6. Third copies | `EMG.Corners.twoThirdCopies` | [Corners.lean:1080](EffectiveMackeyGleason/Corners.lean#L1080) |
| III.7. Pair fit | `EMG.reassemble` | [Pair.lean:17](EffectiveMackeyGleason/Pair.lean#L17) |
| III.7. Pair fit | `EMG.block_net` | [Charts.lean:40](EffectiveMackeyGleason/Charts.lean#L40) |
| III.7. Pair fit | `EMG.charts_fit` | [Charts.lean:87](EffectiveMackeyGleason/Charts.lean#L87) |
| III.7. Pair fit | `EMG.single_pair` | [Pair.lean:82](EffectiveMackeyGleason/Pair.lean#L82) |
| III.7. Pair fit | `EMG.Operator.pair_fits` | [MackeyGleason.lean:98](EffectiveMackeyGleason/MackeyGleason.lean#L98) |
| III.7. Pair fit | `EMG.Operator.pair_continuity` | [Transfer.lean:58](EffectiveMackeyGleason/Transfer.lean#L58) |
| IV.1-3. Spectral extension and local bounds | `EMG.lift_sum` | [Spectral.lean:87](EffectiveMackeyGleason/Spectral.lean#L87) |
| IV.1-3. Spectral extension and local bounds | `EMG.lift_homog` | [Spectral.lean:107](EffectiveMackeyGleason/Spectral.lean#L107) |
| IV.1-3. Spectral extension and local bounds | `EMG.lift_proj` | [Spectral.lean:98](EffectiveMackeyGleason/Spectral.lean#L98) |
| IV.1-3. Spectral extension and local bounds | `EMG.lift_growth` | [Spectral.lean:92](EffectiveMackeyGleason/Spectral.lean#L92) |
| IV.1-3. Spectral extension and local bounds | `EMG.spectral_transfer` | [Spectral.lean:129](EffectiveMackeyGleason/Spectral.lean#L129) |
| IV.1-3. Spectral extension and local bounds | `EMG.fit_norm` | [Spectral.lean:153](EffectiveMackeyGleason/Spectral.lean#L153) |
| IV.1-3. Spectral extension and local bounds | `EMG.exact_unique` | [Spectral.lean:161](EffectiveMackeyGleason/Spectral.lean#L161) |
| IV.4. Two-column dilation | `EMG.Dilation.isometry` | [Dilation.lean:9](EffectiveMackeyGleason/Dilation.lean#L9) |
| IV.4. Two-column dilation | `EMG.Dilation.idempotent` | [Dilation.lean:29](EffectiveMackeyGleason/Dilation.lean#L29) |
| IV.4. Two-column dilation | `EMG.Dilation.orthogonal` | [Dilation.lean:35](EffectiveMackeyGleason/Dilation.lean#L35) |
| IV.4. Two-column dilation | `EMG.Dilation.top_corner` | [Dilation.lean:41](EffectiveMackeyGleason/Dilation.lean#L41) |
| IV.4. Two-column dilation | `EMG.Dilation.common_corner` | [Dilation.lean:45](EffectiveMackeyGleason/Dilation.lean#L45) |
| IV.4. Copy defect and rectangles | `EMG.reflected_split` | [Replication.lean:23](EffectiveMackeyGleason/Replication.lean#L23) |
| IV.4. Copy defect and rectangles | `EMG.corner_bound` | [Replication.lean:40](EffectiveMackeyGleason/Replication.lean#L40) |
| IV.4. Copy defect and rectangles | `EMG.reflection` | [Replication.lean:9](EffectiveMackeyGleason/Replication.lean#L9) |
| IV.4. Copy defect and rectangles | `EMG.auxiliary_corner` | [Replication.lean:28](EffectiveMackeyGleason/Replication.lean#L28) |
| IV.4. Copy defect and rectangles | `EMG.copy_defect` | [Replication.lean:45](EffectiveMackeyGleason/Replication.lean#L45) |
| IV.4. Copy defect and rectangles | `EMG.finite_support` | [Replication.lean:69](EffectiveMackeyGleason/Replication.lean#L69) |
| IV.4. Copy defect and rectangles | `EMG.infinite_support` | [Replication.lean:78](EffectiveMackeyGleason/Replication.lean#L78) |
| IV.4. Copy defect and rectangles | `EMG.rectangle` | [Replication.lean:112](EffectiveMackeyGleason/Replication.lean#L112) |
| IV.4. Copy defect and rectangles | `EMG.path_bound` | [Replication.lean:158](EffectiveMackeyGleason/Replication.lean#L158) |
| IV.5. Infinite case | `EMG.fixed_columns` | [Proper.lean:53](EffectiveMackeyGleason/Proper.lean#L53) |
| IV.5. Infinite case | `EMG.proper_images` | [Proper.lean:60](EffectiveMackeyGleason/Proper.lean#L60) |
| IV.5. Infinite case | `EMG.proper_lift` | [Proper.lean:82](EffectiveMackeyGleason/Proper.lean#L82) |
| IV.6. Compression | `EMG.Compression.energy_loss` | [Compression.lean:103](EffectiveMackeyGleason/Compression.lean#L103) |
| IV.6. Compression | `EMG.Compression.common_cut` | [Compression.lean:146](EffectiveMackeyGleason/Compression.lean#L146) |
| IV.6. Compression | `EMG.Compression.compression` | [Compression.lean:153](EffectiveMackeyGleason/Compression.lean#L153) |
| IV.6. Compression | `EMG.Ledger.node_decay` | [Tree.lean:33](EffectiveMackeyGleason/Tree.lean#L33) |
| IV.7.1. Central accounting | `EMG.Center.directSum` | [Center.lean:167](EffectiveMackeyGleason/Center.lean#L167) |
| IV.7.1. Central accounting | `EMG.Center.glue` | [Center.lean:73](EffectiveMackeyGleason/Center.lean#L73) |
| IV.7.1. Central accounting | `EMG.Center.finiteTree` | [Center.lean:206](EffectiveMackeyGleason/Center.lean#L206) |
| IV.7.2. Internal charges | `EMG.Compression.weighted_tree` | [Compression.lean:561](EffectiveMackeyGleason/Compression.lean#L561) |
| IV.7.2. Internal charges | `EMG.Compression.internal_charge` | [Compression.lean:308](EffectiveMackeyGleason/Compression.lean#L308) |
| IV.7.2. Internal charges | `EMG.Accounts.internal_bound` | [Accounts.lean:40](EffectiveMackeyGleason/Accounts.lean#L40) |
| IV.7.2. Internal charges | `EMG.Accounts.support` | [Accounts.lean:20](EffectiveMackeyGleason/Accounts.lean#L20) |
| IV.7.2. Internal charges | `EMG.Compression.internal_layer` | [Compression.lean:386](EffectiveMackeyGleason/Compression.lean#L386) |
| IV.7.3. Terminal charges | `EMG.Compression.high_low` | [Compression.lean:322](EffectiveMackeyGleason/Compression.lean#L322) |
| IV.7.3. Terminal charges | `EMG.Compression.node_charge` | [Compression.lean:334](EffectiveMackeyGleason/Compression.lean#L334) |
| IV.7.3. Terminal charges | `EMG.Accounts.split_charge` | [Accounts.lean:51](EffectiveMackeyGleason/Accounts.lean#L51) |
| IV.7.3. Terminal charges | `EMG.Accounts.level_bound` | [Accounts.lean:75](EffectiveMackeyGleason/Accounts.lean#L75) |
| IV.7.3. Terminal charges | `EMG.Accounts.merge_charge` | [Accounts.lean:82](EffectiveMackeyGleason/Accounts.lean#L82) |
| IV.7.3. Terminal charges | `EMG.Compression.all_leaves` | [Compression.lean:364](EffectiveMackeyGleason/Compression.lean#L364) |
| IV.7.4. Absorption and assembly | `EMG.Ledger.evaluate_fixed` | [Tree.lean:116](EffectiveMackeyGleason/Tree.lean#L116) |
| IV.7.4. Absorption and assembly | `EMG.finite_absorption` | [Assembly.lean:73](EffectiveMackeyGleason/Assembly.lean#L73) |
| IV.7.4. Absorption and assembly | `EMG.bw_assembly` | [Assembly.lean:115](EffectiveMackeyGleason/Assembly.lean#L115) |
| IV.7.4. Absorption and assembly | `EMG.quantitative_lift` | [Main.lean:41](EffectiveMackeyGleason/Main.lean#L41) |
| IV.8. Equivalence and constants | `EMG.binary_peeling` | [Equivalence.lean:54](EffectiveMackeyGleason/Equivalence.lean#L54) |
| IV.8. Equivalence and constants | `EMG.kzero_of_qg` | [Equivalence.lean:93](EffectiveMackeyGleason/Equivalence.lean#L93) |
| IV.8. Equivalence and constants | `EMG.qg_of_kzero` | [Equivalence.lean:45](EffectiveMackeyGleason/Equivalence.lean#L45) |
| IV.8. Equivalence and constants | `EMG.qg_iff_kzero` | [Equivalence.lean:121](EffectiveMackeyGleason/Equivalence.lean#L121) |
| IV.8. Equivalence and constants | `EMG.family_equivalence` | [Optimal.lean:74](EffectiveMackeyGleason/Optimal.lean#L74) |
| IV.8. Equivalence and constants | `EMG.optimal_comparison` | [Optimal.lean:51](EffectiveMackeyGleason/Optimal.lean#L51) |
| IV.8. Equivalence and constants | `EMG.Operator.qg_uniform` | [Projection.lean:47](EffectiveMackeyGleason/Projection.lean#L47) |
| IV.8. Equivalence and constants | `EMG.Operator.uniform_iff_linear` | [Projection.lean:98](EffectiveMackeyGleason/Projection.lean#L98) |
| V. Global estimate | `EMG.dual_assembly` | [Main.lean:67](EffectiveMackeyGleason/Main.lean#L67) |
| V. Global estimate | `EMG.global_bound` | [Main.lean:78](EffectiveMackeyGleason/Main.lean#L78) |
| V.1. Norm closure and trace obstruction | `EMG.Closure.uhf_norm_closure` | [Closure.lean:126](EffectiveMackeyGleason/Closure.lean#L126) |
| V.1. Norm closure and trace obstruction | `EMG.Operator.norm_closure` | [Projection.lean:146](EffectiveMackeyGleason/Projection.lean#L146) |
| V.1. Norm closure and trace obstruction | `EMG.Closure.projection_density` | [Closure.lean:307](EffectiveMackeyGleason/Closure.lean#L307) |
| V.1. Norm closure and trace obstruction | `EMG.Closure.non_dyadic_obstruction` | [Closure.lean:234](EffectiveMackeyGleason/Closure.lean#L234) |
| V.1. Norm closure and trace obstruction | `EMG.Closure.one_third_not_dyadic` | [Closure.lean:173](EffectiveMackeyGleason/Closure.lean#L173) |
| V.2. Quotient reduction | `EMG.Quotient.pullback` | [Quotient.lean:226](EffectiveMackeyGleason/Quotient.lean#L226) |
| V.2. Quotient reduction | `EMG.Quotient.quantitative_descent` | [Quotient.lean:477](EffectiveMackeyGleason/Quotient.lean#L477) |
| V.2. Quotient reduction | `EMG.Quotient.uniform_iff` | [Quotient.lean:525](EffectiveMackeyGleason/Quotient.lean#L525) |
| V.2. Quotient reduction | `EMG.Quotient.finite_of_unbounded_corners` | [Quotient.lean:686](EffectiveMackeyGleason/Quotient.lean#L686) |
| V.2. Quotient reduction | `EMG.Operator.compact_dual` | [Projection.lean:13](EffectiveMackeyGleason/Projection.lean#L13) |
| V.2. Quotient reduction | `EMG.Operator.quotient_iff` | [Projection.lean:137](EffectiveMackeyGleason/Projection.lean#L137) |
| V.2. Quotient reduction | `EMG.Operator.quotient_bound` | [Transfer.lean:44](EffectiveMackeyGleason/Transfer.lean#L44) |
| V.3. Singular states and negative control | `EMG.Closure.cylinder_singular_state` | [Closure.lean:506](EffectiveMackeyGleason/Closure.lean#L506) |
| V.3. Singular states and negative control | `EMG.Normal.operator_obstruction` | [Normal.lean:156](EffectiveMackeyGleason/Normal.lean#L156) |
| V.3. Singular states and negative control | `EMG.Normal.exact_distances` | [Normal.lean:173](EffectiveMackeyGleason/Normal.lean#L173) |
| V.3. Singular states and negative control | `EMG.Normal.omitted_vector` | [Normal.lean:117](EffectiveMackeyGleason/Normal.lean#L117) |
| II.1. Complex means and Borel fit | `EMG.Invariant.complex_fourth` | [Invariant.lean:577](EffectiveMackeyGleason/Invariant.lean#L577) |
| II.1. Complex means and Borel fit | `EMG.BorelFit.averages` | [BorelFit.lean:170](EffectiveMackeyGleason/BorelFit.lean#L170) |
| II.1. Complex means and Borel fit | `EMG.BlockInputs.measurable_fit` | [BlockInputs.lean:53](EffectiveMackeyGleason/BlockInputs.lean#L53) |
| II.1. Complex means and Borel fit | `EMG.ScalarFit.local_borel` | [ScalarFit.lean:62](EffectiveMackeyGleason/ScalarFit.lean#L62) |
| II.2. Concrete real and complex slices | `EMG.RealPlane.quotient_topology` | [RealPlane.lean:446](EffectiveMackeyGleason/RealPlane.lean#L446) |
| II.2. Concrete real and complex slices | `EMG.Poles.smooth` | [Poles.lean:403](EffectiveMackeyGleason/Poles.lean#L403) |
| II.2. Concrete real and complex slices | `EMG.Invariant.integration` | [Invariant.lean:504](EffectiveMackeyGleason/Invariant.lean#L504) |
| II.2. Concrete real and complex slices | `EMG.RealSlice.realSlices` | [RealSlice.lean:271](EffectiveMackeyGleason/RealSlice.lean#L271) |
| II.2. Concrete real and complex slices | `EMG.ComplexCharts.matrix_ray` | [ComplexCharts.lean:353](EffectiveMackeyGleason/ComplexCharts.lean#L353) |
| II.2. Concrete real and complex slices | `EMG.Projective.move_pair` | [Projective.lean:74](EffectiveMackeyGleason/Projective.lean#L74) |
| II.2. Concrete real and complex slices | `EMG.BlockInputs.real_fit` | [BlockInputs.lean:79](EffectiveMackeyGleason/BlockInputs.lean#L79) |
| II.2. Concrete real and complex slices | `EMG.RayModulus.modulus` | [RayModulus.lean:96](EffectiveMackeyGleason/RayModulus.lean#L96) |
| II.2. Concrete real and complex slices | `EMG.RayModulus.continuous_envelope` | [RayModulus.lean:113](EffectiveMackeyGleason/RayModulus.lean#L113) |
| II.2. Concrete real and complex slices | `EMG.BlockInputs.scalar` | [BlockInputs.lean:74](EffectiveMackeyGleason/BlockInputs.lean#L74) |
| II.2. Concrete real and complex slices | `EMG.ScalarFit.unrestricted` | [ScalarFit.lean:34](EffectiveMackeyGleason/ScalarFit.lean#L34) |
| II.3. Double covers, integral routing and charges | `EMG.RegularGraph.construct` | [Lifts.lean:105](EffectiveMackeyGleason/Lifts.lean#L105) |
| II.3. Double covers, integral routing and charges | `EMG.RegularGraph.family_of_signings` | [Lifts.lean:114](EffectiveMackeyGleason/Lifts.lean#L114) |
| II.3. Double covers, integral routing and charges | `EMG.RegularGraph.factorization` | [RegularGraph.lean:78](EffectiveMackeyGleason/RegularGraph.lean#L78) |
| II.3. Double covers, integral routing and charges | `EMG.RegularGraph.routing_family` | [RegularGraph.lean:343](EffectiveMackeyGleason/RegularGraph.lean#L343) |
| II.3. Double covers, integral routing and charges | `EMG.IntegralFlow.of_cuts` | [IntegralFlow.lean:82](EffectiveMackeyGleason/IntegralFlow.lean#L82) |
| II.3. Double covers, integral routing and charges | `EMG.Boolean.routed` | [Boolean.lean:126](EffectiveMackeyGleason/Boolean.lean#L126) |
| II.3. Double covers, integral routing and charges | `EMG.Boolean.signed` | [Boolean.lean:256](EffectiveMackeyGleason/Boolean.lean#L256) |
| II.3. Double covers, integral routing and charges | `EMG.Charges.real_relation` | [Charges.lean:58](EffectiveMackeyGleason/Charges.lean#L58) |
| II.3. Double covers, integral routing and charges | `EMG.Charges.charge_of_graphs` | [Charges.lean:236](EffectiveMackeyGleason/Charges.lean#L236) |
| II.3. Double covers, integral routing and charges | `EMG.RegularGraph.boolean_correction` | [Lifts.lean:119](EffectiveMackeyGleason/Lifts.lean#L119) |
| II.3. Double covers, integral routing and charges | `EMG.Charges.clopen_fit` | [Charges.lean:380](EffectiveMackeyGleason/Charges.lean#L380) |
| IV.4.3. Rectangular paths and row cuts | `EMG.Operator.reflection_cost` | [Flip.lean:236](EffectiveMackeyGleason/Flip.lean#L236) |
| IV.4.3. Rectangular paths and row cuts | `EMG.Operator.FrameCuts.rows` | [Rectangle.lean:339](EffectiveMackeyGleason/Rectangle.lean#L339) |
| IV.4.3. Rectangular paths and row cuts | `EMG.Operator.finite_rectangle` | [Rectangle.lean:293](EffectiveMackeyGleason/Rectangle.lean#L293) |
| IV.4.3. Rectangular paths and row cuts | `EMG.Operator.proper_rectangle` | [Rectangle.lean:302](EffectiveMackeyGleason/Rectangle.lean#L302) |
| IV.4.3. Rectangular paths and row cuts | `EMG.Operator.FactorMeasure.ninth_rectangle` | [RowGeometry.lean:398](EffectiveMackeyGleason/RowGeometry.lean#L398) |
| IV.4.3. Rectangular paths and row cuts | `EMG.Operator.matrix_rectangle` | [RowGeometry.lean:548](EffectiveMackeyGleason/RowGeometry.lean#L548) |
| IV.4.3. Rectangular paths and row cuts | `EMG.Operator.matrix_large_rectangle` | [RowGeometry.lean:564](EffectiveMackeyGleason/RowGeometry.lean#L564) |
| IV.6. Matrix spectral laws and a common balanced cut | `EMG.Compression.matrix_momentLaw` | [Moments.lean:155](EffectiveMackeyGleason/Moments.lean#L155) |
| IV.6. Matrix spectral laws and a common balanced cut | `EMG.Compression.matrix_variance` | [Moments.lean:175](EffectiveMackeyGleason/Moments.lean#L175) |
| IV.6. Matrix spectral laws and a common balanced cut | `EMG.Compression.matrix_mesh` | [Moments.lean:221](EffectiveMackeyGleason/Moments.lean#L221) |
| IV.6. Matrix spectral laws and a common balanced cut | `EMG.Balanced.choose_cut` | [Balanced.lean:107](EffectiveMackeyGleason/Balanced.lean#L107) |
| IV.6. Matrix spectral laws and a common balanced cut | `EMG.Flat.capture` | [Flat.lean:165](EffectiveMackeyGleason/Flat.lean#L165) |
| IV.6. Matrix spectral laws and a common balanced cut | `EMG.MatrixCut.common` | [MatrixCut.lean:51](EffectiveMackeyGleason/MatrixCut.lean#L51) |
| IV.6. Matrix spectral laws and a common balanced cut | `EMG.MatrixCut.matrix_compression` | [MatrixNode.lean:62](EffectiveMackeyGleason/MatrixNode.lean#L62) |
| IV.6. Tracial and central compression | `EMG.Averaging.simultaneous` | [Averaging.lean:73](EffectiveMackeyGleason/Averaging.lean#L73) |
| IV.6. Tracial and central compression | `EMG.TracialCut.balanced_domination` | [HalvingCut.lean:51](EffectiveMackeyGleason/HalvingCut.lean#L51) |
| IV.6. Tracial and central compression | `EMG.TracialCut.common_gain` | [Dixmier.lean:67](EffectiveMackeyGleason/Dixmier.lean#L67) |
| IV.6. Tracial and central compression | `EMG.TracialCut.one_step` | [FactorCut.lean:61](EffectiveMackeyGleason/FactorCut.lean#L61) |
| IV.6. Tracial and central compression | `EMG.Compression.character_compression` | [CharacterMesh.lean:78](EffectiveMackeyGleason/CharacterMesh.lean#L78) |
| IV.6. Tracial and central compression | `EMG.CenterCut.central_compression` | [CharacterCut.lean:34](EffectiveMackeyGleason/CharacterCut.lean#L34) |
| V.1. Matrix tower | `EMG.Tower.step_injective` | [Tower.lean:354](EffectiveMackeyGleason/Tower.lean#L354) |
| V.1. Matrix tower | `EMG.Tower.step_trace` | [Tower.lean:357](EffectiveMackeyGleason/Tower.lean#L357) |
| V.1. Matrix tower | `EMG.Tower.dense` | [Tower.lean:211](EffectiveMackeyGleason/Tower.lean#L211) |
| V.1. Matrix tower | `EMG.Tower.fit_cofinal` | [Tower.lean:234](EffectiveMackeyGleason/Tower.lean#L234) |
| V.1. Matrix tower | `EMG.Tower.dyadic` | [Tower.lean:322](EffectiveMackeyGleason/Tower.lean#L322) |
| V.3. Cylinder projections | `EMG.Cylinder.mass` | [Cylinder.lean:93](EffectiveMackeyGleason/Cylinder.lean#L93) |
| V.3. Cylinder projections | `EMG.Cylinder.independent` | [Cylinder.lean:98](EffectiveMackeyGleason/Cylinder.lean#L98) |
| V.3. Cylinder projections | `EMG.Cylinder.obstruction` | [Cylinder.lean:345](EffectiveMackeyGleason/Cylinder.lean#L345) |
| V.3. Cylinder projections | `EMG.Cylinder.order_obstruction` | [Cylinder.lean:390](EffectiveMackeyGleason/Cylinder.lean#L390) |
| V.3. Cylinder projections | `EMG.Cylinder.third_exists` | [Cylinder.lean:485](EffectiveMackeyGleason/Cylinder.lean#L485) |
| Signed root and capacity | `EMG.SharpCapacity.kappa_bounds` | [SharpCapacity.lean:27](EffectiveMackeyGleason/SharpCapacity.lean#L27) |
| Signed root and capacity | `EMG.SharpCapacity.linearization` | [SharpCapacity.lean:320](EffectiveMackeyGleason/SharpCapacity.lean#L320) |
| Signed root and capacity | `EMG.SharpCapacity.linearization_decimal` | [SharpCapacity.lean:325](EffectiveMackeyGleason/SharpCapacity.lean#L325) |
| Sharp charges | `EMG.Boolean.integer_budget` | [Boolean.lean:183](EffectiveMackeyGleason/Boolean.lean#L183) |
| Sharp charges | `EMG.Boolean.balanced_lists` | [Boolean.lean:224](EffectiveMackeyGleason/Boolean.lean#L224) |
| Sharp charges | `EMG.Charges.sharp_charge` | [Charges.lean:197](EffectiveMackeyGleason/Charges.lean#L197) |
| Sharp charges | `EMG.BalancedCharge.correction` | [BalancedCharge.lean:81](EffectiveMackeyGleason/BalancedCharge.lean#L81) |
| Scalar relations and field constants | `EMG.SharpScalar.S_borel` | [SharpScalar.lean:439](EffectiveMackeyGleason/SharpScalar.lean#L439) |
| Scalar relations and field constants | `EMG.SharpScalar.S_unrestricted` | [SharpScalar.lean:445](EffectiveMackeyGleason/SharpScalar.lean#L445) |
| Scalar relations and field constants | `EMG.SharpField.complexC2U` | [SharpField.lean:272](EffectiveMackeyGleason/SharpField.lean#L272) |
| Scalar relations and field constants | `EMG.SharpField.complexC2B` | [SharpField.lean:282](EffectiveMackeyGleason/SharpField.lean#L282) |
| Scalar relations and field constants | `EMG.SharpField.realC2U` | [SharpField.lean:292](EffectiveMackeyGleason/SharpField.lean#L292) |
| Scalar relations and field constants | `EMG.SharpField.realC2B` | [SharpField.lean:302](EffectiveMackeyGleason/SharpField.lean#L302) |
| Scalar relations and field constants | `EMG.SharpField.complexC3U` | [SharpField.lean:277](EffectiveMackeyGleason/SharpField.lean#L277) |
| Scalar relations and field constants | `EMG.SharpField.complexC3B` | [SharpField.lean:287](EffectiveMackeyGleason/SharpField.lean#L287) |
| Scalar relations and field constants | `EMG.SharpField.realC3U` | [SharpField.lean:297](EffectiveMackeyGleason/SharpField.lean#L297) |
| Scalar relations and field constants | `EMG.SharpField.realC3B` | [SharpField.lean:307](EffectiveMackeyGleason/SharpField.lean#L307) |
| Odd part and fixed rows | `EMG.Sharp.row_from_copies` | [RowPrices.lean:31](EffectiveMackeyGleason/RowPrices.lean#L31) |
| Odd part and fixed rows | `EMG.Sharp.copy_fit` | [SharpAssembly.lean:68](EffectiveMackeyGleason/SharpAssembly.lean#L68) |
| Odd part and fixed rows | `EMG.OrthogonalRows.rectangle_defect` | [OrthogonalRows.lean:333](EffectiveMackeyGleason/OrthogonalRows.lean#L333) |
| Odd part and fixed rows | `EMG.OrthogonalRows.rectangle_fit` | [OrthogonalRows.lean:365](EffectiveMackeyGleason/OrthogonalRows.lean#L365) |
| Odd part and fixed rows | `EMG.OddFit.two_chains` | [OddFit.lean:74](EffectiveMackeyGleason/OddFit.lean#L74) |
| Odd part and fixed rows | `EMG.OddFit.threshold_replacement` | [OddFit.lean:182](EffectiveMackeyGleason/OddFit.lean#L182) |
| Odd part and fixed rows | `EMG.Pricing.separator` | [Pricing.lean:43](EffectiveMackeyGleason/Pricing.lean#L43) |
| Penalized corner | `EMG.Penalty.select` | [Penalty.lean:21](EffectiveMackeyGleason/Penalty.lean#L21) |
| Penalized corner | `EMG.Penalty.deletion` | [Penalty.lean:61](EffectiveMackeyGleason/Penalty.lean#L61) |
| Penalized corner | `EMG.Penalty.complement` | [Penalty.lean:73](EffectiveMackeyGleason/Penalty.lean#L73) |
| Penalized corner | `EMG.Penalty.reflected` | [Penalty.lean:82](EffectiveMackeyGleason/Penalty.lean#L82) |
| Penalized corner | `EMG.Penalty.central` | [Penalty.lean:96](EffectiveMackeyGleason/Penalty.lean#L96) |
| Synchronized elimination | `EMG.Sync.plan_of_trials` | [TableCut.lean:92](EffectiveMackeyGleason/TableCut.lean#L92) |
| Synchronized elimination | `EMG.Sync.iterate` | [Sync.lean:113](EffectiveMackeyGleason/Sync.lean#L113) |
| Synchronized elimination | `EMG.Sync.fit_finite` | [Elimination.lean:80](EffectiveMackeyGleason/Elimination.lean#L80) |
| Synchronized elimination | `EMG.Sync.fit_low` | [Elimination.lean:91](EffectiveMackeyGleason/Elimination.lean#L91) |
| Synchronized elimination | `EMG.Sharp.absorb` | [SharpBounds.lean:85](EffectiveMackeyGleason/SharpBounds.lean#L85) |
| Final four bands | `EMG.Sharp.complex_unrestricted` | [SharpMain.lean:86](EffectiveMackeyGleason/SharpMain.lean#L86) |
| Final four bands | `EMG.Sharp.complex_borel` | [SharpMain.lean:90](EffectiveMackeyGleason/SharpMain.lean#L90) |
| Final four bands | `EMG.Sharp.real_unrestricted` | [SharpMain.lean:94](EffectiveMackeyGleason/SharpMain.lean#L94) |
| Final four bands | `EMG.Sharp.real_borel` | [SharpMain.lean:98](EffectiveMackeyGleason/SharpMain.lean#L98) |
| Final four bands | `EMG.Sharp.spectral` | [SharpAssembly.lean:132](EffectiveMackeyGleason/SharpAssembly.lean#L132) |
| Exceptional and special summands | `EMG.Sharp.strict_linearization` | [SharpEndpoints.lean:12](EffectiveMackeyGleason/SharpEndpoints.lean#L12) |
| Exceptional and special summands | `EMG.Sharp.jordan_unrestricted` | [SharpEndpoints.lean:38](EffectiveMackeyGleason/SharpEndpoints.lean#L38) |
| Exceptional and special summands | `EMG.Sharp.jordan_borel` | [SharpEndpoints.lean:49](EffectiveMackeyGleason/SharpEndpoints.lean#L49) |
| Exceptional and special summands | `EMG.Jordan.reduction` | [Jordan.lean:197](EffectiveMackeyGleason/Jordan.lean#L197) |
| Exceptional and special summands | `EMG.Jordan.jordanU` | [Jordan.lean:192](EffectiveMackeyGleason/Jordan.lean#L192) |
| Exceptional and special summands | `EMG.Jordan.jordanB` | [Jordan.lean:194](EffectiveMackeyGleason/Jordan.lean#L194) |
| Synchronized elimination | `EMG.Sync.expected` | [MirrorBudget.lean:27](EffectiveMackeyGleason/MirrorBudget.lean#L27) |
| Synchronized elimination | `EMG.Sync.terminal_variance` | [MirrorBudget.lean:43](EffectiveMackeyGleason/MirrorBudget.lean#L43) |
| Synchronized elimination | `EMG.Sync.mesh_of_schedule` | [TableCut.lean:130](EffectiveMackeyGleason/TableCut.lean#L130) |
| Mirror grid and spectral decay | `EffectiveMackeyGleason.Matching.symmetry_sq` | [MatrixMatching.lean:25](EffectiveMackeyGleason/MatrixMatching.lean#L25) |
| Mirror grid and spectral decay | `EffectiveMackeyGleason.Matching.symmetry_star` | [MatrixMatching.lean:39](EffectiveMackeyGleason/MatrixMatching.lean#L39) |
| Mirror grid and spectral decay | `EffectiveMackeyGleason.Matching.projection_average` | [MatrixMatching.lean:125](EffectiveMackeyGleason/MatrixMatching.lean#L125) |
| Mirror grid and spectral decay | `EffectiveMackeyGleason.MirrorGrid.checked_rows` | [MirrorCells.lean:265](EffectiveMackeyGleason/MirrorCells.lean#L265) |
| Mirror grid and spectral decay | `EffectiveMackeyGleason.MirrorGrid.grid_bound` | [MirrorGrid.lean:241](EffectiveMackeyGleason/MirrorGrid.lean#L241) |
| Mirror grid and spectral decay | `EffectiveMackeyGleason.Mirror.grid_verified` | [MirrorLink.lean:71](EffectiveMackeyGleason/MirrorLink.lean#L71) |
| Mirror grid and spectral decay | `EffectiveMackeyGleason.Mirror.sampled_contraction_verified` | [MirrorLink.lean:85](EffectiveMackeyGleason/MirrorLink.lean#L85) |
| Mirror grid and spectral decay | `EffectiveMackeyGleason.Mirror.common_cut_verified` | [MirrorLink.lean:94](EffectiveMackeyGleason/MirrorLink.lean#L94) |
| Regular graph supply | `EMG.Network.Ramanujan.bipartite` | [NetworkRamanujan.lean:14](EffectiveMackeyGleason/NetworkRamanujan.lean#L14) |
| Regular graph supply | `EMG.RegularGraph.mss` | [RegularSupply.lean:34](EffectiveMackeyGleason/RegularSupply.lean#L34) |
| Regular graph supply | `EMG.SharpCapacity.expanders` | [DartRamanujan.lean:28](EffectiveMackeyGleason/DartRamanujan.lean#L28) |
| Regular graph supply | `EMG.Boolean.additive_approximation` | [RegularSupplyBoolean.lean:72](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L72) |
| Regular graph supply | `EMG.Sharp.Supplied.theorem_of_bands` | [RegularSupplyEndpoints.lean:20](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L20) |
| Cut counting | `EMG.TightCharge.Pairing.exponential_bound` | [MixedBounds.lean:67](EffectiveMackeyGleason/MixedBounds.lean#L67) |
| Cut counting | `EMG.TightCharge.Pairing.large_cuts_suffice` | [MixedThreshold.lean:17](EffectiveMackeyGleason/MixedThreshold.lean#L17) |
| Cut counting | `EMG.TightCharge.entropy_surplus` | [MixedFamily.lean:14](EffectiveMackeyGleason/MixedFamily.lean#L14) |
| Cut counting | `EMG.TightCharge.pairing_exists` | [MixedFamily.lean:22](EffectiveMackeyGleason/MixedFamily.lean#L22) |
| Cut counting | `EMG.TightCharge.family` | [MixedFamily.lean:48](EffectiveMackeyGleason/MixedFamily.lean#L48) |
| Dual calculus | `EMG.Differential.trace_derivative` | [DifferentialSpectral.lean:206](EffectiveMackeyGleason/DifferentialSpectral.lean#L206) |
| Dual calculus | `EMG.Differential.potential_derivative` | [DifferentialPotential.lean:57](EffectiveMackeyGleason/DifferentialPotential.lean#L57) |
| Dual calculus | `EMG.Differential.signed_derivative` | [DifferentialTransport.lean:151](EffectiveMackeyGleason/DifferentialTransport.lean#L151) |
| Dual calculus | `EMG.DualSpectral.mass` | [DualSpectral.lean:124](EffectiveMackeyGleason/DualSpectral.lean#L124) |
| Dual calculus | `EMG.DualSpectral.test_derivative` | [DualCalculus.lean:61](EffectiveMackeyGleason/DualCalculus.lean#L61) |
| Dual calculus | `EMG.DualSpectral.full_transport` | [DualCalculus.lean:101](EffectiveMackeyGleason/DualCalculus.lean#L101) |
| Dual calculus | `EMG.MatrixTransport.uniform_constant` | [UniformMatrix.lean:20](EffectiveMackeyGleason/UniformMatrix.lean#L20) |
| Projection estimates | `EMG.RayField.geometry` | [RayFieldGeometry.lean:9](EffectiveMackeyGleason/RayFieldGeometry.lean#L9) |
| Projection estimates | `EMG.RayField.local_fit` | [RayFieldFit.lean:59](EffectiveMackeyGleason/RayFieldFit.lean#L59) |
| Projection estimates | `EMG.RayField.borel_field` | [RayFieldProduct.lean:64](EffectiveMackeyGleason/RayFieldProduct.lean#L64) |
| Projection estimates | `EMG.ThreeByThree.unrestricted` | [ThreeByThree.lean:86](EffectiveMackeyGleason/ThreeByThree.lean#L86) |
| Projection estimates | `EMG.ThreeByThree.local_borel` | [ThreeByThree.lean:95](EffectiveMackeyGleason/ThreeByThree.lean#L95) |
| Finite trials | `EMG.Realize.trial_law` | [RealizeLaw.lean:52](EffectiveMackeyGleason/RealizeLaw.lean#L52) |
| Finite trials | `EMG.Realize.program` | [RealizeProgram.lean:69](EffectiveMackeyGleason/RealizeProgram.lean#L69) |
| Finite trials | `EMG.Realize.matrix_swaps` | [ExchangeMatrix.lean:47](EffectiveMackeyGleason/ExchangeMatrix.lean#L47) |
| Finite trials | `EMG.Realize.common_cut_mesh` | [RealizeCommon.lean:14](EffectiveMackeyGleason/RealizeCommon.lean#L14) |
| Finite trials | `EMG.Realize.matrix_realization` | [RealizeFinite.lean:50](EffectiveMackeyGleason/RealizeFinite.lean#L50) |
| Finite trials | `EMG.Realize.matrix_estimate` | [RealizeFinite.lean:57](EffectiveMackeyGleason/RealizeFinite.lean#L57) |

| Result | Declaration | Source |
|---|---|---|
| FinitePlane | `EMG.FinitePlane.unrestricted` | [PlaneTheorem.lean:54](EffectiveMackeyGleason/PlaneTheorem.lean#L54) |
| FinitePlane | `EMG.FinitePlane.local_borel` | [PlaneTheorem.lean:61](EffectiveMackeyGleason/PlaneTheorem.lean#L61) |
| FinitePlane | `EMG.FinitePlane.exact_extension` | [PlaneTheorem.lean:67](EffectiveMackeyGleason/PlaneTheorem.lean#L67) |
| Realize | `EMG.Realize.cuts_unrestricted` | [PlaneCuts.lean:49](EffectiveMackeyGleason/PlaneCuts.lean#L49) |
| Realize | `EMG.Realize.cuts_local_borel` | [PlaneCuts.lean:54](EffectiveMackeyGleason/PlaneCuts.lean#L54) |
| Tail | `EMG.Tail.rectangle_of_transport` | [TailRectangle.lean:48](EffectiveMackeyGleason/TailRectangle.lean#L48) |
| Tail | `EMG.Tail.even92` | [TailEven.lean:32](EffectiveMackeyGleason/TailEven.lean#L32) |
| Tail | `EMG.Tail.blocks282` | [TailBlocks.lean:46](EffectiveMackeyGleason/TailBlocks.lean#L46) |
| SharedLine | `EMG.SharedLine.scalar_fit` | [SharedScalar.lean:24](EffectiveMackeyGleason/SharedScalar.lean#L24) |
| SharedCosts | `EMG.SharedCosts.low_orders` | [SharedCosts.lean:35](EffectiveMackeyGleason/SharedCosts.lean#L35) |
| SharedPair | `EMG.SharedPair.complex` | [SharedPair.lean:69](EffectiveMackeyGleason/SharedPair.lean#L69) |
| SharedPair | `EMG.SharedPair.real` | [SharedPair.lean:74](EffectiveMackeyGleason/SharedPair.lean#L74) |
| SharedThree | `EMG.SharedThree.three_fit` | [SharedEquator.lean:133](EffectiveMackeyGleason/SharedEquator.lean#L133) |
| Codebook | `EMG.Codebook.schedule` | [CodebookCuts.lean:75](EffectiveMackeyGleason/CodebookCuts.lean#L75) |
| Codebook | `EMG.Codebook.spectral_gain` | [CodebookSpectral.lean:48](EffectiveMackeyGleason/CodebookSpectral.lean#L48) |
| Joint | `EffectiveMackeyGleason.Joint.seven_peaks` | [JointCertificates.lean:25](EffectiveMackeyGleason/JointCertificates.lean#L25) |
| Joint | `EffectiveMackeyGleason.Joint.R7_exact` | [JointCertificates.lean:37](EffectiveMackeyGleason/JointCertificates.lean#L37) |
| Joint | `EffectiveMackeyGleason.Joint.R7_lt` | [JointCertificates.lean:41](EffectiveMackeyGleason/JointCertificates.lean#L41) |
| Joint | `EffectiveMackeyGleason.Joint.sampled_contraction` | [JointTails.lean:58](EffectiveMackeyGleason/JointTails.lean#L58) |
| Pooled | `EMG.Pooled.Window.corner_budget` | [PooledCorner.lean:91](EffectiveMackeyGleason/PooledCorner.lean#L91) |
| Panel | `EMG.Panel.decay` | [PanelExperiment.lean:37](EffectiveMackeyGleason/PanelExperiment.lean#L37) |
| Panel | `EMG.Panel.Trial.error` | [PanelTrials.lean:46](EffectiveMackeyGleason/PanelTrials.lean#L46) |
| Panel | `EMG.Panel.recursion` | [PanelTrials.lean:128](EffectiveMackeyGleason/PanelTrials.lean#L128) |
| Panel | `EMG.Panel.finite` | [PanelEstimate.lean:20](EffectiveMackeyGleason/PanelEstimate.lean#L20) |
| Panel | `EMG.Panel.rounding` | [PanelEstimate.lean:40](EffectiveMackeyGleason/PanelEstimate.lean#L40) |
| Panel | `EMG.Panel.pooled` | [PanelEstimate.lean:50](EffectiveMackeyGleason/PanelEstimate.lean#L50) |
| Panel | `EMG.Panel.three_fit` | [PanelLocal.lean:43](EffectiveMackeyGleason/PanelLocal.lean#L43) |
| Panel | `EMG.Panel.infinite` | [PanelLocal.lean:80](EffectiveMackeyGleason/PanelLocal.lean#L80) |
| Panel | `EMG.Panel.complex_unrestricted` | [PanelBands.lean:88](EffectiveMackeyGleason/PanelBands.lean#L88) |
| Panel | `EMG.Panel.complex_local_borel` | [PanelBands.lean:95](EffectiveMackeyGleason/PanelBands.lean#L95) |
| Panel | `EMG.Panel.real_unrestricted` | [PanelBands.lean:102](EffectiveMackeyGleason/PanelBands.lean#L102) |
| Panel | `EMG.Panel.real_local_borel` | [PanelBands.lean:109](EffectiveMackeyGleason/PanelBands.lean#L109) |
| Panel | `EMG.Panel.jordan_unrestricted` | [PanelJordan.lean:51](EffectiveMackeyGleason/PanelJordan.lean#L51) |
| Panel | `EMG.Panel.jordan_local_borel` | [PanelJordan.lean:58](EffectiveMackeyGleason/PanelJordan.lean#L58) |

<details>
<summary>Complete index by module</summary>

**Accounts (5)**

- `EMG.Accounts.support` [Accounts.lean:20](EffectiveMackeyGleason/Accounts.lean#L20)
- `EMG.Accounts.internal_bound` [Accounts.lean:40](EffectiveMackeyGleason/Accounts.lean#L40)
- `EMG.Accounts.split_charge` [Accounts.lean:51](EffectiveMackeyGleason/Accounts.lean#L51)
- `EMG.Accounts.level_bound` [Accounts.lean:75](EffectiveMackeyGleason/Accounts.lean#L75)
- `EMG.Accounts.merge_charge` [Accounts.lean:82](EffectiveMackeyGleason/Accounts.lean#L82)

**AlbertComplex (4)**

- `EMG.Jordan.Albert.ray_subset` [AlbertComplex.lean:32](EffectiveMackeyGleason/AlbertComplex.lean#L32)
- `EMG.Jordan.Albert.rightAdd` [AlbertComplex.lean:43](EffectiveMackeyGleason/AlbertComplex.lean#L43)
- `EMG.Jordan.Albert.pairChart` [AlbertComplex.lean:50](EffectiveMackeyGleason/AlbertComplex.lean#L50)
- `EMG.Jordan.Albert.fixedChart` [AlbertComplex.lean:63](EffectiveMackeyGleason/AlbertComplex.lean#L63)

**AlbertCover (1)**

- `EMG.Jordan.Albert.exceptionalFit` [AlbertCover.lean:50](EffectiveMackeyGleason/AlbertCover.lean#L50)

**AlbertDigits (5)**

- `EMG.Jordan.Albert.threshold` [AlbertDigits.lean:12](EffectiveMackeyGleason/AlbertDigits.lean#L12)
- `EMG.Jordan.Albert.digit` [AlbertDigits.lean:20](EffectiveMackeyGleason/AlbertDigits.lean#L20)
- `EMG.Jordan.Albert.diagonalBudget` [AlbertDigits.lean:40](EffectiveMackeyGleason/AlbertDigits.lean#L40)
- `EMG.Jordan.Albert.vectorDigit` [AlbertDigits.lean:62](EffectiveMackeyGleason/AlbertDigits.lean#L62)
- `EMG.Jordan.Albert.signedBudget` [AlbertDigits.lean:94](EffectiveMackeyGleason/AlbertDigits.lean#L94)

**AlbertEmbedding (5)**

- `EMG.Jordan.Albert.Chart.axes_self` [AlbertEmbedding.lean:28](EffectiveMackeyGleason/AlbertEmbedding.lean#L28)
- `EMG.Jordan.Albert.Chart.products` [AlbertEmbedding.lean:32](EffectiveMackeyGleason/AlbertEmbedding.lean#L32)
- `EMG.Jordan.Albert.Chart.axes_norm` [AlbertEmbedding.lean:62](EffectiveMackeyGleason/AlbertEmbedding.lean#L62)
- `EMG.Jordan.Albert.Chart.axes_continuous` [AlbertEmbedding.lean:75](EffectiveMackeyGleason/AlbertEmbedding.lean#L75)
- `EMG.Jordan.Albert.Chart.axes_injective` [AlbertEmbedding.lean:99](EffectiveMackeyGleason/AlbertEmbedding.lean#L99)

**AlbertFields (10)**

- `EMG.Jordan.Albert.slot_apply` [AlbertFields.lean:27](EffectiveMackeyGleason/AlbertFields.lean#L27)
- `EMG.Jordan.Albert.decompose` [AlbertFields.lean:34](EffectiveMackeyGleason/AlbertFields.lean#L34)
- `EMG.Jordan.Albert.corner_sub` [AlbertFields.lean:54](EffectiveMackeyGleason/AlbertFields.lean#L54)
- `EMG.Jordan.Albert.half` [AlbertFields.lean:79](EffectiveMackeyGleason/AlbertFields.lean#L79)
- `EMG.Jordan.Albert.positiveDiag` [AlbertFields.lean:89](EffectiveMackeyGleason/AlbertFields.lean#L89)
- `EMG.Jordan.Albert.ofMatrix` [AlbertFields.lean:101](EffectiveMackeyGleason/AlbertFields.lean#L101)
- `EMG.Jordan.Albert.hermitian` [AlbertFields.lean:107](EffectiveMackeyGleason/AlbertFields.lean#L107)
- `EMG.Jordan.Albert.zeroProducts` [AlbertFields.lean:113](EffectiveMackeyGleason/AlbertFields.lean#L113)
- `EMG.Jordan.Albert.bits_subset` [AlbertFields.lean:117](EffectiveMackeyGleason/AlbertFields.lean#L117)
- `EMG.Jordan.Albert.corner_mem` [AlbertFields.lean:125](EffectiveMackeyGleason/AlbertFields.lean#L125)

**AlbertLayers (6)**

- `EMG.Jordan.Albert.Budget.zero` [AlbertLayers.lean:19](EffectiveMackeyGleason/AlbertLayers.lean#L19)
- `EMG.Jordan.Albert.Budget.atom` [AlbertLayers.lean:22](EffectiveMackeyGleason/AlbertLayers.lean#L22)
- `EMG.Jordan.Albert.Budget.add` [AlbertLayers.lean:25](EffectiveMackeyGleason/AlbertLayers.lean#L25)
- `EMG.Jordan.Albert.Layers.enlarge` [AlbertLayers.lean:37](EffectiveMackeyGleason/AlbertLayers.lean#L37)
- `EMG.Jordan.Albert.layerValue` [AlbertLayers.lean:43](EffectiveMackeyGleason/AlbertLayers.lean#L43)
- `EMG.Jordan.Albert.peelClosure` [AlbertLayers.lean:67](EffectiveMackeyGleason/AlbertLayers.lean#L67)

**AlbertMatrix (2)**

- `EMG.Jordan.Albert.square` [AlbertMatrix.lean:13](EffectiveMackeyGleason/AlbertMatrix.lean#L13)
- `EMG.Jordan.Albert.projections_eq` [AlbertMatrix.lean:39](EffectiveMackeyGleason/AlbertMatrix.lean#L39)

**AlbertPhases (6)**

- `EMG.Jordan.Albert.phaseCancel` [AlbertPhases.lean:13](EffectiveMackeyGleason/AlbertPhases.lean#L13)
- `EMG.Jordan.Albert.Frame.norm_axis` [AlbertPhases.lean:26](EffectiveMackeyGleason/AlbertPhases.lean#L26)
- `EMG.Jordan.Albert.Frame.axes` [AlbertPhases.lean:32](EffectiveMackeyGleason/AlbertPhases.lean#L32)
- `EMG.Jordan.Albert.Frame.scalarEdge` [AlbertPhases.lean:42](EffectiveMackeyGleason/AlbertPhases.lean#L42)
- `EMG.Jordan.Albert.Frame.axis_continuous` [AlbertPhases.lean:52](EffectiveMackeyGleason/AlbertPhases.lean#L52)
- `EMG.Jordan.Albert.Frame.push_iff` [AlbertPhases.lean:62](EffectiveMackeyGleason/AlbertPhases.lean#L62)

**AlbertPlanes (3)**

- `EMG.Jordan.Albert.cut_apply` [AlbertPlanes.lean:20](EffectiveMackeyGleason/AlbertPlanes.lean#L20)
- `EMG.Jordan.Albert.cut_inner` [AlbertPlanes.lean:23](EffectiveMackeyGleason/AlbertPlanes.lean#L23)
- `EMG.Jordan.Albert.plane_apply` [AlbertPlanes.lean:49](EffectiveMackeyGleason/AlbertPlanes.lean#L49)

**AlbertProducts (5)**

- `EMG.Jordan.Albert.leftAdd` [AlbertProducts.lean:21](EffectiveMackeyGleason/AlbertProducts.lean#L21)
- `EMG.Jordan.Albert.conjugateAdd` [AlbertProducts.lean:28](EffectiveMackeyGleason/AlbertProducts.lean#L28)
- `EMG.Jordan.Albert.twist_star` [AlbertProducts.lean:36](EffectiveMackeyGleason/AlbertProducts.lean#L36)
- `EMG.Jordan.Albert.action` [AlbertProducts.lean:42](EffectiveMackeyGleason/AlbertProducts.lean#L42)
- `EMG.Jordan.Albert.gram` [AlbertProducts.lean:57](EffectiveMackeyGleason/AlbertProducts.lean#L57)

**AlbertRead (7)**

- `EMG.Jordan.Albert.Frame.norm_direction` [AlbertRead.lean:37](EffectiveMackeyGleason/AlbertRead.lean#L37)
- `EMG.Jordan.Albert.Frame.push_read` [AlbertRead.lean:42](EffectiveMackeyGleason/AlbertRead.lean#L42)
- `EMG.Jordan.Albert.Frame.read_push` [AlbertRead.lean:52](EffectiveMackeyGleason/AlbertRead.lean#L52)
- `EMG.Jordan.Albert.Frame.model_image` [AlbertRead.lean:63](EffectiveMackeyGleason/AlbertRead.lean#L63)
- `EMG.Jordan.Albert.Frame.fit` [AlbertRead.lean:74](EffectiveMackeyGleason/AlbertRead.lean#L74)
- `EMG.Jordan.Albert.Chart.orthogonal` [AlbertRead.lean:90](EffectiveMackeyGleason/AlbertRead.lean#L90)
- `EMG.Jordan.Albert.Chart.decode_apply` [AlbertRead.lean:117](EffectiveMackeyGleason/AlbertRead.lean#L117)

**AlbertReal (3)**

- `EMG.Jordan.Albert.Frame.bits` [AlbertReal.lean:26](EffectiveMackeyGleason/AlbertReal.lean#L26)
- `EMG.Jordan.Albert.Frame.ray` [AlbertReal.lean:30](EffectiveMackeyGleason/AlbertReal.lean#L30)
- `EMG.Jordan.Albert.realChart` [AlbertReal.lean:45](EffectiveMackeyGleason/AlbertReal.lean#L45)

**AlbertReduction (3)**

- `EMG.Jordan.Albert.ScalarFits.localFits` [AlbertReduction.lean:26](EffectiveMackeyGleason/AlbertReduction.lean#L26)
- `EMG.Jordan.Albert.scalarFit` [AlbertReduction.lean:43](EffectiveMackeyGleason/AlbertReduction.lean#L43)
- `EMG.Jordan.Albert.matrixFit` [AlbertReduction.lean:48](EffectiveMackeyGleason/AlbertReduction.lean#L48)

**AlbertScalar (10)**

- `EMG.Jordan.Albert.Chart.second_unit` [AlbertScalar.lean:23](EffectiveMackeyGleason/AlbertScalar.lean#L23)
- `EMG.Jordan.Albert.Chart.encode_norm` [AlbertScalar.lean:29](EffectiveMackeyGleason/AlbertScalar.lean#L29)
- `EMG.Jordan.Albert.Chart.decode_encode` [AlbertScalar.lean:39](EffectiveMackeyGleason/AlbertScalar.lean#L39)
- `EMG.Jordan.Albert.Chart.encode_mem` [AlbertScalar.lean:49](EffectiveMackeyGleason/AlbertScalar.lean#L49)
- `EMG.Jordan.Albert.Chart.encode_decode` [AlbertScalar.lean:53](EffectiveMackeyGleason/AlbertScalar.lean#L53)
- `EMG.Jordan.Albert.Chart.half_encode` [AlbertScalar.lean:74](EffectiveMackeyGleason/AlbertScalar.lean#L74)
- `EMG.Jordan.Albert.Chart.map_corner` [AlbertScalar.lean:81](EffectiveMackeyGleason/AlbertScalar.lean#L81)
- `EMG.Jordan.Albert.Chart.read_corner` [AlbertScalar.lean:90](EffectiveMackeyGleason/AlbertScalar.lean#L90)
- `EMG.Jordan.Albert.Chart.test_image` [AlbertScalar.lean:101](EffectiveMackeyGleason/AlbertScalar.lean#L101)
- `EMG.Jordan.Albert.Chart.fit` [AlbertScalar.lean:116](EffectiveMackeyGleason/AlbertScalar.lean#L116)

**AlbertValues (2)**

- `EMG.Jordan.Albert.zeroLayers` [AlbertValues.lean:12](EffectiveMackeyGleason/AlbertValues.lean#L12)
- `EMG.Jordan.Albert.comparisonFunction` [AlbertValues.lean:16](EffectiveMackeyGleason/AlbertValues.lean#L16)

**Assembly (7)**

- `EMG.ball_cost` [Assembly.lean:13](EffectiveMackeyGleason/Assembly.lean#L13)
- `EMG.rescale` [Assembly.lean:22](EffectiveMackeyGleason/Assembly.lean#L22)
- `EMG.partition_cost` [Assembly.lean:49](EffectiveMackeyGleason/Assembly.lean#L49)
- `EMG.absorb_cost` [Assembly.lean:60](EffectiveMackeyGleason/Assembly.lean#L60)
- `EMG.finite_absorption` [Assembly.lean:73](EffectiveMackeyGleason/Assembly.lean#L73)
- `EMG.infinite_bound` [Assembly.lean:93](EffectiveMackeyGleason/Assembly.lean#L93)
- `EMG.bw_assembly` [Assembly.lean:115](EffectiveMackeyGleason/Assembly.lean#L115)

**Averaging (6)**

- `EMG.Averaging.unit_le` [Averaging.lean:14](EffectiveMackeyGleason/Averaging.lean#L14)
- `EMG.Averaging.contract` [Averaging.lean:25](EffectiveMackeyGleason/Averaging.lean#L25)
- `EMG.Averaging.stable` [Averaging.lean:35](EffectiveMackeyGleason/Averaging.lean#L35)
- `EMG.Averaging.trace_act` [Averaging.lean:57](EffectiveMackeyGleason/Averaging.lean#L57)
- `EMG.Averaging.trace_hull` [Averaging.lean:60](EffectiveMackeyGleason/Averaging.lean#L60)
- `EMG.Averaging.simultaneous` [Averaging.lean:73](EffectiveMackeyGleason/Averaging.lean#L73)

**Balanced (8)**

- `EMG.Balanced.move_pair` [Balanced.lean:22](EffectiveMackeyGleason/Balanced.lean#L22)
- `EMG.Balanced.count_eq` [Balanced.lean:31](EffectiveMackeyGleason/Balanced.lean#L31)
- `EMG.Balanced.mark_sum` [Balanced.lean:42](EffectiveMackeyGleason/Balanced.lean#L42)
- `EMG.Balanced.size_perm` [Balanced.lean:52](EffectiveMackeyGleason/Balanced.lean#L52)
- `EMG.Balanced.balanced_exists` [Balanced.lean:56](EffectiveMackeyGleason/Balanced.lean#L56)
- `EMG.Balanced.half_bounds` [Balanced.lean:65](EffectiveMackeyGleason/Balanced.lean#L65)
- `EMG.Balanced.count_lower` [Balanced.lean:70](EffectiveMackeyGleason/Balanced.lean#L70)
- `EMG.Balanced.choose_cut` [Balanced.lean:107](EffectiveMackeyGleason/Balanced.lean#L107)

**BalancedAxes (5)**

- `EMG.ComplexCharts.balancedMix_unit` [BalancedAxes.lean:12](EffectiveMackeyGleason/BalancedAxes.lean#L12)
- `EMG.ComplexCharts.balancedMix_overlap` [BalancedAxes.lean:23](EffectiveMackeyGleason/BalancedAxes.lean#L23)
- `EMG.ComplexCharts.balanced_components` [BalancedAxes.lean:30](EffectiveMackeyGleason/BalancedAxes.lean#L30)
- `EMG.ComplexCharts.balanced_axes_of_orthogonal` [BalancedAxes.lean:40](EffectiveMackeyGleason/BalancedAxes.lean#L40)
- `EMG.ComplexCharts.balanced_axes` [BalancedAxes.lean:57](EffectiveMackeyGleason/BalancedAxes.lean#L57)

**BalancedCharge (5)**

- `EMG.BalancedCharge.natural` [BalancedCharge.lean:13](EffectiveMackeyGleason/BalancedCharge.lean#L13)
- `EMG.BalancedCharge.integer` [BalancedCharge.lean:32](EffectiveMackeyGleason/BalancedCharge.lean#L32)
- `EMG.BalancedCharge.rational_bound` [BalancedCharge.lean:53](EffectiveMackeyGleason/BalancedCharge.lean#L53)
- `EMG.BalancedCharge.real_bound` [BalancedCharge.lean:62](EffectiveMackeyGleason/BalancedCharge.lean#L62)
- `EMG.BalancedCharge.correction` [BalancedCharge.lean:81](EffectiveMackeyGleason/BalancedCharge.lean#L81)

**BandElimination (5)**

- `EMG.Cascade.eliminate` [BandElimination.lean:19](EffectiveMackeyGleason/BandElimination.lean#L19)
- `EMG.Cascade.seven_cost` [BandElimination.lean:37](EffectiveMackeyGleason/BandElimination.lean#L37)
- `EMG.Cascade.seven_rounds` [BandElimination.lean:42](EffectiveMackeyGleason/BandElimination.lean#L42)
- `EMG.Cascade.one_round` [BandElimination.lean:48](EffectiveMackeyGleason/BandElimination.lean#L48)
- `EMG.Cascade.four_rounds` [BandElimination.lean:52](EffectiveMackeyGleason/BandElimination.lean#L52)

**Barrier (18)**

- `EffectiveMackeyGleason.Barrier.of_tails` [Barrier.lean:19](EffectiveMackeyGleason/Barrier.lean#L19)
- `EffectiveMackeyGleason.Barrier.Law.integrable` [Barrier.lean:30](EffectiveMackeyGleason/Barrier.lean#L30)
- `EffectiveMackeyGleason.Barrier.Law.comp` [Barrier.lean:33](EffectiveMackeyGleason/Barrier.lean#L33)
- `EffectiveMackeyGleason.Barrier.Law.lower` [Barrier.lean:44](EffectiveMackeyGleason/Barrier.lean#L44)
- `EffectiveMackeyGleason.Barrier.Law.grid_lower` [Barrier.lean:55](EffectiveMackeyGleason/Barrier.lean#L55)
- `EffectiveMackeyGleason.Barrier.chord` [Barrier.lean:75](EffectiveMackeyGleason/Barrier.lean#L75)
- `EffectiveMackeyGleason.Barrier.ratio_eq` [Barrier.lean:98](EffectiveMackeyGleason/Barrier.lean#L98)
- `EffectiveMackeyGleason.Barrier.continuous_lower` [Barrier.lean:113](EffectiveMackeyGleason/Barrier.lean#L113)
- `EffectiveMackeyGleason.Barrier.sampled_lower` [Barrier.lean:122](EffectiveMackeyGleason/Barrier.lean#L122)
- `EffectiveMackeyGleason.Barrier.h_pos` [Barrier.lean:132](EffectiveMackeyGleason/Barrier.lean#L132)
- `EffectiveMackeyGleason.Barrier.explicit_ratio` [Barrier.lean:138](EffectiveMackeyGleason/Barrier.lean#L138)
- `EffectiveMackeyGleason.Barrier.strict_ratio` [Barrier.lean:142](EffectiveMackeyGleason/Barrier.lean#L142)
- `EffectiveMackeyGleason.Barrier.strict_lower` [Barrier.lean:152](EffectiveMackeyGleason/Barrier.lean#L152)
- `EffectiveMackeyGleason.Barrier.quadratic_lower` [Barrier.lean:156](EffectiveMackeyGleason/Barrier.lean#L156)
- `EffectiveMackeyGleason.Barrier.reciprocal_limit` [Barrier.lean:168](EffectiveMackeyGleason/Barrier.lean#L168)
- `EffectiveMackeyGleason.Barrier.ratio_limit` [Barrier.lean:172](EffectiveMackeyGleason/Barrier.lean#L172)
- `EffectiveMackeyGleason.Barrier.quadratic_limit` [Barrier.lean:181](EffectiveMackeyGleason/Barrier.lean#L181)
- `EffectiveMackeyGleason.Barrier.sample_obstruction` [Barrier.lean:186](EffectiveMackeyGleason/Barrier.lean#L186)

**BarrierAttainment (9)**

- `EffectiveMackeyGleason.Barrier.exchange_hermitian` [BarrierAttainment.lean:15](EffectiveMackeyGleason/BarrierAttainment.lean#L15)
- `EffectiveMackeyGleason.Barrier.exchange_square` [BarrierAttainment.lean:19](EffectiveMackeyGleason/BarrierAttainment.lean#L19)
- `EffectiveMackeyGleason.Barrier.exchange_axis` [BarrierAttainment.lean:29](EffectiveMackeyGleason/BarrierAttainment.lean#L29)
- `EffectiveMackeyGleason.Barrier.exchange_pinching` [BarrierAttainment.lean:35](EffectiveMackeyGleason/BarrierAttainment.lean#L35)
- `EffectiveMackeyGleason.Barrier.half_spectrum` [BarrierAttainment.lean:41](EffectiveMackeyGleason/BarrierAttainment.lean#L41)
- `EffectiveMackeyGleason.Barrier.half_tail` [BarrierAttainment.lean:56](EffectiveMackeyGleason/BarrierAttainment.lean#L56)
- `EffectiveMackeyGleason.Barrier.half_potential` [BarrierAttainment.lean:75](EffectiveMackeyGleason/BarrierAttainment.lean#L75)
- `EffectiveMackeyGleason.Barrier.exchange_attains` [BarrierAttainment.lean:92](EffectiveMackeyGleason/BarrierAttainment.lean#L92)
- `EffectiveMackeyGleason.Barrier.optimal_line` [BarrierAttainment.lean:101](EffectiveMackeyGleason/BarrierAttainment.lean#L101)

**BarrierExamples (8)**

- `EffectiveMackeyGleason.Barrier.uniform_sample` [BarrierExamples.lean:13](EffectiveMackeyGleason/BarrierExamples.lean#L13)
- `EffectiveMackeyGleason.Barrier.weights` [BarrierExamples.lean:32](EffectiveMackeyGleason/BarrierExamples.lean#L32)
- `EffectiveMackeyGleason.Barrier.four_transfer` [BarrierExamples.lean:38](EffectiveMackeyGleason/BarrierExamples.lean#L38)
- `EffectiveMackeyGleason.Barrier.repeated_obstruction` [BarrierExamples.lean:48](EffectiveMackeyGleason/BarrierExamples.lean#L48)
- `EffectiveMackeyGleason.Barrier.distinct_obstruction` [BarrierExamples.lean:59](EffectiveMackeyGleason/BarrierExamples.lean#L59)
- `EffectiveMackeyGleason.Barrier.adaptive_obstruction` [BarrierExamples.lean:66](EffectiveMackeyGleason/BarrierExamples.lean#L66)
- `EffectiveMackeyGleason.Barrier.dimension_obstruction` [BarrierExamples.lean:76](EffectiveMackeyGleason/BarrierExamples.lean#L76)
- `EffectiveMackeyGleason.Barrier.quadratic_obstruction` [BarrierExamples.lean:93](EffectiveMackeyGleason/BarrierExamples.lean#L93)

**BarrierLines (10)**

- `EffectiveMackeyGleason.Barrier.axis_line` [BarrierLines.lean:17](EffectiveMackeyGleason/BarrierLines.lean#L17)
- `EffectiveMackeyGleason.Barrier.plane_products` [BarrierLines.lean:24](EffectiveMackeyGleason/BarrierLines.lean#L24)
- `EffectiveMackeyGleason.Barrier.swap_hermitian` [BarrierLines.lean:32](EffectiveMackeyGleason/BarrierLines.lean#L32)
- `EffectiveMackeyGleason.Barrier.swap_trace` [BarrierLines.lean:35](EffectiveMackeyGleason/BarrierLines.lean#L35)
- `EffectiveMackeyGleason.Barrier.plus_line` [BarrierLines.lean:40](EffectiveMackeyGleason/BarrierLines.lean#L40)
- `EffectiveMackeyGleason.Barrier.minus_line` [BarrierLines.lean:53](EffectiveMackeyGleason/BarrierLines.lean#L53)
- `EffectiveMackeyGleason.Barrier.orthogonal_pairs` [BarrierLines.lean:66](EffectiveMackeyGleason/BarrierLines.lean#L66)
- `EffectiveMackeyGleason.Barrier.four_distinct` [BarrierLines.lean:76](EffectiveMackeyGleason/BarrierLines.lean#L76)
- `EffectiveMackeyGleason.Barrier.balanced_four` [BarrierLines.lean:89](EffectiveMackeyGleason/BarrierLines.lean#L89)
- `EffectiveMackeyGleason.Barrier.balanced_pair` [BarrierLines.lean:96](EffectiveMackeyGleason/BarrierLines.lean#L96)

**BarrierMatrix (13)**

- `EffectiveMackeyGleason.Barrier.pinching_psd` [BarrierMatrix.lean:14](EffectiveMackeyGleason/BarrierMatrix.lean#L14)
- `EffectiveMackeyGleason.Barrier.pinching_complement` [BarrierMatrix.lean:29](EffectiveMackeyGleason/BarrierMatrix.lean#L29)
- `EffectiveMackeyGleason.Barrier.pinching_rank` [BarrierMatrix.lean:38](EffectiveMackeyGleason/BarrierMatrix.lean#L38)
- `EffectiveMackeyGleason.Barrier.pinching_trace` [BarrierMatrix.lean:52](EffectiveMackeyGleason/BarrierMatrix.lean#L52)
- `EffectiveMackeyGleason.Barrier.tail_mean` [BarrierMatrix.lean:61](EffectiveMackeyGleason/BarrierMatrix.lean#L61)
- `EffectiveMackeyGleason.Barrier.tail_cap` [BarrierMatrix.lean:71](EffectiveMackeyGleason/BarrierMatrix.lean#L71)
- `EffectiveMackeyGleason.Barrier.tail_range` [BarrierMatrix.lean:78](EffectiveMackeyGleason/BarrierMatrix.lean#L78)
- `EffectiveMackeyGleason.Barrier.tail_antitone` [BarrierMatrix.lean:89](EffectiveMackeyGleason/BarrierMatrix.lean#L89)
- `EffectiveMackeyGleason.Barrier.reflected_law` [BarrierMatrix.lean:99](EffectiveMackeyGleason/BarrierMatrix.lean#L99)
- `EffectiveMackeyGleason.Barrier.Line.mean` [BarrierMatrix.lean:123](EffectiveMackeyGleason/BarrierMatrix.lean#L123)
- `EffectiveMackeyGleason.Barrier.Line.rank` [BarrierMatrix.lean:126](EffectiveMackeyGleason/BarrierMatrix.lean#L126)
- `EffectiveMackeyGleason.Barrier.Line.law` [BarrierMatrix.lean:131](EffectiveMackeyGleason/BarrierMatrix.lean#L131)
- `EffectiveMackeyGleason.Barrier.Line.obstruction` [BarrierMatrix.lean:136](EffectiveMackeyGleason/BarrierMatrix.lean#L136)

**BlockInputs (8)**

- `EMG.BlockInputs.geometry` [BlockInputs.lean:13](EffectiveMackeyGleason/BlockInputs.lean#L13)
- `EMG.BlockInputs.linear_continuous` [BlockInputs.lean:26](EffectiveMackeyGleason/BlockInputs.lean#L26)
- `EMG.BlockInputs.subtract` [BlockInputs.lean:36](EffectiveMackeyGleason/BlockInputs.lean#L36)
- `EMG.BlockInputs.borel_averages` [BlockInputs.lean:45](EffectiveMackeyGleason/BlockInputs.lean#L45)
- `EMG.BlockInputs.measurable_fit` [BlockInputs.lean:53](EffectiveMackeyGleason/BlockInputs.lean#L53)
- `EMG.BlockInputs.slices` [BlockInputs.lean:65](EffectiveMackeyGleason/BlockInputs.lean#L65)
- `EMG.BlockInputs.scalar` [BlockInputs.lean:74](EffectiveMackeyGleason/BlockInputs.lean#L74)
- `EMG.BlockInputs.real_fit` [BlockInputs.lean:79](EffectiveMackeyGleason/BlockInputs.lean#L79)

**Boolean (12)**

- `EMG.Boolean.split_cost` [Boolean.lean:17](EffectiveMackeyGleason/Boolean.lean#L17)
- `EMG.Boolean.match_ports` [Boolean.lean:38](EffectiveMackeyGleason/Boolean.lean#L38)
- `EMG.Boolean.port_cost` [Boolean.lean:70](EffectiveMackeyGleason/Boolean.lean#L70)
- `EMG.Boolean.vertex` [Boolean.lean:94](EffectiveMackeyGleason/Boolean.lean#L94)
- `EMG.Boolean.side` [Boolean.lean:109](EffectiveMackeyGleason/Boolean.lean#L109)
- `EMG.Boolean.routed` [Boolean.lean:126](EffectiveMackeyGleason/Boolean.lean#L126)
- `EMG.Boolean.fill` [Boolean.lean:164](EffectiveMackeyGleason/Boolean.lean#L164)
- `EMG.Boolean.integer_budget` [Boolean.lean:183](EffectiveMackeyGleason/Boolean.lean#L183)
- `EMG.Boolean.balanced_lists` [Boolean.lean:224](EffectiveMackeyGleason/Boolean.lean#L224)
- `EMG.Boolean.integer_lists` [Boolean.lean:232](EffectiveMackeyGleason/Boolean.lean#L232)
- `EMG.Boolean.repeated` [Boolean.lean:241](EffectiveMackeyGleason/Boolean.lean#L241)
- `EMG.Boolean.signed` [Boolean.lean:256](EffectiveMackeyGleason/Boolean.lean#L256)

**BorelFit (14)**

- `EMG.BorelFit.Test.comp` [BorelFit.lean:12](EffectiveMackeyGleason/BorelFit.lean#L12)
- `EMG.BorelFit.Test.integrable` [BorelFit.lean:21](EffectiveMackeyGleason/BorelFit.lean#L21)
- `EMG.BorelFit.estimate` [BorelFit.lean:28](EffectiveMackeyGleason/BorelFit.lean#L28)
- `EMG.BorelFit.borel_orbit` [BorelFit.lean:37](EffectiveMackeyGleason/BorelFit.lean#L37)
- `EMG.BorelFit.borel_positive_orbit` [BorelFit.lean:44](EffectiveMackeyGleason/BorelFit.lean#L44)
- `EMG.BorelFit.test_aux` [BorelFit.lean:66](EffectiveMackeyGleason/BorelFit.lean#L66)
- `EMG.BorelFit.borel_frame_sum` [BorelFit.lean:80](EffectiveMackeyGleason/BorelFit.lean#L80)
- `EMG.BorelFit.borel_profile_eq` [BorelFit.lean:93](EffectiveMackeyGleason/BorelFit.lean#L93)
- `EMG.BorelFit.borel_complex_pole` [BorelFit.lean:101](EffectiveMackeyGleason/BorelFit.lean#L101)
- `EMG.BorelFit.borel_complex_triple` [BorelFit.lean:108](EffectiveMackeyGleason/BorelFit.lean#L108)
- `EMG.BorelFit.borel_complex_mean_bound` [BorelFit.lean:116](EffectiveMackeyGleason/BorelFit.lean#L116)
- `EMG.BorelFit.borel_complex_test_orbit` [BorelFit.lean:128](EffectiveMackeyGleason/BorelFit.lean#L128)
- `EMG.BorelFit.borel_complex_moments` [BorelFit.lean:144](EffectiveMackeyGleason/BorelFit.lean#L144)
- `EMG.BorelFit.averages` [BorelFit.lean:170](EffectiveMackeyGleason/BorelFit.lean#L170)

**BorelMotion (4)**

- `EMG.Invariant.continuous_action` [BorelMotion.lean:9](EffectiveMackeyGleason/BorelMotion.lean#L9)
- `EMG.Invariant.action_dense_injective` [BorelMotion.lean:12](EffectiveMackeyGleason/BorelMotion.lean#L12)
- `EMG.Invariant.reverse_borel` [BorelMotion.lean:27](EffectiveMackeyGleason/BorelMotion.lean#L27)
- `EMG.Invariant.right_borel` [BorelMotion.lean:48](EffectiveMackeyGleason/BorelMotion.lean#L48)

**Capacity (6)**

- `EMG.Capacity.incidence` [Capacity.lean:18](EffectiveMackeyGleason/Capacity.lean#L18)
- `EMG.Capacity.poincare` [Capacity.lean:63](EffectiveMackeyGleason/Capacity.lean#L63)
- `EMG.Capacity.family` [Capacity.lean:75](EffectiveMackeyGleason/Capacity.lean#L75)
- `EMG.Capacity.linearization` [Capacity.lean:86](EffectiveMackeyGleason/Capacity.lean#L86)
- `EMG.Capacity.unrestricted` [Capacity.lean:93](EffectiveMackeyGleason/Capacity.lean#L93)
- `EMG.Capacity.local_borel` [Capacity.lean:98](EffectiveMackeyGleason/Capacity.lean#L98)

**Cascade (4)**

- `EMG.Cascade.product_pos` [Cascade.lean:12](EffectiveMackeyGleason/Cascade.lean#L12)
- `EMG.Cascade.terminal` [Cascade.lean:37](EffectiveMackeyGleason/Cascade.lean#L37)
- `EMG.Cascade.iterate` [Cascade.lean:58](EffectiveMackeyGleason/Cascade.lean#L58)
- `EMG.Cascade.distance` [Cascade.lean:113](EffectiveMackeyGleason/Cascade.lean#L113)

**Center (15)**

- `EMG.Center.localApprox_of_subspace` [Center.lean:30](EffectiveMackeyGleason/Center.lean#L30)
- `EMG.Center.project_sum` [Center.lean:44](EffectiveMackeyGleason/Center.lean#L44)
- `EMG.Center.sum_unit` [Center.lean:50](EffectiveMackeyGleason/Center.lean#L50)
- `EMG.Center.block_error` [Center.lean:57](EffectiveMackeyGleason/Center.lean#L57)
- `EMG.Center.projected_defect` [Center.lean:69](EffectiveMackeyGleason/Center.lean#L69)
- `EMG.Center.glue` [Center.lean:73](EffectiveMackeyGleason/Center.lean#L73)
- `EMG.Center.cost_least` [Center.lean:92](EffectiveMackeyGleason/Center.lean#L92)
- `EMG.Center.projected_bound` [Center.lean:104](EffectiveMackeyGleason/Center.lean#L104)
- `EMG.Center.restricted_least` [Center.lean:112](EffectiveMackeyGleason/Center.lean#L112)
- `EMG.Center.defect_neg` [Center.lean:127](EffectiveMackeyGleason/Center.lean#L127)
- `EMG.Center.signed_approx` [Center.lean:134](EffectiveMackeyGleason/Center.lean#L134)
- `EMG.Center.signed_sum` [Center.lean:149](EffectiveMackeyGleason/Center.lean#L149)
- `EMG.Center.directSum` [Center.lean:167](EffectiveMackeyGleason/Center.lean#L167)
- `EMG.Center.pieces` [Center.lean:187](EffectiveMackeyGleason/Center.lean#L187)
- `EMG.Center.finiteTree` [Center.lean:206](EffectiveMackeyGleason/Center.lean#L206)

**CenterCut (7)**

- `EMG.CenterCut.paste` [CenterCut.lean:12](EffectiveMackeyGleason/CenterCut.lean#L12)
- `EMG.CenterCut.image` [CenterCut.lean:61](EffectiveMackeyGleason/CenterCut.lean#L61)
- `EMG.CenterCut.glue_proj` [CenterCut.lean:64](EffectiveMackeyGleason/CenterCut.lean#L64)
- `EMG.CenterCut.select_section` [CenterCut.lean:80](EffectiveMackeyGleason/CenterCut.lean#L80)
- `EMG.CenterCut.weight_cont` [CenterCut.lean:106](EffectiveMackeyGleason/CenterCut.lean#L106)
- `EMG.CenterCut.common_selection` [CenterCut.lean:112](EffectiveMackeyGleason/CenterCut.lean#L112)
- `EMG.CenterCut.threshold` [CenterCut.lean:141](EffectiveMackeyGleason/CenterCut.lean#L141)

**CharacterCut (3)**

- `EMG.CenterCut.eval_sides` [CharacterCut.lean:25](EffectiveMackeyGleason/CharacterCut.lean#L25)
- `EMG.CenterCut.mass` [CharacterCut.lean:29](EffectiveMackeyGleason/CharacterCut.lean#L29)
- `EMG.CenterCut.central_compression` [CharacterCut.lean:34](EffectiveMackeyGleason/CharacterCut.lean#L34)

**CharacterMesh (13)**

- `EMG.Compression.character_atoms_countable` [CharacterMesh.lean:17](EffectiveMackeyGleason/CharacterMesh.lean#L17)
- `EMG.Compression.characterTail_eq_of_null` [CharacterMesh.lean:21](EffectiveMackeyGleason/CharacterMesh.lean#L21)
- `EMG.Compression.characterTail_ae` [CharacterMesh.lean:29](EffectiveMackeyGleason/CharacterMesh.lean#L29)
- `EMG.Compression.characterTail_antitone` [CharacterMesh.lean:34](EffectiveMackeyGleason/CharacterMesh.lean#L34)
- `EMG.Compression.characterTail_range` [CharacterMesh.lean:42](EffectiveMackeyGleason/CharacterMesh.lean#L42)
- `EMG.Compression.character_integral` [CharacterMesh.lean:47](EffectiveMackeyGleason/CharacterMesh.lean#L47)
- `EMG.Compression.character_tailMesh` [CharacterMesh.lean:57](EffectiveMackeyGleason/CharacterMesh.lean#L57)
- `EMG.Compression.character_mesh` [CharacterMesh.lean:66](EffectiveMackeyGleason/CharacterMesh.lean#L66)
- `EMG.Compression.character_mesh_of_data` [CharacterMesh.lean:73](EffectiveMackeyGleason/CharacterMesh.lean#L73)
- `EMG.Compression.character_compression` [CharacterMesh.lean:78](EffectiveMackeyGleason/CharacterMesh.lean#L78)
- `EMG.Compression.characterAverage_eq` [CharacterMesh.lean:104](EffectiveMackeyGleason/CharacterMesh.lean#L104)
- `EMG.Compression.character_momentLaw` [CharacterMesh.lean:109](EffectiveMackeyGleason/CharacterMesh.lean#L109)
- `EMG.Compression.characterMesh_split` [CharacterMesh.lean:116](EffectiveMackeyGleason/CharacterMesh.lean#L116)

**Charges (21)**

- `EMG.Charges.denominators` [Charges.lean:15](EffectiveMackeyGleason/Charges.lean#L15)
- `EMG.Charges.rational` [Charges.lean:28](EffectiveMackeyGleason/Charges.lean#L28)
- `EMG.Charges.rational_maps` [Charges.lean:41](EffectiveMackeyGleason/Charges.lean#L41)
- `EMG.Charges.real_relation` [Charges.lean:58](EffectiveMackeyGleason/Charges.lean#L58)
- `EMG.Charges.join_almost` [Charges.lean:81](EffectiveMackeyGleason/Charges.lean#L81)
- `EMG.Charges.relation` [Charges.lean:110](EffectiveMackeyGleason/Charges.lean#L110)
- `EMG.Charges.size_on` [Charges.lean:145](EffectiveMackeyGleason/Charges.lean#L145)
- `EMG.Charges.size_smul` [Charges.lean:149](EffectiveMackeyGleason/Charges.lean#L149)
- `EMG.Charges.size_add` [Charges.lean:153](EffectiveMackeyGleason/Charges.lean#L153)
- `EMG.Charges.correction` [Charges.lean:158](EffectiveMackeyGleason/Charges.lean#L158)
- `EMG.Charges.sharp_charge` [Charges.lean:197](EffectiveMackeyGleason/Charges.lean#L197)
- `EMG.Charges.boolean_charge` [Charges.lean:229](EffectiveMackeyGleason/Charges.lean#L229)
- `EMG.Charges.charge_of_graphs` [Charges.lean:236](EffectiveMackeyGleason/Charges.lean#L236)
- `EMG.Charges.fit_of_graphs` [Charges.lean:240](EffectiveMackeyGleason/Charges.lean#L240)
- `EMG.Charges.projection_product` [Charges.lean:246](EffectiveMackeyGleason/Charges.lean#L246)
- `EMG.Charges.model_sums` [Charges.lean:261](EffectiveMackeyGleason/Charges.lean#L261)
- `EMG.Charges.model_charge` [Charges.lean:266](EffectiveMackeyGleason/Charges.lean#L266)
- `EMG.Charges.clopen_sums` [Charges.lean:277](EffectiveMackeyGleason/Charges.lean#L277)
- `EMG.Charges.clopen_refinement` [Charges.lean:286](EffectiveMackeyGleason/Charges.lean#L286)
- `EMG.Charges.clopen_charge` [Charges.lean:376](EffectiveMackeyGleason/Charges.lean#L376)
- `EMG.Charges.clopen_fit` [Charges.lean:380](EffectiveMackeyGleason/Charges.lean#L380)

**Charts (3)**

- `EMG.block_data` [Charts.lean:35](EffectiveMackeyGleason/Charts.lean#L35)
- `EMG.block_net` [Charts.lean:40](EffectiveMackeyGleason/Charts.lean#L40)
- `EMG.charts_fit` [Charts.lean:87](EffectiveMackeyGleason/Charts.lean#L87)

**Closure (38)**

- `EMG.Closure.liminf_ultrafilter` [Closure.lean:15](EffectiveMackeyGleason/Closure.lean#L15)
- `EMG.Closure.dual_limit` [Closure.lean:42](EffectiveMackeyGleason/Closure.lean#L42)
- `EMG.Closure.closure_error` [Closure.lean:73](EffectiveMackeyGleason/Closure.lean#L73)
- `EMG.Closure.stage_norm` [Closure.lean:94](EffectiveMackeyGleason/Closure.lean#L94)
- `EMG.Closure.uhf_norm_closure` [Closure.lean:126](EffectiveMackeyGleason/Closure.lean#L126)
- `EMG.Closure.one_third_not_dyadic` [Closure.lean:173](EffectiveMackeyGleason/Closure.lean#L173)
- `EMG.Closure.reflection_norm` [Closure.lean:186](EffectiveMackeyGleason/Closure.lean#L186)
- `EMG.Closure.close_trace_eq` [Closure.lean:194](EffectiveMackeyGleason/Closure.lean#L194)
- `EMG.Closure.projection_distance_le` [Closure.lean:216](EffectiveMackeyGleason/Closure.lean#L216)
- `EMG.Closure.dyadic_of_closure` [Closure.lean:225](EffectiveMackeyGleason/Closure.lean#L225)
- `EMG.Closure.non_dyadic_obstruction` [Closure.lean:234](EffectiveMackeyGleason/Closure.lean#L234)
- `EMG.Closure.reflection_isometry` [Closure.lean:243](EffectiveMackeyGleason/Closure.lean#L243)
- `EMG.Closure.eigenvalue_cut` [Closure.lean:255](EffectiveMackeyGleason/Closure.lean#L255)
- `EMG.Closure.finite_projection_cut` [Closure.lean:287](EffectiveMackeyGleason/Closure.lean#L287)
- `EMG.Closure.projection_density` [Closure.lean:307](EffectiveMackeyGleason/Closure.lean#L307)
- `EMG.Closure.singular_limit` [Closure.lean:326](EffectiveMackeyGleason/Closure.lean#L326)
- `EMG.Closure.pure_singular` [Closure.lean:342](EffectiveMackeyGleason/Closure.lean#L342)
- `EMG.Closure.exact_dual_error` [Closure.lean:365](EffectiveMackeyGleason/Closure.lean#L365)
- `EMG.Closure.scaled_normal_error` [Closure.lean:372](EffectiveMackeyGleason/Closure.lean#L372)
- `EMG.Closure.zero_defect` [Closure.lean:394](EffectiveMackeyGleason/Closure.lean#L394)
- `EMG.Closure.vectorForm_apply` [Closure.lean:405](EffectiveMackeyGleason/Closure.lean#L405)
- `EMG.Closure.vector_state` [Closure.lean:411](EffectiveMackeyGleason/Closure.lean#L411)
- `EMG.Closure.compact_diagonal_zero` [Closure.lean:422](EffectiveMackeyGleason/Closure.lean#L422)
- `EMG.Closure.cofiniteTail_apply` [Closure.lean:451](EffectiveMackeyGleason/Closure.lean#L451)
- `EMG.Closure.cofiniteTail_fix` [Closure.lean:455](EffectiveMackeyGleason/Closure.lean#L455)
- `EMG.Closure.operator_singular_state` [Closure.lean:461](EffectiveMackeyGleason/Closure.lean#L461)
- `EMG.Closure.cylinder_trace_bound` [Closure.lean:477](EffectiveMackeyGleason/Closure.lean#L477)
- `EMG.Closure.small_trace_residual` [Closure.lean:491](EffectiveMackeyGleason/Closure.lean#L491)
- `EMG.Closure.cylinder_singular_state` [Closure.lean:506](EffectiveMackeyGleason/Closure.lean#L506)
- `EMG.Closure.cofinite_projection` [Closure.lean:551](EffectiveMackeyGleason/Closure.lean#L551)
- `EMG.Closure.complex_self` [Closure.lean:563](EffectiveMackeyGleason/Closure.lean#L563)
- `EMG.Closure.projection_form` [Closure.lean:566](EffectiveMackeyGleason/Closure.lean#L566)
- `EMG.Closure.operator_projection_norm` [Closure.lean:570](EffectiveMackeyGleason/Closure.lean#L570)
- `EMG.Closure.operator_complement_positive` [Closure.lean:579](EffectiveMackeyGleason/Closure.lean#L579)
- `EMG.Closure.operator_order_unit` [Closure.lean:589](EffectiveMackeyGleason/Closure.lean#L589)
- `EMG.Closure.cofiniteTail_kill` [Closure.lean:607](EffectiveMackeyGleason/Closure.lean#L607)
- `EMG.Closure.column_tail_null` [Closure.lean:614](EffectiveMackeyGleason/Closure.lean#L614)
- `EMG.Closure.operator_obstruction` [Closure.lean:644](EffectiveMackeyGleason/Closure.lean#L644)

**Codebook (6)**

- `EMG.Codebook.extend_pairs` [Codebook.lean:11](EffectiveMackeyGleason/Codebook.lean#L11)
- `EMG.Codebook.reserve_spec` [Codebook.lean:68](EffectiveMackeyGleason/Codebook.lean#L68)
- `EMG.Codebook.small_words` [Codebook.lean:74](EffectiveMackeyGleason/Codebook.lean#L74)
- `EMG.Codebook.balanced_words` [Codebook.lean:82](EffectiveMackeyGleason/Codebook.lean#L82)
- `EMG.Codebook.seven_cuts` [Codebook.lean:103](EffectiveMackeyGleason/Codebook.lean#L103)
- `EMG.Codebook.singleton_rows` [Codebook.lean:131](EffectiveMackeyGleason/Codebook.lean#L131)

**CodebookAngle (5)**

- `EMG.Codebook.unorient` [CodebookAngle.lean:17](EffectiveMackeyGleason/CodebookAngle.lean#L17)
- `EMG.Codebook.correlation_bound` [CodebookAngle.lean:24](EffectiveMackeyGleason/CodebookAngle.lean#L24)
- `EMG.Codebook.reflection_distance` [CodebookAngle.lean:45](EffectiveMackeyGleason/CodebookAngle.lean#L45)
- `EMG.Codebook.avg_mul` [CodebookAngle.lean:51](EffectiveMackeyGleason/CodebookAngle.lean#L51)
- `EMG.Codebook.matched_gain` [CodebookAngle.lean:55](EffectiveMackeyGleason/CodebookAngle.lean#L55)

**CodebookBounds (7)**

- `EMG.Codebook.fixed_le` [CodebookBounds.lean:8](EffectiveMackeyGleason/CodebookBounds.lean#L8)
- `EMG.Codebook.ranks` [CodebookBounds.lean:10](EffectiveMackeyGleason/CodebookBounds.lean#L10)
- `EMG.Codebook.signed_rank` [CodebookBounds.lean:18](EffectiveMackeyGleason/CodebookBounds.lean#L18)
- `EMG.Codebook.block_ranks` [CodebookBounds.lean:25](EffectiveMackeyGleason/CodebookBounds.lean#L25)
- `EMG.Codebook.survival` [CodebookBounds.lean:31](EffectiveMackeyGleason/CodebookBounds.lean#L31)
- `EMG.Codebook.matching_energy` [CodebookBounds.lean:45](EffectiveMackeyGleason/CodebookBounds.lean#L45)
- `EMG.Codebook.angle_gain` [CodebookBounds.lean:53](EffectiveMackeyGleason/CodebookBounds.lean#L53)

**CodebookCuts (6)**

- `EMG.Codebook.projector_properties` [CodebookCuts.lean:12](EffectiveMackeyGleason/CodebookCuts.lean#L12)
- `EMG.Codebook.simultaneous` [CodebookCuts.lean:24](EffectiveMackeyGleason/CodebookCuts.lean#L24)
- `EMG.Codebook.diagonal_of_separated` [CodebookCuts.lean:31](EffectiveMackeyGleason/CodebookCuts.lean#L31)
- `EMG.Codebook.choose_row` [CodebookCuts.lean:47](EffectiveMackeyGleason/CodebookCuts.lean#L47)
- `EMG.Codebook.three_rows` [CodebookCuts.lean:58](EffectiveMackeyGleason/CodebookCuts.lean#L58)
- `EMG.Codebook.schedule` [CodebookCuts.lean:75](EffectiveMackeyGleason/CodebookCuts.lean#L75)

**CodebookEnergy (5)**

- `EMG.Codebook.energy_nonneg` [CodebookEnergy.lean:12](EffectiveMackeyGleason/CodebookEnergy.lean#L12)
- `EMG.Codebook.diag_nonneg` [CodebookEnergy.lean:17](EffectiveMackeyGleason/CodebookEnergy.lean#L17)
- `EMG.Codebook.scalar_bound` [CodebookEnergy.lean:20](EffectiveMackeyGleason/CodebookEnergy.lean#L20)
- `EMG.Codebook.off_centered` [CodebookEnergy.lean:34](EffectiveMackeyGleason/CodebookEnergy.lean#L34)
- `EMG.Codebook.mean_energy` [CodebookEnergy.lean:39](EffectiveMackeyGleason/CodebookEnergy.lean#L39)

**CodebookGrid (3)**

- `EMG.Codebook.prefix_count` [CodebookGrid.lean:9](EffectiveMackeyGleason/CodebookGrid.lean#L9)
- `EMG.Codebook.prefix_error` [CodebookGrid.lean:25](EffectiveMackeyGleason/CodebookGrid.lean#L25)
- `EMG.Codebook.circular_error` [CodebookGrid.lean:46](EffectiveMackeyGleason/CodebookGrid.lean#L46)

**CodebookMatching (6)**

- `EMG.Codebook.signs` [CodebookMatching.lean:13](EffectiveMackeyGleason/CodebookMatching.lean#L13)
- `EMG.Codebook.entry_self` [CodebookMatching.lean:31](EffectiveMackeyGleason/CodebookMatching.lean#L31)
- `EMG.Codebook.entry_pair` [CodebookMatching.lean:37](EffectiveMackeyGleason/CodebookMatching.lean#L37)
- `EMG.Codebook.entry_bound` [CodebookMatching.lean:61](EffectiveMackeyGleason/CodebookMatching.lean#L61)
- `EMG.Codebook.total_cost` [CodebookMatching.lean:97](EffectiveMackeyGleason/CodebookMatching.lean#L97)
- `EMG.Codebook.reflection_trace` [CodebookMatching.lean:106](EffectiveMackeyGleason/CodebookMatching.lean#L106)

**CodebookMatrix (5)**

- `EMG.Codebook.distance_identity` [CodebookMatrix.lean:17](EffectiveMackeyGleason/CodebookMatrix.lean#L17)
- `EMG.Codebook.trial_distance` [CodebookMatrix.lean:43](EffectiveMackeyGleason/CodebookMatrix.lean#L43)
- `EMG.Codebook.trial_moment` [CodebookMatrix.lean:48](EffectiveMackeyGleason/CodebookMatrix.lean#L48)
- `EMG.Codebook.average_distance` [CodebookMatrix.lean:53](EffectiveMackeyGleason/CodebookMatrix.lean#L53)
- `EMG.Codebook.average_moment` [CodebookMatrix.lean:68](EffectiveMackeyGleason/CodebookMatrix.lean#L68)

**CodebookPairs (7)**

- `EMG.Codebook.twice` [CodebookPairs.lean:12](EffectiveMackeyGleason/CodebookPairs.lean#L12)
- `EMG.Codebook.partner_eq` [CodebookPairs.lean:17](EffectiveMackeyGleason/CodebookPairs.lean#L17)
- `EMG.Codebook.fixed_count` [CodebookPairs.lean:25](EffectiveMackeyGleason/CodebookPairs.lean#L25)
- `EMG.Codebook.label_partner` [CodebookPairs.lean:36](EffectiveMackeyGleason/CodebookPairs.lean#L36)
- `EMG.Codebook.label_cases` [CodebookPairs.lean:39](EffectiveMackeyGleason/CodebookPairs.lean#L39)
- `EMG.Codebook.reflection_sq` [CodebookPairs.lean:58](EffectiveMackeyGleason/CodebookPairs.lean#L58)
- `EMG.Codebook.reflection_star` [CodebookPairs.lean:89](EffectiveMackeyGleason/CodebookPairs.lean#L89)

**CodebookRank (7)**

- `EMG.Codebook.trace_reflection` [CodebookRank.lean:9](EffectiveMackeyGleason/CodebookRank.lean#L9)
- `EMG.Codebook.oriented_trace` [CodebookRank.lean:30](EffectiveMackeyGleason/CodebookRank.lean#L30)
- `EMG.Codebook.oriented_sq` [CodebookRank.lean:35](EffectiveMackeyGleason/CodebookRank.lean#L35)
- `EMG.Codebook.oriented_star` [CodebookRank.lean:40](EffectiveMackeyGleason/CodebookRank.lean#L40)
- `EMG.Codebook.negative_star` [CodebookRank.lean:50](EffectiveMackeyGleason/CodebookRank.lean#L50)
- `EMG.Codebook.negative_sq` [CodebookRank.lean:54](EffectiveMackeyGleason/CodebookRank.lean#L54)
- `EMG.Codebook.negative_rank` [CodebookRank.lean:60](EffectiveMackeyGleason/CodebookRank.lean#L60)

**CodebookSpectral (4)**

- `EMG.Codebook.pinched_star` [CodebookSpectral.lean:16](EffectiveMackeyGleason/CodebookSpectral.lean#L16)
- `EMG.Codebook.pinched_cut` [CodebookSpectral.lean:20](EffectiveMackeyGleason/CodebookSpectral.lean#L20)
- `EMG.Codebook.spectral_law` [CodebookSpectral.lean:35](EffectiveMackeyGleason/CodebookSpectral.lean#L35)
- `EMG.Codebook.spectral_gain` [CodebookSpectral.lean:48](EffectiveMackeyGleason/CodebookSpectral.lean#L48)

**CodebookTable (4)**

- `EMG.Codebook.profile_bounds` [CodebookTable.lean:12](EffectiveMackeyGleason/CodebookTable.lean#L12)
- `EMG.Codebook.profile_mean` [CodebookTable.lean:25](EffectiveMackeyGleason/CodebookTable.lean#L25)
- `EMG.Codebook.select_avg` [CodebookTable.lean:30](EffectiveMackeyGleason/CodebookTable.lean#L30)
- `EMG.Codebook.common_cut` [CodebookTable.lean:37](EffectiveMackeyGleason/CodebookTable.lean#L37)

**CodebookTail (4)**

- `EMG.Codebook.complete_blocks` [CodebookTail.lean:9](EffectiveMackeyGleason/CodebookTail.lean#L9)
- `EMG.Codebook.remainder_fraction` [CodebookTail.lean:19](EffectiveMackeyGleason/CodebookTail.lean#L19)
- `EMG.Codebook.residual_cost` [CodebookTail.lean:30](EffectiveMackeyGleason/CodebookTail.lean#L30)
- `EMG.Codebook.residual_gain` [CodebookTail.lean:39](EffectiveMackeyGleason/CodebookTail.lean#L39)

**CodebookUniform (7)**

- `EMG.Codebook.avg_const` [CodebookUniform.lean:14](EffectiveMackeyGleason/CodebookUniform.lean#L14)
- `EMG.Codebook.avg_sum` [CodebookUniform.lean:17](EffectiveMackeyGleason/CodebookUniform.lean#L17)
- `EMG.Codebook.avg_le` [CodebookUniform.lean:22](EffectiveMackeyGleason/CodebookUniform.lean#L22)
- `EMG.Codebook.avg_sub` [CodebookUniform.lean:26](EffectiveMackeyGleason/CodebookUniform.lean#L26)
- `EMG.Codebook.invariant` [CodebookUniform.lean:30](EffectiveMackeyGleason/CodebookUniform.lean#L30)
- `EMG.Codebook.uniform_one` [CodebookUniform.lean:34](EffectiveMackeyGleason/CodebookUniform.lean#L34)
- `EMG.Codebook.uniform_two` [CodebookUniform.lean:45](EffectiveMackeyGleason/CodebookUniform.lean#L45)

**Codes (9)**

- `EMG.Codes.read_inj` [Codes.lean:26](EffectiveMackeyGleason/Codes.lean#L26)
- `EMG.Codes.unique` [Codes.lean:32](EffectiveMackeyGleason/Codes.lean#L32)
- `EMG.Codes.fits` [Codes.lean:43](EffectiveMackeyGleason/Codes.lean#L43)
- `EMG.Codes.separates` [Codes.lean:55](EffectiveMackeyGleason/Codes.lean#L55)
- `EMG.Codes.column_cap` [Codes.lean:72](EffectiveMackeyGleason/Codes.lean#L72)
- `EMG.Codes.small_counts` [Codes.lean:83](EffectiveMackeyGleason/Codes.lean#L83)
- `EMG.Codes.capacity` [Codes.lean:90](EffectiveMackeyGleason/Codes.lean#L90)
- `EMG.Codes.four_rows` [Codes.lean:103](EffectiveMackeyGleason/Codes.lean#L103)
- `EMG.Codes.diagonal` [Codes.lean:118](EffectiveMackeyGleason/Codes.lean#L118)

**ComplexCharts (38)**

- `EMG.ComplexCharts.unit_inner` [ComplexCharts.lean:13](EffectiveMackeyGleason/ComplexCharts.lean#L13)
- `EMG.ComplexCharts.norm_unit` [ComplexCharts.lean:17](EffectiveMackeyGleason/ComplexCharts.lean#L17)
- `EMG.ComplexCharts.normalize` [ComplexCharts.lean:23](EffectiveMackeyGleason/ComplexCharts.lean#L23)
- `EMG.ComplexCharts.third` [ComplexCharts.lean:28](EffectiveMackeyGleason/ComplexCharts.lean#L28)
- `EMG.ComplexCharts.adjust` [ComplexCharts.lean:46](EffectiveMackeyGleason/ComplexCharts.lean#L46)
- `EMG.ComplexCharts.second` [ComplexCharts.lean:54](EffectiveMackeyGleason/ComplexCharts.lean#L54)
- `EMG.ComplexCharts.embed_inner` [ComplexCharts.lean:86](EffectiveMackeyGleason/ComplexCharts.lean#L86)
- `EMG.ComplexCharts.embed_unit` [ComplexCharts.lean:94](EffectiveMackeyGleason/ComplexCharts.lean#L94)
- `EMG.ComplexCharts.embed_neg` [ComplexCharts.lean:98](EffectiveMackeyGleason/ComplexCharts.lean#L98)
- `EMG.ComplexCharts.pair_axes` [ComplexCharts.lean:102](EffectiveMackeyGleason/ComplexCharts.lean#L102)
- `EMG.ComplexCharts.projected` [ComplexCharts.lean:136](EffectiveMackeyGleason/ComplexCharts.lean#L136)
- `EMG.ComplexCharts.phase` [ComplexCharts.lean:139](EffectiveMackeyGleason/ComplexCharts.lean#L139)
- `EMG.ComplexCharts.residual_sq` [ComplexCharts.lean:148](EffectiveMackeyGleason/ComplexCharts.lean#L148)
- `EMG.ComplexCharts.chord` [ComplexCharts.lean:160](EffectiveMackeyGleason/ComplexCharts.lean#L160)
- `EMG.ComplexCharts.vector_unit` [ComplexCharts.lean:172](EffectiveMackeyGleason/ComplexCharts.lean#L172)
- `EMG.ComplexCharts.vector_project` [ComplexCharts.lean:175](EffectiveMackeyGleason/ComplexCharts.lean#L175)
- `EMG.ComplexCharts.chart_project` [ComplexCharts.lean:180](EffectiveMackeyGleason/ComplexCharts.lean#L180)
- `EMG.ComplexCharts.chart_orth` [ComplexCharts.lean:189](EffectiveMackeyGleason/ComplexCharts.lean#L189)
- `EMG.ComplexCharts.chart_frame` [ComplexCharts.lean:195](EffectiveMackeyGleason/ComplexCharts.lean#L195)
- `EMG.ComplexCharts.charts_of_domination` [ComplexCharts.lean:203](EffectiveMackeyGleason/ComplexCharts.lean#L203)
- `EMG.ComplexCharts.charts` [ComplexCharts.lean:221](EffectiveMackeyGleason/ComplexCharts.lean#L221)
- `EMG.ComplexCharts.outer_self` [ComplexCharts.lean:230](EffectiveMackeyGleason/ComplexCharts.lean#L230)
- `EMG.ComplexCharts.outer_action` [ComplexCharts.lean:234](EffectiveMackeyGleason/ComplexCharts.lean#L234)
- `EMG.ComplexCharts.axes_orthonormal` [ComplexCharts.lean:243](EffectiveMackeyGleason/ComplexCharts.lean#L243)
- `EMG.ComplexCharts.resolution` [ComplexCharts.lean:250](EffectiveMackeyGleason/ComplexCharts.lean#L250)
- `EMG.ComplexCharts.ket_val` [ComplexCharts.lean:274](EffectiveMackeyGleason/ComplexCharts.lean#L274)
- `EMG.ComplexCharts.ket_unit` [ComplexCharts.lean:277](EffectiveMackeyGleason/ComplexCharts.lean#L277)
- `EMG.ComplexCharts.matrix_charts` [ComplexCharts.lean:304](EffectiveMackeyGleason/ComplexCharts.lean#L304)
- `EMG.ComplexCharts.action_mul` [ComplexCharts.lean:307](EffectiveMackeyGleason/ComplexCharts.lean#L307)
- `EMG.ComplexCharts.outer_trace` [ComplexCharts.lean:311](EffectiveMackeyGleason/ComplexCharts.lean#L311)
- `EMG.ComplexCharts.outer_fixed` [ComplexCharts.lean:315](EffectiveMackeyGleason/ComplexCharts.lean#L315)
- `EMG.ComplexCharts.outer_square` [ComplexCharts.lean:321](EffectiveMackeyGleason/ComplexCharts.lean#L321)
- `EMG.ComplexCharts.trace_norm` [ComplexCharts.lean:324](EffectiveMackeyGleason/ComplexCharts.lean#L324)
- `EMG.ComplexCharts.trace_faithful` [ComplexCharts.lean:329](EffectiveMackeyGleason/ComplexCharts.lean#L329)
- `EMG.ComplexCharts.fixed_unit` [ComplexCharts.lean:340](EffectiveMackeyGleason/ComplexCharts.lean#L340)
- `EMG.ComplexCharts.matrix_ray` [ComplexCharts.lean:353](EffectiveMackeyGleason/ComplexCharts.lean#L353)
- `EMG.ComplexCharts.operator_vector` [ComplexCharts.lean:370](EffectiveMackeyGleason/ComplexCharts.lean#L370)
- `EMG.ComplexCharts.standard_charts` [ComplexCharts.lean:396](EffectiveMackeyGleason/ComplexCharts.lean#L396)

**Compression (44)**

- `EMG.Compression.rho_pos` [Compression.lean:22](EffectiveMackeyGleason/Compression.lean#L22)
- `EMG.Compression.h_nonneg` [Compression.lean:23](EffectiveMackeyGleason/Compression.lean#L23)
- `EMG.Compression.h_sq` [Compression.lean:24](EffectiveMackeyGleason/Compression.lean#L24)
- `EMG.Compression.h_half` [Compression.lean:27](EffectiveMackeyGleason/Compression.lean#L27)
- `EMG.Compression.centered_trace` [Compression.lean:30](EffectiveMackeyGleason/Compression.lean#L30)
- `EMG.Compression.tangent` [Compression.lean:41](EffectiveMackeyGleason/Compression.lean#L41)
- `EMG.Compression.variance` [Compression.lean:74](EffectiveMackeyGleason/Compression.lean#L74)
- `EMG.Compression.integrated_tangent` [Compression.lean:81](EffectiveMackeyGleason/Compression.lean#L81)
- `EMG.Compression.energy_loss` [Compression.lean:103](EffectiveMackeyGleason/Compression.lean#L103)
- `EMG.Compression.root_entropy` [Compression.lean:122](EffectiveMackeyGleason/Compression.lean#L122)
- `EMG.Compression.regularization` [Compression.lean:129](EffectiveMackeyGleason/Compression.lean#L129)
- `EMG.Compression.common_cut` [Compression.lean:146](EffectiveMackeyGleason/Compression.lean#L146)
- `EMG.Compression.compression` [Compression.lean:153](EffectiveMackeyGleason/Compression.lean#L153)
- `EMG.Compression.gamma_bounds` [Compression.lean:187](EffectiveMackeyGleason/Compression.lean#L187)
- `EMG.Compression.recurrence` [Compression.lean:189](EffectiveMackeyGleason/Compression.lean#L189)
- `EMG.Compression.reciprocal_block` [Compression.lean:204](EffectiveMackeyGleason/Compression.lean#L204)
- `EMG.Compression.geometric_decay` [Compression.lean:212](EffectiveMackeyGleason/Compression.lean#L212)
- `EMG.Compression.tree_loss` [Compression.lean:226](EffectiveMackeyGleason/Compression.lean#L226)
- `EMG.Compression.rem_step` [Compression.lean:240](EffectiveMackeyGleason/Compression.lean#L240)
- `EMG.Compression.rem_bounds` [Compression.lean:245](EffectiveMackeyGleason/Compression.lean#L245)
- `EMG.Compression.internal_budget` [Compression.lean:253](EffectiveMackeyGleason/Compression.lean#L253)
- `EMG.Compression.leaf_budget` [Compression.lean:259](EffectiveMackeyGleason/Compression.lean#L259)
- `EMG.Compression.layer_contraction` [Compression.lean:265](EffectiveMackeyGleason/Compression.lean#L265)
- `EMG.Compression.layer_support` [Compression.lean:278](EffectiveMackeyGleason/Compression.lean#L278)
- `EMG.Compression.root_charge` [Compression.lean:296](EffectiveMackeyGleason/Compression.lean#L296)
- `EMG.Compression.early_leaf` [Compression.lean:303](EffectiveMackeyGleason/Compression.lean#L303)
- `EMG.Compression.internal_charge` [Compression.lean:308](EffectiveMackeyGleason/Compression.lean#L308)
- `EMG.Compression.high_low` [Compression.lean:322](EffectiveMackeyGleason/Compression.lean#L322)
- `EMG.Compression.node_charge` [Compression.lean:334](EffectiveMackeyGleason/Compression.lean#L334)
- `EMG.Compression.merge_level` [Compression.lean:350](EffectiveMackeyGleason/Compression.lean#L350)
- `EMG.Compression.all_leaves` [Compression.lean:364](EffectiveMackeyGleason/Compression.lean#L364)
- `EMG.Compression.internal_layer` [Compression.lean:386](EffectiveMackeyGleason/Compression.lean#L386)
- `EMG.Compression.leaf_charge` [Compression.lean:415](EffectiveMackeyGleason/Compression.lean#L415)
- `EMG.Compression.terminal_total` [Compression.lean:426](EffectiveMackeyGleason/Compression.lean#L426)
- `EMG.Compression.telescope` [Compression.lean:437](EffectiveMackeyGleason/Compression.lean#L437)
- `EMG.Compression.noise_budget` [Compression.lean:448](EffectiveMackeyGleason/Compression.lean#L448)
- `EMG.Compression.per_piece` [Compression.lean:461](EffectiveMackeyGleason/Compression.lean#L461)
- `EMG.Compression.h_rising` [Compression.lean:481](EffectiveMackeyGleason/Compression.lean#L481)
- `EMG.Compression.h_falling` [Compression.lean:487](EffectiveMackeyGleason/Compression.lean#L487)
- `EMG.Compression.cell_bound` [Compression.lean:493](EffectiveMackeyGleason/Compression.lean#L493)
- `EMG.Compression.grid_error` [Compression.lean:513](EffectiveMackeyGleason/Compression.lean#L513)
- `EMG.Compression.child_mesh` [Compression.lean:533](EffectiveMackeyGleason/Compression.lean#L533)
- `EMG.Compression.finite_moments` [Compression.lean:542](EffectiveMackeyGleason/Compression.lean#L542)
- `EMG.Compression.weighted_tree` [Compression.lean:561](EffectiveMackeyGleason/Compression.lean#L561)

**Constants (75)**

- `EMG.Constants.G₀_pos` [Constants.lean:31](EffectiveMackeyGleason/Constants.lean#L31)
- `EMG.Constants.G₁_pos` [Constants.lean:32](EffectiveMackeyGleason/Constants.lean#L32)
- `EMG.Constants.G₁_eq` [Constants.lean:33](EffectiveMackeyGleason/Constants.lean#L33)
- `EMG.Constants.Cnorm_eq` [Constants.lean:34](EffectiveMackeyGleason/Constants.lean#L34)
- `EMG.Constants.a₀_eq` [Constants.lean:35](EffectiveMackeyGleason/Constants.lean#L35)
- `EMG.Constants.c_eq` [Constants.lean:36](EffectiveMackeyGleason/Constants.lean#L36)
- `EMG.Constants.e₀_pos` [Constants.lean:38](EffectiveMackeyGleason/Constants.lean#L38)
- `EMG.Constants.boot_pos` [Constants.lean:42](EffectiveMackeyGleason/Constants.lean#L42)
- `EMG.Constants.D_pos` [Constants.lean:47](EffectiveMackeyGleason/Constants.lean#L47)
- `EMG.Constants.c_pos` [Constants.lean:51](EffectiveMackeyGleason/Constants.lean#L51)
- `EMG.Constants.sqrt31_bounds` [Constants.lean:55](EffectiveMackeyGleason/Constants.lean#L55)
- `EMG.Constants.kappa_den_pos` [Constants.lean:59](EffectiveMackeyGleason/Constants.lean#L59)
- `EMG.Constants.kappa_pos` [Constants.lean:60](EffectiveMackeyGleason/Constants.lean#L60)
- `EMG.Constants.kappa_bounds` [Constants.lean:62](EffectiveMackeyGleason/Constants.lean#L62)
- `EMG.Constants.sqrt2_bounds` [Constants.lean:67](EffectiveMackeyGleason/Constants.lean#L67)
- `EMG.Constants.δ₀_bounds` [Constants.lean:71](EffectiveMackeyGleason/Constants.lean#L71)
- `EMG.Constants.k₀_lt_e₀` [Constants.lean:76](EffectiveMackeyGleason/Constants.lean#L76)
- `EMG.Constants.net_den_gt_one` [Constants.lean:88](EffectiveMackeyGleason/Constants.lean#L88)
- `EMG.Constants.fixed_fee_lt_boot` [Constants.lean:93](EffectiveMackeyGleason/Constants.lean#L93)
- `EMG.Constants.boot_arms` [Constants.lean:98](EffectiveMackeyGleason/Constants.lean#L98)
- `EMG.Constants.boot_max` [Constants.lean:105](EffectiveMackeyGleason/Constants.lean#L105)
- `EMG.Constants.fixedNet_range` [Constants.lean:112](EffectiveMackeyGleason/Constants.lean#L112)
- `EMG.Constants.fixedNet_absorb` [Constants.lean:116](EffectiveMackeyGleason/Constants.lean#L116)
- `EMG.Constants.KA_pow` [Constants.lean:129](EffectiveMackeyGleason/Constants.lean#L129)
- `EMG.Constants.boot_max_K` [Constants.lean:140](EffectiveMackeyGleason/Constants.lean#L140)
- `EMG.Constants.boot_upper` [Constants.lean:150](EffectiveMackeyGleason/Constants.lean#L150)
- `EMG.Constants.boot_G₀_tight` [Constants.lean:156](EffectiveMackeyGleason/Constants.lean#L156)
- `EMG.Constants.boot_G₁_tight` [Constants.lean:160](EffectiveMackeyGleason/Constants.lean#L160)
- `EMG.Constants.boot_G₀_lt` [Constants.lean:164](EffectiveMackeyGleason/Constants.lean#L164)
- `EMG.Constants.boot_G₁_lt` [Constants.lean:167](EffectiveMackeyGleason/Constants.lean#L167)
- `EMG.Constants.prefix_upper` [Constants.lean:170](EffectiveMackeyGleason/Constants.lean#L170)
- `EMG.Constants.prefix_G₀_lt` [Constants.lean:177](EffectiveMackeyGleason/Constants.lean#L177)
- `EMG.Constants.prefix_G₁_lt` [Constants.lean:180](EffectiveMackeyGleason/Constants.lean#L180)
- `EMG.Constants.infinite_G₀_lt` [Constants.lean:183](EffectiveMackeyGleason/Constants.lean#L183)
- `EMG.Constants.infinite_G₁_lt` [Constants.lean:186](EffectiveMackeyGleason/Constants.lean#L186)
- `EMG.Constants.prefix_G₀_bits` [Constants.lean:189](EffectiveMackeyGleason/Constants.lean#L189)
- `EMG.Constants.prefix_G₁_bits` [Constants.lean:192](EffectiveMackeyGleason/Constants.lean#L192)
- `EMG.Constants.boolean_cut` [Constants.lean:197](EffectiveMackeyGleason/Constants.lean#L197)
- `EMG.Constants.boolean_fees` [Constants.lean:224](EffectiveMackeyGleason/Constants.lean#L224)
- `EMG.Constants.coordinate_sum` [Constants.lean:230](EffectiveMackeyGleason/Constants.lean#L230)
- `EMG.Constants.coordinate_norm` [Constants.lean:233](EffectiveMackeyGleason/Constants.lean#L233)
- `EMG.Constants.rank_one_sum` [Constants.lean:239](EffectiveMackeyGleason/Constants.lean#L239)
- `EMG.Constants.product_fee` [Constants.lean:246](EffectiveMackeyGleason/Constants.lean#L246)
- `EMG.Constants.product_block` [Constants.lean:252](EffectiveMackeyGleason/Constants.lean#L252)
- `EMG.Constants.two_ray_fee` [Constants.lean:267](EffectiveMackeyGleason/Constants.lean#L267)
- `EMG.Constants.grid_width` [Constants.lean:277](EffectiveMackeyGleason/Constants.lean#L277)
- `EMG.Constants.grid_card` [Constants.lean:284](EffectiveMackeyGleason/Constants.lean#L284)
- `EMG.Constants.grid_strict` [Constants.lean:297](EffectiveMackeyGleason/Constants.lean#L297)
- `EMG.Constants.net_fee` [Constants.lean:307](EffectiveMackeyGleason/Constants.lean#L307)
- `EMG.Constants.fixedNet_boot` [Constants.lean:319](EffectiveMackeyGleason/Constants.lean#L319)
- `EMG.Constants.rank_fee` [Constants.lean:325](EffectiveMackeyGleason/Constants.lean#L325)
- `EMG.Constants.fixed_grid_boot` [Constants.lean:329](EffectiveMackeyGleason/Constants.lean#L329)
- `EMG.Constants.radial_add` [Constants.lean:340](EffectiveMackeyGleason/Constants.lean#L340)
- `EMG.Constants.radial_step` [Constants.lean:351](EffectiveMackeyGleason/Constants.lean#L351)
- `EMG.Constants.radial_affine` [Constants.lean:379](EffectiveMackeyGleason/Constants.lean#L379)
- `EMG.Constants.real_moments` [Constants.lean:411](EffectiveMackeyGleason/Constants.lean#L411)
- `EMG.Constants.complex_moments` [Constants.lean:415](EffectiveMackeyGleason/Constants.lean#L415)
- `EMG.Constants.real_borel_cap` [Constants.lean:419](EffectiveMackeyGleason/Constants.lean#L419)
- `EMG.Constants.complex_borel_cap` [Constants.lean:423](EffectiveMackeyGleason/Constants.lean#L423)
- `EMG.Constants.pi_upper` [Constants.lean:430](EffectiveMackeyGleason/Constants.lean#L430)
- `EMG.Constants.latitude_step` [Constants.lean:449](EffectiveMackeyGleason/Constants.lean#L449)
- `EMG.Constants.latitude_bounds` [Constants.lean:457](EffectiveMackeyGleason/Constants.lean#L457)
- `EMG.Constants.latitude_iterate` [Constants.lean:467](EffectiveMackeyGleason/Constants.lean#L467)
- `EMG.Constants.low_latitude` [Constants.lean:493](EffectiveMackeyGleason/Constants.lean#L493)
- `EMG.Constants.high_latitude` [Constants.lean:518](EffectiveMackeyGleason/Constants.lean#L518)
- `EMG.Constants.pole_transfer` [Constants.lean:524](EffectiveMackeyGleason/Constants.lean#L524)
- `EMG.Constants.pole_borel` [Constants.lean:529](EffectiveMackeyGleason/Constants.lean#L529)
- `EMG.Constants.poleScale_sq` [Constants.lean:535](EffectiveMackeyGleason/Constants.lean#L535)
- `EMG.Constants.pole_large` [Constants.lean:542](EffectiveMackeyGleason/Constants.lean#L542)
- `EMG.Constants.pole_optimized` [Constants.lean:551](EffectiveMackeyGleason/Constants.lean#L551)
- `EMG.Constants.real_bootstrap` [Constants.lean:572](EffectiveMackeyGleason/Constants.lean#L572)
- `EMG.Constants.complex_slice` [Constants.lean:581](EffectiveMackeyGleason/Constants.lean#L581)
- `EMG.Constants.envelope_spec` [Constants.lean:591](EffectiveMackeyGleason/Constants.lean#L591)
- `EMG.Constants.local_to_global` [Constants.lean:620](EffectiveMackeyGleason/Constants.lean#L620)
- `EMG.Constants.envelope_frame` [Constants.lean:630](EffectiveMackeyGleason/Constants.lean#L630)

**ConvexCut (11)**

- `EMG.TracialCut.variance` [ConvexCut.lean:14](EffectiveMackeyGleason/ConvexCut.lean#L14)
- `EMG.TracialCut.score_combo` [ConvexCut.lean:22](EffectiveMackeyGleason/ConvexCut.lean#L22)
- `EMG.TracialCut.cost_convex` [ConvexCut.lean:33](EffectiveMackeyGleason/ConvexCut.lean#L33)
- `EMG.TracialCut.continuous_cost` [ConvexCut.lean:48](EffectiveMackeyGleason/ConvexCut.lean#L48)
- `EMG.TracialCut.score_scale` [ConvexCut.lean:57](EffectiveMackeyGleason/ConvexCut.lean#L57)
- `EMG.TracialCut.score_add` [ConvexCut.lean:63](EffectiveMackeyGleason/ConvexCut.lean#L63)
- `EMG.TracialCut.cost_parts` [ConvexCut.lean:74](EffectiveMackeyGleason/ConvexCut.lean#L74)
- `EMG.TracialCut.mirror_score` [ConvexCut.lean:87](EffectiveMackeyGleason/ConvexCut.lean#L87)
- `EMG.TracialCut.spectral_bound` [ConvexCut.lean:94](EffectiveMackeyGleason/ConvexCut.lean#L94)
- `EMG.TracialCut.split_unit` [ConvexCut.lean:106](EffectiveMackeyGleason/ConvexCut.lean#L106)
- `EMG.TracialCut.unit_bound` [ConvexCut.lean:128](EffectiveMackeyGleason/ConvexCut.lean#L128)

**ConvexRows (6)**

- `EMG.ConvexRows.cancellation` [ConvexRows.lean:50](EffectiveMackeyGleason/ConvexRows.lean#L50)
- `EMG.ConvexRows.diameter` [ConvexRows.lean:61](EffectiveMackeyGleason/ConvexRows.lean#L61)
- `EMG.ConvexRows.exchange` [ConvexRows.lean:69](EffectiveMackeyGleason/ConvexRows.lean#L69)
- `EMG.ConvexRows.rescale` [ConvexRows.lean:97](EffectiveMackeyGleason/ConvexRows.lean#L97)
- `EMG.ConvexRows.descend` [ConvexRows.lean:119](EffectiveMackeyGleason/ConvexRows.lean#L119)
- `EMG.ConvexRows.halve` [ConvexRows.lean:134](EffectiveMackeyGleason/ConvexRows.lean#L134)

**ConvexRowsCone (4)**

- `EMG.ConvexRows.generator` [ConvexRowsCone.lean:44](EffectiveMackeyGleason/ConvexRowsCone.lean#L44)
- `EMG.ConvexRows.test_list` [ConvexRowsCone.lean:71](EffectiveMackeyGleason/ConvexRowsCone.lean#L71)
- `EMG.ConvexRows.ticket_nonneg` [ConvexRowsCone.lean:90](EffectiveMackeyGleason/ConvexRowsCone.lean#L90)
- `EMG.ConvexRows.ball_fit` [ConvexRowsCone.lean:110](EffectiveMackeyGleason/ConvexRowsCone.lean#L110)

**ConvexRowsDilation (8)**

- `EMG.ConvexRows.transport_family` [ConvexRowsDilation.lean:62](EffectiveMackeyGleason/ConvexRowsDilation.lean#L62)
- `EMG.ConvexRows.prescribed_parent` [ConvexRowsDilation.lean:72](EffectiveMackeyGleason/ConvexRowsDilation.lean#L72)
- `EMG.ConvexRows.prescribed_child` [ConvexRowsDilation.lean:81](EffectiveMackeyGleason/ConvexRowsDilation.lean#L81)
- `EMG.ConvexRows.average_const` [ConvexRowsDilation.lean:94](EffectiveMackeyGleason/ConvexRowsDilation.lean#L94)
- `EMG.ConvexRows.avg_bounds` [ConvexRowsDilation.lean:102](EffectiveMackeyGleason/ConvexRowsDilation.lean#L102)
- `EMG.ConvexRows.invisible_rest` [ConvexRowsDilation.lean:116](EffectiveMackeyGleason/ConvexRowsDilation.lean#L116)
- `EMG.ConvexRows.column_one` [ConvexRowsDilation.lean:130](EffectiveMackeyGleason/ConvexRowsDilation.lean#L130)
- `EMG.ConvexRows.cancel_of_entry` [ConvexRowsDilation.lean:134](EffectiveMackeyGleason/ConvexRowsDilation.lean#L134)

**ConvexRowsFit (4)**

- `EMG.ConvexRows.graph_tests` [ConvexRowsFit.lean:22](EffectiveMackeyGleason/ConvexRowsFit.lean#L22)
- `EMG.ConvexRows.fit_center` [ConvexRowsFit.lean:54](EffectiveMackeyGleason/ConvexRowsFit.lean#L54)
- `EMG.ConvexRows.recover` [ConvexRowsFit.lean:70](EffectiveMackeyGleason/ConvexRowsFit.lean#L70)
- `EMG.ConvexRows.rectangle` [ConvexRowsFit.lean:88](EffectiveMackeyGleason/ConvexRowsFit.lean#L88)

**ConvexRowsMean (10)**

- `EMG.ConvexRows.center_neg` [ConvexRowsMean.lean:16](EffectiveMackeyGleason/ConvexRowsMean.lean#L16)
- `EMG.ConvexRows.center_zero` [ConvexRowsMean.lean:19](EffectiveMackeyGleason/ConvexRowsMean.lean#L19)
- `EMG.ConvexRows.upper_le` [ConvexRowsMean.lean:21](EffectiveMackeyGleason/ConvexRowsMean.lean#L21)
- `EMG.ConvexRows.le_upper` [ConvexRowsMean.lean:27](EffectiveMackeyGleason/ConvexRowsMean.lean#L27)
- `EMG.ConvexRows.center_error` [ConvexRowsMean.lean:33](EffectiveMackeyGleason/ConvexRowsMean.lean#L33)
- `EMG.ConvexRows.center_bound` [ConvexRowsMean.lean:48](EffectiveMackeyGleason/ConvexRowsMean.lean#L48)
- `EMG.ConvexRows.half_center` [ConvexRowsMean.lean:56](EffectiveMackeyGleason/ConvexRowsMean.lean#L56)
- `EMG.ConvexRows.triple` [ConvexRowsMean.lean:88](EffectiveMackeyGleason/ConvexRowsMean.lean#L88)
- `EMG.ConvexRows.double_tree` [ConvexRowsMean.lean:98](EffectiveMackeyGleason/ConvexRowsMean.lean#L98)
- `EMG.ConvexRows.vertex` [ConvexRowsMean.lean:129](EffectiveMackeyGleason/ConvexRowsMean.lean#L129)

**CoordinateSchedule (36)**

- `EffectiveMackeyGleason.CoordinateSchedule.rounds_low` [CoordinateSchedule.lean:32](EffectiveMackeyGleason/CoordinateSchedule.lean#L32)
- `EffectiveMackeyGleason.CoordinateSchedule.rounds_main` [CoordinateSchedule.lean:34](EffectiveMackeyGleason/CoordinateSchedule.lean#L34)
- `EffectiveMackeyGleason.CoordinateSchedule.low_bits` [CoordinateSchedule.lean:36](EffectiveMackeyGleason/CoordinateSchedule.lean#L36)
- `EffectiveMackeyGleason.CoordinateSchedule.high_bits` [CoordinateSchedule.lean:39](EffectiveMackeyGleason/CoordinateSchedule.lean#L39)
- `EffectiveMackeyGleason.CoordinateSchedule.smaller_card` [CoordinateSchedule.lean:42](EffectiveMackeyGleason/CoordinateSchedule.lean#L42)
- `EffectiveMackeyGleason.CoordinateSchedule.smaller_half` [CoordinateSchedule.lean:49](EffectiveMackeyGleason/CoordinateSchedule.lean#L49)
- `EffectiveMackeyGleason.CoordinateSchedule.smaller_empty` [CoordinateSchedule.lean:55](EffectiveMackeyGleason/CoordinateSchedule.lean#L55)
- `EffectiveMackeyGleason.CoordinateSchedule.singleton_raw` [CoordinateSchedule.lean:58](EffectiveMackeyGleason/CoordinateSchedule.lean#L58)
- `EffectiveMackeyGleason.CoordinateSchedule.singleton_cut` [CoordinateSchedule.lean:63](EffectiveMackeyGleason/CoordinateSchedule.lean#L63)
- `EffectiveMackeyGleason.CoordinateSchedule.singleton_padding` [CoordinateSchedule.lean:69](EffectiveMackeyGleason/CoordinateSchedule.lean#L69)
- `EffectiveMackeyGleason.CoordinateSchedule.high_padding` [CoordinateSchedule.lean:74](EffectiveMackeyGleason/CoordinateSchedule.lean#L74)
- `EffectiveMackeyGleason.CoordinateSchedule.singleton_cut_padding` [CoordinateSchedule.lean:82](EffectiveMackeyGleason/CoordinateSchedule.lean#L82)
- `EffectiveMackeyGleason.CoordinateSchedule.high_cut_padding` [CoordinateSchedule.lean:86](EffectiveMackeyGleason/CoordinateSchedule.lean#L86)
- `EffectiveMackeyGleason.CoordinateSchedule.singleton_cap` [CoordinateSchedule.lean:90](EffectiveMackeyGleason/CoordinateSchedule.lean#L90)
- `EffectiveMackeyGleason.CoordinateSchedule.low_cap` [CoordinateSchedule.lean:97](EffectiveMackeyGleason/CoordinateSchedule.lean#L97)
- `EffectiveMackeyGleason.CoordinateSchedule.high_cap` [CoordinateSchedule.lean:100](EffectiveMackeyGleason/CoordinateSchedule.lean#L100)
- `EffectiveMackeyGleason.CoordinateSchedule.three_row_cap` [CoordinateSchedule.lean:104](EffectiveMackeyGleason/CoordinateSchedule.lean#L104)
- `EffectiveMackeyGleason.CoordinateSchedule.bits_injective` [CoordinateSchedule.lean:111](EffectiveMackeyGleason/CoordinateSchedule.lean#L111)
- `EffectiveMackeyGleason.CoordinateSchedule.raw_injective` [CoordinateSchedule.lean:123](EffectiveMackeyGleason/CoordinateSchedule.lean#L123)
- `EffectiveMackeyGleason.CoordinateSchedule.raw_separates` [CoordinateSchedule.lean:140](EffectiveMackeyGleason/CoordinateSchedule.lean#L140)
- `EffectiveMackeyGleason.CoordinateSchedule.smaller_iff` [CoordinateSchedule.lean:145](EffectiveMackeyGleason/CoordinateSchedule.lean#L145)
- `EffectiveMackeyGleason.CoordinateSchedule.cut_injective` [CoordinateSchedule.lean:153](EffectiveMackeyGleason/CoordinateSchedule.lean#L153)
- `EffectiveMackeyGleason.CoordinateSchedule.separates` [CoordinateSchedule.lean:157](EffectiveMackeyGleason/CoordinateSchedule.lean#L157)
- `EffectiveMackeyGleason.CoordinateSchedule.take_card` [CoordinateSchedule.lean:164](EffectiveMackeyGleason/CoordinateSchedule.lean#L164)
- `EffectiveMackeyGleason.CoordinateSchedule.low_rows` [CoordinateSchedule.lean:175](EffectiveMackeyGleason/CoordinateSchedule.lean#L175)
- `EffectiveMackeyGleason.CoordinateSchedule.split_three` [CoordinateSchedule.lean:184](EffectiveMackeyGleason/CoordinateSchedule.lean#L184)
- `EffectiveMackeyGleason.CoordinateSchedule.three_rows` [CoordinateSchedule.lean:199](EffectiveMackeyGleason/CoordinateSchedule.lean#L199)
- `EffectiveMackeyGleason.CoordinateSchedule.projector_empty` [CoordinateSchedule.lean:215](EffectiveMackeyGleason/CoordinateSchedule.lean#L215)
- `EffectiveMackeyGleason.CoordinateSchedule.projector_idempotent` [CoordinateSchedule.lean:219](EffectiveMackeyGleason/CoordinateSchedule.lean#L219)
- `EffectiveMackeyGleason.CoordinateSchedule.projectors_commute` [CoordinateSchedule.lean:227](EffectiveMackeyGleason/CoordinateSchedule.lean#L227)
- `EffectiveMackeyGleason.CoordinateSchedule.commute_iff_entries` [CoordinateSchedule.lean:238](EffectiveMackeyGleason/CoordinateSchedule.lean#L238)
- `EffectiveMackeyGleason.CoordinateSchedule.commute_smaller_iff` [CoordinateSchedule.lean:257](EffectiveMackeyGleason/CoordinateSchedule.lean#L257)
- `EffectiveMackeyGleason.CoordinateSchedule.entry_zero` [CoordinateSchedule.lean:261](EffectiveMackeyGleason/CoordinateSchedule.lean#L261)
- `EffectiveMackeyGleason.CoordinateSchedule.diagonal_of_commute` [CoordinateSchedule.lean:266](EffectiveMackeyGleason/CoordinateSchedule.lean#L266)
- `EffectiveMackeyGleason.CoordinateSchedule.commute_iff_diagonal` [CoordinateSchedule.lean:276](EffectiveMackeyGleason/CoordinateSchedule.lean#L276)
- `EffectiveMackeyGleason.CoordinateSchedule.raw_commute_iff_diagonal` [CoordinateSchedule.lean:285](EffectiveMackeyGleason/CoordinateSchedule.lean#L285)

**CornerPrice (13)**

- `EMG.CornerPrice.doubling` [CornerPrice.lean:11](EffectiveMackeyGleason/CornerPrice.lean#L11)
- `EMG.CornerPrice.charge` [CornerPrice.lean:22](EffectiveMackeyGleason/CornerPrice.lean#L22)
- `EMG.CornerPrice.mass_bound` [CornerPrice.lean:64](EffectiveMackeyGleason/CornerPrice.lean#L64)
- `EMG.CornerPrice.central_lower` [CornerPrice.lean:68](EffectiveMackeyGleason/CornerPrice.lean#L68)
- `EMG.CornerPrice.deficit_step` [CornerPrice.lean:72](EffectiveMackeyGleason/CornerPrice.lean#L72)
- `EMG.CornerPrice.distance_lower` [CornerPrice.lean:80](EffectiveMackeyGleason/CornerPrice.lean#L80)
- `EMG.CornerPrice.oscillation` [CornerPrice.lean:90](EffectiveMackeyGleason/CornerPrice.lean#L90)
- `EMG.CornerPrice.cancel` [CornerPrice.lean:96](EffectiveMackeyGleason/CornerPrice.lean#L96)
- `EMG.CornerPrice.weights` [CornerPrice.lean:109](EffectiveMackeyGleason/CornerPrice.lean#L109)
- `EMG.CornerPrice.average` [CornerPrice.lean:115](EffectiveMackeyGleason/CornerPrice.lean#L115)
- `EMG.CornerPrice.binary_mass` [CornerPrice.lean:132](EffectiveMackeyGleason/CornerPrice.lean#L132)
- `EMG.CornerPrice.binary_bound` [CornerPrice.lean:146](EffectiveMackeyGleason/CornerPrice.lean#L146)
- `EMG.CornerPrice.terminal` [CornerPrice.lean:156](EffectiveMackeyGleason/CornerPrice.lean#L156)

**CornerPriceCut (12)**

- `EMG.CornerPrice.best_width` [CornerPriceCut.lean:17](EffectiveMackeyGleason/CornerPriceCut.lean#L17)
- `EMG.CornerPrice.width_exists` [CornerPriceCut.lean:24](EffectiveMackeyGleason/CornerPriceCut.lean#L24)
- `EMG.CornerPrice.split_lower_aux` [CornerPriceCut.lean:39](EffectiveMackeyGleason/CornerPriceCut.lean#L39)
- `EMG.CornerPrice.split_lower` [CornerPriceCut.lean:49](EffectiveMackeyGleason/CornerPriceCut.lean#L49)
- `EMG.CornerPrice.osc_lower` [CornerPriceCut.lean:56](EffectiveMackeyGleason/CornerPriceCut.lean#L56)
- `EMG.CornerPrice.paste_fit` [CornerPriceCut.lean:76](EffectiveMackeyGleason/CornerPriceCut.lean#L76)
- `EMG.CornerPrice.paste` [CornerPriceCut.lean:84](EffectiveMackeyGleason/CornerPriceCut.lean#L84)
- `EMG.CornerPrice.glue` [CornerPriceCut.lean:88](EffectiveMackeyGleason/CornerPriceCut.lean#L88)
- `EMG.CornerPrice.osc_upper` [CornerPriceCut.lean:95](EffectiveMackeyGleason/CornerPriceCut.lean#L95)
- `EMG.CornerPrice.swap` [CornerPriceCut.lean:104](EffectiveMackeyGleason/CornerPriceCut.lean#L104)
- `EMG.CornerPrice.grid_center` [CornerPriceCut.lean:126](EffectiveMackeyGleason/CornerPriceCut.lean#L126)
- `EMG.CornerPrice.split_upper` [CornerPriceCut.lean:138](EffectiveMackeyGleason/CornerPriceCut.lean#L138)

**CornerPriceDigits (4)**

- `EMG.CornerPrice.expansion` [CornerPriceDigits.lean:13](EffectiveMackeyGleason/CornerPriceDigits.lean#L13)
- `EMG.CornerPrice.spectral_digits` [CornerPriceDigits.lean:48](EffectiveMackeyGleason/CornerPriceDigits.lean#L48)
- `EMG.CornerPrice.hull_of_digits` [CornerPriceDigits.lean:58](EffectiveMackeyGleason/CornerPriceDigits.lean#L58)
- `EMG.CornerPrice.spectral_hull` [CornerPriceDigits.lean:80](EffectiveMackeyGleason/CornerPriceDigits.lean#L80)

**CornerPriceDistance (8)**

- `EMG.CornerPrice.midpoint` [CornerPriceDistance.lean:21](EffectiveMackeyGleason/CornerPriceDistance.lean#L21)
- `EMG.CornerPrice.uniform_lower` [CornerPriceDistance.lean:52](EffectiveMackeyGleason/CornerPriceDistance.lean#L52)
- `EMG.CornerPrice.compact_box` [CornerPriceDistance.lean:64](EffectiveMackeyGleason/CornerPriceDistance.lean#L64)
- `EMG.CornerPrice.box_mem` [CornerPriceDistance.lean:79](EffectiveMackeyGleason/CornerPriceDistance.lean#L79)
- `EMG.CornerPrice.attain` [CornerPriceDistance.lean:95](EffectiveMackeyGleason/CornerPriceDistance.lean#L95)
- `EMG.CornerPrice.balanced` [CornerPriceDistance.lean:116](EffectiveMackeyGleason/CornerPriceDistance.lean#L116)
- `EMG.CornerPrice.table_lower` [CornerPriceDistance.lean:130](EffectiveMackeyGleason/CornerPriceDistance.lean#L130)
- `EMG.CornerPrice.table_upper` [CornerPriceDistance.lean:155](EffectiveMackeyGleason/CornerPriceDistance.lean#L155)

**CornerPriceModel (9)**

- `EMG.CornerPrice.Model.trivial` [CornerPriceModel.lean:63](EffectiveMackeyGleason/CornerPriceModel.lean#L63)
- `EMG.CornerPrice.Model.residual` [CornerPriceModel.lean:69](EffectiveMackeyGleason/CornerPriceModel.lean#L69)
- `EMG.CornerPrice.Model.nonnegative` [CornerPriceModel.lean:72](EffectiveMackeyGleason/CornerPriceModel.lean#L72)
- `EMG.CornerPrice.Model.central_charge` [CornerPriceModel.lean:75](EffectiveMackeyGleason/CornerPriceModel.lean#L75)
- `EMG.CornerPrice.Model.mass_complement` [CornerPriceModel.lean:85](EffectiveMackeyGleason/CornerPriceModel.lean#L85)
- `EMG.CornerPrice.Model.binary_trace` [CornerPriceModel.lean:89](EffectiveMackeyGleason/CornerPriceModel.lean#L89)
- `EMG.CornerPrice.Model.total` [CornerPriceModel.lean:137](EffectiveMackeyGleason/CornerPriceModel.lean#L137)
- `EMG.CornerPrice.Model.difference_trace` [CornerPriceModel.lean:156](EffectiveMackeyGleason/CornerPriceModel.lean#L156)
- `EMG.CornerPrice.Model.digit` [CornerPriceModel.lean:164](EffectiveMackeyGleason/CornerPriceModel.lean#L164)

**Corners (75)**

- `EMG.Corners.maximalSelection` [Corners.lean:13](EffectiveMackeyGleason/Corners.lean#L13)
- `EMG.Corners.flip` [Corners.lean:88](EffectiveMackeyGleason/Corners.lean#L88)
- `EMG.Corners.selfOrtho` [Corners.lean:91](EffectiveMackeyGleason/Corners.lean#L91)
- `EMG.Corners.cMono` [Corners.lean:94](EffectiveMackeyGleason/Corners.lean#L94)
- `EMG.Corners.cBot` [Corners.lean:96](EffectiveMackeyGleason/Corners.lean#L96)
- `EMG.Corners.cZero` [Corners.lean:101](EffectiveMackeyGleason/Corners.lean#L101)
- `EMG.Corners.eqNonzero` [Corners.lean:103](EffectiveMackeyGleason/Corners.lean#L103)
- `EMG.Corners.embLe` [Corners.lean:107](EffectiveMackeyGleason/Corners.lean#L107)
- `EMG.Corners.embEq` [Corners.lean:108](EffectiveMackeyGleason/Corners.lean#L108)
- `EMG.Corners.embTrans` [Corners.lean:110](EffectiveMackeyGleason/Corners.lean#L110)
- `EMG.Corners.embCut` [Corners.lean:116](EffectiveMackeyGleason/Corners.lean#L116)
- `EMG.Corners.embAdd` [Corners.lean:120](EffectiveMackeyGleason/Corners.lean#L120)
- `EMG.Corners.bernsteinBelow` [Corners.lean:127](EffectiveMackeyGleason/Corners.lean#L127)
- `EMG.Corners.bernstein` [Corners.lean:155](EffectiveMackeyGleason/Corners.lean#L155)
- `EMG.Corners.orthSup` [Corners.lean:159](EffectiveMackeyGleason/Corners.lean#L159)
- `EMG.Corners.cutOrtho` [Corners.lean:162](EffectiveMackeyGleason/Corners.lean#L162)
- `EMG.Corners.cutJoin` [Corners.lean:165](EffectiveMackeyGleason/Corners.lean#L165)
- `EMG.Corners.cutZero` [Corners.lean:170](EffectiveMackeyGleason/Corners.lean#L170)
- `EMG.Corners.cutFull` [Corners.lean:173](EffectiveMackeyGleason/Corners.lean#L173)
- `EMG.Corners.cutNZ` [Corners.lean:176](EffectiveMackeyGleason/Corners.lean#L176)
- `EMG.Corners.exhausted` [Corners.lean:180](EffectiveMackeyGleason/Corners.lean#L180)
- `EMG.Corners.cutExhausted` [Corners.lean:183](EffectiveMackeyGleason/Corners.lean#L183)
- `EMG.Corners.maximalMatching` [Corners.lean:189](EffectiveMackeyGleason/Corners.lean#L189)
- `EMG.Corners.comparison` [Corners.lean:211](EffectiveMackeyGleason/Corners.lean#L211)
- `EMG.Corners.failedComparison` [Corners.lean:227](EffectiveMackeyGleason/Corners.lean#L227)
- `EMG.Corners.abBelow` [Corners.lean:239](EffectiveMackeyGleason/Corners.lean#L239)
- `EMG.Corners.abFinite` [Corners.lean:244](EffectiveMackeyGleason/Corners.lean#L244)
- `EMG.Corners.abEmb` [Corners.lean:248](EffectiveMackeyGleason/Corners.lean#L248)
- `EMG.Corners.pairUp` [Corners.lean:278](EffectiveMackeyGleason/Corners.lean#L278)
- `EMG.Corners.abNoPair` [Corners.lean:282](EffectiveMackeyGleason/Corners.lean#L282)
- `EMG.Corners.localSplit` [Corners.lean:287](EffectiveMackeyGleason/Corners.lean#L287)
- `EMG.Corners.abDense` [Corners.lean:306](EffectiveMackeyGleason/Corners.lean#L306)
- `EMG.Corners.residual` [Corners.lean:317](EffectiveMackeyGleason/Corners.lean#L317)
- `EMG.Corners.maximalPairs` [Corners.lean:342](EffectiveMackeyGleason/Corners.lean#L342)
- `EMG.Corners.partitionOfMaximal` [Corners.lean:359](EffectiveMackeyGleason/Corners.lean#L359)
- `EMG.Corners.supOrtho` [Corners.lean:390](EffectiveMackeyGleason/Corners.lean#L390)
- `EMG.Corners.cutVanish` [Corners.lean:393](EffectiveMackeyGleason/Corners.lean#L393)
- `EMG.Corners.vanishEq` [Corners.lean:396](EffectiveMackeyGleason/Corners.lean#L396)
- `EMG.Corners.reserveTarget` [Corners.lean:401](EffectiveMackeyGleason/Corners.lean#L401)
- `EMG.Corners.thirdCopies` [Corners.lean:445](EffectiveMackeyGleason/Corners.lean#L445)
- `EMG.Corners.partitionThird` [Corners.lean:470](EffectiveMackeyGleason/Corners.lean#L470)
- `EMG.Corners.finiteBelow` [Corners.lean:479](EffectiveMackeyGleason/Corners.lean#L479)
- `EMG.Corners.finiteRigid` [Corners.lean:489](EffectiveMackeyGleason/Corners.lean#L489)
- `EMG.Corners.fullSplit` [Corners.lean:494](EffectiveMackeyGleason/Corners.lean#L494)
- `EMG.Corners.sumNat` [Corners.lean:536](EffectiveMackeyGleason/Corners.lean#L536)
- `EMG.Corners.finiteShift` [Corners.lean:547](EffectiveMackeyGleason/Corners.lean#L547)
- `EMG.Corners.finiteDescent` [Corners.lean:560](EffectiveMackeyGleason/Corners.lean#L560)
- `EMG.Corners.finiteSmall` [Corners.lean:584](EffectiveMackeyGleason/Corners.lean#L584)
- `EMG.Corners.saturate` [Corners.lean:609](EffectiveMackeyGleason/Corners.lean#L609)
- `EMG.Corners.finiteLocalPairing` [Corners.lean:628](EffectiveMackeyGleason/Corners.lean#L628)
- `EMG.Corners.finiteTransfer` [Corners.lean:648](EffectiveMackeyGleason/Corners.lean#L648)
- `EMG.Corners.finiteEmb` [Corners.lean:655](EffectiveMackeyGleason/Corners.lean#L655)
- `EMG.Corners.finiteIntoLarge` [Corners.lean:659](EffectiveMackeyGleason/Corners.lean#L659)
- `EMG.Corners.packTwo` [Corners.lean:665](EffectiveMackeyGleason/Corners.lean#L665)
- `EMG.Corners.absorb` [Corners.lean:671](EffectiveMackeyGleason/Corners.lean#L671)
- `EMG.Corners.infiniteSequence` [Corners.lean:674](EffectiveMackeyGleason/Corners.lean#L674)
- `EMG.Corners.infiniteDoublePiece` [Corners.lean:714](EffectiveMackeyGleason/Corners.lean#L714)
- `EMG.Corners.largeCore` [Corners.lean:725](EffectiveMackeyGleason/Corners.lean#L725)
- `EMG.Corners.largeDoubles` [Corners.lean:742](EffectiveMackeyGleason/Corners.lean#L742)
- `EMG.Corners.largeHalving` [Corners.lean:784](EffectiveMackeyGleason/Corners.lean#L784)
- `EMG.Corners.sigmaEmbBelow` [Corners.lean:825](EffectiveMackeyGleason/Corners.lean#L825)
- `EMG.Corners.decompose` [Corners.lean:833](EffectiveMackeyGleason/Corners.lean#L833)
- `EMG.Corners.countableCopies` [Corners.lean:848](EffectiveMackeyGleason/Corners.lean#L848)
- `EMG.Corners.countablePack` [Corners.lean:882](EffectiveMackeyGleason/Corners.lean#L882)
- `EMG.Corners.sigmaIntoLarge` [Corners.lean:894](EffectiveMackeyGleason/Corners.lean#L894)
- `EMG.Corners.cutSum` [Corners.lean:906](EffectiveMackeyGleason/Corners.lean#L906)
- `EMG.Corners.transfinitePack` [Corners.lean:917](EffectiveMackeyGleason/Corners.lean#L917)
- `EMG.Corners.shortCover` [Corners.lean:964](EffectiveMackeyGleason/Corners.lean#L964)
- `EMG.Corners.smallPrefix` [Corners.lean:990](EffectiveMackeyGleason/Corners.lean#L990)
- `EMG.Corners.minimalPack` [Corners.lean:1006](EffectiveMackeyGleason/Corners.lean#L1006)
- `EMG.Corners.infiniteLocalPairing` [Corners.lean:1030](EffectiveMackeyGleason/Corners.lean#L1030)
- `EMG.Corners.residualCorner` [Corners.lean:1054](EffectiveMackeyGleason/Corners.lean#L1054)
- `EMG.Corners.maximalPartition` [Corners.lean:1058](EffectiveMackeyGleason/Corners.lean#L1058)
- `EMG.Corners.masaHalving` [Corners.lean:1063](EffectiveMackeyGleason/Corners.lean#L1063)
- `EMG.Corners.twoThirdCopies` [Corners.lean:1080](EffectiveMackeyGleason/Corners.lean#L1080)

**Cylinder (48)**

- `EMG.Cylinder.site_mul` [Cylinder.lean:14](EffectiveMackeyGleason/Cylinder.lean#L14)
- `EMG.Cylinder.site_add` [Cylinder.lean:19](EffectiveMackeyGleason/Cylinder.lean#L19)
- `EMG.Cylinder.site_one` [Cylinder.lean:24](EffectiveMackeyGleason/Cylinder.lean#L24)
- `EMG.Cylinder.site_comm` [Cylinder.lean:28](EffectiveMackeyGleason/Cylinder.lean#L28)
- `EMG.Cylinder.bit_projection` [Cylinder.lean:37](EffectiveMackeyGleason/Cylinder.lean#L37)
- `EMG.Cylinder.half` [Cylinder.lean:48](EffectiveMackeyGleason/Cylinder.lean#L48)
- `EMG.Cylinder.block_mem` [Cylinder.lean:71](EffectiveMackeyGleason/Cylinder.lean#L71)
- `EMG.Cylinder.block_trace` [Cylinder.lean:80](EffectiveMackeyGleason/Cylinder.lean#L80)
- `EMG.Cylinder.mass` [Cylinder.lean:93](EffectiveMackeyGleason/Cylinder.lean#L93)
- `EMG.Cylinder.independent` [Cylinder.lean:98](EffectiveMackeyGleason/Cylinder.lean#L98)
- `EMG.Cylinder.product` [Cylinder.lean:106](EffectiveMackeyGleason/Cylinder.lean#L106)
- `EMG.Cylinder.complement` [Cylinder.lean:113](EffectiveMackeyGleason/Cylinder.lean#L113)
- `EMG.Cylinder.event_projection` [Cylinder.lean:119](EffectiveMackeyGleason/Cylinder.lean#L119)
- `EMG.Cylinder.bits_commute` [Cylinder.lean:127](EffectiveMackeyGleason/Cylinder.lean#L127)
- `EMG.Cylinder.events_commute` [Cylinder.lean:133](EffectiveMackeyGleason/Cylinder.lean#L133)
- `EMG.Cylinder.join_comm` [Cylinder.lean:148](EffectiveMackeyGleason/Cylinder.lean#L148)
- `EMG.Cylinder.join_projection` [Cylinder.lean:155](EffectiveMackeyGleason/Cylinder.lean#L155)
- `EMG.Cylinder.join_cover` [Cylinder.lean:163](EffectiveMackeyGleason/Cylinder.lean#L163)
- `EMG.Cylinder.trace_nonneg` [Cylinder.lean:186](EffectiveMackeyGleason/Cylinder.lean#L186)
- `EMG.Cylinder.join_step` [Cylinder.lean:189](EffectiveMackeyGleason/Cylinder.lean#L189)
- `EMG.Cylinder.positive_upper` [Cylinder.lean:197](EffectiveMackeyGleason/Cylinder.lean#L197)
- `EMG.Cylinder.positive_norm` [Cylinder.lean:214](EffectiveMackeyGleason/Cylinder.lean#L214)
- `EMG.Cylinder.sand_apply` [Cylinder.lean:231](EffectiveMackeyGleason/Cylinder.lean#L231)
- `EMG.Cylinder.sand_bound` [Cylinder.lean:233](EffectiveMackeyGleason/Cylinder.lean#L233)
- `EMG.Cylinder.compress` [Cylinder.lean:244](EffectiveMackeyGleason/Cylinder.lean#L244)
- `EMG.Cylinder.order_unit` [Cylinder.lean:250](EffectiveMackeyGleason/Cylinder.lean#L250)
- `EMG.Cylinder.projection_cone` [Cylinder.lean:256](EffectiveMackeyGleason/Cylinder.lean#L256)
- `EMG.Cylinder.compress_bound` [Cylinder.lean:261](EffectiveMackeyGleason/Cylinder.lean#L261)
- `EMG.Cylinder.join_increasing` [Cylinder.lean:273](EffectiveMackeyGleason/Cylinder.lean#L273)
- `EMG.Cylinder.join_below` [Cylinder.lean:278](EffectiveMackeyGleason/Cylinder.lean#L278)
- `EMG.Cylinder.below_trans` [Cylinder.lean:287](EffectiveMackeyGleason/Cylinder.lean#L287)
- `EMG.Cylinder.tails` [Cylinder.lean:292](EffectiveMackeyGleason/Cylinder.lean#L292)
- `EMG.Cylinder.zero_traceDual` [Cylinder.lean:312](EffectiveMackeyGleason/Cylinder.lean#L312)
- `EMG.Cylinder.projection_le` [Cylinder.lean:319](EffectiveMackeyGleason/Cylinder.lean#L319)
- `EMG.Cylinder.density_null` [Cylinder.lean:324](EffectiveMackeyGleason/Cylinder.lean#L324)
- `EMG.Cylinder.obstruction` [Cylinder.lean:345](EffectiveMackeyGleason/Cylinder.lean#L345)
- `EMG.Cylinder.reverse_product` [Cylinder.lean:379](EffectiveMackeyGleason/Cylinder.lean#L379)
- `EMG.Cylinder.gap` [Cylinder.lean:383](EffectiveMackeyGleason/Cylinder.lean#L383)
- `EMG.Cylinder.order_obstruction` [Cylinder.lean:390](EffectiveMackeyGleason/Cylinder.lean#L390)
- `EMG.Cylinder.zeros_projection` [Cylinder.lean:418](EffectiveMackeyGleason/Cylinder.lean#L418)
- `EMG.Cylinder.zeros_down` [Cylinder.lean:424](EffectiveMackeyGleason/Cylinder.lean#L424)
- `EMG.Cylinder.zeros_trace` [Cylinder.lean:428](EffectiveMackeyGleason/Cylinder.lean#L428)
- `EMG.Cylinder.vanish_right` [Cylinder.lean:436](EffectiveMackeyGleason/Cylinder.lean#L436)
- `EMG.Cylinder.disjoint_prefix` [Cylinder.lean:439](EffectiveMackeyGleason/Cylinder.lean#L439)
- `EMG.Cylinder.thirds_step` [Cylinder.lean:450](EffectiveMackeyGleason/Cylinder.lean#L450)
- `EMG.Cylinder.thirds_projection` [Cylinder.lean:471](EffectiveMackeyGleason/Cylinder.lean#L471)
- `EMG.Cylinder.thirds_trace` [Cylinder.lean:476](EffectiveMackeyGleason/Cylinder.lean#L476)
- `EMG.Cylinder.third_exists` [Cylinder.lean:485](EffectiveMackeyGleason/Cylinder.lean#L485)

**DartPorts (7)**

- `EMG.DartPorts.port_bijective` [DartPorts.lean:14](EffectiveMackeyGleason/DartPorts.lean#L14)
- `EMG.DartPorts.port_sum` [DartPorts.lean:43](EffectiveMackeyGleason/DartPorts.lean#L43)
- `EMG.DartPorts.port_energy` [DartPorts.lean:49](EffectiveMackeyGleason/DartPorts.lean#L49)
- `EMG.DartPorts.gap_of_centered` [DartPorts.lean:58](EffectiveMackeyGleason/DartPorts.lean#L58)
- `EMG.DartPorts.gap_of_adjacency` [DartPorts.lean:79](EffectiveMackeyGleason/DartPorts.lean#L79)
- `EMG.DartPorts.gap_reindex` [DartPorts.lean:90](EffectiveMackeyGleason/DartPorts.lean#L90)
- `EMG.DartPorts.indexed_ports` [DartPorts.lean:98](EffectiveMackeyGleason/DartPorts.lean#L98)

**DartRamanujan (4)**

- `EMG.SharpCapacity.gap_eq_ramanujan` [DartRamanujan.lean:9](EffectiveMackeyGleason/DartRamanujan.lean#L9)
- `EMG.SharpCapacity.ramanujan_ports` [DartRamanujan.lean:15](EffectiveMackeyGleason/DartRamanujan.lean#L15)
- `EMG.SharpCapacity.expanders` [DartRamanujan.lean:28](EffectiveMackeyGleason/DartRamanujan.lean#L28)
- `EMG.SharpCapacity.linearization_of_transport` [DartRamanujan.lean:35](EffectiveMackeyGleason/DartRamanujan.lean#L35)

**DifferentialKernel (14)**

- `EMG.Differential.wave_sq` [DifferentialKernel.lean:13](EffectiveMackeyGleason/DifferentialKernel.lean#L13)
- `EMG.Differential.tau_add` [DifferentialKernel.lean:19](EffectiveMackeyGleason/DifferentialKernel.lean#L19)
- `EMG.Differential.tau_comm` [DifferentialKernel.lean:21](EffectiveMackeyGleason/DifferentialKernel.lean#L21)
- `EMG.Differential.tau_star` [DifferentialKernel.lean:25](EffectiveMackeyGleason/DifferentialKernel.lean#L25)
- `EMG.Differential.tau_pos` [DifferentialKernel.lean:28](EffectiveMackeyGleason/DifferentialKernel.lean#L28)
- `EMG.Differential.diag_star` [DifferentialKernel.lean:40](EffectiveMackeyGleason/DifferentialKernel.lean#L40)
- `EMG.Differential.diag_sq` [DifferentialKernel.lean:43](EffectiveMackeyGleason/DifferentialKernel.lean#L43)
- `EMG.Differential.tau_diag` [DifferentialKernel.lean:46](EffectiveMackeyGleason/DifferentialKernel.lean#L46)
- `EMG.Differential.entry_pos` [DifferentialKernel.lean:51](EffectiveMackeyGleason/DifferentialKernel.lean#L51)
- `EMG.Differential.atomic_int` [DifferentialKernel.lean:60](EffectiveMackeyGleason/DifferentialKernel.lean#L60)
- `EMG.Differential.atomic_eval` [DifferentialKernel.lean:66](EffectiveMackeyGleason/DifferentialKernel.lean#L66)
- `EMG.Differential.profile` [DifferentialKernel.lean:85](EffectiveMackeyGleason/DifferentialKernel.lean#L85)
- `EMG.Differential.trace_cs` [DifferentialKernel.lean:93](EffectiveMackeyGleason/DifferentialKernel.lean#L93)
- `EMG.Differential.mixed_cs` [DifferentialKernel.lean:107](EffectiveMackeyGleason/DifferentialKernel.lean#L107)

**DifferentialMixed (13)**

- `EMG.Differential.harmonic_symm` [DifferentialMixed.lean:14](EffectiveMackeyGleason/DifferentialMixed.lean#L14)
- `EMG.Differential.wave_integrable` [DifferentialMixed.lean:18](EffectiveMackeyGleason/DifferentialMixed.lean#L18)
- `EMG.Differential.mix_sub` [DifferentialMixed.lean:34](EffectiveMackeyGleason/DifferentialMixed.lean#L34)
- `EMG.Differential.mix_star` [DifferentialMixed.lean:39](EffectiveMackeyGleason/DifferentialMixed.lean#L39)
- `EMG.Differential.mix_trace` [DifferentialMixed.lean:44](EffectiveMackeyGleason/DifferentialMixed.lean#L44)
- `EMG.Differential.pulse_trace` [DifferentialMixed.lean:56](EffectiveMackeyGleason/DifferentialMixed.lean#L56)
- `EMG.Differential.mixed_total` [DifferentialMixed.lean:71](EffectiveMackeyGleason/DifferentialMixed.lean#L71)
- `EMG.Differential.kernel_value` [DifferentialMixed.lean:90](EffectiveMackeyGleason/DifferentialMixed.lean#L90)
- `EMG.Differential.parts_add` [DifferentialMixed.lean:98](EffectiveMackeyGleason/DifferentialMixed.lean#L98)
- `EMG.Differential.parts_sub` [DifferentialMixed.lean:104](EffectiveMackeyGleason/DifferentialMixed.lean#L104)
- `EMG.Differential.slope_formula` [DifferentialMixed.lean:110](EffectiveMackeyGleason/DifferentialMixed.lean#L110)
- `EMG.Differential.diff_formula` [DifferentialMixed.lean:140](EffectiveMackeyGleason/DifferentialMixed.lean#L140)
- `EMG.Differential.diff_trace` [DifferentialMixed.lean:151](EffectiveMackeyGleason/DifferentialMixed.lean#L151)

**DifferentialPotential (4)**

- `EMG.Differential.scalar_continuous` [DifferentialPotential.lean:12](EffectiveMackeyGleason/DifferentialPotential.lean#L12)
- `EMG.Differential.potential_scalar` [DifferentialPotential.lean:24](EffectiveMackeyGleason/DifferentialPotential.lean#L24)
- `EMG.Differential.potential_derivative` [DifferentialPotential.lean:57](EffectiveMackeyGleason/DifferentialPotential.lean#L57)
- `EMG.Differential.square_scalar` [DifferentialPotential.lean:74](EffectiveMackeyGleason/DifferentialPotential.lean#L74)

**DifferentialSpectral (21)**

- `EMG.Differential.rot_mul` [DifferentialSpectral.lean:17](EffectiveMackeyGleason/DifferentialSpectral.lean#L17)
- `EMG.Differential.uu` [DifferentialSpectral.lean:26](EffectiveMackeyGleason/DifferentialSpectral.lean#L26)
- `EMG.Differential.su` [DifferentialSpectral.lean:27](EffectiveMackeyGleason/DifferentialSpectral.lean#L27)
- `EMG.Differential.back_rot` [DifferentialSpectral.lean:31](EffectiveMackeyGleason/DifferentialSpectral.lean#L31)
- `EMG.Differential.rot_back` [DifferentialSpectral.lean:36](EffectiveMackeyGleason/DifferentialSpectral.lean#L36)
- `EMG.Differential.rot_inj` [DifferentialSpectral.lean:41](EffectiveMackeyGleason/DifferentialSpectral.lean#L41)
- `EMG.Differential.spectral` [DifferentialSpectral.lean:47](EffectiveMackeyGleason/DifferentialSpectral.lean#L47)
- `EMG.Differential.intertwine` [DifferentialSpectral.lean:50](EffectiveMackeyGleason/DifferentialSpectral.lean#L50)
- `EMG.Differential.fc_rot` [DifferentialSpectral.lean:60](EffectiveMackeyGleason/DifferentialSpectral.lean#L60)
- `EMG.Differential.compactU` [DifferentialSpectral.lean:78](EffectiveMackeyGleason/DifferentialSpectral.lean#L78)
- `EMG.Differential.continuous_fc` [DifferentialSpectral.lean:93](EffectiveMackeyGleason/DifferentialSpectral.lean#L93)
- `EMG.Differential.rot_sub` [DifferentialSpectral.lean:136](EffectiveMackeyGleason/DifferentialSpectral.lean#L136)
- `EMG.Differential.rot_smul` [DifferentialSpectral.lean:139](EffectiveMackeyGleason/DifferentialSpectral.lean#L139)
- `EMG.Differential.rot_one` [DifferentialSpectral.lean:142](EffectiveMackeyGleason/DifferentialSpectral.lean#L142)
- `EMG.Differential.fc_basic` [DifferentialSpectral.lean:144](EffectiveMackeyGleason/DifferentialSpectral.lean#L144)
- `EMG.Differential.fc_diff` [DifferentialSpectral.lean:147](EffectiveMackeyGleason/DifferentialSpectral.lean#L147)
- `EMG.Differential.fc_column` [DifferentialSpectral.lean:161](EffectiveMackeyGleason/DifferentialSpectral.lean#L161)
- `EMG.Differential.tau_rot` [DifferentialSpectral.lean:193](EffectiveMackeyGleason/DifferentialSpectral.lean#L193)
- `EMG.Differential.tau_smul` [DifferentialSpectral.lean:197](EffectiveMackeyGleason/DifferentialSpectral.lean#L197)
- `EMG.Differential.tau_sub` [DifferentialSpectral.lean:200](EffectiveMackeyGleason/DifferentialSpectral.lean#L200)
- `EMG.Differential.trace_derivative` [DifferentialSpectral.lean:206](EffectiveMackeyGleason/DifferentialSpectral.lean#L206)

**DifferentialTransport (17)**

- `EMG.Differential.rot_add` [DifferentialTransport.lean:13](EffectiveMackeyGleason/DifferentialTransport.lean#L13)
- `EMG.Differential.rot_star` [DifferentialTransport.lean:16](EffectiveMackeyGleason/DifferentialTransport.lean#L16)
- `EMG.Differential.fc_star` [DifferentialTransport.lean:19](EffectiveMackeyGleason/DifferentialTransport.lean#L19)
- `EMG.Differential.fc_product` [DifferentialTransport.lean:24](EffectiveMackeyGleason/DifferentialTransport.lean#L24)
- `EMG.Differential.fc_self` [DifferentialTransport.lean:30](EffectiveMackeyGleason/DifferentialTransport.lean#L30)
- `EMG.Differential.fc_sum` [DifferentialTransport.lean:34](EffectiveMackeyGleason/DifferentialTransport.lean#L34)
- `EMG.Differential.fc_split` [DifferentialTransport.lean:44](EffectiveMackeyGleason/DifferentialTransport.lean#L44)
- `EMG.Differential.sgn_prod` [DifferentialTransport.lean:54](EffectiveMackeyGleason/DifferentialTransport.lean#L54)
- `EMG.Differential.sgn_comm` [DifferentialTransport.lean:67](EffectiveMackeyGleason/DifferentialTransport.lean#L67)
- `EMG.Differential.sgn_unit` [DifferentialTransport.lean:73](EffectiveMackeyGleason/DifferentialTransport.lean#L73)
- `EMG.Differential.rotated_unit` [DifferentialTransport.lean:84](EffectiveMackeyGleason/DifferentialTransport.lean#L84)
- `EMG.Differential.factor_sq` [DifferentialTransport.lean:91](EffectiveMackeyGleason/DifferentialTransport.lean#L91)
- `EMG.Differential.factor_trace` [DifferentialTransport.lean:101](EffectiveMackeyGleason/DifferentialTransport.lean#L101)
- `EMG.Differential.reindex_value` [DifferentialTransport.lean:111](EffectiveMackeyGleason/DifferentialTransport.lean#L111)
- `EMG.Differential.spectralKernel_value` [DifferentialTransport.lean:131](EffectiveMackeyGleason/DifferentialTransport.lean#L131)
- `EMG.Differential.kernel_difference` [DifferentialTransport.lean:141](EffectiveMackeyGleason/DifferentialTransport.lean#L141)
- `EMG.Differential.signed_derivative` [DifferentialTransport.lean:151](EffectiveMackeyGleason/DifferentialTransport.lean#L151)

**Dilation (7)**

- `EMG.Dilation.isometry` [Dilation.lean:9](EffectiveMackeyGleason/Dilation.lean#L9)
- `EMG.Dilation.self` [Dilation.lean:18](EffectiveMackeyGleason/Dilation.lean#L18)
- `EMG.Dilation.product` [Dilation.lean:22](EffectiveMackeyGleason/Dilation.lean#L22)
- `EMG.Dilation.idempotent` [Dilation.lean:29](EffectiveMackeyGleason/Dilation.lean#L29)
- `EMG.Dilation.orthogonal` [Dilation.lean:35](EffectiveMackeyGleason/Dilation.lean#L35)
- `EMG.Dilation.top_corner` [Dilation.lean:41](EffectiveMackeyGleason/Dilation.lean#L41)
- `EMG.Dilation.common_corner` [Dilation.lean:45](EffectiveMackeyGleason/Dilation.lean#L45)

**Dixmier (4)**

- `EMG.TracialCut.hull_bound` [Dixmier.lean:14](EffectiveMackeyGleason/Dixmier.lean#L14)
- `EMG.TracialCut.central_tuple` [Dixmier.lean:39](EffectiveMackeyGleason/Dixmier.lean#L39)
- `EMG.TracialCut.simultaneous_bound` [Dixmier.lean:49](EffectiveMackeyGleason/Dixmier.lean#L49)
- `EMG.TracialCut.common_gain` [Dixmier.lean:67](EffectiveMackeyGleason/Dixmier.lean#L67)

**DualCalculus (7)**

- `EMG.DualSpectral.part_pos` [DualCalculus.lean:16](EffectiveMackeyGleason/DualCalculus.lean#L16)
- `EMG.DualSpectral.part_neg` [DualCalculus.lean:19](EffectiveMackeyGleason/DualCalculus.lean#L19)
- `EMG.DualSpectral.pair_eq` [DualCalculus.lean:28](EffectiveMackeyGleason/DualCalculus.lean#L28)
- `EMG.DualSpectral.rep_sum` [DualCalculus.lean:43](EffectiveMackeyGleason/DualCalculus.lean#L43)
- `EMG.DualSpectral.tested` [DualCalculus.lean:51](EffectiveMackeyGleason/DualCalculus.lean#L51)
- `EMG.DualSpectral.test_derivative` [DualCalculus.lean:61](EffectiveMackeyGleason/DualCalculus.lean#L61)
- `EMG.DualSpectral.full_transport` [DualCalculus.lean:101](EffectiveMackeyGleason/DualCalculus.lean#L101)

**DualPotential (3)**

- `EMG.DualSpectral.density_tau` [DualPotential.lean:12](EffectiveMackeyGleason/DualPotential.lean#L12)
- `EMG.DualSpectral.positive` [DualPotential.lean:19](EffectiveMackeyGleason/DualPotential.lean#L19)
- `EMG.DualSpectral.derivative` [DualPotential.lean:27](EffectiveMackeyGleason/DualPotential.lean#L27)

**DualSpectral (14)**

- `EMG.DualSpectral.herm` [DualSpectral.lean:15](EffectiveMackeyGleason/DualSpectral.lean#L15)
- `EMG.DualSpectral.diag_star` [DualSpectral.lean:17](EffectiveMackeyGleason/DualSpectral.lean#L17)
- `EMG.DualSpectral.rep_lift` [DualSpectral.lean:30](EffectiveMackeyGleason/DualSpectral.lean#L30)
- `EMG.DualSpectral.rotate` [DualSpectral.lean:33](EffectiveMackeyGleason/DualSpectral.lean#L33)
- `EMG.DualSpectral.trace_pair` [DualSpectral.lean:37](EffectiveMackeyGleason/DualSpectral.lean#L37)
- `EMG.DualSpectral.rotated_pair` [DualSpectral.lean:48](EffectiveMackeyGleason/DualSpectral.lean#L48)
- `EMG.DualSpectral.entry_bound` [DualSpectral.lean:57](EffectiveMackeyGleason/DualSpectral.lean#L57)
- `EMG.DualSpectral.polar_abs` [DualSpectral.lean:74](EffectiveMackeyGleason/DualSpectral.lean#L74)
- `EMG.DualSpectral.sign_unitary` [DualSpectral.lean:80](EffectiveMackeyGleason/DualSpectral.lean#L80)
- `EMG.DualSpectral.contractive` [DualSpectral.lean:99](EffectiveMackeyGleason/DualSpectral.lean#L99)
- `EMG.DualSpectral.dual_norm` [DualSpectral.lean:104](EffectiveMackeyGleason/DualSpectral.lean#L104)
- `EMG.DualSpectral.mass` [DualSpectral.lean:124](EffectiveMackeyGleason/DualSpectral.lean#L124)
- `EMG.DualSpectral.inverse` [DualSpectral.lean:134](EffectiveMackeyGleason/DualSpectral.lean#L134)
- `EMG.DualSpectral.split` [DualSpectral.lean:145](EffectiveMackeyGleason/DualSpectral.lean#L145)

**Elimination (6)**

- `EMG.Sync.distance` [Elimination.lean:18](EffectiveMackeyGleason/Elimination.lean#L18)
- `EMG.Sync.finite` [Elimination.lean:37](EffectiveMackeyGleason/Elimination.lean#L37)
- `EMG.Sync.low` [Elimination.lean:56](EffectiveMackeyGleason/Elimination.lean#L56)
- `EMG.Sync.residual` [Elimination.lean:69](EffectiveMackeyGleason/Elimination.lean#L69)
- `EMG.Sync.fit_finite` [Elimination.lean:80](EffectiveMackeyGleason/Elimination.lean#L80)
- `EMG.Sync.fit_low` [Elimination.lean:91](EffectiveMackeyGleason/Elimination.lean#L91)

**Embed (11)**

- `EMG.FinitePlane.extend_subspace` [Embed.lean:14](EffectiveMackeyGleason/Embed.lean#L14)
- `EMG.FinitePlane.chart_of_triple` [Embed.lean:38](EffectiveMackeyGleason/Embed.lean#L38)
- `EMG.FinitePlane.chart_gram` [Embed.lean:56](EffectiveMackeyGleason/Embed.lean#L56)
- `EMG.FinitePlane.frameHom_injective` [Embed.lean:83](EffectiveMackeyGleason/Embed.lean#L83)
- `EMG.FinitePlane.frameHom_ray` [Embed.lean:92](EffectiveMackeyGleason/Embed.lean#L92)
- `EMG.FinitePlane.ray_trace_unit` [Embed.lean:103](EffectiveMackeyGleason/Embed.lean#L103)
- `EMG.FinitePlane.ray_square_unit` [Embed.lean:108](EffectiveMackeyGleason/Embed.lean#L108)
- `EMG.FinitePlane.chart_unit_fit` [Embed.lean:121](EffectiveMackeyGleason/Embed.lean#L121)
- `EMG.FinitePlane.form_real_smul` [Embed.lean:142](EffectiveMackeyGleason/Embed.lean#L142)
- `EMG.FinitePlane.rayExtension_unit` [Embed.lean:153](EffectiveMackeyGleason/Embed.lean#L153)
- `EMG.FinitePlane.local_to_quadratic` [Embed.lean:158](EffectiveMackeyGleason/Embed.lean#L158)

**Equivalence (10)**

- `EMG.homog_zero` [Equivalence.lean:19](EffectiveMackeyGleason/Equivalence.lean#L19)
- `EMG.homog_neg` [Equivalence.lean:21](EffectiveMackeyGleason/Equivalence.lean#L21)
- `EMG.ball_growth` [Equivalence.lean:23](EffectiveMackeyGleason/Equivalence.lean#L23)
- `EMG.max_to_quasi` [Equivalence.lean:34](EffectiveMackeyGleason/Equivalence.lean#L34)
- `EMG.restrict_fit` [Equivalence.lean:39](EffectiveMackeyGleason/Equivalence.lean#L39)
- `EMG.qg_of_kzero` [Equivalence.lean:45](EffectiveMackeyGleason/Equivalence.lean#L45)
- `EMG.binary_peeling` [Equivalence.lean:54](EffectiveMackeyGleason/Equivalence.lean#L54)
- `EMG.residual_growth` [Equivalence.lean:79](EffectiveMackeyGleason/Equivalence.lean#L79)
- `EMG.kzero_of_qg` [Equivalence.lean:93](EffectiveMackeyGleason/Equivalence.lean#L93)
- `EMG.qg_iff_kzero` [Equivalence.lean:121](EffectiveMackeyGleason/Equivalence.lean#L121)

**Exception (30)**

- `EMG.Exception.charge_zero` [Exception.lean:25](EffectiveMackeyGleason/Exception.lean#L25)
- `EMG.Exception.charge_one` [Exception.lean:26](EffectiveMackeyGleason/Exception.lean#L26)
- `EMG.Exception.charge_E` [Exception.lean:27](EffectiveMackeyGleason/Exception.lean#L27)
- `EMG.Exception.charge_F` [Exception.lean:28](EffectiveMackeyGleason/Exception.lean#L28)
- `EMG.Exception.complement` [Exception.lean:30](EffectiveMackeyGleason/Exception.lean#L30)
- `EMG.Exception.coordinate_orthogonal` [Exception.lean:35](EffectiveMackeyGleason/Exception.lean#L35)
- `EMG.Exception.proj_F` [Exception.lean:40](EffectiveMackeyGleason/Exception.lean#L40)
- `EMG.Exception.diagonal_entries` [Exception.lean:49](EffectiveMackeyGleason/Exception.lean#L49)
- `EMG.Exception.charge_bound` [Exception.lean:62](EffectiveMackeyGleason/Exception.lean#L62)
- `EMG.Exception.charge_support` [Exception.lean:70](EffectiveMackeyGleason/Exception.lean#L70)
- `EMG.Exception.charge_vanish` [Exception.lean:91](EffectiveMackeyGleason/Exception.lean#L91)
- `EMG.Exception.commuting_add` [Exception.lean:102](EffectiveMackeyGleason/Exception.lean#L102)
- `EMG.Exception.reverse_orthogonal` [Exception.lean:114](EffectiveMackeyGleason/Exception.lean#L114)
- `EMG.Exception.orthogonal_sum` [Exception.lean:120](EffectiveMackeyGleason/Exception.lean#L120)
- `EMG.Exception.exact_add` [Exception.lean:126](EffectiveMackeyGleason/Exception.lean#L126)
- `EMG.Exception.denominator_pos` [Exception.lean:135](EffectiveMackeyGleason/Exception.lean#L135)
- `EMG.Exception.proj_line` [Exception.lean:138](EffectiveMackeyGleason/Exception.lean#L138)
- `EMG.Exception.line_zero` [Exception.lean:153](EffectiveMackeyGleason/Exception.lean#L153)
- `EMG.Exception.proj_E` [Exception.lean:155](EffectiveMackeyGleason/Exception.lean#L155)
- `EMG.Exception.charge_line` [Exception.lean:157](EffectiveMackeyGleason/Exception.lean#L157)
- `EMG.Exception.continuous_line` [Exception.lean:162](EffectiveMackeyGleason/Exception.lean#L162)
- `EMG.Exception.line_limit` [Exception.lean:176](EffectiveMackeyGleason/Exception.lean#L176)
- `EMG.Exception.charge_limit` [Exception.lean:183](EffectiveMackeyGleason/Exception.lean#L183)
- `EMG.Exception.discontinuous` [Exception.lean:189](EffectiveMackeyGleason/Exception.lean#L189)
- `EMG.Exception.finite_relation` [Exception.lean:197](EffectiveMackeyGleason/Exception.lean#L197)
- `EMG.Exception.no_additive_extension` [Exception.lean:206](EffectiveMackeyGleason/Exception.lean#L206)
- `EMG.Exception.no_linear_extension` [Exception.lean:212](EffectiveMackeyGleason/Exception.lean#L212)
- `EMG.Exception.continuous_error_lower_bound` [Exception.lean:219](EffectiveMackeyGleason/Exception.lean#L219)
- `EMG.Exception.dual_error_lower_bound` [Exception.lean:231](EffectiveMackeyGleason/Exception.lean#L231)
- `EMG.Exception.counterexample` [Exception.lean:248](EffectiveMackeyGleason/Exception.lean#L248)

**Exceptional (44)**

- `EMG.Jordan.orthogonal_equation` [Exceptional.lean:12](EffectiveMackeyGleason/Exceptional.lean#L12)
- `EMG.Jordan.central_iff` [Exceptional.lean:30](EffectiveMackeyGleason/Exceptional.lean#L30)
- `EMG.Jordan.reverse_word` [Exceptional.lean:52](EffectiveMackeyGleason/Exceptional.lean#L52)
- `EMG.Jordan.reversible_span` [Exceptional.lean:64](EffectiveMackeyGleason/Exceptional.lean#L64)
- `EMG.Jordan.reversible_closure` [Exceptional.lean:82](EffectiveMackeyGleason/Exceptional.lean#L82)
- `EMG.Jordan.selectCompact` [Exceptional.lean:110](EffectiveMackeyGleason/Exceptional.lean#L110)
- `EMG.Jordan.direction` [Exceptional.lean:135](EffectiveMackeyGleason/Exceptional.lean#L135)
- `EMG.Jordan.rowHalf` [Exceptional.lean:143](EffectiveMackeyGleason/Exceptional.lean#L143)
- `EMG.Jordan.ProjectionRows.half` [Exceptional.lean:162](EffectiveMackeyGleason/Exceptional.lean#L162)
- `EMG.Jordan.ProjectionRows.pivot` [Exceptional.lean:166](EffectiveMackeyGleason/Exceptional.lean#L166)
- `EMG.Jordan.solveEdge` [Exceptional.lean:188](EffectiveMackeyGleason/Exceptional.lean#L188)
- `EMG.Jordan.ProjectionRows.phases` [Exceptional.lean:204](EffectiveMackeyGleason/Exceptional.lean#L204)
- `EMG.Jordan.continuousFrame` [Exceptional.lean:242](EffectiveMackeyGleason/Exceptional.lean#L242)
- `EMG.Jordan.minimalCover` [Exceptional.lean:286](EffectiveMackeyGleason/Exceptional.lean#L286)
- `EMG.Jordan.stoneanProjective` [Exceptional.lean:325](EffectiveMackeyGleason/Exceptional.lean#L325)
- `EMG.Jordan.polar` [Exceptional.lean:391](EffectiveMackeyGleason/Exceptional.lean#L391)
- `EMG.Jordan.Composition.cancel` [Exceptional.lean:432](EffectiveMackeyGleason/Exceptional.lean#L432)
- `EMG.Jordan.Composition.imaginaryUnit` [Exceptional.lean:439](EffectiveMackeyGleason/Exceptional.lean#L439)
- `EMG.Jordan.Composition.complexPair` [Exceptional.lean:454](EffectiveMackeyGleason/Exceptional.lean#L454)
- `EMG.Jordan.projectionRowsOfMatrix` [Exceptional.lean:491](EffectiveMackeyGleason/Exceptional.lean#L491)
- `EMG.Jordan.Composition.real_of_fixed` [Exceptional.lean:539](EffectiveMackeyGleason/Exceptional.lean#L539)
- `EMG.Jordan.matrixFrame` [Exceptional.lean:548](EffectiveMackeyGleason/Exceptional.lean#L548)
- `EMG.Jordan.liftStar` [Exceptional.lean:570](EffectiveMackeyGleason/Exceptional.lean#L570)
- `EMG.Jordan.transport.add` [Exceptional.lean:588](EffectiveMackeyGleason/Exceptional.lean#L588)
- `EMG.Jordan.transport.smul` [Exceptional.lean:594](EffectiveMackeyGleason/Exceptional.lean#L594)
- `EMG.Jordan.transport.mul` [Exceptional.lean:600](EffectiveMackeyGleason/Exceptional.lean#L600)
- `EMG.Jordan.transport.hermitian` [Exceptional.lean:611](EffectiveMackeyGleason/Exceptional.lean#L611)
- `EMG.Jordan.transport.injective` [Exceptional.lean:619](EffectiveMackeyGleason/Exceptional.lean#L619)
- `EMG.Jordan.transport.diagonal` [Exceptional.lean:629](EffectiveMackeyGleason/Exceptional.lean#L629)
- `EMG.Jordan.transport.jordan` [Exceptional.lean:636](EffectiveMackeyGleason/Exceptional.lean#L636)
- `EMG.Jordan.centralClosure` [Exceptional.lean:650](EffectiveMackeyGleason/Exceptional.lean#L650)
- `EMG.Jordan.cornerFlip` [Exceptional.lean:680](EffectiveMackeyGleason/Exceptional.lean#L680)
- `EMG.Jordan.Spin.bounded` [Exceptional.lean:716](EffectiveMackeyGleason/Exceptional.lean#L716)
- `EMG.Jordan.Spin.classify` [Exceptional.lean:720](EffectiveMackeyGleason/Exceptional.lean#L720)
- `EMG.Jordan.Spin.ofUnit` [Exceptional.lean:738](EffectiveMackeyGleason/Exceptional.lean#L738)
- `EMG.Jordan.Spin.exactAdd` [Exceptional.lean:745](EffectiveMackeyGleason/Exceptional.lean#L745)
- `EMG.Jordan.Spin.lowerBound` [Exceptional.lean:769](EffectiveMackeyGleason/Exceptional.lean#L769)
- `EMG.Jordan.Spin.counterexample` [Exceptional.lean:800](EffectiveMackeyGleason/Exceptional.lean#L800)
- `EMG.Jordan.PlaneCoordinates.mask` [Exceptional.lean:830](EffectiveMackeyGleason/Exceptional.lean#L830)
- `EMG.Jordan.PlaneCoordinates.contract` [Exceptional.lean:836](EffectiveMackeyGleason/Exceptional.lean#L836)
- `EMG.Jordan.PlaneCoordinates.recombine` [Exceptional.lean:845](EffectiveMackeyGleason/Exceptional.lean#L845)
- `EMG.Jordan.PlaneCoordinates.split` [Exceptional.lean:852](EffectiveMackeyGleason/Exceptional.lean#L852)
- `EMG.Jordan.PlaneCoordinates.small` [Exceptional.lean:855](EffectiveMackeyGleason/Exceptional.lean#L855)
- `EMG.Jordan.PlaneCoordinates.two` [Exceptional.lean:858](EffectiveMackeyGleason/Exceptional.lean#L858)

**ExchangeMatrix (4)**

- `EMG.Realize.difference` [ExchangeMatrix.lean:9](EffectiveMackeyGleason/ExchangeMatrix.lean#L9)
- `EMG.Realize.supports` [ExchangeMatrix.lean:21](EffectiveMackeyGleason/ExchangeMatrix.lean#L21)
- `EMG.Realize.symmetry_cut` [ExchangeMatrix.lean:31](EffectiveMackeyGleason/ExchangeMatrix.lean#L31)
- `EMG.Realize.matrix_swaps` [ExchangeMatrix.lean:47](EffectiveMackeyGleason/ExchangeMatrix.lean#L47)

**ExchangeSupport (6)**

- `EMG.Realize.one_on_support` [ExchangeSupport.lean:17](EffectiveMackeyGleason/ExchangeSupport.lean#L17)
- `EMG.Realize.link_star` [ExchangeSupport.lean:32](EffectiveMackeyGleason/ExchangeSupport.lean#L32)
- `EMG.Realize.link_range` [ExchangeSupport.lean:55](EffectiveMackeyGleason/ExchangeSupport.lean#L55)
- `EMG.Realize.bridge_star` [ExchangeSupport.lean:82](EffectiveMackeyGleason/ExchangeSupport.lean#L82)
- `EMG.Realize.bridge_range` [ExchangeSupport.lean:86](EffectiveMackeyGleason/ExchangeSupport.lean#L86)
- `EMG.Realize.equivalent` [ExchangeSupport.lean:97](EffectiveMackeyGleason/ExchangeSupport.lean#L97)

**FactorCut (4)**

- `EMG.TracialCut.sides_proj` [FactorCut.lean:27](EffectiveMackeyGleason/FactorCut.lean#L27)
- `EMG.TracialCut.sides_mass` [FactorCut.lean:32](EffectiveMackeyGleason/FactorCut.lean#L32)
- `EMG.TracialCut.two_corners` [FactorCut.lean:42](EffectiveMackeyGleason/FactorCut.lean#L42)
- `EMG.TracialCut.one_step` [FactorCut.lean:61](EffectiveMackeyGleason/FactorCut.lean#L61)

**Fields (29)**

- `EMG.Fields.subtract_data` [Fields.lean:13](EffectiveMackeyGleason/Fields.lean#L13)
- `EMG.Fields.cut_error` [Fields.lean:22](EffectiveMackeyGleason/Fields.lean#L22)
- `EMG.Fields.axis_data` [Fields.lean:52](EffectiveMackeyGleason/Fields.lean#L52)
- `EMG.Fields.correction_axis` [Fields.lean:62](EffectiveMackeyGleason/Fields.lean#L62)
- `EMG.Fields.common_correction` [Fields.lean:71](EffectiveMackeyGleason/Fields.lean#L71)
- `EMG.Fields.compact_candidates` [Fields.lean:101](EffectiveMackeyGleason/Fields.lean#L101)
- `EMG.Fields.candidate_of_fit` [Fields.lean:113](EffectiveMackeyGleason/Fields.lean#L113)
- `EMG.Fields.best_exists` [Fields.lean:124](EffectiveMackeyGleason/Fields.lean#L124)
- `EMG.Fields.unrestricted_slices` [Fields.lean:182](EffectiveMackeyGleason/Fields.lean#L182)
- `EMG.Fields.restricted_slices` [Fields.lean:188](EffectiveMackeyGleason/Fields.lean#L188)
- `EMG.Fields.frame_defect` [Fields.lean:199](EffectiveMackeyGleason/Fields.lean#L199)
- `EMG.Fields.copy_fit` [Fields.lean:210](EffectiveMackeyGleason/Fields.lean#L210)
- `EMG.Fields.leg_estimate` [Fields.lean:233](EffectiveMackeyGleason/Fields.lean#L233)
- `EMG.Fields.two_leg_estimate` [Fields.lean:251](EffectiveMackeyGleason/Fields.lean#L251)
- `EMG.Fields.product_estimate` [Fields.lean:265](EffectiveMackeyGleason/Fields.lean#L265)
- `EMG.Fields.grid_products` [Fields.lean:307](EffectiveMackeyGleason/Fields.lean#L307)
- `EMG.Fields.ray_modulus` [Fields.lean:317](EffectiveMackeyGleason/Fields.lean#L317)
- `EMG.Fields.rank_one_estimate` [Fields.lean:331](EffectiveMackeyGleason/Fields.lean#L331)
- `EMG.Fields.unit_estimate` [Fields.lean:344](EffectiveMackeyGleason/Fields.lean#L344)
- `EMG.Fields.rank_two_estimate` [Fields.lean:354](EffectiveMackeyGleason/Fields.lean#L354)
- `EMG.Fields.field_estimate` [Fields.lean:367](EffectiveMackeyGleason/Fields.lean#L367)
- `EMG.Fields.net_input` [Fields.lean:393](EffectiveMackeyGleason/Fields.lean#L393)
- `EMG.Fields.field_fit` [Fields.lean:397](EffectiveMackeyGleason/Fields.lean#L397)
- `EMG.Fields.charge_sum` [Fields.lean:418](EffectiveMackeyGleason/Fields.lean#L418)
- `EMG.Fields.charge_variation` [Fields.lean:436](EffectiveMackeyGleason/Fields.lean#L436)
- `EMG.Fields.finite_charge_fit` [Fields.lean:458](EffectiveMackeyGleason/Fields.lean#L458)
- `EMG.Fields.extend_charge` [Fields.lean:486](EffectiveMackeyGleason/Fields.lean#L486)
- `EMG.Fields.boolean_fit` [Fields.lean:510](EffectiveMackeyGleason/Fields.lean#L510)
- `EMG.Fields.net_input_of_charge` [Fields.lean:528](EffectiveMackeyGleason/Fields.lean#L528)

**FinalBands (7)**

- `EMG.Final.spectral` [FinalBands.lean:38](EffectiveMackeyGleason/FinalBands.lean#L38)
- `EMG.Final.global_fit` [FinalBands.lean:55](EffectiveMackeyGleason/FinalBands.lean#L55)
- `EMG.Final.theorem_of_bands` [FinalBands.lean:81](EffectiveMackeyGleason/FinalBands.lean#L81)
- `EMG.Final.complex_unrestricted` [FinalBands.lean:90](EffectiveMackeyGleason/FinalBands.lean#L90)
- `EMG.Final.complex_local_borel` [FinalBands.lean:97](EffectiveMackeyGleason/FinalBands.lean#L97)
- `EMG.Final.real_unrestricted` [FinalBands.lean:104](EffectiveMackeyGleason/FinalBands.lean#L104)
- `EMG.Final.real_local_borel` [FinalBands.lean:111](EffectiveMackeyGleason/FinalBands.lean#L111)

**FinalCosts (8)**

- `EMG.Final.local_costs` [FinalCosts.lean:57](EffectiveMackeyGleason/FinalCosts.lean#L57)
- `EMG.Final.row_costs` [FinalCosts.lean:64](EffectiveMackeyGleason/FinalCosts.lean#L64)
- `EMG.Final.low_costs` [FinalCosts.lean:69](EffectiveMackeyGleason/FinalCosts.lean#L69)
- `EMG.Final.contractions` [FinalCosts.lean:74](EffectiveMackeyGleason/FinalCosts.lean#L74)
- `EMG.Final.ceiling` [FinalCosts.lean:78](EffectiveMackeyGleason/FinalCosts.lean#L78)
- `EMG.Final.large_cost` [FinalCosts.lean:81](EffectiveMackeyGleason/FinalCosts.lean#L81)
- `EMG.Final.combined` [FinalCosts.lean:90](EffectiveMackeyGleason/FinalCosts.lean#L90)
- `EMG.Final.jordan_costs` [FinalCosts.lean:97](EffectiveMackeyGleason/FinalCosts.lean#L97)

**FinalJordan (3)**

- `EMG.Final.jordan` [FinalJordan.lean:36](EffectiveMackeyGleason/FinalJordan.lean#L36)
- `EMG.Final.jordan_unrestricted` [FinalJordan.lean:60](EffectiveMackeyGleason/FinalJordan.lean#L60)
- `EMG.Final.jordan_local_borel` [FinalJordan.lean:65](EffectiveMackeyGleason/FinalJordan.lean#L65)

**FineCells (1)**

- `EffectiveMackeyGleason.FineGrid.checked_rows` [FineCells.lean:8](EffectiveMackeyGleason/FineCells.lean#L8)

**FineCellsA (31)**

- `EffectiveMackeyGleason.FineGrid.rows0to16` [FineCellsA.lean:7](EffectiveMackeyGleason/FineCellsA.lean#L7)
- `EffectiveMackeyGleason.FineGrid.rows16to32` [FineCellsA.lean:25](EffectiveMackeyGleason/FineCellsA.lean#L25)
- `EffectiveMackeyGleason.FineGrid.rows0to32` [FineCellsA.lean:43](EffectiveMackeyGleason/FineCellsA.lean#L43)
- `EffectiveMackeyGleason.FineGrid.rows32to48` [FineCellsA.lean:46](EffectiveMackeyGleason/FineCellsA.lean#L46)
- `EffectiveMackeyGleason.FineGrid.rows48to64` [FineCellsA.lean:64](EffectiveMackeyGleason/FineCellsA.lean#L64)
- `EffectiveMackeyGleason.FineGrid.rows32to64` [FineCellsA.lean:82](EffectiveMackeyGleason/FineCellsA.lean#L82)
- `EffectiveMackeyGleason.FineGrid.rows0to64` [FineCellsA.lean:85](EffectiveMackeyGleason/FineCellsA.lean#L85)
- `EffectiveMackeyGleason.FineGrid.rows64to80` [FineCellsA.lean:88](EffectiveMackeyGleason/FineCellsA.lean#L88)
- `EffectiveMackeyGleason.FineGrid.rows80to96` [FineCellsA.lean:106](EffectiveMackeyGleason/FineCellsA.lean#L106)
- `EffectiveMackeyGleason.FineGrid.rows64to96` [FineCellsA.lean:124](EffectiveMackeyGleason/FineCellsA.lean#L124)
- `EffectiveMackeyGleason.FineGrid.rows96to112` [FineCellsA.lean:127](EffectiveMackeyGleason/FineCellsA.lean#L127)
- `EffectiveMackeyGleason.FineGrid.rows112to128` [FineCellsA.lean:145](EffectiveMackeyGleason/FineCellsA.lean#L145)
- `EffectiveMackeyGleason.FineGrid.rows96to128` [FineCellsA.lean:163](EffectiveMackeyGleason/FineCellsA.lean#L163)
- `EffectiveMackeyGleason.FineGrid.rows64to128` [FineCellsA.lean:166](EffectiveMackeyGleason/FineCellsA.lean#L166)
- `EffectiveMackeyGleason.FineGrid.rows0to128` [FineCellsA.lean:169](EffectiveMackeyGleason/FineCellsA.lean#L169)
- `EffectiveMackeyGleason.FineGrid.rows128to144` [FineCellsA.lean:172](EffectiveMackeyGleason/FineCellsA.lean#L172)
- `EffectiveMackeyGleason.FineGrid.rows144to160` [FineCellsA.lean:190](EffectiveMackeyGleason/FineCellsA.lean#L190)
- `EffectiveMackeyGleason.FineGrid.rows128to160` [FineCellsA.lean:208](EffectiveMackeyGleason/FineCellsA.lean#L208)
- `EffectiveMackeyGleason.FineGrid.rows160to176` [FineCellsA.lean:211](EffectiveMackeyGleason/FineCellsA.lean#L211)
- `EffectiveMackeyGleason.FineGrid.rows176to192` [FineCellsA.lean:229](EffectiveMackeyGleason/FineCellsA.lean#L229)
- `EffectiveMackeyGleason.FineGrid.rows160to192` [FineCellsA.lean:247](EffectiveMackeyGleason/FineCellsA.lean#L247)
- `EffectiveMackeyGleason.FineGrid.rows128to192` [FineCellsA.lean:250](EffectiveMackeyGleason/FineCellsA.lean#L250)
- `EffectiveMackeyGleason.FineGrid.rows192to208` [FineCellsA.lean:253](EffectiveMackeyGleason/FineCellsA.lean#L253)
- `EffectiveMackeyGleason.FineGrid.rows208to224` [FineCellsA.lean:271](EffectiveMackeyGleason/FineCellsA.lean#L271)
- `EffectiveMackeyGleason.FineGrid.rows192to224` [FineCellsA.lean:289](EffectiveMackeyGleason/FineCellsA.lean#L289)
- `EffectiveMackeyGleason.FineGrid.rows224to240` [FineCellsA.lean:292](EffectiveMackeyGleason/FineCellsA.lean#L292)
- `EffectiveMackeyGleason.FineGrid.rows240to256` [FineCellsA.lean:310](EffectiveMackeyGleason/FineCellsA.lean#L310)
- `EffectiveMackeyGleason.FineGrid.rows224to256` [FineCellsA.lean:328](EffectiveMackeyGleason/FineCellsA.lean#L328)
- `EffectiveMackeyGleason.FineGrid.rows192to256` [FineCellsA.lean:331](EffectiveMackeyGleason/FineCellsA.lean#L331)
- `EffectiveMackeyGleason.FineGrid.rows128to256` [FineCellsA.lean:334](EffectiveMackeyGleason/FineCellsA.lean#L334)
- `EffectiveMackeyGleason.FineGrid.rows0to256` [FineCellsA.lean:337](EffectiveMackeyGleason/FineCellsA.lean#L337)

**FineCellsB (31)**

- `EffectiveMackeyGleason.FineGrid.rows256to272` [FineCellsB.lean:7](EffectiveMackeyGleason/FineCellsB.lean#L7)
- `EffectiveMackeyGleason.FineGrid.rows272to288` [FineCellsB.lean:25](EffectiveMackeyGleason/FineCellsB.lean#L25)
- `EffectiveMackeyGleason.FineGrid.rows256to288` [FineCellsB.lean:43](EffectiveMackeyGleason/FineCellsB.lean#L43)
- `EffectiveMackeyGleason.FineGrid.rows288to304` [FineCellsB.lean:46](EffectiveMackeyGleason/FineCellsB.lean#L46)
- `EffectiveMackeyGleason.FineGrid.rows304to320` [FineCellsB.lean:64](EffectiveMackeyGleason/FineCellsB.lean#L64)
- `EffectiveMackeyGleason.FineGrid.rows288to320` [FineCellsB.lean:82](EffectiveMackeyGleason/FineCellsB.lean#L82)
- `EffectiveMackeyGleason.FineGrid.rows256to320` [FineCellsB.lean:85](EffectiveMackeyGleason/FineCellsB.lean#L85)
- `EffectiveMackeyGleason.FineGrid.rows320to336` [FineCellsB.lean:88](EffectiveMackeyGleason/FineCellsB.lean#L88)
- `EffectiveMackeyGleason.FineGrid.rows336to352` [FineCellsB.lean:106](EffectiveMackeyGleason/FineCellsB.lean#L106)
- `EffectiveMackeyGleason.FineGrid.rows320to352` [FineCellsB.lean:124](EffectiveMackeyGleason/FineCellsB.lean#L124)
- `EffectiveMackeyGleason.FineGrid.rows352to368` [FineCellsB.lean:127](EffectiveMackeyGleason/FineCellsB.lean#L127)
- `EffectiveMackeyGleason.FineGrid.rows368to384` [FineCellsB.lean:145](EffectiveMackeyGleason/FineCellsB.lean#L145)
- `EffectiveMackeyGleason.FineGrid.rows352to384` [FineCellsB.lean:163](EffectiveMackeyGleason/FineCellsB.lean#L163)
- `EffectiveMackeyGleason.FineGrid.rows320to384` [FineCellsB.lean:166](EffectiveMackeyGleason/FineCellsB.lean#L166)
- `EffectiveMackeyGleason.FineGrid.rows256to384` [FineCellsB.lean:169](EffectiveMackeyGleason/FineCellsB.lean#L169)
- `EffectiveMackeyGleason.FineGrid.rows384to400` [FineCellsB.lean:172](EffectiveMackeyGleason/FineCellsB.lean#L172)
- `EffectiveMackeyGleason.FineGrid.rows400to416` [FineCellsB.lean:190](EffectiveMackeyGleason/FineCellsB.lean#L190)
- `EffectiveMackeyGleason.FineGrid.rows384to416` [FineCellsB.lean:208](EffectiveMackeyGleason/FineCellsB.lean#L208)
- `EffectiveMackeyGleason.FineGrid.rows416to432` [FineCellsB.lean:211](EffectiveMackeyGleason/FineCellsB.lean#L211)
- `EffectiveMackeyGleason.FineGrid.rows432to448` [FineCellsB.lean:229](EffectiveMackeyGleason/FineCellsB.lean#L229)
- `EffectiveMackeyGleason.FineGrid.rows416to448` [FineCellsB.lean:247](EffectiveMackeyGleason/FineCellsB.lean#L247)
- `EffectiveMackeyGleason.FineGrid.rows384to448` [FineCellsB.lean:250](EffectiveMackeyGleason/FineCellsB.lean#L250)
- `EffectiveMackeyGleason.FineGrid.rows448to464` [FineCellsB.lean:253](EffectiveMackeyGleason/FineCellsB.lean#L253)
- `EffectiveMackeyGleason.FineGrid.rows464to480` [FineCellsB.lean:271](EffectiveMackeyGleason/FineCellsB.lean#L271)
- `EffectiveMackeyGleason.FineGrid.rows448to480` [FineCellsB.lean:289](EffectiveMackeyGleason/FineCellsB.lean#L289)
- `EffectiveMackeyGleason.FineGrid.rows480to496` [FineCellsB.lean:292](EffectiveMackeyGleason/FineCellsB.lean#L292)
- `EffectiveMackeyGleason.FineGrid.rows496to512` [FineCellsB.lean:310](EffectiveMackeyGleason/FineCellsB.lean#L310)
- `EffectiveMackeyGleason.FineGrid.rows480to512` [FineCellsB.lean:328](EffectiveMackeyGleason/FineCellsB.lean#L328)
- `EffectiveMackeyGleason.FineGrid.rows448to512` [FineCellsB.lean:331](EffectiveMackeyGleason/FineCellsB.lean#L331)
- `EffectiveMackeyGleason.FineGrid.rows384to512` [FineCellsB.lean:334](EffectiveMackeyGleason/FineCellsB.lean#L334)
- `EffectiveMackeyGleason.FineGrid.rows256to512` [FineCellsB.lean:337](EffectiveMackeyGleason/FineCellsB.lean#L337)

**FineCellsBase (2)**

- `EffectiveMackeyGleason.FineGrid.single` [FineCellsBase.lean:61](EffectiveMackeyGleason/FineCellsBase.lean#L61)
- `EffectiveMackeyGleason.FineGrid.join` [FineCellsBase.lean:65](EffectiveMackeyGleason/FineCellsBase.lean#L65)

**FineCellsC (31)**

- `EffectiveMackeyGleason.FineGrid.rows512to528` [FineCellsC.lean:7](EffectiveMackeyGleason/FineCellsC.lean#L7)
- `EffectiveMackeyGleason.FineGrid.rows528to544` [FineCellsC.lean:25](EffectiveMackeyGleason/FineCellsC.lean#L25)
- `EffectiveMackeyGleason.FineGrid.rows512to544` [FineCellsC.lean:43](EffectiveMackeyGleason/FineCellsC.lean#L43)
- `EffectiveMackeyGleason.FineGrid.rows544to560` [FineCellsC.lean:46](EffectiveMackeyGleason/FineCellsC.lean#L46)
- `EffectiveMackeyGleason.FineGrid.rows560to576` [FineCellsC.lean:64](EffectiveMackeyGleason/FineCellsC.lean#L64)
- `EffectiveMackeyGleason.FineGrid.rows544to576` [FineCellsC.lean:82](EffectiveMackeyGleason/FineCellsC.lean#L82)
- `EffectiveMackeyGleason.FineGrid.rows512to576` [FineCellsC.lean:85](EffectiveMackeyGleason/FineCellsC.lean#L85)
- `EffectiveMackeyGleason.FineGrid.rows576to592` [FineCellsC.lean:88](EffectiveMackeyGleason/FineCellsC.lean#L88)
- `EffectiveMackeyGleason.FineGrid.rows592to608` [FineCellsC.lean:106](EffectiveMackeyGleason/FineCellsC.lean#L106)
- `EffectiveMackeyGleason.FineGrid.rows576to608` [FineCellsC.lean:124](EffectiveMackeyGleason/FineCellsC.lean#L124)
- `EffectiveMackeyGleason.FineGrid.rows608to624` [FineCellsC.lean:127](EffectiveMackeyGleason/FineCellsC.lean#L127)
- `EffectiveMackeyGleason.FineGrid.rows624to640` [FineCellsC.lean:145](EffectiveMackeyGleason/FineCellsC.lean#L145)
- `EffectiveMackeyGleason.FineGrid.rows608to640` [FineCellsC.lean:163](EffectiveMackeyGleason/FineCellsC.lean#L163)
- `EffectiveMackeyGleason.FineGrid.rows576to640` [FineCellsC.lean:166](EffectiveMackeyGleason/FineCellsC.lean#L166)
- `EffectiveMackeyGleason.FineGrid.rows512to640` [FineCellsC.lean:169](EffectiveMackeyGleason/FineCellsC.lean#L169)
- `EffectiveMackeyGleason.FineGrid.rows640to656` [FineCellsC.lean:172](EffectiveMackeyGleason/FineCellsC.lean#L172)
- `EffectiveMackeyGleason.FineGrid.rows656to672` [FineCellsC.lean:190](EffectiveMackeyGleason/FineCellsC.lean#L190)
- `EffectiveMackeyGleason.FineGrid.rows640to672` [FineCellsC.lean:208](EffectiveMackeyGleason/FineCellsC.lean#L208)
- `EffectiveMackeyGleason.FineGrid.rows672to688` [FineCellsC.lean:211](EffectiveMackeyGleason/FineCellsC.lean#L211)
- `EffectiveMackeyGleason.FineGrid.rows688to704` [FineCellsC.lean:229](EffectiveMackeyGleason/FineCellsC.lean#L229)
- `EffectiveMackeyGleason.FineGrid.rows672to704` [FineCellsC.lean:247](EffectiveMackeyGleason/FineCellsC.lean#L247)
- `EffectiveMackeyGleason.FineGrid.rows640to704` [FineCellsC.lean:250](EffectiveMackeyGleason/FineCellsC.lean#L250)
- `EffectiveMackeyGleason.FineGrid.rows704to720` [FineCellsC.lean:253](EffectiveMackeyGleason/FineCellsC.lean#L253)
- `EffectiveMackeyGleason.FineGrid.rows720to736` [FineCellsC.lean:271](EffectiveMackeyGleason/FineCellsC.lean#L271)
- `EffectiveMackeyGleason.FineGrid.rows704to736` [FineCellsC.lean:289](EffectiveMackeyGleason/FineCellsC.lean#L289)
- `EffectiveMackeyGleason.FineGrid.rows736to752` [FineCellsC.lean:292](EffectiveMackeyGleason/FineCellsC.lean#L292)
- `EffectiveMackeyGleason.FineGrid.rows752to768` [FineCellsC.lean:310](EffectiveMackeyGleason/FineCellsC.lean#L310)
- `EffectiveMackeyGleason.FineGrid.rows736to768` [FineCellsC.lean:328](EffectiveMackeyGleason/FineCellsC.lean#L328)
- `EffectiveMackeyGleason.FineGrid.rows704to768` [FineCellsC.lean:331](EffectiveMackeyGleason/FineCellsC.lean#L331)
- `EffectiveMackeyGleason.FineGrid.rows640to768` [FineCellsC.lean:334](EffectiveMackeyGleason/FineCellsC.lean#L334)
- `EffectiveMackeyGleason.FineGrid.rows512to768` [FineCellsC.lean:337](EffectiveMackeyGleason/FineCellsC.lean#L337)

**FineCellsD (31)**

- `EffectiveMackeyGleason.FineGrid.rows768to784` [FineCellsD.lean:7](EffectiveMackeyGleason/FineCellsD.lean#L7)
- `EffectiveMackeyGleason.FineGrid.rows784to800` [FineCellsD.lean:25](EffectiveMackeyGleason/FineCellsD.lean#L25)
- `EffectiveMackeyGleason.FineGrid.rows768to800` [FineCellsD.lean:43](EffectiveMackeyGleason/FineCellsD.lean#L43)
- `EffectiveMackeyGleason.FineGrid.rows800to816` [FineCellsD.lean:46](EffectiveMackeyGleason/FineCellsD.lean#L46)
- `EffectiveMackeyGleason.FineGrid.rows816to832` [FineCellsD.lean:64](EffectiveMackeyGleason/FineCellsD.lean#L64)
- `EffectiveMackeyGleason.FineGrid.rows800to832` [FineCellsD.lean:82](EffectiveMackeyGleason/FineCellsD.lean#L82)
- `EffectiveMackeyGleason.FineGrid.rows768to832` [FineCellsD.lean:85](EffectiveMackeyGleason/FineCellsD.lean#L85)
- `EffectiveMackeyGleason.FineGrid.rows832to848` [FineCellsD.lean:88](EffectiveMackeyGleason/FineCellsD.lean#L88)
- `EffectiveMackeyGleason.FineGrid.rows848to864` [FineCellsD.lean:106](EffectiveMackeyGleason/FineCellsD.lean#L106)
- `EffectiveMackeyGleason.FineGrid.rows832to864` [FineCellsD.lean:124](EffectiveMackeyGleason/FineCellsD.lean#L124)
- `EffectiveMackeyGleason.FineGrid.rows864to880` [FineCellsD.lean:127](EffectiveMackeyGleason/FineCellsD.lean#L127)
- `EffectiveMackeyGleason.FineGrid.rows880to896` [FineCellsD.lean:145](EffectiveMackeyGleason/FineCellsD.lean#L145)
- `EffectiveMackeyGleason.FineGrid.rows864to896` [FineCellsD.lean:163](EffectiveMackeyGleason/FineCellsD.lean#L163)
- `EffectiveMackeyGleason.FineGrid.rows832to896` [FineCellsD.lean:166](EffectiveMackeyGleason/FineCellsD.lean#L166)
- `EffectiveMackeyGleason.FineGrid.rows768to896` [FineCellsD.lean:169](EffectiveMackeyGleason/FineCellsD.lean#L169)
- `EffectiveMackeyGleason.FineGrid.rows896to912` [FineCellsD.lean:172](EffectiveMackeyGleason/FineCellsD.lean#L172)
- `EffectiveMackeyGleason.FineGrid.rows912to928` [FineCellsD.lean:190](EffectiveMackeyGleason/FineCellsD.lean#L190)
- `EffectiveMackeyGleason.FineGrid.rows896to928` [FineCellsD.lean:208](EffectiveMackeyGleason/FineCellsD.lean#L208)
- `EffectiveMackeyGleason.FineGrid.rows928to944` [FineCellsD.lean:211](EffectiveMackeyGleason/FineCellsD.lean#L211)
- `EffectiveMackeyGleason.FineGrid.rows944to960` [FineCellsD.lean:229](EffectiveMackeyGleason/FineCellsD.lean#L229)
- `EffectiveMackeyGleason.FineGrid.rows928to960` [FineCellsD.lean:247](EffectiveMackeyGleason/FineCellsD.lean#L247)
- `EffectiveMackeyGleason.FineGrid.rows896to960` [FineCellsD.lean:250](EffectiveMackeyGleason/FineCellsD.lean#L250)
- `EffectiveMackeyGleason.FineGrid.rows960to976` [FineCellsD.lean:253](EffectiveMackeyGleason/FineCellsD.lean#L253)
- `EffectiveMackeyGleason.FineGrid.rows976to992` [FineCellsD.lean:271](EffectiveMackeyGleason/FineCellsD.lean#L271)
- `EffectiveMackeyGleason.FineGrid.rows960to992` [FineCellsD.lean:289](EffectiveMackeyGleason/FineCellsD.lean#L289)
- `EffectiveMackeyGleason.FineGrid.rows992to1008` [FineCellsD.lean:292](EffectiveMackeyGleason/FineCellsD.lean#L292)
- `EffectiveMackeyGleason.FineGrid.rows1008to1024` [FineCellsD.lean:310](EffectiveMackeyGleason/FineCellsD.lean#L310)
- `EffectiveMackeyGleason.FineGrid.rows992to1024` [FineCellsD.lean:328](EffectiveMackeyGleason/FineCellsD.lean#L328)
- `EffectiveMackeyGleason.FineGrid.rows960to1024` [FineCellsD.lean:331](EffectiveMackeyGleason/FineCellsD.lean#L331)
- `EffectiveMackeyGleason.FineGrid.rows896to1024` [FineCellsD.lean:334](EffectiveMackeyGleason/FineCellsD.lean#L334)
- `EffectiveMackeyGleason.FineGrid.rows768to1024` [FineCellsD.lean:337](EffectiveMackeyGleason/FineCellsD.lean#L337)

**FineGrid (23)**

- `EffectiveMackeyGleason.FineGrid.Y_formula` [FineGrid.lean:31](EffectiveMackeyGleason/FineGrid.lean#L31)
- `EffectiveMackeyGleason.FineGrid.Y_zero` [FineGrid.lean:38](EffectiveMackeyGleason/FineGrid.lean#L38)
- `EffectiveMackeyGleason.FineGrid.max_scale` [FineGrid.lean:48](EffectiveMackeyGleason/FineGrid.lean#L48)
- `EffectiveMackeyGleason.FineGrid.T_formula` [FineGrid.lean:56](EffectiveMackeyGleason/FineGrid.lean#L56)
- `EffectiveMackeyGleason.FineGrid.block_all` [FineGrid.lean:79](EffectiveMackeyGleason/FineGrid.lean#L79)
- `EffectiveMackeyGleason.FineGrid.read_height` [FineGrid.lean:83](EffectiveMackeyGleason/FineGrid.lean#L83)
- `EffectiveMackeyGleason.FineGrid.total_sum` [FineGrid.lean:90](EffectiveMackeyGleason/FineGrid.lean#L90)
- `EffectiveMackeyGleason.FineGrid.t_pos` [FineGrid.lean:95](EffectiveMackeyGleason/FineGrid.lean#L95)
- `EffectiveMackeyGleason.FineGrid.T_pos` [FineGrid.lean:98](EffectiveMackeyGleason/FineGrid.lean#L98)
- `EffectiveMackeyGleason.FineGrid.P_pos` [FineGrid.lean:101](EffectiveMackeyGleason/FineGrid.lean#L101)
- `EffectiveMackeyGleason.FineGrid.T_eq` [FineGrid.lean:106](EffectiveMackeyGleason/FineGrid.lean#L106)
- `EffectiveMackeyGleason.FineGrid.Y_eq` [FineGrid.lean:112](EffectiveMackeyGleason/FineGrid.lean#L112)
- `EffectiveMackeyGleason.FineGrid.J_eq` [FineGrid.lean:119](EffectiveMackeyGleason/FineGrid.lean#L119)
- `EffectiveMackeyGleason.FineGrid.J_sum` [FineGrid.lean:127](EffectiveMackeyGleason/FineGrid.lean#L127)
- `EffectiveMackeyGleason.FineGrid.cleared` [FineGrid.lean:133](EffectiveMackeyGleason/FineGrid.lean#L133)
- `EffectiveMackeyGleason.FineGrid.combine` [FineGrid.lean:142](EffectiveMackeyGleason/FineGrid.lean#L142)
- `EffectiveMackeyGleason.FineGrid.cost_eq` [FineGrid.lean:152](EffectiveMackeyGleason/FineGrid.lean#L152)
- `EffectiveMackeyGleason.FineGrid.grid_gap` [FineGrid.lean:162](EffectiveMackeyGleason/FineGrid.lean#L162)
- `EffectiveMackeyGleason.FineGrid.peak_lower` [FineGrid.lean:175](EffectiveMackeyGleason/FineGrid.lean#L175)
- `EffectiveMackeyGleason.FineGrid.off_peak` [FineGrid.lean:195](EffectiveMackeyGleason/FineGrid.lean#L195)
- `EffectiveMackeyGleason.FineGrid.unique_peak` [FineGrid.lean:201](EffectiveMackeyGleason/FineGrid.lean#L201)
- `EffectiveMackeyGleason.FineGrid.grid_bound_strict` [FineGrid.lean:205](EffectiveMackeyGleason/FineGrid.lean#L205)
- `EffectiveMackeyGleason.FineGrid.grid_bound` [FineGrid.lean:213](EffectiveMackeyGleason/FineGrid.lean#L213)

**FineLink (15)**

- `EffectiveMackeyGleason.FineMirror.cast_cost` [FineLink.lean:11](EffectiveMackeyGleason/FineLink.lean#L11)
- `EffectiveMackeyGleason.FineMirror.slope_le` [FineLink.lean:21](EffectiveMackeyGleason/FineLink.lean#L21)
- `EffectiveMackeyGleason.FineMirror.root_bound` [FineLink.lean:28](EffectiveMackeyGleason/FineLink.lean#L28)
- `EffectiveMackeyGleason.FineMirror.upper_le_Y` [FineLink.lean:37](EffectiveMackeyGleason/FineLink.lean#L37)
- `EffectiveMackeyGleason.FineMirror.grid_cell` [FineLink.lean:57](EffectiveMackeyGleason/FineLink.lean#L57)
- `EffectiveMackeyGleason.FineMirror.grid_verified` [FineLink.lean:68](EffectiveMackeyGleason/FineLink.lean#L68)
- `EffectiveMackeyGleason.FineMirror.maximum_spec` [FineLink.lean:74](EffectiveMackeyGleason/FineLink.lean#L74)
- `EffectiveMackeyGleason.FineMirror.maximum_mono` [FineLink.lean:87](EffectiveMackeyGleason/FineLink.lean#L87)
- `EffectiveMackeyGleason.FineMirror.maximum_integral_cell` [FineLink.lean:95](EffectiveMackeyGleason/FineLink.lean#L95)
- `EffectiveMackeyGleason.FineMirror.maximum_integral_verified` [FineLink.lean:124](EffectiveMackeyGleason/FineLink.lean#L124)
- `EffectiveMackeyGleason.FineMirror.spectral_contraction_verified` [FineLink.lean:131](EffectiveMackeyGleason/FineLink.lean#L131)
- `EffectiveMackeyGleason.FineMirror.sampled_contraction_verified` [FineLink.lean:141](EffectiveMackeyGleason/FineLink.lean#L141)
- `EffectiveMackeyGleason.FineMirror.spectral_contraction_exact` [FineLink.lean:154](EffectiveMackeyGleason/FineLink.lean#L154)
- `EffectiveMackeyGleason.FineMirror.sampled_contraction_exact` [FineLink.lean:173](EffectiveMackeyGleason/FineLink.lean#L173)
- `EffectiveMackeyGleason.FineMirror.common_cut_verified` [FineLink.lean:186](EffectiveMackeyGleason/FineLink.lean#L186)

**FineMatrix (17)**

- `EffectiveMackeyGleason.FineMatrix.mass_pos` [FineMatrix.lean:25](EffectiveMackeyGleason/FineMatrix.lean#L25)
- `EffectiveMackeyGleason.FineMatrix.mass_sum` [FineMatrix.lean:28](EffectiveMackeyGleason/FineMatrix.lean#L28)
- `EffectiveMackeyGleason.FineMatrix.pinch_add` [FineMatrix.lean:35](EffectiveMackeyGleason/FineMatrix.lean#L35)
- `EffectiveMackeyGleason.FineMatrix.pinch_star` [FineMatrix.lean:39](EffectiveMackeyGleason/FineMatrix.lean#L39)
- `EffectiveMackeyGleason.FineMatrix.average` [FineMatrix.lean:53](EffectiveMackeyGleason/FineMatrix.lean#L53)
- `EffectiveMackeyGleason.FineMatrix.law` [FineMatrix.lean:59](EffectiveMackeyGleason/FineMatrix.lean#L59)
- `EffectiveMackeyGleason.FineMatrix.expected_sample` [FineMatrix.lean:66](EffectiveMackeyGleason/FineMatrix.lean#L66)
- `EffectiveMackeyGleason.FineMatrix.expected_potential` [FineMatrix.lean:75](EffectiveMackeyGleason/FineMatrix.lean#L75)
- `EffectiveMackeyGleason.FineMatrix.select_trial` [FineMatrix.lean:83](EffectiveMackeyGleason/FineMatrix.lean#L83)
- `EffectiveMackeyGleason.FineMatrix.common_sample` [FineMatrix.lean:99](EffectiveMackeyGleason/FineMatrix.lean#L99)
- `EffectiveMackeyGleason.FineMatrix.common_potential` [FineMatrix.lean:113](EffectiveMackeyGleason/FineMatrix.lean#L113)
- `EffectiveMackeyGleason.FineMatrix.cut_star` [FineMatrix.lean:127](EffectiveMackeyGleason/FineMatrix.lean#L127)
- `EffectiveMackeyGleason.FineMatrix.cut_idempotent` [FineMatrix.lean:130](EffectiveMackeyGleason/FineMatrix.lean#L130)
- `EffectiveMackeyGleason.FineMatrix.diagonal_star` [FineMatrix.lean:137](EffectiveMackeyGleason/FineMatrix.lean#L137)
- `EffectiveMackeyGleason.FineMatrix.diagonal_cut` [FineMatrix.lean:141](EffectiveMackeyGleason/FineMatrix.lean#L141)
- `EffectiveMackeyGleason.FineMatrix.profile_cut` [FineMatrix.lean:154](EffectiveMackeyGleason/FineMatrix.lean#L154)
- `EffectiveMackeyGleason.FineMatrix.common_cut` [FineMatrix.lean:161](EffectiveMackeyGleason/FineMatrix.lean#L161)

**FineMirror (9)**

- `EffectiveMackeyGleason.FineMirror.envelope_continuous` [FineMirror.lean:28](EffectiveMackeyGleason/FineMirror.lean#L28)
- `EffectiveMackeyGleason.FineMirror.envelope_integral` [FineMirror.lean:33](EffectiveMackeyGleason/FineMirror.lean#L33)
- `EffectiveMackeyGleason.FineMirror.mesh_index` [FineMirror.lean:48](EffectiveMackeyGleason/FineMirror.lean#L48)
- `EffectiveMackeyGleason.FineMirror.F_le_upper` [FineMirror.lean:58](EffectiveMackeyGleason/FineMirror.lean#L58)
- `EffectiveMackeyGleason.FineMirror.envelope_bound` [FineMirror.lean:69](EffectiveMackeyGleason/FineMirror.lean#L69)
- `EffectiveMackeyGleason.FineMirror.grid_envelope` [FineMirror.lean:97](EffectiveMackeyGleason/FineMirror.lean#L97)
- `EffectiveMackeyGleason.FineMirror.supporting_line` [FineMirror.lean:115](EffectiveMackeyGleason/FineMirror.lean#L115)
- `EffectiveMackeyGleason.FineMirror.spectral_contraction` [FineMirror.lean:162](EffectiveMackeyGleason/FineMirror.lean#L162)
- `EffectiveMackeyGleason.FineMirror.sampled_contraction` [FineMirror.lean:185](EffectiveMackeyGleason/FineMirror.lean#L185)

**FiniteCut (3)**

- `EMG.FiniteCut.aggregate` [FiniteCut.lean:12](EffectiveMackeyGleason/FiniteCut.lean#L12)
- `EMG.FiniteCut.same_basis` [FiniteCut.lean:34](EffectiveMackeyGleason/FiniteCut.lean#L34)
- `EMG.FiniteCut.select` [FiniteCut.lean:54](EffectiveMackeyGleason/FiniteCut.lean#L54)

**FinitePlane (0)**


**FiveAxes (11)**

- `EMG.FiveAxes.fixed_mean` [FiveAxes.lean:17](EffectiveMackeyGleason/FiveAxes.lean#L17)
- `EMG.FiveAxes.pair` [FiveAxes.lean:29](EffectiveMackeyGleason/FiveAxes.lean#L29)
- `EMG.FiveAxes.mix` [FiveAxes.lean:54](EffectiveMackeyGleason/FiveAxes.lean#L54)
- `EMG.FiveAxes.change_axes` [FiveAxes.lean:64](EffectiveMackeyGleason/FiveAxes.lean#L64)
- `EMG.FiveAxes.split_axes` [FiveAxes.lean:76](EffectiveMackeyGleason/FiveAxes.lean#L76)
- `EMG.FiveAxes.complement` [FiveAxes.lean:87](EffectiveMackeyGleason/FiveAxes.lean#L87)
- `EMG.FiveAxes.frame` [FiveAxes.lean:102](EffectiveMackeyGleason/FiveAxes.lean#L102)
- `EMG.FiveAxes.low` [FiveAxes.lean:119](EffectiveMackeyGleason/FiveAxes.lean#L119)
- `EMG.FiveAxes.high` [FiveAxes.lean:127](EffectiveMackeyGleason/FiveAxes.lean#L127)
- `EMG.FiveAxes.digit` [FiveAxes.lean:138](EffectiveMackeyGleason/FiveAxes.lean#L138)
- `EMG.FiveAxes.restore` [FiveAxes.lean:153](EffectiveMackeyGleason/FiveAxes.lean#L153)

**FiveAxesEven (7)**

- `EMG.FiveAxes.orbit_bound` [FiveAxesEven.lean:8](EffectiveMackeyGleason/FiveAxesEven.lean#L8)
- `EMG.FiveAxes.start` [FiveAxesEven.lean:36](EffectiveMackeyGleason/FiveAxesEven.lean#L36)
- `EMG.FiveAxes.score_bound` [FiveAxesEven.lean:44](EffectiveMackeyGleason/FiveAxesEven.lean#L44)
- `EMG.FiveAxes.score_step` [FiveAxesEven.lean:53](EffectiveMackeyGleason/FiveAxesEven.lean#L53)
- `EMG.FiveAxes.telescope` [FiveAxesEven.lean:67](EffectiveMackeyGleason/FiveAxesEven.lean#L67)
- `EMG.FiveAxes.reflection` [FiveAxesEven.lean:89](EffectiveMackeyGleason/FiveAxesEven.lean#L89)
- `EMG.FiveAxes.even` [FiveAxesEven.lean:118](EffectiveMackeyGleason/FiveAxesEven.lean#L118)

**FiveAxesGrid (4)**

- `EMG.FiveAxes.layers` [FiveAxesGrid.lean:21](EffectiveMackeyGleason/FiveAxesGrid.lean#L21)
- `EMG.FiveAxes.restrict` [FiveAxesGrid.lean:62](EffectiveMackeyGleason/FiveAxesGrid.lean#L62)
- `EMG.FiveAxes.grid_difference` [FiveAxesGrid.lean:70](EffectiveMackeyGleason/FiveAxesGrid.lean#L70)
- `EMG.FiveAxes.mesh` [FiveAxesGrid.lean:91](EffectiveMackeyGleason/FiveAxesGrid.lean#L91)

**Flat (13)**

- `EMG.Flat.character` [Flat.lean:19](EffectiveMackeyGleason/Flat.lean#L19)
- `EMG.Flat.exists_flat` [Flat.lean:44](EffectiveMackeyGleason/Flat.lean#L44)
- `EMG.Flat.energy` [Flat.lean:80](EffectiveMackeyGleason/Flat.lean#L80)
- `EMG.Flat.residual` [Flat.lean:84](EffectiveMackeyGleason/Flat.lean#L84)
- `EMG.Flat.split_energy` [Flat.lean:91](EffectiveMackeyGleason/Flat.lean#L91)
- `EMG.Flat.invariant` [Flat.lean:100](EffectiveMackeyGleason/Flat.lean#L100)
- `EMG.Flat.flatten` [Flat.lean:108](EffectiveMackeyGleason/Flat.lean#L108)
- `EMG.Flat.two_bases` [Flat.lean:119](EffectiveMackeyGleason/Flat.lean#L119)
- `EMG.Flat.centered_trace` [Flat.lean:138](EffectiveMackeyGleason/Flat.lean#L138)
- `EMG.Flat.centered_energy` [Flat.lean:143](EffectiveMackeyGleason/Flat.lean#L143)
- `EMG.Flat.off_center` [Flat.lean:155](EffectiveMackeyGleason/Flat.lean#L155)
- `EMG.Flat.rotate_center` [Flat.lean:159](EffectiveMackeyGleason/Flat.lean#L159)
- `EMG.Flat.capture` [Flat.lean:165](EffectiveMackeyGleason/Flat.lean#L165)

**Flip (27)**

- `EMG.Operator.cross_add` [Flip.lean:14](EffectiveMackeyGleason/Flip.lean#L14)
- `EMG.Operator.cross_smul` [Flip.lean:20](EffectiveMackeyGleason/Flip.lean#L20)
- `EMG.Operator.reverse_zero` [Flip.lean:25](EffectiveMackeyGleason/Flip.lean#L25)
- `EMG.Operator.cut_compl` [Flip.lean:30](EffectiveMackeyGleason/Flip.lean#L30)
- `EMG.Operator.cut_norm` [Flip.lean:34](EffectiveMackeyGleason/Flip.lean#L34)
- `EMG.Operator.norm_cut` [Flip.lean:37](EffectiveMackeyGleason/Flip.lean#L37)
- `EMG.Operator.perpendicular_norm` [Flip.lean:40](EffectiveMackeyGleason/Flip.lean#L40)
- `EMG.Operator.cross_unit` [Flip.lean:67](EffectiveMackeyGleason/Flip.lean#L67)
- `EMG.Operator.mirror_self` [Flip.lean:81](EffectiveMackeyGleason/Flip.lean#L81)
- `EMG.Operator.mirror_sq` [Flip.lean:84](EffectiveMackeyGleason/Flip.lean#L84)
- `EMG.Operator.turn_apply` [Flip.lean:104](EffectiveMackeyGleason/Flip.lean#L104)
- `EMG.Operator.turn_twice` [Flip.lean:106](EffectiveMackeyGleason/Flip.lean#L106)
- `EMG.Operator.turn_proj` [Flip.lean:109](EffectiveMackeyGleason/Flip.lean#L109)
- `EMG.Operator.turn_neg` [Flip.lean:112](EffectiveMackeyGleason/Flip.lean#L112)
- `EMG.Operator.turn_cross` [Flip.lean:117](EffectiveMackeyGleason/Flip.lean#L117)
- `EMG.Operator.arc_sq` [Flip.lean:123](EffectiveMackeyGleason/Flip.lean#L123)
- `EMG.Operator.turn_arc` [Flip.lean:136](EffectiveMackeyGleason/Flip.lean#L136)
- `EMG.Operator.mirror_fix` [Flip.lean:147](EffectiveMackeyGleason/Flip.lean#L147)
- `EMG.Operator.turn_fixed` [Flip.lean:153](EffectiveMackeyGleason/Flip.lean#L153)
- `EMG.Operator.turn_mirror` [Flip.lean:157](EffectiveMackeyGleason/Flip.lean#L157)
- `EMG.Operator.arc_symmetry` [Flip.lean:163](EffectiveMackeyGleason/Flip.lean#L163)
- `EMG.Operator.half_projection` [Flip.lean:186](EffectiveMackeyGleason/Flip.lean#L186)
- `EMG.Operator.cross_projection` [Flip.lean:195](EffectiveMackeyGleason/Flip.lean#L195)
- `EMG.Operator.cross_zero` [Flip.lean:208](EffectiveMackeyGleason/Flip.lean#L208)
- `EMG.Operator.mirror_cross_projection` [Flip.lean:213](EffectiveMackeyGleason/Flip.lean#L213)
- `EMG.Operator.cross_difference` [Flip.lean:224](EffectiveMackeyGleason/Flip.lean#L224)
- `EMG.Operator.reflection_cost` [Flip.lean:236](EffectiveMackeyGleason/Flip.lean#L236)

**Flow (21)**

- `EMG.Flow.edge_cancel` [Flow.lean:28](EffectiveMackeyGleason/Flow.lean#L28)
- `EMG.Flow.pack_root` [Flow.lean:44](EffectiveMackeyGleason/Flow.lean#L44)
- `EMG.Flow.pack_leaves` [Flow.lean:53](EffectiveMackeyGleason/Flow.lean#L53)
- `EMG.Flow.rows_root` [Flow.lean:64](EffectiveMackeyGleason/Flow.lean#L64)
- `EMG.Flow.rows_leaves` [Flow.lean:73](EffectiveMackeyGleason/Flow.lean#L73)
- `EMG.Flow.rows_cost` [Flow.lean:78](EffectiveMackeyGleason/Flow.lean#L78)
- `EMG.Flow.scaled_flow` [Flow.lean:85](EffectiveMackeyGleason/Flow.lean#L85)
- `EMG.Flow.split_ray` [Flow.lean:102](EffectiveMackeyGleason/Flow.lean#L102)
- `EMG.Flow.split_list` [Flow.lean:122](EffectiveMackeyGleason/Flow.lean#L122)
- `EMG.Flow.pad` [Flow.lean:140](EffectiveMackeyGleason/Flow.lean#L140)
- `EMG.Flow.loads` [Flow.lean:163](EffectiveMackeyGleason/Flow.lean#L163)
- `EMG.Flow.finite_routing` [Flow.lean:176](EffectiveMackeyGleason/Flow.lean#L176)
- `EMG.Flow.ratio_threshold` [Flow.lean:196](EffectiveMackeyGleason/Flow.lean#L196)
- `EMG.Flow.mass_nonpos` [Flow.lean:211](EffectiveMackeyGleason/Flow.lean#L211)
- `EMG.Flow.routing_of_family` [Flow.lean:228](EffectiveMackeyGleason/Flow.lean#L228)
- `EMG.Flow.routing` [Flow.lean:243](EffectiveMackeyGleason/Flow.lean#L243)
- `EMG.Flow.linear_constant_of_family` [Flow.lean:246](EffectiveMackeyGleason/Flow.lean#L246)
- `EMG.Flow.signed_reverse` [Flow.lean:279](EffectiveMackeyGleason/Flow.lean#L279)
- `EMG.Flow.signed_bound` [Flow.lean:287](EffectiveMackeyGleason/Flow.lean#L287)
- `EMG.Flow.supports_of_edges` [Flow.lean:296](EffectiveMackeyGleason/Flow.lean#L296)
- `EMG.Flow.routing_of_edges` [Flow.lean:306](EffectiveMackeyGleason/Flow.lean#L306)

**HalvingCut (4)**

- `EMG.TracialCut.rev` [HalvingCut.lean:21](EffectiveMackeyGleason/HalvingCut.lean#L21)
- `EMG.TracialCut.diff` [HalvingCut.lean:25](EffectiveMackeyGleason/HalvingCut.lean#L25)
- `EMG.TracialCut.small_cover` [HalvingCut.lean:29](EffectiveMackeyGleason/HalvingCut.lean#L29)
- `EMG.TracialCut.balanced_domination` [HalvingCut.lean:51](EffectiveMackeyGleason/HalvingCut.lean#L51)

**InfiniteFit (5)**

- `EMG.InfiniteFit.copy_fit` [InfiniteFit.lean:23](EffectiveMackeyGleason/InfiniteFit.lean#L23)
- `EMG.InfiniteFit.diagonal_fit` [InfiniteFit.lean:58](EffectiveMackeyGleason/InfiniteFit.lean#L58)
- `EMG.InfiniteFit.finite_average` [InfiniteFit.lean:84](EffectiveMackeyGleason/InfiniteFit.lean#L84)
- `EMG.InfiniteFit.direct_fit` [InfiniteFit.lean:99](EffectiveMackeyGleason/InfiniteFit.lean#L99)
- `EMG.InfiniteFit.infinite` [InfiniteFit.lean:114](EffectiveMackeyGleason/InfiniteFit.lean#L114)

**InfiniteFitRows (6)**

- `EMG.InfiniteFit.odd_data` [InfiniteFitRows.lean:19](EffectiveMackeyGleason/InfiniteFitRows.lean#L19)
- `EMG.InfiniteFit.value_data` [InfiniteFitRows.lean:47](EffectiveMackeyGleason/InfiniteFitRows.lean#L47)
- `EMG.InfiniteFit.window_values` [InfiniteFitRows.lean:59](EffectiveMackeyGleason/InfiniteFitRows.lean#L59)
- `EMG.InfiniteFit.window_fit` [InfiniteFitRows.lean:72](EffectiveMackeyGleason/InfiniteFitRows.lean#L72)
- `EMG.InfiniteFit.column_fit` [InfiniteFitRows.lean:89](EffectiveMackeyGleason/InfiniteFitRows.lean#L89)
- `EMG.InfiniteFit.two_columns` [InfiniteFitRows.lean:123](EffectiveMackeyGleason/InfiniteFitRows.lean#L123)

**IntegralFlow (4)**

- `EMG.IntegralFlow.endpoint_assignment` [IntegralFlow.lean:18](EffectiveMackeyGleason/IntegralFlow.lean#L18)
- `EMG.IntegralFlow.incoming_sum` [IntegralFlow.lean:62](EffectiveMackeyGleason/IntegralFlow.lean#L62)
- `EMG.IntegralFlow.incoming_add_capacity` [IntegralFlow.lean:72](EffectiveMackeyGleason/IntegralFlow.lean#L72)
- `EMG.IntegralFlow.of_cuts` [IntegralFlow.lean:82](EffectiveMackeyGleason/IntegralFlow.lean#L82)

**Invariant (60)**

- `EMG.Invariant.preserve` [Invariant.lean:42](EffectiveMackeyGleason/Invariant.lean#L42)
- `EMG.Invariant.fixed` [Invariant.lean:45](EffectiveMackeyGleason/Invariant.lean#L45)
- `EMG.Invariant.compose` [Invariant.lean:48](EffectiveMackeyGleason/Invariant.lean#L48)
- `EMG.Invariant.adjoint` [Invariant.lean:50](EffectiveMackeyGleason/Invariant.lean#L50)
- `EMG.Invariant.inducing` [Invariant.lean:58](EffectiveMackeyGleason/Invariant.lean#L58)
- `EMG.Invariant.closed_range` [Invariant.lean:67](EffectiveMackeyGleason/Invariant.lean#L67)
- `EMG.Invariant.eval_const` [Invariant.lean:108](EffectiveMackeyGleason/Invariant.lean#L108)
- `EMG.Invariant.eval` [Invariant.lean:118](EffectiveMackeyGleason/Invariant.lean#L118)
- `EMG.Invariant.shift` [Invariant.lean:152](EffectiveMackeyGleason/Invariant.lean#L152)
- `EMG.Invariant.transitive` [Invariant.lean:188](EffectiveMackeyGleason/Invariant.lean#L188)
- `EMG.Invariant.reverse_integral` [Invariant.lean:206](EffectiveMackeyGleason/Invariant.lean#L206)
- `EMG.Invariant.right_integral` [Invariant.lean:221](EffectiveMackeyGleason/Invariant.lean#L221)
- `EMG.Invariant.extension_integrable` [Invariant.lean:228](EffectiveMackeyGleason/Invariant.lean#L228)
- `EMG.Invariant.extension` [Invariant.lean:243](EffectiveMackeyGleason/Invariant.lean#L243)
- `EMG.Invariant.integral_eq_of_int` [Invariant.lean:250](EffectiveMackeyGleason/Invariant.lean#L250)
- `EMG.Invariant.integral_eq` [Invariant.lean:253](EffectiveMackeyGleason/Invariant.lean#L253)
- `EMG.Invariant.const` [Invariant.lean:257](EffectiveMackeyGleason/Invariant.lean#L257)
- `EMG.Invariant.positive` [Invariant.lean:260](EffectiveMackeyGleason/Invariant.lean#L260)
- `EMG.Invariant.bounded` [Invariant.lean:265](EffectiveMackeyGleason/Invariant.lean#L265)
- `EMG.Invariant.orbit` [Invariant.lean:284](EffectiveMackeyGleason/Invariant.lean#L284)
- `EMG.Invariant.independent` [Invariant.lean:291](EffectiveMackeyGleason/Invariant.lean#L291)
- `EMG.Invariant.invariant` [Invariant.lean:296](EffectiveMackeyGleason/Invariant.lean#L296)
- `EMG.Invariant.row` [Invariant.lean:307](EffectiveMackeyGleason/Invariant.lean#L307)
- `EMG.Invariant.uniform` [Invariant.lean:310](EffectiveMackeyGleason/Invariant.lean#L310)
- `EMG.Invariant.normalize` [Invariant.lean:318](EffectiveMackeyGleason/Invariant.lean#L318)
- `EMG.Invariant.second` [Invariant.lean:321](EffectiveMackeyGleason/Invariant.lean#L321)
- `EMG.Invariant.diagonal_algebra` [Invariant.lean:334](EffectiveMackeyGleason/Invariant.lean#L334)
- `EMG.Invariant.diagonal` [Invariant.lean:344](EffectiveMackeyGleason/Invariant.lean#L344)
- `EMG.Invariant.mixed` [Invariant.lean:363](EffectiveMackeyGleason/Invariant.lean#L363)
- `EMG.Invariant.fourth` [Invariant.lean:377](EffectiveMackeyGleason/Invariant.lean#L377)
- `EMG.Invariant.positive_orbit` [Invariant.lean:390](EffectiveMackeyGleason/Invariant.lean#L390)
- `EMG.Invariant.radial_eq` [Invariant.lean:410](EffectiveMackeyGleason/Invariant.lean#L410)
- `EMG.Invariant.pole` [Invariant.lean:415](EffectiveMackeyGleason/Invariant.lean#L415)
- `EMG.Invariant.frame_sum` [Invariant.lean:425](EffectiveMackeyGleason/Invariant.lean#L425)
- `EMG.Invariant.triple` [Invariant.lean:438](EffectiveMackeyGleason/Invariant.lean#L438)
- `EMG.Invariant.mean_bound` [Invariant.lean:451](EffectiveMackeyGleason/Invariant.lean#L451)
- `EMG.Invariant.test_orbit` [Invariant.lean:463](EffectiveMackeyGleason/Invariant.lean#L463)
- `EMG.Invariant.moments` [Invariant.lean:479](EffectiveMackeyGleason/Invariant.lean#L479)
- `EMG.Invariant.integration` [Invariant.lean:504](EffectiveMackeyGleason/Invariant.lean#L504)
- `EMG.Invariant.realSlices` [Invariant.lean:515](EffectiveMackeyGleason/Invariant.lean#L515)
- `EMG.Invariant.complete_frame` [Invariant.lean:541](EffectiveMackeyGleason/Invariant.lean#L541)
- `EMG.Invariant.complex_uniform` [Invariant.lean:546](EffectiveMackeyGleason/Invariant.lean#L546)
- `EMG.Invariant.complex_second` [Invariant.lean:553](EffectiveMackeyGleason/Invariant.lean#L553)
- `EMG.Invariant.complex_mixed` [Invariant.lean:562](EffectiveMackeyGleason/Invariant.lean#L562)
- `EMG.Invariant.complex_fourth` [Invariant.lean:577](EffectiveMackeyGleason/Invariant.lean#L577)
- `EMG.Invariant.latitude_exists` [Invariant.lean:588](EffectiveMackeyGleason/Invariant.lean#L588)
- `EMG.Invariant.profile_eq` [Invariant.lean:599](EffectiveMackeyGleason/Invariant.lean#L599)
- `EMG.Invariant.complex_pole` [Invariant.lean:607](EffectiveMackeyGleason/Invariant.lean#L607)
- `EMG.Invariant.complex_triple` [Invariant.lean:614](EffectiveMackeyGleason/Invariant.lean#L614)
- `EMG.Invariant.complex_mean_bound` [Invariant.lean:622](EffectiveMackeyGleason/Invariant.lean#L622)
- `EMG.Invariant.complex_test_orbit` [Invariant.lean:637](EffectiveMackeyGleason/Invariant.lean#L637)
- `EMG.Invariant.complex_moments` [Invariant.lean:653](EffectiveMackeyGleason/Invariant.lean#L653)
- `EMG.Invariant.kernel_eq` [Invariant.lean:703](EffectiveMackeyGleason/Invariant.lean#L703)
- `EMG.Invariant.averages` [Invariant.lean:711](EffectiveMackeyGleason/Invariant.lean#L711)
- `EMG.Invariant.scalarFit` [Invariant.lean:738](EffectiveMackeyGleason/Invariant.lean#L738)
- `EMG.Invariant.rayInputs` [Invariant.lean:743](EffectiveMackeyGleason/Invariant.lean#L743)
- `EMG.Invariant.axes` [Invariant.lean:767](EffectiveMackeyGleason/Invariant.lean#L767)
- `EMG.Invariant.unitary` [Invariant.lean:778](EffectiveMackeyGleason/Invariant.lean#L778)
- `EMG.Invariant.charts` [Invariant.lean:806](EffectiveMackeyGleason/Invariant.lean#L806)
- `EMG.Invariant.unrestricted` [Invariant.lean:822](EffectiveMackeyGleason/Invariant.lean#L822)

**Joint (4)**

- `EffectiveMackeyGleason.Joint.grid_step` [Joint.lean:20](EffectiveMackeyGleason/Joint.lean#L20)
- `EffectiveMackeyGleason.Joint.potential_nonneg` [Joint.lean:32](EffectiveMackeyGleason/Joint.lean#L32)
- `EffectiveMackeyGleason.Joint.grid_reflect` [Joint.lean:40](EffectiveMackeyGleason/Joint.lean#L40)
- `EffectiveMackeyGleason.Joint.grid_mean_le` [Joint.lean:62](EffectiveMackeyGleason/Joint.lean#L62)

**JointBase (2)**

- `EffectiveMackeyGleason.Joint.splitChecked` [JointBase.lean:66](EffectiveMackeyGleason/JointBase.lean#L66)
- `EffectiveMackeyGleason.Joint.pointChecked` [JointBase.lean:74](EffectiveMackeyGleason/JointBase.lean#L74)

**JointCertificates (4)**

- `EffectiveMackeyGleason.Joint.seven_certificates` [JointCertificates.lean:15](EffectiveMackeyGleason/JointCertificates.lean#L15)
- `EffectiveMackeyGleason.Joint.seven_peaks` [JointCertificates.lean:25](EffectiveMackeyGleason/JointCertificates.lean#L25)
- `EffectiveMackeyGleason.Joint.R7_exact` [JointCertificates.lean:37](EffectiveMackeyGleason/JointCertificates.lean#L37)
- `EffectiveMackeyGleason.Joint.R7_lt` [JointCertificates.lean:41](EffectiveMackeyGleason/JointCertificates.lean#L41)

**JointData (0)**


**JointDual (7)**

- `EffectiveMackeyGleason.Joint.penalty_le` [JointDual.lean:11](EffectiveMackeyGleason/JointDual.lean#L11)
- `EffectiveMackeyGleason.Joint.charge_mix` [JointDual.lean:24](EffectiveMackeyGleason/JointDual.lean#L24)
- `EffectiveMackeyGleason.Joint.charge_scale` [JointDual.lean:30](EffectiveMackeyGleason/JointDual.lean#L30)
- `EffectiveMackeyGleason.Joint.endpoint_integral` [JointDual.lean:35](EffectiveMackeyGleason/JointDual.lean#L35)
- `EffectiveMackeyGleason.Joint.continuous_cover` [JointDual.lean:49](EffectiveMackeyGleason/JointDual.lean#L49)
- `EffectiveMackeyGleason.Joint.cover_bound` [JointDual.lean:54](EffectiveMackeyGleason/JointDual.lean#L54)
- `EffectiveMackeyGleason.Joint.Certified.cover_integral` [JointDual.lean:63](EffectiveMackeyGleason/JointDual.lean#L63)

**JointIncrement (4)**

- `EffectiveMackeyGleason.Joint.square_part_integral` [JointIncrement.lean:12](EffectiveMackeyGleason/JointIncrement.lean#L12)
- `EffectiveMackeyGleason.Joint.ceil_div_bound` [JointIncrement.lean:48](EffectiveMackeyGleason/JointIncrement.lean#L48)
- `EffectiveMackeyGleason.Joint.cast_positive` [JointIncrement.lean:55](EffectiveMackeyGleason/JointIncrement.lean#L55)
- `EffectiveMackeyGleason.Joint.increment_bound` [JointIncrement.lean:61](EffectiveMackeyGleason/JointIncrement.lean#L61)

**JointInterpolation (8)**

- `EffectiveMackeyGleason.Joint.closed_cell` [JointInterpolation.lean:11](EffectiveMackeyGleason/JointInterpolation.lean#L11)
- `EffectiveMackeyGleason.Joint.cell_partition` [JointInterpolation.lean:20](EffectiveMackeyGleason/JointInterpolation.lean#L20)
- `EffectiveMackeyGleason.Joint.initial_real` [JointInterpolation.lean:29](EffectiveMackeyGleason/JointInterpolation.lean#L29)
- `EffectiveMackeyGleason.Joint.initial_allowance` [JointInterpolation.lean:34](EffectiveMackeyGleason/JointInterpolation.lean#L34)
- `EffectiveMackeyGleason.Joint.Certified.reflect` [JointInterpolation.lean:46](EffectiveMackeyGleason/JointInterpolation.lean#L46)
- `EffectiveMackeyGleason.Joint.Certified.maximum` [JointInterpolation.lean:60](EffectiveMackeyGleason/JointInterpolation.lean#L60)
- `EffectiveMackeyGleason.Joint.final_allowance` [JointInterpolation.lean:72](EffectiveMackeyGleason/JointInterpolation.lean#L72)
- `EffectiveMackeyGleason.Joint.Certified.compressed` [JointInterpolation.lean:77](EffectiveMackeyGleason/JointInterpolation.lean#L77)

**JointMaximum (6)**

- `EffectiveMackeyGleason.Joint.objective_continuous` [JointMaximum.lean:15](EffectiveMackeyGleason/JointMaximum.lean#L15)
- `EffectiveMackeyGleason.Joint.maximum_attained` [JointMaximum.lean:25](EffectiveMackeyGleason/JointMaximum.lean#L25)
- `EffectiveMackeyGleason.Joint.le_maximum` [JointMaximum.lean:36](EffectiveMackeyGleason/JointMaximum.lean#L36)
- `EffectiveMackeyGleason.Joint.maximum_gap` [JointMaximum.lean:42](EffectiveMackeyGleason/JointMaximum.lean#L42)
- `EffectiveMackeyGleason.Joint.maximum_continuous` [JointMaximum.lean:53](EffectiveMackeyGleason/JointMaximum.lean#L53)
- `EffectiveMackeyGleason.Joint.Certified.integral_le` [JointMaximum.lean:64](EffectiveMackeyGleason/JointMaximum.lean#L64)

**JointMesh (11)**

- `EffectiveMackeyGleason.Joint.accumulate_zero` [JointMesh.lean:10](EffectiveMackeyGleason/JointMesh.lean#L10)
- `EffectiveMackeyGleason.Joint.initial_grid` [JointMesh.lean:23](EffectiveMackeyGleason/JointMesh.lean#L23)
- `EffectiveMackeyGleason.Joint.larger_eq` [JointMesh.lean:30](EffectiveMackeyGleason/JointMesh.lean#L30)
- `EffectiveMackeyGleason.Joint.distance_zero` [JointMesh.lean:34](EffectiveMackeyGleason/JointMesh.lean#L34)
- `EffectiveMackeyGleason.Joint.Certified.row` [JointMesh.lean:40](EffectiveMackeyGleason/JointMesh.lean#L40)
- `EffectiveMackeyGleason.Joint.Certified.common` [JointMesh.lean:47](EffectiveMackeyGleason/JointMesh.lean#L47)
- `EffectiveMackeyGleason.Joint.Certified.symmetric` [JointMesh.lean:60](EffectiveMackeyGleason/JointMesh.lean#L60)
- `EffectiveMackeyGleason.Joint.Certified.peak` [JointMesh.lean:65](EffectiveMackeyGleason/JointMesh.lean#L65)
- `EffectiveMackeyGleason.Joint.Certified.left` [JointMesh.lean:69](EffectiveMackeyGleason/JointMesh.lean#L69)
- `EffectiveMackeyGleason.Joint.Certified.even` [JointMesh.lean:73](EffectiveMackeyGleason/JointMesh.lean#L73)
- `EffectiveMackeyGleason.Joint.Certified.chord` [JointMesh.lean:78](EffectiveMackeyGleason/JointMesh.lean#L78)

**JointMoment (3)**

- `EffectiveMackeyGleason.Joint.paired_integral` [JointMoment.lean:9](EffectiveMackeyGleason/JointMoment.lean#L9)
- `EffectiveMackeyGleason.Joint.Certified.mean_le` [JointMoment.lean:22](EffectiveMackeyGleason/JointMoment.lean#L22)
- `EffectiveMackeyGleason.Joint.Certified.paired_mean_le` [JointMoment.lean:38](EffectiveMackeyGleason/JointMoment.lean#L38)

**JointReflection (3)**

- `EffectiveMackeyGleason.Joint.tail_integrable` [JointReflection.lean:18](EffectiveMackeyGleason/JointReflection.lean#L18)
- `EffectiveMackeyGleason.Joint.reflected_pair` [JointReflection.lean:36](EffectiveMackeyGleason/JointReflection.lean#L36)
- `EffectiveMackeyGleason.Joint.tail_compare` [JointReflection.lean:53](EffectiveMackeyGleason/JointReflection.lean#L53)

**JointRegularity (7)**

- `EffectiveMackeyGleason.Joint.value_range` [JointRegularity.lean:9](EffectiveMackeyGleason/JointRegularity.lean#L9)
- `EffectiveMackeyGleason.Joint.value_gap` [JointRegularity.lean:12](EffectiveMackeyGleason/JointRegularity.lean#L12)
- `EffectiveMackeyGleason.Joint.cell_gap` [JointRegularity.lean:16](EffectiveMackeyGleason/JointRegularity.lean#L16)
- `EffectiveMackeyGleason.Joint.interp_integer` [JointRegularity.lean:28](EffectiveMackeyGleason/JointRegularity.lean#L28)
- `EffectiveMackeyGleason.Joint.interp_gap` [JointRegularity.lean:31](EffectiveMackeyGleason/JointRegularity.lean#L31)
- `EffectiveMackeyGleason.Joint.potential_gap` [JointRegularity.lean:55](EffectiveMackeyGleason/JointRegularity.lean#L55)
- `EffectiveMackeyGleason.Joint.potential_continuous` [JointRegularity.lean:65](EffectiveMackeyGleason/JointRegularity.lean#L65)

**JointRoof (5)**

- `EffectiveMackeyGleason.Joint.line_bound` [JointRoof.lean:19](EffectiveMackeyGleason/JointRoof.lean#L19)
- `EffectiveMackeyGleason.Joint.vertex` [JointRoof.lean:36](EffectiveMackeyGleason/JointRoof.lean#L36)
- `EffectiveMackeyGleason.Joint.continuous_roof` [JointRoof.lean:50](EffectiveMackeyGleason/JointRoof.lean#L50)
- `EffectiveMackeyGleason.Joint.accumulate_sum` [JointRoof.lean:54](EffectiveMackeyGleason/JointRoof.lean#L54)
- `EffectiveMackeyGleason.Joint.roof_integral` [JointRoof.lean:60](EffectiveMackeyGleason/JointRoof.lean#L60)

**JointRounding (8)**

- `EffectiveMackeyGleason.Joint.exact_of_deficit` [JointRounding.lean:24](EffectiveMackeyGleason/JointRounding.lean#L24)
- `EffectiveMackeyGleason.Joint.rounding1` [JointRounding.lean:41](EffectiveMackeyGleason/JointRounding.lean#L41)
- `EffectiveMackeyGleason.Joint.rounding2` [JointRounding.lean:46](EffectiveMackeyGleason/JointRounding.lean#L46)
- `EffectiveMackeyGleason.Joint.rounding3` [JointRounding.lean:51](EffectiveMackeyGleason/JointRounding.lean#L51)
- `EffectiveMackeyGleason.Joint.rounding4` [JointRounding.lean:56](EffectiveMackeyGleason/JointRounding.lean#L56)
- `EffectiveMackeyGleason.Joint.rounding5` [JointRounding.lean:61](EffectiveMackeyGleason/JointRounding.lean#L61)
- `EffectiveMackeyGleason.Joint.rounding6` [JointRounding.lean:66](EffectiveMackeyGleason/JointRounding.lean#L66)
- `EffectiveMackeyGleason.Joint.rounding7` [JointRounding.lean:71](EffectiveMackeyGleason/JointRounding.lean#L71)

**JointStage1 (33)**

- `EffectiveMackeyGleason.Joint.rows1_0` [JointStage1.lean:7](EffectiveMackeyGleason/JointStage1.lean#L7)
- `EffectiveMackeyGleason.Joint.rows1_16` [JointStage1.lean:27](EffectiveMackeyGleason/JointStage1.lean#L27)
- `EffectiveMackeyGleason.Joint.rows1_32` [JointStage1.lean:47](EffectiveMackeyGleason/JointStage1.lean#L47)
- `EffectiveMackeyGleason.Joint.rows1_48` [JointStage1.lean:67](EffectiveMackeyGleason/JointStage1.lean#L67)
- `EffectiveMackeyGleason.Joint.rows1_64` [JointStage1.lean:87](EffectiveMackeyGleason/JointStage1.lean#L87)
- `EffectiveMackeyGleason.Joint.rows1_80` [JointStage1.lean:107](EffectiveMackeyGleason/JointStage1.lean#L107)
- `EffectiveMackeyGleason.Joint.rows1_96` [JointStage1.lean:127](EffectiveMackeyGleason/JointStage1.lean#L127)
- `EffectiveMackeyGleason.Joint.rows1_112` [JointStage1.lean:147](EffectiveMackeyGleason/JointStage1.lean#L147)
- `EffectiveMackeyGleason.Joint.rows1_128` [JointStage1.lean:167](EffectiveMackeyGleason/JointStage1.lean#L167)
- `EffectiveMackeyGleason.Joint.rows1_144` [JointStage1.lean:187](EffectiveMackeyGleason/JointStage1.lean#L187)
- `EffectiveMackeyGleason.Joint.rows1_160` [JointStage1.lean:207](EffectiveMackeyGleason/JointStage1.lean#L207)
- `EffectiveMackeyGleason.Joint.rows1_176` [JointStage1.lean:227](EffectiveMackeyGleason/JointStage1.lean#L227)
- `EffectiveMackeyGleason.Joint.rows1_192` [JointStage1.lean:247](EffectiveMackeyGleason/JointStage1.lean#L247)
- `EffectiveMackeyGleason.Joint.rows1_208` [JointStage1.lean:267](EffectiveMackeyGleason/JointStage1.lean#L267)
- `EffectiveMackeyGleason.Joint.rows1_224` [JointStage1.lean:287](EffectiveMackeyGleason/JointStage1.lean#L287)
- `EffectiveMackeyGleason.Joint.rows1_240` [JointStage1.lean:307](EffectiveMackeyGleason/JointStage1.lean#L307)
- `EffectiveMackeyGleason.Joint.rows1_256` [JointStage1.lean:327](EffectiveMackeyGleason/JointStage1.lean#L327)
- `EffectiveMackeyGleason.Joint.rows1_272` [JointStage1.lean:347](EffectiveMackeyGleason/JointStage1.lean#L347)
- `EffectiveMackeyGleason.Joint.rows1_288` [JointStage1.lean:367](EffectiveMackeyGleason/JointStage1.lean#L367)
- `EffectiveMackeyGleason.Joint.rows1_304` [JointStage1.lean:387](EffectiveMackeyGleason/JointStage1.lean#L387)
- `EffectiveMackeyGleason.Joint.rows1_320` [JointStage1.lean:407](EffectiveMackeyGleason/JointStage1.lean#L407)
- `EffectiveMackeyGleason.Joint.rows1_336` [JointStage1.lean:427](EffectiveMackeyGleason/JointStage1.lean#L427)
- `EffectiveMackeyGleason.Joint.rows1_352` [JointStage1.lean:447](EffectiveMackeyGleason/JointStage1.lean#L447)
- `EffectiveMackeyGleason.Joint.rows1_368` [JointStage1.lean:467](EffectiveMackeyGleason/JointStage1.lean#L467)
- `EffectiveMackeyGleason.Joint.rows1_384` [JointStage1.lean:487](EffectiveMackeyGleason/JointStage1.lean#L487)
- `EffectiveMackeyGleason.Joint.rows1_400` [JointStage1.lean:507](EffectiveMackeyGleason/JointStage1.lean#L507)
- `EffectiveMackeyGleason.Joint.rows1_416` [JointStage1.lean:527](EffectiveMackeyGleason/JointStage1.lean#L527)
- `EffectiveMackeyGleason.Joint.rows1_432` [JointStage1.lean:547](EffectiveMackeyGleason/JointStage1.lean#L547)
- `EffectiveMackeyGleason.Joint.rows1_448` [JointStage1.lean:567](EffectiveMackeyGleason/JointStage1.lean#L567)
- `EffectiveMackeyGleason.Joint.rows1_464` [JointStage1.lean:587](EffectiveMackeyGleason/JointStage1.lean#L587)
- `EffectiveMackeyGleason.Joint.rows1_480` [JointStage1.lean:607](EffectiveMackeyGleason/JointStage1.lean#L607)
- `EffectiveMackeyGleason.Joint.rows1_496` [JointStage1.lean:627](EffectiveMackeyGleason/JointStage1.lean#L627)
- `EffectiveMackeyGleason.Joint.stage1` [JointStage1.lean:646](EffectiveMackeyGleason/JointStage1.lean#L646)

**JointStage2 (33)**

- `EffectiveMackeyGleason.Joint.rows2_0` [JointStage2.lean:7](EffectiveMackeyGleason/JointStage2.lean#L7)
- `EffectiveMackeyGleason.Joint.rows2_16` [JointStage2.lean:27](EffectiveMackeyGleason/JointStage2.lean#L27)
- `EffectiveMackeyGleason.Joint.rows2_32` [JointStage2.lean:47](EffectiveMackeyGleason/JointStage2.lean#L47)
- `EffectiveMackeyGleason.Joint.rows2_48` [JointStage2.lean:67](EffectiveMackeyGleason/JointStage2.lean#L67)
- `EffectiveMackeyGleason.Joint.rows2_64` [JointStage2.lean:87](EffectiveMackeyGleason/JointStage2.lean#L87)
- `EffectiveMackeyGleason.Joint.rows2_80` [JointStage2.lean:107](EffectiveMackeyGleason/JointStage2.lean#L107)
- `EffectiveMackeyGleason.Joint.rows2_96` [JointStage2.lean:127](EffectiveMackeyGleason/JointStage2.lean#L127)
- `EffectiveMackeyGleason.Joint.rows2_112` [JointStage2.lean:147](EffectiveMackeyGleason/JointStage2.lean#L147)
- `EffectiveMackeyGleason.Joint.rows2_128` [JointStage2.lean:167](EffectiveMackeyGleason/JointStage2.lean#L167)
- `EffectiveMackeyGleason.Joint.rows2_144` [JointStage2.lean:187](EffectiveMackeyGleason/JointStage2.lean#L187)
- `EffectiveMackeyGleason.Joint.rows2_160` [JointStage2.lean:207](EffectiveMackeyGleason/JointStage2.lean#L207)
- `EffectiveMackeyGleason.Joint.rows2_176` [JointStage2.lean:227](EffectiveMackeyGleason/JointStage2.lean#L227)
- `EffectiveMackeyGleason.Joint.rows2_192` [JointStage2.lean:247](EffectiveMackeyGleason/JointStage2.lean#L247)
- `EffectiveMackeyGleason.Joint.rows2_208` [JointStage2.lean:267](EffectiveMackeyGleason/JointStage2.lean#L267)
- `EffectiveMackeyGleason.Joint.rows2_224` [JointStage2.lean:287](EffectiveMackeyGleason/JointStage2.lean#L287)
- `EffectiveMackeyGleason.Joint.rows2_240` [JointStage2.lean:307](EffectiveMackeyGleason/JointStage2.lean#L307)
- `EffectiveMackeyGleason.Joint.rows2_256` [JointStage2.lean:327](EffectiveMackeyGleason/JointStage2.lean#L327)
- `EffectiveMackeyGleason.Joint.rows2_272` [JointStage2.lean:347](EffectiveMackeyGleason/JointStage2.lean#L347)
- `EffectiveMackeyGleason.Joint.rows2_288` [JointStage2.lean:367](EffectiveMackeyGleason/JointStage2.lean#L367)
- `EffectiveMackeyGleason.Joint.rows2_304` [JointStage2.lean:387](EffectiveMackeyGleason/JointStage2.lean#L387)
- `EffectiveMackeyGleason.Joint.rows2_320` [JointStage2.lean:407](EffectiveMackeyGleason/JointStage2.lean#L407)
- `EffectiveMackeyGleason.Joint.rows2_336` [JointStage2.lean:427](EffectiveMackeyGleason/JointStage2.lean#L427)
- `EffectiveMackeyGleason.Joint.rows2_352` [JointStage2.lean:447](EffectiveMackeyGleason/JointStage2.lean#L447)
- `EffectiveMackeyGleason.Joint.rows2_368` [JointStage2.lean:467](EffectiveMackeyGleason/JointStage2.lean#L467)
- `EffectiveMackeyGleason.Joint.rows2_384` [JointStage2.lean:487](EffectiveMackeyGleason/JointStage2.lean#L487)
- `EffectiveMackeyGleason.Joint.rows2_400` [JointStage2.lean:507](EffectiveMackeyGleason/JointStage2.lean#L507)
- `EffectiveMackeyGleason.Joint.rows2_416` [JointStage2.lean:527](EffectiveMackeyGleason/JointStage2.lean#L527)
- `EffectiveMackeyGleason.Joint.rows2_432` [JointStage2.lean:547](EffectiveMackeyGleason/JointStage2.lean#L547)
- `EffectiveMackeyGleason.Joint.rows2_448` [JointStage2.lean:567](EffectiveMackeyGleason/JointStage2.lean#L567)
- `EffectiveMackeyGleason.Joint.rows2_464` [JointStage2.lean:587](EffectiveMackeyGleason/JointStage2.lean#L587)
- `EffectiveMackeyGleason.Joint.rows2_480` [JointStage2.lean:607](EffectiveMackeyGleason/JointStage2.lean#L607)
- `EffectiveMackeyGleason.Joint.rows2_496` [JointStage2.lean:627](EffectiveMackeyGleason/JointStage2.lean#L627)
- `EffectiveMackeyGleason.Joint.stage2` [JointStage2.lean:646](EffectiveMackeyGleason/JointStage2.lean#L646)

**JointStage3 (33)**

- `EffectiveMackeyGleason.Joint.rows3_0` [JointStage3.lean:7](EffectiveMackeyGleason/JointStage3.lean#L7)
- `EffectiveMackeyGleason.Joint.rows3_16` [JointStage3.lean:27](EffectiveMackeyGleason/JointStage3.lean#L27)
- `EffectiveMackeyGleason.Joint.rows3_32` [JointStage3.lean:47](EffectiveMackeyGleason/JointStage3.lean#L47)
- `EffectiveMackeyGleason.Joint.rows3_48` [JointStage3.lean:67](EffectiveMackeyGleason/JointStage3.lean#L67)
- `EffectiveMackeyGleason.Joint.rows3_64` [JointStage3.lean:87](EffectiveMackeyGleason/JointStage3.lean#L87)
- `EffectiveMackeyGleason.Joint.rows3_80` [JointStage3.lean:107](EffectiveMackeyGleason/JointStage3.lean#L107)
- `EffectiveMackeyGleason.Joint.rows3_96` [JointStage3.lean:127](EffectiveMackeyGleason/JointStage3.lean#L127)
- `EffectiveMackeyGleason.Joint.rows3_112` [JointStage3.lean:147](EffectiveMackeyGleason/JointStage3.lean#L147)
- `EffectiveMackeyGleason.Joint.rows3_128` [JointStage3.lean:167](EffectiveMackeyGleason/JointStage3.lean#L167)
- `EffectiveMackeyGleason.Joint.rows3_144` [JointStage3.lean:187](EffectiveMackeyGleason/JointStage3.lean#L187)
- `EffectiveMackeyGleason.Joint.rows3_160` [JointStage3.lean:207](EffectiveMackeyGleason/JointStage3.lean#L207)
- `EffectiveMackeyGleason.Joint.rows3_176` [JointStage3.lean:227](EffectiveMackeyGleason/JointStage3.lean#L227)
- `EffectiveMackeyGleason.Joint.rows3_192` [JointStage3.lean:247](EffectiveMackeyGleason/JointStage3.lean#L247)
- `EffectiveMackeyGleason.Joint.rows3_208` [JointStage3.lean:267](EffectiveMackeyGleason/JointStage3.lean#L267)
- `EffectiveMackeyGleason.Joint.rows3_224` [JointStage3.lean:287](EffectiveMackeyGleason/JointStage3.lean#L287)
- `EffectiveMackeyGleason.Joint.rows3_240` [JointStage3.lean:307](EffectiveMackeyGleason/JointStage3.lean#L307)
- `EffectiveMackeyGleason.Joint.rows3_256` [JointStage3.lean:327](EffectiveMackeyGleason/JointStage3.lean#L327)
- `EffectiveMackeyGleason.Joint.rows3_272` [JointStage3.lean:347](EffectiveMackeyGleason/JointStage3.lean#L347)
- `EffectiveMackeyGleason.Joint.rows3_288` [JointStage3.lean:367](EffectiveMackeyGleason/JointStage3.lean#L367)
- `EffectiveMackeyGleason.Joint.rows3_304` [JointStage3.lean:387](EffectiveMackeyGleason/JointStage3.lean#L387)
- `EffectiveMackeyGleason.Joint.rows3_320` [JointStage3.lean:407](EffectiveMackeyGleason/JointStage3.lean#L407)
- `EffectiveMackeyGleason.Joint.rows3_336` [JointStage3.lean:427](EffectiveMackeyGleason/JointStage3.lean#L427)
- `EffectiveMackeyGleason.Joint.rows3_352` [JointStage3.lean:447](EffectiveMackeyGleason/JointStage3.lean#L447)
- `EffectiveMackeyGleason.Joint.rows3_368` [JointStage3.lean:467](EffectiveMackeyGleason/JointStage3.lean#L467)
- `EffectiveMackeyGleason.Joint.rows3_384` [JointStage3.lean:487](EffectiveMackeyGleason/JointStage3.lean#L487)
- `EffectiveMackeyGleason.Joint.rows3_400` [JointStage3.lean:507](EffectiveMackeyGleason/JointStage3.lean#L507)
- `EffectiveMackeyGleason.Joint.rows3_416` [JointStage3.lean:527](EffectiveMackeyGleason/JointStage3.lean#L527)
- `EffectiveMackeyGleason.Joint.rows3_432` [JointStage3.lean:547](EffectiveMackeyGleason/JointStage3.lean#L547)
- `EffectiveMackeyGleason.Joint.rows3_448` [JointStage3.lean:567](EffectiveMackeyGleason/JointStage3.lean#L567)
- `EffectiveMackeyGleason.Joint.rows3_464` [JointStage3.lean:587](EffectiveMackeyGleason/JointStage3.lean#L587)
- `EffectiveMackeyGleason.Joint.rows3_480` [JointStage3.lean:607](EffectiveMackeyGleason/JointStage3.lean#L607)
- `EffectiveMackeyGleason.Joint.rows3_496` [JointStage3.lean:627](EffectiveMackeyGleason/JointStage3.lean#L627)
- `EffectiveMackeyGleason.Joint.stage3` [JointStage3.lean:646](EffectiveMackeyGleason/JointStage3.lean#L646)

**JointStage4 (33)**

- `EffectiveMackeyGleason.Joint.rows4_0` [JointStage4.lean:7](EffectiveMackeyGleason/JointStage4.lean#L7)
- `EffectiveMackeyGleason.Joint.rows4_16` [JointStage4.lean:27](EffectiveMackeyGleason/JointStage4.lean#L27)
- `EffectiveMackeyGleason.Joint.rows4_32` [JointStage4.lean:47](EffectiveMackeyGleason/JointStage4.lean#L47)
- `EffectiveMackeyGleason.Joint.rows4_48` [JointStage4.lean:67](EffectiveMackeyGleason/JointStage4.lean#L67)
- `EffectiveMackeyGleason.Joint.rows4_64` [JointStage4.lean:87](EffectiveMackeyGleason/JointStage4.lean#L87)
- `EffectiveMackeyGleason.Joint.rows4_80` [JointStage4.lean:107](EffectiveMackeyGleason/JointStage4.lean#L107)
- `EffectiveMackeyGleason.Joint.rows4_96` [JointStage4.lean:127](EffectiveMackeyGleason/JointStage4.lean#L127)
- `EffectiveMackeyGleason.Joint.rows4_112` [JointStage4.lean:147](EffectiveMackeyGleason/JointStage4.lean#L147)
- `EffectiveMackeyGleason.Joint.rows4_128` [JointStage4.lean:167](EffectiveMackeyGleason/JointStage4.lean#L167)
- `EffectiveMackeyGleason.Joint.rows4_144` [JointStage4.lean:187](EffectiveMackeyGleason/JointStage4.lean#L187)
- `EffectiveMackeyGleason.Joint.rows4_160` [JointStage4.lean:207](EffectiveMackeyGleason/JointStage4.lean#L207)
- `EffectiveMackeyGleason.Joint.rows4_176` [JointStage4.lean:227](EffectiveMackeyGleason/JointStage4.lean#L227)
- `EffectiveMackeyGleason.Joint.rows4_192` [JointStage4.lean:247](EffectiveMackeyGleason/JointStage4.lean#L247)
- `EffectiveMackeyGleason.Joint.rows4_208` [JointStage4.lean:267](EffectiveMackeyGleason/JointStage4.lean#L267)
- `EffectiveMackeyGleason.Joint.rows4_224` [JointStage4.lean:287](EffectiveMackeyGleason/JointStage4.lean#L287)
- `EffectiveMackeyGleason.Joint.rows4_240` [JointStage4.lean:307](EffectiveMackeyGleason/JointStage4.lean#L307)
- `EffectiveMackeyGleason.Joint.rows4_256` [JointStage4.lean:327](EffectiveMackeyGleason/JointStage4.lean#L327)
- `EffectiveMackeyGleason.Joint.rows4_272` [JointStage4.lean:347](EffectiveMackeyGleason/JointStage4.lean#L347)
- `EffectiveMackeyGleason.Joint.rows4_288` [JointStage4.lean:367](EffectiveMackeyGleason/JointStage4.lean#L367)
- `EffectiveMackeyGleason.Joint.rows4_304` [JointStage4.lean:387](EffectiveMackeyGleason/JointStage4.lean#L387)
- `EffectiveMackeyGleason.Joint.rows4_320` [JointStage4.lean:407](EffectiveMackeyGleason/JointStage4.lean#L407)
- `EffectiveMackeyGleason.Joint.rows4_336` [JointStage4.lean:427](EffectiveMackeyGleason/JointStage4.lean#L427)
- `EffectiveMackeyGleason.Joint.rows4_352` [JointStage4.lean:447](EffectiveMackeyGleason/JointStage4.lean#L447)
- `EffectiveMackeyGleason.Joint.rows4_368` [JointStage4.lean:467](EffectiveMackeyGleason/JointStage4.lean#L467)
- `EffectiveMackeyGleason.Joint.rows4_384` [JointStage4.lean:487](EffectiveMackeyGleason/JointStage4.lean#L487)
- `EffectiveMackeyGleason.Joint.rows4_400` [JointStage4.lean:507](EffectiveMackeyGleason/JointStage4.lean#L507)
- `EffectiveMackeyGleason.Joint.rows4_416` [JointStage4.lean:527](EffectiveMackeyGleason/JointStage4.lean#L527)
- `EffectiveMackeyGleason.Joint.rows4_432` [JointStage4.lean:547](EffectiveMackeyGleason/JointStage4.lean#L547)
- `EffectiveMackeyGleason.Joint.rows4_448` [JointStage4.lean:567](EffectiveMackeyGleason/JointStage4.lean#L567)
- `EffectiveMackeyGleason.Joint.rows4_464` [JointStage4.lean:587](EffectiveMackeyGleason/JointStage4.lean#L587)
- `EffectiveMackeyGleason.Joint.rows4_480` [JointStage4.lean:607](EffectiveMackeyGleason/JointStage4.lean#L607)
- `EffectiveMackeyGleason.Joint.rows4_496` [JointStage4.lean:627](EffectiveMackeyGleason/JointStage4.lean#L627)
- `EffectiveMackeyGleason.Joint.stage4` [JointStage4.lean:646](EffectiveMackeyGleason/JointStage4.lean#L646)

**JointStage5 (33)**

- `EffectiveMackeyGleason.Joint.rows5_0` [JointStage5.lean:7](EffectiveMackeyGleason/JointStage5.lean#L7)
- `EffectiveMackeyGleason.Joint.rows5_16` [JointStage5.lean:27](EffectiveMackeyGleason/JointStage5.lean#L27)
- `EffectiveMackeyGleason.Joint.rows5_32` [JointStage5.lean:47](EffectiveMackeyGleason/JointStage5.lean#L47)
- `EffectiveMackeyGleason.Joint.rows5_48` [JointStage5.lean:67](EffectiveMackeyGleason/JointStage5.lean#L67)
- `EffectiveMackeyGleason.Joint.rows5_64` [JointStage5.lean:87](EffectiveMackeyGleason/JointStage5.lean#L87)
- `EffectiveMackeyGleason.Joint.rows5_80` [JointStage5.lean:107](EffectiveMackeyGleason/JointStage5.lean#L107)
- `EffectiveMackeyGleason.Joint.rows5_96` [JointStage5.lean:127](EffectiveMackeyGleason/JointStage5.lean#L127)
- `EffectiveMackeyGleason.Joint.rows5_112` [JointStage5.lean:147](EffectiveMackeyGleason/JointStage5.lean#L147)
- `EffectiveMackeyGleason.Joint.rows5_128` [JointStage5.lean:167](EffectiveMackeyGleason/JointStage5.lean#L167)
- `EffectiveMackeyGleason.Joint.rows5_144` [JointStage5.lean:187](EffectiveMackeyGleason/JointStage5.lean#L187)
- `EffectiveMackeyGleason.Joint.rows5_160` [JointStage5.lean:207](EffectiveMackeyGleason/JointStage5.lean#L207)
- `EffectiveMackeyGleason.Joint.rows5_176` [JointStage5.lean:227](EffectiveMackeyGleason/JointStage5.lean#L227)
- `EffectiveMackeyGleason.Joint.rows5_192` [JointStage5.lean:247](EffectiveMackeyGleason/JointStage5.lean#L247)
- `EffectiveMackeyGleason.Joint.rows5_208` [JointStage5.lean:267](EffectiveMackeyGleason/JointStage5.lean#L267)
- `EffectiveMackeyGleason.Joint.rows5_224` [JointStage5.lean:287](EffectiveMackeyGleason/JointStage5.lean#L287)
- `EffectiveMackeyGleason.Joint.rows5_240` [JointStage5.lean:307](EffectiveMackeyGleason/JointStage5.lean#L307)
- `EffectiveMackeyGleason.Joint.rows5_256` [JointStage5.lean:327](EffectiveMackeyGleason/JointStage5.lean#L327)
- `EffectiveMackeyGleason.Joint.rows5_272` [JointStage5.lean:347](EffectiveMackeyGleason/JointStage5.lean#L347)
- `EffectiveMackeyGleason.Joint.rows5_288` [JointStage5.lean:367](EffectiveMackeyGleason/JointStage5.lean#L367)
- `EffectiveMackeyGleason.Joint.rows5_304` [JointStage5.lean:387](EffectiveMackeyGleason/JointStage5.lean#L387)
- `EffectiveMackeyGleason.Joint.rows5_320` [JointStage5.lean:407](EffectiveMackeyGleason/JointStage5.lean#L407)
- `EffectiveMackeyGleason.Joint.rows5_336` [JointStage5.lean:427](EffectiveMackeyGleason/JointStage5.lean#L427)
- `EffectiveMackeyGleason.Joint.rows5_352` [JointStage5.lean:447](EffectiveMackeyGleason/JointStage5.lean#L447)
- `EffectiveMackeyGleason.Joint.rows5_368` [JointStage5.lean:467](EffectiveMackeyGleason/JointStage5.lean#L467)
- `EffectiveMackeyGleason.Joint.rows5_384` [JointStage5.lean:487](EffectiveMackeyGleason/JointStage5.lean#L487)
- `EffectiveMackeyGleason.Joint.rows5_400` [JointStage5.lean:507](EffectiveMackeyGleason/JointStage5.lean#L507)
- `EffectiveMackeyGleason.Joint.rows5_416` [JointStage5.lean:527](EffectiveMackeyGleason/JointStage5.lean#L527)
- `EffectiveMackeyGleason.Joint.rows5_432` [JointStage5.lean:547](EffectiveMackeyGleason/JointStage5.lean#L547)
- `EffectiveMackeyGleason.Joint.rows5_448` [JointStage5.lean:567](EffectiveMackeyGleason/JointStage5.lean#L567)
- `EffectiveMackeyGleason.Joint.rows5_464` [JointStage5.lean:587](EffectiveMackeyGleason/JointStage5.lean#L587)
- `EffectiveMackeyGleason.Joint.rows5_480` [JointStage5.lean:607](EffectiveMackeyGleason/JointStage5.lean#L607)
- `EffectiveMackeyGleason.Joint.rows5_496` [JointStage5.lean:627](EffectiveMackeyGleason/JointStage5.lean#L627)
- `EffectiveMackeyGleason.Joint.stage5` [JointStage5.lean:646](EffectiveMackeyGleason/JointStage5.lean#L646)

**JointStage6 (33)**

- `EffectiveMackeyGleason.Joint.rows6_0` [JointStage6.lean:7](EffectiveMackeyGleason/JointStage6.lean#L7)
- `EffectiveMackeyGleason.Joint.rows6_16` [JointStage6.lean:27](EffectiveMackeyGleason/JointStage6.lean#L27)
- `EffectiveMackeyGleason.Joint.rows6_32` [JointStage6.lean:47](EffectiveMackeyGleason/JointStage6.lean#L47)
- `EffectiveMackeyGleason.Joint.rows6_48` [JointStage6.lean:67](EffectiveMackeyGleason/JointStage6.lean#L67)
- `EffectiveMackeyGleason.Joint.rows6_64` [JointStage6.lean:87](EffectiveMackeyGleason/JointStage6.lean#L87)
- `EffectiveMackeyGleason.Joint.rows6_80` [JointStage6.lean:107](EffectiveMackeyGleason/JointStage6.lean#L107)
- `EffectiveMackeyGleason.Joint.rows6_96` [JointStage6.lean:127](EffectiveMackeyGleason/JointStage6.lean#L127)
- `EffectiveMackeyGleason.Joint.rows6_112` [JointStage6.lean:147](EffectiveMackeyGleason/JointStage6.lean#L147)
- `EffectiveMackeyGleason.Joint.rows6_128` [JointStage6.lean:167](EffectiveMackeyGleason/JointStage6.lean#L167)
- `EffectiveMackeyGleason.Joint.rows6_144` [JointStage6.lean:187](EffectiveMackeyGleason/JointStage6.lean#L187)
- `EffectiveMackeyGleason.Joint.rows6_160` [JointStage6.lean:207](EffectiveMackeyGleason/JointStage6.lean#L207)
- `EffectiveMackeyGleason.Joint.rows6_176` [JointStage6.lean:227](EffectiveMackeyGleason/JointStage6.lean#L227)
- `EffectiveMackeyGleason.Joint.rows6_192` [JointStage6.lean:247](EffectiveMackeyGleason/JointStage6.lean#L247)
- `EffectiveMackeyGleason.Joint.rows6_208` [JointStage6.lean:267](EffectiveMackeyGleason/JointStage6.lean#L267)
- `EffectiveMackeyGleason.Joint.rows6_224` [JointStage6.lean:287](EffectiveMackeyGleason/JointStage6.lean#L287)
- `EffectiveMackeyGleason.Joint.rows6_240` [JointStage6.lean:307](EffectiveMackeyGleason/JointStage6.lean#L307)
- `EffectiveMackeyGleason.Joint.rows6_256` [JointStage6.lean:327](EffectiveMackeyGleason/JointStage6.lean#L327)
- `EffectiveMackeyGleason.Joint.rows6_272` [JointStage6.lean:347](EffectiveMackeyGleason/JointStage6.lean#L347)
- `EffectiveMackeyGleason.Joint.rows6_288` [JointStage6.lean:367](EffectiveMackeyGleason/JointStage6.lean#L367)
- `EffectiveMackeyGleason.Joint.rows6_304` [JointStage6.lean:387](EffectiveMackeyGleason/JointStage6.lean#L387)
- `EffectiveMackeyGleason.Joint.rows6_320` [JointStage6.lean:407](EffectiveMackeyGleason/JointStage6.lean#L407)
- `EffectiveMackeyGleason.Joint.rows6_336` [JointStage6.lean:427](EffectiveMackeyGleason/JointStage6.lean#L427)
- `EffectiveMackeyGleason.Joint.rows6_352` [JointStage6.lean:447](EffectiveMackeyGleason/JointStage6.lean#L447)
- `EffectiveMackeyGleason.Joint.rows6_368` [JointStage6.lean:467](EffectiveMackeyGleason/JointStage6.lean#L467)
- `EffectiveMackeyGleason.Joint.rows6_384` [JointStage6.lean:487](EffectiveMackeyGleason/JointStage6.lean#L487)
- `EffectiveMackeyGleason.Joint.rows6_400` [JointStage6.lean:507](EffectiveMackeyGleason/JointStage6.lean#L507)
- `EffectiveMackeyGleason.Joint.rows6_416` [JointStage6.lean:527](EffectiveMackeyGleason/JointStage6.lean#L527)
- `EffectiveMackeyGleason.Joint.rows6_432` [JointStage6.lean:547](EffectiveMackeyGleason/JointStage6.lean#L547)
- `EffectiveMackeyGleason.Joint.rows6_448` [JointStage6.lean:567](EffectiveMackeyGleason/JointStage6.lean#L567)
- `EffectiveMackeyGleason.Joint.rows6_464` [JointStage6.lean:587](EffectiveMackeyGleason/JointStage6.lean#L587)
- `EffectiveMackeyGleason.Joint.rows6_480` [JointStage6.lean:607](EffectiveMackeyGleason/JointStage6.lean#L607)
- `EffectiveMackeyGleason.Joint.rows6_496` [JointStage6.lean:627](EffectiveMackeyGleason/JointStage6.lean#L627)
- `EffectiveMackeyGleason.Joint.stage6` [JointStage6.lean:646](EffectiveMackeyGleason/JointStage6.lean#L646)

**JointStage7 (33)**

- `EffectiveMackeyGleason.Joint.rows7_0` [JointStage7.lean:7](EffectiveMackeyGleason/JointStage7.lean#L7)
- `EffectiveMackeyGleason.Joint.rows7_16` [JointStage7.lean:27](EffectiveMackeyGleason/JointStage7.lean#L27)
- `EffectiveMackeyGleason.Joint.rows7_32` [JointStage7.lean:47](EffectiveMackeyGleason/JointStage7.lean#L47)
- `EffectiveMackeyGleason.Joint.rows7_48` [JointStage7.lean:67](EffectiveMackeyGleason/JointStage7.lean#L67)
- `EffectiveMackeyGleason.Joint.rows7_64` [JointStage7.lean:87](EffectiveMackeyGleason/JointStage7.lean#L87)
- `EffectiveMackeyGleason.Joint.rows7_80` [JointStage7.lean:107](EffectiveMackeyGleason/JointStage7.lean#L107)
- `EffectiveMackeyGleason.Joint.rows7_96` [JointStage7.lean:127](EffectiveMackeyGleason/JointStage7.lean#L127)
- `EffectiveMackeyGleason.Joint.rows7_112` [JointStage7.lean:147](EffectiveMackeyGleason/JointStage7.lean#L147)
- `EffectiveMackeyGleason.Joint.rows7_128` [JointStage7.lean:167](EffectiveMackeyGleason/JointStage7.lean#L167)
- `EffectiveMackeyGleason.Joint.rows7_144` [JointStage7.lean:187](EffectiveMackeyGleason/JointStage7.lean#L187)
- `EffectiveMackeyGleason.Joint.rows7_160` [JointStage7.lean:207](EffectiveMackeyGleason/JointStage7.lean#L207)
- `EffectiveMackeyGleason.Joint.rows7_176` [JointStage7.lean:227](EffectiveMackeyGleason/JointStage7.lean#L227)
- `EffectiveMackeyGleason.Joint.rows7_192` [JointStage7.lean:247](EffectiveMackeyGleason/JointStage7.lean#L247)
- `EffectiveMackeyGleason.Joint.rows7_208` [JointStage7.lean:267](EffectiveMackeyGleason/JointStage7.lean#L267)
- `EffectiveMackeyGleason.Joint.rows7_224` [JointStage7.lean:287](EffectiveMackeyGleason/JointStage7.lean#L287)
- `EffectiveMackeyGleason.Joint.rows7_240` [JointStage7.lean:307](EffectiveMackeyGleason/JointStage7.lean#L307)
- `EffectiveMackeyGleason.Joint.rows7_256` [JointStage7.lean:327](EffectiveMackeyGleason/JointStage7.lean#L327)
- `EffectiveMackeyGleason.Joint.rows7_272` [JointStage7.lean:347](EffectiveMackeyGleason/JointStage7.lean#L347)
- `EffectiveMackeyGleason.Joint.rows7_288` [JointStage7.lean:367](EffectiveMackeyGleason/JointStage7.lean#L367)
- `EffectiveMackeyGleason.Joint.rows7_304` [JointStage7.lean:387](EffectiveMackeyGleason/JointStage7.lean#L387)
- `EffectiveMackeyGleason.Joint.rows7_320` [JointStage7.lean:407](EffectiveMackeyGleason/JointStage7.lean#L407)
- `EffectiveMackeyGleason.Joint.rows7_336` [JointStage7.lean:427](EffectiveMackeyGleason/JointStage7.lean#L427)
- `EffectiveMackeyGleason.Joint.rows7_352` [JointStage7.lean:447](EffectiveMackeyGleason/JointStage7.lean#L447)
- `EffectiveMackeyGleason.Joint.rows7_368` [JointStage7.lean:467](EffectiveMackeyGleason/JointStage7.lean#L467)
- `EffectiveMackeyGleason.Joint.rows7_384` [JointStage7.lean:487](EffectiveMackeyGleason/JointStage7.lean#L487)
- `EffectiveMackeyGleason.Joint.rows7_400` [JointStage7.lean:507](EffectiveMackeyGleason/JointStage7.lean#L507)
- `EffectiveMackeyGleason.Joint.rows7_416` [JointStage7.lean:527](EffectiveMackeyGleason/JointStage7.lean#L527)
- `EffectiveMackeyGleason.Joint.rows7_432` [JointStage7.lean:547](EffectiveMackeyGleason/JointStage7.lean#L547)
- `EffectiveMackeyGleason.Joint.rows7_448` [JointStage7.lean:567](EffectiveMackeyGleason/JointStage7.lean#L567)
- `EffectiveMackeyGleason.Joint.rows7_464` [JointStage7.lean:587](EffectiveMackeyGleason/JointStage7.lean#L587)
- `EffectiveMackeyGleason.Joint.rows7_480` [JointStage7.lean:607](EffectiveMackeyGleason/JointStage7.lean#L607)
- `EffectiveMackeyGleason.Joint.rows7_496` [JointStage7.lean:627](EffectiveMackeyGleason/JointStage7.lean#L627)
- `EffectiveMackeyGleason.Joint.stage7` [JointStage7.lean:646](EffectiveMackeyGleason/JointStage7.lean#L646)

**JointStrip (7)**

- `EffectiveMackeyGleason.Joint.mix_mono` [JointStrip.lean:15](EffectiveMackeyGleason/JointStrip.lean#L15)
- `EffectiveMackeyGleason.Joint.mix_zero` [JointStrip.lean:19](EffectiveMackeyGleason/JointStrip.lean#L19)
- `EffectiveMackeyGleason.Joint.mix_one` [JointStrip.lean:20](EffectiveMackeyGleason/JointStrip.lean#L20)
- `EffectiveMackeyGleason.Joint.lower_triangle` [JointStrip.lean:22](EffectiveMackeyGleason/JointStrip.lean#L22)
- `EffectiveMackeyGleason.Joint.upper_triangle` [JointStrip.lean:29](EffectiveMackeyGleason/JointStrip.lean#L29)
- `EffectiveMackeyGleason.Joint.strip_mix` [JointStrip.lean:36](EffectiveMackeyGleason/JointStrip.lean#L36)
- `EffectiveMackeyGleason.Joint.strip_roof` [JointStrip.lean:61](EffectiveMackeyGleason/JointStrip.lean#L61)

**JointTails (2)**

- `EffectiveMackeyGleason.Joint.sample_le` [JointTails.lean:11](EffectiveMackeyGleason/JointTails.lean#L11)
- `EffectiveMackeyGleason.Joint.sampled_contraction` [JointTails.lean:58](EffectiveMackeyGleason/JointTails.lean#L58)

**Jordan (16)**

- `EMG.Jordan.Layers.compare` [Jordan.lean:20](EffectiveMackeyGleason/Jordan.lean#L20)
- `EMG.Jordan.addError` [Jordan.lean:36](EffectiveMackeyGleason/Jordan.lean#L36)
- `EMG.Jordan.bridge` [Jordan.lean:41](EffectiveMackeyGleason/Jordan.lean#L41)
- `EMG.Jordan.PlaneCover.defect` [Jordan.lean:66](EffectiveMackeyGleason/Jordan.lean#L66)
- `EMG.Jordan.PlaneCover.quasi` [Jordan.lean:78](EffectiveMackeyGleason/Jordan.lean#L78)
- `EMG.Jordan.PlaneCover.merge` [Jordan.lean:82](EffectiveMackeyGleason/Jordan.lean#L82)
- `EMG.Jordan.PlaneCover.fixedFit` [Jordan.lean:90](EffectiveMackeyGleason/Jordan.lean#L90)
- `EMG.Jordan.AlbertCover.compare` [Jordan.lean:132](EffectiveMackeyGleason/Jordan.lean#L132)
- `EMG.Jordan.AlbertCover.fit` [Jordan.lean:152](EffectiveMackeyGleason/Jordan.lean#L152)
- `EMG.Jordan.centralFit` [Jordan.lean:171](EffectiveMackeyGleason/Jordan.lean#L171)
- `EMG.Jordan.planeCost` [Jordan.lean:188](EffectiveMackeyGleason/Jordan.lean#L188)
- `EMG.Jordan.exceptionalU` [Jordan.lean:190](EffectiveMackeyGleason/Jordan.lean#L190)
- `EMG.Jordan.exceptionalB` [Jordan.lean:191](EffectiveMackeyGleason/Jordan.lean#L191)
- `EMG.Jordan.jordanU` [Jordan.lean:192](EffectiveMackeyGleason/Jordan.lean#L192)
- `EMG.Jordan.jordanB` [Jordan.lean:194](EffectiveMackeyGleason/Jordan.lean#L194)
- `EMG.Jordan.reduction` [Jordan.lean:197](EffectiveMackeyGleason/Jordan.lean#L197)

**Lifts (11)**

- `EMG.RegularGraph.expand_sum` [Lifts.lean:24](EffectiveMackeyGleason/Lifts.lean#L24)
- `EMG.RegularGraph.double_entry` [Lifts.lean:36](EffectiveMackeyGleason/Lifts.lean#L36)
- `EMG.RegularGraph.double_simple` [Lifts.lean:41](EffectiveMackeyGleason/Lifts.lean#L41)
- `EMG.RegularGraph.double_regular` [Lifts.lean:49](EffectiveMackeyGleason/Lifts.lean#L49)
- `EMG.RegularGraph.energy_pair` [Lifts.lean:69](EffectiveMackeyGleason/Lifts.lean#L69)
- `EMG.RegularGraph.adjacency_pair` [Lifts.lean:77](EffectiveMackeyGleason/Lifts.lean#L77)
- `EMG.RegularGraph.double_upper` [Lifts.lean:89](EffectiveMackeyGleason/Lifts.lean#L89)
- `EMG.RegularGraph.complete_upper` [Lifts.lean:98](EffectiveMackeyGleason/Lifts.lean#L98)
- `EMG.RegularGraph.construct` [Lifts.lean:105](EffectiveMackeyGleason/Lifts.lean#L105)
- `EMG.RegularGraph.family_of_signings` [Lifts.lean:114](EffectiveMackeyGleason/Lifts.lean#L114)
- `EMG.RegularGraph.boolean_correction` [Lifts.lean:119](EffectiveMackeyGleason/Lifts.lean#L119)

**Linearization (5)**

- `EMG.linearize` [Linearization.lean:15](EffectiveMackeyGleason/Linearization.lean#L15)
- `EMG.continuous_fit` [Linearization.lean:72](EffectiveMackeyGleason/Linearization.lean#L72)
- `EMG.row_cost` [Linearization.lean:98](EffectiveMackeyGleason/Linearization.lean#L98)
- `EMG.graph_balance` [Linearization.lean:122](EffectiveMackeyGleason/Linearization.lean#L122)
- `EMG.graph_kzero` [Linearization.lean:146](EffectiveMackeyGleason/Linearization.lean#L146)

**MackeyGleason (6)**

- `EMG.Operator.no_two` [MackeyGleason.lean:33](EffectiveMackeyGleason/MackeyGleason.lean#L33)
- `EMG.Operator.pair_fits` [MackeyGleason.lean:98](EffectiveMackeyGleason/MackeyGleason.lean#L98)
- `EMG.Operator.estimate_of_conclusion` [MackeyGleason.lean:145](EffectiveMackeyGleason/MackeyGleason.lean#L145)
- `EMG.Operator.unrestricted_of_reduction` [MackeyGleason.lean:152](EffectiveMackeyGleason/MackeyGleason.lean#L152)
- `EMG.Operator.local_borel_of_reduction` [MackeyGleason.lean:159](EffectiveMackeyGleason/MackeyGleason.lean#L159)
- `EMG.Operator.proper_estimate` [MackeyGleason.lean:166](EffectiveMackeyGleason/MackeyGleason.lean#L166)

**Main (9)**

- `EMG.split_input` [Main.lean:25](EffectiveMackeyGleason/Main.lean#L25)
- `EMG.quantitative_lift` [Main.lean:41](EffectiveMackeyGleason/Main.lean#L41)
- `EMG.capacity_eq` [Main.lean:55](EffectiveMackeyGleason/Main.lean#L55)
- `EMG.linear_constant` [Main.lean:60](EffectiveMackeyGleason/Main.lean#L60)
- `EMG.dual_assembly` [Main.lean:67](EffectiveMackeyGleason/Main.lean#L67)
- `EMG.global_bound` [Main.lean:78](EffectiveMackeyGleason/Main.lean#L78)
- `EMG.infinite_bound_dual` [Main.lean:83](EffectiveMackeyGleason/Main.lean#L83)
- `EMG.uniform_lift` [Main.lean:93](EffectiveMackeyGleason/Main.lean#L93)
- `EMG.uniform_equivalence` [Main.lean:97](EffectiveMackeyGleason/Main.lean#L97)

**Matching (28)**

- `EffectiveMackeyGleason.Matching.mate_twice` [Matching.lean:12](EffectiveMackeyGleason/Matching.lean#L12)
- `EffectiveMackeyGleason.Matching.fixed_unique` [Matching.lean:15](EffectiveMackeyGleason/Matching.lean#L15)
- `EffectiveMackeyGleason.Matching.weight_pos` [Matching.lean:28](EffectiveMackeyGleason/Matching.lean#L28)
- `EffectiveMackeyGleason.Matching.total_weight` [Matching.lean:32](EffectiveMackeyGleason/Matching.lean#L32)
- `EffectiveMackeyGleason.Matching.prob_nonneg` [Matching.lean:40](EffectiveMackeyGleason/Matching.lean#L40)
- `EffectiveMackeyGleason.Matching.prob_perm` [Matching.lean:47](EffectiveMackeyGleason/Matching.lean#L47)
- `EffectiveMackeyGleason.Matching.row_sum` [Matching.lean:61](EffectiveMackeyGleason/Matching.lean#L61)
- `EffectiveMackeyGleason.Matching.diagonal_sum` [Matching.lean:67](EffectiveMackeyGleason/Matching.lean#L67)
- `EffectiveMackeyGleason.Matching.diagonal_bound` [Matching.lean:82](EffectiveMackeyGleason/Matching.lean#L82)
- `EffectiveMackeyGleason.Matching.off_equal` [Matching.lean:90](EffectiveMackeyGleason/Matching.lean#L90)
- `EffectiveMackeyGleason.Matching.prob_bound_degree` [Matching.lean:94](EffectiveMackeyGleason/Matching.lean#L94)
- `EffectiveMackeyGleason.Matching.prob_bound` [Matching.lean:108](EffectiveMackeyGleason/Matching.lean#L108)
- `EffectiveMackeyGleason.Matching.average_entry` [Matching.lean:111](EffectiveMackeyGleason/Matching.lean#L111)
- `EffectiveMackeyGleason.Matching.centered_row` [Matching.lean:119](EffectiveMackeyGleason/Matching.lean#L119)
- `EffectiveMackeyGleason.Matching.random_matching_degree` [Matching.lean:140](EffectiveMackeyGleason/Matching.lean#L140)
- `EffectiveMackeyGleason.Matching.random_matching` [Matching.lean:167](EffectiveMackeyGleason/Matching.lean#L167)
- `EffectiveMackeyGleason.Matching.sign_average` [Matching.lean:183](EffectiveMackeyGleason/Matching.lean#L183)
- `EffectiveMackeyGleason.Matching.tag_mate` [Matching.lean:206](EffectiveMackeyGleason/Matching.lean#L206)
- `EffectiveMackeyGleason.Matching.tag_eq` [Matching.lean:210](EffectiveMackeyGleason/Matching.lean#L210)
- `EffectiveMackeyGleason.Matching.signs_cancel` [Matching.lean:233](EffectiveMackeyGleason/Matching.lean#L233)
- `EffectiveMackeyGleason.Matching.signed_matching_degree` [Matching.lean:259](EffectiveMackeyGleason/Matching.lean#L259)
- `EffectiveMackeyGleason.Matching.signed_matching` [Matching.lean:281](EffectiveMackeyGleason/Matching.lean#L281)
- `EffectiveMackeyGleason.Matching.tail_offset` [Matching.lean:292](EffectiveMackeyGleason/Matching.lean#L292)
- `EffectiveMackeyGleason.Matching.trace_quadratic` [Matching.lean:304](EffectiveMackeyGleason/Matching.lean#L304)
- `EffectiveMackeyGleason.Matching.signed_involution` [Matching.lean:318](EffectiveMackeyGleason/Matching.lean#L318)
- `EffectiveMackeyGleason.Matching.off_uniform` [Matching.lean:335](EffectiveMackeyGleason/Matching.lean#L335)
- `EffectiveMackeyGleason.Matching.off_sum` [Matching.lean:342](EffectiveMackeyGleason/Matching.lean#L342)
- `EffectiveMackeyGleason.Matching.bias_bound` [Matching.lean:355](EffectiveMackeyGleason/Matching.lean#L355)

**MatrixCut (5)**

- `EMG.MatrixCut.weight` [MatrixCut.lean:10](EffectiveMackeyGleason/MatrixCut.lean#L10)
- `EMG.MatrixCut.identify` [MatrixCut.lean:22](EffectiveMackeyGleason/MatrixCut.lean#L22)
- `EMG.MatrixCut.trace_mean` [MatrixCut.lean:28](EffectiveMackeyGleason/MatrixCut.lean#L28)
- `EMG.MatrixCut.rotate_projection` [MatrixCut.lean:38](EffectiveMackeyGleason/MatrixCut.lean#L38)
- `EMG.MatrixCut.common` [MatrixCut.lean:51](EffectiveMackeyGleason/MatrixCut.lean#L51)

**MatrixMatching (8)**

- `EffectiveMackeyGleason.Matching.cell_mul` [MatrixMatching.lean:13](EffectiveMackeyGleason/MatrixMatching.lean#L13)
- `EffectiveMackeyGleason.Matching.cell_trace` [MatrixMatching.lean:17](EffectiveMackeyGleason/MatrixMatching.lean#L17)
- `EffectiveMackeyGleason.Matching.symmetry_sq` [MatrixMatching.lean:25](EffectiveMackeyGleason/MatrixMatching.lean#L25)
- `EffectiveMackeyGleason.Matching.symmetry_star` [MatrixMatching.lean:39](EffectiveMackeyGleason/MatrixMatching.lean#L39)
- `EffectiveMackeyGleason.Matching.matching_trace_degree` [MatrixMatching.lean:59](EffectiveMackeyGleason/MatrixMatching.lean#L59)
- `EffectiveMackeyGleason.Matching.matching_trace` [MatrixMatching.lean:92](EffectiveMackeyGleason/MatrixMatching.lean#L92)
- `EffectiveMackeyGleason.Matching.projection_average_degree` [MatrixMatching.lean:101](EffectiveMackeyGleason/MatrixMatching.lean#L101)
- `EffectiveMackeyGleason.Matching.projection_average` [MatrixMatching.lean:125](EffectiveMackeyGleason/MatrixMatching.lean#L125)

**MatrixNode (3)**

- `EMG.MatrixCut.rotated` [MatrixNode.lean:12](EffectiveMackeyGleason/MatrixNode.lean#L12)
- `EMG.MatrixCut.realize` [MatrixNode.lean:19](EffectiveMackeyGleason/MatrixNode.lean#L19)
- `EMG.MatrixCut.matrix_compression` [MatrixNode.lean:62](EffectiveMackeyGleason/MatrixNode.lean#L62)

**MatrixSpace (14)**

- `EMG.MatrixSpace.inducing` [MatrixSpace.lean:19](EffectiveMackeyGleason/MatrixSpace.lean#L19)
- `EMG.MatrixSpace.outer_cont` [MatrixSpace.lean:24](EffectiveMackeyGleason/MatrixSpace.lean#L24)
- `EMG.MatrixSpace.compact` [MatrixSpace.lean:30](EffectiveMackeyGleason/MatrixSpace.lean#L30)
- `EMG.MatrixSpace.trace_outer` [MatrixSpace.lean:49](EffectiveMackeyGleason/MatrixSpace.lean#L49)
- `EMG.MatrixSpace.overlap_outer` [MatrixSpace.lean:63](EffectiveMackeyGleason/MatrixSpace.lean#L63)
- `EMG.MatrixSpace.overlap_ket` [MatrixSpace.lean:70](EffectiveMackeyGleason/MatrixSpace.lean#L70)
- `EMG.MatrixSpace.symm` [MatrixSpace.lean:74](EffectiveMackeyGleason/MatrixSpace.lean#L74)
- `EMG.MatrixSpace.range` [MatrixSpace.lean:78](EffectiveMackeyGleason/MatrixSpace.lean#L78)
- `EMG.MatrixSpace.cont` [MatrixSpace.lean:86](EffectiveMackeyGleason/MatrixSpace.lean#L86)
- `EMG.MatrixSpace.normalized` [MatrixSpace.lean:100](EffectiveMackeyGleason/MatrixSpace.lean#L100)
- `EMG.MatrixSpace.overlap` [MatrixSpace.lean:105](EffectiveMackeyGleason/MatrixSpace.lean#L105)
- `EMG.MatrixSpace.projection_error` [MatrixSpace.lean:108](EffectiveMackeyGleason/MatrixSpace.lean#L108)
- `EMG.MatrixSpace.unit` [MatrixSpace.lean:119](EffectiveMackeyGleason/MatrixSpace.lean#L119)
- `EMG.MatrixSpace.chord` [MatrixSpace.lean:136](EffectiveMackeyGleason/MatrixSpace.lean#L136)

**MatrixTrace (41)**

- `EMG.Compression.cutEnergy_nonneg` [MatrixTrace.lean:26](EffectiveMackeyGleason/MatrixTrace.lean#L26)
- `EMG.Compression.cutBlock_hermitian` [MatrixTrace.lean:33](EffectiveMackeyGleason/MatrixTrace.lean#L33)
- `EMG.Compression.hermitian_square_diag` [MatrixTrace.lean:37](EffectiveMackeyGleason/MatrixTrace.lean#L37)
- `EMG.Compression.cutSide_sum` [MatrixTrace.lean:44](EffectiveMackeyGleason/MatrixTrace.lean#L44)
- `EMG.Compression.cutSide_split` [MatrixTrace.lean:49](EffectiveMackeyGleason/MatrixTrace.lean#L49)
- `EMG.Compression.cutSide_card` [MatrixTrace.lean:56](EffectiveMackeyGleason/MatrixTrace.lean#L56)
- `EMG.Compression.cutWeight_sum` [MatrixTrace.lean:61](EffectiveMackeyGleason/MatrixTrace.lean#L61)
- `EMG.Compression.cutBlock_trace` [MatrixTrace.lean:66](EffectiveMackeyGleason/MatrixTrace.lean#L66)
- `EMG.Compression.cutBlock_defect` [MatrixTrace.lean:71](EffectiveMackeyGleason/MatrixTrace.lean#L71)
- `EMG.Compression.cutEnergy_sum` [MatrixTrace.lean:83](EffectiveMackeyGleason/MatrixTrace.lean#L83)
- `EMG.Compression.cutBlock_energy` [MatrixTrace.lean:94](EffectiveMackeyGleason/MatrixTrace.lean#L94)
- `EMG.Compression.spectral_trace` [MatrixTrace.lean:108](EffectiveMackeyGleason/MatrixTrace.lean#L108)
- `EMG.Compression.spectral_square_diag` [MatrixTrace.lean:116](EffectiveMackeyGleason/MatrixTrace.lean#L116)
- `EMG.Compression.spectral_square` [MatrixTrace.lean:128](EffectiveMackeyGleason/MatrixTrace.lean#L128)
- `EMG.Compression.projection_trace_rank` [MatrixTrace.lean:136](EffectiveMackeyGleason/MatrixTrace.lean#L136)
- `EMG.Compression.projection_psd` [MatrixTrace.lean:153](EffectiveMackeyGleason/MatrixTrace.lean#L153)
- `EMG.Compression.complement_idempotent` [MatrixTrace.lean:157](EffectiveMackeyGleason/MatrixTrace.lean#L157)
- `EMG.Compression.cutBlock_rank` [MatrixTrace.lean:160](EffectiveMackeyGleason/MatrixTrace.lean#L160)
- `EMG.Compression.cutBlock_complement` [MatrixTrace.lean:173](EffectiveMackeyGleason/MatrixTrace.lean#L173)
- `EMG.Compression.spectral_complement` [MatrixTrace.lean:178](EffectiveMackeyGleason/MatrixTrace.lean#L178)
- `EMG.Compression.spectral_complement_rank` [MatrixTrace.lean:187](EffectiveMackeyGleason/MatrixTrace.lean#L187)
- `EMG.Compression.spectral_upper` [MatrixTrace.lean:200](EffectiveMackeyGleason/MatrixTrace.lean#L200)
- `EMG.Compression.spectralTail_antitone` [MatrixTrace.lean:211](EffectiveMackeyGleason/MatrixTrace.lean#L211)
- `EMG.Compression.spectralTail_range` [MatrixTrace.lean:219](EffectiveMackeyGleason/MatrixTrace.lean#L219)
- `EMG.Compression.cutBlock_spectrum` [MatrixTrace.lean:231](EffectiveMackeyGleason/MatrixTrace.lean#L231)
- `EMG.Compression.matrixMean_range` [MatrixTrace.lean:240](EffectiveMackeyGleason/MatrixTrace.lean#L240)
- `EMG.Compression.tail_rank` [MatrixTrace.lean:246](EffectiveMackeyGleason/MatrixTrace.lean#L246)
- `EMG.Compression.tail_complement_rank` [MatrixTrace.lean:256](EffectiveMackeyGleason/MatrixTrace.lean#L256)
- `EMG.Compression.cutSide_pos` [MatrixTrace.lean:275](EffectiveMackeyGleason/MatrixTrace.lean#L275)
- `EMG.Compression.cut_rank_ratio` [MatrixTrace.lean:282](EffectiveMackeyGleason/MatrixTrace.lean#L282)
- `EMG.Compression.spectralTail_support` [MatrixTrace.lean:290](EffectiveMackeyGleason/MatrixTrace.lean#L290)
- `EMG.Compression.hermitian_diag_norm` [MatrixTrace.lean:313](EffectiveMackeyGleason/MatrixTrace.lean#L313)
- `EMG.Compression.offDiag_row` [MatrixTrace.lean:321](EffectiveMackeyGleason/MatrixTrace.lean#L321)
- `EMG.Compression.offDiag_sum` [MatrixTrace.lean:331](EffectiveMackeyGleason/MatrixTrace.lean#L331)
- `EMG.Compression.diagVariance_eq` [MatrixTrace.lean:340](EffectiveMackeyGleason/MatrixTrace.lean#L340)
- `EMG.Compression.offDiag_variance` [MatrixTrace.lean:353](EffectiveMackeyGleason/MatrixTrace.lean#L353)
- `EMG.Compression.cutProj_hermitian` [MatrixTrace.lean:363](EffectiveMackeyGleason/MatrixTrace.lean#L363)
- `EMG.Compression.cutProj_mul_self` [MatrixTrace.lean:371](EffectiveMackeyGleason/MatrixTrace.lean#L371)
- `EMG.Compression.cutProj_add` [MatrixTrace.lean:380](EffectiveMackeyGleason/MatrixTrace.lean#L380)
- `EMG.Compression.cutProj_apply` [MatrixTrace.lean:388](EffectiveMackeyGleason/MatrixTrace.lean#L388)
- `EMG.Compression.cutEnergy_trace` [MatrixTrace.lean:395](EffectiveMackeyGleason/MatrixTrace.lean#L395)

**MatrixTransport (9)**

- `EMG.MatrixTransport.injective` [MatrixTransport.lean:23](EffectiveMackeyGleason/MatrixTransport.lean#L23)
- `EMG.MatrixTransport.column` [MatrixTransport.lean:32](EffectiveMackeyGleason/MatrixTransport.lean#L32)
- `EMG.MatrixTransport.hs_le` [MatrixTransport.lean:43](EffectiveMackeyGleason/MatrixTransport.lean#L43)
- `EMG.MatrixTransport.hs_inj` [MatrixTransport.lean:56](EffectiveMackeyGleason/MatrixTransport.lean#L56)
- `EMG.MatrixTransport.perfect` [MatrixTransport.lean:72](EffectiveMackeyGleason/MatrixTransport.lean#L72)
- `EMG.MatrixTransport.action` [MatrixTransport.lean:89](EffectiveMackeyGleason/MatrixTransport.lean#L89)
- `EMG.MatrixTransport.dominance` [MatrixTransport.lean:93](EffectiveMackeyGleason/MatrixTransport.lean#L93)
- `EMG.MatrixTransport.transport` [MatrixTransport.lean:110](EffectiveMackeyGleason/MatrixTransport.lean#L110)
- `EMG.MatrixTransport.strict` [MatrixTransport.lean:129](EffectiveMackeyGleason/MatrixTransport.lean#L129)

**MatrixTrials (4)**

- `EMG.Reflected.tails_of_weights` [MatrixTrials.lean:14](EffectiveMackeyGleason/MatrixTrials.lean#L14)
- `EMG.Reflected.distribution` [MatrixTrials.lean:42](EffectiveMackeyGleason/MatrixTrials.lean#L42)
- `EMG.Reflected.cyclic` [MatrixTrials.lean:74](EffectiveMackeyGleason/MatrixTrials.lean#L74)
- `EMG.Reflected.trace_law` [MatrixTrials.lean:80](EffectiveMackeyGleason/MatrixTrials.lean#L80)

**Mirror (42)**

- `EffectiveMackeyGleason.Mirror.power_cube` [Mirror.lean:26](EffectiveMackeyGleason/Mirror.lean#L26)
- `EffectiveMackeyGleason.Mirror.power_le_of_cube` [Mirror.lean:31](EffectiveMackeyGleason/Mirror.lean#L31)
- `EffectiveMackeyGleason.Mirror.power_mix` [Mirror.lean:36](EffectiveMackeyGleason/Mirror.lean#L36)
- `EffectiveMackeyGleason.Mirror.F_antitone` [Mirror.lean:56](EffectiveMackeyGleason/Mirror.lean#L56)
- `EffectiveMackeyGleason.Mirror.affine` [Mirror.lean:83](EffectiveMackeyGleason/Mirror.lean#L83)
- `EffectiveMackeyGleason.Mirror.integral_J` [Mirror.lean:89](EffectiveMackeyGleason/Mirror.lean#L89)
- `EffectiveMackeyGleason.Mirror.envelope_continuous` [Mirror.lean:122](EffectiveMackeyGleason/Mirror.lean#L122)
- `EffectiveMackeyGleason.Mirror.envelope_integral` [Mirror.lean:127](EffectiveMackeyGleason/Mirror.lean#L127)
- `EffectiveMackeyGleason.Mirror.mesh_index` [Mirror.lean:142](EffectiveMackeyGleason/Mirror.lean#L142)
- `EffectiveMackeyGleason.Mirror.F_le_upper` [Mirror.lean:152](EffectiveMackeyGleason/Mirror.lean#L152)
- `EffectiveMackeyGleason.Mirror.envelope_bound` [Mirror.lean:163](EffectiveMackeyGleason/Mirror.lean#L163)
- `EffectiveMackeyGleason.Mirror.grid_envelope` [Mirror.lean:191](EffectiveMackeyGleason/Mirror.lean#L191)
- `EffectiveMackeyGleason.Mirror.h_compl` [Mirror.lean:210](EffectiveMackeyGleason/Mirror.lean#L210)
- `EffectiveMackeyGleason.Mirror.h_nonneg` [Mirror.lean:214](EffectiveMackeyGleason/Mirror.lean#L214)
- `EffectiveMackeyGleason.Mirror.h_le_half` [Mirror.lean:220](EffectiveMackeyGleason/Mirror.lean#L220)
- `EffectiveMackeyGleason.Mirror.h_pair` [Mirror.lean:229](EffectiveMackeyGleason/Mirror.lean#L229)
- `EffectiveMackeyGleason.Mirror.side_facts` [Mirror.lean:247](EffectiveMackeyGleason/Mirror.lean#L247)
- `EffectiveMackeyGleason.Mirror.same_threshold` [Mirror.lean:258](EffectiveMackeyGleason/Mirror.lean#L258)
- `EffectiveMackeyGleason.Mirror.fold_integral` [Mirror.lean:287](EffectiveMackeyGleason/Mirror.lean#L287)
- `EffectiveMackeyGleason.Mirror.Tails.exceptions` [Mirror.lean:318](EffectiveMackeyGleason/Mirror.lean#L318)
- `EffectiveMackeyGleason.Mirror.Tails.mirror` [Mirror.lean:334](EffectiveMackeyGleason/Mirror.lean#L334)
- `EffectiveMackeyGleason.Mirror.Tails.integrable` [Mirror.lean:351](EffectiveMackeyGleason/Mirror.lean#L351)
- `EffectiveMackeyGleason.Mirror.Tails.compare` [Mirror.lean:367](EffectiveMackeyGleason/Mirror.lean#L367)
- `EffectiveMackeyGleason.Mirror.Tails.no_loss` [Mirror.lean:396](EffectiveMackeyGleason/Mirror.lean#L396)
- `EffectiveMackeyGleason.Mirror.supporting_line` [Mirror.lean:410](EffectiveMackeyGleason/Mirror.lean#L410)
- `EffectiveMackeyGleason.Mirror.spectral_contraction` [Mirror.lean:457](EffectiveMackeyGleason/Mirror.lean#L457)
- `EffectiveMackeyGleason.Mirror.anticommutation` [Mirror.lean:483](EffectiveMackeyGleason/Mirror.lean#L483)
- `EffectiveMackeyGleason.Mirror.unitary_reflection` [Mirror.lean:488](EffectiveMackeyGleason/Mirror.lean#L488)
- `EffectiveMackeyGleason.Mirror.flip_on_support` [Mirror.lean:494](EffectiveMackeyGleason/Mirror.lean#L494)
- `EffectiveMackeyGleason.Mirror.h_mono` [Mirror.lean:506](EffectiveMackeyGleason/Mirror.lean#L506)
- `EffectiveMackeyGleason.Mirror.rise_diff` [Mirror.lean:513](EffectiveMackeyGleason/Mirror.lean#L513)
- `EffectiveMackeyGleason.Mirror.Tails.right_grid` [Mirror.lean:531](EffectiveMackeyGleason/Mirror.lean#L531)
- `EffectiveMackeyGleason.Mirror.small_mass` [Mirror.lean:583](EffectiveMackeyGleason/Mirror.lean#L583)
- `EffectiveMackeyGleason.Mirror.sampled_contraction` [Mirror.lean:599](EffectiveMackeyGleason/Mirror.lean#L599)
- `EffectiveMackeyGleason.Mirror.Tails.mean` [Mirror.lean:618](EffectiveMackeyGleason/Mirror.lean#L618)
- `EffectiveMackeyGleason.Mirror.Tails.moment_eq` [Mirror.lean:629](EffectiveMackeyGleason/Mirror.lean#L629)
- `EffectiveMackeyGleason.Mirror.trace_defect` [Mirror.lean:645](EffectiveMackeyGleason/Mirror.lean#L645)
- `EffectiveMackeyGleason.Mirror.centered_trace` [Mirror.lean:658](EffectiveMackeyGleason/Mirror.lean#L658)
- `EffectiveMackeyGleason.Mirror.pinched_second` [Mirror.lean:668](EffectiveMackeyGleason/Mirror.lean#L668)
- `EffectiveMackeyGleason.Mirror.operator_moment` [Mirror.lean:684](EffectiveMackeyGleason/Mirror.lean#L684)
- `EffectiveMackeyGleason.Mirror.reflected_trace` [Mirror.lean:692](EffectiveMackeyGleason/Mirror.lean#L692)
- `EffectiveMackeyGleason.Mirror.spectral_tails` [Mirror.lean:698](EffectiveMackeyGleason/Mirror.lean#L698)

**MirrorBudget (2)**

- `EMG.Sync.expected` [MirrorBudget.lean:27](EffectiveMackeyGleason/MirrorBudget.lean#L27)
- `EMG.Sync.terminal_variance` [MirrorBudget.lean:43](EffectiveMackeyGleason/MirrorBudget.lean#L43)

**MirrorCells (66)**

- `EffectiveMackeyGleason.MirrorGrid.single` [MirrorCells.lean:63](EffectiveMackeyGleason/MirrorCells.lean#L63)
- `EffectiveMackeyGleason.MirrorGrid.join` [MirrorCells.lean:67](EffectiveMackeyGleason/MirrorCells.lean#L67)
- `EffectiveMackeyGleason.MirrorGrid.rows000to016` [MirrorCells.lean:76](EffectiveMackeyGleason/MirrorCells.lean#L76)
- `EffectiveMackeyGleason.MirrorGrid.rows016to032` [MirrorCells.lean:79](EffectiveMackeyGleason/MirrorCells.lean#L79)
- `EffectiveMackeyGleason.MirrorGrid.rows000to032` [MirrorCells.lean:82](EffectiveMackeyGleason/MirrorCells.lean#L82)
- `EffectiveMackeyGleason.MirrorGrid.rows032to048` [MirrorCells.lean:85](EffectiveMackeyGleason/MirrorCells.lean#L85)
- `EffectiveMackeyGleason.MirrorGrid.rows048to064` [MirrorCells.lean:88](EffectiveMackeyGleason/MirrorCells.lean#L88)
- `EffectiveMackeyGleason.MirrorGrid.rows032to064` [MirrorCells.lean:91](EffectiveMackeyGleason/MirrorCells.lean#L91)
- `EffectiveMackeyGleason.MirrorGrid.rows000to064` [MirrorCells.lean:94](EffectiveMackeyGleason/MirrorCells.lean#L94)
- `EffectiveMackeyGleason.MirrorGrid.rows064to080` [MirrorCells.lean:97](EffectiveMackeyGleason/MirrorCells.lean#L97)
- `EffectiveMackeyGleason.MirrorGrid.rows080to096` [MirrorCells.lean:100](EffectiveMackeyGleason/MirrorCells.lean#L100)
- `EffectiveMackeyGleason.MirrorGrid.rows064to096` [MirrorCells.lean:103](EffectiveMackeyGleason/MirrorCells.lean#L103)
- `EffectiveMackeyGleason.MirrorGrid.rows096to112` [MirrorCells.lean:106](EffectiveMackeyGleason/MirrorCells.lean#L106)
- `EffectiveMackeyGleason.MirrorGrid.rows112to128` [MirrorCells.lean:109](EffectiveMackeyGleason/MirrorCells.lean#L109)
- `EffectiveMackeyGleason.MirrorGrid.rows096to128` [MirrorCells.lean:112](EffectiveMackeyGleason/MirrorCells.lean#L112)
- `EffectiveMackeyGleason.MirrorGrid.rows064to128` [MirrorCells.lean:115](EffectiveMackeyGleason/MirrorCells.lean#L115)
- `EffectiveMackeyGleason.MirrorGrid.rows000to128` [MirrorCells.lean:118](EffectiveMackeyGleason/MirrorCells.lean#L118)
- `EffectiveMackeyGleason.MirrorGrid.rows128to144` [MirrorCells.lean:121](EffectiveMackeyGleason/MirrorCells.lean#L121)
- `EffectiveMackeyGleason.MirrorGrid.rows144to160` [MirrorCells.lean:124](EffectiveMackeyGleason/MirrorCells.lean#L124)
- `EffectiveMackeyGleason.MirrorGrid.rows128to160` [MirrorCells.lean:127](EffectiveMackeyGleason/MirrorCells.lean#L127)
- `EffectiveMackeyGleason.MirrorGrid.rows160to176` [MirrorCells.lean:130](EffectiveMackeyGleason/MirrorCells.lean#L130)
- `EffectiveMackeyGleason.MirrorGrid.rows176to192` [MirrorCells.lean:133](EffectiveMackeyGleason/MirrorCells.lean#L133)
- `EffectiveMackeyGleason.MirrorGrid.rows160to192` [MirrorCells.lean:136](EffectiveMackeyGleason/MirrorCells.lean#L136)
- `EffectiveMackeyGleason.MirrorGrid.rows128to192` [MirrorCells.lean:139](EffectiveMackeyGleason/MirrorCells.lean#L139)
- `EffectiveMackeyGleason.MirrorGrid.rows192to208` [MirrorCells.lean:142](EffectiveMackeyGleason/MirrorCells.lean#L142)
- `EffectiveMackeyGleason.MirrorGrid.rows208to224` [MirrorCells.lean:145](EffectiveMackeyGleason/MirrorCells.lean#L145)
- `EffectiveMackeyGleason.MirrorGrid.rows192to224` [MirrorCells.lean:148](EffectiveMackeyGleason/MirrorCells.lean#L148)
- `EffectiveMackeyGleason.MirrorGrid.rows224to240` [MirrorCells.lean:151](EffectiveMackeyGleason/MirrorCells.lean#L151)
- `EffectiveMackeyGleason.MirrorGrid.rows240to256` [MirrorCells.lean:154](EffectiveMackeyGleason/MirrorCells.lean#L154)
- `EffectiveMackeyGleason.MirrorGrid.rows224to256` [MirrorCells.lean:157](EffectiveMackeyGleason/MirrorCells.lean#L157)
- `EffectiveMackeyGleason.MirrorGrid.rows192to256` [MirrorCells.lean:160](EffectiveMackeyGleason/MirrorCells.lean#L160)
- `EffectiveMackeyGleason.MirrorGrid.rows128to256` [MirrorCells.lean:163](EffectiveMackeyGleason/MirrorCells.lean#L163)
- `EffectiveMackeyGleason.MirrorGrid.rows000to256` [MirrorCells.lean:166](EffectiveMackeyGleason/MirrorCells.lean#L166)
- `EffectiveMackeyGleason.MirrorGrid.rows256to272` [MirrorCells.lean:169](EffectiveMackeyGleason/MirrorCells.lean#L169)
- `EffectiveMackeyGleason.MirrorGrid.rows272to288` [MirrorCells.lean:172](EffectiveMackeyGleason/MirrorCells.lean#L172)
- `EffectiveMackeyGleason.MirrorGrid.rows256to288` [MirrorCells.lean:175](EffectiveMackeyGleason/MirrorCells.lean#L175)
- `EffectiveMackeyGleason.MirrorGrid.rows288to304` [MirrorCells.lean:178](EffectiveMackeyGleason/MirrorCells.lean#L178)
- `EffectiveMackeyGleason.MirrorGrid.rows304to320` [MirrorCells.lean:181](EffectiveMackeyGleason/MirrorCells.lean#L181)
- `EffectiveMackeyGleason.MirrorGrid.rows288to320` [MirrorCells.lean:184](EffectiveMackeyGleason/MirrorCells.lean#L184)
- `EffectiveMackeyGleason.MirrorGrid.rows256to320` [MirrorCells.lean:187](EffectiveMackeyGleason/MirrorCells.lean#L187)
- `EffectiveMackeyGleason.MirrorGrid.rows320to336` [MirrorCells.lean:190](EffectiveMackeyGleason/MirrorCells.lean#L190)
- `EffectiveMackeyGleason.MirrorGrid.rows336to352` [MirrorCells.lean:193](EffectiveMackeyGleason/MirrorCells.lean#L193)
- `EffectiveMackeyGleason.MirrorGrid.rows320to352` [MirrorCells.lean:196](EffectiveMackeyGleason/MirrorCells.lean#L196)
- `EffectiveMackeyGleason.MirrorGrid.rows352to368` [MirrorCells.lean:199](EffectiveMackeyGleason/MirrorCells.lean#L199)
- `EffectiveMackeyGleason.MirrorGrid.rows368to384` [MirrorCells.lean:202](EffectiveMackeyGleason/MirrorCells.lean#L202)
- `EffectiveMackeyGleason.MirrorGrid.rows352to384` [MirrorCells.lean:205](EffectiveMackeyGleason/MirrorCells.lean#L205)
- `EffectiveMackeyGleason.MirrorGrid.rows320to384` [MirrorCells.lean:208](EffectiveMackeyGleason/MirrorCells.lean#L208)
- `EffectiveMackeyGleason.MirrorGrid.rows256to384` [MirrorCells.lean:211](EffectiveMackeyGleason/MirrorCells.lean#L211)
- `EffectiveMackeyGleason.MirrorGrid.rows384to400` [MirrorCells.lean:214](EffectiveMackeyGleason/MirrorCells.lean#L214)
- `EffectiveMackeyGleason.MirrorGrid.rows400to416` [MirrorCells.lean:217](EffectiveMackeyGleason/MirrorCells.lean#L217)
- `EffectiveMackeyGleason.MirrorGrid.rows384to416` [MirrorCells.lean:220](EffectiveMackeyGleason/MirrorCells.lean#L220)
- `EffectiveMackeyGleason.MirrorGrid.rows416to432` [MirrorCells.lean:223](EffectiveMackeyGleason/MirrorCells.lean#L223)
- `EffectiveMackeyGleason.MirrorGrid.rows432to448` [MirrorCells.lean:226](EffectiveMackeyGleason/MirrorCells.lean#L226)
- `EffectiveMackeyGleason.MirrorGrid.rows416to448` [MirrorCells.lean:229](EffectiveMackeyGleason/MirrorCells.lean#L229)
- `EffectiveMackeyGleason.MirrorGrid.rows384to448` [MirrorCells.lean:232](EffectiveMackeyGleason/MirrorCells.lean#L232)
- `EffectiveMackeyGleason.MirrorGrid.rows448to464` [MirrorCells.lean:235](EffectiveMackeyGleason/MirrorCells.lean#L235)
- `EffectiveMackeyGleason.MirrorGrid.rows464to480` [MirrorCells.lean:238](EffectiveMackeyGleason/MirrorCells.lean#L238)
- `EffectiveMackeyGleason.MirrorGrid.rows448to480` [MirrorCells.lean:241](EffectiveMackeyGleason/MirrorCells.lean#L241)
- `EffectiveMackeyGleason.MirrorGrid.rows480to496` [MirrorCells.lean:244](EffectiveMackeyGleason/MirrorCells.lean#L244)
- `EffectiveMackeyGleason.MirrorGrid.rows496to512` [MirrorCells.lean:247](EffectiveMackeyGleason/MirrorCells.lean#L247)
- `EffectiveMackeyGleason.MirrorGrid.rows480to512` [MirrorCells.lean:250](EffectiveMackeyGleason/MirrorCells.lean#L250)
- `EffectiveMackeyGleason.MirrorGrid.rows448to512` [MirrorCells.lean:253](EffectiveMackeyGleason/MirrorCells.lean#L253)
- `EffectiveMackeyGleason.MirrorGrid.rows384to512` [MirrorCells.lean:256](EffectiveMackeyGleason/MirrorCells.lean#L256)
- `EffectiveMackeyGleason.MirrorGrid.rows256to512` [MirrorCells.lean:259](EffectiveMackeyGleason/MirrorCells.lean#L259)
- `EffectiveMackeyGleason.MirrorGrid.rows000to512` [MirrorCells.lean:262](EffectiveMackeyGleason/MirrorCells.lean#L262)
- `EffectiveMackeyGleason.MirrorGrid.checked_rows` [MirrorCells.lean:265](EffectiveMackeyGleason/MirrorCells.lean#L265)

**MirrorGrid (26)**

- `EffectiveMackeyGleason.MirrorGrid.exists_cube` [MirrorGrid.lean:22](EffectiveMackeyGleason/MirrorGrid.lean#L22)
- `EffectiveMackeyGleason.MirrorGrid.cubeUp_spec` [MirrorGrid.lean:28](EffectiveMackeyGleason/MirrorGrid.lean#L28)
- `EffectiveMackeyGleason.MirrorGrid.cubeUp_min` [MirrorGrid.lean:31](EffectiveMackeyGleason/MirrorGrid.lean#L31)
- `EffectiveMackeyGleason.MirrorGrid.cubeUp_lower` [MirrorGrid.lean:48](EffectiveMackeyGleason/MirrorGrid.lean#L48)
- `EffectiveMackeyGleason.MirrorGrid.cubeUp_cube` [MirrorGrid.lean:57](EffectiveMackeyGleason/MirrorGrid.lean#L57)
- `EffectiveMackeyGleason.MirrorGrid.Y_formula` [MirrorGrid.lean:63](EffectiveMackeyGleason/MirrorGrid.lean#L63)
- `EffectiveMackeyGleason.MirrorGrid.Y_zero` [MirrorGrid.lean:70](EffectiveMackeyGleason/MirrorGrid.lean#L70)
- `EffectiveMackeyGleason.MirrorGrid.max_scale` [MirrorGrid.lean:80](EffectiveMackeyGleason/MirrorGrid.lean#L80)
- `EffectiveMackeyGleason.MirrorGrid.T_formula` [MirrorGrid.lean:88](EffectiveMackeyGleason/MirrorGrid.lean#L88)
- `EffectiveMackeyGleason.MirrorGrid.block_sum` [MirrorGrid.lean:111](EffectiveMackeyGleason/MirrorGrid.lean#L111)
- `EffectiveMackeyGleason.MirrorGrid.block_all` [MirrorGrid.lean:119](EffectiveMackeyGleason/MirrorGrid.lean#L119)
- `EffectiveMackeyGleason.MirrorGrid.err_root` [MirrorGrid.lean:123](EffectiveMackeyGleason/MirrorGrid.lean#L123)
- `EffectiveMackeyGleason.MirrorGrid.read_height` [MirrorGrid.lean:134](EffectiveMackeyGleason/MirrorGrid.lean#L134)
- `EffectiveMackeyGleason.MirrorGrid.total_sum` [MirrorGrid.lean:141](EffectiveMackeyGleason/MirrorGrid.lean#L141)
- `EffectiveMackeyGleason.MirrorGrid.t_pos` [MirrorGrid.lean:146](EffectiveMackeyGleason/MirrorGrid.lean#L146)
- `EffectiveMackeyGleason.MirrorGrid.T_pos` [MirrorGrid.lean:149](EffectiveMackeyGleason/MirrorGrid.lean#L149)
- `EffectiveMackeyGleason.MirrorGrid.P_pos` [MirrorGrid.lean:152](EffectiveMackeyGleason/MirrorGrid.lean#L152)
- `EffectiveMackeyGleason.MirrorGrid.hinge` [MirrorGrid.lean:155](EffectiveMackeyGleason/MirrorGrid.lean#L155)
- `EffectiveMackeyGleason.MirrorGrid.T_eq` [MirrorGrid.lean:184](EffectiveMackeyGleason/MirrorGrid.lean#L184)
- `EffectiveMackeyGleason.MirrorGrid.Y_eq` [MirrorGrid.lean:190](EffectiveMackeyGleason/MirrorGrid.lean#L190)
- `EffectiveMackeyGleason.MirrorGrid.J_eq` [MirrorGrid.lean:197](EffectiveMackeyGleason/MirrorGrid.lean#L197)
- `EffectiveMackeyGleason.MirrorGrid.J_sum` [MirrorGrid.lean:205](EffectiveMackeyGleason/MirrorGrid.lean#L205)
- `EffectiveMackeyGleason.MirrorGrid.cleared` [MirrorGrid.lean:211](EffectiveMackeyGleason/MirrorGrid.lean#L211)
- `EffectiveMackeyGleason.MirrorGrid.combine` [MirrorGrid.lean:220](EffectiveMackeyGleason/MirrorGrid.lean#L220)
- `EffectiveMackeyGleason.MirrorGrid.cost_eq` [MirrorGrid.lean:230](EffectiveMackeyGleason/MirrorGrid.lean#L230)
- `EffectiveMackeyGleason.MirrorGrid.grid_bound` [MirrorGrid.lean:241](EffectiveMackeyGleason/MirrorGrid.lean#L241)

**MirrorLink (10)**

- `EffectiveMackeyGleason.Mirror.cast_J` [MirrorLink.lean:8](EffectiveMackeyGleason/MirrorLink.lean#L8)
- `EffectiveMackeyGleason.Mirror.cast_cost` [MirrorLink.lean:14](EffectiveMackeyGleason/MirrorLink.lean#L14)
- `EffectiveMackeyGleason.Mirror.slope_le` [MirrorLink.lean:24](EffectiveMackeyGleason/MirrorLink.lean#L24)
- `EffectiveMackeyGleason.Mirror.root_bound` [MirrorLink.lean:31](EffectiveMackeyGleason/MirrorLink.lean#L31)
- `EffectiveMackeyGleason.Mirror.upper_le_Y` [MirrorLink.lean:40](EffectiveMackeyGleason/MirrorLink.lean#L40)
- `EffectiveMackeyGleason.Mirror.grid_cell` [MirrorLink.lean:60](EffectiveMackeyGleason/MirrorLink.lean#L60)
- `EffectiveMackeyGleason.Mirror.grid_verified` [MirrorLink.lean:71](EffectiveMackeyGleason/MirrorLink.lean#L71)
- `EffectiveMackeyGleason.Mirror.spectral_contraction_verified` [MirrorLink.lean:75](EffectiveMackeyGleason/MirrorLink.lean#L75)
- `EffectiveMackeyGleason.Mirror.sampled_contraction_verified` [MirrorLink.lean:85](EffectiveMackeyGleason/MirrorLink.lean#L85)
- `EffectiveMackeyGleason.Mirror.common_cut_verified` [MirrorLink.lean:94](EffectiveMackeyGleason/MirrorLink.lean#L94)

**MixedBinomial (3)**

- `EMG.TightCharge.Pairing.binomial_mode_bound` [MixedBinomial.lean:8](EffectiveMackeyGleason/MixedBinomial.lean#L8)
- `EMG.TightCharge.Pairing.binomial_sum_bounds` [MixedBinomial.lean:56](EffectiveMackeyGleason/MixedBinomial.lean#L56)
- `EMG.TightCharge.Pairing.choose_entropy` [MixedBinomial.lean:81](EffectiveMackeyGleason/MixedBinomial.lean#L81)

**MixedBounds (5)**

- `EMG.TightCharge.Pairing.size_bounds` [MixedBounds.lean:8](EffectiveMackeyGleason/MixedBounds.lean#L8)
- `EMG.TightCharge.Pairing.small_iff` [MixedBounds.lean:17](EffectiveMackeyGleason/MixedBounds.lean#L17)
- `EMG.TightCharge.Pairing.sum_sizes` [MixedBounds.lean:24](EffectiveMackeyGleason/MixedBounds.lean#L24)
- `EMG.TightCharge.Pairing.scalar_bound` [MixedBounds.lean:42](EffectiveMackeyGleason/MixedBounds.lean#L42)
- `EMG.TightCharge.Pairing.exponential_bound` [MixedBounds.lean:67](EffectiveMackeyGleason/MixedBounds.lean#L67)

**MixedBudget (2)**

- `EMG.TightCharge.Pairing.cut_budget` [MixedBudget.lean:9](EffectiveMackeyGleason/MixedBudget.lean#L9)
- `EMG.TightCharge.Pairing.uniform_budget` [MixedBudget.lean:37](EffectiveMackeyGleason/MixedBudget.lean#L37)

**MixedConcave (6)**

- `EMG.TightCharge.Pairing.ray_mul_log` [MixedConcave.lean:9](EffectiveMackeyGleason/MixedConcave.lean#L9)
- `EMG.TightCharge.Pairing.ray_formula` [MixedConcave.lean:20](EffectiveMackeyGleason/MixedConcave.lean#L20)
- `EMG.TightCharge.Pairing.ray_hasDerivAt` [MixedConcave.lean:33](EffectiveMackeyGleason/MixedConcave.lean#L33)
- `EMG.TightCharge.Pairing.ray_hasDerivAt_second` [MixedConcave.lean:48](EffectiveMackeyGleason/MixedConcave.lean#L48)
- `EMG.TightCharge.Pairing.ray_concave` [MixedConcave.lean:59](EffectiveMackeyGleason/MixedConcave.lean#L59)
- `EMG.TightCharge.Pairing.concave_bound` [MixedConcave.lean:78](EffectiveMackeyGleason/MixedConcave.lean#L78)

**MixedCounting (4)**

- `EMG.TightCharge.Pairing.uniform` [MixedCounting.lean:12](EffectiveMackeyGleason/MixedCounting.lean#L12)
- `EMG.TightCharge.Pairing.count_test` [MixedCounting.lean:32](EffectiveMackeyGleason/MixedCounting.lean#L32)
- `EMG.TightCharge.Pairing.normalization` [MixedCounting.lean:49](EffectiveMackeyGleason/MixedCounting.lean#L49)
- `EMG.TightCharge.Pairing.union_bound` [MixedCounting.lean:59](EffectiveMackeyGleason/MixedCounting.lean#L59)

**MixedDecay (1)**

- `EMG.TightCharge.Pairing.large_orders` [MixedDecay.lean:6](EffectiveMackeyGleason/MixedDecay.lean#L6)

**MixedEndpoint (2)**

- `EMG.TightCharge.Pairing.endpoint_log_ratio` [MixedEndpoint.lean:6](EffectiveMackeyGleason/MixedEndpoint.lean#L6)
- `EMG.TightCharge.Pairing.endpoint_bound` [MixedEndpoint.lean:20](EffectiveMackeyGleason/MixedEndpoint.lean#L20)

**MixedEntropy (0)**


**MixedFamily (3)**

- `EMG.TightCharge.entropy_surplus` [MixedFamily.lean:14](EffectiveMackeyGleason/MixedFamily.lean#L14)
- `EMG.TightCharge.pairing_exists` [MixedFamily.lean:22](EffectiveMackeyGleason/MixedFamily.lean#L22)
- `EMG.TightCharge.family` [MixedFamily.lean:48](EffectiveMackeyGleason/MixedFamily.lean#L48)

**MixedMonotone (6)**

- `EMG.TightCharge.Pairing.excess_reflection` [MixedMonotone.lean:8](EffectiveMackeyGleason/MixedMonotone.lean#L8)
- `EMG.TightCharge.Pairing.hasDerivAt_L_comp` [MixedMonotone.lean:13](EffectiveMackeyGleason/MixedMonotone.lean#L13)
- `EMG.TightCharge.Pairing.excess_hasDerivAt` [MixedMonotone.lean:23](EffectiveMackeyGleason/MixedMonotone.lean#L23)
- `EMG.TightCharge.Pairing.excess_deriv_nonneg` [MixedMonotone.lean:48](EffectiveMackeyGleason/MixedMonotone.lean#L48)
- `EMG.TightCharge.Pairing.excess_left_monotone` [MixedMonotone.lean:64](EffectiveMackeyGleason/MixedMonotone.lean#L64)
- `EMG.TightCharge.Pairing.symmetric_bound` [MixedMonotone.lean:76](EffectiveMackeyGleason/MixedMonotone.lean#L76)

**MixedPairing (5)**

- `EMG.TightCharge.Pairing.block_size` [MixedPairing.lean:23](EffectiveMackeyGleason/MixedPairing.lean#L23)
- `EMG.TightCharge.Pairing.mem_pull` [MixedPairing.lean:39](EffectiveMackeyGleason/MixedPairing.lean#L39)
- `EMG.TightCharge.Pairing.degree_count` [MixedPairing.lean:43](EffectiveMackeyGleason/MixedPairing.lean#L43)
- `EMG.TightCharge.Pairing.boundary_eq` [MixedPairing.lean:52](EffectiveMackeyGleason/MixedPairing.lean#L52)
- `EMG.TightCharge.Pairing.construct` [MixedPairing.lean:62](EffectiveMackeyGleason/MixedPairing.lean#L62)

**MixedSaddle (4)**

- `EMG.TightCharge.Pairing.saddle_weights` [MixedSaddle.lean:10](EffectiveMackeyGleason/MixedSaddle.lean#L10)
- `EMG.TightCharge.Pairing.saddle_cost` [MixedSaddle.lean:39](EffectiveMackeyGleason/MixedSaddle.lean#L39)
- `EMG.TightCharge.Pairing.saddle_power` [MixedSaddle.lean:57](EffectiveMackeyGleason/MixedSaddle.lean#L57)
- `EMG.TightCharge.Pairing.failure_exp` [MixedSaddle.lean:70](EffectiveMackeyGleason/MixedSaddle.lean#L70)

**MixedSmall (3)**

- `EMG.TightCharge.Pairing.scaled_choose` [MixedSmall.lean:7](EffectiveMackeyGleason/MixedSmall.lean#L7)
- `EMG.TightCharge.Pairing.small_cut` [MixedSmall.lean:28](EffectiveMackeyGleason/MixedSmall.lean#L28)
- `EMG.TightCharge.Pairing.small_mass` [MixedSmall.lean:67](EffectiveMackeyGleason/MixedSmall.lean#L67)

**MixedThreshold (2)**

- `EMG.TightCharge.Pairing.geometric_budget` [MixedThreshold.lean:8](EffectiveMackeyGleason/MixedThreshold.lean#L8)
- `EMG.TightCharge.Pairing.large_cuts_suffice` [MixedThreshold.lean:17](EffectiveMackeyGleason/MixedThreshold.lean#L17)

**MixedWeights (4)**

- `EMG.TightCharge.Pairing.pattern_injective` [MixedWeights.lean:11](EffectiveMackeyGleason/MixedWeights.lean#L11)
- `EMG.TightCharge.Pairing.weight_product` [MixedWeights.lean:21](EffectiveMackeyGleason/MixedWeights.lean#L21)
- `EMG.TightCharge.Pairing.partition_sum` [MixedWeights.lean:33](EffectiveMackeyGleason/MixedWeights.lean#L33)
- `EMG.TightCharge.Pairing.failure_estimate` [MixedWeights.lean:42](EffectiveMackeyGleason/MixedWeights.lean#L42)

**Moments (16)**

- `EMG.Compression.threshold_integral` [Moments.lean:9](EffectiveMackeyGleason/Moments.lean#L9)
- `EMG.Compression.threshold_integrable` [Moments.lean:17](EffectiveMackeyGleason/Moments.lean#L17)
- `EMG.Compression.linear_integral` [Moments.lean:26](EffectiveMackeyGleason/Moments.lean#L26)
- `EMG.Compression.spectralTail_integral` [Moments.lean:53](EffectiveMackeyGleason/Moments.lean#L53)
- `EMG.Compression.spectralTail_mean` [Moments.lean:66](EffectiveMackeyGleason/Moments.lean#L66)
- `EMG.Compression.spectralTail_corr` [Moments.lean:74](EffectiveMackeyGleason/Moments.lean#L74)
- `EMG.Compression.cutWeight_normalize` [Moments.lean:92](EffectiveMackeyGleason/Moments.lean#L92)
- `EMG.Compression.spectral_mean` [Moments.lean:100](EffectiveMackeyGleason/Moments.lean#L100)
- `EMG.Compression.spectral_correlation` [Moments.lean:108](EffectiveMackeyGleason/Moments.lean#L108)
- `EMG.Compression.tail_comp_integrable` [Moments.lean:116](EffectiveMackeyGleason/Moments.lean#L116)
- `EMG.Compression.h_continuous` [Moments.lean:126](EffectiveMackeyGleason/Moments.lean#L126)
- `EMG.Compression.child_affine` [Moments.lean:130](EffectiveMackeyGleason/Moments.lean#L130)
- `EMG.Compression.matrix_momentLaw` [Moments.lean:155](EffectiveMackeyGleason/Moments.lean#L155)
- `EMG.Compression.matrix_variance` [Moments.lean:175](EffectiveMackeyGleason/Moments.lean#L175)
- `EMG.Compression.tailMesh_bound` [Moments.lean:180](EffectiveMackeyGleason/Moments.lean#L180)
- `EMG.Compression.matrix_mesh` [Moments.lean:221](EffectiveMackeyGleason/Moments.lean#L221)

**NetworkBarrier (3)**

- `EMG.Network.Ramanujan.barrierZero` [NetworkBarrier.lean:12](EffectiveMackeyGleason/NetworkBarrier.lean#L12)
- `EMG.Network.Ramanujan.barrierExpansion` [NetworkBarrier.lean:54](EffectiveMackeyGleason/NetworkBarrier.lean#L54)
- `EMG.Network.Ramanujan.preserve` [NetworkBarrier.lean:70](EffectiveMackeyGleason/NetworkBarrier.lean#L70)

**NetworkCenter (0)**


**NetworkContraction (7)**

- `EMG.Network.Ramanujan.affine_diff` [NetworkContraction.lean:13](EffectiveMackeyGleason/NetworkContraction.lean#L13)
- `EMG.Network.Ramanujan.affine_transform` [NetworkContraction.lean:20](EffectiveMackeyGleason/NetworkContraction.lean#L20)
- `EMG.Network.Ramanujan.contract_affine` [NetworkContraction.lean:28](EffectiveMackeyGleason/NetworkContraction.lean#L28)
- `EMG.Network.Ramanujan.contract_stable` [NetworkContraction.lean:33](EffectiveMackeyGleason/NetworkContraction.lean#L33)
- `EMG.Network.Ramanujan.contract_pair` [NetworkContraction.lean:43](EffectiveMackeyGleason/NetworkContraction.lean#L43)
- `EMG.Network.Ramanujan.contract_diff` [NetworkContraction.lean:55](EffectiveMackeyGleason/NetworkContraction.lean#L55)
- `EMG.Network.Ramanujan.contract_transform` [NetworkContraction.lean:73](EffectiveMackeyGleason/NetworkContraction.lean#L73)

**NetworkExpanders (3)**

- `EMG.Network.Expanders.degreeSum` [NetworkExpanders.lean:38](EffectiveMackeyGleason/NetworkExpanders.lean#L38)
- `EMG.Network.Expanders.graphEnergy` [NetworkExpanders.lean:48](EffectiveMackeyGleason/NetworkExpanders.lean#L48)
- `EMG.Network.Expanders.scalarGap` [NetworkExpanders.lean:65](EffectiveMackeyGleason/NetworkExpanders.lean#L65)

**NetworkExpectation (6)**

- `EMG.Network.Ramanujan.average_degree` [NetworkExpectation.lean:20](EffectiveMackeyGleason/NetworkExpectation.lean#L20)
- `EMG.Network.Ramanujan.mix_eval` [NetworkExpectation.lean:41](EffectiveMackeyGleason/NetworkExpectation.lean#L41)
- `EMG.Network.Ramanujan.average_eval` [NetworkExpectation.lean:52](EffectiveMackeyGleason/NetworkExpectation.lean#L52)
- `EMG.Network.Ramanujan.average_matching` [NetworkExpectation.lean:63](EffectiveMackeyGleason/NetworkExpectation.lean#L63)
- `EMG.Network.Ramanujan.average_rooted` [NetworkExpectation.lean:72](EffectiveMackeyGleason/NetworkExpectation.lean#L72)
- `EMG.Network.Ramanujan.mixture_rooted` [NetworkExpectation.lean:78](EffectiveMackeyGleason/NetworkExpectation.lean#L78)

**NetworkFactor (11)**

- `EMG.Network.Ramanujan.FiberDegree.count` [NetworkFactor.lean:22](EffectiveMackeyGleason/NetworkFactor.lean#L22)
- `EMG.Network.Ramanujan.FiberDegree.total` [NetworkFactor.lean:27](EffectiveMackeyGleason/NetworkFactor.lean#L27)
- `EMG.Network.Ramanujan.FiberDegree.remove` [NetworkFactor.lean:31](EffectiveMackeyGleason/NetworkFactor.lean#L31)
- `EMG.Network.Ramanujan.FiberDegree.image_one` [NetworkFactor.lean:42](EffectiveMackeyGleason/NetworkFactor.lean#L42)
- `EMG.Network.Ramanujan.FiberDegree.matching` [NetworkFactor.lean:61](EffectiveMackeyGleason/NetworkFactor.lean#L61)
- `EMG.Network.Ramanujan.FiberDegree.decompose` [NetworkFactor.lean:89](EffectiveMackeyGleason/NetworkFactor.lean#L89)
- `EMG.Network.Ramanujan.konig` [NetworkFactor.lean:132](EffectiveMackeyGleason/NetworkFactor.lean#L132)
- `EMG.Network.Ramanujan.onSide_eq` [NetworkFactor.lean:158](EffectiveMackeyGleason/NetworkFactor.lean#L158)
- `EMG.Network.Ramanujan.side_degree` [NetworkFactor.lean:172](EffectiveMackeyGleason/NetworkFactor.lean#L172)
- `EMG.Network.Ramanujan.side_unique` [NetworkFactor.lean:179](EffectiveMackeyGleason/NetworkFactor.lean#L179)
- `EMG.Network.Ramanujan.konigUnoriented` [NetworkFactor.lean:190](EffectiveMackeyGleason/NetworkFactor.lean#L190)

**NetworkFactorGraph (3)**

- `EMG.Network.Ramanujan.factorDegree` [NetworkFactorGraph.lean:15](EffectiveMackeyGleason/NetworkFactorGraph.lean#L15)
- `EMG.Network.Ramanujan.konigGraph` [NetworkFactorGraph.lean:36](EffectiveMackeyGleason/NetworkFactorGraph.lean#L36)
- `EMG.Network.Ramanujan.konigFactors` [NetworkFactorGraph.lean:56](EffectiveMackeyGleason/NetworkFactorGraph.lean#L56)

**NetworkFactorSpectrum (4)**

- `EMG.Network.Ramanujan.RealEigenvector.form` [NetworkFactorSpectrum.lean:21](EffectiveMackeyGleason/NetworkFactorSpectrum.lean#L21)
- `EMG.Network.Ramanujan.RealEigenvector.sum_eq_zero` [NetworkFactorSpectrum.lean:34](EffectiveMackeyGleason/NetworkFactorSpectrum.lean#L34)
- `EMG.Network.Ramanujan.RealEigenvector.side_eq_zero` [NetworkFactorSpectrum.lean:42](EffectiveMackeyGleason/NetworkFactorSpectrum.lean#L42)
- `EMG.Network.Ramanujan.eigenvalue_bound` [NetworkFactorSpectrum.lean:61](EffectiveMackeyGleason/NetworkFactorSpectrum.lean#L61)

**NetworkInterlace (6)**

- `EMG.Network.Ramanujan.realSplits` [NetworkInterlace.lean:13](EffectiveMackeyGleason/NetworkInterlace.lean#L13)
- `EMG.Network.Ramanujan.factorBounds` [NetworkInterlace.lean:33](EffectiveMackeyGleason/NetworkInterlace.lean#L33)
- `EMG.Network.Ramanujan.rayBound` [NetworkInterlace.lean:46](EffectiveMackeyGleason/NetworkInterlace.lean#L46)
- `EMG.Network.Ramanujan.eventualPositive` [NetworkInterlace.lean:61](EffectiveMackeyGleason/NetworkInterlace.lean#L61)
- `EMG.Network.Ramanujan.endpointPositive` [NetworkInterlace.lean:73](EffectiveMackeyGleason/NetworkInterlace.lean#L73)
- `EMG.Network.Ramanujan.select` [NetworkInterlace.lean:134](EffectiveMackeyGleason/NetworkInterlace.lean#L134)

**NetworkLift (4)**

- `EMG.Network.Ramanujan.Stage.double` [NetworkLift.lean:32](EffectiveMackeyGleason/NetworkLift.lean#L32)
- `EMG.Network.Ramanujan.stages` [NetworkLift.lean:38](EffectiveMackeyGleason/NetworkLift.lean#L38)
- `EMG.Network.Ramanujan.stageOfSupply` [NetworkLift.lean:46](EffectiveMackeyGleason/NetworkLift.lean#L46)
- `EMG.Network.Ramanujan.mssOfSupply` [NetworkLift.lean:54](EffectiveMackeyGleason/NetworkLift.lean#L54)

**NetworkLiftGraph (10)**

- `EMG.Network.Ramanujan.regularOfSum` [NetworkLiftGraph.lean:11](EffectiveMackeyGleason/NetworkLiftGraph.lean#L11)
- `EMG.Network.Ramanujan.noLoops` [NetworkLiftGraph.lean:23](EffectiveMackeyGleason/NetworkLiftGraph.lean#L23)
- `EMG.Network.Ramanujan.incidentBound` [NetworkLiftGraph.lean:31](EffectiveMackeyGleason/NetworkLiftGraph.lean#L31)
- `EMG.Network.Ramanujan.liftedRegular` [NetworkLiftGraph.lean:51](EffectiveMackeyGleason/NetworkLiftGraph.lean#L51)
- `EMG.Network.Ramanujan.completeRegular` [NetworkLiftGraph.lean:72](EffectiveMackeyGleason/NetworkLiftGraph.lean#L72)
- `EMG.Network.Ramanujan.completeUpper` [NetworkLiftGraph.lean:77](EffectiveMackeyGleason/NetworkLiftGraph.lean#L77)
- `EMG.Network.Ramanujan.liftedUpper` [NetworkLiftGraph.lean:89](EffectiveMackeyGleason/NetworkLiftGraph.lean#L89)
- `EMG.Network.Ramanujan.twoSidedOfUpper` [NetworkLiftGraph.lean:121](EffectiveMackeyGleason/NetworkLiftGraph.lean#L121)
- `EMG.Network.Ramanujan.renameRegular` [NetworkLiftGraph.lean:148](EffectiveMackeyGleason/NetworkLiftGraph.lean#L148)
- `EMG.Network.Ramanujan.renameUpper` [NetworkLiftGraph.lean:155](EffectiveMackeyGleason/NetworkLiftGraph.lean#L155)

**NetworkLiftSimple (10)**

- `EMG.Network.Ramanujan.completeSimple` [NetworkLiftSimple.lean:16](EffectiveMackeyGleason/NetworkLiftSimple.lean#L16)
- `EMG.Network.Ramanujan.Simple.renameGraph` [NetworkLiftSimple.lean:22](EffectiveMackeyGleason/NetworkLiftSimple.lean#L22)
- `EMG.Network.Ramanujan.Simple.lift` [NetworkLiftSimple.lean:30](EffectiveMackeyGleason/NetworkLiftSimple.lean#L30)
- `EMG.Network.Ramanujan.countSide` [NetworkLiftSimple.lean:47](EffectiveMackeyGleason/NetworkLiftSimple.lean#L47)
- `EMG.Network.Ramanujan.completeBalanced` [NetworkLiftSimple.lean:52](EffectiveMackeyGleason/NetworkLiftSimple.lean#L52)
- `EMG.Network.Ramanujan.Balanced.renameGraph` [NetworkLiftSimple.lean:56](EffectiveMackeyGleason/NetworkLiftSimple.lean#L56)
- `EMG.Network.Ramanujan.Balanced.lift` [NetworkLiftSimple.lean:64](EffectiveMackeyGleason/NetworkLiftSimple.lean#L64)
- `EMG.Network.Ramanujan.simpleStages` [NetworkLiftSimple.lean:74](EffectiveMackeyGleason/NetworkLiftSimple.lean#L74)
- `EMG.Network.Ramanujan.simpleStageOfSupply` [NetworkLiftSimple.lean:90](EffectiveMackeyGleason/NetworkLiftSimple.lean#L90)
- `EMG.Network.Ramanujan.simpleMssOfSupply` [NetworkLiftSimple.lean:100](EffectiveMackeyGleason/NetworkLiftSimple.lean#L100)

**NetworkMatching (6)**

- `EMG.Network.Ramanujan.MatchingDeletion.diff_comm` [NetworkMatching.lean:15](EffectiveMackeyGleason/NetworkMatching.lean#L15)
- `EMG.Network.Ramanujan.MatchingDeletion.diff_transform` [NetworkMatching.lean:22](EffectiveMackeyGleason/NetworkMatching.lean#L22)
- `EMG.Network.Ramanujan.MatchingDeletion.diff_monomial` [NetworkMatching.lean:30](EffectiveMackeyGleason/NetworkMatching.lean#L30)
- `EMG.Network.Ramanujan.MatchingDeletion.diff_poly` [NetworkMatching.lean:49](EffectiveMackeyGleason/NetworkMatching.lean#L49)
- `EMG.Network.Ramanujan.MatchingDeletion.eval_poly` [NetworkMatching.lean:62](EffectiveMackeyGleason/NetworkMatching.lean#L62)
- `EMG.Network.Ramanujan.matching_positive` [NetworkMatching.lean:81](EffectiveMackeyGleason/NetworkMatching.lean#L81)

**NetworkMatchingDeletion (7)**

- `EMG.Network.Ramanujan.MatchingDeletion.cut_comm` [NetworkMatchingDeletion.lean:15](EffectiveMackeyGleason/NetworkMatchingDeletion.lean#L15)
- `EMG.Network.Ramanujan.MatchingDeletion.pairCut_apply` [NetworkMatchingDeletion.lean:26](EffectiveMackeyGleason/NetworkMatchingDeletion.lean#L26)
- `EMG.Network.Ramanujan.MatchingDeletion.pairCut_comm` [NetworkMatchingDeletion.lean:32](EffectiveMackeyGleason/NetworkMatchingDeletion.lean#L32)
- `EMG.Network.Ramanujan.MatchingDeletion.pairCut_step` [NetworkMatchingDeletion.lean:47](EffectiveMackeyGleason/NetworkMatchingDeletion.lean#L47)
- `EMG.Network.Ramanujan.MatchingDeletion.cost_step` [NetworkMatchingDeletion.lean:55](EffectiveMackeyGleason/NetworkMatchingDeletion.lean#L55)
- `EMG.Network.Ramanujan.MatchingDeletion.defect_step` [NetworkMatchingDeletion.lean:73](EffectiveMackeyGleason/NetworkMatchingDeletion.lean#L73)
- `EMG.Network.Ramanujan.MatchingDeletion.recurrence` [NetworkMatchingDeletion.lean:100](EffectiveMackeyGleason/NetworkMatchingDeletion.lean#L100)

**NetworkMatchingRatio (6)**

- `EMG.Network.Ramanujan.MatchingDeletion.total_cons` [NetworkMatchingRatio.lean:17](EffectiveMackeyGleason/NetworkMatchingRatio.lean#L17)
- `EMG.Network.Ramanujan.MatchingDeletion.degree_le` [NetworkMatchingRatio.lean:21](EffectiveMackeyGleason/NetworkMatchingRatio.lean#L21)
- `EMG.Network.Ramanujan.MatchingDeletion.degree_lt` [NetworkMatchingRatio.lean:30](EffectiveMackeyGleason/NetworkMatchingRatio.lean#L30)
- `EMG.Network.Ramanujan.MatchingDeletion.cost_bound` [NetworkMatchingRatio.lean:45](EffectiveMackeyGleason/NetworkMatchingRatio.lean#L45)
- `EMG.Network.Ramanujan.MatchingDeletion.mu_empty` [NetworkMatchingRatio.lean:76](EffectiveMackeyGleason/NetworkMatchingRatio.lean#L76)
- `EMG.Network.Ramanujan.MatchingDeletion.positive_ratio` [NetworkMatchingRatio.lean:84](EffectiveMackeyGleason/NetworkMatchingRatio.lean#L84)

**NetworkPencil (10)**

- `EMG.Network.Ramanujan.base_shift` [NetworkPencil.lean:20](EffectiveMackeyGleason/NetworkPencil.lean#L20)
- `EMG.Network.Ramanujan.unitRow_add` [NetworkPencil.lean:32](EffectiveMackeyGleason/NetworkPencil.lean#L32)
- `EMG.Network.Ramanujan.base_edge` [NetworkPencil.lean:42](EffectiveMackeyGleason/NetworkPencil.lean#L42)
- `EMG.Network.Ramanujan.det_entry` [NetworkPencil.lean:52](EffectiveMackeyGleason/NetworkPencil.lean#L52)
- `EMG.Network.Ramanujan.pencil_diff` [NetworkPencil.lean:67](EffectiveMackeyGleason/NetworkPencil.lean#L67)
- `EMG.Network.Ramanujan.pencil_affine` [NetworkPencil.lean:72](EffectiveMackeyGleason/NetworkPencil.lean#L72)
- `EMG.Network.Ramanujan.pencil_mixed_diff` [NetworkPencil.lean:77](EffectiveMackeyGleason/NetworkPencil.lean#L77)
- `EMG.Network.Ramanujan.det_cross` [NetworkPencil.lean:82](EffectiveMackeyGleason/NetworkPencil.lean#L82)
- `EMG.Network.Ramanujan.pencil_edge` [NetworkPencil.lean:98](EffectiveMackeyGleason/NetworkPencil.lean#L98)
- `EMG.Network.Ramanujan.pencil_mix` [NetworkPencil.lean:108](EffectiveMackeyGleason/NetworkPencil.lean#L108)

**NetworkRamanujan (2)**

- `EMG.Network.Ramanujan.bipartite` [NetworkRamanujan.lean:14](EffectiveMackeyGleason/NetworkRamanujan.lean#L14)
- `EMG.Network.Ramanujan.mss` [NetworkRamanujan.lean:28](EffectiveMackeyGleason/NetworkRamanujan.lean#L28)

**NetworkRayleigh (4)**

- `EMG.Network.Ramanujan.edge_symm` [NetworkRayleigh.lean:13](EffectiveMackeyGleason/NetworkRayleigh.lean#L13)
- `EMG.Network.Ramanujan.edge_dot` [NetworkRayleigh.lean:16](EffectiveMackeyGleason/NetworkRayleigh.lean#L16)
- `EMG.Network.Ramanujan.eval_shift_det` [NetworkRayleigh.lean:23](EffectiveMackeyGleason/NetworkRayleigh.lean#L23)
- `EMG.Network.Ramanujan.positive_above` [NetworkRayleigh.lean:34](EffectiveMackeyGleason/NetworkRayleigh.lean#L34)

**NetworkResolvent (4)**

- `EMG.Network.Ramanujan.resolventReal` [NetworkResolvent.lean:12](EffectiveMackeyGleason/NetworkResolvent.lean#L12)
- `EMG.Network.Ramanujan.resolventPositive` [NetworkResolvent.lean:20](EffectiveMackeyGleason/NetworkResolvent.lean#L20)
- `EMG.Network.Ramanujan.pencil_stable` [NetworkResolvent.lean:36](EffectiveMackeyGleason/NetworkResolvent.lean#L36)
- `EMG.Network.Ramanujan.pencil_eval` [NetworkResolvent.lean:48](EffectiveMackeyGleason/NetworkResolvent.lean#L48)

**NetworkSelection (4)**

- `EMG.Network.Ramanujan.matching_bound` [NetworkSelection.lean:12](EffectiveMackeyGleason/NetworkSelection.lean#L12)
- `EMG.Network.Ramanujan.heilmannLieb` [NetworkSelection.lean:23](EffectiveMackeyGleason/NetworkSelection.lean#L23)
- `EMG.Network.Ramanujan.nextSign` [NetworkSelection.lean:31](EffectiveMackeyGleason/NetworkSelection.lean#L31)
- `EMG.Network.Ramanujan.selectSigns` [NetworkSelection.lean:46](EffectiveMackeyGleason/NetworkSelection.lean#L46)

**NetworkShift (0)**


**NetworkSigning (0)**


**NetworkSupply (2)**

- `EMG.Network.Ramanujan.edgeSum` [NetworkSupply.lean:10](EffectiveMackeyGleason/NetworkSupply.lean#L10)
- `EMG.Network.Ramanujan.supply` [NetworkSupply.lean:29](EffectiveMackeyGleason/NetworkSupply.lean#L29)

**NineRays (13)**

- `EMG.NineRays.ref_val` [NineRays.lean:21](EffectiveMackeyGleason/NineRays.lean#L21)
- `EMG.NineRays.ref_entry` [NineRays.lean:23](EffectiveMackeyGleason/NineRays.lean#L23)
- `EMG.NineRays.ref_trace` [NineRays.lean:28](EffectiveMackeyGleason/NineRays.lean#L28)
- `EMG.NineRays.outer_mul` [NineRays.lean:32](EffectiveMackeyGleason/NineRays.lean#L32)
- `EMG.NineRays.ref_mem` [NineRays.lean:38](EffectiveMackeyGleason/NineRays.lean#L38)
- `EMG.NineRays.trace_apply` [NineRays.lean:54](EffectiveMackeyGleason/NineRays.lean#L54)
- `EMG.NineRays.entry_sum` [NineRays.lean:69](EffectiveMackeyGleason/NineRays.lean#L69)
- `EMG.NineRays.expansion` [NineRays.lean:80](EffectiveMackeyGleason/NineRays.lean#L80)
- `EMG.NineRays.parts` [NineRays.lean:92](EffectiveMackeyGleason/NineRays.lean#L92)
- `EMG.NineRays.diagonal` [NineRays.lean:98](EffectiveMackeyGleason/NineRays.lean#L98)
- `EMG.NineRays.coeff_bound` [NineRays.lean:106](EffectiveMackeyGleason/NineRays.lean#L106)
- `EMG.NineRays.unit_coords` [NineRays.lean:113](EffectiveMackeyGleason/NineRays.lean#L113)
- `EMG.NineRays.weights_bound` [NineRays.lean:120](EffectiveMackeyGleason/NineRays.lean#L120)

**Normal (13)**

- `EMG.Normal.eventually_kill_span` [Normal.lean:15](EffectiveMackeyGleason/Normal.lean#L15)
- `EMG.Normal.cofiniteTail_strong` [Normal.lean:30](EffectiveMackeyGleason/Normal.lean#L30)
- `EMG.Normal.dominated_series_zero` [Normal.lean:42](EffectiveMackeyGleason/Normal.lean#L42)
- `EMG.Normal.test_summable` [Normal.lean:64](EffectiveMackeyGleason/Normal.lean#L64)
- `EMG.Normal.zero_normal` [Normal.lean:89](EffectiveMackeyGleason/Normal.lean#L89)
- `EMG.Normal.series_normal` [Normal.lean:94](EffectiveMackeyGleason/Normal.lean#L94)
- `EMG.Normal.vectorForm_normal` [Normal.lean:102](EffectiveMackeyGleason/Normal.lean#L102)
- `EMG.Normal.omitted_vector` [Normal.lean:117](EffectiveMackeyGleason/Normal.lean#L117)
- `EMG.Normal.contraction_strong_ultraweak` [Normal.lean:127](EffectiveMackeyGleason/Normal.lean#L127)
- `EMG.Normal.cofiniteTail_ultraweak` [Normal.lean:144](EffectiveMackeyGleason/Normal.lean#L144)
- `EMG.Normal.normal_tail_null` [Normal.lean:149](EffectiveMackeyGleason/Normal.lean#L149)
- `EMG.Normal.operator_obstruction` [Normal.lean:156](EffectiveMackeyGleason/Normal.lean#L156)
- `EMG.Normal.exact_distances` [Normal.lean:173](EffectiveMackeyGleason/Normal.lean#L173)

**OddFit (23)**

- `EMG.OddFit.half_row` [OddFit.lean:12](EffectiveMackeyGleason/OddFit.lean#L12)
- `EMG.OddFit.functional_zero` [OddFit.lean:34](EffectiveMackeyGleason/OddFit.lean#L34)
- `EMG.OddFit.functional_norm` [OddFit.lean:43](EffectiveMackeyGleason/OddFit.lean#L43)
- `EMG.OddFit.local_step` [OddFit.lean:59](EffectiveMackeyGleason/OddFit.lean#L59)
- `EMG.OddFit.two_chains` [OddFit.lean:74](EffectiveMackeyGleason/OddFit.lean#L74)
- `EMG.OddFit.mean_bound` [OddFit.lean:124](EffectiveMackeyGleason/OddFit.lean#L124)
- `EMG.OddFit.comparison` [OddFit.lean:131](EffectiveMackeyGleason/OddFit.lean#L131)
- `EMG.OddFit.total_weight` [OddFit.lean:151](EffectiveMackeyGleason/OddFit.lean#L151)
- `EMG.OddFit.split_sum` [OddFit.lean:160](EffectiveMackeyGleason/OddFit.lean#L160)
- `EMG.OddFit.weighted_norm` [OddFit.lean:166](EffectiveMackeyGleason/OddFit.lean#L166)
- `EMG.OddFit.triangle` [OddFit.lean:178](EffectiveMackeyGleason/OddFit.lean#L178)
- `EMG.OddFit.threshold_replacement` [OddFit.lean:182](EffectiveMackeyGleason/OddFit.lean#L182)
- `EMG.OddFit.tables_zero` [OddFit.lean:223](EffectiveMackeyGleason/OddFit.lean#L223)
- `EMG.OddFit.tables_point` [OddFit.lean:226](EffectiveMackeyGleason/OddFit.lean#L226)
- `EMG.OddFit.tables_convex` [OddFit.lean:230](EffectiveMackeyGleason/OddFit.lean#L230)
- `EMG.OddFit.near_tables` [OddFit.lean:246](EffectiveMackeyGleason/OddFit.lean#L246)
- `EMG.OddFit.table_upper` [OddFit.lean:269](EffectiveMackeyGleason/OddFit.lean#L269)
- `EMG.OddFit.finite_relations` [OddFit.lean:283](EffectiveMackeyGleason/OddFit.lean#L283)
- `EMG.OddFit.odd_fit` [OddFit.lean:338](EffectiveMackeyGleason/OddFit.lean#L338)
- `EMG.OddFit.threshold_floor` [OddFit.lean:378](EffectiveMackeyGleason/OddFit.lean#L378)
- `EMG.OddFit.threshold_mesh` [OddFit.lean:392](EffectiveMackeyGleason/OddFit.lean#L392)
- `EMG.OddFit.spectral_mesh` [OddFit.lean:402](EffectiveMackeyGleason/OddFit.lean#L402)
- `EMG.OddFit.replace_table` [OddFit.lean:419](EffectiveMackeyGleason/OddFit.lean#L419)

**Operator (4)**

- `EMG.Operator.image_projection` [Operator.lean:51](EffectiveMackeyGleason/Operator.lean#L51)
- `EMG.Operator.projection_unit` [Operator.lean:55](EffectiveMackeyGleason/Operator.lean#L55)
- `EMG.Operator.readout_proj` [Operator.lean:70](EffectiveMackeyGleason/Operator.lean#L70)
- `EMG.Operator.datum` [Operator.lean:80](EffectiveMackeyGleason/Operator.lean#L80)

**Optimal (5)**

- `EMG.quasi_of_growth` [Optimal.lean:13](EffectiveMackeyGleason/Optimal.lean#L13)
- `EMG.ratio_bound` [Optimal.lean:23](EffectiveMackeyGleason/Optimal.lean#L23)
- `EMG.quasi_least` [Optimal.lean:30](EffectiveMackeyGleason/Optimal.lean#L30)
- `EMG.optimal_comparison` [Optimal.lean:51](EffectiveMackeyGleason/Optimal.lean#L51)
- `EMG.family_equivalence` [Optimal.lean:74](EffectiveMackeyGleason/Optimal.lean#L74)

**OrthogonalRows (42)**

- `EMG.OrthogonalRows.angle_range` [OrthogonalRows.lean:22](EffectiveMackeyGleason/OrthogonalRows.lean#L22)
- `EMG.OrthogonalRows.angle_identity` [OrthogonalRows.lean:28](EffectiveMackeyGleason/OrthogonalRows.lean#L28)
- `EMG.OrthogonalRows.radius_pos` [OrthogonalRows.lean:32](EffectiveMackeyGleason/OrthogonalRows.lean#L32)
- `EMG.OrthogonalRows.axial_nonneg` [OrthogonalRows.lean:36](EffectiveMackeyGleason/OrthogonalRows.lean#L36)
- `EMG.OrthogonalRows.certify` [OrthogonalRows.lean:44](EffectiveMackeyGleason/OrthogonalRows.lean#L44)
- `EMG.OrthogonalRows.complexU` [OrthogonalRows.lean:74](EffectiveMackeyGleason/OrthogonalRows.lean#L74)
- `EMG.OrthogonalRows.complexB` [OrthogonalRows.lean:77](EffectiveMackeyGleason/OrthogonalRows.lean#L77)
- `EMG.OrthogonalRows.realU` [OrthogonalRows.lean:80](EffectiveMackeyGleason/OrthogonalRows.lean#L80)
- `EMG.OrthogonalRows.realB` [OrthogonalRows.lean:83](EffectiveMackeyGleason/OrthogonalRows.lean#L83)
- `EMG.OrthogonalRows.fill` [OrthogonalRows.lean:95](EffectiveMackeyGleason/OrthogonalRows.lean#L95)
- `EMG.OrthogonalRows.both_signs` [OrthogonalRows.lean:118](EffectiveMackeyGleason/OrthogonalRows.lean#L118)
- `EMG.OrthogonalRows.mix_gram` [OrthogonalRows.lean:133](EffectiveMackeyGleason/OrthogonalRows.lean#L133)
- `EMG.OrthogonalRows.mix_free` [OrthogonalRows.lean:140](EffectiveMackeyGleason/OrthogonalRows.lean#L140)
- `EMG.OrthogonalRows.high_anchor` [OrthogonalRows.lean:147](EffectiveMackeyGleason/OrthogonalRows.lean#L147)
- `EMG.OrthogonalRows.axial_bound` [OrthogonalRows.lean:158](EffectiveMackeyGleason/OrthogonalRows.lean#L158)
- `EMG.OrthogonalRows.digit_bound` [OrthogonalRows.lean:186](EffectiveMackeyGleason/OrthogonalRows.lean#L186)
- `EMG.OrthogonalRows.midpoint` [OrthogonalRows.lean:204](EffectiveMackeyGleason/OrthogonalRows.lean#L204)
- `EMG.OrthogonalRows.two_sign_estimate` [OrthogonalRows.lean:213](EffectiveMackeyGleason/OrthogonalRows.lean#L213)
- `EMG.OrthogonalRows.normalize` [OrthogonalRows.lean:238](EffectiveMackeyGleason/OrthogonalRows.lean#L238)
- `EMG.OrthogonalRows.normalized_lift` [OrthogonalRows.lean:289](EffectiveMackeyGleason/OrthogonalRows.lean#L289)
- `EMG.OrthogonalRows.rectangle_defect` [OrthogonalRows.lean:333](EffectiveMackeyGleason/OrthogonalRows.lean#L333)
- `EMG.OrthogonalRows.rectangle_fit` [OrthogonalRows.lean:365](EffectiveMackeyGleason/OrthogonalRows.lean#L365)
- `EMG.OrthogonalRows.factor_right` [OrthogonalRows.lean:409](EffectiveMackeyGleason/OrthogonalRows.lean#L409)
- `EMG.OrthogonalRows.factor_gram` [OrthogonalRows.lean:417](EffectiveMackeyGleason/OrthogonalRows.lean#L417)
- `EMG.OrthogonalRows.right_kernel` [OrthogonalRows.lean:450](EffectiveMackeyGleason/OrthogonalRows.lean#L450)
- `EMG.OrthogonalRows.completion_of_copies` [OrthogonalRows.lean:478](EffectiveMackeyGleason/OrthogonalRows.lean#L478)
- `EMG.OrthogonalRows.ray_proj` [OrthogonalRows.lean:503](EffectiveMackeyGleason/OrthogonalRows.lean#L503)
- `EMG.OrthogonalRows.gram_schmidt` [OrthogonalRows.lean:527](EffectiveMackeyGleason/OrthogonalRows.lean#L527)
- `EMG.OrthogonalRows.plane_of_scalar` [OrthogonalRows.lean:564](EffectiveMackeyGleason/OrthogonalRows.lean#L564)
- `EMG.OrthogonalRows.residual_direction` [OrthogonalRows.lean:595](EffectiveMackeyGleason/OrthogonalRows.lean#L595)
- `EMG.OrthogonalRows.meridian` [OrthogonalRows.lean:607](EffectiveMackeyGleason/OrthogonalRows.lean#L607)
- `EMG.OrthogonalRows.symmetrize` [OrthogonalRows.lean:640](EffectiveMackeyGleason/OrthogonalRows.lean#L640)
- `EMG.OrthogonalRows.center_of_charts` [OrthogonalRows.lean:667](EffectiveMackeyGleason/OrthogonalRows.lean#L667)
- `EMG.OrthogonalRows.rank_three` [OrthogonalRows.lean:684](EffectiveMackeyGleason/OrthogonalRows.lean#L684)
- `EMG.OrthogonalRows.rank_four` [OrthogonalRows.lean:685](EffectiveMackeyGleason/OrthogonalRows.lean#L685)
- `EMG.OrthogonalRows.three_value_charge` [OrthogonalRows.lean:687](EffectiveMackeyGleason/OrthogonalRows.lean#L687)
- `EMG.OrthogonalRows.real_single` [OrthogonalRows.lean:693](EffectiveMackeyGleason/OrthogonalRows.lean#L693)
- `EMG.OrthogonalRows.three_columns` [OrthogonalRows.lean:703](EffectiveMackeyGleason/OrthogonalRows.lean#L703)
- `EMG.OrthogonalRows.complexU_costs` [OrthogonalRows.lean:713](EffectiveMackeyGleason/OrthogonalRows.lean#L713)
- `EMG.OrthogonalRows.complexB_costs` [OrthogonalRows.lean:721](EffectiveMackeyGleason/OrthogonalRows.lean#L721)
- `EMG.OrthogonalRows.realU_costs` [OrthogonalRows.lean:729](EffectiveMackeyGleason/OrthogonalRows.lean#L729)
- `EMG.OrthogonalRows.realB_costs` [OrthogonalRows.lean:737](EffectiveMackeyGleason/OrthogonalRows.lean#L737)

**Pair (5)**

- `EMG.reassemble` [Pair.lean:17](EffectiveMackeyGleason/Pair.lean#L17)
- `EMG.net_fit` [Pair.lean:45](EffectiveMackeyGleason/Pair.lean#L45)
- `EMG.pull_data` [Pair.lean:75](EffectiveMackeyGleason/Pair.lean#L75)
- `EMG.single_pair` [Pair.lean:82](EffectiveMackeyGleason/Pair.lean#L82)
- `EMG.pair_modulus` [Pair.lean:100](EffectiveMackeyGleason/Pair.lean#L100)

**PanelBands (7)**

- `EMG.Panel.amounts` [PanelBands.lean:21](EffectiveMackeyGleason/PanelBands.lean#L21)
- `EMG.Panel.global_fit` [PanelBands.lean:54](EffectiveMackeyGleason/PanelBands.lean#L54)
- `EMG.Panel.theorem_of_bands` [PanelBands.lean:79](EffectiveMackeyGleason/PanelBands.lean#L79)
- `EMG.Panel.complex_unrestricted` [PanelBands.lean:88](EffectiveMackeyGleason/PanelBands.lean#L88)
- `EMG.Panel.complex_local_borel` [PanelBands.lean:95](EffectiveMackeyGleason/PanelBands.lean#L95)
- `EMG.Panel.real_unrestricted` [PanelBands.lean:102](EffectiveMackeyGleason/PanelBands.lean#L102)
- `EMG.Panel.real_local_borel` [PanelBands.lean:109](EffectiveMackeyGleason/PanelBands.lean#L109)

**PanelCenter (7)**

- `EMG.Panel.front` [PanelCenter.lean:26](EffectiveMackeyGleason/PanelCenter.lean#L26)
- `EMG.Panel.back` [PanelCenter.lean:29](EffectiveMackeyGleason/PanelCenter.lean#L29)
- `EMG.Panel.mass_pos` [PanelCenter.lean:53](EffectiveMackeyGleason/PanelCenter.lean#L53)
- `EMG.Panel.unit_pos` [PanelCenter.lean:55](EffectiveMackeyGleason/PanelCenter.lean#L55)
- `EMG.Panel.start` [PanelCenter.lean:58](EffectiveMackeyGleason/PanelCenter.lean#L58)
- `EMG.Panel.finish` [PanelCenter.lean:67](EffectiveMackeyGleason/PanelCenter.lean#L67)
- `EMG.Panel.expected` [PanelCenter.lean:76](EffectiveMackeyGleason/PanelCenter.lean#L76)

**PanelEstimate (4)**

- `EMG.Panel.finite` [PanelEstimate.lean:20](EffectiveMackeyGleason/PanelEstimate.lean#L20)
- `EMG.Panel.rounding` [PanelEstimate.lean:40](EffectiveMackeyGleason/PanelEstimate.lean#L40)
- `EMG.Panel.from_rectangles` [PanelEstimate.lean:46](EffectiveMackeyGleason/PanelEstimate.lean#L46)
- `EMG.Panel.pooled` [PanelEstimate.lean:50](EffectiveMackeyGleason/PanelEstimate.lean#L50)

**PanelExperiment (3)**

- `EMG.Panel.step_table` [PanelExperiment.lean:21](EffectiveMackeyGleason/PanelExperiment.lean#L21)
- `EMG.Panel.mean_stage` [PanelExperiment.lean:25](EffectiveMackeyGleason/PanelExperiment.lean#L25)
- `EMG.Panel.decay` [PanelExperiment.lean:37](EffectiveMackeyGleason/PanelExperiment.lean#L37)

**PanelJordan (3)**

- `EMG.Panel.jordan` [PanelJordan.lean:32](EffectiveMackeyGleason/PanelJordan.lean#L32)
- `EMG.Panel.jordan_unrestricted` [PanelJordan.lean:51](EffectiveMackeyGleason/PanelJordan.lean#L51)
- `EMG.Panel.jordan_local_borel` [PanelJordan.lean:58](EffectiveMackeyGleason/PanelJordan.lean#L58)

**PanelLocal (5)**

- `EMG.Panel.compare` [PanelLocal.lean:25](EffectiveMackeyGleason/PanelLocal.lean#L25)
- `EMG.Panel.three_fit` [PanelLocal.lean:43](EffectiveMackeyGleason/PanelLocal.lean#L43)
- `EMG.Panel.four_fit` [PanelLocal.lean:55](EffectiveMackeyGleason/PanelLocal.lean#L55)
- `EMG.Panel.column` [PanelLocal.lean:73](EffectiveMackeyGleason/PanelLocal.lean#L73)
- `EMG.Panel.infinite` [PanelLocal.lean:80](EffectiveMackeyGleason/PanelLocal.lean#L80)

**PanelTrials (5)**

- `EMG.Panel.Trial.error` [PanelTrials.lean:46](EffectiveMackeyGleason/PanelTrials.lean#L46)
- `EMG.Panel.path` [PanelTrials.lean:85](EffectiveMackeyGleason/PanelTrials.lean#L85)
- `EMG.Panel.flexible` [PanelTrials.lean:112](EffectiveMackeyGleason/PanelTrials.lean#L112)
- `EMG.Panel.unit_product` [PanelTrials.lean:125](EffectiveMackeyGleason/PanelTrials.lean#L125)
- `EMG.Panel.recursion` [PanelTrials.lean:128](EffectiveMackeyGleason/PanelTrials.lean#L128)

**Peeling (10)**

- `EMG.Peeling.Row.valid_walk` [Peeling.lean:39](EffectiveMackeyGleason/Peeling.lean#L39)
- `EMG.Peeling.Row.unchanged` [Peeling.lean:45](EffectiveMackeyGleason/Peeling.lean#L45)
- `EMG.Peeling.Row.telescope` [Peeling.lean:52](EffectiveMackeyGleason/Peeling.lean#L52)
- `EMG.Peeling.Row.estimate` [Peeling.lean:62](EffectiveMackeyGleason/Peeling.lean#L62)
- `EMG.Peeling.Grid.fit` [Peeling.lean:92](EffectiveMackeyGleason/Peeling.lean#L92)
- `EMG.Peeling.glue` [Peeling.lean:108](EffectiveMackeyGleason/Peeling.lean#L108)
- `EMG.Peeling.pull_fit` [Peeling.lean:136](EffectiveMackeyGleason/Peeling.lean#L136)
- `EMG.Peeling.construct` [Peeling.lean:173](EffectiveMackeyGleason/Peeling.lean#L173)
- `EMG.Peeling.five_six` [Peeling.lean:186](EffectiveMackeyGleason/Peeling.lean#L186)
- `EMG.Peeling.three_four` [Peeling.lean:192](EffectiveMackeyGleason/Peeling.lean#L192)

**PeelingBands (9)**

- `EMG.Peeling.Grid.shift_mean` [PeelingBands.lean:24](EffectiveMackeyGleason/PeelingBands.lean#L24)
- `EMG.Peeling.Grid.shift_value` [PeelingBands.lean:29](EffectiveMackeyGleason/PeelingBands.lean#L29)
- `EMG.Peeling.make_stage` [PeelingBands.lean:88](EffectiveMackeyGleason/PeelingBands.lean#L88)
- `EMG.Peeling.direction_fit` [PeelingBands.lean:102](EffectiveMackeyGleason/PeelingBands.lean#L102)
- `EMG.Peeling.complex_directions` [PeelingBands.lean:110](EffectiveMackeyGleason/PeelingBands.lean#L110)
- `EMG.Peeling.low_position` [PeelingBands.lean:120](EffectiveMackeyGleason/PeelingBands.lean#L120)
- `EMG.Peeling.band_fit` [PeelingBands.lean:146](EffectiveMackeyGleason/PeelingBands.lean#L146)
- `EMG.Peeling.low` [PeelingBands.lean:153](EffectiveMackeyGleason/PeelingBands.lean#L153)
- `EMG.Peeling.middle` [PeelingBands.lean:160](EffectiveMackeyGleason/PeelingBands.lean#L160)

**PeelingFit (7)**

- `EMG.Peeling.transfer` [PeelingFit.lean:16](EffectiveMackeyGleason/PeelingFit.lean#L16)
- `EMG.Peeling.half_difference` [PeelingFit.lean:41](EffectiveMackeyGleason/PeelingFit.lean#L41)
- `EMG.Peeling.directions` [PeelingFit.lean:67](EffectiveMackeyGleason/PeelingFit.lean#L67)
- `EMG.Peeling.mixed_error` [PeelingFit.lean:90](EffectiveMackeyGleason/PeelingFit.lean#L90)
- `EMG.Peeling.fixed_entry` [PeelingFit.lean:116](EffectiveMackeyGleason/PeelingFit.lean#L116)
- `EMG.Peeling.fixed_family` [PeelingFit.lean:132](EffectiveMackeyGleason/PeelingFit.lean#L132)
- `EMG.Peeling.even_price` [PeelingFit.lean:140](EffectiveMackeyGleason/PeelingFit.lean#L140)

**PeelingMiddle (5)**

- `EMG.Peeling.odd_data` [PeelingMiddle.lean:22](EffectiveMackeyGleason/PeelingMiddle.lean#L22)
- `EMG.Peeling.middle_position` [PeelingMiddle.lean:39](EffectiveMackeyGleason/PeelingMiddle.lean#L39)
- `EMG.Peeling.Grid.push_mean` [PeelingMiddle.lean:75](EffectiveMackeyGleason/PeelingMiddle.lean#L75)
- `EMG.Peeling.diagonal_fit` [PeelingMiddle.lean:80](EffectiveMackeyGleason/PeelingMiddle.lean#L80)
- `EMG.Peeling.middle_even` [PeelingMiddle.lean:90](EffectiveMackeyGleason/PeelingMiddle.lean#L90)

**PeelingOperator (7)**

- `EMG.Peeling.in_reverse` [PeelingOperator.lean:22](EffectiveMackeyGleason/PeelingOperator.lean#L22)
- `EMG.Peeling.in_flip` [PeelingOperator.lean:26](EffectiveMackeyGleason/PeelingOperator.lean#L26)
- `EMG.Peeling.opposite_flip` [PeelingOperator.lean:37](EffectiveMackeyGleason/PeelingOperator.lean#L37)
- `EMG.Peeling.walk_eq` [PeelingOperator.lean:58](EffectiveMackeyGleason/PeelingOperator.lean#L58)
- `EMG.Peeling.left_disjoint` [PeelingOperator.lean:66](EffectiveMackeyGleason/PeelingOperator.lean#L66)
- `EMG.Peeling.entry_fixed` [PeelingOperator.lean:72](EffectiveMackeyGleason/PeelingOperator.lean#L72)
- `EMG.Peeling.row_estimate` [PeelingOperator.lean:106](EffectiveMackeyGleason/PeelingOperator.lean#L106)

**Penalty (12)**

- `EMG.Penalty.base_value` [Penalty.lean:11](EffectiveMackeyGleason/Penalty.lean#L11)
- `EMG.Penalty.select` [Penalty.lean:21](EffectiveMackeyGleason/Penalty.lean#L21)
- `EMG.Penalty.insert` [Penalty.lean:37](EffectiveMackeyGleason/Penalty.lean#L37)
- `EMG.Penalty.variation` [Penalty.lean:48](EffectiveMackeyGleason/Penalty.lean#L48)
- `EMG.Penalty.positive_part` [Penalty.lean:54](EffectiveMackeyGleason/Penalty.lean#L54)
- `EMG.Penalty.total_mass` [Penalty.lean:57](EffectiveMackeyGleason/Penalty.lean#L57)
- `EMG.Penalty.deletion` [Penalty.lean:61](EffectiveMackeyGleason/Penalty.lean#L61)
- `EMG.Penalty.complement` [Penalty.lean:73](EffectiveMackeyGleason/Penalty.lean#L73)
- `EMG.Penalty.reflected` [Penalty.lean:82](EffectiveMackeyGleason/Penalty.lean#L82)
- `EMG.Penalty.central` [Penalty.lean:96](EffectiveMackeyGleason/Penalty.lean#L96)
- `EMG.Penalty.average` [Penalty.lean:104](EffectiveMackeyGleason/Penalty.lean#L104)
- `EMG.Penalty.potential` [Penalty.lean:113](EffectiveMackeyGleason/Penalty.lean#L113)

**Phases (8)**

- `EMG.Cascade.range_rate` [Phases.lean:38](EffectiveMackeyGleason/Phases.lean#L38)
- `EMG.Cascade.seven_factor` [Phases.lean:42](EffectiveMackeyGleason/Phases.lean#L42)
- `EMG.Cascade.joint_factor` [Phases.lean:45](EffectiveMackeyGleason/Phases.lean#L45)
- `EMG.Cascade.pure_factor` [Phases.lean:48](EffectiveMackeyGleason/Phases.lean#L48)
- `EMG.Cascade.discount` [Phases.lean:51](EffectiveMackeyGleason/Phases.lean#L51)
- `EMG.Cascade.shape_start` [Phases.lean:57](EffectiveMackeyGleason/Phases.lean#L57)
- `EMG.Cascade.shape_end` [Phases.lean:64](EffectiveMackeyGleason/Phases.lean#L64)
- `EMG.Cascade.average` [Phases.lean:79](EffectiveMackeyGleason/Phases.lean#L79)

**Pinch (6)**

- `EMG.Realize.route_odd_ge_one` [Pinch.lean:13](EffectiveMackeyGleason/Pinch.lean#L13)
- `EMG.Realize.pair_of_fit` [Pinch.lean:22](EffectiveMackeyGleason/Pinch.lean#L22)
- `EMG.Realize.even_of_fit` [Pinch.lean:31](EffectiveMackeyGleason/Pinch.lean#L31)
- `EMG.Realize.readout_additive` [Pinch.lean:42](EffectiveMackeyGleason/Pinch.lean#L42)
- `EMG.Realize.projectionFit_readout` [Pinch.lean:56](EffectiveMackeyGleason/Pinch.lean#L56)
- `EMG.Realize.matrix_even_of_fit` [Pinch.lean:70](EffectiveMackeyGleason/Pinch.lean#L70)

**PinchBlocks (9)**

- `EMG.Realize.block_inside` [PinchBlocks.lean:19](EffectiveMackeyGleason/PinchBlocks.lean#L19)
- `EMG.Realize.block_other` [PinchBlocks.lean:29](EffectiveMackeyGleason/PinchBlocks.lean#L29)
- `EMG.Realize.block_recover` [PinchBlocks.lean:34](EffectiveMackeyGleason/PinchBlocks.lean#L34)
- `EMG.Realize.split_absorb` [PinchBlocks.lean:52](EffectiveMackeyGleason/PinchBlocks.lean#L52)
- `EMG.Realize.flip_supported` [PinchBlocks.lean:57](EffectiveMackeyGleason/PinchBlocks.lean#L57)
- `EMG.Realize.blockMean_apply` [PinchBlocks.lean:74](EffectiveMackeyGleason/PinchBlocks.lean#L74)
- `EMG.Realize.blockMean_pair` [PinchBlocks.lean:77](EffectiveMackeyGleason/PinchBlocks.lean#L77)
- `EMG.Realize.blockMean_supported` [PinchBlocks.lean:81](EffectiveMackeyGleason/PinchBlocks.lean#L81)
- `EMG.Realize.blockMean_commutes` [PinchBlocks.lean:85](EffectiveMackeyGleason/PinchBlocks.lean#L85)

**PinchCut (2)**

- `EMG.Realize.blockOdd_bound` [PinchCut.lean:13](EffectiveMackeyGleason/PinchCut.lean#L13)
- `EMG.Realize.blockGrid_exists` [PinchCut.lean:23](EffectiveMackeyGleason/PinchCut.lean#L23)

**PinchFinite (3)**

- `EMG.Realize.projectionFit_of_fits` [PinchFinite.lean:12](EffectiveMackeyGleason/PinchFinite.lean#L12)
- `EMG.Realize.even_of_matrix_fits` [PinchFinite.lean:22](EffectiveMackeyGleason/PinchFinite.lean#L22)
- `EMG.Realize.matrix_inputs_of_fit` [PinchFinite.lean:28](EffectiveMackeyGleason/PinchFinite.lean#L28)

**PinchGrid (6)**

- `EMG.Realize.blockMean_star` [PinchGrid.lean:13](EffectiveMackeyGleason/PinchGrid.lean#L13)
- `EMG.Realize.block_level` [PinchGrid.lean:20](EffectiveMackeyGleason/PinchGrid.lean#L20)
- `EMG.Realize.blockGrid_mean` [PinchGrid.lean:48](EffectiveMackeyGleason/PinchGrid.lean#L48)
- `EMG.Realize.blockGrid_value` [PinchGrid.lean:54](EffectiveMackeyGleason/PinchGrid.lean#L54)
- `EMG.Realize.ProjectionFit.nonneg` [PinchGrid.lean:65](EffectiveMackeyGleason/PinchGrid.lean#L65)
- `EMG.Realize.blockGrid_bounds` [PinchGrid.lean:68](EffectiveMackeyGleason/PinchGrid.lean#L68)

**PinchSpectral (2)**

- `EMG.Realize.calc_commutes` [PinchSpectral.lean:11](EffectiveMackeyGleason/PinchSpectral.lean#L11)
- `EMG.Realize.calc_supported` [PinchSpectral.lean:42](EffectiveMackeyGleason/PinchSpectral.lean#L42)

**PlaneBasis (4)**

- `EMG.FinitePlane.coefficient_bound` [PlaneBasis.lean:12](EffectiveMackeyGleason/PlaneBasis.lean#L12)
- `EMG.FinitePlane.truncation` [PlaneBasis.lean:16](EffectiveMackeyGleason/PlaneBasis.lean#L16)
- `EMG.FinitePlane.coefficient_mass` [PlaneBasis.lean:38](EffectiveMackeyGleason/PlaneBasis.lean#L38)
- `EMG.FinitePlane.size` [PlaneBasis.lean:67](EffectiveMackeyGleason/PlaneBasis.lean#L67)

**PlaneCuts (5)**

- `EMG.Realize.route_margin` [PlaneCuts.lean:12](EffectiveMackeyGleason/PlaneCuts.lean#L12)
- `EMG.Realize.scale_inputs` [PlaneCuts.lean:16](EffectiveMackeyGleason/PlaneCuts.lean#L16)
- `EMG.Realize.compatible_of_fit` [PlaneCuts.lean:42](EffectiveMackeyGleason/PlaneCuts.lean#L42)
- `EMG.Realize.cuts_unrestricted` [PlaneCuts.lean:49](EffectiveMackeyGleason/PlaneCuts.lean#L49)
- `EMG.Realize.cuts_local_borel` [PlaneCuts.lean:54](EffectiveMackeyGleason/PlaneCuts.lean#L54)

**PlaneExtension (3)**

- `EMG.FinitePlane.rotate_ray` [PlaneExtension.lean:16](EffectiveMackeyGleason/PlaneExtension.lean#L16)
- `EMG.FinitePlane.ray_fit` [PlaneExtension.lean:24](EffectiveMackeyGleason/PlaneExtension.lean#L24)
- `EMG.FinitePlane.extension` [PlaneExtension.lean:48](EffectiveMackeyGleason/PlaneExtension.lean#L48)

**PlaneGlue (4)**

- `EMG.FinitePlane.expand_step` [PlaneGlue.lean:13](EffectiveMackeyGleason/PlaneGlue.lean#L13)
- `EMG.FinitePlane.even_neg` [PlaneGlue.lean:37](EffectiveMackeyGleason/PlaneGlue.lean#L37)
- `EMG.FinitePlane.even_fit` [PlaneGlue.lean:40](EffectiveMackeyGleason/PlaneGlue.lean#L40)
- `EMG.FinitePlane.gluing` [PlaneGlue.lean:54](EffectiveMackeyGleason/PlaneGlue.lean#L54)

**PlanePolar (7)**

- `EMG.FinitePlane.sym_swap` [PlanePolar.lean:19](EffectiveMackeyGleason/PlanePolar.lean#L19)
- `EMG.FinitePlane.sym_self` [PlanePolar.lean:24](EffectiveMackeyGleason/PlanePolar.lean#L24)
- `EMG.FinitePlane.sym_combine` [PlanePolar.lean:29](EffectiveMackeyGleason/PlanePolar.lean#L29)
- `EMG.FinitePlane.sym_diff` [PlanePolar.lean:37](EffectiveMackeyGleason/PlanePolar.lean#L37)
- `EMG.FinitePlane.polar_close` [PlanePolar.lean:49](EffectiveMackeyGleason/PlanePolar.lean#L49)
- `EMG.FinitePlane.local_step` [PlanePolar.lean:68](EffectiveMackeyGleason/PlanePolar.lean#L68)
- `EMG.FinitePlane.diagonal_error` [PlanePolar.lean:98](EffectiveMackeyGleason/PlanePolar.lean#L98)

**PlaneTheorem (5)**

- `EMG.FinitePlane.chart_unrestricted` [PlaneTheorem.lean:18](EffectiveMackeyGleason/PlaneTheorem.lean#L18)
- `EMG.FinitePlane.chart_borel` [PlaneTheorem.lean:44](EffectiveMackeyGleason/PlaneTheorem.lean#L44)
- `EMG.FinitePlane.unrestricted` [PlaneTheorem.lean:54](EffectiveMackeyGleason/PlaneTheorem.lean#L54)
- `EMG.FinitePlane.local_borel` [PlaneTheorem.lean:61](EffectiveMackeyGleason/PlaneTheorem.lean#L61)
- `EMG.FinitePlane.exact_extension` [PlaneTheorem.lean:67](EffectiveMackeyGleason/PlaneTheorem.lean#L67)

**PolarForm (6)**

- `EMG.FinitePlane.polar_smul` [PolarForm.lean:10](EffectiveMackeyGleason/PolarForm.lean#L10)
- `EMG.FinitePlane.polar_transfer` [PolarForm.lean:18](EffectiveMackeyGleason/PolarForm.lean#L18)
- `EMG.FinitePlane.polar_sum` [PolarForm.lean:28](EffectiveMackeyGleason/PolarForm.lean#L28)
- `EMG.FinitePlane.polarColumn_ray` [PolarForm.lean:43](EffectiveMackeyGleason/PolarForm.lean#L43)
- `EMG.FinitePlane.polarFunctional_ray` [PolarForm.lean:61](EffectiveMackeyGleason/PolarForm.lean#L61)
- `EMG.FinitePlane.represent` [PolarForm.lean:68](EffectiveMackeyGleason/PolarForm.lean#L68)

**Poles (19)**

- `EMG.Poles.perm` [Poles.lean:35](EffectiveMackeyGleason/Poles.lean#L35)
- `EMG.Poles.normal` [Poles.lean:38](EffectiveMackeyGleason/Poles.lean#L38)
- `EMG.Poles.meridian` [Poles.lean:44](EffectiveMackeyGleason/Poles.lean#L44)
- `EMG.Poles.rotate` [Poles.lean:50](EffectiveMackeyGleason/Poles.lean#L50)
- `EMG.Poles.prescribed` [Poles.lean:67](EffectiveMackeyGleason/Poles.lean#L67)
- `EMG.Poles.bottom` [Poles.lean:94](EffectiveMackeyGleason/Poles.lean#L94)
- `EMG.Poles.tangent_sum` [Poles.lean:98](EffectiveMackeyGleason/Poles.lean#L98)
- `EMG.Poles.tangent` [Poles.lean:118](EffectiveMackeyGleason/Poles.lean#L118)
- `EMG.Poles.advance` [Poles.lean:141](EffectiveMackeyGleason/Poles.lean#L141)
- `EMG.Poles.drift` [Poles.lean:149](EffectiveMackeyGleason/Poles.lean#L149)
- `EMG.Poles.adjust` [Poles.lean:170](EffectiveMackeyGleason/Poles.lean#L170)
- `EMG.Poles.walk` [Poles.lean:193](EffectiveMackeyGleason/Poles.lean#L193)
- `EMG.Poles.compare` [Poles.lean:209](EffectiveMackeyGleason/Poles.lean#L209)
- `EMG.Poles.polar_cap` [Poles.lean:248](EffectiveMackeyGleason/Poles.lean#L248)
- `EMG.Poles.cap` [Poles.lean:284](EffectiveMackeyGleason/Poles.lean#L284)
- `EMG.Poles.cap_inside` [Poles.lean:317](EffectiveMackeyGleason/Poles.lean#L317)
- `EMG.Poles.pivot` [Poles.lean:334](EffectiveMackeyGleason/Poles.lean#L334)
- `EMG.Poles.transfer` [Poles.lean:352](EffectiveMackeyGleason/Poles.lean#L352)
- `EMG.Poles.smooth` [Poles.lean:403](EffectiveMackeyGleason/Poles.lean#L403)

**PooledAssembly (8)**

- `EMG.Pooled.join_empty_left` [PooledAssembly.lean:13](EffectiveMackeyGleason/PooledAssembly.lean#L13)
- `EMG.Pooled.join_empty_right` [PooledAssembly.lean:21](EffectiveMackeyGleason/PooledAssembly.lean#L21)
- `EMG.Pooled.SumsInto.padded_sum` [PooledAssembly.lean:33](EffectiveMackeyGleason/PooledAssembly.lean#L33)
- `EMG.Pooled.Shared.of_sums` [PooledAssembly.lean:45](EffectiveMackeyGleason/PooledAssembly.lean#L45)
- `EMG.Pooled.Window.band_mono` [PooledAssembly.lean:80](EffectiveMackeyGleason/PooledAssembly.lean#L80)
- `EMG.Pooled.Window.ClosedSums.sumsInto` [PooledAssembly.lean:83](EffectiveMackeyGleason/PooledAssembly.lean#L83)
- `EMG.Pooled.Window.Estimate.canFit` [PooledAssembly.lean:95](EffectiveMackeyGleason/PooledAssembly.lean#L95)
- `EMG.Pooled.Window.shared` [PooledAssembly.lean:102](EffectiveMackeyGleason/PooledAssembly.lean#L102)

**PooledBudget (14)**

- `EMG.Pooled.empty_best` [PooledBudget.lean:21](EffectiveMackeyGleason/PooledBudget.lean#L21)
- `EMG.Pooled.CanFit.of_fit` [PooledBudget.lean:31](EffectiveMackeyGleason/PooledBudget.lean#L31)
- `EMG.Pooled.canFit_iff` [PooledBudget.lean:35](EffectiveMackeyGleason/PooledBudget.lean#L35)
- `EMG.Pooled.empty_mem` [PooledBudget.lean:56](EffectiveMackeyGleason/PooledBudget.lean#L56)
- `EMG.Pooled.cost_le` [PooledBudget.lean:59](EffectiveMackeyGleason/PooledBudget.lean#L59)
- `EMG.Pooled.cost_approach` [PooledBudget.lean:64](EffectiveMackeyGleason/PooledBudget.lean#L64)
- `EMG.Pooled.best_le_cost` [PooledBudget.lean:69](EffectiveMackeyGleason/PooledBudget.lean#L69)
- `EMG.Pooled.cost_empty` [PooledBudget.lean:78](EffectiveMackeyGleason/PooledBudget.lean#L78)
- `EMG.Pooled.Shared.individual` [PooledBudget.lean:93](EffectiveMackeyGleason/PooledBudget.lean#L93)
- `EMG.Pooled.Shared.pair` [PooledBudget.lean:107](EffectiveMackeyGleason/PooledBudget.lean#L107)
- `EMG.Pooled.Shared.three` [PooledBudget.lean:117](EffectiveMackeyGleason/PooledBudget.lean#L117)
- `EMG.Pooled.Shared.bounds` [PooledBudget.lean:129](EffectiveMackeyGleason/PooledBudget.lean#L129)
- `EMG.Pooled.budget` [PooledBudget.lean:136](EffectiveMackeyGleason/PooledBudget.lean#L136)
- `EMG.Pooled.weighted` [PooledBudget.lean:141](EffectiveMackeyGleason/PooledBudget.lean#L141)

**PooledCorner (5)**

- `EMG.Pooled.Window.loss_eq` [PooledCorner.lean:36](EffectiveMackeyGleason/PooledCorner.lean#L36)
- `EMG.Pooled.Window.best_eq` [PooledCorner.lean:40](EffectiveMackeyGleason/PooledCorner.lean#L40)
- `EMG.Pooled.Window.cost_eq` [PooledCorner.lean:60](EffectiveMackeyGleason/PooledCorner.lean#L60)
- `EMG.Pooled.Window.CornerEstimate.extend` [PooledCorner.lean:82](EffectiveMackeyGleason/PooledCorner.lean#L82)
- `EMG.Pooled.Window.corner_budget` [PooledCorner.lean:91](EffectiveMackeyGleason/PooledCorner.lean#L91)

**PooledProjection (13)**

- `EMG.Pooled.reflect_twice` [PooledProjection.lean:20](EffectiveMackeyGleason/PooledProjection.lean#L20)
- `EMG.Pooled.switch_reflect` [PooledProjection.lean:23](EffectiveMackeyGleason/PooledProjection.lean#L23)
- `EMG.Pooled.reflect_coordinate` [PooledProjection.lean:27](EffectiveMackeyGleason/PooledProjection.lean#L27)
- `EMG.Pooled.Window.coordinate_norm` [PooledProjection.lean:58](EffectiveMackeyGleason/PooledProjection.lean#L58)
- `EMG.Pooled.support_right` [PooledProjection.lean:90](EffectiveMackeyGleason/PooledProjection.lean#L90)
- `EMG.Pooled.separate` [PooledProjection.lean:94](EffectiveMackeyGleason/PooledProjection.lean#L94)
- `EMG.Pooled.switch_inside` [PooledProjection.lean:98](EffectiveMackeyGleason/PooledProjection.lean#L98)
- `EMG.Pooled.turn_restrict` [PooledProjection.lean:111](EffectiveMackeyGleason/PooledProjection.lean#L111)
- `EMG.Pooled.switch_sum` [PooledProjection.lean:120](EffectiveMackeyGleason/PooledProjection.lean#L120)
- `EMG.Pooled.Window.sample_inside` [PooledProjection.lean:144](EffectiveMackeyGleason/PooledProjection.lean#L144)
- `EMG.Pooled.Window.Sum.samples` [PooledProjection.lean:148](EffectiveMackeyGleason/PooledProjection.lean#L148)
- `EMG.Pooled.Window.Sum.coordinates` [PooledProjection.lean:155](EffectiveMackeyGleason/PooledProjection.lean#L155)
- `EMG.Pooled.Window.Sum.join` [PooledProjection.lean:166](EffectiveMackeyGleason/PooledProjection.lean#L166)

**PooledResidual (20)**

- `EMG.Pooled.oddPart_flip` [PooledResidual.lean:15](EffectiveMackeyGleason/PooledResidual.lean#L15)
- `EMG.Pooled.oddPart_split` [PooledResidual.lean:20](EffectiveMackeyGleason/PooledResidual.lean#L20)
- `EMG.Pooled.Rectangle.residual_flip` [PooledResidual.lean:56](EffectiveMackeyGleason/PooledResidual.lean#L56)
- `EMG.Pooled.Rectangle.orient` [PooledResidual.lean:63](EffectiveMackeyGleason/PooledResidual.lean#L63)
- `EMG.Pooled.Rectangle.residuals_bounded` [PooledResidual.lean:68](EffectiveMackeyGleason/PooledResidual.lean#L68)
- `EMG.Pooled.Rectangle.residual_le_loss` [PooledResidual.lean:77](EffectiveMackeyGleason/PooledResidual.lean#L77)
- `EMG.Pooled.Rectangle.loss_nonneg` [PooledResidual.lean:80](EffectiveMackeyGleason/PooledResidual.lean#L80)
- `EMG.Pooled.Rectangle.loss_le` [PooledResidual.lean:84](EffectiveMackeyGleason/PooledResidual.lean#L84)
- `EMG.Pooled.Rectangle.approach` [PooledResidual.lean:91](EffectiveMackeyGleason/PooledResidual.lean#L91)
- `EMG.Pooled.Rectangle.best_nonneg` [PooledResidual.lean:100](EffectiveMackeyGleason/PooledResidual.lean#L100)
- `EMG.Pooled.Rectangle.best_le_loss` [PooledResidual.lean:105](EffectiveMackeyGleason/PooledResidual.lean#L105)
- `EMG.Pooled.Rectangle.best_le` [PooledResidual.lean:110](EffectiveMackeyGleason/PooledResidual.lean#L110)
- `EMG.Pooled.Rectangle.le_best` [PooledResidual.lean:113](EffectiveMackeyGleason/PooledResidual.lean#L113)
- `EMG.Pooled.Rectangle.near_best` [PooledResidual.lean:118](EffectiveMackeyGleason/PooledResidual.lean#L118)
- `EMG.Pooled.Join.residual_split` [PooledResidual.lean:135](EffectiveMackeyGleason/PooledResidual.lean#L135)
- `EMG.Pooled.Join.loss_pair` [PooledResidual.lean:146](EffectiveMackeyGleason/PooledResidual.lean#L146)
- `EMG.Pooled.Join.residual_three` [PooledResidual.lean:160](EffectiveMackeyGleason/PooledResidual.lean#L160)
- `EMG.Pooled.Join.loss_three` [PooledResidual.lean:171](EffectiveMackeyGleason/PooledResidual.lean#L171)
- `EMG.Pooled.Join.best_pair` [PooledResidual.lean:185](EffectiveMackeyGleason/PooledResidual.lean#L185)
- `EMG.Pooled.Join.best_three` [PooledResidual.lean:192](EffectiveMackeyGleason/PooledResidual.lean#L192)

**Potentials (42)**

- `EMG.Potentials.sign_test` [Potentials.lean:19](EffectiveMackeyGleason/Potentials.lean#L19)
- `EMG.Potentials.positive_root` [Potentials.lean:37](EffectiveMackeyGleason/Potentials.lean#L37)
- `EMG.Potentials.root_block` [Potentials.lean:42](EffectiveMackeyGleason/Potentials.lean#L42)
- `EMG.Potentials.root_blocks` [Potentials.lean:48](EffectiveMackeyGleason/Potentials.lean#L48)
- `EMG.Potentials.pinch_average` [Potentials.lean:57](EffectiveMackeyGleason/Potentials.lean#L57)
- `EMG.Potentials.root_cross` [Potentials.lean:61](EffectiveMackeyGleason/Potentials.lean#L61)
- `EMG.Potentials.signed_mass` [Potentials.lean:66](EffectiveMackeyGleason/Potentials.lean#L66)
- `EMG.Potentials.signed_root` [Potentials.lean:72](EffectiveMackeyGleason/Potentials.lean#L72)
- `EMG.Potentials.cost_bdd` [Potentials.lean:91](EffectiveMackeyGleason/Potentials.lean#L91)
- `EMG.Potentials.radius_le` [Potentials.lean:96](EffectiveMackeyGleason/Potentials.lean#L96)
- `EMG.Potentials.gap_finite` [Potentials.lean:104](EffectiveMackeyGleason/Potentials.lean#L104)
- `EMG.Potentials.gap_hilbert` [Potentials.lean:116](EffectiveMackeyGleason/Potentials.lean#L116)
- `EMG.Potentials.descent_curve` [Potentials.lean:128](EffectiveMackeyGleason/Potentials.lean#L128)
- `EMG.Potentials.block_of_sign` [Potentials.lean:179](EffectiveMackeyGleason/Potentials.lean#L179)
- `EMG.Potentials.block_estimate` [Potentials.lean:192](EffectiveMackeyGleason/Potentials.lean#L192)
- `EMG.Potentials.cut_estimate` [Potentials.lean:208](EffectiveMackeyGleason/Potentials.lean#L208)
- `EMG.Potentials.calculus_of_cuts` [Potentials.lean:213](EffectiveMackeyGleason/Potentials.lean#L213)
- `EMG.Potentials.residual_modulus` [Potentials.lean:240](EffectiveMackeyGleason/Potentials.lean#L240)
- `EMG.Potentials.energy_descent` [Potentials.lean:255](EffectiveMackeyGleason/Potentials.lean#L255)
- `EMG.Potentials.normalized_direction` [Potentials.lean:277](EffectiveMackeyGleason/Potentials.lean#L277)
- `EMG.Potentials.energy_bdd` [Potentials.lean:289](EffectiveMackeyGleason/Potentials.lean#L289)
- `EMG.Potentials.cubic_drop` [Potentials.lean:295](EffectiveMackeyGleason/Potentials.lean#L295)
- `EMG.Potentials.residual_gap` [Potentials.lean:300](EffectiveMackeyGleason/Potentials.lean#L300)
- `EMG.Potentials.near_stationary` [Potentials.lean:315](EffectiveMackeyGleason/Potentials.lean#L315)
- `EMG.Potentials.minimizing_residual` [Potentials.lean:327](EffectiveMackeyGleason/Potentials.lean#L327)
- `EMG.Potentials.finite_poincare` [Potentials.lean:343](EffectiveMackeyGleason/Potentials.lean#L343)
- `EMG.Potentials.radius_transport` [Potentials.lean:374](EffectiveMackeyGleason/Potentials.lean#L374)
- `EMG.Potentials.variation_contract` [Potentials.lean:386](EffectiveMackeyGleason/Potentials.lean#L386)
- `EMG.Potentials.corner_limit` [Potentials.lean:392](EffectiveMackeyGleason/Potentials.lean#L392)
- `EMG.Potentials.dense_transfer` [Potentials.lean:413](EffectiveMackeyGleason/Potentials.lean#L413)
- `EMG.Potentials.load_bound` [Potentials.lean:434](EffectiveMackeyGleason/Potentials.lean#L434)
- `EMG.Potentials.dual_support` [Potentials.lean:445](EffectiveMackeyGleason/Potentials.lean#L445)
- `EMG.Potentials.ball_support` [Potentials.lean:451](EffectiveMackeyGleason/Potentials.lean#L451)
- `EMG.Potentials.edge_support` [Potentials.lean:475](EffectiveMackeyGleason/Potentials.lean#L475)
- `EMG.Potentials.dense_convergence` [Potentials.lean:506](EffectiveMackeyGleason/Potentials.lean#L506)
- `EMG.Potentials.finite_corners` [Potentials.lean:520](EffectiveMackeyGleason/Potentials.lean#L520)
- `EMG.Potentials.radius_lipschitz` [Potentials.lean:538](EffectiveMackeyGleason/Potentials.lean#L538)
- `EMG.Potentials.predual_load` [Potentials.lean:549](EffectiveMackeyGleason/Potentials.lean#L549)
- `EMG.Potentials.divergence_zero` [Potentials.lean:567](EffectiveMackeyGleason/Potentials.lean#L567)
- `EMG.Potentials.divergence_pairing` [Potentials.lean:573](EffectiveMackeyGleason/Potentials.lean#L573)
- `EMG.Potentials.divergence_support` [Potentials.lean:585](EffectiveMackeyGleason/Potentials.lean#L585)
- `EMG.Potentials.support_comparison` [Potentials.lean:592](EffectiveMackeyGleason/Potentials.lean#L592)

**Pricing (5)**

- `EMG.Pricing.scaling` [Pricing.lean:14](EffectiveMackeyGleason/Pricing.lean#L14)
- `EMG.Pricing.size_pos` [Pricing.lean:24](EffectiveMackeyGleason/Pricing.lean#L24)
- `EMG.Pricing.bound` [Pricing.lean:29](EffectiveMackeyGleason/Pricing.lean#L29)
- `EMG.Pricing.separator` [Pricing.lean:43](EffectiveMackeyGleason/Pricing.lean#L43)
- `EMG.Pricing.local_separator` [Pricing.lean:105](EffectiveMackeyGleason/Pricing.lean#L105)

**Projection (9)**

- `EMG.Operator.compact_dual` [Projection.lean:13](EffectiveMackeyGleason/Projection.lean#L13)
- `EMG.Operator.restrict_datum` [Projection.lean:40](EffectiveMackeyGleason/Projection.lean#L40)
- `EMG.Operator.qg_uniform` [Projection.lean:47](EffectiveMackeyGleason/Projection.lean#L47)
- `EMG.Operator.lift_of_reductions` [Projection.lean:80](EffectiveMackeyGleason/Projection.lean#L80)
- `EMG.Operator.uniform_iff_linear` [Projection.lean:98](EffectiveMackeyGleason/Projection.lean#L98)
- `EMG.Operator.all_pairs` [Projection.lean:110](EffectiveMackeyGleason/Projection.lean#L110)
- `EMG.Operator.quotient_iff` [Projection.lean:137](EffectiveMackeyGleason/Projection.lean#L137)
- `EMG.Operator.norm_closure` [Projection.lean:146](EffectiveMackeyGleason/Projection.lean#L146)
- `EMG.Operator.centered_borel` [Projection.lean:174](EffectiveMackeyGleason/Projection.lean#L174)

**Projective (8)**

- `EMG.Projective.lift_pt` [Projective.lean:16](EffectiveMackeyGleason/Projective.lean#L16)
- `EMG.Projective.realize_motion` [Projective.lean:24](EffectiveMackeyGleason/Projective.lean#L24)
- `EMG.Projective.real_form` [Projective.lean:48](EffectiveMackeyGleason/Projective.lean#L48)
- `EMG.Projective.incidence` [Projective.lean:57](EffectiveMackeyGleason/Projective.lean#L57)
- `EMG.Projective.in_range` [Projective.lean:66](EffectiveMackeyGleason/Projective.lean#L66)
- `EMG.Projective.move_pair` [Projective.lean:74](EffectiveMackeyGleason/Projective.lean#L74)
- `EMG.Projective.axes` [Projective.lean:89](EffectiveMackeyGleason/Projective.lean#L89)
- `EMG.Projective.coordinates` [Projective.lean:101](EffectiveMackeyGleason/Projective.lean#L101)

**Proper (6)**

- `EMG.growth_comp` [Proper.lean:10](EffectiveMackeyGleason/Proper.lean#L10)
- `EMG.homog_comp` [Proper.lean:14](EffectiveMackeyGleason/Proper.lean#L14)
- `EMG.copies_bound` [Proper.lean:26](EffectiveMackeyGleason/Proper.lean#L26)
- `EMG.fixed_columns` [Proper.lean:53](EffectiveMackeyGleason/Proper.lean#L53)
- `EMG.proper_images` [Proper.lean:60](EffectiveMackeyGleason/Proper.lean#L60)
- `EMG.proper_lift` [Proper.lean:82](EffectiveMackeyGleason/Proper.lean#L82)

**Quotient (55)**

- `EMG.Quotient.supNorm_le` [Quotient.lean:23](EffectiveMackeyGleason/Quotient.lean#L23)
- `EMG.Quotient.le_supNorm` [Quotient.lean:28](EffectiveMackeyGleason/Quotient.lean#L28)
- `EMG.Quotient.bounded_sub` [Quotient.lean:33](EffectiveMackeyGleason/Quotient.lean#L33)
- `EMG.Quotient.defect_le` [Quotient.lean:64](EffectiveMackeyGleason/Quotient.lean#L64)
- `EMG.Quotient.defect_bound` [Quotient.lean:70](EffectiveMackeyGleason/Quotient.lean#L70)
- `EMG.Quotient.zero_error` [Quotient.lean:79](EffectiveMackeyGleason/Quotient.lean#L79)
- `EMG.Quotient.error_nonneg` [Quotient.lean:82](EffectiveMackeyGleason/Quotient.lean#L82)
- `EMG.Quotient.costs_nonempty` [Quotient.lean:103](EffectiveMackeyGleason/Quotient.lean#L103)
- `EMG.Quotient.costs_below` [Quotient.lean:107](EffectiveMackeyGleason/Quotient.lean#L107)
- `EMG.Quotient.approx` [Quotient.lean:113](EffectiveMackeyGleason/Quotient.lean#L113)
- `EMG.Quotient.dist_le` [Quotient.lean:119](EffectiveMackeyGleason/Quotient.lean#L119)
- `EMG.Quotient.le_dist` [Quotient.lean:122](EffectiveMackeyGleason/Quotient.lean#L122)
- `EMG.Quotient.pull_bounded` [Quotient.lean:156](EffectiveMackeyGleason/Quotient.lean#L156)
- `EMG.Quotient.pull_norm` [Quotient.lean:160](EffectiveMackeyGleason/Quotient.lean#L160)
- `EMG.Quotient.pull_defect_iff` [Quotient.lean:167](EffectiveMackeyGleason/Quotient.lean#L167)
- `EMG.Quotient.pull_defect` [Quotient.lean:175](EffectiveMackeyGleason/Quotient.lean#L175)
- `EMG.Quotient.close_limit` [Quotient.lean:186](EffectiveMackeyGleason/Quotient.lean#L186)
- `EMG.Quotient.tail_fit` [Quotient.lean:190](EffectiveMackeyGleason/Quotient.lean#L190)
- `EMG.Quotient.descend_fit` [Quotient.lean:201](EffectiveMackeyGleason/Quotient.lean#L201)
- `EMG.Quotient.pull_distance` [Quotient.lean:206](EffectiveMackeyGleason/Quotient.lean#L206)
- `EMG.Quotient.pull_normal` [Quotient.lean:216](EffectiveMackeyGleason/Quotient.lean#L216)
- `EMG.Quotient.pullback` [Quotient.lean:226](EffectiveMackeyGleason/Quotient.lean#L226)
- `EMG.Quotient.finite_le_distance` [Quotient.lean:231](EffectiveMackeyGleason/Quotient.lean#L231)
- `EMG.Quotient.small_scale` [Quotient.lean:252](EffectiveMackeyGleason/Quotient.lean#L252)
- `EMG.Quotient.residual_defect` [Quotient.lean:263](EffectiveMackeyGleason/Quotient.lean#L263)
- `EMG.Quotient.split_error` [Quotient.lean:271](EffectiveMackeyGleason/Quotient.lean#L271)
- `EMG.Quotient.residual_modulus` [Quotient.lean:276](EffectiveMackeyGleason/Quotient.lean#L276)
- `EMG.Quotient.fiber_estimate` [Quotient.lean:284](EffectiveMackeyGleason/Quotient.lean#L284)
- `EMG.Quotient.fiber_bounds` [Quotient.lean:307](EffectiveMackeyGleason/Quotient.lean#L307)
- `EMG.Quotient.midpoint_near` [Quotient.lean:318](EffectiveMackeyGleason/Quotient.lean#L318)
- `EMG.Quotient.bounded_down` [Quotient.lean:339](EffectiveMackeyGleason/Quotient.lean#L339)
- `EMG.Quotient.perturb_defect` [Quotient.lean:348](EffectiveMackeyGleason/Quotient.lean#L348)
- `EMG.Quotient.dist_shift_le` [Quotient.lean:358](EffectiveMackeyGleason/Quotient.lean#L358)
- `EMG.Quotient.distance_perturb` [Quotient.lean:370](EffectiveMackeyGleason/Quotient.lean#L370)
- `EMG.Quotient.midpoint_descent` [Quotient.lean:383](EffectiveMackeyGleason/Quotient.lean#L383)
- `EMG.Quotient.reset_zero` [Quotient.lean:402](EffectiveMackeyGleason/Quotient.lean#L402)
- `EMG.Quotient.reset_bounded` [Quotient.lean:405](EffectiveMackeyGleason/Quotient.lean#L405)
- `EMG.Quotient.reset_defect` [Quotient.lean:413](EffectiveMackeyGleason/Quotient.lean#L413)
- `EMG.Quotient.restore_distance` [Quotient.lean:425](EffectiveMackeyGleason/Quotient.lean#L425)
- `EMG.Quotient.uniform_unnormalized` [Quotient.lean:448](EffectiveMackeyGleason/Quotient.lean#L448)
- `EMG.Quotient.uniform_restrict` [Quotient.lean:456](EffectiveMackeyGleason/Quotient.lean#L456)
- `EMG.Quotient.quantitative_descent` [Quotient.lean:477](EffectiveMackeyGleason/Quotient.lean#L477)
- `EMG.Quotient.pointwise_bound` [Quotient.lean:497](EffectiveMackeyGleason/Quotient.lean#L497)
- `EMG.Quotient.uniform_combine` [Quotient.lean:512](EffectiveMackeyGleason/Quotient.lean#L512)
- `EMG.Quotient.uniform_mono` [Quotient.lean:521](EffectiveMackeyGleason/Quotient.lean#L521)
- `EMG.Quotient.uniform_iff` [Quotient.lean:525](EffectiveMackeyGleason/Quotient.lean#L525)
- `EMG.Quotient.distance_eq_inf_sup` [Quotient.lean:537](EffectiveMackeyGleason/Quotient.lean#L537)
- `EMG.Quotient.exact_descent` [Quotient.lean:558](EffectiveMackeyGleason/Quotient.lean#L558)
- `EMG.Quotient.closed_test` [Quotient.lean:571](EffectiveMackeyGleason/Quotient.lean#L571)
- `EMG.Quotient.finite_batch_fit` [Quotient.lean:575](EffectiveMackeyGleason/Quotient.lean#L575)
- `EMG.Quotient.attain_distance` [Quotient.lean:594](EffectiveMackeyGleason/Quotient.lean#L594)
- `EMG.Quotient.attained_down` [Quotient.lean:635](EffectiveMackeyGleason/Quotient.lean#L635)
- `EMG.Quotient.exact_of_uniform` [Quotient.lean:642](EffectiveMackeyGleason/Quotient.lean#L642)
- `EMG.Quotient.corner_fit` [Quotient.lean:662](EffectiveMackeyGleason/Quotient.lean#L662)
- `EMG.Quotient.finite_of_unbounded_corners` [Quotient.lean:686](EffectiveMackeyGleason/Quotient.lean#L686)

**Radial (5)**

- `EMG.Radial.reproduce` [Radial.lean:18](EffectiveMackeyGleason/Radial.lean#L18)
- `EMG.Radial.borel_estimate` [Radial.lean:59](EffectiveMackeyGleason/Radial.lean#L59)
- `EMG.Radial.unrestricted_estimate` [Radial.lean:78](EffectiveMackeyGleason/Radial.lean#L78)
- `EMG.Radial.comparisons` [Radial.lean:124](EffectiveMackeyGleason/Radial.lean#L124)
- `EMG.Radial.residual_fit` [Radial.lean:146](EffectiveMackeyGleason/Radial.lean#L146)

**RankExtension (11)**

- `EMG.FinitePlane.columnProjection_empty` [RankExtension.lean:30](EffectiveMackeyGleason/RankExtension.lean#L30)
- `EMG.FinitePlane.columnProjection_insert` [RankExtension.lean:36](EffectiveMackeyGleason/RankExtension.lean#L36)
- `EMG.FinitePlane.columnProjection_orthogonal` [RankExtension.lean:49](EffectiveMackeyGleason/RankExtension.lean#L49)
- `EMG.FinitePlane.columnProjection_ray` [RankExtension.lean:62](EffectiveMackeyGleason/RankExtension.lean#L62)
- `EMG.FinitePlane.projection_coordinates` [RankExtension.lean:75](EffectiveMackeyGleason/RankExtension.lean#L75)
- `EMG.FinitePlane.column_bound` [RankExtension.lean:99](EffectiveMackeyGleason/RankExtension.lean#L99)
- `EMG.FinitePlane.rank_bound` [RankExtension.lean:128](EffectiveMackeyGleason/RankExtension.lean#L128)
- `EMG.FinitePlane.coordinate_variation` [RankExtension.lean:138](EffectiveMackeyGleason/RankExtension.lean#L138)
- `EMG.FinitePlane.coordinate_estimate` [RankExtension.lean:151](EffectiveMackeyGleason/RankExtension.lean#L151)
- `EMG.FinitePlane.projection_norm_bound` [RankExtension.lean:180](EffectiveMackeyGleason/RankExtension.lean#L180)
- `EMG.FinitePlane.norm_bound` [RankExtension.lean:200](EffectiveMackeyGleason/RankExtension.lean#L200)

**RayFieldAverage (2)**

- `EMG.RayField.profile_common` [RayFieldAverage.lean:12](EffectiveMackeyGleason/RayFieldAverage.lean#L12)
- `EMG.RayField.common_fit` [RayFieldAverage.lean:44](EffectiveMackeyGleason/RayFieldAverage.lean#L44)

**RayFieldCorner (6)**

- `EMG.RayField.trace_positive` [RayFieldCorner.lean:8](EffectiveMackeyGleason/RayFieldCorner.lean#L8)
- `EMG.RayField.trace_upper` [RayFieldCorner.lean:14](EffectiveMackeyGleason/RayFieldCorner.lean#L14)
- `EMG.RayField.peel` [RayFieldCorner.lean:23](EffectiveMackeyGleason/RayFieldCorner.lean#L23)
- `EMG.RayField.trace_lower` [RayFieldCorner.lean:47](EffectiveMackeyGleason/RayFieldCorner.lean#L47)
- `EMG.RayField.extend_lines` [RayFieldCorner.lean:53](EffectiveMackeyGleason/RayFieldCorner.lean#L53)
- `EMG.RayField.corner_fit` [RayFieldCorner.lean:84](EffectiveMackeyGleason/RayFieldCorner.lean#L84)

**RayFieldData (4)**

- `EMG.RayField.orthogonal` [RayFieldData.lean:20](EffectiveMackeyGleason/RayFieldData.lean#L20)
- `EMG.RayField.pull_borel` [RayFieldData.lean:49](EffectiveMackeyGleason/RayFieldData.lean#L49)
- `EMG.RayField.pull_join` [RayFieldData.lean:56](EffectiveMackeyGleason/RayFieldData.lean#L56)
- `EMG.RayField.pull_complement` [RayFieldData.lean:69](EffectiveMackeyGleason/RayFieldData.lean#L69)

**RayFieldEstimate (2)**

- `EMG.RayField.affine` [RayFieldEstimate.lean:13](EffectiveMackeyGleason/RayFieldEstimate.lean#L13)
- `EMG.RayField.reproduce_common` [RayFieldEstimate.lean:58](EffectiveMackeyGleason/RayFieldEstimate.lean#L58)

**RayFieldFinite (3)**

- `EMG.RayField.sum_error` [RayFieldFinite.lean:31](EffectiveMackeyGleason/RayFieldFinite.lean#L31)
- `EMG.RayField.finite_fit` [RayFieldFinite.lean:62](EffectiveMackeyGleason/RayFieldFinite.lean#L62)
- `EMG.RayField.field_fit` [RayFieldFinite.lean:97](EffectiveMackeyGleason/RayFieldFinite.lean#L97)

**RayFieldFit (3)**

- `EMG.RayField.scalar_fit` [RayFieldFit.lean:15](EffectiveMackeyGleason/RayFieldFit.lean#L15)
- `EMG.RayField.continuous_extension` [RayFieldFit.lean:46](EffectiveMackeyGleason/RayFieldFit.lean#L46)
- `EMG.RayField.local_fit` [RayFieldFit.lean:59](EffectiveMackeyGleason/RayFieldFit.lean#L59)

**RayFieldGeometry (7)**

- `EMG.RayField.geometry` [RayFieldGeometry.lean:9](EffectiveMackeyGleason/RayFieldGeometry.lean#L9)
- `EMG.RayField.cycle` [RayFieldGeometry.lean:19](EffectiveMackeyGleason/RayFieldGeometry.lean#L19)
- `EMG.RayField.normalization` [RayFieldGeometry.lean:23](EffectiveMackeyGleason/RayFieldGeometry.lean#L23)
- `EMG.RayField.moment_marginals` [RayFieldGeometry.lean:28](EffectiveMackeyGleason/RayFieldGeometry.lean#L28)
- `EMG.RayField.centered_data` [RayFieldGeometry.lean:48](EffectiveMackeyGleason/RayFieldGeometry.lean#L48)
- `EMG.RayField.local_relation` [RayFieldGeometry.lean:53](EffectiveMackeyGleason/RayFieldGeometry.lean#L53)
- `EMG.RayField.unrestricted_relation` [RayFieldGeometry.lean:60](EffectiveMackeyGleason/RayFieldGeometry.lean#L60)

**RayFieldMotion (6)**

- `EMG.RayField.action_one` [RayFieldMotion.lean:10](EffectiveMackeyGleason/RayFieldMotion.lean#L10)
- `EMG.RayField.quarter_turn` [RayFieldMotion.lean:15](EffectiveMackeyGleason/RayFieldMotion.lean#L15)
- `EMG.RayField.transport_frame` [RayFieldMotion.lean:52](EffectiveMackeyGleason/RayFieldMotion.lean#L52)
- `EMG.RayField.transport_hit` [RayFieldMotion.lean:60](EffectiveMackeyGleason/RayFieldMotion.lean#L60)
- `EMG.RayField.residual_distance` [RayFieldMotion.lean:73](EffectiveMackeyGleason/RayFieldMotion.lean#L73)
- `EMG.RayField.motion` [RayFieldMotion.lean:86](EffectiveMackeyGleason/RayFieldMotion.lean#L86)

**RayFieldProduct (4)**

- `EMG.RayField.component` [RayFieldProduct.lean:10](EffectiveMackeyGleason/RayFieldProduct.lean#L10)
- `EMG.RayField.product_cover` [RayFieldProduct.lean:32](EffectiveMackeyGleason/RayFieldProduct.lean#L32)
- `EMG.RayField.product_fit` [RayFieldProduct.lean:56](EffectiveMackeyGleason/RayFieldProduct.lean#L56)
- `EMG.RayField.borel_field` [RayFieldProduct.lean:64](EffectiveMackeyGleason/RayFieldProduct.lean#L64)

**RayFieldRotation (7)**

- `EMG.RayField.reflection_unitary` [RayFieldRotation.lean:13](EffectiveMackeyGleason/RayFieldRotation.lean#L13)
- `EMG.RayField.bracket_bound` [RayFieldRotation.lean:21](EffectiveMackeyGleason/RayFieldRotation.lean#L21)
- `EMG.RayField.turn_unitary` [RayFieldRotation.lean:35](EffectiveMackeyGleason/RayFieldRotation.lean#L35)
- `EMG.RayField.displacement` [RayFieldRotation.lean:47](EffectiveMackeyGleason/RayFieldRotation.lean#L47)
- `EMG.RayField.imaginary_symmetry` [RayFieldRotation.lean:63](EffectiveMackeyGleason/RayFieldRotation.lean#L63)
- `EMG.RayField.conjugate_ray` [RayFieldRotation.lean:70](EffectiveMackeyGleason/RayFieldRotation.lean#L70)
- `EMG.RayField.fixed_ray_unique` [RayFieldRotation.lean:82](EffectiveMackeyGleason/RayFieldRotation.lean#L82)

**RayModulus (14)**

- `EMG.RayModulus.outer_phase` [RayModulus.lean:15](EffectiveMackeyGleason/RayModulus.lean#L15)
- `EMG.RayModulus.slice_project` [RayModulus.lean:23](EffectiveMackeyGleason/RayModulus.lean#L23)
- `EMG.RayModulus.slice_frame` [RayModulus.lean:31](EffectiveMackeyGleason/RayModulus.lean#L31)
- `EMG.RayModulus.slice_distance` [RayModulus.lean:36](EffectiveMackeyGleason/RayModulus.lean#L36)
- `EMG.RayModulus.through` [RayModulus.lean:54](EffectiveMackeyGleason/RayModulus.lean#L54)
- `EMG.RayModulus.frame_exists` [RayModulus.lean:74](EffectiveMackeyGleason/RayModulus.lean#L74)
- `EMG.RayModulus.nonnegative` [RayModulus.lean:80](EffectiveMackeyGleason/RayModulus.lean#L80)
- `EMG.RayModulus.comparison` [RayModulus.lean:84](EffectiveMackeyGleason/RayModulus.lean#L84)
- `EMG.RayModulus.modulus` [RayModulus.lean:96](EffectiveMackeyGleason/RayModulus.lean#L96)
- `EMG.RayModulus.centered_frame` [RayModulus.lean:102](EffectiveMackeyGleason/RayModulus.lean#L102)
- `EMG.RayModulus.continuous_envelope` [RayModulus.lean:113](EffectiveMackeyGleason/RayModulus.lean#L113)
- `EMG.RayModulus.reduce_to_continuous` [RayModulus.lean:140](EffectiveMackeyGleason/RayModulus.lean#L140)
- `EMG.RayModulus.unrestricted` [RayModulus.lean:150](EffectiveMackeyGleason/RayModulus.lean#L150)
- `EMG.RayModulus.continuous_of_exact` [RayModulus.lean:159](EffectiveMackeyGleason/RayModulus.lean#L159)

**RealizeBest (3)**

- `EMG.Realize.best_exists` [RealizeBest.lean:18](EffectiveMackeyGleason/RealizeBest.lean#L18)
- `EMG.Realize.corner_best` [RealizeBest.lean:69](EffectiveMackeyGleason/RealizeBest.lean#L69)
- `EMG.Realize.center_exists` [RealizeBest.lean:73](EffectiveMackeyGleason/RealizeBest.lean#L73)

**RealizeCommon (1)**

- `EMG.Realize.common_cut_mesh` [RealizeCommon.lean:14](EffectiveMackeyGleason/RealizeCommon.lean#L14)

**RealizeCoordinates (3)**

- `EMG.Realize.Coordinates.forward_inverse` [RealizeCoordinates.lean:29](EffectiveMackeyGleason/RealizeCoordinates.lean#L29)
- `EMG.Realize.Coordinates.compression_norm` [RealizeCoordinates.lean:35](EffectiveMackeyGleason/RealizeCoordinates.lean#L35)
- `EMG.Realize.hermitian_fixed` [RealizeCoordinates.lean:61](EffectiveMackeyGleason/RealizeCoordinates.lean#L61)

**RealizeCorners (11)**

- `EMG.Realize.orth_rev` [RealizeCorners.lean:18](EffectiveMackeyGleason/RealizeCorners.lean#L18)
- `EMG.Realize.split_other` [RealizeCorners.lean:26](EffectiveMackeyGleason/RealizeCorners.lean#L26)
- `EMG.Realize.split_left` [RealizeCorners.lean:29](EffectiveMackeyGleason/RealizeCorners.lean#L29)
- `EMG.Realize.split_right` [RealizeCorners.lean:32](EffectiveMackeyGleason/RealizeCorners.lean#L32)
- `EMG.Realize.split_mass` [RealizeCorners.lean:35](EffectiveMackeyGleason/RealizeCorners.lean#L35)
- `EMG.Realize.rank_trace` [RealizeCorners.lean:39](EffectiveMackeyGleason/RealizeCorners.lean#L39)
- `EMG.Realize.calc_mul` [RealizeCorners.lean:42](EffectiveMackeyGleason/RealizeCorners.lean#L42)
- `EMG.Realize.split_rank` [RealizeCorners.lean:51](EffectiveMackeyGleason/RealizeCorners.lean#L51)
- `EMG.Realize.orth_sub` [RealizeCorners.lean:93](EffectiveMackeyGleason/RealizeCorners.lean#L93)
- `EMG.Realize.rank_mass` [RealizeCorners.lean:102](EffectiveMackeyGleason/RealizeCorners.lean#L102)
- `EMG.Realize.comparison_pattern` [RealizeCorners.lean:107](EffectiveMackeyGleason/RealizeCorners.lean#L107)

**RealizeDigits (5)**

- `EMG.Realize.scalar_digits` [RealizeDigits.lean:9](EffectiveMackeyGleason/RealizeDigits.lean#L9)
- `EMG.Realize.width_value` [RealizeDigits.lean:30](EffectiveMackeyGleason/RealizeDigits.lean#L30)
- `EMG.Realize.digit_value` [RealizeDigits.lean:36](EffectiveMackeyGleason/RealizeDigits.lean#L36)
- `EMG.Realize.terminal_digits` [RealizeDigits.lean:61](EffectiveMackeyGleason/RealizeDigits.lean#L61)
- `EMG.Realize.terminal_estimate` [RealizeDigits.lean:67](EffectiveMackeyGleason/RealizeDigits.lean#L67)

**RealizeFinite (6)**

- `EMG.Realize.flip_mul` [RealizeFinite.lean:10](EffectiveMackeyGleason/RealizeFinite.lean#L10)
- `EMG.Realize.flip_inside` [RealizeFinite.lean:18](EffectiveMackeyGleason/RealizeFinite.lean#L18)
- `EMG.Realize.exchange_of_cuts` [RealizeFinite.lean:25](EffectiveMackeyGleason/RealizeFinite.lean#L25)
- `EMG.Realize.matrix_add` [RealizeFinite.lean:39](EffectiveMackeyGleason/RealizeFinite.lean#L39)
- `EMG.Realize.matrix_realization` [RealizeFinite.lean:50](EffectiveMackeyGleason/RealizeFinite.lean#L50)
- `EMG.Realize.matrix_estimate` [RealizeFinite.lean:57](EffectiveMackeyGleason/RealizeFinite.lean#L57)

**RealizeLaw (7)**

- `EMG.Realize.opposite_val` [RealizeLaw.lean:20](EffectiveMackeyGleason/RealizeLaw.lean#L20)
- `EMG.Realize.pinch_pair` [RealizeLaw.lean:26](EffectiveMackeyGleason/RealizeLaw.lean#L26)
- `EMG.Realize.pinch_map` [RealizeLaw.lean:30](EffectiveMackeyGleason/RealizeLaw.lean#L30)
- `EMG.Realize.child_mesh` [RealizeLaw.lean:39](EffectiveMackeyGleason/RealizeLaw.lean#L39)
- `EMG.Realize.child_grid` [RealizeLaw.lean:45](EffectiveMackeyGleason/RealizeLaw.lean#L45)
- `EMG.Realize.trial_law` [RealizeLaw.lean:52](EffectiveMackeyGleason/RealizeLaw.lean#L52)
- `EMG.Realize.trial_expectation` [RealizeLaw.lean:65](EffectiveMackeyGleason/RealizeLaw.lean#L65)

**RealizeMesh (5)**

- `EMG.Realize.level_trace` [RealizeMesh.lean:16](EffectiveMackeyGleason/RealizeMesh.lean#L16)
- `EMG.Realize.level_mesh` [RealizeMesh.lean:24](EffectiveMackeyGleason/RealizeMesh.lean#L24)
- `EMG.Realize.pair_range` [RealizeMesh.lean:39](EffectiveMackeyGleason/RealizeMesh.lean#L39)
- `EMG.Realize.pair_mesh` [RealizeMesh.lean:48](EffectiveMackeyGleason/RealizeMesh.lean#L48)
- `EMG.Realize.even_estimate` [RealizeMesh.lean:53](EffectiveMackeyGleason/RealizeMesh.lean#L53)

**RealizePrice (13)**

- `EMG.Realize.inside_zero` [RealizePrice.lean:14](EffectiveMackeyGleason/RealizePrice.lean#L14)
- `EMG.Realize.inside_self` [RealizePrice.lean:15](EffectiveMackeyGleason/RealizePrice.lean#L15)
- `EMG.Realize.inside_right` [RealizePrice.lean:18](EffectiveMackeyGleason/RealizePrice.lean#L18)
- `EMG.Realize.join_inside` [RealizePrice.lean:25](EffectiveMackeyGleason/RealizePrice.lean#L25)
- `EMG.Realize.nonnegative` [RealizePrice.lean:52](EffectiveMackeyGleason/RealizePrice.lean#L52)
- `EMG.Realize.spread_inside` [RealizePrice.lean:55](EffectiveMackeyGleason/RealizePrice.lean#L55)
- `EMG.Realize.width_spec` [RealizePrice.lean:62](EffectiveMackeyGleason/RealizePrice.lean#L62)
- `EMG.Realize.width_min` [RealizePrice.lean:65](EffectiveMackeyGleason/RealizePrice.lean#L65)
- `EMG.Realize.width_full` [RealizePrice.lean:71](EffectiveMackeyGleason/RealizePrice.lean#L71)
- `EMG.Realize.width_empty` [RealizePrice.lean:74](EffectiveMackeyGleason/RealizePrice.lean#L74)
- `EMG.Realize.fee_pos` [RealizePrice.lean:85](EffectiveMackeyGleason/RealizePrice.lean#L85)
- `EMG.Realize.mean_full` [RealizePrice.lean:88](EffectiveMackeyGleason/RealizePrice.lean#L88)
- `EMG.Realize.mean_empty` [RealizePrice.lean:91](EffectiveMackeyGleason/RealizePrice.lean#L91)

**RealizeProgram (7)**

- `EMG.Realize.even_of_pair` [RealizeProgram.lean:40](EffectiveMackeyGleason/RealizeProgram.lean#L40)
- `EMG.Realize.next_mesh` [RealizeProgram.lean:55](EffectiveMackeyGleason/RealizeProgram.lean#L55)
- `EMG.Realize.program` [RealizeProgram.lean:69](EffectiveMackeyGleason/RealizeProgram.lean#L69)
- `EMG.Realize.odd_of_cuts` [RealizeProgram.lean:110](EffectiveMackeyGleason/RealizeProgram.lean#L110)
- `EMG.Realize.pair_shift` [RealizeProgram.lean:130](EffectiveMackeyGleason/RealizeProgram.lean#L130)
- `EMG.Realize.even_shift` [RealizeProgram.lean:140](EffectiveMackeyGleason/RealizeProgram.lean#L140)
- `EMG.Realize.realization` [RealizeProgram.lean:153](EffectiveMackeyGleason/RealizeProgram.lean#L153)

**RealizeShift (3)**

- `EMG.Realize.shift_add` [RealizeShift.lean:18](EffectiveMackeyGleason/RealizeShift.lean#L18)
- `EMG.Realize.shift_odd` [RealizeShift.lean:29](EffectiveMackeyGleason/RealizeShift.lean#L29)
- `EMG.Realize.centered_fits` [RealizeShift.lean:83](EffectiveMackeyGleason/RealizeShift.lean#L83)

**RealizeSpectral (5)**

- `EMG.Realize.calc_norm` [RealizeSpectral.lean:48](EffectiveMackeyGleason/RealizeSpectral.lean#L48)
- `EMG.Realize.calc_trace` [RealizeSpectral.lean:53](EffectiveMackeyGleason/RealizeSpectral.lean#L53)
- `EMG.Realize.spectral_rep` [RealizeSpectral.lean:74](EffectiveMackeyGleason/RealizeSpectral.lean#L74)
- `EMG.Realize.compress_apply` [RealizeSpectral.lean:94](EffectiveMackeyGleason/RealizeSpectral.lean#L94)
- `EMG.Realize.compress_norm` [RealizeSpectral.lean:97](EffectiveMackeyGleason/RealizeSpectral.lean#L97)

**RealPlane (57)**

- `EMG.RealPlane.dot_symm` [RealPlane.lean:29](EffectiveMackeyGleason/RealPlane.lean#L29)
- `EMG.RealPlane.dot_add` [RealPlane.lean:31](EffectiveMackeyGleason/RealPlane.lean#L31)
- `EMG.RealPlane.dot_sub` [RealPlane.lean:34](EffectiveMackeyGleason/RealPlane.lean#L34)
- `EMG.RealPlane.dot_smul` [RealPlane.lean:37](EffectiveMackeyGleason/RealPlane.lean#L37)
- `EMG.RealPlane.smul_dot` [RealPlane.lean:40](EffectiveMackeyGleason/RealPlane.lean#L40)
- `EMG.RealPlane.sub_dot` [RealPlane.lean:43](EffectiveMackeyGleason/RealPlane.lean#L43)
- `EMG.RealPlane.add_dot` [RealPlane.lean:46](EffectiveMackeyGleason/RealPlane.lean#L46)
- `EMG.RealPlane.positive` [RealPlane.lean:49](EffectiveMackeyGleason/RealPlane.lean#L49)
- `EMG.RealPlane.coordinate` [RealPlane.lean:53](EffectiveMackeyGleason/RealPlane.lean#L53)
- `EMG.RealPlane.definite` [RealPlane.lean:57](EffectiveMackeyGleason/RealPlane.lean#L57)
- `EMG.RealPlane.cross_left` [RealPlane.lean:61](EffectiveMackeyGleason/RealPlane.lean#L61)
- `EMG.RealPlane.cross_right` [RealPlane.lean:64](EffectiveMackeyGleason/RealPlane.lean#L64)
- `EMG.RealPlane.lagrange` [RealPlane.lean:67](EffectiveMackeyGleason/RealPlane.lean#L67)
- `EMG.RealPlane.triple` [RealPlane.lean:71](EffectiveMackeyGleason/RealPlane.lean#L71)
- `EMG.RealPlane.cross_unit` [RealPlane.lean:78](EffectiveMackeyGleason/RealPlane.lean#L78)
- `EMG.RealPlane.parseval_cross` [RealPlane.lean:84](EffectiveMackeyGleason/RealPlane.lean#L84)
- `EMG.RealPlane.overlap_le` [RealPlane.lean:95](EffectiveMackeyGleason/RealPlane.lean#L95)
- `EMG.RealPlane.parallel` [RealPlane.lean:101](EffectiveMackeyGleason/RealPlane.lean#L101)
- `EMG.RealPlane.compact_sphere` [RealPlane.lean:113](EffectiveMackeyGleason/RealPlane.lean#L113)
- `EMG.RealPlane.matrix_cont` [RealPlane.lean:122](EffectiveMackeyGleason/RealPlane.lean#L122)
- `EMG.RealPlane.overlap_cont` [RealPlane.lean:138](EffectiveMackeyGleason/RealPlane.lean#L138)
- `EMG.RealPlane.overlap_project` [RealPlane.lean:149](EffectiveMackeyGleason/RealPlane.lean#L149)
- `EMG.RealPlane.exists_vector` [RealPlane.lean:154](EffectiveMackeyGleason/RealPlane.lean#L154)
- `EMG.RealPlane.matrix_neg` [RealPlane.lean:158](EffectiveMackeyGleason/RealPlane.lean#L158)
- `EMG.RealPlane.project_eq` [RealPlane.lean:162](EffectiveMackeyGleason/RealPlane.lean#L162)
- `EMG.RealPlane.overlap_unit` [RealPlane.lean:177](EffectiveMackeyGleason/RealPlane.lean#L177)
- `EMG.RealPlane.overlap_range` [RealPlane.lean:188](EffectiveMackeyGleason/RealPlane.lean#L188)
- `EMG.RealPlane.overlap_symm` [RealPlane.lean:194](EffectiveMackeyGleason/RealPlane.lean#L194)
- `EMG.RealPlane.frame_cross` [RealPlane.lean:197](EffectiveMackeyGleason/RealPlane.lean#L197)
- `EMG.RealPlane.complete` [RealPlane.lean:201](EffectiveMackeyGleason/RealPlane.lean#L201)
- `EMG.RealPlane.parseval` [RealPlane.lean:207](EffectiveMackeyGleason/RealPlane.lean#L207)
- `EMG.RealPlane.hemisphere` [RealPlane.lean:224](EffectiveMackeyGleason/RealPlane.lean#L224)
- `EMG.RealPlane.residual` [RealPlane.lean:235](EffectiveMackeyGleason/RealPlane.lean#L235)
- `EMG.RealPlane.perpendicular` [RealPlane.lean:267](EffectiveMackeyGleason/RealPlane.lean#L267)
- `EMG.RealPlane.initial_axis` [RealPlane.lean:282](EffectiveMackeyGleason/RealPlane.lean#L282)
- `EMG.RealPlane.circle_ortho` [RealPlane.lean:297](EffectiveMackeyGleason/RealPlane.lean#L297)
- `EMG.RealPlane.circle_dot` [RealPlane.lean:300](EffectiveMackeyGleason/RealPlane.lean#L300)
- `EMG.RealPlane.lift_dot` [RealPlane.lean:308](EffectiveMackeyGleason/RealPlane.lean#L308)
- `EMG.RealPlane.lift_unit` [RealPlane.lean:317](EffectiveMackeyGleason/RealPlane.lean#L317)
- `EMG.RealPlane.lift_height` [RealPlane.lean:324](EffectiveMackeyGleason/RealPlane.lean#L324)
- `EMG.RealPlane.radial_angle` [RealPlane.lean:334](EffectiveMackeyGleason/RealPlane.lean#L334)
- `EMG.RealPlane.chart_hit` [RealPlane.lean:364](EffectiveMackeyGleason/RealPlane.lean#L364)
- `EMG.RealPlane.chart_cover` [RealPlane.lean:376](EffectiveMackeyGleason/RealPlane.lean#L376)
- `EMG.RealPlane.coordinates` [RealPlane.lean:395](EffectiveMackeyGleason/RealPlane.lean#L395)
- `EMG.RealPlane.plane_project` [RealPlane.lean:421](EffectiveMackeyGleason/RealPlane.lean#L421)
- `EMG.RealPlane.dot_eq_dotProduct` [RealPlane.lean:425](EffectiveMackeyGleason/RealPlane.lean#L425)
- `EMG.RealPlane.frame_project` [RealPlane.lean:429](EffectiveMackeyGleason/RealPlane.lean#L429)
- `EMG.RealPlane.quotient_fibers` [RealPlane.lean:436](EffectiveMackeyGleason/RealPlane.lean#L436)
- `EMG.RealPlane.quotient_surjective` [RealPlane.lean:440](EffectiveMackeyGleason/RealPlane.lean#L440)
- `EMG.RealPlane.quotient_topology` [RealPlane.lean:446](EffectiveMackeyGleason/RealPlane.lean#L446)
- `EMG.RealPlane.projector_project` [RealPlane.lean:455](EffectiveMackeyGleason/RealPlane.lean#L455)
- `EMG.RealPlane.projector_action` [RealPlane.lean:458](EffectiveMackeyGleason/RealPlane.lean#L458)
- `EMG.RealPlane.projector_range` [RealPlane.lean:467](EffectiveMackeyGleason/RealPlane.lean#L467)
- `EMG.RealPlane.projector_trace` [RealPlane.lean:477](EffectiveMackeyGleason/RealPlane.lean#L477)
- `EMG.RealPlane.projector_idempotent` [RealPlane.lean:483](EffectiveMackeyGleason/RealPlane.lean#L483)
- `EMG.RealPlane.projector_symm` [RealPlane.lean:496](EffectiveMackeyGleason/RealPlane.lean#L496)
- `EMG.RealPlane.plane_trace` [RealPlane.lean:500](EffectiveMackeyGleason/RealPlane.lean#L500)

**RealRetraction (8)**

- `EMG.RealRetraction.squares` [RealRetraction.lean:20](EffectiveMackeyGleason/RealRetraction.lean#L20)
- `EMG.RealRetraction.inc_norm` [RealRetraction.lean:28](EffectiveMackeyGleason/RealRetraction.lean#L28)
- `EMG.RealRetraction.norm_re` [RealRetraction.lean:36](EffectiveMackeyGleason/RealRetraction.lean#L36)
- `EMG.RealRetraction.act_re` [RealRetraction.lean:41](EffectiveMackeyGleason/RealRetraction.lean#L41)
- `EMG.RealRetraction.act_im` [RealRetraction.lean:48](EffectiveMackeyGleason/RealRetraction.lean#L48)
- `EMG.RealRetraction.act_inc` [RealRetraction.lean:55](EffectiveMackeyGleason/RealRetraction.lean#L55)
- `EMG.RealRetraction.contraction` [RealRetraction.lean:62](EffectiveMackeyGleason/RealRetraction.lean#L62)
- `EMG.RealRetraction.inclusion` [RealRetraction.lean:70](EffectiveMackeyGleason/RealRetraction.lean#L70)

**RealSlice (11)**

- `EMG.RealSlice.reproduce` [RealSlice.lean:17](EffectiveMackeyGleason/RealSlice.lean#L17)
- `EMG.RealSlice.secant_identity` [RealSlice.lean:54](EffectiveMackeyGleason/RealSlice.lean#L54)
- `EMG.RealSlice.secant` [RealSlice.lean:74](EffectiveMackeyGleason/RealSlice.lean#L74)
- `EMG.RealSlice.continuous_fit` [RealSlice.lean:102](EffectiveMackeyGleason/RealSlice.lean#L102)
- `EMG.RealSlice.fit` [RealSlice.lean:139](EffectiveMackeyGleason/RealSlice.lean#L139)
- `EMG.RealSlice.endpoint` [RealSlice.lean:173](EffectiveMackeyGleason/RealSlice.lean#L173)
- `EMG.RealSlice.distance` [RealSlice.lean:179](EffectiveMackeyGleason/RealSlice.lean#L179)
- `EMG.RealSlice.split_pair` [RealSlice.lean:219](EffectiveMackeyGleason/RealSlice.lean#L219)
- `EMG.RealSlice.pair` [RealSlice.lean:234](EffectiveMackeyGleason/RealSlice.lean#L234)
- `EMG.RealSlice.realSlices` [RealSlice.lean:271](EffectiveMackeyGleason/RealSlice.lean#L271)
- `EMG.RealSlice.unrestricted` [RealSlice.lean:280](EffectiveMackeyGleason/RealSlice.lean#L280)

**RealSubspace (1)**

- `EMG.RealRetraction.real_retract` [RealSubspace.lean:55](EffectiveMackeyGleason/RealSubspace.lean#L55)

**Rectangle (25)**

- `EMG.Operator.corner_fixed` [Rectangle.lean:24](EffectiveMackeyGleason/Rectangle.lean#L24)
- `EMG.Operator.Halves.swap` [Rectangle.lean:41](EffectiveMackeyGleason/Rectangle.lean#L41)
- `EMG.Operator.Halves.sub` [Rectangle.lean:45](EffectiveMackeyGleason/Rectangle.lean#L45)
- `EMG.Operator.Halves.disjoint` [Rectangle.lean:48](EffectiveMackeyGleason/Rectangle.lean#L48)
- `EMG.Operator.side_in_corner` [Rectangle.lean:60](EffectiveMackeyGleason/Rectangle.lean#L60)
- `EMG.Operator.side_corner_cost` [Rectangle.lean:69](EffectiveMackeyGleason/Rectangle.lean#L69)
- `EMG.Operator.sub_tile` [Rectangle.lean:79](EffectiveMackeyGleason/Rectangle.lean#L79)
- `EMG.Operator.split_tile` [Rectangle.lean:94](EffectiveMackeyGleason/Rectangle.lean#L94)
- `EMG.Operator.merge_tile` [Rectangle.lean:104](EffectiveMackeyGleason/Rectangle.lean#L104)
- `EMG.Operator.reducing_orthogonal` [Rectangle.lean:115](EffectiveMackeyGleason/Rectangle.lean#L115)
- `EMG.Operator.half_spare` [Rectangle.lean:135](EffectiveMackeyGleason/Rectangle.lean#L135)
- `EMG.Operator.column_cost` [Rectangle.lean:139](EffectiveMackeyGleason/Rectangle.lean#L139)
- `EMG.Operator.orthogonal_tile` [Rectangle.lean:147](EffectiveMackeyGleason/Rectangle.lean#L147)
- `EMG.Operator.two_columns` [Rectangle.lean:159](EffectiveMackeyGleason/Rectangle.lean#L159)
- `EMG.Operator.proper_tile` [Rectangle.lean:188](EffectiveMackeyGleason/Rectangle.lean#L188)
- `EMG.Operator.support_pair` [Rectangle.lean:222](EffectiveMackeyGleason/Rectangle.lean#L222)
- `EMG.Operator.reflect_side` [Rectangle.lean:251](EffectiveMackeyGleason/Rectangle.lean#L251)
- `EMG.Operator.small_row` [Rectangle.lean:265](EffectiveMackeyGleason/Rectangle.lean#L265)
- `EMG.Operator.finite_rectangle` [Rectangle.lean:293](EffectiveMackeyGleason/Rectangle.lean#L293)
- `EMG.Operator.proper_rectangle` [Rectangle.lean:302](EffectiveMackeyGleason/Rectangle.lean#L302)
- `EMG.Operator.link_star` [Rectangle.lean:311](EffectiveMackeyGleason/Rectangle.lean#L311)
- `EMG.Operator.FrameCuts.source` [Rectangle.lean:321](EffectiveMackeyGleason/Rectangle.lean#L321)
- `EMG.Operator.FrameCuts.product` [Rectangle.lean:330](EffectiveMackeyGleason/Rectangle.lean#L330)
- `EMG.Operator.FrameCuts.rows` [Rectangle.lean:339](EffectiveMackeyGleason/Rectangle.lean#L339)
- `EMG.Operator.full_frame` [Rectangle.lean:345](EffectiveMackeyGleason/Rectangle.lean#L345)

**RectanglePath (20)**

- `EMG.Operator.side_homog` [RectanglePath.lean:12](EffectiveMackeyGleason/RectanglePath.lean#L12)
- `EMG.Operator.RowCuts.next` [RectanglePath.lean:28](EffectiveMackeyGleason/RectanglePath.lean#L28)
- `EMG.Operator.RowCuts.inside` [RectanglePath.lean:34](EffectiveMackeyGleason/RectanglePath.lean#L34)
- `EMG.Operator.add_cut` [RectanglePath.lean:39](EffectiveMackeyGleason/RectanglePath.lean#L39)
- `EMG.Operator.RowCuts.head` [RectanglePath.lean:44](EffectiveMackeyGleason/RectanglePath.lean#L44)
- `EMG.Operator.walk_zero` [RectanglePath.lean:55](EffectiveMackeyGleason/RectanglePath.lean#L55)
- `EMG.Operator.walk_end` [RectanglePath.lean:58](EffectiveMackeyGleason/RectanglePath.lean#L58)
- `EMG.Operator.walk_proj` [RectanglePath.lean:62](EffectiveMackeyGleason/RectanglePath.lean#L62)
- `EMG.Operator.mirror_add` [RectanglePath.lean:69](EffectiveMackeyGleason/RectanglePath.lean#L69)
- `EMG.Operator.walk_step` [RectanglePath.lean:73](EffectiveMackeyGleason/RectanglePath.lean#L73)
- `EMG.Operator.walk_row` [RectanglePath.lean:82](EffectiveMackeyGleason/RectanglePath.lean#L82)
- `EMG.Operator.two_rows` [RectanglePath.lean:102](EffectiveMackeyGleason/RectanglePath.lean#L102)
- `EMG.Operator.row_telescope` [RectanglePath.lean:118](EffectiveMackeyGleason/RectanglePath.lean#L118)
- `EMG.Operator.tile_homog` [RectanglePath.lean:143](EffectiveMackeyGleason/RectanglePath.lean#L143)
- `EMG.Operator.tile_unit` [RectanglePath.lean:147](EffectiveMackeyGleason/RectanglePath.lean#L147)
- `EMG.Operator.row_tile` [RectanglePath.lean:150](EffectiveMackeyGleason/RectanglePath.lean#L150)
- `EMG.Operator.finite_tile` [RectanglePath.lean:159](EffectiveMackeyGleason/RectanglePath.lean#L159)
- `EMG.Operator.tile_restrict` [RectanglePath.lean:180](EffectiveMackeyGleason/RectanglePath.lean#L180)
- `EMG.Operator.cross_norm` [RectanglePath.lean:185](EffectiveMackeyGleason/RectanglePath.lean#L185)
- `EMG.Operator.reflection_of_linear` [RectanglePath.lean:202](EffectiveMackeyGleason/RectanglePath.lean#L202)

**ReflectionPair (15)**

- `EMG.Operator.reflection_pair` [ReflectionPair.lean:17](EffectiveMackeyGleason/ReflectionPair.lean#L17)
- `EMG.Operator.reflection_lift` [ReflectionPair.lean:52](EffectiveMackeyGleason/ReflectionPair.lean#L52)
- `EMG.Operator.shift_unit` [ReflectionPair.lean:62](EffectiveMackeyGleason/ReflectionPair.lean#L62)
- `EMG.Operator.shift_root_sq` [ReflectionPair.lean:71](EffectiveMackeyGleason/ReflectionPair.lean#L71)
- `EMG.Operator.fixed_root` [ReflectionPair.lean:87](EffectiveMackeyGleason/ReflectionPair.lean#L87)
- `EMG.Operator.shift_factor` [ReflectionPair.lean:108](EffectiveMackeyGleason/ReflectionPair.lean#L108)
- `EMG.Operator.swap_symmetry` [ReflectionPair.lean:123](EffectiveMackeyGleason/ReflectionPair.lean#L123)
- `EMG.Operator.range_projection` [ReflectionPair.lean:145](EffectiveMackeyGleason/ReflectionPair.lean#L145)
- `EMG.Operator.orthogonal_lifts` [ReflectionPair.lean:155](EffectiveMackeyGleason/ReflectionPair.lean#L155)
- `EMG.Operator.diagonal_sum` [ReflectionPair.lean:200](EffectiveMackeyGleason/ReflectionPair.lean#L200)
- `EMG.Operator.pair_average` [ReflectionPair.lean:209](EffectiveMackeyGleason/ReflectionPair.lean#L209)
- `EMG.Operator.average_sum` [ReflectionPair.lean:261](EffectiveMackeyGleason/ReflectionPair.lean#L261)
- `EMG.Operator.balanced_test` [ReflectionPair.lean:277](EffectiveMackeyGleason/ReflectionPair.lean#L277)
- `EMG.Operator.pair_corner_test` [ReflectionPair.lean:285](EffectiveMackeyGleason/ReflectionPair.lean#L285)
- `EMG.Operator.shift_cost` [ReflectionPair.lean:299](EffectiveMackeyGleason/ReflectionPair.lean#L299)

**ReflectionSpectrum (6)**

- `EMG.Reflected.anti` [ReflectionSpectrum.lean:15](EffectiveMackeyGleason/ReflectionSpectrum.lean#L15)
- `EMG.Reflected.reflect` [ReflectionSpectrum.lean:21](EffectiveMackeyGleason/ReflectionSpectrum.lean#L21)
- `EMG.Reflected.rotation_mul` [ReflectionSpectrum.lean:62](EffectiveMackeyGleason/ReflectionSpectrum.lean#L62)
- `EMG.Reflected.rotation_self` [ReflectionSpectrum.lean:69](EffectiveMackeyGleason/ReflectionSpectrum.lean#L69)
- `EMG.Reflected.weights` [ReflectionSpectrum.lean:75](EffectiveMackeyGleason/ReflectionSpectrum.lean#L75)
- `EMG.Reflected.pair_identities` [ReflectionSpectrum.lean:112](EffectiveMackeyGleason/ReflectionSpectrum.lean#L112)

**RegularGraph (16)**

- `EMG.RegularGraph.gap_of_adjacency` [RegularGraph.lean:35](EffectiveMackeyGleason/RegularGraph.lean#L35)
- `EMG.RegularGraph.perfect` [RegularGraph.lean:53](EffectiveMackeyGleason/RegularGraph.lean#L53)
- `EMG.RegularGraph.factorization` [RegularGraph.lean:78](EffectiveMackeyGleason/RegularGraph.lean#L78)
- `EMG.RegularGraph.transport_gap` [RegularGraph.lean:142](EffectiveMackeyGleason/RegularGraph.lean#L142)
- `EMG.RegularGraph.orient_preserving` [RegularGraph.lean:153](EffectiveMackeyGleason/RegularGraph.lean#L153)
- `EMG.RegularGraph.orient` [RegularGraph.lean:175](EffectiveMackeyGleason/RegularGraph.lean#L175)
- `EMG.RegularGraph.imbalance` [RegularGraph.lean:181](EffectiveMackeyGleason/RegularGraph.lean#L181)
- `EMG.RegularGraph.spectral_boundary` [RegularGraph.lean:195](EffectiveMackeyGleason/RegularGraph.lean#L195)
- `EMG.RegularGraph.boundary` [RegularGraph.lean:221](EffectiveMackeyGleason/RegularGraph.lean#L221)
- `EMG.RegularGraph.flag_values` [RegularGraph.lean:247](EffectiveMackeyGleason/RegularGraph.lean#L247)
- `EMG.RegularGraph.capacity_identity` [RegularGraph.lean:252](EffectiveMackeyGleason/RegularGraph.lean#L252)
- `EMG.RegularGraph.capacity_bound` [RegularGraph.lean:261](EffectiveMackeyGleason/RegularGraph.lean#L261)
- `EMG.RegularGraph.supply_zero` [RegularGraph.lean:275](EffectiveMackeyGleason/RegularGraph.lean#L275)
- `EMG.RegularGraph.supply_bound` [RegularGraph.lean:280](EffectiveMackeyGleason/RegularGraph.lean#L280)
- `EMG.RegularGraph.routing_of_gap` [RegularGraph.lean:317](EffectiveMackeyGleason/RegularGraph.lean#L317)
- `EMG.RegularGraph.routing_family` [RegularGraph.lean:343](EffectiveMackeyGleason/RegularGraph.lean#L343)

**RegularSupply (3)**

- `EMG.RegularGraph.seven_regular` [RegularSupply.lean:14](EffectiveMackeyGleason/RegularSupply.lean#L14)
- `EMG.RegularGraph.mss` [RegularSupply.lean:34](EffectiveMackeyGleason/RegularSupply.lean#L34)
- `EMG.RegularGraph.unbounded_routing` [RegularSupply.lean:40](EffectiveMackeyGleason/RegularSupply.lean#L40)

**RegularSupplyBoolean (10)**

- `EMG.Boolean.family` [RegularSupplyBoolean.lean:14](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L14)
- `EMG.Boolean.list_estimate` [RegularSupplyBoolean.lean:21](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L21)
- `EMG.Boolean.indicator_correction` [RegularSupplyBoolean.lean:32](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L32)
- `EMG.Boolean.additive_approximation` [RegularSupplyBoolean.lean:72](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L72)
- `EMG.Boolean.difference_approximation` [RegularSupplyBoolean.lean:107](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L107)
- `EMG.Charges.additive_charge` [RegularSupplyBoolean.lean:118](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L118)
- `EMG.Charges.projection_fit` [RegularSupplyBoolean.lean:121](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L121)
- `EMG.Charges.operator_charge` [RegularSupplyBoolean.lean:124](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L124)
- `EMG.Charges.clopen_approximation` [RegularSupplyBoolean.lean:128](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L128)
- `EMG.Fields.fit_of_refinement` [RegularSupplyBoolean.lean:143](EffectiveMackeyGleason/RegularSupplyBoolean.lean#L143)

**RegularSupplyEndpoints (9)**

- `EMG.Sharp.Supplied.abelian` [RegularSupplyEndpoints.lean:15](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L15)
- `EMG.Sharp.Supplied.theorem_of_bands` [RegularSupplyEndpoints.lean:20](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L20)
- `EMG.Sharp.Supplied.complex_unrestricted` [RegularSupplyEndpoints.lean:24](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L24)
- `EMG.Sharp.Supplied.complex_borel` [RegularSupplyEndpoints.lean:28](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L28)
- `EMG.Sharp.Supplied.real_unrestricted` [RegularSupplyEndpoints.lean:32](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L32)
- `EMG.Sharp.Supplied.real_borel` [RegularSupplyEndpoints.lean:36](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L36)
- `EMG.Sharp.Supplied.jordan` [RegularSupplyEndpoints.lean:40](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L40)
- `EMG.Sharp.Supplied.jordan_unrestricted` [RegularSupplyEndpoints.lean:51](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L51)
- `EMG.Sharp.Supplied.jordan_borel` [RegularSupplyEndpoints.lean:60](EffectiveMackeyGleason/RegularSupplyEndpoints.lean#L60)

**RegularSupplyMatrix (8)**

- `EMG.RegularGraph.bipartiteIndex_exists` [RegularSupplyMatrix.lean:22](EffectiveMackeyGleason/RegularSupplyMatrix.lean#L22)
- `EMG.RegularGraph.BipartiteIndex.row` [RegularSupplyMatrix.lean:65](EffectiveMackeyGleason/RegularSupplyMatrix.lean#L65)
- `EMG.RegularGraph.BipartiteIndex.column` [RegularSupplyMatrix.lean:73](EffectiveMackeyGleason/RegularSupplyMatrix.lean#L73)
- `EMG.RegularGraph.BipartiteIndex.degrees` [RegularSupplyMatrix.lean:79](EffectiveMackeyGleason/RegularSupplyMatrix.lean#L79)
- `EMG.RegularGraph.BipartiteIndex.simple` [RegularSupplyMatrix.lean:94](EffectiveMackeyGleason/RegularSupplyMatrix.lean#L94)
- `EMG.RegularGraph.BipartiteIndex.sum_weight` [RegularSupplyMatrix.lean:112](EffectiveMackeyGleason/RegularSupplyMatrix.lean#L112)
- `EMG.RegularGraph.BipartiteIndex.adjacency` [RegularSupplyMatrix.lean:123](EffectiveMackeyGleason/RegularSupplyMatrix.lean#L123)
- `EMG.RegularGraph.BipartiteIndex.upper` [RegularSupplyMatrix.lean:132](EffectiveMackeyGleason/RegularSupplyMatrix.lean#L132)

**RegularSupplySigning (3)**

- `EMG.RegularGraph.sum_support` [RegularSupplySigning.lean:18](EffectiveMackeyGleason/RegularSupplySigning.lean#L18)
- `EMG.RegularGraph.support_degree` [RegularSupplySigning.lean:27](EffectiveMackeyGleason/RegularSupplySigning.lean#L27)
- `EMG.RegularGraph.interlacing` [RegularSupplySigning.lean:52](EffectiveMackeyGleason/RegularSupplySigning.lean#L52)

**Replication (15)**

- `EMG.reflection` [Replication.lean:9](EffectiveMackeyGleason/Replication.lean#L9)
- `EMG.reflected_split` [Replication.lean:23](EffectiveMackeyGleason/Replication.lean#L23)
- `EMG.auxiliary_corner` [Replication.lean:28](EffectiveMackeyGleason/Replication.lean#L28)
- `EMG.corner_bound` [Replication.lean:40](EffectiveMackeyGleason/Replication.lean#L40)
- `EMG.copy_defect` [Replication.lean:45](EffectiveMackeyGleason/Replication.lean#L45)
- `EMG.copy_sum` [Replication.lean:52](EffectiveMackeyGleason/Replication.lean#L52)
- `EMG.finite_support` [Replication.lean:69](EffectiveMackeyGleason/Replication.lean#L69)
- `EMG.infinite_support` [Replication.lean:78](EffectiveMackeyGleason/Replication.lean#L78)
- `EMG.row_flip` [Replication.lean:88](EffectiveMackeyGleason/Replication.lean#L88)
- `EMG.chain_step` [Replication.lean:92](EffectiveMackeyGleason/Replication.lean#L92)
- `EMG.telescope` [Replication.lean:99](EffectiveMackeyGleason/Replication.lean#L99)
- `EMG.rectangle` [Replication.lean:112](EffectiveMackeyGleason/Replication.lean#L112)
- `EMG.digit_merge` [Replication.lean:141](EffectiveMackeyGleason/Replication.lean#L141)
- `EMG.three_errors` [Replication.lean:151](EffectiveMackeyGleason/Replication.lean#L151)
- `EMG.path_bound` [Replication.lean:158](EffectiveMackeyGleason/Replication.lean#L158)

**RowGeometry (39)**

- `EMG.Operator.copy_source` [RowGeometry.lean:17](EffectiveMackeyGleason/RowGeometry.lean#L17)
- `EMG.Operator.copy_range` [RowGeometry.lean:25](EffectiveMackeyGleason/RowGeometry.lean#L25)
- `EMG.Operator.below_reverse` [RowGeometry.lean:29](EffectiveMackeyGleason/RowGeometry.lean#L29)
- `EMG.Operator.cut_remainder` [RowGeometry.lean:33](EffectiveMackeyGleason/RowGeometry.lean#L33)
- `EMG.Operator.FactorMeasure.upper` [RowGeometry.lean:39](EffectiveMackeyGleason/RowGeometry.lean#L39)
- `EMG.Operator.FactorMeasure.copy_le` [RowGeometry.lean:43](EffectiveMackeyGleason/RowGeometry.lean#L43)
- `EMG.Operator.FactorMeasure.place` [RowGeometry.lean:50](EffectiveMackeyGleason/RowGeometry.lean#L50)
- `EMG.Operator.FactorMeasure.rank_piece` [RowGeometry.lean:55](EffectiveMackeyGleason/RowGeometry.lean#L55)
- `EMG.Operator.RowCuts.append` [RowGeometry.lean:68](EffectiveMackeyGleason/RowGeometry.lean#L68)
- `EMG.Operator.FactorMeasure.partition` [RowGeometry.lean:88](EffectiveMackeyGleason/RowGeometry.lean#L88)
- `EMG.Operator.FactorMeasure.ninths` [RowGeometry.lean:116](EffectiveMackeyGleason/RowGeometry.lean#L116)
- `EMG.Operator.FactorMeasure.large_rows` [RowGeometry.lean:123](EffectiveMackeyGleason/RowGeometry.lean#L123)
- `EMG.Operator.FactorMeasure.small_rows` [RowGeometry.lean:134](EffectiveMackeyGleason/RowGeometry.lean#L134)
- `EMG.Operator.FactorMeasure.joint_size` [RowGeometry.lean:141](EffectiveMackeyGleason/RowGeometry.lean#L141)
- `EMG.Operator.FactorMeasure.triple` [RowGeometry.lean:147](EffectiveMackeyGleason/RowGeometry.lean#L147)
- `EMG.Operator.FactorMeasure.enlarge_three` [RowGeometry.lean:168](EffectiveMackeyGleason/RowGeometry.lean#L168)
- `EMG.Operator.FactorMeasure.small_local` [RowGeometry.lean:186](EffectiveMackeyGleason/RowGeometry.lean#L186)
- `EMG.Operator.turn_inside` [RowGeometry.lean:210](EffectiveMackeyGleason/RowGeometry.lean#L210)
- `EMG.Operator.turn_unit` [RowGeometry.lean:215](EffectiveMackeyGleason/RowGeometry.lean#L215)
- `EMG.Operator.turn_outside` [RowGeometry.lean:224](EffectiveMackeyGleason/RowGeometry.lean#L224)
- `EMG.Operator.turn_shift` [RowGeometry.lean:237](EffectiveMackeyGleason/RowGeometry.lean#L237)
- `EMG.Operator.pair_centered` [RowGeometry.lean:247](EffectiveMackeyGleason/RowGeometry.lean#L247)
- `EMG.Operator.centered_cost` [RowGeometry.lean:287](EffectiveMackeyGleason/RowGeometry.lean#L287)
- `EMG.Operator.FactorMeasure.compare_shift` [RowGeometry.lean:307](EffectiveMackeyGleason/RowGeometry.lean#L307)
- `EMG.Operator.FactorMeasure.large_local` [RowGeometry.lean:327](EffectiveMackeyGleason/RowGeometry.lean#L327)
- `EMG.Operator.finite_real_values` [RowGeometry.lean:338](EffectiveMackeyGleason/RowGeometry.lean#L338)
- `EMG.Operator.inverse_root_support` [RowGeometry.lean:348](EffectiveMackeyGleason/RowGeometry.lean#L348)
- `EMG.Operator.supports_of_finite_spectrum` [RowGeometry.lean:372](EffectiveMackeyGleason/RowGeometry.lean#L372)
- `EMG.Operator.finite_right_supports` [RowGeometry.lean:395](EffectiveMackeyGleason/RowGeometry.lean#L395)
- `EMG.Operator.FactorMeasure.ninth_rectangle` [RowGeometry.lean:398](EffectiveMackeyGleason/RowGeometry.lean#L398)
- `EMG.Operator.FactorMeasure.rank_rectangle` [RowGeometry.lean:409](EffectiveMackeyGleason/RowGeometry.lean#L409)
- `EMG.Operator.join_copy` [RowGeometry.lean:431](EffectiveMackeyGleason/RowGeometry.lean#L431)
- `EMG.Operator.rank_comparison` [RowGeometry.lean:447](EffectiveMackeyGleason/RowGeometry.lean#L447)
- `EMG.Operator.matrix_integral` [RowGeometry.lean:492](EffectiveMackeyGleason/RowGeometry.lean#L492)
- `EMG.Operator.matrix_faithful` [RowGeometry.lean:497](EffectiveMackeyGleason/RowGeometry.lean#L497)
- `EMG.Operator.matrix_linking` [RowGeometry.lean:511](EffectiveMackeyGleason/RowGeometry.lean#L511)
- `EMG.Operator.matrix_seed` [RowGeometry.lean:540](EffectiveMackeyGleason/RowGeometry.lean#L540)
- `EMG.Operator.matrix_rectangle` [RowGeometry.lean:548](EffectiveMackeyGleason/RowGeometry.lean#L548)
- `EMG.Operator.matrix_large_rectangle` [RowGeometry.lean:564](EffectiveMackeyGleason/RowGeometry.lean#L564)

**RowPrices (2)**

- `EMG.Sharp.row_certificate` [RowPrices.lean:19](EffectiveMackeyGleason/RowPrices.lean#L19)
- `EMG.Sharp.row_from_copies` [RowPrices.lean:31](EffectiveMackeyGleason/RowPrices.lean#L31)

**ScalarFit (6)**

- `EMG.ScalarFit.on_ray` [ScalarFit.lean:17](EffectiveMackeyGleason/ScalarFit.lean#L17)
- `EMG.ScalarFit.bounded` [ScalarFit.lean:20](EffectiveMackeyGleason/ScalarFit.lean#L20)
- `EMG.ScalarFit.frame` [ScalarFit.lean:26](EffectiveMackeyGleason/ScalarFit.lean#L26)
- `EMG.ScalarFit.unrestricted` [ScalarFit.lean:34](EffectiveMackeyGleason/ScalarFit.lean#L34)
- `EMG.ScalarFit.measurable` [ScalarFit.lean:44](EffectiveMackeyGleason/ScalarFit.lean#L44)
- `EMG.ScalarFit.local_borel` [ScalarFit.lean:62](EffectiveMackeyGleason/ScalarFit.lean#L62)

**Scales (20)**

- `EMG.bits_eq` [Scales.lean:17](EffectiveMackeyGleason/Scales.lean#L17)
- `EMG.bits_lt` [Scales.lean:18](EffectiveMackeyGleason/Scales.lean#L18)
- `EMG.width_eq` [Scales.lean:19](EffectiveMackeyGleason/Scales.lean#L19)
- `EMG.width_pos` [Scales.lean:25](EffectiveMackeyGleason/Scales.lean#L25)
- `EMG.limit_pos` [Scales.lean:26](EffectiveMackeyGleason/Scales.lean#L26)
- `EMG.slices_pos` [Scales.lean:28](EffectiveMackeyGleason/Scales.lean#L28)
- `EMG.width_real` [Scales.lean:29](EffectiveMackeyGleason/Scales.lean#L29)
- `EMG.slices_real` [Scales.lean:30](EffectiveMackeyGleason/Scales.lean#L30)
- `EMG.slice_count` [Scales.lean:32](EffectiveMackeyGleason/Scales.lean#L32)
- `EMG.width_large` [Scales.lean:46](EffectiveMackeyGleason/Scales.lean#L46)
- `EMG.leaf_ratio` [Scales.lean:48](EffectiveMackeyGleason/Scales.lean#L48)
- `EMG.slices_count` [Scales.lean:55](EffectiveMackeyGleason/Scales.lean#L55)
- `EMG.bw_pos` [Scales.lean:61](EffectiveMackeyGleason/Scales.lean#L61)
- `EMG.effective_factor` [Scales.lean:67](EffectiveMackeyGleason/Scales.lean#L67)
- `EMG.effective_cap` [Scales.lean:72](EffectiveMackeyGleason/Scales.lean#L72)
- `EMG.unrestricted_cap` [Scales.lean:79](EffectiveMackeyGleason/Scales.lean#L79)
- `EMG.borel_cap` [Scales.lean:82](EffectiveMackeyGleason/Scales.lean#L82)
- `EMG.exponent_bound` [Scales.lean:85](EffectiveMackeyGleason/Scales.lean#L85)
- `EMG.exponential_compare` [Scales.lean:91](EffectiveMackeyGleason/Scales.lean#L91)
- `EMG.huge_cap` [Scales.lean:102](EffectiveMackeyGleason/Scales.lean#L102)

**Separation (21)**

- `EMG.Separation.single_sum` [Separation.lean:24](EffectiveMackeyGleason/Separation.lean#L24)
- `EMG.Separation.product_dual` [Separation.lean:28](EffectiveMackeyGleason/Separation.lean#L28)
- `EMG.Separation.mem_attainable` [Separation.lean:50](EffectiveMackeyGleason/Separation.lean#L50)
- `EMG.Separation.closure_of_support` [Separation.lean:57](EffectiveMackeyGleason/Separation.lean#L57)
- `EMG.Separation.closure_of_poincare` [Separation.lean:73](EffectiveMackeyGleason/Separation.lean#L73)
- `EMG.Separation.constant_of_gap` [Separation.lean:80](EffectiveMackeyGleason/Separation.lean#L80)
- `EMG.Separation.edge_div` [Separation.lean:103](EffectiveMackeyGleason/Separation.lean#L103)
- `EMG.Separation.routed_edge` [Separation.lean:116](EffectiveMackeyGleason/Separation.lean#L116)
- `EMG.Separation.routed_of_gap` [Separation.lean:136](EffectiveMackeyGleason/Separation.lean#L136)
- `EMG.Separation.route_vector` [Separation.lean:146](EffectiveMackeyGleason/Separation.lean#L146)
- `EMG.Separation.repair_bound` [Separation.lean:156](EffectiveMackeyGleason/Separation.lean#L156)
- `EMG.Separation.flow_eta_of_closure` [Separation.lean:182](EffectiveMackeyGleason/Separation.lean#L182)
- `EMG.Separation.flow_eta` [Separation.lean:200](EffectiveMackeyGleason/Separation.lean#L200)
- `EMG.Separation.extend_gradient` [Separation.lean:210](EffectiveMackeyGleason/Separation.lean#L210)
- `EMG.Separation.edge_functionals` [Separation.lean:249](EffectiveMackeyGleason/Separation.lean#L249)
- `EMG.Separation.predual_pairing` [Separation.lean:272](EffectiveMackeyGleason/Separation.lean#L272)
- `EMG.Separation.exact_of_predual_support` [Separation.lean:285](EffectiveMackeyGleason/Separation.lean#L285)
- `EMG.Separation.flow_exact` [Separation.lean:310](EffectiveMackeyGleason/Separation.lean#L310)
- `EMG.Separation.exact_of_proper` [Separation.lean:317](EffectiveMackeyGleason/Separation.lean#L317)
- `EMG.Separation.exact_of_corners` [Separation.lean:336](EffectiveMackeyGleason/Separation.lean#L336)
- `EMG.Separation.eta_of_corners` [Separation.lean:352](EffectiveMackeyGleason/Separation.lean#L352)

**SharedAngles (9)**

- `EMG.SharedAngles.cover` [SharedAngles.lean:13](EffectiveMackeyGleason/SharedAngles.lean#L13)
- `EMG.SharedAngles.covers` [SharedAngles.lean:19](EffectiveMackeyGleason/SharedAngles.lean#L19)
- `EMG.SharedAngles.excluded_angle` [SharedAngles.lean:23](EffectiveMackeyGleason/SharedAngles.lean#L23)
- `EMG.SharedAngles.rank_peak` [SharedAngles.lean:33](EffectiveMackeyGleason/SharedAngles.lean#L33)
- `EMG.SharedAngles.complexOdd_peak` [SharedAngles.lean:47](EffectiveMackeyGleason/SharedAngles.lean#L47)
- `EMG.SharedAngles.latitudeThree_peak` [SharedAngles.lean:61](EffectiveMackeyGleason/SharedAngles.lean#L61)
- `EMG.SharedAngles.latitudeFour_peak` [SharedAngles.lean:75](EffectiveMackeyGleason/SharedAngles.lean#L75)
- `EMG.SharedAngles.latitudeEight_peak` [SharedAngles.lean:89](EffectiveMackeyGleason/SharedAngles.lean#L89)
- `EMG.SharedAngles.reflected_peak` [SharedAngles.lean:100](EffectiveMackeyGleason/SharedAngles.lean#L100)

**SharedComplex (13)**

- `EMG.SharedLine.ComplexPlane.compact` [SharedComplex.lean:13](EffectiveMackeyGleason/SharedComplex.lean#L13)
- `EMG.SharedLine.ComplexPlane.cont` [SharedComplex.lean:29](EffectiveMackeyGleason/SharedComplex.lean#L29)
- `EMG.SharedLine.ComplexPlane.overlap` [SharedComplex.lean:34](EffectiveMackeyGleason/SharedComplex.lean#L34)
- `EMG.SharedLine.ComplexPlane.orth` [SharedComplex.lean:39](EffectiveMackeyGleason/SharedComplex.lean#L39)
- `EMG.SharedLine.ComplexPlane.symm` [SharedComplex.lean:43](EffectiveMackeyGleason/SharedComplex.lean#L43)
- `EMG.SharedLine.ComplexPlane.proportional` [SharedComplex.lean:46](EffectiveMackeyGleason/SharedComplex.lean#L46)
- `EMG.SharedLine.ComplexPlane.unit` [SharedComplex.lean:52](EffectiveMackeyGleason/SharedComplex.lean#L52)
- `EMG.SharedLine.ComplexPlane.sum` [SharedComplex.lean:66](EffectiveMackeyGleason/SharedComplex.lean#L66)
- `EMG.SharedLine.ComplexPlane.common` [SharedComplex.lean:73](EffectiveMackeyGleason/SharedComplex.lean#L73)
- `EMG.SharedLine.ComplexPlane.expand` [SharedComplex.lean:80](EffectiveMackeyGleason/SharedComplex.lean#L80)
- `EMG.SharedLine.ComplexPlane.normal_unique` [SharedComplex.lean:88](EffectiveMackeyGleason/SharedComplex.lean#L88)
- `EMG.SharedLine.ComplexPlane.incidence` [SharedComplex.lean:113](EffectiveMackeyGleason/SharedComplex.lean#L113)
- `EMG.SharedLine.ComplexPlane.slice_overlap` [SharedComplex.lean:131](EffectiveMackeyGleason/SharedComplex.lean#L131)

**SharedCosts (3)**

- `EMG.SharedCosts.unrestricted` [SharedCosts.lean:23](EffectiveMackeyGleason/SharedCosts.lean#L23)
- `EMG.SharedCosts.borel` [SharedCosts.lean:29](EffectiveMackeyGleason/SharedCosts.lean#L29)
- `EMG.SharedCosts.low_orders` [SharedCosts.lean:35](EffectiveMackeyGleason/SharedCosts.lean#L35)

**SharedEnvelope (13)**

- `EMG.SharedLine.localLower` [SharedEnvelope.lean:16](EffectiveMackeyGleason/SharedEnvelope.lean#L16)
- `EMG.SharedLine.boundedLocal` [SharedEnvelope.lean:20](EffectiveMackeyGleason/SharedEnvelope.lean#L20)
- `EMG.SharedLine.upper_le` [SharedEnvelope.lean:23](EffectiveMackeyGleason/SharedEnvelope.lean#L23)
- `EMG.SharedLine.le_upper` [SharedEnvelope.lean:26](EffectiveMackeyGleason/SharedEnvelope.lean#L26)
- `EMG.SharedLine.near_upper` [SharedEnvelope.lean:29](EffectiveMackeyGleason/SharedEnvelope.lean#L29)
- `EMG.SharedLine.approach` [SharedEnvelope.lean:34](EffectiveMackeyGleason/SharedEnvelope.lean#L34)
- `EMG.SharedLine.upper_semicontinuous` [SharedEnvelope.lean:40](EffectiveMackeyGleason/SharedEnvelope.lean#L40)
- `EMG.SharedLine.neg_bound` [SharedEnvelope.lean:56](EffectiveMackeyGleason/SharedEnvelope.lean#L56)
- `EMG.SharedLine.mid_measurable` [SharedEnvelope.lean:60](EffectiveMackeyGleason/SharedEnvelope.lean#L60)
- `EMG.SharedLine.mid_bound` [SharedEnvelope.lean:65](EffectiveMackeyGleason/SharedEnvelope.lean#L65)
- `EMG.SharedLine.mid_distance` [SharedEnvelope.lean:73](EffectiveMackeyGleason/SharedEnvelope.lean#L73)
- `EMG.SharedLine.oriented` [SharedEnvelope.lean:94](EffectiveMackeyGleason/SharedEnvelope.lean#L94)
- `EMG.SharedLine.mid_difference` [SharedEnvelope.lean:117](EffectiveMackeyGleason/SharedEnvelope.lean#L117)

**SharedEquator (5)**

- `EMG.SharedThree.Grouped.bound` [SharedEquator.lean:19](EffectiveMackeyGleason/SharedEquator.lean#L19)
- `EMG.SharedThree.Fibre.total_eq` [SharedEquator.lean:76](EffectiveMackeyGleason/SharedEquator.lean#L76)
- `EMG.SharedThree.direction_bound` [SharedEquator.lean:87](EffectiveMackeyGleason/SharedEquator.lean#L87)
- `EMG.SharedThree.Position.bound` [SharedEquator.lean:115](EffectiveMackeyGleason/SharedEquator.lean#L115)
- `EMG.SharedThree.three_fit` [SharedEquator.lean:133](EffectiveMackeyGleason/SharedEquator.lean#L133)

**SharedField (10)**

- `EMG.SharedField.rank_bound` [SharedField.lean:20](EffectiveMackeyGleason/SharedField.lean#L20)
- `EMG.SharedField.symmetric_bound` [SharedField.lean:31](EffectiveMackeyGleason/SharedField.lean#L31)
- `EMG.SharedField.BalancedAxis.bound` [SharedField.lean:42](EffectiveMackeyGleason/SharedField.lean#L42)
- `EMG.SharedField.complex_bound` [SharedField.lean:55](EffectiveMackeyGleason/SharedField.lean#L55)
- `EMG.SharedField.real_borel_bound` [SharedField.lean:75](EffectiveMackeyGleason/SharedField.lean#L75)
- `EMG.SharedField.real_unrestricted_bound` [SharedField.lean:85](EffectiveMackeyGleason/SharedField.lean#L85)
- `EMG.SharedField.corner_fit` [SharedField.lean:96](EffectiveMackeyGleason/SharedField.lean#L96)
- `EMG.SharedField.complex_corner` [SharedField.lean:108](EffectiveMackeyGleason/SharedField.lean#L108)
- `EMG.SharedField.real_corner_unrestricted` [SharedField.lean:117](EffectiveMackeyGleason/SharedField.lean#L117)
- `EMG.SharedField.real_corner_borel` [SharedField.lean:127](EffectiveMackeyGleason/SharedField.lean#L127)

**SharedFour (10)**

- `EMG.SharedFour.cube_average` [SharedFour.lean:20](EffectiveMackeyGleason/SharedFour.lean#L20)
- `EMG.SharedFour.cube_bound` [SharedFour.lean:26](EffectiveMackeyGleason/SharedFour.lean#L26)
- `EMG.SharedFour.Cube.bound` [SharedFour.lean:38](EffectiveMackeyGleason/SharedFour.lean#L38)
- `EMG.SharedFour.square_bound` [SharedFour.lean:44](EffectiveMackeyGleason/SharedFour.lean#L44)
- `EMG.SharedFour.Square.bound` [SharedFour.lean:49](EffectiveMackeyGleason/SharedFour.lean#L49)
- `EMG.SharedFour.Comparison.bound` [SharedFour.lean:71](EffectiveMackeyGleason/SharedFour.lean#L71)
- `EMG.SharedFour.EvenStep.bound` [SharedFour.lean:79](EffectiveMackeyGleason/SharedFour.lean#L79)
- `EMG.SharedFour.Peeling.bound` [SharedFour.lean:92](EffectiveMackeyGleason/SharedFour.lean#L92)
- `EMG.SharedFour.fourth_fit` [SharedFour.lean:99](EffectiveMackeyGleason/SharedFour.lean#L99)
- `EMG.SharedFour.low_orders` [SharedFour.lean:104](EffectiveMackeyGleason/SharedFour.lean#L104)

**SharedGeometry (5)**

- `EMG.SharedLine.Incidence.completion` [SharedGeometry.lean:19](EffectiveMackeyGleason/SharedGeometry.lean#L19)
- `EMG.SharedLine.unique_normal` [SharedGeometry.lean:57](EffectiveMackeyGleason/SharedGeometry.lean#L57)
- `EMG.SharedLine.plane_incidence` [SharedGeometry.lean:81](EffectiveMackeyGleason/SharedGeometry.lean#L81)
- `EMG.SharedLine.Slices.near` [SharedGeometry.lean:115](EffectiveMackeyGleason/SharedGeometry.lean#L115)
- `EMG.SharedLine.local_width` [SharedGeometry.lean:144](EffectiveMackeyGleason/SharedGeometry.lean#L144)

**SharedHeight (5)**

- `EMG.SharedLine.weight_mass` [SharedHeight.lean:13](EffectiveMackeyGleason/SharedHeight.lean#L13)
- `EMG.SharedLine.beta_mass` [SharedHeight.lean:23](EffectiveMackeyGleason/SharedHeight.lean#L23)
- `EMG.SharedLine.tail_integral` [SharedHeight.lean:37](EffectiveMackeyGleason/SharedHeight.lean#L37)
- `EMG.SharedLine.column` [SharedHeight.lean:66](EffectiveMackeyGleason/SharedHeight.lean#L66)
- `EMG.SharedLine.real_marginal` [SharedHeight.lean:72](EffectiveMackeyGleason/SharedHeight.lean#L72)

**SharedKernel (5)**

- `EMG.SharedLine.Coupling.estimate` [SharedKernel.lean:32](EffectiveMackeyGleason/SharedKernel.lean#L32)
- `EMG.SharedLine.Representation.fit` [SharedKernel.lean:56](EffectiveMackeyGleason/SharedKernel.lean#L56)
- `EMG.SharedLine.complex_representation` [SharedKernel.lean:68](EffectiveMackeyGleason/SharedKernel.lean#L68)
- `EMG.SharedLine.height_density` [SharedKernel.lean:85](EffectiveMackeyGleason/SharedKernel.lean#L85)
- `EMG.SharedLine.real_representation` [SharedKernel.lean:90](EffectiveMackeyGleason/SharedKernel.lean#L90)

**SharedMarginal (9)**

- `EMG.SharedLine.density_nonneg` [SharedMarginal.lean:10](EffectiveMackeyGleason/SharedMarginal.lean#L10)
- `EMG.SharedLine.column_integrable` [SharedMarginal.lean:14](EffectiveMackeyGleason/SharedMarginal.lean#L14)
- `EMG.SharedLine.column_norm` [SharedMarginal.lean:27](EffectiveMackeyGleason/SharedMarginal.lean#L27)
- `EMG.SharedLine.weighted_integrable` [SharedMarginal.lean:38](EffectiveMackeyGleason/SharedMarginal.lean#L38)
- `EMG.SharedLine.triangle_integrable` [SharedMarginal.lean:44](EffectiveMackeyGleason/SharedMarginal.lean#L44)
- `EMG.SharedLine.real_density` [SharedMarginal.lean:66](EffectiveMackeyGleason/SharedMarginal.lean#L66)
- `EMG.SharedLine.real_height_representation` [SharedMarginal.lean:92](EffectiveMackeyGleason/SharedMarginal.lean#L92)
- `EMG.SharedLine.complex_beta_identity` [SharedMarginal.lean:111](EffectiveMackeyGleason/SharedMarginal.lean#L111)
- `EMG.SharedLine.complex_height_representation` [SharedMarginal.lean:118](EffectiveMackeyGleason/SharedMarginal.lean#L118)

**SharedPair (4)**

- `EMG.SharedPair.corner_of_fit` [SharedPair.lean:28](EffectiveMackeyGleason/SharedPair.lean#L28)
- `EMG.SharedPair.single` [SharedPair.lean:40](EffectiveMackeyGleason/SharedPair.lean#L40)
- `EMG.SharedPair.complex` [SharedPair.lean:69](EffectiveMackeyGleason/SharedPair.lean#L69)
- `EMG.SharedPair.real` [SharedPair.lean:74](EffectiveMackeyGleason/SharedPair.lean#L74)

**SharedPole (8)**

- `EMG.SharedLine.predecessor` [SharedPole.lean:9](EffectiveMackeyGleason/SharedPole.lean#L9)
- `EMG.SharedLine.Cap.bottom` [SharedPole.lean:49](EffectiveMackeyGleason/SharedPole.lean#L49)
- `EMG.SharedLine.Cap.slide` [SharedPole.lean:55](EffectiveMackeyGleason/SharedPole.lean#L55)
- `EMG.SharedLine.Cap.step` [SharedPole.lean:87](EffectiveMackeyGleason/SharedPole.lean#L87)
- `EMG.SharedLine.scale_pos` [SharedPole.lean:111](EffectiveMackeyGleason/SharedPole.lean#L111)
- `EMG.SharedLine.scale_bound` [SharedPole.lean:115](EffectiveMackeyGleason/SharedPole.lean#L115)
- `EMG.SharedLine.Cap.low` [SharedPole.lean:123](EffectiveMackeyGleason/SharedPole.lean#L123)
- `EMG.SharedLine.pole` [SharedPole.lean:139](EffectiveMackeyGleason/SharedPole.lean#L139)

**SharedScalar (6)**

- `EMG.SharedLine.midpoint` [SharedScalar.lean:17](EffectiveMackeyGleason/SharedScalar.lean#L17)
- `EMG.SharedLine.scalar_fit` [SharedScalar.lean:24](EffectiveMackeyGleason/SharedScalar.lean#L24)
- `EMG.SharedLine.shared_of_pair` [SharedScalar.lean:39](EffectiveMackeyGleason/SharedScalar.lean#L39)
- `EMG.SharedLine.scalar_relation` [SharedScalar.lean:48](EffectiveMackeyGleason/SharedScalar.lean#L48)
- `EMG.SharedLine.real_relation` [SharedScalar.lean:58](EffectiveMackeyGleason/SharedScalar.lean#L58)
- `EMG.SharedLine.complex_relation` [SharedScalar.lean:68](EffectiveMackeyGleason/SharedScalar.lean#L68)

**SharedThree (3)**

- `EMG.SharedThree.signed_bound` [SharedThree.lean:15](EffectiveMackeyGleason/SharedThree.lean#L15)
- `EMG.SharedThree.Chart.compare` [SharedThree.lean:54](EffectiveMackeyGleason/SharedThree.lean#L54)
- `EMG.SharedThree.fit` [SharedThree.lean:83](EffectiveMackeyGleason/SharedThree.lean#L83)

**SharpAssembly (6)**

- `EMG.Sharp.abelian` [SharpAssembly.lean:11](EffectiveMackeyGleason/SharpAssembly.lean#L11)
- `EMG.Sharp.corner_average` [SharpAssembly.lean:26](EffectiveMackeyGleason/SharpAssembly.lean#L26)
- `EMG.Sharp.copy_sum` [SharpAssembly.lean:41](EffectiveMackeyGleason/SharpAssembly.lean#L41)
- `EMG.Sharp.copy_fit` [SharpAssembly.lean:68](EffectiveMackeyGleason/SharpAssembly.lean#L68)
- `EMG.Sharp.infinite` [SharpAssembly.lean:95](EffectiveMackeyGleason/SharpAssembly.lean#L95)
- `EMG.Sharp.spectral` [SharpAssembly.lean:132](EffectiveMackeyGleason/SharpAssembly.lean#L132)

**SharpBounds (10)**

- `EMG.Sharp.row_multiplier` [SharpBounds.lean:52](EffectiveMackeyGleason/SharpBounds.lean#L52)
- `EMG.Sharp.pair_price` [SharpBounds.lean:57](EffectiveMackeyGleason/SharpBounds.lean#L57)
- `EMG.Sharp.low_price` [SharpBounds.lean:60](EffectiveMackeyGleason/SharpBounds.lean#L60)
- `EMG.Sharp.proper_price` [SharpBounds.lean:64](EffectiveMackeyGleason/SharpBounds.lean#L64)
- `EMG.Sharp.discount` [SharpBounds.lean:68](EffectiveMackeyGleason/SharpBounds.lean#L68)
- `EMG.Sharp.finite_price` [SharpBounds.lean:71](EffectiveMackeyGleason/SharpBounds.lean#L71)
- `EMG.Sharp.total_price` [SharpBounds.lean:76](EffectiveMackeyGleason/SharpBounds.lean#L76)
- `EMG.Sharp.prices_nonneg` [SharpBounds.lean:81](EffectiveMackeyGleason/SharpBounds.lean#L81)
- `EMG.Sharp.absorb` [SharpBounds.lean:85](EffectiveMackeyGleason/SharpBounds.lean#L85)
- `EMG.Sharp.split_price` [SharpBounds.lean:93](EffectiveMackeyGleason/SharpBounds.lean#L93)

**SharpCapacity (24)**

- `EMG.SharpCapacity.gap_pos` [SharpCapacity.lean:15](EffectiveMackeyGleason/SharpCapacity.lean#L15)
- `EMG.SharpCapacity.capacity_pos` [SharpCapacity.lean:20](EffectiveMackeyGleason/SharpCapacity.lean#L20)
- `EMG.SharpCapacity.kappa_eq` [SharpCapacity.lean:22](EffectiveMackeyGleason/SharpCapacity.lean#L22)
- `EMG.SharpCapacity.kappa_bounds` [SharpCapacity.lean:27](EffectiveMackeyGleason/SharpCapacity.lean#L27)
- `EMG.SharpCapacity.TraceData.modulus` [SharpCapacity.lean:59](EffectiveMackeyGleason/SharpCapacity.lean#L59)
- `EMG.SharpCapacity.TraceData.calculus` [SharpCapacity.lean:64](EffectiveMackeyGleason/SharpCapacity.lean#L64)
- `EMG.SharpCapacity.finite_poincare` [SharpCapacity.lean:68](EffectiveMackeyGleason/SharpCapacity.lean#L68)
- `EMG.SharpCapacity.predual_poincare` [SharpCapacity.lean:129](EffectiveMackeyGleason/SharpCapacity.lean#L129)
- `EMG.SharpCapacity.poincare` [SharpCapacity.lean:143](EffectiveMackeyGleason/SharpCapacity.lean#L143)
- `EMG.SharpCapacity.exact_flow` [SharpCapacity.lean:148](EffectiveMackeyGleason/SharpCapacity.lean#L148)
- `EMG.SharpCapacity.flow_eta` [SharpCapacity.lean:155](EffectiveMackeyGleason/SharpCapacity.lean#L155)
- `EMG.SharpCapacity.incidence` [SharpCapacity.lean:177](EffectiveMackeyGleason/SharpCapacity.lean#L177)
- `EMG.SharpCapacity.cancellation` [SharpCapacity.lean:194](EffectiveMackeyGleason/SharpCapacity.lean#L194)
- `EMG.SharpCapacity.block_cost` [SharpCapacity.lean:206](EffectiveMackeyGleason/SharpCapacity.lean#L206)
- `EMG.SharpCapacity.reverse_root` [SharpCapacity.lean:217](EffectiveMackeyGleason/SharpCapacity.lean#L217)
- `EMG.SharpCapacity.vertex_cost` [SharpCapacity.lean:224](EffectiveMackeyGleason/SharpCapacity.lean#L224)
- `EMG.SharpCapacity.flow_bound` [SharpCapacity.lean:246](EffectiveMackeyGleason/SharpCapacity.lean#L246)
- `EMG.SharpCapacity.unit_bound` [SharpCapacity.lean:267](EffectiveMackeyGleason/SharpCapacity.lean#L267)
- `EMG.SharpCapacity.scaled_bound` [SharpCapacity.lean:282](EffectiveMackeyGleason/SharpCapacity.lean#L282)
- `EMG.SharpCapacity.balance` [SharpCapacity.lean:296](EffectiveMackeyGleason/SharpCapacity.lean#L296)
- `EMG.SharpCapacity.unrestricted` [SharpCapacity.lean:315](EffectiveMackeyGleason/SharpCapacity.lean#L315)
- `EMG.SharpCapacity.linearization` [SharpCapacity.lean:320](EffectiveMackeyGleason/SharpCapacity.lean#L320)
- `EMG.SharpCapacity.linearization_decimal` [SharpCapacity.lean:325](EffectiveMackeyGleason/SharpCapacity.lean#L325)
- `EMG.SharpCapacity.retract` [SharpCapacity.lean:334](EffectiveMackeyGleason/SharpCapacity.lean#L334)

**SharpEndpoints (4)**

- `EMG.Sharp.strict_linearization` [SharpEndpoints.lean:12](EffectiveMackeyGleason/SharpEndpoints.lean#L12)
- `EMG.Sharp.jordan` [SharpEndpoints.lean:17](EffectiveMackeyGleason/SharpEndpoints.lean#L17)
- `EMG.Sharp.jordan_unrestricted` [SharpEndpoints.lean:38](EffectiveMackeyGleason/SharpEndpoints.lean#L38)
- `EMG.Sharp.jordan_borel` [SharpEndpoints.lean:49](EffectiveMackeyGleason/SharpEndpoints.lean#L49)

**SharpField (50)**

- `EMG.SharpField.spectral_cost` [SharpField.lean:11](EffectiveMackeyGleason/SharpField.lean#L11)
- `EMG.SharpField.bisector` [SharpField.lean:19](EffectiveMackeyGleason/SharpField.lean#L19)
- `EMG.SharpField.bloch_angle` [SharpField.lean:29](EffectiveMackeyGleason/SharpField.lean#L29)
- `EMG.SharpField.zero_planes` [SharpField.lean:34](EffectiveMackeyGleason/SharpField.lean#L34)
- `EMG.SharpField.thirteen_axes` [SharpField.lean:47](EffectiveMackeyGleason/SharpField.lean#L47)
- `EMG.SharpField.step_of_relation` [SharpField.lean:68](EffectiveMackeyGleason/SharpField.lean#L68)
- `EMG.SharpField.Step.bound` [SharpField.lean:79](EffectiveMackeyGleason/SharpField.lean#L79)
- `EMG.SharpField.Step.relax` [SharpField.lean:91](EffectiveMackeyGleason/SharpField.lean#L91)
- `EMG.SharpField.Peak.up` [SharpField.lean:102](EffectiveMackeyGleason/SharpField.lean#L102)
- `EMG.SharpField.Peak.le` [SharpField.lean:104](EffectiveMackeyGleason/SharpField.lean#L104)
- `EMG.SharpField.absorb` [SharpField.lean:107](EffectiveMackeyGleason/SharpField.lean#L107)
- `EMG.SharpField.two_angles` [SharpField.lean:116](EffectiveMackeyGleason/SharpField.lean#L116)
- `EMG.SharpField.third` [SharpField.lean:133](EffectiveMackeyGleason/SharpField.lean#L133)
- `EMG.SharpField.Mirror.bound` [SharpField.lean:150](EffectiveMackeyGleason/SharpField.lean#L150)
- `EMG.SharpField.plane_test` [SharpField.lean:166](EffectiveMackeyGleason/SharpField.lean#L166)
- `EMG.SharpField.planes` [SharpField.lean:175](EffectiveMackeyGleason/SharpField.lean#L175)
- `EMG.SharpField.anchors_eq` [SharpField.lean:187](EffectiveMackeyGleason/SharpField.lean#L187)
- `EMG.SharpField.complexOddU` [SharpField.lean:189](EffectiveMackeyGleason/SharpField.lean#L189)
- `EMG.SharpField.complexOddB` [SharpField.lean:195](EffectiveMackeyGleason/SharpField.lean#L195)
- `EMG.SharpField.realRankU` [SharpField.lean:201](EffectiveMackeyGleason/SharpField.lean#L201)
- `EMG.SharpField.realRankB` [SharpField.lean:207](EffectiveMackeyGleason/SharpField.lean#L207)
- `EMG.SharpField.complexRankU` [SharpField.lean:213](EffectiveMackeyGleason/SharpField.lean#L213)
- `EMG.SharpField.complexRankB` [SharpField.lean:217](EffectiveMackeyGleason/SharpField.lean#L217)
- `EMG.SharpField.realOddU` [SharpField.lean:221](EffectiveMackeyGleason/SharpField.lean#L221)
- `EMG.SharpField.realOddB` [SharpField.lean:226](EffectiveMackeyGleason/SharpField.lean#L226)
- `EMG.SharpField.pair_bound` [SharpField.lean:239](EffectiveMackeyGleason/SharpField.lean#L239)
- `EMG.SharpField.full_bound` [SharpField.lean:244](EffectiveMackeyGleason/SharpField.lean#L244)
- `EMG.SharpField.real_split` [SharpField.lean:249](EffectiveMackeyGleason/SharpField.lean#L249)
- `EMG.SharpField.sign_glue` [SharpField.lean:255](EffectiveMackeyGleason/SharpField.lean#L255)
- `EMG.SharpField.gluing_three` [SharpField.lean:261](EffectiveMackeyGleason/SharpField.lean#L261)
- `EMG.SharpField.equal_pair` [SharpField.lean:267](EffectiveMackeyGleason/SharpField.lean#L267)
- `EMG.SharpField.complexC2U` [SharpField.lean:272](EffectiveMackeyGleason/SharpField.lean#L272)
- `EMG.SharpField.complexC3U` [SharpField.lean:277](EffectiveMackeyGleason/SharpField.lean#L277)
- `EMG.SharpField.complexC2B` [SharpField.lean:282](EffectiveMackeyGleason/SharpField.lean#L282)
- `EMG.SharpField.complexC3B` [SharpField.lean:287](EffectiveMackeyGleason/SharpField.lean#L287)
- `EMG.SharpField.realC2U` [SharpField.lean:292](EffectiveMackeyGleason/SharpField.lean#L292)
- `EMG.SharpField.realC3U` [SharpField.lean:297](EffectiveMackeyGleason/SharpField.lean#L297)
- `EMG.SharpField.realC2B` [SharpField.lean:302](EffectiveMackeyGleason/SharpField.lean#L302)
- `EMG.SharpField.realC3B` [SharpField.lean:307](EffectiveMackeyGleason/SharpField.lean#L307)
- `EMG.SharpField.odd_relation` [SharpField.lean:318](EffectiveMackeyGleason/SharpField.lean#L318)
- `EMG.SharpField.sign_average` [SharpField.lean:327](EffectiveMackeyGleason/SharpField.lean#L327)
- `EMG.SharpField.bloch_relation` [SharpField.lean:339](EffectiveMackeyGleason/SharpField.lean#L339)
- `EMG.SharpField.spectral_step` [SharpField.lean:356](EffectiveMackeyGleason/SharpField.lean#L356)
- `EMG.SharpField.direction_step` [SharpField.lean:363](EffectiveMackeyGleason/SharpField.lean#L363)
- `EMG.SharpField.mirror_relation` [SharpField.lean:371](EffectiveMackeyGleason/SharpField.lean#L371)
- `EMG.SharpField.bridge` [SharpField.lean:396](EffectiveMackeyGleason/SharpField.lean#L396)
- `EMG.SharpField.chord_pos` [SharpField.lean:419](EffectiveMackeyGleason/SharpField.lean#L419)
- `EMG.SharpField.residual_direction` [SharpField.lean:423](EffectiveMackeyGleason/SharpField.lean#L423)
- `EMG.SharpField.projected_direction` [SharpField.lean:438](EffectiveMackeyGleason/SharpField.lean#L438)
- `EMG.SharpField.peak_exists` [SharpField.lean:457](EffectiveMackeyGleason/SharpField.lean#L457)

**SharpMain (6)**

- `EMG.Sharp.restrict` [SharpMain.lean:22](EffectiveMackeyGleason/SharpMain.lean#L22)
- `EMG.Sharp.theorem_of_bands` [SharpMain.lean:55](EffectiveMackeyGleason/SharpMain.lean#L55)
- `EMG.Sharp.complex_unrestricted` [SharpMain.lean:86](EffectiveMackeyGleason/SharpMain.lean#L86)
- `EMG.Sharp.complex_borel` [SharpMain.lean:90](EffectiveMackeyGleason/SharpMain.lean#L90)
- `EMG.Sharp.real_unrestricted` [SharpMain.lean:94](EffectiveMackeyGleason/SharpMain.lean#L94)
- `EMG.Sharp.real_borel` [SharpMain.lean:98](EffectiveMackeyGleason/SharpMain.lean#L98)

**SharpScalar (30)**

- `EMG.SharpScalar.predecessor` [SharpScalar.lean:11](EffectiveMackeyGleason/SharpScalar.lean#L11)
- `EMG.SharpScalar.Profile.bottom` [SharpScalar.lean:52](EffectiveMackeyGleason/SharpScalar.lean#L52)
- `EMG.SharpScalar.Profile.slide` [SharpScalar.lean:57](EffectiveMackeyGleason/SharpScalar.lean#L57)
- `EMG.SharpScalar.Profile.step` [SharpScalar.lean:83](EffectiveMackeyGleason/SharpScalar.lean#L83)
- `EMG.SharpScalar.Profile.low` [SharpScalar.lean:105](EffectiveMackeyGleason/SharpScalar.lean#L105)
- `EMG.SharpScalar.pole` [SharpScalar.lean:120](EffectiveMackeyGleason/SharpScalar.lean#L120)
- `EMG.SharpScalar.centered` [SharpScalar.lean:174](EffectiveMackeyGleason/SharpScalar.lean#L174)
- `EMG.SharpScalar.oscillation` [SharpScalar.lean:187](EffectiveMackeyGleason/SharpScalar.lean#L187)
- `EMG.SharpScalar.envelope` [SharpScalar.lean:258](EffectiveMackeyGleason/SharpScalar.lean#L258)
- `EMG.SharpScalar.midpoint` [SharpScalar.lean:286](EffectiveMackeyGleason/SharpScalar.lean#L286)
- `EMG.SharpScalar.pi_bound` [SharpScalar.lean:340](EffectiveMackeyGleason/SharpScalar.lean#L340)
- `EMG.SharpScalar.haar_variance` [SharpScalar.lean:359](EffectiveMackeyGleason/SharpScalar.lean#L359)
- `EMG.SharpScalar.haar_difference` [SharpScalar.lean:365](EffectiveMackeyGleason/SharpScalar.lean#L365)
- `EMG.SharpScalar.relation_of_fit` [SharpScalar.lean:396](EffectiveMackeyGleason/SharpScalar.lean#L396)
- `EMG.SharpScalar.subtract` [SharpScalar.lean:410](EffectiveMackeyGleason/SharpScalar.lean#L410)
- `EMG.SharpScalar.borel_fit` [SharpScalar.lean:429](EffectiveMackeyGleason/SharpScalar.lean#L429)
- `EMG.SharpScalar.S_borel` [SharpScalar.lean:439](EffectiveMackeyGleason/SharpScalar.lean#L439)
- `EMG.SharpScalar.S_unrestricted` [SharpScalar.lean:445](EffectiveMackeyGleason/SharpScalar.lean#L445)
- `EMG.SharpScalar.scalar_constants` [SharpScalar.lean:468](EffectiveMackeyGleason/SharpScalar.lean#L468)
- `EMG.SharpScalar.Sample.integrable` [SharpScalar.lean:497](EffectiveMackeyGleason/SharpScalar.lean#L497)
- `EMG.SharpScalar.Sample.bound` [SharpScalar.lean:504](EffectiveMackeyGleason/SharpScalar.lean#L504)
- `EMG.SharpScalar.complex_marginals` [SharpScalar.lean:528](EffectiveMackeyGleason/SharpScalar.lean#L528)
- `EMG.SharpScalar.density_variance` [SharpScalar.lean:545](EffectiveMackeyGleason/SharpScalar.lean#L545)
- `EMG.SharpScalar.Density.center` [SharpScalar.lean:568](EffectiveMackeyGleason/SharpScalar.lean#L568)
- `EMG.SharpScalar.real_marginals` [SharpScalar.lean:587](EffectiveMackeyGleason/SharpScalar.lean#L587)
- `EMG.SharpScalar.restore` [SharpScalar.lean:617](EffectiveMackeyGleason/SharpScalar.lean#L617)
- `EMG.SharpScalar.projection_frames` [SharpScalar.lean:624](EffectiveMackeyGleason/SharpScalar.lean#L624)
- `EMG.SharpScalar.projection_borel` [SharpScalar.lean:638](EffectiveMackeyGleason/SharpScalar.lean#L638)
- `EMG.SharpScalar.projection_unrestricted` [SharpScalar.lean:651](EffectiveMackeyGleason/SharpScalar.lean#L651)
- `EMG.SharpScalar.dirichlet_density` [SharpScalar.lean:665](EffectiveMackeyGleason/SharpScalar.lean#L665)

**SignedRoot (25)**

- `EMG.SignedRoot.coefficient_pos` [SignedRoot.lean:9](EffectiveMackeyGleason/SignedRoot.lean#L9)
- `EMG.SignedRoot.coefficient_le` [SignedRoot.lean:13](EffectiveMackeyGleason/SignedRoot.lean#L13)
- `EMG.SignedRoot.derivative_square` [SignedRoot.lean:19](EffectiveMackeyGleason/SignedRoot.lean#L19)
- `EMG.SignedRoot.contribution` [SignedRoot.lean:23](EffectiveMackeyGleason/SignedRoot.lean#L23)
- `EMG.SignedRoot.Block.lower` [SignedRoot.lean:49](EffectiveMackeyGleason/SignedRoot.lean#L49)
- `EMG.SignedRoot.TracePath.rate_bounds` [SignedRoot.lean:63](EffectiveMackeyGleason/SignedRoot.lean#L63)
- `EMG.SignedRoot.TracePath.estimate` [SignedRoot.lean:76](EffectiveMackeyGleason/SignedRoot.lean#L76)
- `EMG.SignedRoot.mixed_kernel` [SignedRoot.lean:106](EffectiveMackeyGleason/SignedRoot.lean#L106)
- `EMG.SignedRoot.mixed_divided_difference` [SignedRoot.lean:120](EffectiveMackeyGleason/SignedRoot.lean#L120)
- `EMG.SignedRoot.heat_pos` [SignedRoot.lean:133](EffectiveMackeyGleason/SignedRoot.lean#L133)
- `EMG.SignedRoot.heat_integrable` [SignedRoot.lean:135](EffectiveMackeyGleason/SignedRoot.lean#L135)
- `EMG.SignedRoot.heat_total` [SignedRoot.lean:143](EffectiveMackeyGleason/SignedRoot.lean#L143)
- `EMG.SignedRoot.Spectrum.profile_nonneg` [SignedRoot.lean:166](EffectiveMackeyGleason/SignedRoot.lean#L166)
- `EMG.SignedRoot.Spectrum.joint` [SignedRoot.lean:169](EffectiveMackeyGleason/SignedRoot.lean#L169)
- `EMG.SignedRoot.Spectrum.profile_integrable` [SignedRoot.lean:180](EffectiveMackeyGleason/SignedRoot.lean#L180)
- `EMG.SignedRoot.Spectrum.profile_total` [SignedRoot.lean:184](EffectiveMackeyGleason/SignedRoot.lean#L184)
- `EMG.SignedRoot.integrated_cs` [SignedRoot.lean:195](EffectiveMackeyGleason/SignedRoot.lean#L195)
- `EMG.SignedRoot.factor_bound` [SignedRoot.lean:237](EffectiveMackeyGleason/SignedRoot.lean#L237)
- `EMG.SignedRoot.Model.modulus` [SignedRoot.lean:332](EffectiveMackeyGleason/SignedRoot.lean#L332)
- `EMG.SignedRoot.scalar_inverse` [SignedRoot.lean:343](EffectiveMackeyGleason/SignedRoot.lean#L343)
- `EMG.SignedRoot.scalar_mass` [SignedRoot.lean:352](EffectiveMackeyGleason/SignedRoot.lean#L352)
- `EMG.SignedRoot.inverse_bound` [SignedRoot.lean:355](EffectiveMackeyGleason/SignedRoot.lean#L355)
- `EMG.SignedRoot.scalar_modulus` [SignedRoot.lean:367](EffectiveMackeyGleason/SignedRoot.lean#L367)
- `EMG.SignedRoot.diagonal_modulus` [SignedRoot.lean:376](EffectiveMackeyGleason/SignedRoot.lean#L376)
- `EMG.SignedRoot.scalar_lower` [SignedRoot.lean:384](EffectiveMackeyGleason/SignedRoot.lean#L384)

**Spectral (11)**

- `EMG.weight_sum` [Spectral.lean:15](EffectiveMackeyGleason/Spectral.lean#L15)
- `EMG.weight_nonneg` [Spectral.lean:20](EffectiveMackeyGleason/Spectral.lean#L20)
- `EMG.term_bound` [Spectral.lean:75](EffectiveMackeyGleason/Spectral.lean#L75)
- `EMG.lift_sum` [Spectral.lean:87](EffectiveMackeyGleason/Spectral.lean#L87)
- `EMG.lift_growth` [Spectral.lean:92](EffectiveMackeyGleason/Spectral.lean#L92)
- `EMG.lift_proj` [Spectral.lean:98](EffectiveMackeyGleason/Spectral.lean#L98)
- `EMG.lift_homog` [Spectral.lean:107](EffectiveMackeyGleason/Spectral.lean#L107)
- `EMG.spectral_transfer` [Spectral.lean:129](EffectiveMackeyGleason/Spectral.lean#L129)
- `EMG.dual_bound` [Spectral.lean:142](EffectiveMackeyGleason/Spectral.lean#L142)
- `EMG.fit_norm` [Spectral.lean:153](EffectiveMackeyGleason/Spectral.lean#L153)
- `EMG.exact_unique` [Spectral.lean:161](EffectiveMackeyGleason/Spectral.lean#L161)

**SpectralLaw (27)**

- `EMG.Compression.factor_layer_cake` [SpectralLaw.lean:39](EffectiveMackeyGleason/SpectralLaw.lean#L39)
- `EMG.Compression.factorWeight_nonneg` [SpectralLaw.lean:71](EffectiveMackeyGleason/SpectralLaw.lean#L71)
- `EMG.Compression.factorTail_antitone` [SpectralLaw.lean:76](EffectiveMackeyGleason/SpectralLaw.lean#L76)
- `EMG.Compression.factorTail_range` [SpectralLaw.lean:81](EffectiveMackeyGleason/SpectralLaw.lean#L81)
- `EMG.Compression.factorTail_support` [SpectralLaw.lean:86](EffectiveMackeyGleason/SpectralLaw.lean#L86)
- `EMG.Compression.factorTail_mean` [SpectralLaw.lean:101](EffectiveMackeyGleason/SpectralLaw.lean#L101)
- `EMG.Compression.factorTail_corr` [SpectralLaw.lean:106](EffectiveMackeyGleason/SpectralLaw.lean#L106)
- `EMG.Compression.factor_mean` [SpectralLaw.lean:118](EffectiveMackeyGleason/SpectralLaw.lean#L118)
- `EMG.Compression.factor_correlation` [SpectralLaw.lean:123](EffectiveMackeyGleason/SpectralLaw.lean#L123)
- `EMG.Compression.factor_momentLaw` [SpectralLaw.lean:128](EffectiveMackeyGleason/SpectralLaw.lean#L128)
- `EMG.Compression.factor_variance` [SpectralLaw.lean:145](EffectiveMackeyGleason/SpectralLaw.lean#L145)
- `EMG.Compression.factor_mesh` [SpectralLaw.lean:149](EffectiveMackeyGleason/SpectralLaw.lean#L149)
- `EMG.Compression.factor_mesh_of_data` [SpectralLaw.lean:157](EffectiveMackeyGleason/SpectralLaw.lean#L157)
- `EMG.Compression.factor_probability` [SpectralLaw.lean:162](EffectiveMackeyGleason/SpectralLaw.lean#L162)
- `EMG.Compression.factor_energy_nonneg` [SpectralLaw.lean:170](EffectiveMackeyGleason/SpectralLaw.lean#L170)
- `EMG.Compression.factor_defect_integral` [SpectralLaw.lean:178](EffectiveMackeyGleason/SpectralLaw.lean#L178)
- `EMG.Compression.factor_data_of_traces` [SpectralLaw.lean:192](EffectiveMackeyGleason/SpectralLaw.lean#L192)
- `EMG.Compression.factor_corner_trace` [SpectralLaw.lean:208](EffectiveMackeyGleason/SpectralLaw.lean#L208)
- `EMG.Compression.factor_trace_split` [SpectralLaw.lean:212](EffectiveMackeyGleason/SpectralLaw.lean#L212)
- `EMG.Compression.factor_corner_defect` [SpectralLaw.lean:218](EffectiveMackeyGleason/SpectralLaw.lean#L218)
- `EMG.Compression.factor_cross_symm` [SpectralLaw.lean:225](EffectiveMackeyGleason/SpectralLaw.lean#L225)
- `EMG.Compression.factor_data_of_corners` [SpectralLaw.lean:235](EffectiveMackeyGleason/SpectralLaw.lean#L235)
- `EMG.Compression.factorTail_interval` [SpectralLaw.lean:261](EffectiveMackeyGleason/SpectralLaw.lean#L261)
- `EMG.Compression.factorMesh_split` [SpectralLaw.lean:269](EffectiveMackeyGleason/SpectralLaw.lean#L269)
- `EMG.Compression.factor_compression` [SpectralLaw.lean:278](EffectiveMackeyGleason/SpectralLaw.lean#L278)
- `EMG.Compression.tailMesh_eq_Ico` [SpectralLaw.lean:297](EffectiveMackeyGleason/SpectralLaw.lean#L297)
- `EMG.Compression.factor_child_grid` [SpectralLaw.lean:317](EffectiveMackeyGleason/SpectralLaw.lean#L317)

**SpinDistance (3)**

- `EMG.Jordan.Spin.borelCharge` [SpinDistance.lean:12](EffectiveMackeyGleason/SpinDistance.lean#L12)
- `EMG.Jordan.Spin.sharpLower` [SpinDistance.lean:19](EffectiveMackeyGleason/SpinDistance.lean#L19)
- `EMG.Jordan.Spin.sharpUpper` [SpinDistance.lean:66](EffectiveMackeyGleason/SpinDistance.lean#L66)

**Sync (6)**

- `EMG.Sync.mass` [Sync.lean:14](EffectiveMackeyGleason/Sync.lean#L14)
- `EMG.Sync.flatten` [Sync.lean:25](EffectiveMackeyGleason/Sync.lean#L25)
- `EMG.Sync.resultant` [Sync.lean:38](EffectiveMackeyGleason/Sync.lean#L38)
- `EMG.Sync.cost` [Sync.lean:54](EffectiveMackeyGleason/Sync.lean#L54)
- `EMG.Sync.terminal` [Sync.lean:92](EffectiveMackeyGleason/Sync.lean#L92)
- `EMG.Sync.iterate` [Sync.lean:113](EffectiveMackeyGleason/Sync.lean#L113)

**TableCut (7)**

- `EMG.Sync.children_mass` [TableCut.lean:15](EffectiveMackeyGleason/TableCut.lean#L15)
- `EMG.Sync.children_vec` [TableCut.lean:19](EffectiveMackeyGleason/TableCut.lean#L19)
- `EMG.Sync.children_value` [TableCut.lean:23](EffectiveMackeyGleason/TableCut.lean#L23)
- `EMG.Sync.children_potential` [TableCut.lean:27](EffectiveMackeyGleason/TableCut.lean#L27)
- `EMG.Sync.common` [TableCut.lean:34](EffectiveMackeyGleason/TableCut.lean#L34)
- `EMG.Sync.plan_of_trials` [TableCut.lean:92](EffectiveMackeyGleason/TableCut.lean#L92)
- `EMG.Sync.mesh_of_schedule` [TableCut.lean:130](EffectiveMackeyGleason/TableCut.lean#L130)

**TailAxes (4)**

- `EMG.Tail.doubling` [TailAxes.lean:14](EffectiveMackeyGleason/TailAxes.lean#L14)
- `EMG.Tail.turn` [TailAxes.lean:29](EffectiveMackeyGleason/TailAxes.lean#L29)
- `EMG.Tail.step` [TailAxes.lean:42](EffectiveMackeyGleason/TailAxes.lean#L42)
- `EMG.Tail.fold_digit` [TailAxes.lean:51](EffectiveMackeyGleason/TailAxes.lean#L51)

**TailBands (6)**

- `EMG.Tail.Band.residual_flip` [TailBands.lean:26](EffectiveMackeyGleason/TailBands.lean#L26)
- `EMG.Tail.Band.Lower.one_sided` [TailBands.lean:39](EffectiveMackeyGleason/TailBands.lean#L39)
- `EMG.Tail.Band.Join.error` [TailBands.lean:58](EffectiveMackeyGleason/TailBands.lean#L58)
- `EMG.Tail.Band.Join.lower` [TailBands.lean:75](EffectiveMackeyGleason/TailBands.lean#L75)
- `EMG.Tail.Band.two_bands` [TailBands.lean:87](EffectiveMackeyGleason/TailBands.lean#L87)
- `EMG.Tail.Band.three_bands` [TailBands.lean:93](EffectiveMackeyGleason/TailBands.lean#L93)

**TailBinary (5)**

- `EMG.Tail.binaryStart` [TailBinary.lean:28](EffectiveMackeyGleason/TailBinary.lean#L28)
- `EMG.Tail.binaryScore_bound` [TailBinary.lean:36](EffectiveMackeyGleason/TailBinary.lean#L36)
- `EMG.Tail.binaryScore_step` [TailBinary.lean:45](EffectiveMackeyGleason/TailBinary.lean#L45)
- `EMG.Tail.layers` [TailBinary.lean:68](EffectiveMackeyGleason/TailBinary.lean#L68)
- `EMG.Tail.diagonal` [TailBinary.lean:104](EffectiveMackeyGleason/TailBinary.lean#L104)

**TailBlocks (3)**

- `EMG.Tail.Blocks.union` [TailBlocks.lean:36](EffectiveMackeyGleason/TailBlocks.lean#L36)
- `EMG.Tail.blocks282` [TailBlocks.lean:46](EffectiveMackeyGleason/TailBlocks.lean#L46)
- `EMG.Tail.common_diagonal` [TailBlocks.lean:52](EffectiveMackeyGleason/TailBlocks.lean#L52)

**TailBudget (4)**

- `EMG.Tail.Band.budget_le` [TailBudget.lean:19](EffectiveMackeyGleason/TailBudget.lean#L19)
- `EMG.Tail.Band.single_budget` [TailBudget.lean:27](EffectiveMackeyGleason/TailBudget.lean#L27)
- `EMG.Tail.Band.pair_budget` [TailBudget.lean:34](EffectiveMackeyGleason/TailBudget.lean#L34)
- `EMG.Tail.Band.triple_budget` [TailBudget.lean:46](EffectiveMackeyGleason/TailBudget.lean#L46)

**TailDilation (1)**

- `EMG.Tail.lift_pair` [TailDilation.lean:54](EffectiveMackeyGleason/TailDilation.lean#L54)

**TailEven (5)**

- `EMG.Tail.signed_grid` [TailEven.lean:9](EffectiveMackeyGleason/TailEven.lean#L9)
- `EMG.Tail.even92` [TailEven.lean:32](EffectiveMackeyGleason/TailEven.lean#L32)
- `EMG.Tail.merge_bound` [TailEven.lean:57](EffectiveMackeyGleason/TailEven.lean#L57)
- `EMG.Tail.union_bound` [TailEven.lean:64](EffectiveMackeyGleason/TailEven.lean#L64)
- `EMG.Tail.even282` [TailEven.lean:86](EffectiveMackeyGleason/TailEven.lean#L86)

**TailFit (3)**

- `EMG.Tail.half_fit` [TailFit.lean:15](EffectiveMackeyGleason/TailFit.lean#L15)
- `EMG.Tail.rectangle` [TailFit.lean:76](EffectiveMackeyGleason/TailFit.lean#L76)
- `EMG.Tail.double_odd_fit` [TailFit.lean:94](EffectiveMackeyGleason/TailFit.lean#L94)

**TailFlow (6)**

- `EMG.Tail.capacity` [TailFlow.lean:11](EffectiveMackeyGleason/TailFlow.lean#L11)
- `EMG.Tail.retract` [TailFlow.lean:25](EffectiveMackeyGleason/TailFlow.lean#L25)
- `EMG.Tail.lower_zero` [TailFlow.lean:39](EffectiveMackeyGleason/TailFlow.lean#L39)
- `EMG.Tail.lower_bound` [TailFlow.lean:46](EffectiveMackeyGleason/TailFlow.lean#L46)
- `EMG.Tail.lower_vertex` [TailFlow.lean:55](EffectiveMackeyGleason/TailFlow.lean#L55)
- `EMG.Tail.tests` [TailFlow.lean:70](EffectiveMackeyGleason/TailFlow.lean#L70)

**TailGram (8)**

- `EMG.Tail.gram_polynomial` [TailGram.lean:10](EffectiveMackeyGleason/TailGram.lean#L10)
- `EMG.Tail.ordered_gram` [TailGram.lean:16](EffectiveMackeyGleason/TailGram.lean#L16)
- `EMG.Tail.column_gram` [TailGram.lean:23](EffectiveMackeyGleason/TailGram.lean#L23)
- `EMG.Tail.transfer_gram` [TailGram.lean:30](EffectiveMackeyGleason/TailGram.lean#L30)
- `EMG.Tail.orthogonal_column` [TailGram.lean:43](EffectiveMackeyGleason/TailGram.lean#L43)
- `EMG.Tail.rectangle_entry` [TailGram.lean:46](EffectiveMackeyGleason/TailGram.lean#L46)
- `EMG.Tail.compressed_gram` [TailGram.lean:56](EffectiveMackeyGleason/TailGram.lean#L56)
- `EMG.Tail.range_projection` [TailGram.lean:64](EffectiveMackeyGleason/TailGram.lean#L64)

**TailKernel (3)**

- `EMG.Tail.kernel_symmetry` [TailKernel.lean:6](EffectiveMackeyGleason/TailKernel.lean#L6)
- `EMG.Tail.kernel_compression` [TailKernel.lean:16](EffectiveMackeyGleason/TailKernel.lean#L16)
- `EMG.Tail.common_column` [TailKernel.lean:35](EffectiveMackeyGleason/TailKernel.lean#L35)

**TailLocal (4)**

- `EMG.Tail.local_cost` [TailLocal.lean:50](EffectiveMackeyGleason/TailLocal.lean#L50)
- `EMG.Tail.table_step` [TailLocal.lean:66](EffectiveMackeyGleason/TailLocal.lean#L66)
- `EMG.Tail.seven_local` [TailLocal.lean:86](EffectiveMackeyGleason/TailLocal.lean#L86)
- `EMG.Tail.seven_147` [TailLocal.lean:96](EffectiveMackeyGleason/TailLocal.lean#L96)

**TailMesh (1)**

- `EMG.Tail.mesh` [TailMesh.lean:13](EffectiveMackeyGleason/TailMesh.lean#L13)

**TailOdd (3)**

- `EMG.Tail.odd_data` [TailOdd.lean:18](EffectiveMackeyGleason/TailOdd.lean#L18)
- `EMG.Tail.values` [TailOdd.lean:36](EffectiveMackeyGleason/TailOdd.lean#L36)
- `EMG.Tail.reversal` [TailOdd.lean:59](EffectiveMackeyGleason/TailOdd.lean#L59)

**TailRectangle (2)**

- `EMG.Tail.recover_entry` [TailRectangle.lean:27](EffectiveMackeyGleason/TailRectangle.lean#L27)
- `EMG.Tail.rectangle_of_transport` [TailRectangle.lean:48](EffectiveMackeyGleason/TailRectangle.lean#L48)

**TailRouting (6)**

- `EMG.Tail.gap96_pos` [TailRouting.lean:12](EffectiveMackeyGleason/TailRouting.lean#L12)
- `EMG.Tail.capacity96` [TailRouting.lean:17](EffectiveMackeyGleason/TailRouting.lean#L17)
- `EMG.Tail.expanders96` [TailRouting.lean:25](EffectiveMackeyGleason/TailRouting.lean#L25)
- `EMG.Tail.incidence` [TailRouting.lean:39](EffectiveMackeyGleason/TailRouting.lean#L39)
- `EMG.Tail.support96` [TailRouting.lean:55](EffectiveMackeyGleason/TailRouting.lean#L55)
- `EMG.Tail.flows_of_transport` [TailRouting.lean:70](EffectiveMackeyGleason/TailRouting.lean#L70)

**TailRows (11)**

- `EMG.Tail.exchange` [TailRows.lean:47](EffectiveMackeyGleason/TailRows.lean#L47)
- `EMG.Tail.cancellation` [TailRows.lean:57](EffectiveMackeyGleason/TailRows.lean#L57)
- `EMG.Tail.diameter` [TailRows.lean:68](EffectiveMackeyGleason/TailRows.lean#L68)
- `EMG.Tail.center_neg` [TailRows.lean:79](EffectiveMackeyGleason/TailRows.lean#L79)
- `EMG.Tail.center_zero` [TailRows.lean:82](EffectiveMackeyGleason/TailRows.lean#L82)
- `EMG.Tail.upper_le` [TailRows.lean:84](EffectiveMackeyGleason/TailRows.lean#L84)
- `EMG.Tail.le_upper` [TailRows.lean:90](EffectiveMackeyGleason/TailRows.lean#L90)
- `EMG.Tail.center_error` [TailRows.lean:96](EffectiveMackeyGleason/TailRows.lean#L96)
- `EMG.Tail.rescale` [TailRows.lean:112](EffectiveMackeyGleason/TailRows.lean#L112)
- `EMG.Tail.descend` [TailRows.lean:120](EffectiveMackeyGleason/TailRows.lean#L120)
- `EMG.Tail.last_pair` [TailRows.lean:130](EffectiveMackeyGleason/TailRows.lean#L130)

**TailSigned (4)**

- `EMG.Tail.signed` [TailSigned.lean:15](EffectiveMackeyGleason/TailSigned.lean#L15)
- `EMG.Tail.signed_binary` [TailSigned.lean:26](EffectiveMackeyGleason/TailSigned.lean#L26)
- `EMG.Tail.disjoint_sum` [TailSigned.lean:60](EffectiveMackeyGleason/TailSigned.lean#L60)
- `EMG.Tail.mesh_sum` [TailSigned.lean:94](EffectiveMackeyGleason/TailSigned.lean#L94)

**TailTables (2)**

- `EMG.Tail.Round.estimate` [TailTables.lean:41](EffectiveMackeyGleason/TailTables.lean#L41)
- `EMG.Tail.seven_tables` [TailTables.lean:49](EffectiveMackeyGleason/TailTables.lean#L49)

**TailTree (5)**

- `EMG.Tail.avg_unit` [TailTree.lean:13](EffectiveMackeyGleason/TailTree.lean#L13)
- `EMG.Tail.pair_tree` [TailTree.lean:24](EffectiveMackeyGleason/TailTree.lean#L24)
- `EMG.Tail.double_tree` [TailTree.lean:34](EffectiveMackeyGleason/TailTree.lean#L34)
- `EMG.Tail.leaves` [TailTree.lean:56](EffectiveMackeyGleason/TailTree.lean#L56)
- `EMG.Tail.vertex` [TailTree.lean:69](EffectiveMackeyGleason/TailTree.lean#L69)

**TerminalMix (18)**

- `EffectiveMackeyGleason.TerminalMix.mean_support` [TerminalMix.lean:10](EffectiveMackeyGleason/TerminalMix.lean#L10)
- `EffectiveMackeyGleason.TerminalMix.coeff_mem` [TerminalMix.lean:33](EffectiveMackeyGleason/TerminalMix.lean#L33)
- `EffectiveMackeyGleason.TerminalMix.match_error` [TerminalMix.lean:39](EffectiveMackeyGleason/TerminalMix.lean#L39)
- `EffectiveMackeyGleason.TerminalMix.matched_integral` [TerminalMix.lean:48](EffectiveMackeyGleason/TerminalMix.lean#L48)
- `EffectiveMackeyGleason.TerminalMix.matched_grid` [TerminalMix.lean:65](EffectiveMackeyGleason/TerminalMix.lean#L65)
- `EffectiveMackeyGleason.TerminalMix.mix_bound` [TerminalMix.lean:88](EffectiveMackeyGleason/TerminalMix.lean#L88)
- `EffectiveMackeyGleason.TerminalMix.alpha_mem` [TerminalMix.lean:94](EffectiveMackeyGleason/TerminalMix.lean#L94)
- `EffectiveMackeyGleason.TerminalMix.penultimate` [TerminalMix.lean:96](EffectiveMackeyGleason/TerminalMix.lean#L96)
- `EffectiveMackeyGleason.TerminalMix.last` [TerminalMix.lean:106](EffectiveMackeyGleason/TerminalMix.lean#L106)
- `EffectiveMackeyGleason.TerminalMix.variance_profile` [TerminalMix.lean:117](EffectiveMackeyGleason/TerminalMix.lean#L117)
- `EffectiveMackeyGleason.TerminalMix.uniform_cap` [TerminalMix.lean:122](EffectiveMackeyGleason/TerminalMix.lean#L122)
- `EffectiveMackeyGleason.TerminalMix.pure_absorption` [TerminalMix.lean:128](EffectiveMackeyGleason/TerminalMix.lean#L128)
- `EffectiveMackeyGleason.TerminalMix.joint_absorption` [TerminalMix.lean:140](EffectiveMackeyGleason/TerminalMix.lean#L140)
- `EffectiveMackeyGleason.TerminalMix.absorption_strict` [TerminalMix.lean:152](EffectiveMackeyGleason/TerminalMix.lean#L152)
- `EffectiveMackeyGleason.TerminalMix.f_mono` [TerminalMix.lean:155](EffectiveMackeyGleason/TerminalMix.lean#L155)
- `EffectiveMackeyGleason.TerminalMix.f_lipschitz` [TerminalMix.lean:158](EffectiveMackeyGleason/TerminalMix.lean#L158)
- `EffectiveMackeyGleason.TerminalMix.f_concave` [TerminalMix.lean:169](EffectiveMackeyGleason/TerminalMix.lean#L169)
- `EffectiveMackeyGleason.TerminalMix.block_factors` [TerminalMix.lean:179](EffectiveMackeyGleason/TerminalMix.lean#L179)

**TerminalMixGrid (5)**

- `EffectiveMackeyGleason.TerminalMix.right_grid` [TerminalMixGrid.lean:12](EffectiveMackeyGleason/TerminalMixGrid.lean#L12)
- `EffectiveMackeyGleason.TerminalMix.profile_mem` [TerminalMixGrid.lean:64](EffectiveMackeyGleason/TerminalMixGrid.lean#L64)
- `EffectiveMackeyGleason.TerminalMix.profile_mono` [TerminalMixGrid.lean:69](EffectiveMackeyGleason/TerminalMixGrid.lean#L69)
- `EffectiveMackeyGleason.TerminalMix.profile_symm` [TerminalMixGrid.lean:79](EffectiveMackeyGleason/TerminalMixGrid.lean#L79)
- `EffectiveMackeyGleason.TerminalMix.profile_grid` [TerminalMixGrid.lean:83](EffectiveMackeyGleason/TerminalMixGrid.lean#L83)

**TerminalMixIntegral (8)**

- `EffectiveMackeyGleason.TerminalMix.profile_integrable` [TerminalMixIntegral.lean:11](EffectiveMackeyGleason/TerminalMixIntegral.lean#L11)
- `EffectiveMackeyGleason.TerminalMix.profile_zero` [TerminalMixIntegral.lean:23](EffectiveMackeyGleason/TerminalMixIntegral.lean#L23)
- `EffectiveMackeyGleason.TerminalMix.y_integrable` [TerminalMixIntegral.lean:25](EffectiveMackeyGleason/TerminalMixIntegral.lean#L25)
- `EffectiveMackeyGleason.TerminalMix.kernel_norm` [TerminalMixIntegral.lean:32](EffectiveMackeyGleason/TerminalMixIntegral.lean#L32)
- `EffectiveMackeyGleason.TerminalMix.cauchy_support` [TerminalMixIntegral.lean:44](EffectiveMackeyGleason/TerminalMixIntegral.lean#L44)
- `EffectiveMackeyGleason.TerminalMix.mean_cauchy` [TerminalMixIntegral.lean:74](EffectiveMackeyGleason/TerminalMixIntegral.lean#L74)
- `EffectiveMackeyGleason.TerminalMix.mean_defect` [TerminalMixIntegral.lean:87](EffectiveMackeyGleason/TerminalMixIntegral.lean#L87)
- `EffectiveMackeyGleason.TerminalMix.integral_support` [TerminalMixIntegral.lean:95](EffectiveMackeyGleason/TerminalMixIntegral.lean#L95)

**TerminalMixScalar (7)**

- `EffectiveMackeyGleason.TerminalMix.y_mem` [TerminalMixScalar.lean:13](EffectiveMackeyGleason/TerminalMixScalar.lean#L13)
- `EffectiveMackeyGleason.TerminalMix.step_support` [TerminalMixScalar.lean:19](EffectiveMackeyGleason/TerminalMixScalar.lean#L19)
- `EffectiveMackeyGleason.TerminalMix.step_slope` [TerminalMixScalar.lean:24](EffectiveMackeyGleason/TerminalMixScalar.lean#L24)
- `EffectiveMackeyGleason.TerminalMix.step_mem` [TerminalMixScalar.lean:34](EffectiveMackeyGleason/TerminalMixScalar.lean#L34)
- `EffectiveMackeyGleason.TerminalMix.polynomial_bound` [TerminalMixScalar.lean:42](EffectiveMackeyGleason/TerminalMixScalar.lean#L42)
- `EffectiveMackeyGleason.TerminalMix.strict_bound` [TerminalMixScalar.lean:76](EffectiveMackeyGleason/TerminalMixScalar.lean#L76)
- `EffectiveMackeyGleason.TerminalMix.bound` [TerminalMixScalar.lean:97](EffectiveMackeyGleason/TerminalMixScalar.lean#L97)

**TerminalMixVariance (6)**

- `EffectiveMackeyGleason.TerminalMix.variance_identity` [TerminalMixVariance.lean:10](EffectiveMackeyGleason/TerminalMixVariance.lean#L10)
- `EffectiveMackeyGleason.TerminalMix.variance_average` [TerminalMixVariance.lean:31](EffectiveMackeyGleason/TerminalMixVariance.lean#L31)
- `EffectiveMackeyGleason.TerminalMix.variance_cauchy` [TerminalMixVariance.lean:38](EffectiveMackeyGleason/TerminalMixVariance.lean#L38)
- `EffectiveMackeyGleason.TerminalMix.variance_defect` [TerminalMixVariance.lean:44](EffectiveMackeyGleason/TerminalMixVariance.lean#L44)
- `EffectiveMackeyGleason.TerminalMix.variance_matching` [TerminalMixVariance.lean:56](EffectiveMackeyGleason/TerminalMixVariance.lean#L56)
- `EffectiveMackeyGleason.TerminalMix.variance_cap` [TerminalMixVariance.lean:69](EffectiveMackeyGleason/TerminalMixVariance.lean#L69)

**ThreeByThree (4)**

- `EMG.ThreeByThree.lines` [ThreeByThree.lean:18](EffectiveMackeyGleason/ThreeByThree.lean#L18)
- `EMG.ThreeByThree.promote` [ThreeByThree.lean:47](EffectiveMackeyGleason/ThreeByThree.lean#L47)
- `EMG.ThreeByThree.unrestricted` [ThreeByThree.lean:86](EffectiveMackeyGleason/ThreeByThree.lean#L86)
- `EMG.ThreeByThree.local_borel` [ThreeByThree.lean:95](EffectiveMackeyGleason/ThreeByThree.lean#L95)

**TightCharge (13)**

- `EMG.TightCharge.rational` [TightCharge.lean:13](EffectiveMackeyGleason/TightCharge.lean#L13)
- `EMG.TightCharge.real_relation` [TightCharge.lean:24](EffectiveMackeyGleason/TightCharge.lean#L24)
- `EMG.TightCharge.relation` [TightCharge.lean:42](EffectiveMackeyGleason/TightCharge.lean#L42)
- `EMG.TightCharge.correction` [TightCharge.lean:75](EffectiveMackeyGleason/TightCharge.lean#L75)
- `EMG.TightCharge.sharp_charge` [TightCharge.lean:114](EffectiveMackeyGleason/TightCharge.lean#L114)
- `EMG.TightCharge.fit` [TightCharge.lean:146](EffectiveMackeyGleason/TightCharge.lean#L146)
- `EMG.TightCharge.clopen_fit` [TightCharge.lean:166](EffectiveMackeyGleason/TightCharge.lean#L166)
- `EMG.TightCharge.Balanced.natural` [TightCharge.lean:179](EffectiveMackeyGleason/TightCharge.lean#L179)
- `EMG.TightCharge.Balanced.integer` [TightCharge.lean:198](EffectiveMackeyGleason/TightCharge.lean#L198)
- `EMG.TightCharge.Balanced.rational_bound` [TightCharge.lean:219](EffectiveMackeyGleason/TightCharge.lean#L219)
- `EMG.TightCharge.Balanced.real_bound` [TightCharge.lean:228](EffectiveMackeyGleason/TightCharge.lean#L228)
- `EMG.TightCharge.Balanced.linear_fit` [TightCharge.lean:247](EffectiveMackeyGleason/TightCharge.lean#L247)
- `EMG.TightCharge.Balanced.correction` [TightCharge.lean:294](EffectiveMackeyGleason/TightCharge.lean#L294)

**TightChargeBalanced (2)**

- `EMG.TightCharge.Balanced.relation` [TightChargeBalanced.lean:14](EffectiveMackeyGleason/TightChargeBalanced.lean#L14)
- `EMG.TightCharge.Balanced.fit` [TightChargeBalanced.lean:51](EffectiveMackeyGleason/TightChargeBalanced.lean#L51)

**TightChargeGraph (5)**

- `EMG.TightCharge.divergence` [TightChargeGraph.lean:13](EffectiveMackeyGleason/TightChargeGraph.lean#L13)
- `EMG.TightCharge.cut_bound` [TightChargeGraph.lean:21](EffectiveMackeyGleason/TightChargeGraph.lean#L21)
- `EMG.TightCharge.orient` [TightChargeGraph.lean:43](EffectiveMackeyGleason/TightChargeGraph.lean#L43)
- `EMG.TightCharge.Mixed.direct` [TightChargeGraph.lean:105](EffectiveMackeyGleason/TightChargeGraph.lean#L105)
- `EMG.TightCharge.route` [TightChargeGraph.lean:112](EffectiveMackeyGleason/TightChargeGraph.lean#L112)

**TightChargePorts (9)**

- `EMG.TightCharge.left_cost` [TightChargePorts.lean:13](EffectiveMackeyGleason/TightChargePorts.lean#L13)
- `EMG.TightCharge.right_cost` [TightChargePorts.lean:26](EffectiveMackeyGleason/TightChargePorts.lean#L26)
- `EMG.TightCharge.ports` [TightChargePorts.lean:40](EffectiveMackeyGleason/TightChargePorts.lean#L40)
- `EMG.TightCharge.routed` [TightChargePorts.lean:45](EffectiveMackeyGleason/TightChargePorts.lean#L45)
- `EMG.TightCharge.integer_budget` [TightChargePorts.lean:94](EffectiveMackeyGleason/TightChargePorts.lean#L94)
- `EMG.TightCharge.balanced_lists` [TightChargePorts.lean:135](EffectiveMackeyGleason/TightChargePorts.lean#L135)
- `EMG.TightCharge.integer_lists` [TightChargePorts.lean:143](EffectiveMackeyGleason/TightChargePorts.lean#L143)
- `EMG.TightCharge.repeated` [TightChargePorts.lean:158](EffectiveMackeyGleason/TightChargePorts.lean#L158)
- `EMG.TightCharge.signed` [TightChargePorts.lean:173](EffectiveMackeyGleason/TightChargePorts.lean#L173)

**TightField (9)**

- `EMG.TightField.Branch.real_account` [TightField.lean:66](EffectiveMackeyGleason/TightField.lean#L66)
- `EMG.TightField.Branch.complex_account` [TightField.lean:69](EffectiveMackeyGleason/TightField.lean#L69)
- `EMG.TightField.planes` [TightField.lean:76](EffectiveMackeyGleason/TightField.lean#L76)
- `EMG.TightField.bloch_peak` [TightField.lean:89](EffectiveMackeyGleason/TightField.lean#L89)
- `EMG.TightField.rank_peak` [TightField.lean:98](EffectiveMackeyGleason/TightField.lean#L98)
- `EMG.TightField.plane_peak` [TightField.lean:107](EffectiveMackeyGleason/TightField.lean#L107)
- `EMG.TightField.pair_bound` [TightField.lean:123](EffectiveMackeyGleason/TightField.lean#L123)
- `EMG.TightField.full_bound` [TightField.lean:128](EffectiveMackeyGleason/TightField.lean#L128)
- `EMG.TightField.equal_pair` [TightField.lean:134](EffectiveMackeyGleason/TightField.lean#L134)

**TightFieldAnchors (8)**

- `EMG.TightField.Join.bound` [TightFieldAnchors.lean:17](EffectiveMackeyGleason/TightFieldAnchors.lean#L17)
- `EMG.TightField.Diag.bound` [TightFieldAnchors.lean:24](EffectiveMackeyGleason/TightFieldAnchors.lean#L24)
- `EMG.TightField.EqualLine.bound` [TightFieldAnchors.lean:31](EffectiveMackeyGleason/TightFieldAnchors.lean#L31)
- `EMG.TightField.triple_of_copy` [TightFieldAnchors.lean:42](EffectiveMackeyGleason/TightFieldAnchors.lean#L42)
- `EMG.TightField.Triple.bound` [TightFieldAnchors.lean:57](EffectiveMackeyGleason/TightFieldAnchors.lean#L57)
- `EMG.TightField.Anchor.bound` [TightFieldAnchors.lean:76](EffectiveMackeyGleason/TightFieldAnchors.lean#L76)
- `EMG.TightField.Merge.bound` [TightFieldAnchors.lean:90](EffectiveMackeyGleason/TightFieldAnchors.lean#L90)
- `EMG.TightField.Axis.bound` [TightFieldAnchors.lean:100](EffectiveMackeyGleason/TightFieldAnchors.lean#L100)

**TightFieldAxes (9)**

- `EMG.TightField.coordinates` [TightFieldAxes.lean:18](EffectiveMackeyGleason/TightFieldAxes.lean#L18)
- `EMG.TightField.sorted` [TightFieldAxes.lean:27](EffectiveMackeyGleason/TightFieldAxes.lean#L27)
- `EMG.TightField.polarity_abs` [TightFieldAxes.lean:39](EffectiveMackeyGleason/TightFieldAxes.lean#L39)
- `EMG.TightField.polarity_mul` [TightFieldAxes.lean:41](EffectiveMackeyGleason/TightFieldAxes.lean#L41)
- `EMG.TightField.six_axes` [TightFieldAxes.lean:47](EffectiveMackeyGleason/TightFieldAxes.lean#L47)
- `EMG.TightField.mask` [TightFieldAxes.lean:69](EffectiveMackeyGleason/TightFieldAxes.lean#L69)
- `EMG.TightField.anchor_choice` [TightFieldAxes.lean:104](EffectiveMackeyGleason/TightFieldAxes.lean#L104)
- `EMG.TightField.six_axis_steps` [TightFieldAxes.lean:139](EffectiveMackeyGleason/TightFieldAxes.lean#L139)
- `EMG.TightField.thirteen_axis_steps` [TightFieldAxes.lean:149](EffectiveMackeyGleason/TightFieldAxes.lean#L149)

**TightFieldBasis (6)**

- `EMG.TightField.Frame.data` [TightFieldBasis.lean:17](EffectiveMackeyGleason/TightFieldBasis.lean#L17)
- `EMG.TightField.assemble_diag` [TightFieldBasis.lean:47](EffectiveMackeyGleason/TightFieldBasis.lean#L47)
- `EMG.TightField.calibrate` [TightFieldBasis.lean:51](EffectiveMackeyGleason/TightFieldBasis.lean#L51)
- `EMG.TightField.calibration` [TightFieldBasis.lean:76](EffectiveMackeyGleason/TightFieldBasis.lean#L76)
- `EMG.TightField.residual_data` [TightFieldBasis.lean:83](EffectiveMackeyGleason/TightFieldBasis.lean#L83)
- `EMG.TightField.positive_bound` [TightFieldBasis.lean:92](EffectiveMackeyGleason/TightFieldBasis.lean#L92)

**TightFieldFit (4)**

- `EMG.TightField.real_fit` [TightFieldFit.lean:16](EffectiveMackeyGleason/TightFieldFit.lean#L16)
- `EMG.TightField.Phase.compare` [TightFieldFit.lean:50](EffectiveMackeyGleason/TightFieldFit.lean#L50)
- `EMG.TightField.Phase.bound` [TightFieldFit.lean:76](EffectiveMackeyGleason/TightFieldFit.lean#L76)
- `EMG.TightField.complex_fit` [TightFieldFit.lean:96](EffectiveMackeyGleason/TightFieldFit.lean#L96)

**TightFieldGeometry (5)**

- `EMG.TightField.common_normal` [TightFieldGeometry.lean:12](EffectiveMackeyGleason/TightFieldGeometry.lean#L12)
- `EMG.TightField.field_bridge` [TightFieldGeometry.lean:42](EffectiveMackeyGleason/TightFieldGeometry.lean#L42)
- `EMG.TightField.field_direction` [TightFieldGeometry.lean:53](EffectiveMackeyGleason/TightFieldGeometry.lean#L53)
- `EMG.TightField.bloch_step` [TightFieldGeometry.lean:76](EffectiveMackeyGleason/TightFieldGeometry.lean#L76)
- `EMG.TightField.bloch_steps` [TightFieldGeometry.lean:93](EffectiveMackeyGleason/TightFieldGeometry.lean#L93)

**TightFieldSpectral (5)**

- `EMG.TightField.shear` [TightFieldSpectral.lean:12](EffectiveMackeyGleason/TightFieldSpectral.lean#L12)
- `EMG.TightField.normalized_line` [TightFieldSpectral.lean:26](EffectiveMackeyGleason/TightFieldSpectral.lean#L26)
- `EMG.TightField.spectral_lines` [TightFieldSpectral.lean:53](EffectiveMackeyGleason/TightFieldSpectral.lean#L53)
- `EMG.TightField.real_step` [TightFieldSpectral.lean:103](EffectiveMackeyGleason/TightFieldSpectral.lean#L103)
- `EMG.TightField.rank_steps` [TightFieldSpectral.lean:118](EffectiveMackeyGleason/TightFieldSpectral.lean#L118)

**TightFieldSteps (6)**

- `EMG.TightField.rank_bound` [TightFieldSteps.lean:15](EffectiveMackeyGleason/TightFieldSteps.lean#L15)
- `EMG.TightField.bloch_bound` [TightFieldSteps.lean:30](EffectiveMackeyGleason/TightFieldSteps.lean#L30)
- `EMG.TightField.PairSplit.bound` [TightFieldSteps.lean:48](EffectiveMackeyGleason/TightFieldSteps.lean#L48)
- `EMG.TightField.RankSplit.bound` [TightFieldSteps.lean:59](EffectiveMackeyGleason/TightFieldSteps.lean#L59)
- `EMG.TightField.Symmetry.bound` [TightFieldSteps.lean:75](EffectiveMackeyGleason/TightFieldSteps.lean#L75)
- `EMG.TightField.reflected_bound` [TightFieldSteps.lean:95](EffectiveMackeyGleason/TightFieldSteps.lean#L95)

**Tower (23)**

- `EMG.Tower.tensor_mul` [Tower.lean:22](EffectiveMackeyGleason/Tower.lean#L22)
- `EMG.Tower.tensor_star` [Tower.lean:27](EffectiveMackeyGleason/Tower.lean#L27)
- `EMG.Tower.tensor_one` [Tower.lean:36](EffectiveMackeyGleason/Tower.lean#L36)
- `EMG.Tower.faithful` [Tower.lean:46](EffectiveMackeyGleason/Tower.lean#L46)
- `EMG.Tower.nested` [Tower.lean:52](EffectiveMackeyGleason/Tower.lean#L52)
- `EMG.Tower.real_map` [Tower.lean:74](EffectiveMackeyGleason/Tower.lean#L74)
- `EMG.Tower.projection_norm` [Tower.lean:93](EffectiveMackeyGleason/Tower.lean#L93)
- `EMG.Tower.atom_sum` [Tower.lean:101](EffectiveMackeyGleason/Tower.lean#L101)
- `EMG.Tower.atom_subset` [Tower.lean:107](EffectiveMackeyGleason/Tower.lean#L107)
- `EMG.Tower.atom_proj` [Tower.lean:112](EffectiveMackeyGleason/Tower.lean#L112)
- `EMG.Tower.diagonalize` [Tower.lean:128](EffectiveMackeyGleason/Tower.lean#L128)
- `EMG.Tower.points_space` [Tower.lean:184](EffectiveMackeyGleason/Tower.lean#L184)
- `EMG.Tower.spectral` [Tower.lean:187](EffectiveMackeyGleason/Tower.lean#L187)
- `EMG.Tower.dense` [Tower.lean:211](EffectiveMackeyGleason/Tower.lean#L211)
- `EMG.Tower.fit_cofinal` [Tower.lean:234](EffectiveMackeyGleason/Tower.lean#L234)
- `EMG.Tower.fit` [Tower.lean:264](EffectiveMackeyGleason/Tower.lean#L264)
- `EMG.Tower.units_sum` [Tower.lean:277](EffectiveMackeyGleason/Tower.lean#L277)
- `EMG.Tower.units_trace` [Tower.lean:287](EffectiveMackeyGleason/Tower.lean#L287)
- `EMG.Tower.hermitian_trace` [Tower.lean:300](EffectiveMackeyGleason/Tower.lean#L300)
- `EMG.Tower.dyadic` [Tower.lean:322](EffectiveMackeyGleason/Tower.lean#L322)
- `EMG.Tower.third_distance` [Tower.lean:335](EffectiveMackeyGleason/Tower.lean#L335)
- `EMG.Tower.step_injective` [Tower.lean:354](EffectiveMackeyGleason/Tower.lean#L354)
- `EMG.Tower.step_trace` [Tower.lean:357](EffectiveMackeyGleason/Tower.lean#L357)

**TracialCut (10)**

- `EMG.TracialCut.cycle` [TracialCut.lean:19](EffectiveMackeyGleason/TracialCut.lean#L19)
- `EMG.TracialCut.symmetric` [TracialCut.lean:22](EffectiveMackeyGleason/TracialCut.lean#L22)
- `EMG.TracialCut.block` [TracialCut.lean:25](EffectiveMackeyGleason/TracialCut.lean#L25)
- `EMG.TracialCut.complement` [TracialCut.lean:35](EffectiveMackeyGleason/TracialCut.lean#L35)
- `EMG.TracialCut.energy_nonneg` [TracialCut.lean:38](EffectiveMackeyGleason/TracialCut.lean#L38)
- `EMG.TracialCut.symmetry` [TracialCut.lean:41](EffectiveMackeyGleason/TracialCut.lean#L41)
- `EMG.TracialCut.unit_score` [TracialCut.lean:44](EffectiveMackeyGleason/TracialCut.lean#L44)
- `EMG.TracialCut.projection_score` [TracialCut.lean:55](EffectiveMackeyGleason/TracialCut.lean#L55)
- `EMG.TracialCut.inclusion` [TracialCut.lean:69](EffectiveMackeyGleason/TracialCut.lean#L69)
- `EMG.TracialCut.cover_bound` [TracialCut.lean:76](EffectiveMackeyGleason/TracialCut.lean#L76)

**Transfer (3)**

- `EMG.Operator.zero_left` [Transfer.lean:10](EffectiveMackeyGleason/Transfer.lean#L10)
- `EMG.Operator.quotient_bound` [Transfer.lean:44](EffectiveMackeyGleason/Transfer.lean#L44)
- `EMG.Operator.pair_continuity` [Transfer.lean:58](EffectiveMackeyGleason/Transfer.lean#L58)

**Tree (4)**

- `EMG.Ledger.node_decay` [Tree.lean:33](EffectiveMackeyGleason/Tree.lean#L33)
- `EMG.Ledger.evaluate` [Tree.lean:81](EffectiveMackeyGleason/Tree.lean#L81)
- `EMG.Ledger.evaluate_fixed` [Tree.lean:116](EffectiveMackeyGleason/Tree.lean#L116)
- `EMG.Ledger.finite_tree` [Tree.lean:139](EffectiveMackeyGleason/Tree.lean#L139)

**TrialCenter (5)**

- `EMG.Cascade.weight_pos` [TrialCenter.lean:33](EffectiveMackeyGleason/TrialCenter.lean#L33)
- `EMG.Cascade.start` [TrialCenter.lean:36](EffectiveMackeyGleason/TrialCenter.lean#L36)
- `EMG.Cascade.finish` [TrialCenter.lean:45](EffectiveMackeyGleason/TrialCenter.lean#L45)
- `EMG.Cascade.expected` [TrialCenter.lean:54](EffectiveMackeyGleason/TrialCenter.lean#L54)
- `EMG.Cascade.select` [TrialCenter.lean:75](EffectiveMackeyGleason/TrialCenter.lean#L75)

**UniformMatrix (3)**

- `EMG.MatrixTransport.complex_uniform` [UniformMatrix.lean:12](EffectiveMackeyGleason/UniformMatrix.lean#L12)
- `EMG.MatrixTransport.real_uniform` [UniformMatrix.lean:16](EffectiveMackeyGleason/UniformMatrix.lean#L16)
- `EMG.MatrixTransport.uniform_constant` [UniformMatrix.lean:20](EffectiveMackeyGleason/UniformMatrix.lean#L20)

**UniformTrials (4)**

- `EMG.Cascade.path` [UniformTrials.lean:66](EffectiveMackeyGleason/UniformTrials.lean#L66)
- `EMG.Cascade.flexible` [UniformTrials.lean:94](EffectiveMackeyGleason/UniformTrials.lean#L94)
- `EMG.Cascade.recursion` [UniformTrials.lean:104](EffectiveMackeyGleason/UniformTrials.lean#L104)
- `EMG.Cascade.absorption` [UniformTrials.lean:122](EffectiveMackeyGleason/UniformTrials.lean#L122)

**UnitaryTransport (6)**

- `EMG.UnitaryTransport.changeBasis_apply` [UnitaryTransport.lean:16](EffectiveMackeyGleason/UnitaryTransport.lean#L16)
- `EMG.UnitaryTransport.orthogonal_pair` [UnitaryTransport.lean:21](EffectiveMackeyGleason/UnitaryTransport.lean#L21)
- `EMG.UnitaryTransport.decompose` [UnitaryTransport.lean:34](EffectiveMackeyGleason/UnitaryTransport.lean#L34)
- `EMG.UnitaryTransport.residual_length` [UnitaryTransport.lean:54](EffectiveMackeyGleason/UnitaryTransport.lean#L54)
- `EMG.UnitaryTransport.exact_pair` [UnitaryTransport.lean:64](EffectiveMackeyGleason/UnitaryTransport.lean#L64)
- `EMG.UnitaryTransport.transport` [UnitaryTransport.lean:75](EffectiveMackeyGleason/UnitaryTransport.lean#L75)

</details>

## AI assistance disclosure

AI tools assisted in developing the formal proofs, organizing the interfaces, and preparing the audit and documentation. Kernel checking verifies the stated implications; it does not establish that the hypotheses hold in every intended application.

## Citation and license

See [citation metadata](CITATION.cff) and the [Apache 2.0 license](LICENSE).
