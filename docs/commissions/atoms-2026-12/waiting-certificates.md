# Proofs that still need a Lean certificate

Written on 23 December 2026, when this work moved to a cloud session. It covers the families whose certificates were not given to a cloud ticket. Certify them as sections 5 and 6 of [cloud.md](cloud.md) say. An atom is done when it has a `lean:` entry, so check that first. Some of the proofs under "Begun, not finished" are also in a cloud ticket: look for a claim on GitHub before you start one.

## Not started

| Job | Folder in `lean/Arche/Lessons/` | Atoms |
|---|---|---|
| T70c | LieAlgebras | `ring.lie.sl2-reducible.proof`, `ring.lie.clebsch-gordan.proof`, `x.ring.lie.weights.solution` |
| T71d | LinearOde | `ana.ode.stability.proof`, `ana.ode.linearise.proof`, `ana.ode.logarithm.proof` |
| T72c | HilbertSpaces | `ana.hilbert.integral-operators.proof`, `ana.hilbert.spectrum.proof`, `ana.hilbert.von-neumann.proof` |
| T75d | Simplicial | `top.simplicial.false-homology.witness` |
| T83c | Conformal | `ana.conformal.weierstrass.proof`, `ana.conformal.jensen.proof`, `ana.conformal.runge.proof` |
| U20a | Degrees | `logic.degrees.oracle.proof`, `logic.degrees.jump.proof`, `logic.degrees.incomparable.proof`, `logic.degrees.false-linear.witness`, `x.logic.degrees.chains.solution` |
| U20b | Degrees | `logic.degrees.hierarchy.proof`, `logic.degrees.friedberg-muchnik.proof`, `logic.degrees.trees.proof`, `logic.degrees.randomness.proof`, `x.logic.degrees.total.solution` |
| U21a | Nonstandard | `logic.nonstandard.hyperreals.proof`, `logic.nonstandard.internal.proof`, `logic.nonstandard.calculus.proof`, `logic.nonstandard.mean.proof`, `logic.nonstandard.false-transfer.witness`, `x.logic.nonstandard.intermediate.solution` |
| U21b | Nonstandard | `ana.contract.peano.proof-by-infinitesimal-steps`, `logic.nonstandard.loeb.proof`, `x.logic.nonstandard.ramsey.solution` |
| U23a | Processes | `prob.processes.increments.proof-by-memory`, `prob.processes.increments.proof-by-uniform-points`, `prob.processes.thinning.proof`, `prob.processes.false-inspection.witness`, `x.prob.processes.collector.solution`, `prob.processes.renewal.proof`, `prob.processes.critical-branching.proof` |
| U23b | Processes | `prob.processes.markov.proof`, `prob.processes.queue.proof`, `prob.processes.girsanov.proof`, `x.prob.processes.ruin.solution`, `prob.processes.ito.proof`, `prob.processes.ito-formula.proof` |
| U24a | Quantum | `ana.quantum.uncertainty.proof`, `ana.quantum.bell.proof`, `ana.quantum.tsirelson.proof`, `ana.quantum.no-cloning.proof`, `ana.quantum.schmidt.proof`, `ana.quantum.teleportation.proof`, `ana.quantum.false-marginal.witness` |
| U24b | Quantum | `ana.quantum.kochen-specker.proof`, `ana.quantum.kraus.proof`, `ana.quantum.peres.proof`, `ana.quantum.deutsch-jozsa.proof`, `ana.quantum.grover.proof`, `x.ana.quantum.ghz.solution`, `x.ana.quantum.dense.solution` |
| W02a | Distributions | `ana.distributions.rules.proof`, `ana.distributions.limits.proof`, `ana.distributions.point.proof`, `ana.distributions.constant.proof`, `ana.distributions.principal-value.proof`, `ana.distributions.false-product.witness`, `ana.distributions.false-pointwise.witness`, `x.ana.distributions.division.solution` |
| W02b | Distributions | `ana.distributions.smoothing.proof`, `ana.distributions.constant.proof-by-smoothing`, `ana.distributions.fundamental.proof`, `ana.distributions.weyl.proof`, `x.ana.distributions.spring.solution` |
| W04a | Mechanics | `geo.mechanics.hamilton.proof`, `geo.mechanics.symplectic-determinant.proof`, `geo.mechanics.symplectic-determinant.proof-by-eigenvalues`, `geo.mechanics.eigenvalues.proof`, `geo.mechanics.squeezing.proof`, `geo.mechanics.flow-derivative.proof`, `geo.mechanics.flow.proof` |
| W04b | Mechanics | `geo.mechanics.poisson.proof`, `geo.mechanics.velocity-circle.proof`, `geo.mechanics.oscillators.proof`, `geo.mechanics.virial.proof`, `geo.mechanics.rigid.proof`, `geo.mechanics.false-volume.witness`, `x.geo.mechanics.angular-momentum.solution`, `x.geo.mechanics.separatrix.solution` |
| W05a | Brownian | `prob.brownian.gaussian.proof`, `prob.brownian.construction.proof`, `prob.brownian.scaling.proof`, `prob.brownian.rough.proof`, `prob.brownian.quadratic.proof`, `prob.brownian.false-root.witness`, `x.prob.brownian.area.solution` |
| W05b | Brownian | `prob.brownian.markov.proof`, `prob.brownian.reflection.proof`, `prob.brownian.zeros.proof`, `prob.brownian.arcsine.proof`, `prob.brownian.stopping.proof`, `prob.brownian.exit.proof`, `x.prob.brownian.hitting.solution` |
| W05c | Brownian | `prob.brownian.dirichlet.proof`, `prob.brownian.recurrence.proof` |
| W06a | Percolation | `prob.percolation.critical.proof`, `prob.percolation.harris.proof`, `prob.percolation.contours.proof`, `prob.percolation.bounds.proof`, `prob.percolation.tree.proof`, `prob.percolation.russo.proof`, `prob.percolation.false-many.witness` |
| W06b | Percolation | `prob.percolation.uniqueness.proof`, `prob.percolation.crossing.proof`, `prob.percolation.no-infinite.proof`, `x.prob.percolation.ladder.solution`, `x.prob.percolation.bridge.solution` |
| W07a | RandomGraphs | `prob.graphs.threshold.proof`, `prob.graphs.subgraphs.proof`, `prob.graphs.isolated.proof`, `prob.graphs.connected.proof`, `prob.graphs.chromatic.proof`, `prob.graphs.ramsey.proof` |
| W07b | RandomGraphs | `prob.graphs.giant.proof`, `prob.graphs.clique.proof`, `prob.graphs.false-expectation.witness`, `x.prob.graphs.diameter.solution`, `x.prob.graphs.cycles.solution` |
| W08a | Surfaces | `top.surfaces.moves.proof`, `top.surfaces.normal-form.proof`, `top.surfaces.few-vertices.proof`, `top.surfaces.symmetries.proof`, `x.top.surfaces.recognise.solution`, `x.top.surfaces.klein-map.solution` |
| W08b | Surfaces | `top.surfaces.words.proof`, `top.surfaces.van-kampen.proof`, `top.surfaces.classification.proof`, `top.surfaces.coverings.proof`, `top.surfaces.false-characteristic.witness` |
| W09a | Morse | `top.morse.sard.proof`, `top.morse.generic.proof`, `top.morse.lemma.proof`, `top.morse.forman.proof`, `top.morse.building.proof`, `top.morse.inequalities.proof` |
| W09b | Morse | `top.morse.heights.proof`, `top.morse.surfaces.proof`, `top.morse.false-collapsible.witness`, `x.top.morse.one-vertex.solution`, `x.top.morse.torus.solution` |
| W10a | Cohomology | `top.cohomology.universal.proof`, `top.cohomology.carriers.proof`, `top.cohomology.subdivision.proof`, `top.cohomology.cup.proof`, `top.cohomology.torus.proof`, `top.cohomology.false-square.witness`, `x.top.cohomology.sphere-torus.solution` |
| W10b | Cohomology | `top.cohomology.duality.proof`, `top.cohomology.alexander.proof`, `top.cohomology.circle.proof`, `x.top.cohomology.even.solution` |
| W11a | Fibrations | `top.fibrations.bundles.proof`, `top.fibrations.sequence.proof`, `top.fibrations.coverings.proof`, `top.fibrations.hopf.proof`, `top.fibrations.linked.proof`, `top.fibrations.false-section.witness` |
| W11b | Fibrations | `top.fibrations.low-spheres.proof`, `top.fibrations.pi-n.proof`, `top.fibrations.pi-three.proof`, `top.fibrations.rotation-groups.proof`, `x.top.fibrations.combing.solution`, `x.top.fibrations.complex.solution` |
| W12a | Dimension | `ring.dimension.height.proof`, `ring.dimension.polynomials.proof`, `ring.dimension.going-down.proof`, `ring.dimension.transcendence.proof`, `ring.dimension.regular.proof` |
| W12b | Dimension | `ring.dimension.hilbert.proof`, `ring.dimension.false-finite.witness`, `x.ring.dimension.cubic.solution`, `x.ring.dimension.plane-curve.solution` |
| W13a | Valuations | `ring.valuations.valuation-ring.proof`, `ring.valuations.discrete.proof`, `ring.valuations.dedekind.proof`, `ring.valuations.two-generators.proof`, `ring.valuations.chevalley.proof`, `ring.valuations.gauss-extension.proof`, `ring.valuations.false-discrete.witness` |
| W13b | Valuations | `ring.valuations.extension.proof`, `ring.valuations.galois.proof`, `ring.valuations.steinitz.proof`, `x.ring.valuations.lcm.solution`, `x.ring.valuations.circle.solution` |
| W14a | SimpleAlgebras | `ring.simple-algebras.centraliser.proof`, `ring.simple-algebras.brauer.proof`, `ring.simple-algebras.splitting.proof`, `ring.simple-algebras.norm.proof`, `ring.simple-algebras.conic.proof`, `ring.simple-algebras.false-division.witness` |
| W14b | SimpleAlgebras | `ring.simple-algebras.crossed.proof`, `ring.simple-algebras.cyclic.proof`, `ring.simple-algebras.exponent.proof`, `x.ring.simple-algebras.dimension-four.solution`, `x.ring.simple-algebras.bilinear.solution` |
| W15a | Quivers | `ring.quivers.krull-schmidt.proof`, `ring.quivers.interval.proof`, `ring.quivers.barcode.proof`, `ring.quivers.stability.proof`, `ring.quivers.four-lines.proof`, `ring.quivers.false-commuting.witness` |
| W15b | Quivers | `ring.quivers.tits-form.proof`, `ring.quivers.dynkin.proof`, `ring.quivers.gabriel.proof`, `x.ring.quivers.three-subspaces.solution`, `x.ring.quivers.circle.solution` |
| W16a | QuadraticForms | `nt.quadratic.formulas.proof`, `nt.quadratic.product.proof`, `nt.quadratic.representing.proof`, `nt.quadratic.ternary.proof`, `nt.quadratic.invariant.proof`, `nt.quadratic.local.proof` |
| W16b | QuadraticForms | `nt.quadratic.hasse-minkowski.proof`, `nt.quadratic.three-squares.proof`, `nt.quadratic.triangular.proof`, `nt.quadratic.false-integers.witness`, `x.nt.quadratic.conics.solution`, `x.nt.quadratic.four-variables.solution` |
| W17a | FiniteEquations | `nt.finite-equations.gauss-sums.proof`, `nt.finite-equations.jacobi-sums.proof`, `nt.finite-equations.diagonal.proof`, `nt.finite-equations.hasse-davenport.proof`, `nt.finite-equations.zeta.proof`, `nt.finite-equations.cubic.proof` |
| W17b | FiniteEquations | `nt.finite-equations.stepanov.proof`, `nt.finite-equations.kloosterman.proof`, `nt.finite-equations.false-count.witness`, `x.nt.finite-equations.two-powers.solution`, `x.nt.finite-equations.consecutive-cubes.solution` |
| W18a | PadicAnalysis | `nt.padic-analysis.sums.proof`, `nt.padic-analysis.logarithm.proof`, `nt.padic-analysis.strassmann.proof`, `nt.padic-analysis.mahler.proof`, `nt.padic-analysis.mahler.proof-by-differences`, `nt.padic-analysis.newton-polygon.proof`, `nt.padic-analysis.false-derivative.witness` |
| W18b | PadicAnalysis | `nt.padic-analysis.extension.proof`, `nt.padic-analysis.skolem.proof`, `nt.padic-analysis.von-staudt.proof`, `nt.padic-analysis.gamma.proof`, `nt.padic-analysis.not-complete.proof`, `x.nt.padic-analysis.factorials.solution`, `x.nt.padic-analysis.powers.solution` |
| W20a | RealClosed | `logic.real.orders.proof`, `logic.real.odd-degree.proof`, `logic.real.adjoin-i.proof`, `logic.real.adjoin-i.proof-by-symmetric-functions`, `logic.real.closed.proof`, `logic.real.sturm.proof`, `logic.real.closure.proof` |
| W20b | RealClosed | `logic.real.elimination.proof`, `logic.real.elimination.proof-by-closures`, `logic.real.transfer.proof`, `logic.real.seventeen.proof`, `logic.real.positivstellensatz.proof`, `logic.real.false-archimedean.witness` |
| W20c | RealClosed | `logic.real.semialgebraic.proof`, `logic.real.growth.proof`, `logic.real.false-integers.witness`, `x.logic.real.positive-root.solution`, `x.logic.real.motzkin.solution`, `x.logic.real.orders-of-functions.solution` |
| W21b | Games | `logic.games.analytic-size.proof`, `logic.games.measurable.proof`, `logic.games.banach-mazur.proof`, `logic.games.kuratowski-ulam.proof`, `logic.games.false-projection.witness`, `x.logic.games.uncountable.solution`, `x.logic.games.rationals.solution` |
| W23a | Polytopes | `geo.polytopes.two-descriptions.proof`, `geo.polytopes.faces.proof`, `geo.polytopes.euler.proof`, `geo.polytopes.euler.proof-by-additivity`, `geo.polytopes.dehn-sommerville.proof`, `geo.polytopes.balinski.proof` |
| W23b | Polytopes | `geo.polytopes.cyclic.proof`, `geo.polytopes.kalai.proof`, `geo.polytopes.dehn.proof`, `geo.polytopes.false-graph.witness`, `x.geo.polytopes.football.solution`, `x.geo.polytopes.cube-faces.solution` |

## Begun, not finished

The branch `claude/unfinished-certificates` has the files of these attempts as they were left. Some contain only the first steps, and none is a certificate. A second attempt may start from them. TauCeti has material on the trefoil, SU(2) and Specht modules: use `tools/lean_search.py`.

| Job | Folder | Atoms |
|---|---|---|
| T30b | CompactSpaces | `top.compact.tychonoff-choice.proof` |
| T32a | Coverings | `x.top.coverings.figure-eight.solution` |
| T45a | Trees | `grp.trees.eg-sl2z` |
| T46b | Geometric | `grp.geometric.word-problem.proof` |
| T66b | TableauxAndPaths | `comb.tableaux.hook.proof-by-a-recursion`, `comb.tableaux.hook.proof-by-a-random-walk`, `comb.tableaux.paths.proof`, `comb.tableaux.schur.proof`, `comb.tableaux.jacobi-trudi.proof` |
| T79a | Surfaces | `geo.surfaces.curvature.proof`, `geo.surfaces.egregium.proof`, `geo.surfaces.false-isometric.witness`, `geo.surfaces.geodesics.proof`, `x.geo.surfaces.flight.solution` |
| T79b | Surfaces | `geo.surfaces.girard.proof`, `geo.surfaces.polyhedra.proof`, `geo.surfaces.gauss-bonnet.proof`, `geo.surfaces.minimal.proof` |
| T80b | Hyperbolic | `geo.hyperbolic.area.proof`, `geo.hyperbolic.angles.proof`, `x.geo.hyperbolic.thin.solution` |
| T82c | LebesgueMeasure | `ana.lebesgue.monotone.proof`, `ana.lebesgue.absolutely-continuous.proof`, `ana.lebesgue.brunn-minkowski.proof`, `ana.lebesgue.isoperimetric.proof` |
| T84a | Elliptic | `ana.elliptic.liouville.proof`, `ana.elliptic.equation.proof`, `ana.elliptic.field.proof`, `ana.elliptic.false-prescribed.witness` |
| T84b | Elliptic | `ana.elliptic.addition.proof-by-a-line`, `ana.elliptic.addition.proof-by-poles`, `ana.elliptic.curve.proof`, `ana.elliptic.sigma.proof` |
| T85a | EllipticCurves | `nt.elliptic.group.proof`, `nt.elliptic.reduction.proof`, `nt.elliptic.torsion.proof`, `nt.elliptic.singular.proof` |
| T85b | EllipticCurves | `nt.elliptic.descent.proof`, `nt.elliptic.height.proof`, `nt.elliptic.mordell.proof` |
| T85c | EllipticCurves | `x.nt.elliptic.four-points.solution` |
| T86b | ModularForms | `nt.modforms.j.proof`, `nt.modforms.valence.proof`, `nt.modforms.hecke.proof` |
| T86c | ModularForms | `nt.modforms.theta-lattices.proof`, `nt.modforms.e8.proof`, `nt.modforms.four-squares.proof` |
| T87a | AnalyticPrimes | `nt.analytic.newman.proof` |
| T87b | AnalyticPrimes | `nt.analytic.theta-integral.proof`, `nt.analytic.prime-number-theorem.proof`, `nt.analytic.false-density.witness`, `x.nt.analytic.first-digits.solution` |
| T87c | AnalyticPrimes | `nt.analytic.l-one.proof-by-all-characters`, `nt.analytic.l-one.proof-by-counting-divisors`, `nt.analytic.dirichlet.proof`, `x.nt.analytic.lonely-primes.solution` |
| T88b | Additive | `nt.additive.increment.proof`, `nt.additive.roth.proof`, `nt.additive.brun.proof` |
| T91b | Haar | `top.haar.circle.proof`, `top.haar.su-two.proof`, `x.top.haar.clebsch-gordan.solution` |
| T92b | Pde | `ana.pde.perron.proof`, `ana.pde.weyl-lemma.proof`, `ana.pde.heat-kernel.proof` |
| T92c | Pde | `ana.pde.eigenvalues.proof` |
| T93c | Approximation | `ana.approx.power-iteration.proof` |
| T94a | Complexity | `logic.complexity.np-facts.proof`, `logic.complexity.hierarchy.proof`, `logic.complexity.cook-levin.proof`, `logic.complexity.three-sat.proof`, `logic.complexity.graphs.proof`, `logic.complexity.subset-sum.proof`, `logic.complexity.false-search.witness`, `x.logic.complexity.two-sat.solution` |
| T94b | Complexity | `logic.complexity.savitch.proof`, `logic.complexity.immerman.proof`, `logic.complexity.strassen.proof`, `logic.complexity.polynomials.proof`, `logic.complexity.miller-rabin.proof`, `logic.complexity.oracles.proof` |
| T96a | Knots | `top.knots.trefoil.proof`, `top.knots.linking.proof`, `top.knots.false-linking.witness`, `top.knots.unknotting.proof` |
| T96b | Knots | `top.knots.bracket.proof`, `top.knots.jones.proof`, `top.knots.two-trefoils.proof`, `top.knots.trefoil.proof-by-polynomial`, `top.knots.alternating.proof`, `x.top.knots.hopf.solution` |
| T97a | Symmetric | `grp.symmetric.classification.proof`, `grp.symmetric.branching.proof`, `grp.symmetric.jucys-murphy.proof` |
| T97b | Symmetric | `grp.symmetric.frobenius.proof`, `grp.symmetric.murnaghan-nakayama.proof`, `x.grp.symmetric.long-cycle.solution`, `x.grp.symmetric.s-four.solution` |
| U02b | Tauberian | `ana.tauberian.dirichlet-series.proof` |
| U03b | Asymptotics | `ana.asymptotics.stationary-phase.proof`, `ana.asymptotics.airy.proof`, `x.ana.asymptotics.bessel.solution` |
| U04a | Orthogonal | `ana.orthogonal.recurrence.proof` |
| U04b | Orthogonal | `ana.orthogonal.favard.proof`, `ana.orthogonal.hamburger.proof` |
| U05a | SeveralComplex | `ana.several-complex.cauchy.proof`, `ana.several-complex.cartan.proof`, `x.ana.several-complex.convergence.solution` |
| U05b | SeveralComplex | `ana.several-complex.dbar.proof`, `ana.several-complex.hartogs.proof`, `ana.several-complex.preparation.proof`, `ana.several-complex.false-domain.witness` |
| U15a | Equidistribution | `nt.equidistribution.polynomials.proof-by-differences`, `nt.equidistribution.koksma.proof`, `nt.equidistribution.three-gaps.proof`, `nt.equidistribution.false-logarithm.witness`, `x.nt.equidistribution.root.solution`, `nt.equidistribution.roth.proof` |
| U15b | Equidistribution | `nt.equidistribution.erdos-turan.proof`, `x.nt.equidistribution.golden.solution`, `nt.equidistribution.champernowne.proof`, `nt.equidistribution.polynomials.proof-by-a-skew-map` |
| U16a | Probabilistic | `comb.probabilistic.local-lemma.proof`, `comb.probabilistic.resampling.proof`, `comb.probabilistic.alteration.proof`, `comb.probabilistic.subset-sums.proof`, `comb.probabilistic.derandomise.proof`, `comb.probabilistic.false-pairwise-lemma.witness` |
| U16b | Probabilistic | `comb.probabilistic.random-choice.proof`, `comb.probabilistic.janson.proof`, `comb.probabilistic.crossing.proof`, `comb.probabilistic.incidences.proof`, `comb.probabilistic.beck-fiala.proof`, `x.comb.probabilistic.progressions.solution`, `x.comb.probabilistic.cycles.solution` |
| U18a | Species | `comb.species.operations.proof`, `comb.species.connected.proof`, `comb.species.virtual.proof`, `comb.species.molecular.proof`, `comb.species.false-equal-counts.witness`, `x.comb.species.ordered-partitions.solution` |
| U18b | Species | `comb.species.plethysm.proof`, `comb.species.dissymmetry.proof`, `x.comb.species.alkanes.solution` |
| W03b | Variations | `ana.variations.brachistochrone.proof`, `ana.variations.chain.proof`, `ana.variations.jacobi.proof`, `ana.variations.direct.proof` |
| W19b | Lambda | `logic.lambda.system-t.proof` |
| W24a | Designs | `comb.designs.steiner.proof` |
| W24b | Designs | `x.comb.designs.sum-zero.solution` |
| W25b | Packing | `geo.packing.positive-polynomials.proof`, `geo.packing.delsarte.proof` |
| W27a | Ergodic | `ana.ergodic.digits.proof` |
| W28a | Invariants | `ring.invariants.molien.proof`, `ring.invariants.chevalley.proof` |
| W28b | Invariants | `ring.invariants.klein.proof` |

## Copied lemmas to merge

In these folders the same auxiliary lemmas are proved word for word in several files. `python3 tools/lean_repeats.py <files>` lists them. Move each into one place (see "Share lemmas, do not copy them" in [lean-libraries.md](../../agents/lean-libraries.md)), without changing a theorem that an atom cites:

- Characters and Matroids
- CodesAndInformation and MarkovChains
- Geometric and Reflections
- GroebnerBases and NoncommutativeRings
