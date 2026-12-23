# Fifth selection

Selected by Opus 5.6 on 23 December 2026, after the first 125 families were written. It fills gaps that the earlier selections named and left open, and a few fields in which the library holds nothing. The families are numbered V01 to V24. The rules are those of the [README](README.md). Corrections found by GPT-6.3 Astra stand under each family and replace the text above them.

# V01 | Second proofs in linear algebra | lin-second-proofs | lin.second
Needs: T04–T12.
- **transpose** A matrix is similar to its transpose, *proof* by symmetric bilinear forms on cyclic spaces. **perron-metric** Perron's theorem by Hilbert's projective metric. **cartan-dieudonne** Every isometry of a nondegenerate quadratic space of dimension $n$ (characteristic not 2) is a product of at most $n$ reflections. **witt** Witt's extension theorem. **birkhoff-hall** Doubly stochastic matrices from Hall's theorem. **minimax-play** The minimax theorem by repeated play with regret bounds. **commuting** Commuting families have common triangular forms. **false-minimal** Same minimal and characteristic polynomial, not similar.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *transpose* (already held): mod.pid.rational-form(d) already proves similarity by Smith form. Instead: Attach the cyclic bilinear-form proof to that statement.
- *perron-metric* (already held): lin.positive.perron and lin.positive.perron-dominant. Instead: Add the metric proof for strictly positive matrices, proving contraction and completeness.
- *cartan-dieudonne* (already held): lin.forms.reflections-generate gives $2n$, grp.reflections.at-most-n gives $n$ over Euclidean space. Instead: Prove the sharp general bound, including isotropic spaces.
- *witt* (already held): lin.forms.extension covers nondegenerate subspaces. Instead: Extend isometries of arbitrary subspaces of a nondegenerate ambient space, characteristic different from 2.
- *birkhoff-hall* (already held): geo.convex.birkhoff already has the alternating-cycle proof. Instead: Add Hall's proof to the held statement.
- *minimax-play* (already held): geo.convex.minimax already has duality and separation proofs. Instead: Add the regret proof to the held statement.
- *commuting* (to be made precise): A real quarter-turn has no real eigenvector. Instead: Require finite dimension and every characteristic polynomial split over the ground field.
- *commuting* (already held): lin.operator.simultaneous and lin.operator.simultaneous.comparison cover diagonalisation and the common-eigenvector step. Instead: Prove the invariant-flag conclusion by passing to quotients.
- *false-minimal* (worth adding): A particularly small witness separates the two invariants. Instead: Compare nilpotent Jordan types $(2,2)$ and $(2,1,1)$.

# V02 | Tilings and dominoes | comb-tilings | comb.tilings
- **mutilated** Colouring arguments. **kasteleyn** The number of domino tilings of an $m\times n$ rectangle by a Pfaffian or a determinant, with the product formula. **aztec** The Aztec diamond has $2^{n(n+1)/2}$ tilings, *proof* by shuffling or condensation. **condensation** Dodgson's identity. **height** Height functions and connection by flips for simply connected regions. **conway-lagarias** A boundary-word obstruction for T-tetrominoes or triangular trominoes. **rectangle** A rectangle tiled by rectangles each with one integer side has an integer side, *three proofs*. **dehn** A rectangle is tiled by finitely many squares only if its ratio is rational. **false-colour**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *mutilated* (already held): comb.games.dominoes already proves the mutilated chessboard and Gomory's converse. Instead: Cite it or extend to even-area rectangles with both dimensions at least two.
- *false-colour* (already held): comb.games.false-colours and comb.games.false-colours.witness. Instead: Cite the isolated-square witness.
- *kasteleyn* (to be made precise): The usual half-range product needs parity conventions. Instead: Give zero for odd area and the full double product of $4\cos^2+4\cos^2$ to the power $1/4$ otherwise.
- *kasteleyn* (hard to certify): The signed matching expansion, sign coherence and spectral product require substantial separate Lean developments. Instead: Split these three certificates.
- *condensation* (to be made precise): Dodgson's identity is unconditional, its division algorithm is not. Instead: State the polynomial identity first and require nonzero divisors for numerical condensation.
- *height* (to be made precise): Simple connectivity alone does not ensure tileability. Instead: Prove height correspondence and flip connectivity for tileable simply connected finite grid regions, fixing the boundary height.
- *conway-lagarias* (to be made precise): A boundary word depends on the allowed orientations and region topology. Instead: Specify tiles, rotations, reflections, simply connected regions and the actual group obstruction.
- *rectangle* (to be made precise): Finiteness and common coordinate directions are unstated. Instead: Require a finite axis-parallel rectangular dissection.
- *rectangle* (same argument): Integrating a periodic exponential and evaluating the same corner potential telescope identically. Instead: Use one analytic proof, a finite colouring or graph proof, and an additive-function proof.
- *dehn* (worth adding): A direct invariant avoids the electrical-network machinery. Instead: For irrational ratio choose a rational-linear functional taking opposite signs on the sides and sum its products over the squares.

# V03 | Catalan objects and lattice paths | comb-paths | comb.paths
- **objects** Triangulations, binary trees, Dyck paths, noncrossing partitions, with bijections. **reflection** André's reflection. **cycle-lemma** Dvoretzky–Motzkin, second count. **narayana** **lindstrom** Lindström–Gessel–Viennot. **hankel** Hankel determinants of Catalan numbers are 1. **macmahon** Plane partitions in a box. **lagrange** Lagrange inversion, *two proofs* (residues; trees). **false-ballot**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *objects* (already held): comb.count.catalan already counts balanced brackets. Instead: Cite the Dyck count and add explicit bijections with consistent size conventions.
- *reflection* (already held): comb.count.catalan.proof-by-reflection. Instead: Give the general endpoint/barrier formula instead.
- *cycle-lemma* (already held): comb.count.cycle-lemma, comb.count.ballot and comb.count.catalan.proof-by-rotation. Instead: Generalise to integer increments at most one with positive total, counting marked starting positions.
- *lindstrom* (already held): comb.tableaux.paths and comb.tableaux.paths.proof already give weighted directed-acyclic LGV. Instead: Cite them.
- *lagrange* (already held): comb.partitions.lagrange and comb.partitions.lagrange.proof-by-residues. Instead: Cite the statement and residue proof.
- *lagrange* (same argument): Encoding trees by preorder degrees and applying the cycle lemma reproduces comb.partitions.lagrange.proof-by-rotations. Instead: Use a genuinely different labelled-tree double count or omit the second new proof.
- *hankel* (to be made precise): Arbitrary shifts of the Catalan sequence do not give determinant one. Instead: Specify $(C_{i+j})$ and $(C_{i+j+1})$ for indices starting at zero.
- *false-ballot* (to be made precise): Strict and weak leadership give different probabilities. Instead: State the false extension of the strict formula to ties and compare the weak reflection count.
- *macmahon* (hard to certify): The path bijection and evaluation of the binomial determinant are substantial independent certificates. Instead: Split the boxed-plane-partition bijection, LGV application and determinant evaluation.
- *hankel* (worth adding): A second proof explains positivity and the determinant simultaneously. Instead: Factor the Hankel matrix as a unitriangular ballot matrix times its transpose by cutting Dyck paths halfway.

# V04 | Extremal graph theory and regularity | comb-extremal | comb.extremal
Needs: T37, T59.
- **turan** Three proofs (deletion, weights, chance). **kovari** Kővári–Sós–Turán, with the incidence graph as an example. **erdos-stone** Statement and *proof*. **removal** The regularity lemma and triangle removal. **roth-removal** Roth's theorem from corners. **moon-moser** **stability** A simple stability result for triangles. **sidorenko-c4** $C_4$ density bound. **false-dense**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *turan* (already held): comb.graphs.turan, comb.graphs.turan.proof-by-induction, comb.graphs.turan.proof-by-random-order and comb.graphs.turan.proof-by-copying. Instead: Retain only a genuinely new proof.
- *turan* (already held): comb.graphs.mantel.proof-by-moving-weights already gives the triangle-free Motzkin–Straus argument. Instead: Generalise to arbitrary clique number.
- *turan* (to be made precise): Continuous Motzkin–Straus yields the relaxed bound, whose floor need not equal $t_r(n)$. Instead: Transfer integer vertex masses to a clique and balance them to recover the exact bound.
- *kovari* (already held): comb.designs.design and comb.designs.symmetric supply the projective-plane incidence data. Instead: Cite them and prove the $C_4$-free lower bound separately.
- *kovari* (to be made precise): Projective-plane incidence graphs establish the order for $K_{2,2}$, not arbitrary $K_{s,t}$. Instead: State that special case explicitly.
- *roth-removal* (already held): nt.additive.roth already proves Roth by density increment. Instead: Add the corners proof to the held statement.
- *roth-removal* (to be made precise): Corners is an additional theorem, not an immediate instance of triangle removal. Instead: Prove the tripartite encoding and then apply corners to the set where $x-y$ belongs to the progression-free set.
- *moon-moser* (to be made precise): The name denotes several unrelated graph theorems. Instead: Specify maximal-clique enumeration or the clique-count inequality, including the exact range.
- *sidorenko-c4* (to be made precise): The density inequality fails for injective copies in small or sparse graphs. Instead: Use homomorphism densities with repeated vertices allowed.
- *removal* (hard to certify): The pinned Mathlib has regularity and triangle removal, but citing either as its own proof violates the commission. Instead: Split energy increment, equitable refinement, counting and removal into independent certificates.
- *stability* (worth adding): A short quantitative proof needs no regularity lemma. Instead: Split at a maximum-degree vertex and bound the edges outside its independent neighbourhood by $n^2/4-e(G)$.

# V05 | Random matrices and concentration | prob-concentration | prob.concentration
Needs: T77.
- **hoeffding** **azuma** **bounded-differences** McDiarmid. **johnson-lindenstrauss** **gaussian-norm** The norm of a Gaussian vector. **net** The operator norm of a random matrix by nets. **wigner** The semicircle law by moments. **talagrand-convex** Only if short; otherwise leave out. **chromatic** Concentration of the chromatic number. **false-union**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *hoeffding* (already held): prob.finite.hoeffding already proves the exponential lemma and independent bounded-sum bound. Instead: Extend to arbitrary probability spaces only.
- *azuma* (already held): prob.finite.azuma. Instead: Extend to conditional increment ranges on general probability spaces.
- *chromatic* (already held): prob.graphs.chromatic and prob.graphs.chromatic.proof already give Shamir–Spencer concentration. Instead: Cite them.
- *bounded-differences* (to be made precise): Absolute increment Azuma loses a factor four in the exponent. Instead: Use conditional ranges of length $c_i$ to obtain $\exp(-2t^2/\sum c_i^2)$.
- *johnson-lindenstrauss* (to be made precise): Squared-distance and distance distortion constants differ. Instead: Specify $0<\varepsilon<1$, the Gaussian scaling, the distortion convention and an explicit sufficient dimension.
- *gaussian-norm* (to be made precise): The norm does not have mean exactly $\sqrt n$. Instead: State a chi-square tail or concentration about the actual mean for a standard Gaussian.
- *net* (to be made precise): Arbitrary random matrices admit no such bound. Instead: Specify dimensions, centring, independence and a uniform subgaussian scale.
- *wigner* (to be made precise): Moment convergence in expectation alone does not prove convergence of empirical laws. Instead: Specify normalisation, entry moments, convergence mode, variance control and moment determinacy.
- *wigner* (hard to certify): Closed-walk enumeration, fluctuation bounds and weak convergence form a major Lean project. Instead: Separate these stages and leave the full law open until all are certified.
- *talagrand-convex* (hard to certify): The convex-distance inequality is not a short consequence of bounded differences. Instead: Omit under the stated condition.
- *false-union* (to be made precise): The union bound itself is always true. Instead: Refute equality for overlapping events or an independence product formula without independence.

# V06 | Martingales | prob-martingales | prob.martingales
Needs: T61, T77, T82.
- **conditional** Conditional expectation as projection. **stopping** Optional stopping with hypotheses. **doob** Maximal inequality. **convergence** Upcrossings; *second proof* in $L^2$. **uniform** Uniform integrability. **kolmogorov** Zero–one law and strong law by backwards martingales. **galton-watson** Extinction. **patterns** Waiting times for patterns. **radon-nikodym** A proof by martingales. **false-stopping** Doubling the stake.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *conditional* (already held): prob.finite.martingale already supplies the finite conditional-mean formulation. Instead: Add the $L^2$ projection and its extension to $L^1$.
- *conditional* (to be made precise): An integrable variable need not belong to the Hilbert space. Instead: Restrict orthogonal projection to $L^2$, then use truncation and $L^1$ contraction.
- *stopping* (already held): prob.finite.optional-stopping and W05 prob.brownian.stopping cover bounded discrete and continuous cases. Instead: Add an unbounded-time theorem under uniform integrability of the stopped process.
- *convergence* (already held): prob.limits.martingale and prob.limits.martingale.proof already give upcrossings, almost-sure convergence and the uniformly integrable conclusion. Instead: Cite them.
- *convergence* (to be made precise): The $L^2$ argument is not a second proof under an $L^1$ bound. Instead: State a separate $L^2$-bounded theorem and derive almost-sure convergence using a maximal inequality.
- *uniform* (already held): prob.limits.martingale(b) already gives the uniform-integrability implication. Instead: Add the closed-martingale characterisation and converse.
- *kolmogorov* (already held): prob.limits.zero-one and ana.measure.strong-law hold the tail law and a fourth-moment strong law. Instead: Add the reverse-martingale route and the integrable iid strong law.
- *kolmogorov* (to be made precise): The decreasing fields generated by partial sums and future variables are not the ordinary tail fields. Instead: Identify the limit using exchangeability or a separate invariance argument.
- *galton-watson* (already held): prob.finite.galton-watson already gives finite-support extinction. Instead: Extend to arbitrary offspring distributions, excluding deterministic one-child reproduction from certain extinction.
- *radon-nikodym* (already held): ana.measure.radon-nikodym. Instead: Attach the martingale proof to the held statement.
- *radon-nikodym* (to be made precise): A sequence of finite partitions need not generate an arbitrary measurable space. Instead: Prove the countably generated case and supply a reduction for general finite measures, avoiding circular use of Radon–Nikodym.
- *false-stopping* (already held): prob.finite.optional-stopping.proof already describes doubling in its remarks. Instead: Promote it to a witness computing the stopped expectations and failure of uniform integrability.
- *patterns* (worth adding): Overlapping occurrences make the reciprocal word probability insufficient. Instead: Use successive fair bettors to derive the sum of reciprocal probabilities over all borders, including the full word.

# V07 | Entropy | prob-entropy | prob.entropy
Needs: T62.
- **chain** Chain rule, submodularity. **shearer** Shearer's inequality, *proof* and use for projections (Loomis–Whitney) and triangles. **bregman** Bregman's bound by entropy (Radhakrishnan). **pinsker** **gibbs** Maximal entropy. **sanov** For finite alphabets. **asymptotic** Typical sequences. **union-closed** The bound of Gilmer in its sharp entropy form only if it can be proved in full. **false-conditional** Conditioning can increase mutual information.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *chain* (already held): prob.codes.information(a) gives the chain rule, prob.finite.entropy(c) gives conditioning monotonicity. Instead: Derive the explicit set-function submodularity statement.
- *shearer* (already held): prob.finite.shearer and prob.finite.shearer.proof already include Loomis–Whitney. Instead: Add only the triangle application.
- *pinsker* (already held): prob.codes.pinsker already proves the finite-alphabet natural-log bound. Instead: Cite it.
- *gibbs* (already held): prob.codes.divergence and prob.finite.entropy(a) give Gibbs nonnegativity and the uniform maximiser. Instead: Add constrained maximum entropy with feasible Gibbs parameters and equality conditions.
- *sanov* (already held): prob.limits.large-deviations covers the Bernoulli frequency special case. Instead: Generalise by finite-alphabet type counting.
- *sanov* (to be made precise): An arbitrary set of distributions need not have an exact exponential limit. Instead: Give the interior lower and closure upper bounds, including support restrictions.
- *asymptotic* (already held): prob.codes.ball and prob.codes.noisy-channel.proof use the binary typical-error estimate. Instead: Prove the general finite iid asymptotic equipartition theorem.
- *union-closed* (to be made precise): Gilmer's original constant and the sharp entropy threshold are different results. Instead: Attribute the improved $(3-\sqrt5)/2$ threshold separately and exclude the family containing only the empty set.
- *union-closed* (hard to certify): The sharp entropy inequality requires a substantial verified analytic argument. Instead: Omit unless that entire inequality receives its own certificate.
- *false-conditional* (worth adding): Pairwise independence makes the distinction transparent. Instead: Take independent fair bits $X,Y$ and condition on $X\oplus Y$, raising mutual information from zero to one bit.

# V08 | Algebraic curves in the plane | geo-plane-curves | geo.plane-curves
Needs: T51, T67.
- **resultant** Resultants. **bezout** Bézout with multiplicities. **multiplicity** Local intersection numbers and their rules. **cayley-bacharach** For cubics, with Pascal and Pappus. **group-law** Associativity on a cubic. **inflection** Nine inflection points. **max-noether** Noether's fundamental theorem in the form used. **rational** Parametrisation of singular cubics; a smooth cubic has none. **mason** Mason–Stothers and Fermat for polynomials. **false-count**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *resultant* (already held): ring.roots.resultant. Instead: Cite it and add only homogeneous or local resultant machinery needed for intersections.
- *bezout* (already held): ring.roots.curves already gives the distinct-point upper bound. Instead: Prove projective equality with multiplicities over an algebraically closed field and no common component.
- *multiplicity* (to be made precise): Local intersection length need not be finite along a common component. Instead: Require isolated intersections and define length over the appropriate local ring.
- *cayley-bacharach* (already held): geo.plane.pascal, geo.projective.pascal and geo.plane.pappus. Instead: Add Cayley–Bacharach and attach new corollary proofs to held statements.
- *cayley-bacharach* (to be made precise): Eight ordinary points do not describe arbitrary nonreduced cubic intersections. Instead: Start with nine distinct complete-intersection points or formulate the residual-scheme theorem.
- *group-law* (already held): nt.elliptic.curve and nt.elliptic.group already establish the short Weierstrass group law by ideals. Instead: Add the geometric proof or generalise to smooth plane cubics with a chosen origin.
- *group-law* (to be made precise): The nine-distinct-points cubic theorem alone misses tangencies and coincident points. Instead: Prove a multiplicity version or justify specialisation from the generic configuration.
- *inflection* (to be made precise): Nine distinct rational flexes need not exist, and characteristic three changes the count. Instead: Require a smooth cubic over an algebraically closed field of characteristic different from three, or characteristic zero for the classical Hessian proof.
- *max-noether* (to be made precise): Mere containment of the intersection point set is insufficient. Instead: Require local ideal membership at every intersection and state the homogeneous degree bounds.
- *rational* (already held): nt.elliptic.singular parametrises the cuspidal and nodal normal forms. Instead: Extend projection from a singular point to geometrically integral singular cubics.
- *rational* (to be made precise): Singular reducible cubics need not be rational curves. Instead: Require geometric integrality and specify the field and birational meaning.
- *mason* (already held): ring.roots.mason-stothers, ring.roots.fermat and ring.roots.false-mason. Instead: Cite the existing characteristic-zero results and witness.
- *bezout, multiplicity, max-noether* (hard to certify): Local lengths, projective intersections and homogeneous lifting are a substantial missing Lean development. Instead: Commission these foundations separately before the cubic applications.

# V09 | Affine and projective varieties | geo-varieties | geo.varieties
Needs: T51, W12.
- **zariski** Closed sets and coordinate rings. **irreducible** Components. **nullstellensatz** Cite; the correspondence. **projective** Homogeneous ideals. **complete** Projective space is complete (elimination). **segre** **veronese** **grassmannian** Plücker relations. **lines** The 27 lines on the Fermat cubic surface. **dimension-fibres** Only a version that is proved. **false-image** The image of a variety is a variety.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *zariski* (already held): geo.vanish.dictionary, geo.vanish.reversal, geo.vanish.galois, geo.vanish.radical and ring.spec.closed cover vanishing ideals and spectral closed sets. Instead: Add affine coordinate rings and the geometric correspondence.
- *nullstellensatz* (already held): geo.vanish.strong and ring.comm.weak-nullstellensatz. Instead: Cite both and derive the radical-ideal correspondence over an algebraically closed field.
- *projective* (to be made precise): Arbitrary homogeneous ideals do not correspond bijectively to projective closed sets. Instead: Use saturated radical homogeneous ideals, including the empty-set convention.
- *complete* (to be made precise): Ordinary affine elimination gives the closure of a projection, not necessarily its image. Instead: Prove closedness of projection from a projective factor using homogeneous fibre equations.
- *grassmannian* (to be made precise): Plücker equations include the zero vector in affine coordinates. Instead: Work in projective exterior space and prove decomposability of every nonzero solution.
- *lines* (to be made precise): The Fermat cubic is singular in characteristic three and the lines need not be rational. Instead: Work over an algebraically closed field of characteristic different from three and prove exhaustiveness.
- *dimension-fibres* (to be made precise): All fibres need not have the generic dimension. Instead: State the dense-open theorem for a dominant morphism of irreducible varieties.
- *false-image* (to be made precise): A nonclosed image can itself be a locally closed variety. Instead: Refute closedness with $xy=1$ projected to $x$, or local closedness with $(x,y)\mapsto(x,xy)$.
- *complete, grassmannian, dimension-fibres* (hard to certify): The geometric elimination, Plücker characterisation and generic-fibre arguments require separate Lean infrastructure. Instead: Split them into independent tickets with explicit affine algebra prerequisites.
- *lines* (worth adding): Listing the 27 lines proves only a lower bound. Instead: Restrict the four coordinate linear forms to a line and use independence of at most four distinct binary cubes in characteristic zero.

# V10 | Sheaves and covering data | top-sheaves | top.sheaves
Needs: W10, T53.
- **sheaf** Presheaves, sheaves, stalks. **sheafify** **exact** Exactness on stalks; global sections not right exact. **cech** Čech cohomology of a cover; comparison with simplicial cohomology for a nerve. **line-bundles** Transition functions. **spec** The structure sheaf of a spectrum. **exponential** The exponential sequence on a punctured plane. **false-surjective**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *cech* (already held): W10 top.cohomology.cochains supplies simplicial cochains, top.simplicial.nerve supplies the acyclic-cover homology theorem. Instead: Add the Čech complex and its precise nerve comparison.
- *exact* (to be made precise): Exactness and right exactness require an abelian setting. Instead: Use sheaves of abelian groups or modules and distinguish stalkwise surjectivity from sectionwise surjectivity.
- *cech* (to be made precise): General sheaf Čech cochains are not simplicial cochains of the nerve. Instead: Use a constant sheaf with connected nonempty finite intersections, or the constant presheaf with the empty-set convention.
- *line-bundles* (to be made precise): Transition functions depend on the structure and chosen trivialising cover. Instead: Specify continuous, smooth, holomorphic or algebraic units and quotient cocycles by changes of frame and refinement.
- *exponential* (to be made precise): The exponential map on global sections of the punctured plane is not surjective. Instead: Give the exact sheaf sequence with kernel $2\pi i\mathbb Z$ and use the identity function as the obstruction.
- *false-surjective* (same argument): The logarithm obstruction already demonstrates failure of global right exactness. Instead: Use one witness linked to exact and exponential.
- *spec* (hard to certify): Reconstructing the structure sheaf, restriction compatibility and stalk localisation from scratch is a substantial Lean project. Instead: Separate the distinguished-open construction and stalk theorem, citing established localisation facts.
- *sheafify* (worth adding): The germ construction makes the universal property visible. Instead: Construct sections as locally representable families of germs and prove unique factorisation through them.

# V11 | Homological algebra | mod-homological | mod.homological
Needs: T50, T51.
- **projective** Resolutions and the comparison theorem. **ext** **tor** Definition, long exact sequences, balance. **ext-extensions** $\operatorname{Ext}^1$ classifies extensions, with the Baer sum. **koszul** The Koszul complex and regular sequences. **syzygy** Hilbert's syzygy theorem, *two proofs*. **dimension** Global dimension of polynomial rings. **kunneth** **injective** Baer's criterion; divisible groups. **false-flat**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *projective* (already held): mod.exact.projective, mod.resolution.projective, mod.resolution.start, mod.resolution.start-unique and mod.tor.resolution cover the definitions and initial comparison steps. Instead: Extend to all degrees and uniqueness up to chain homotopy.
- *ext, tor* (already held): mod.exact.long supplies the homology sequence, mod.tor.recipe, mod.tor.row, mod.tor.recover and mod.tor.cyclic cover degree-one cyclic Tor. Instead: Add general derived functors, resolution independence, long sequences and balance.
- *ext-extensions* (already held): mod.exact.extensions and mod.exact.eg-extensions already classify extensions by a presentation. Instead: Identify the quotient with derived $\operatorname{Ext}^1$ and prove compatibility with Baer addition.
- *injective* (already held): mod.exact.baer, mod.exact.enough-injectives and grp.abelian.homomorphisms-into-divisible-extend. Instead: Cite them and add only the converse from injectivity to divisibility if needed.
- *false-flat* (already held): mod.exact.false-flat and mod.exact.false-flat.witness already use $\mathbb Q$ over $\mathbb Z$. Instead: Choose another precise false implication or cite them.
- *koszul* (to be made precise): Koszul exactness need not imply regularity without hypotheses. Instead: State the forward implication generally and the converse for a Noetherian local ring with sequence in its maximal ideal.
- *syzygy, dimension* (to be made precise): Finite free resolutions of finitely generated modules and global dimension of all modules are distinct assertions. Instead: Give the exact scope of each and prove both upper and lower bounds over a field in finitely many variables.
- *syzygy, dimension* (same argument): Repeating the polynomial-extension global-dimension induction is not two proofs. Instead: Pair that argument with a genuinely graded or Gröbner-based resolution construction.
- *kunneth* (to be made precise): Tensor homology alone is insufficient over a PID. Instead: Require suitable free complexes and include the shifted Tor term and noncanonical splitting.
- *tor, koszul, syzygy, kunneth* (hard to certify): General balance, regular-sequence complexes, two syzygy routes and integral Künneth exceed one realistic Lean family. Instead: Split the foundational homological development from these four applications.

# V12 | Class numbers and units | nt-units | nt.units
Needs: T55, T68, W13.
- **dirichlet** Dirichlet's unit theorem by Minkowski. **finite-class** Finiteness of the class group in general. **discriminant** Minkowski's bound and $|d|>1$. **real-quadratic** Pell and continued fractions. **cyclotomic** Units and the ring of integers of prime cyclotomic fields. **kummer** Fermat's equation for regular primes, first case; second case only stated. **class-number-formula** Imaginary quadratic fields by counting lattice points. **false-ufd**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *finite-class* (already held): nt.ideals.class-finite and nt.ideals.classes cover quadratic fields. Instead: Prove the general number-field theorem.
- *discriminant* (already held): nt.ideals.small-elements gives the quadratic Minkowski bounds. Instead: Generalise to $(4/\pi)^{r_2}n!/n^n\sqrt{|d_K|}$.
- *discriminant* (to be made precise): $\mathbb Q$ has discriminant one. Instead: Require degree greater than one for $|d_K|>1$.
- *real-quadratic* (already held): nt.approx.pell, nt.approx.pell-all, nt.approx.continued-fraction, nt.approx.convergents and nt.ideals.integers. Instead: Add periodicity, the period-parity criterion and the connection with units of the full integer ring.
- *real-quadratic* (to be made precise): Pell solutions in $\mathbb Z[\sqrt d]$ can miss fundamental units of the maximal order. Instead: Treat squarefree $d\equiv1\bmod4$ separately, including norm $-1$.
- *cyclotomic* (to be made precise): Standard cyclotomic units need not generate the full unit group. Instead: Specify explicit units, their independence or finite index, and separately prove $\mathcal O_K=\mathbb Z[\zeta_p]$.
- *kummer* (to be made precise): Regularity does not imply unique factorisation of elements. Instead: Use absence of $p$-torsion in the ideal class group, distinguish $p\nmid xyz$, and justify removal of the unit factor.
- *kummer* (hard to certify): The first case needs substantial cyclotomic ideal and unit lemmas beyond the pinned elementary FLT files. Instead: Split the regular-prime argument into independently certified ideal, conjugation and congruence lemmas.
- *class-number-formula* (to be made precise): Lattice counting needs the unit multiplicity and the analytic identification of the residue. Instead: Prove $L(1,\chi_D)=2\pi h(D)/(w_D\sqrt{|D|})$ for negative fundamental discriminants, including $-3,-4$.
- *false-ufd* (already held): nt.ideals.eg-twenty-one and ring.factors.false-converse.witness already exhibit the obstruction in $\mathbb Z[\sqrt{-5}]$. Instead: Cite them or use a different class-group obstruction.

# V13 | Sieves | nt-sieves | nt.sieves
Needs: T18, T87.
- **legendre** **brun** Brun's pure sieve and the twin prime sum. **selberg** Selberg's upper bound sieve. **brun-titchmarsh** **large** The large sieve inequality, *two proofs*. **linnik-nonresidue** Linnik on least nonresidues. **bombieri** Only stated. **gallagher** The larger sieve. **false-exact** Parity obstruction as a precise example.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *legendre* (already held): Inclusion–exclusion held in `comb.count.inclusion-exclusion`. Instead: Give the arithmetic sieve formula and its remainder.
- *brun* (already held): `nt.additive.brun` and `nt.additive.brun.proof` already give the truncated sieve and convergence. Instead: Extract the general pure sieve, cite the application.
- *linnik-nonresidue* (already held): `nt.reciprocity.least-nonresidue` gives the individual square-root bound. Instead: State Linnik’s exceptional-primes estimate with explicit quantifiers.
- *brun-titchmarsh* (to be made precise): The logarithmic denominator requires a range. Instead: Require $x>q$ and $(a,q)=1$ for the bound $2x/(\varphi(q)\log(x/q))$.
- *gallagher* (to be made precise): The larger-sieve quotient requires a positive denominator. Instead: Require $\sum_p\log p/\nu(p)>\log N$ for an interval of length $N$.
- *false-exact* (to be made precise): Parity does not invalidate exact inclusion–exclusion. Instead: Exhibit two weighted sequences indistinguishable by the stipulated sieve estimates but with different prime counts.
- *brun-titchmarsh, linnik-nonresidue* (hard to certify): Sharp sieve constants and exceptional-set estimates need substantial analytic infrastructure beyond the pinned Selberg sieve. Instead: Split off the quantitative estimates and their certificates.
- *large* (worth adding): Two unspecified routes risk repeating duality. Instead: Use separated-point sampling by differentiation and a Fourier majorant, stating the constant each proves.

# V14 | Partitions and q-series | nt-q-series | nt.q-series
Needs: T34, T86.
- **q-binomial** **jacobi** Triple product, *two proofs*. **pentagonal** **durfee** **rogers-ramanujan** *Proof* by Bailey's lemma or Schur's recursion. **congruence-five** Ramanujan's congruence mod 5. **rank** Definition and only proved uses. **asymptotic** $\log p(n)\sim\pi\sqrt{2n/3}$, elementary. **false-pattern**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *q-binomial* (already held): `comb.partitions.gaussian` (d) holds the finite theorem. Instead: Add the infinite $q$-binomial theorem with convergence hypotheses.
- *jacobi* (already held): `comb.partitions.triple-product` already has finite-product and electrons-and-holes proofs. Instead: Cite both and their comparison.
- *pentagonal* (already held): `comb.partitions.pentagonal` already has Franklin’s involution and Jacobi specialisation. Instead: Cite both.
- *durfee* (already held): `comb.partitions.diagrams` (c) gives the Durfee-square identity. Instead: Add Durfee rectangles if desired.
- *asymptotic* (already held): `comb.partitions.growth` proves the sharp exponential upper bound. Instead: Supply the matching logarithmic lower bound.
- *rank* (to be made precise): Rank equidistribution does not explain every Ramanujan congruence. Instead: Define Dyson’s rank, distinguish moduli 5 and 7 from 11, and specify the empty partition.
- *rogers-ramanujan* (hard to certify): Neither Bailey machinery nor the full Schur limiting argument is available ready-made. Instead: Split finite Schur identities, coefficient stabilisation and the product evaluation.
- *asymptotic* (hard to certify): The elementary lower bound still needs quantitative control of the generating-function tails. Instead: Isolate the concentration or truncation estimate.
- *congruence-five* (worth adding): A short connection between the held identities is available. Instead: Combine Euler’s product and Jacobi’s cubic identity modulo 5, tracking the exceptional factor $2j+1$.

# V15 | Growth and amenability | grp-amenable | grp.amenable
Needs: T46, T91.
- **banach-tarski** Paradoxical decompositions; the free group on two generators. **folner** Equivalences for finitely generated groups: means, Følner sets, no paradox. **closure** Subgroups, extensions, limits. **solvable** Abelian and solvable groups. **grigorchuk** A group of intermediate growth, *proof* of both bounds in a simple form. **kesten** Random walk criterion. **tarski-line** No paradox on the line. **false-growth**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *banach-tarski* (already held): `grp.geometric.free-not-amenable.proof-by-a-paradox` already gives the reduced-word argument. Instead: Add the exact partition, explicitly absorbing the identity.
- *folner* (already held): `grp.geometric.amenable` defines the Følner condition. Instead: Prove its equivalence with invariant means and absence of paradoxical decompositions.
- *closure* (already held): `grp.geometric.amenable-closure` holds subgroups, quotients, extensions and a growth criterion. Instead: Add directed unions and directed colimits.
- *closure* (to be made precise): Arbitrary limits do not preserve amenability of discrete groups. Instead: Specify directed colimits, exclude unrestricted products and marked-group limits.
- *banach-tarski* (to be made precise): A paradoxical free group alone does not establish the ball theorem. Instead: Keep the group theorem separate from the rotation action, exceptional orbits and ball construction.
- *kesten* (to be made precise): A walk supported inside an amenable subgroup can miss nonamenability. Instead: Require a symmetric generating probability measure, specify the $\ell^2$ operator and use even return times.
- *tarski-line* (to be made precise): The transformation group matters. Instead: State nonparadoxicality under isometries of the line.
- *grigorchuk* (hard to certify): Both growth bounds require recursive tree actions, section estimates and a branching argument. Instead: Separate explicit superpolynomial lower and subexponential upper bounds into independent commissions.
- *folner, kesten* (hard to certify): Infinite matching and the random-walk isoperimetric argument require substantial new infrastructure. Instead: Separate the Tarski alternative and the spectral criterion.
- *false-growth* (worth adding): Exponential growth need not imply nonamenability. Instead: Give the lamplighter group by extension and count its lamp configurations.

# V16 | Finite simple groups of small order | grp-small-simple | grp.small-simple
- **alternating** Second proof of simplicity by commutators. **psl** $\mathrm{PSL}_n(F)$ by Iwasawa's lemma. **exceptional** $\mathrm{PSL}_2(4)\cong\mathrm{PSL}_2(5)\cong A_5$, $\mathrm{PSL}_2(7)\cong\mathrm{GL}_3(2)$, $\mathrm{PSL}_2(9)\cong A_6$. **sixty** Uniqueness of the simple group of order 60. **one-six-eight** Uniqueness for 168. **outer** The outer automorphism of $S_6$, *two proofs*. **transfer** The transfer map and Burnside's normal complement theorem. **mathieu** $M_{11}$ and $M_{12}$, order and sharp transitivity. **false-order**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *alternating* (same argument): `grp.permutations.an-simple.proof-cases-on-cycle-type-down-to-a-3-cycle` already uses commutators with 3-cycles. Instead: Use induction through point stabilisers and a small-support commutator, avoiding the existing cycle classification.
- *psl* (already held): `grp.linear.psl-simple` and `grp.linear.psl-simple.proof-iwasawa-on-projective-space` hold the requested route. Instead: Cite `grp.linear.iwasawa` and the existing application.
- *psl* (to be made precise): Simplicity has low-rank exceptions. Instead: Require $n\ge2$, excluding $(2,\mathbb F_2)$ and $(2,\mathbb F_3)$.
- *exceptional* (already held): `grp.linear.exceptional-isomorphisms` collects all four requested cases. Instead: Cite `grp.linear.small-projective-groups-by-the-line`, `grp.linear.psl2-f5-is-a5`, `grp.linear.psl2-f7-is-gl3-f2`, `grp.linear.psl2-f9-is-a6`.
- *sixty* (already held): `grp.sylow.simple-of-order-60` already has index-five and six-Sylow proofs. Instead: Cite both.
- *one-six-eight* (already held): `grp.sylow.simple-168-first-facts` begins the proof, `grp.classification.simple-up-to-200` quotes uniqueness. Instead: Full uniqueness not held. Prove the identification inside $A_8$.
- *outer* (already held): `grp.linear.s6-outer-automorphism-from-pgl2-f5` already has two proofs. Instead: Add the syntheme–pentad construction as a genuinely different construction.
- *transfer* (already held): `grp.extensions.transfer`, `grp.extensions.transfer-cycle-formula`, `grp.extensions.burnside-normal-complement`. Instead: Cite the existing constructions and theorem.
- *false-order* (already held): `grp.linear.false-simple-groups-determined-by-order` already refutes uniqueness by order. Instead: Cite its witness.
- *mathieu* (already held): `grp.permutations.order-of-k-transitive-group` gives the order criterion. Instead: Construct the groups and prove sharp 4- and 5-transitivity respectively.
- *mathieu* (hard to certify): Direct enumeration of $S_{12}$ is unrealistic. Instead: Certify concrete generators by a stabiliser chain or a Witt-design construction.

# V17 | Compactness and types | logic-types | logic.types
Needs: T42, W20.
- **types** Types and their space. **omitting** Omitting types. **saturated** Saturated models. **ryll-nardzewski** **fraisse** Fraïssé limits, with the random graph. **indiscernibles** Ehrenfeucht–Mostowski. **stability** Counting types; dense orders. **ax** Injective polynomial maps are surjective. **false-categorical**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *types* (already held): `logic.models.stone` holds the Boolean ultrafilter-space theorem. Instead: Identify complete types with ultrafilters of formulas modulo the theory.
- *fraisse* (already held): `logic.models.random-graph` gives existence, uniqueness, ultrahomogeneity and universality. Instead: Supply general Fraïssé theory and identify its graph instance.
- *stability* (already held): `logic.models.dense-orders` holds countable categoricity of dense orders without endpoints. Instead: Add the continuum of cuts over a countable dense model.
- *ax* (already held): `logic.models.ax` and its proof hold the complex case, `logic.models.false-ax-rational` the rational counterexample. Instead: Extend to arbitrary algebraically closed fields.
- *false-categorical* (already held): `logic.models.false-dense-uncountable` already refutes unrestricted categoricity of dense orders. Instead: Cite it if this is the intended witness.
- *omitting* (to be made precise): Arbitrary types cannot be omitted. Instead: Use a consistent countable theory in a countable language and countably many nonprincipal types in finite tuples.
- *saturated* (to be made precise): Saturated models of every prescribed infinite cardinality are not automatic. Instead: Specify the saturation degree and cardinal-arithmetic assumptions for existence.
- *ryll-nardzewski* (to be made precise): The standard equivalence needs scope restrictions. Instead: Use a complete countable theory with infinite models and finiteness of every finite-arity type space.
- *ax* (to be made precise): Injectivity alone over arbitrary fields is insufficient. Instead: Require polynomial self-maps of finite-dimensional affine space over an algebraically closed field.
- *indiscernibles* (hard to certify): Full Ehrenfeucht–Mostowski construction requires coherent templates and generated Skolem hulls. Instead: Separate Ramsey–compactness indiscernibles from the full model construction.
- *saturated, ryll-nardzewski* (hard to certify): The pinned type-space and Fraïssé APIs leave substantial realisation and homogeneity arguments. Instead: Commission the saturation and back-and-forth lemmas separately.

# V18 | Forcing without models | logic-forcing | logic.forcing
Needs: T95.
- **dense** Dense sets and generic filters for countable families. **cohen-reals** **martin** Martin's axiom: consequences (measure zero unions, Baire). **chain-conditions** Delta systems; ccc of Cohen conditions. **suslin-ma** Under MA no Suslin line. **boolean** Boolean valued truth for propositional formulas. **almost-disjoint** Solovay's coding. **false-generic** A generic filter for all dense sets.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *chain-conditions* (already held): `set.size.delta-system` holds the uncountable finite-set lemma. Instead: Apply it to supports and thin to a common root assignment.
- *martin* (already held): `top.baire.nested` holds the countable complete-metric Baire theorem. Instead: Give the MA extension to fewer than continuum many dense open sets in the stated class.
- *dense* (to be made precise): A filter meeting specified dense sets needs a nonempty poset. Instead: State the descending-sequence construction below any prescribed condition.
- *cohen-reals* (to be made precise): Meeting countably many dense sets does not produce a real generic over the whole universe. Instead: Specify the family or countable model and the finite partial-function order.
- *martin* (to be made precise): MA alone has the countable instance under CH. Instead: State consequences for $\kappa<\mathfrak c$, with ccc and the appropriate topological hypotheses.
- *suslin-ma* (to be made precise): MA alone does not exclude Suslin lines. Instead: Assume $\mathrm{MA}_{\aleph_1}$, or MA plus $\neg\mathrm{CH}$.
- *almost-disjoint* (to be made precise): Arbitrary subsets of an unrestricted index set cannot all be coded by reals. Instead: Under $\mathrm{MA}_\kappa$ use an almost-disjoint family of size $\kappa<\mathfrak c$, stating the finite-intersection convention.
- *false-generic* (to be made precise): Some posets do have filters meeting every dense set. Instead: Refute universal existence with Cohen conditions and, for each candidate real, the dense set forcing disagreement.
- *suslin-ma* (hard to certify): Passing from a Suslin line to a suitable tree requires a substantial transfinite construction. Instead: Separate the line-to-tree reduction from the dense-set argument.
- *martin* (hard to certify): The null-union assertion needs a ccc forcing of small open covers. Instead: Prove its compatibility estimate and measure bound separately.

# V19 | Topological vector spaces and duality | ana-duality | ana.duality
Needs: T72, W02.
- **hahn-banach** Analytic and geometric forms. **weak** Weak topologies. **alaoglu** **krein-milman** With uses (Birkhoff, extreme measures). **open-mapping** Cite; closed graph. **riesz-markov** For compact metric spaces. **reflexive** $\ell^p$ and Hölder duality; $\ell^1$ is not reflexive. **schauder** Schauder's fixed point theorem. **markov-kakutani** With an invariant mean. **false-weak**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *hahn-banach* (already held): `ana.measure.hahn-banach` holds real sublinear extension, `geo.convex.separation` finite-dimensional separation. Instead: Add complex norm-preserving extension and locally convex separation.
- *weak* (already held): `ana.hilbert.weak` holds weak subsequential compactness for bounded Hilbert sequences. Instead: Define general weak and weak-star topologies and distinguish their compactness assertions.
- *krein-milman* (already held): `geo.convex.extreme` holds the finite-dimensional case, `geo.convex.birkhoff` already uses extreme points. Instead: Give the closed-convex-hull theorem and extreme probability measures.
- *open-mapping* (already held): `ana.measure.open-mapping` and `ana.measure.closed-graph` hold both Banach-space results. Instead: Cite both.
- *markov-kakutani* (already held): `ana.ergodic.invariant-mean` holds the single-map compact metric case, `top.haar.mean` compact-group averaging. Instead: Add commuting families and an abelian discrete-group mean.
- *false-weak* (already held): `ana.hilbert.false-weak` already refutes weak convergence implying norm convergence. Instead: Use weak-star convergence in $\ell^\infty$ without weak convergence.
- *alaoglu* (to be made precise): Compactness is weak-star and need not be sequential. Instead: State compactness of the closed dual unit ball, adding metrisability for separable preduals.
- *krein-milman, schauder* (to be made precise): General topological vector spaces are too broad. Instead: Require nonempty compact convex sets in Hausdorff locally convex spaces and continuity for Schauder.
- *reflexive* (to be made precise): Hölder duality and reflexivity have different endpoints. Instead: State $(\ell^p)^*=\ell^q$ for $1\le p<\infty$, reflexivity for $1<p<\infty$, and distinguish $(\ell^\infty)^*$.
- *markov-kakutani* (to be made precise): Arbitrary affine actions need not have fixed points. Instead: Require commuting continuous affine self-maps of a nonempty compact convex set.
- *schauder* (hard to certify): The finite approximation route needs a certified finite-dimensional fixed-point theorem and approximation maps. Instead: Build on `top.simplicial.brouwer` with explicit finite-rank approximants.

# V20 | Banach algebras and spectra | ana-banach-algebras | ana.banach-algebras
Needs: V19, T72.
- **spectrum** Nonempty and compact; the spectral radius. **gelfand-mazur** **gelfand** Commutative algebras and characters. **wiener** Wiener's lemma. **c-star** Commutative $C^*$-algebras. **functional-calculus** For normal operators. **gns** States. **false-radius**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *spectrum* (already held): `ana.hilbert.spectrum` holds nonemptiness, compactness and the radius formula for bounded complex Hilbert operators. Instead: Generalise to nonzero unital complex Banach algebras.
- *functional-calculus* (already held): `ana.hilbert.spectral` holds compact self-adjoint diagonalisation, `ana.hilbert.von-neumann` a polynomial norm estimate. Instead: Give continuous functional calculus for bounded normal operators.
- *false-radius* (already held): `x.ana.hilbert.volterra` and its solution exhibit a nonzero operator with spectrum $\{0\}$. Instead: Cite it or use a square-zero matrix.
- *spectrum, gelfand-mazur* (to be made precise): Real scalars, the zero algebra and missing units change the conclusions. Instead: Specify a nonzero unital complex Banach algebra, with every nonzero element invertible for Gelfand–Mazur.
- *gelfand* (to be made precise): The character transform can have a kernel and need not be onto. Instead: Identify its kernel with the radical and reserve the isometric onto assertion for commutative $C^*$-algebras.
- *wiener* (to be made precise): Nonvanishing and absolute summability are essential. Instead: State that a nowhere-zero absolutely convergent Fourier series on the circle has an absolutely convergent reciprocal.
- *c-star* (to be made precise): Nonunital algebras need a different target. Instead: Use $C(K)$ in the unital case and $C_0(X)$ in the locally compact case.
- *gns* (to be made precise): A state need not give a faithful representation. Instead: Assert cyclicity and uniqueness up to pointed unitary equivalence.
- *functional-calculus, gns* (hard to certify): The pinned Mathlib has these theorems, but citing their final declarations violates the same-route requirement. Instead: Certify the intermediate polynomial closure or quotient-completion constructions explicitly.
- *wiener* (worth adding): The character calculation makes the abstract theory concrete. Instead: Show that a character of $\ell^1(\mathbb Z)$ is determined by the unit-modulus value on $\delta_1$.

# V21 | Semigroups and evolution | ana-semigroups | ana.semigroups
Needs: T71, T72, T92.
- **semigroup** Strongly continuous semigroups and generators. **hille-yosida** For contractions. **stone** One-parameter unitary groups. **trotter** The product formula. **heat** The heat semigroup. **duhamel** Inhomogeneous equations. **ergodic-mean** The mean ergodic theorem for semigroups. **false-bounded**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *heat* (already held): `ana.pde.heat-kernel` holds the Euclidean kernel solution, `ana.fourier.heat` the periodic solution. Instead: Add the semigroup law, strong continuity and generator identification.
- *ergodic-mean* (already held): `ana.measure.mean-ergodic` holds the discrete Hilbert-isometry theorem. Instead: Give the continuous-time contraction theorem.
- *hille-yosida* (to be made precise): A resolvent estimate alone is insufficient. Instead: Require a closed densely defined operator, every $\lambda>0$ in the resolvent and $\|R(\lambda,A)\|\le1/\lambda$.
- *stone* (to be made precise): An arbitrary unitary homomorphism need not admit the stated generator. Instead: Require strong continuity on a complex Hilbert space and distinguish $iA$ from self-adjoint $A$.
- *trotter* (to be made precise): Two generators need not have a sum generating a semigroup. Instead: For contractions assume the closure of the densely defined sum generates a contraction semigroup and assert strong convergence.
- *heat* (to be made precise): The heat semigroup is not strongly continuous on all $C_b$ or $L^\infty$. Instead: Use $C_0$, bounded uniformly continuous functions, or $L^p$ for $1\le p<\infty$.
- *duhamel* (to be made precise): Continuous forcing alone generally gives a mild solution. Instead: State the Bochner integral formula and separate classical-solution regularity.
- *ergodic-mean* (to be made precise): Bounded semigroups on arbitrary Banach spaces need not be mean ergodic. Instead: Use Hilbert contractions or bounded semigroups on reflexive spaces.
- *hille-yosida, stone, trotter* (hard to certify): The pinned library lacks an integrated unbounded-generator and evolution theory. Instead: Separate domains, closed operators, resolvent approximants, generation and product convergence.
- *false-bounded* (worth adding): Strong continuity does not imply a bounded generator. Instead: Use diagonal unitaries $U_te_n=e^{int}e_n$ on $\ell^2$.

# V22 | Singular integrals and Sobolev spaces | ana-sobolev | ana.sobolev
Needs: W01, W02, T82.
- **weak** Weak derivatives. **sobolev** The embedding inequality, *two proofs* (Gagliardo–Nirenberg; potentials). **poincare** **rellich** **trace** On a half-space. **dirichlet** The Dirichlet problem by minimisation. **hilbert-transform** $L^2$ and weak type. **calderon-zygmund** The decomposition. **interpolation** Marcinkiewicz and Riesz–Thorin. **false-embedding** The critical case.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *weak* (already held): W02 `ana.distributions.distribution` and `ana.distributions.rules` hold distributional differentiation. Instead: Define weak derivatives represented by locally integrable functions and Sobolev membership.
- *hilbert-transform* (already held): W02 `ana.distributions.principal-value` constructs the principal-value kernel. Instead: Add its Fourier multiplier and operator estimates.
- *dirichlet* (already held): `ana.pde.perron` gives a classical Dirichlet route, `ana.hilbert.lax-milgram` the abstract variational theorem. Instead: Prove the $H_0^1$ minimisation theorem and distinguish weak solutions.
- *sobolev* (to be made precise): The two proposed routes have different endpoint coverage. Instead: For their common theorem use $1<p<n$, $p^*=np/(n-p)$, compact support or zero trace. Prove $p=1$ separately.
- *poincare* (to be made precise): Constants defeat a derivative-only estimate. Instead: Use zero trace on a bounded domain or subtract the mean on a bounded connected Lipschitz domain.
- *rellich* (to be made precise): Compactness fails at the critical exponent and on unrestricted domains. Instead: Use bounded Lipschitz domains and $1\le q<p^*$ for $p<n$.
- *trace* (to be made precise): Boundary values of arbitrary Sobolev representatives are undefined. Instead: Extend restriction from smooth functions continuously, specifying the target and $p$-range.
- *hilbert-transform* (to be made precise): Weak type and pointwise principal-value existence are separate assertions. Instead: State weak $(1,1)$ for the extended operator and prove maximal truncation separately if claiming a.e. convergence.
- *false-embedding* (to be made precise): The critical failure has a one-dimensional exception. Instead: For $n\ge2$ refute $W^{1,n}\subset L^\infty$ using a cut-off log-log singularity.
- *sobolev, rellich, trace* (hard to certify): The pinned Sobolev inequality covers smooth compactly supported functions, not the entire requested weak-space development. Instead: Separate density, extension, translation compactness and boundary estimates.
- *hilbert-transform, calderon-zygmund, interpolation* (hard to certify): Dyadic decomposition, kernel cancellation and both interpolation routes require substantial independent developments. Instead: Split these before commissioning the weak-type application.
- *sobolev* (worth adding): The endpoint argument explains the dimension exponent. Instead: Integrate along coordinate lines, combine by the Loomis–Whitney inequality, then apply the result to a power of $|u|$.

# V23 | Riemann surfaces | geo-riemann-surfaces | geo.riemann-surfaces
Needs: T83, T84, W08.
- **surface** Charts, holomorphic maps. **degree** Local form and degree. **riemann-hurwitz** **torus** Maps between tori. **algebraic** The surface of a polynomial. **monodromy** Coverings and permutations. **meromorphic-sphere** **residues** The sum of residues. **automorphisms** Of sphere, disc and tori. **false-compact**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *degree* (already held): `ana.complex.local-form` gives local zero factorisation, `ana.elliptic.liouville` (c) counts torus fibres. Instead: Prove the coordinate normal form $z\mapsto z^e$ and global degree.
- *riemann-hurwitz* (already held): W08 `top.surfaces.coverings` holds the unbranched formula, `top.surfaces.symmetries.proof` the combinatorial quotient count. Instead: Extend to arbitrary finite branched holomorphic maps.
- *algebraic* (already held): `ana.elliptic.curve` identifies the torus with a Weierstrass cubic set. Instead: Add the analytic charts and general normalisation theorem.
- *monodromy* (already held): `top.coverings.fibre-action` and `top.coverings.classification` hold covering monodromy. Instead: Add branch cycles, their product relation and local ramification indices.
- *residues* (already held): `ana.elliptic.liouville` (b) holds the elliptic special case, `ana.complex.residue` the planar theorem. Instead: State the compact-surface theorem for meromorphic differentials.
- *automorphisms* (already held): `ana.complex.disc-automorphisms` holds the disc classification. Instead: Cite it and supply sphere and torus classifications.
- *degree, riemann-hurwitz* (to be made precise): Constant maps and noncompact surfaces invalidate unrestricted finite-degree assertions. Instead: Require a nonconstant holomorphic map of compact connected Riemann surfaces.
- *torus* (to be made precise): Holomorphic maps need not preserve the origin. Instead: Use $z\mapsto az+b$ with $a\Lambda\subseteq\Lambda'$, requiring equality for automorphisms.
- *algebraic* (to be made precise): A polynomial zero locus can be singular, reducible or noncompact. Instead: Take an irreducible complex plane curve and normalise its projective closure.
- *residues* (to be made precise): The residue of a function alone is coordinate-dependent. Instead: Sum residues of a meromorphic one-form on a compact surface.
- *false-compact* (to be made precise): Holomorphic functions to $\mathbb C$ and meromorphic functions have different compactness consequences. Instead: Use a nonconstant meromorphic function on the sphere as the witness.
- *algebraic, riemann-hurwitz, residues* (hard to certify): Normalisation, compatible triangulations and integration of global differentials require large missing developments. Instead: Split these from elementary chart and covering results.
- *torus* (worth adding): The lift gives a short classification. Instead: Lift to $\mathbb C$, observe the derivative is doubly periodic, and apply Liouville.

# V24 | Discrete geometry and convexity | geo-discrete | geo.discrete
Needs: T11, T55, W23.
- **helly** Cite; fractional or colourful versions: colourful Carathéodory, Tverberg, centre points. **borsuk-ulam** From Tucker's lemma, *proof*. **ham-sandwich** **kneser** Lovász–Kneser by Bárány or Greene. **necklace** **brunn-minkowski** *Two proofs*. **john** John's ellipsoid. **steiner** Isoperimetric inequality from Brunn–Minkowski. **borsuk** The counterexample of Kahn and Kalai in its simplest correct form. **false-tverberg**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *helly* (already held): `geo.convex.helly` holds ordinary Helly, `geo.convex.caratheodory` ordinary Carathéodory. Instead: Give distinct fractional Helly, colourful Helly and colourful Carathéodory statements.
- *borsuk-ulam* (already held): `top.loops.borsuk-ulam` holds dimension two. Instead: Give arbitrary dimension via a separately proved Tucker lemma.
- *ham-sandwich* (already held): `top.loops.ham-sandwich` holds the planar case. Instead: Extend to $d$ finite absolutely continuous measures on $\mathbb R^d$.
- *brunn-minkowski* (already held): `ana.lebesgue.brunn-minkowski` already has the Hadwiger–Ohmann cutting proof. Instead: Add a genuinely different proof to that statement.
- *steiner* (already held): `ana.lebesgue.isoperimetric` already proves the Minkowski-content inequality from Brunn–Minkowski, `ana.fourier.isoperimetric` the planar inequality. Instead: Add Steiner’s parallel-body polynomial or justify passage to classical surface area.
- *helly* (to be made precise): Tverberg and centre points are not fractional or colourful Helly statements. Instead: Separate the theorems and give their own hypotheses.
- *tverberg, false-tverberg* (to be made precise): The affine theorem holds for every integer $r\ge2$. Instead: Use $(r-1)(d+1)+1$ points and refute the one-point-smaller bound, distinguishing the topological theorem.
- *kneser* (to be made precise): The usual chromatic formula needs a range. Instead: Require $n\ge2k$, $k\ge1$, and prove $\chi(KG(n,k))=n-2k+2$.
- *necklace* (to be made precise): Ordinary Borsuk–Ulam supplies the two-thief case. Instead: Require even colour counts and at most one cut per colour in total on average, namely at most $k$ cuts for $k$ colours.
- *john* (to be made precise): The symmetric and general dilation constants differ. Instead: For full-dimensional compact convex bodies use $d$, improving to $\sqrt d$ under central symmetry, with dilation about the ellipsoid centre.
- *borsuk* (to be made precise): An asymptotic counterexample is not a minimal-dimensional one. Instead: Specify the finite configuration, ambient dimension and strict lower bound exceeding $d+1$.
- *borsuk-ulam, necklace* (hard to certify): The combinatorial parity proof and passage from Tucker labelings to continuous maps need separate infrastructure. Instead: Certify Tucker, mesh refinement and the discrete cut-rounding lemma independently.
- *john, borsuk* (hard to certify): Contact-point separation and the forbidden-intersection bound are substantial missing arguments. Instead: Split the contact decomposition and finite-field polynomial estimate into their own statements.
- *tverberg* (worth adding): Colourful Carathéodory supplies an illuminating affine proof. Instead: Use Sarkaria’s tensor construction with the vertices of a centred simplex.
- *brunn-minkowski* (worth adding): A second cutting proof risks duplicating the held route. Instead: Derive the inequality from Prékopa–Leindler by volume normalisation and rescaling.
