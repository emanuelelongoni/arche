# Sixth selection: families U01 to U24

Selected by Opus 5.6 on 23 December 2026. The conventions are those of [README.md](README.md). A bold word is the last part of an atom's ID. An item marked *two proofs* gets two genuinely different ones and a comparison. An item marked (check held) is written only if the library does not have it.

# U01 | Inequalities for eigenvalues | lin-eigenvalue-inequalities | lin.eigenvalue-inequalities
Needs: T07, T08, T11.
- **weyl** Eigenvalues of a sum of Hermitian matrices. **ky-fan** The sum of the largest k eigenvalues as a maximum. **majorisation** Hardy–Littlewood–Pólya: majorisation and doubly stochastic matrices. **schur-horn** Diagonals of Hermitian matrices with given eigenvalues, both directions. **trace** Von Neumann's trace inequality. **hoffman-wielandt** **numerical-range** The Toeplitz–Hausdorff theorem. **loewner** The square root is operator monotone, the square is not. **golden-thompson** **false-square**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *weyl* (to be made precise): Indexing and ordering unspecified. Instead: For decreasing eigenvalues give both bounds, with the respective admissible index ranges.
- *schur-horn* (to be made precise): Doubly stochastic does not imply unistochastic. Instead: Prove sufficiency by successive two-coordinate rotations and compression.
- *hoffman-wielandt* (to be made precise): Arbitrary matrices need not satisfy the bound. Instead: Require normal matrices and minimise over eigenvalue matchings.
- *numerical-range* (to be made precise): Convexity fails for the real numerical range of general real operator pairs. Instead: Use complex unit vectors.
- *majorisation* (already held): geo.convex.birkhoff holds the doubly stochastic decomposition. Instead: Cite it and prove the majorisation equivalence.
- *loewner, false-square* (already held): The negative half of loewner repeats false-square. Instead: Separate square-root monotonicity from the positive-semidefinite counterexample.
- *golden-thompson* (hard to certify): The trace exponential limit and noncommutative trace estimates need substantial infrastructure. Instead: Separate the dyadic trace inequality and Lie product limit.
- *numerical-range* (worth adding): A geometric proof is available. Instead: Compress to dimension two and project the Bloch sphere onto a plane.
- *hoffman-wielandt* (worth adding): The normal case unifies two earlier items. Instead: Expand the Frobenius norm in two eigenbases and apply geo.convex.birkhoff.

# U02 | Limits of divergent sums | ana-tauberian | ana.tauberian
Needs: T22, T28.
- **abel** Abel summation extends convergence. **cesaro** Cesàro implies Abel. **tauber** Tauber's first theorem. **hardy-littlewood** The theorem with bounded na_n, by Karamata's polynomials. **toeplitz** Regular summation matrices, by uniform boundedness. **fejer-gap** Lacunary series. **wiener-ikehara** The statement with Newman-type conditions, only if proved. **false-converse** **borel** Borel summation of the geometric series.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *abel* (already held): ana.series.abel holds the full assertion. Instead: Cite it.
- *cesaro* (to be made precise): Cesàro summability concerns averages of partial sums. Instead: Specify (C,1) and radial Abel summability.
- *tauber* (to be made precise): The first theorem needs a Tauberian condition. Instead: Require Abel summability and $na_n\to0$.
- *hardy-littlewood* (to be made precise): The bounded-$na_n$ theorem is Littlewood’s theorem. Instead: Name it accordingly and prove the weighted polynomial approximation needed for signed coefficients.
- *toeplitz* (to be made precise): Uniform boundedness alone gives only one condition. Instead: Require uniformly bounded absolute row sums, column limits zero and row sums tending to one.
- *fejer-gap* (to be made precise): Lacunarity alone gives no convergence. Instead: Require Abel summability and Hadamard gaps $n_{j+1}/n_j\ge q>1$.
- *wiener-ikehara* (to be made precise): Newman’s analytic continuation theorem and Wiener–Ikehara have different hypotheses. Instead: Specify nonnegative coefficients, linear partial-sum bound and analytic continuation after pole subtraction across the boundary.
- *wiener-ikehara* (hard to certify): The pinned WienerIkehara file uses Fourier smoothing, not Newman’s contour route. Instead: Commission the contour lemma and Tauberian deduction separately.
- *borel* (to be made precise): Summability depends on the Borel convention. Instead: For the exponential integral convention require $\Re z<1$ for $\sum z^n$.
- *false-converse* (worth adding): A bounded-term example separates Abel from ordinary convergence only. Instead: Use $\sum(-1)^n(n+1)$ to separate Abel from (C,1).

# U03 | Asymptotics of integrals | ana-asymptotics | ana.asymptotics
Needs: T24, T73.
- **laplace** Laplace's method with proof. **watson** Watson's lemma. **stirling** Stirling again as an application. **stationary-phase** One nondegenerate point. **van-der-corput** The estimates for oscillating integrals. **saddle** The saddle point method for the coefficients of e^z and involutions. **airy** The Airy function at both ends. **expansion** Asymptotic series and their uniqueness; a divergent one that is useful. **false-expansion** An asymptotic series determines the function.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *stirling* (already held): ana.gamma.stirling and ana.series.stirling hold the real and integer formulas. Instead: Cite both.
- *stirling* (same argument): ana.gamma.stirling.proof already uses Laplace’s method. Instead: Make Stirling an application of the general lemma.
- *false-expansion* (already held): ana.deriv.false-taylor.witness already proves flatness to every algebraic order. Instead: Reuse its function and compare with zero.
- *laplace, stationary-phase* (to be made precise): One critical point alone does not control endpoints or tails. Instead: Require an interior nondegenerate dominant maximum for Laplace and smooth compactly supported amplitude for stationary phase.
- *watson* (to be made precise): A local expansion alone does not control the Laplace integral. Instead: Require integrable leading exponent and a convergent exponential tail.
- *van-der-corput* (to be made precise): The first derivative estimate fails without additional control. Instead: Require monotone phase derivative for order one and a uniform absolute derivative lower bound.
- *saddle* (to be made precise): Involutions use an exponential generating function. Instead: Extract $n![z^n]\exp(z+z^2/2)$ and bound the arc near the competing negative saddle.
- *airy* (to be made precise): Relative asymptotic equivalence fails at oscillatory zeros. Instead: Give an additive remainder inside the oscillatory factor.
- *stationary-phase, saddle, airy* (hard to certify): Oscillatory tails, contour deformation and uniform remainder estimates are separate substantial developments. Instead: Split the real quadratic model, complex saddle estimates and Airy contours into independent tickets.

# U04 | Orthogonal polynomials and moments | ana-orthogonal | ana.orthogonal
Needs: T72, T93.
- **recurrence** The three-term recurrence. **zeros** Real, simple and interlacing. **favard** Favard's theorem for finite and bounded data. **jacobi-matrix** Zeros as eigenvalues; Gauss quadrature by spectra (check held). **moments** Hausdorff's moment problem. **hamburger** Positive Hankel forms and measures. **hermite** Completeness of the Hermite functions. **christoffel** The Christoffel–Darboux formula. **false-determinate** Two measures with the same moments.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *recurrence* (already held): ana.approx.orthogonal(b) holds the monic recurrence for positive continuous weights, ana.approx.legendre gives Legendre’s case. Instead: Extend to positive measures with sufficient support.
- *zeros* (already held): ana.approx.orthogonal(c) holds reality, simplicity and location. Instead: Add strict interlacing via the recurrence.
- *jacobi-matrix* (already held): ana.approx.gauss-quadrature and ana.approx.gauss-quadrature.proof-by-eigenvalues hold both requested parts. Instead: Cite them.
- *hermite* (already held): ana.transform.hermite(c) holds completeness. Instead: Cite it.
- *favard* (to be made precise): Finite data and infinite bounded data have different conclusions. Instead: Specify positive off-diagonals, a terminating finite matrix or an infinite bounded Jacobi operator, and normalise the spectral measure.
- *hamburger* (to be made precise): Positive semidefinite Hankel forms permit finite support. Instead: Require every finite Hankel matrix positive semidefinite for existence, positive definite for infinite support.
- *false-determinate* (to be made precise): Compactly supported measures are determinate. Instead: Use the lognormal Stieltjes class on the positive half-line.
- *hamburger* (hard to certify): General unbounded Jacobi operators require substantial extension and spectral theory. Instead: Use finite quadrature measures, tightness and higher-moment tail control instead.
- *moments* (worth adding): The constructive Hausdorff proof explains complete monotonicity. Instead: Build discrete measures from Bernstein weights and pass to a weak limit.

# U05 | Several complex variables | ana-several-complex | ana.several-complex
Needs: T29.
- **cauchy** Cauchy's formula in a polydisc, power series. **osgood** Separately holomorphic and continuous. **hartogs** Extension across a compact hole. **isolated** No isolated zeros. **preparation** Weierstrass preparation. **poincare** The ball and the polydisc are not equivalent. **dbar** The equation for compact support. **cartan-uniqueness** **false-domain** Every domain is the natural domain of a function.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *cauchy* (to be made precise): Boundary integration needs a domain hypothesis. Instead: Require holomorphy on a neighbourhood of the closed polydisc and integrate over its distinguished boundary.
- *osgood* (to be made precise): Continuity plus separate holomorphy is the weaker theorem. Instead: Distinguish it from Hartogs’s separate holomorphy theorem without continuity.
- *hartogs* (to be made precise): Compactness of the hole is insufficient. Instead: Require a domain in $\mathbb C^n$, $n\ge2$, compact $K\subset\Omega$ and connected $\Omega\setminus K$.
- *isolated, poincare, false-domain* (to be made precise): The intended claims fail or change in dimension one. Instead: Require $n\ge2$ and scalar-valued functions for isolated zeros.
- *preparation* (to be made precise): An arbitrary distinguished coordinate need not work. Instead: Require finite positive vanishing order on the chosen coordinate axis.
- *dbar* (to be made precise): Arbitrary compactly supported data need not admit compactly supported solutions. Instead: Specify smooth closed $(0,1)$-forms on $\mathbb C^n$, $n\ge2$.
- *cartan-uniqueness* (to be made precise): An identity derivative at a fixed point is insufficient on an arbitrary domain. Instead: Require a bounded domain and a holomorphic self-map.
- *preparation, dbar, hartogs* (hard to certify): Several-variable analytic germs and compact-support solution theory require substantial new infrastructure. Instead: Separate polynomial preparation, the one-coordinate Cauchy transform and the extension argument.
- *poincare* (worth adding): Cartan uniqueness gives a short geometric route. Instead: Reduce a biholomorphism fixing zero to a linear map and compare strict convexity.

# U06 | Degree and fixed points | top-degree | top.degree
Needs: T31, T75.
- **degree** The degree of a map of spheres or of domains, one route. **brouwer** *third proof*, analytic (Milnor or Lax). **no-retraction** **hairy-ball** Milnor's proof. **borsuk-ulam** In all dimensions through Tucker's lemma. **invariance** Invariance of domain. **schauder** **kakutani** **leray-schauder** The alternative. **false-infinite** The unit ball of a Hilbert space has a continuous map without fixed point.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *degree* (already held): top.loops.degree, top.loops.degree-homotopy and top.fibrations.pi-n with top.fibrations.pi-n.proof cover circle and sphere degree. Instead: Choose Brouwer degree on bounded domains.
- *brouwer* (already held): top.loops.brouwer holds the disc case and top.simplicial.brouwer the general finite-dimensional convex case. Instead: Attach the analytic proof to the appropriate held statement.
- *no-retraction* (already held): top.loops.no-retraction holds the continuous disc case and ana.forms.no-retraction the smooth all-dimensional case. Instead: Add the continuous all-dimensional result.
- *hairy-ball* (already held): top.loops.hairy-ball covers $S^2$. Instead: Give Milnor’s proof for all positive even dimensions.
- *borsuk-ulam* (already held): geo.discrete.borsuk-ulam holds all positive dimensions, top.loops.borsuk-ulam holds dimension two. Instead: Cite them.
- *borsuk-ulam* (same argument): geo.discrete.borsuk-ulam.proof already uses geo.discrete.tucker. Instead: Drop the proposed proof.
- *schauder* (already held): ana.duality.schauder holds the compact convex version. Instead: Add the compact-map version on a closed bounded convex set.
- *kakutani* (to be made precise): Set-valued continuity and convexity conditions are missing. Instead: Require nonempty compact convex domain in finite dimensions and nonempty convex values with closed graph in the domain square.
- *leray-schauder* (to be made precise): The alternative needs compactness and a boundary condition. Instead: State the bounded-open-set version containing zero with a compact continuous map on its closure.
- *false-infinite* (to be made precise): The proposed witness is true and finite-dimensional Hilbert spaces are exceptions. Instead: Refute universal fixed-point existence on the closed unit ball of infinite-dimensional $\ell^2$.
- *degree, invariance* (hard to certify): General degree construction and invariance of domain lack a ready route-specific foundation. Instead: Separate homotopy invariance, excision, normalisation and the odd-map lemma.
- *false-infinite* (worth adding): An explicit shift avoids any extension theorem. Instead: Use $x\mapsto(\sqrt{1-\|x\|^2},x_1,x_2,\ldots)$.

# U07 | Hausdorff measure and fractals | ana-fractals | ana.fractals
Needs: T57, T74, T82.
- **measure** Hausdorff measure and dimension. **mass** The mass distribution principle. **self-similar** Moran's equation with the open set condition. **frostman** Frostman's lemma on the line or in the unit cube. **box** Box dimension and the difference. **besicovitch** A set of measure zero with a segment in each direction. **projections** Marstrand by energy. **graph** The dimension of a Hölder graph. **false-product**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *mass* (to be made precise): A probability measure must actually give mass to the target. Instead: Require positive target mass and a uniform small-ball bound with explicit radius range.
- *self-similar* (to be made precise): Moran’s equation needs contractive similarities and a nonempty feasible open set. Instead: Specify a finite nonempty Euclidean similarity system with ratios in $(0,1)$ and the open set condition.
- *frostman* (to be made precise): The endpoint requires positive Hausdorff content. Instead: Use compact $E$ with positive $s$-content, or $s<\dim_H E$.
- *box* (to be made precise): Box dimension need not exist. Instead: Define lower and upper box dimensions separately.
- *besicovitch* (to be made precise): Direction and length need specification. Instead: Construct a bounded planar null set containing a unit segment in every unoriented direction.
- *projections* (to be made precise): Energy below dimension one gives dimension, not positive length at the endpoint. Instead: Separate almost-everywhere dimension from positive length when $\dim_H E>1$.
- *graph* (to be made precise): Hölder regularity gives no exact dimension. Instead: For $f:[0,1]\to\mathbb R$, $0<\alpha\le1$, prove the upper bound $2-\alpha$.
- *false-product* (to be made precise): The failed identity and underlying dimension are unspecified. Instead: Refute Hausdorff-dimension additivity using complementary alternating digit blocks.
- *frostman, besicovitch, projections* (hard to certify): Measure construction, geometric overlap estimates and projected-energy arguments need independent infrastructure. Instead: Split dyadic Frostman, the planar construction and projection estimates.
- *box* (worth adding): A countable dense subset makes the distinction immediate. Instead: Compare the Hausdorff and box dimensions of the rationals in the unit interval.

# U08 | Smooth manifolds | geo-manifolds | geo.manifolds
Needs: T26, T81.
- **manifold** **partition** Smooth partitions of unity. **regular-value** **sard** With proof for smooth maps. **whitney** Embedding of compact manifolds; the dimension 2n+1. **transversal** **degree-two** Degree modulo two, with Brouwer as corollary. **flow** Flows of vector fields. **frobenius** Integrable plane fields. **ehresmann** Proper submersions. **one-manifolds** Classification. **false-immersion** An injective immersion that is no embedding.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *manifold* (already held): cat.internal.manifolds gives the manifold and smooth-map conventions. Instead: Reuse them and distinguish any boundary convention.
- *partition* (already held): top.weights.partition holds the continuous notion. Instead: Add smooth subordinate locally finite partitions.
- *sard* (already held): top.morse.sard holds the equal-dimensional Euclidean $C^1$ case. Instead: Add arbitrary dimensions and chart reduction.
- *degree-two* (already held): top.simplicial.brouwer already holds the fixed-point conclusion. Instead: Attach the new proof there.
- *regular-value, degree-two* (to be made precise): Compactness and boundary exclusions matter for counting fibres. Instead: Count regular fibres of proper equal-dimensional maps without boundary over a connected target.
- *flow* (to be made precise): Smooth vector fields need not be complete. Instead: Give maximal local flows and global existence on compact boundaryless manifolds.
- *frobenius* (to be made precise): An arbitrary plane field need not be integrable. Instead: Require a smooth constant-rank distribution and prove equivalence with involutivity.
- *ehresmann* (to be made precise): A proper submersion need not hit every component. Instead: Require surjectivity or restrict to its image.
- *one-manifolds* (to be made precise): Connectedness and boundary change the list. Instead: Classify connected second-countable manifolds, separating boundaryless and boundary cases.
- *false-immersion* (to be made precise): A compact source precludes the counterexample. Instead: Use an irrational injective immersion of the real line into the two-torus.
- *whitney* (hard to certify): Pinned WhitneyEmbedding proves only unspecified sufficiently large dimension. Instead: Certify the secant and tangent direction projection argument separately for $2n+1$.
- *sard, transversal, degree-two* (hard to certify): General Sard, parametric transversality and compact one-manifold parity are substantial prerequisites. Instead: Split them before commissioning mod-two degree.
- *flow, frobenius, ehresmann* (hard to certify): Smooth dependence of manifold flows and horizontal lifting require extensive development. Instead: Separate local flow regularity, straightening and proper horizontal transport.

# U09 | Riemannian geometry | geo-riemannian | geo.riemannian
Needs: T79, U08.
- **connection** The Levi-Civita connection. **parallel** **geodesics** Existence and short geodesics. **hopf-rinow** **curvature** The tensor and its symmetries. **second-variation** **bonnet-myers** **synge** **cartan-hadamard** **constant** Local uniqueness for constant curvature. **false-complete**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *geodesics* (already held): geo.surfaces.geodesics holds surface existence, uniqueness and the necessary minimising condition, geo.hyperbolic.geodesics covers the hyperbolic model. Instead: Add the general normal-neighbourhood minimisation theorem.
- *second-variation* (already held): ana.variations.jacobi covers the scalar conjugate-point criterion. Instead: Add the Riemannian index form and vector Jacobi fields.
- *hopf-rinow* (to be made precise): Global distance statements need connectedness. Instead: Require a connected finite-dimensional boundaryless Riemannian manifold.
- *bonnet-myers* (to be made precise): Positive Ricci curvature alone is insufficient. Instead: Require completeness, $n\ge2$, $\mathrm{Ric}\ge(n-1)k g$, $k>0$, and diameter at most $\pi/\sqrt{k}$.
- *synge* (to be made precise): The parity and orientation conclusions differ. Instead: For closed connected positively curved manifolds prove simple connectivity in orientable even dimension and orientability in odd dimension.
- *cartan-hadamard* (to be made precise): Nonpositive curvature alone gives no global diffeomorphism. Instead: Require completeness and simple connectivity, or conclude that the exponential is a covering.
- *constant* (to be made precise): Scalar curvature does not determine the local metric. Instead: Require equal dimension and equal constant sectional curvature.
- *false-complete* (to be made precise): No refuted assertion is specified. Instead: Refute automatic geodesic completeness using a proper Euclidean open ball.
- *connection* (hard to certify): Pinned LeviCivita constructs the connection and proves uniqueness but leaves general smoothness unfinished. Instead: Supply coordinate regularity separately.
- *parallel, geodesics, hopf-rinow* (hard to certify): Smooth parallel transport, exponential charts, Gauss’s lemma and metric completeness need a substantial development. Instead: Commission these foundations before the global theorems.
- *curvature, second-variation, bonnet-myers, synge, cartan-hadamard, constant* (hard to certify): The required curvature, variation and Jacobi-field theory exceeds one realistic certificate family. Instead: Split tensor calculus, index forms, comparison and global applications.

# U10 | Matrix Lie groups | grp-lie | grp.lie
Needs: T70, T91.
- **exponential** Local inverse. **product** The formulas of Lie and Trotter. **closed** Closed subgroups are manifolds (von Neumann, Cartan). **homomorphisms** Continuous implies smooth. **bch** Baker–Campbell–Hausdorff up to its Lie property. **correspondence** Connected subgroups and subalgebras. **torus** Maximal tori of U(n), conjugacy. **polar** Polar decomposition and homotopy type of GL(n). **no-small** No small subgroups. **false-surjective** The exponential map of SL₂(ℝ).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *exponential* (already held): ana.ode.exponential gives the matrix exponential and top.haar.closed-subgroups.proof gives its smooth local inverse. Instead: Cite both and extract the local chart if needed.
- *product* (already held): ana.semigroups.products(b) holds Trotter for contraction semigroups. Instead: Derive the general finite-matrix case by scalar shifts or give a direct norm estimate.
- *product* (same argument): Lie’s matrix product formula and its bounded-generator Trotter specialisation are the same limit. Instead: State one formula and distinguish its generalisation.
- *closed* (already held): top.haar.closed-subgroups and top.haar.closed-subgroups.proof establish the Lie algebra and local exponential chart. Instead: Add the explicit embedded smooth manifold conclusion.
- *torus* (already held): lin.spectral.normal-commuting holds simultaneous unitary diagonalisation. Instead: Deduce maximality and conjugacy.
- *polar* (already held): lin.svd.polar holds polar decomposition. Instead: Add continuity and the strong deformation retraction onto $U(n)$ or $O(n)$.
- *no-small* (already held): top.haar.faithful.proof step 2 proves the full matrix assertion. Instead: Cite it.
- *correspondence* (to be made precise): Connected abstract or closed subgroups do not correspond to all subalgebras. Instead: Use connected immersed Lie subgroups and exhibit the irrational torus line.
- *bch* (to be made precise): Formal Lie-series membership and analytic convergence are different assertions. Instead: Specify the completed free algebra and separately state local convergence.
- *false-surjective* (to be made precise): The claim to refute is unstated. Instead: Use $\operatorname{diag}(-2,-1/2)\in SL_2(\mathbb R)$, whose trace is below $-2$.
- *bch, correspondence* (hard to certify): Completed free Lie algebra machinery and integration of arbitrary immersed subgroups require substantial new work. Instead: Separate the formal primitive-element proof and the analytic subgroup theorem.

# U11 | Induced representations | grp-induction | grp.induction
Needs: T44, T53.
- **induced** Definition and Frobenius reciprocity (check held). **mackey** Double cosets and irreducibility. **clifford** **monomial** Supersolvable groups. **frobenius-kernel** Frobenius's theorem by induced characters (check held). **artin** **brauer** Brauer's theorem on elementary subgroups. **splitting** Roots of unity suffice. **schur-indicator** Real, quaternionic, complex (check held). **permutation** Tensor products and Molien. **false-monomial** SL₂(3).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *induced* (already held): grp.chars.induced, grp.chars.induced-formula and grp.chars.frobenius hold the requested material. Instead: Cite them.
- *induced* (same argument): grp.chars.frobenius.proof-by-adjunction and grp.chars.frobenius.proof-by-the-formula already give both standard routes. Instead: Drop both repetitions.
- *mackey* (already held): grp.chars.mackey holds irreducibility. Instead: Add the two-subgroup restriction–induction decomposition.
- *frobenius-kernel* (already held): not held; grp.linear.eg-frobenius-group-of-order-20 is only an example. Instead: Prove the general finite Frobenius kernel theorem by induced characters.
- *schur-indicator* (already held): grp.chars.square-roots(a,b) holds the indicator and invariant-form classification. Instead: Add actual real structures and quaternionic structures via equivariant antilinear maps.
- *permutation* (already held): grp.extensions.permutation-character and ring.invariants.molien hold the character and Molien formula. Instead: Add tensor products of permutation modules and the cycle-length specialisation.
- *clifford* (to be made precise): Multiplicity-free restriction is false in general. Instead: Give equal multiplicities on one conjugacy orbit of constituents for a normal subgroup.
- *artin, brauer* (to be made precise): The coefficient rings and inducing subgroups differ. Instead: Use rational combinations induced from cyclic subgroups for Artin and integral combinations induced from elementary subgroups for Brauer.
- *splitting* (to be made precise): Character values in a field do not establish realisability over it. Instead: Prove splitting over the characteristic-zero field containing a primitive root of order $\exp G$.
- *brauer, splitting* (hard to certify): Integral induction and field-of-definition descent need substantial representation-ring infrastructure. Instead: Separate Brauer induction, elementary-group splitting and descent.
- *false-monomial* (worth adding): The degree-two obstruction is especially short. Instead: Exhibit a degree-two irreducible of $SL_2(3)$ and exclude index-two subgroups via its abelianisation.

# U12 | Presentations and unusual groups | grp-presentations | grp.presentations
Needs: T45, T46.
- **tietze** **todd-coxeter** The coset table as a proof. **higman** Higman's group without finite quotients. **baumslag-solitar** Not Hopfian. **residually-finite** Mal'cev: finitely generated linear groups. **hopfian** **small-cancellation** Greendlinger's lemma for C'(1/6). **burnside-three** Exponent three is finite. **golod-shafarevich** An infinite finitely generated torsion group (check held: Grigorchuk). **embedding** Countable groups in two-generated ones. **false-order**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *tietze* (already held): grp.free.tietze-transformations, grp.free.tietze-moves-preserve-the-group and grp.free.tietze hold the finite theorem. Instead: Cite them.
- *todd-coxeter* (already held): grp.free.coset-count-bound holds the upper bound, grp.free.eg-a4-on-the-cosets-of-b and grp.free.eg-s4-by-the-cosets-of-s3 give examples. Instead: Add a general two-sided table certificate.
- *todd-coxeter* (to be made precise): A transitive relator-compatible table alone proves only a lower bound on the index. Instead: Also certify that every transition is an equality of actual subgroup cosets.
- *higman* (already held): grp.trees.higman holds infinitude and triviality of all finite quotients. Instead: Cite it.
- *baumslag-solitar* (already held): grp.trees.baumslag-solitar holds the non-Hopfian $BS(2,3)$ example. Instead: Cite it.
- *residually-finite* (already held): grp.geometric.residually-finite(c) holds the integral matrix case. Instead: Add Mal’cev over arbitrary fields via finitely generated coefficient rings.
- *hopfian* (already held): grp.free.hopfian holds the full finitely generated residually finite theorem. Instead: Cite it.
- *burnside-three* (already held): grp.geometric.exponent-three holds the correctly qualified theorem. Instead: Cite it.
- *burnside-three* (to be made precise): Exponent three alone does not imply finiteness. Instead: Require finite generation.
- *golod-shafarevich* (already held): grp.amenable.grigorchuk proves the requested existence, grp.free.golod-infinite-p-groups quotes Golod’s stronger theorem. Instead: Supply the Golod proof under the latter ID.
- *embedding* (already held): grp.trees.two-generators holds the full countable embedding theorem. Instead: Cite it.
- *small-cancellation* (to be made precise): Greendlinger’s conclusion needs a symmetrised presentation and a nonempty freely reduced null word. Instead: State the strictly-more-than-half-relator conclusion with explicit cyclic conventions.
- *false-order* (already held): grp.free.false-relation-exponent-is-the-order, grp.free.false-count-of-normal-forms-is-the-order and grp.free.false-order-is-the-product-of-exponents cover three natural readings. Instead: Specify a distinct claim or omit it.
- *small-cancellation* (hard to certify): Reduced van Kampen diagrams and their planar curvature argument require substantial infrastructure. Instead: Separate the diagram lemma, reduction and Greendlinger estimate.
- *golod-shafarevich* (hard to certify): The graded algebra inequality and passage to an infinite torsion group require a separate formal development. Instead: Split the Hilbert-series estimate, nil algebra construction and adjoint-group argument.

# U13 | Cyclotomic fields and Frobenius elements | nt-frobenius | nt.frobenius
Needs: W13, V12.
- **decomposition** Decomposition and inertia. **frobenius** **reciprocity** Quadratic reciprocity from splitting in cyclotomic fields. **cyclotomic** Splitting of primes. **kronecker-weber** For quadratic fields; the general theorem only quoted. **dedekind** Dedekind's factorisation theorem and the cycle types of Galois groups. **hermite-minkowski** Finitely many fields; no unramified extension of ℚ. **chebotarev** Only for cyclotomic and quadratic fields. **artin-l** **false-monogenic** Dedekind's cubic field.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *decomposition* (already held): `ring.valuations.galois` already proves transitivity, $efg=[L:K]$, the decomposition exact sequence and inertia order. Instead: Cite it and develop Frobenius elements.
- *frobenius* (to be made precise): A prime downstairs generally determines only a conjugacy class. Instead: Fix a prime upstairs, specify arithmetic Frobenius and distinguish the ramified quotient.
- *reciprocity* (already held): `nt.reciprocity.reciprocity` already has five proofs, including `nt.reciprocity.reciprocity.proof-gauss-sums`. Instead: Attach a genuinely new splitting proof using restriction to the quadratic subfield.
- *cyclotomic* (already held): `nt.units.cyclotomic-integers` holds the prime-conductor integer ring and total ramification at the conductor prime. Instead: Extend to arbitrary conductors and residue degrees.
- *cyclotomic* (to be made precise): The multiplicative-order formula requires $p\nmid n$. Instead: For $n=p^am$, $p\nmid m$, give $e=\varphi(p^a)$, $f=\operatorname{ord}_m(p)$, taking $f=1$ for $m=1$.
- *dedekind* (already held): `nt.ideals.split` holds the quadratic factorisation case. Instead: Prove the general index-prime-to-$p$ theorem and its squarefree cycle-type corollary separately.
- *hermite-minkowski* (to be made precise): Finiteness of number fields needs a bound. Instead: Bound absolute discriminant and count up to isomorphism.
- *hermite-minkowski* (already held): `nt.units.minkowski` already proves $|d_K|>1$ for degree greater than one. Instead: Cite it and prove the ramification–discriminant implication.
- *chebotarev* (already held): `nt.analytic.dirichlet` supplies the cyclotomic Dirichlet-density calculation. Instead: Identify Frobenius fibres and push the density through the quadratic quotient.
- *chebotarev* (to be made precise): Dirichlet density alone does not establish natural density, as `nt.analytic.false-density` illustrates. Instead: State Dirichlet density or supply the prime number theorem in progressions.
- *artin-l* (hard to certify): General Artin holomorphy is open and analytic continuation requires substantial additional machinery. Instead: Prove Euler-factor identities for one-dimensional cyclotomic characters and identify their Dirichlet $L$-functions.
- *false-monogenic* (hard to certify): Dedekind’s cubic requires genuine maximal-order and index computations. Instead: Prove that 2 splits into three degree-one primes and $\mathbf F_2[X]$ has only two monic linear factors.

# U14 | Classical Diophantine equations | nt-diophantine | nt.diophantine
Needs: T68, V12, W18.
- **pythagoras** *two proofs* (check held). **four** Fermat's exponent four. **three** Exponent three in Eisenstein integers. **mason** The abc theorem for polynomials (check held). **markov** The Markov tree. **ramanujan-nagell** **mordell** Selected equations y²=x³+k. **catalan-small** 8 and 9 for squares and cubes (Euler) or Lebesgue's case. **thue** Finiteness for Thue equations from Thue's approximation theorem as hypothesis. **legendre** (check held). **sum-powers** **false-local**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *pythagoras* (already held): `nt.squares.triples` and `nt.squares.pythagorean` hold the parametrisation, with factorisation, rational-line and Gaussian-integer proofs. Instead: Cite all three routes.
- *four* (already held): `nt.squares.fermat-four` proves the stronger impossibility of $x^4+y^4=z^2$ for positive integers. Instead: Cite its descent.
- *mason* (already held): `ring.roots.mason-stothers` and `ring.roots.false-mason` hold the theorem and characteristic obstruction. Instead: Cite them or extend to arbitrary fields using radicals and a nonvanishing derivative hypothesis.
- *markov* (to be made precise): The mutation graph needs a convention to be a tree. Instead: Use positive solutions of $x^2+y^2+z^2=3xyz$, sorted modulo permutations, suppress loops and repeated edges.
- *ramanujan-nagell* (hard to certify): The full five-solution theorem needs a substantial exponential Diophantine argument. Instead: Separate the quadratic-integer reduction from the recurrence and its complete exclusion proof.
- *mordell* (already held): `nt.ideals.mordell` settles $y^2=x^3-5$. Instead: Select different constants and state the complete integral solution sets.
- *catalan-small* (to be made precise): The two orientations of consecutive squares and cubes require different arguments. Instead: Separate $x^2=y^3+1$, with positive nontrivial solution $(3,2)$, from $x^2+1=y^3$.
- *thue* (to be made precise): Finiteness fails for arbitrary binary forms. Instead: Require an irreducible integral binary form of degree at least three, fixed nonzero right side and an approximation exponent strictly below the degree.
- *legendre* (already held): `nt.quadratic.ternary` holds Legendre’s rational conic theorem and `nt.quadratic.three-squares` holds the three-square theorem. Instead: Specify which was intended and cite it.
- *sum-powers* (already held): `ana.gamma.bernoulli` holds Faulhaber’s formula. Instead: Specify an actual Diophantine equation if that is the intended new content.
- *false-local* (to be made precise): The local–global principle depends on the class of equations and the domain. Instead: Give a specific polynomial with roots in every completion and no rational root.
- *false-local* (worth adding): An elementary counterexample avoids elliptic-curve machinery. Instead: Use $(X^2-13)(X^2-17)(X^2-221)$, checking 2, 13 and 17 separately.

# U15 | Equidistribution and exponential sums | nt-equidistribution | nt.equidistribution
Needs: T17, T28, T88.
- **weyl** Weyl's criterion (check held). **van-der-corput** The difference theorem. **polynomials** *two proofs* (Weyl sums; unique ergodicity of skew products). **discrepancy** Erdős–Turán in a version with proof. **roth** The lower bound for the discrepancy. **normal** Almost all numbers are normal; Champernowne. **logarithm** The leading digits. **theta** Estimates for zeta on lines. **three-gaps** The three-distance theorem. **false-logarithm**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *weyl* (already held): `ana.fourier.weyl` holds the criterion and its approximation proof. Instead: Cite it or extend to higher-dimensional tori.
- *van-der-corput* (already held): `ana.fourier.differences` holds the difference theorem and `ana.ergodic.van-der-corput` the Hilbert-space version. Instead: Cite both.
- *polynomials* (already held): `nt.approx.equidistribution` holds the linear case and `ana.fourier.differences` the irrational quadratic monomial. Instead: Prove the general polynomial theorem.
- *polynomials* (to be made precise): Irrationality of the constant coefficient alone is insufficient. Instead: Require an irrational nonconstant coefficient and handle rational higher coefficients by residue classes.
- *polynomials* (same argument): Proving unique ergodicity by applying the very polynomial Weyl-sum estimate repeats the first route. Instead: Establish unique ergodicity independently by Fourier coefficients of invariant measures and induction on the skew shift.
- *discrepancy* (to be made precise): The normalisation and frequency cutoff determine the bound. Instead: State $D_N\le C(1/(H+1)+\sum_{h=1}^H|N^{-1}\sum_{n\le N}e(hx_n)|/h)$ with a proved constant.
- *roth* (hard to certify): The dimension and discrepancy convention are unspecified. Instead: Prove the dyadic orthogonal-function $L^2$ lower bound $c_d(\log N)^{(d-1)/2}/N$ for $d\ge2$.
- *normal* (already held): `prob.limits.normal-numbers` holds simultaneous normality in every base and `x.ana.measure.digits` the single-digit case. Instead: Write Champernowne’s base-specific construction.
- *logarithm* (already held): `x.ana.fourier.first-digit` and `x.nt.approx.leading-digits` hold the powers-of-two applications. Instead: Generalise to a base $b$ and multiplier $a>1$ with irrational $\log_b a$.
- *logarithm* (to be made precise): $\log_b n\bmod1$ is not uniformly distributed in natural density. Instead: Contrast geometric progressions with ordinary integers and logarithmic density.
- *theta* (hard to certify): “Estimates for zeta on lines” specifies neither a theorem nor a route. Instead: Fix the line, exponent, range and exponential-sum lemma before commissioning.

# U16 | The probabilistic method | comb-probabilistic | comb.probabilistic
Needs: T39, V05.
- **local-lemma** *two proofs* (conditional probabilities; Moser–Tardos entropy compression). **alteration** **second-moment** Distinct sums. **van-der-waerden** Bounds from the local lemma. **dependent-choice** **nibble** Only if proved. **janson** **crossing** Crossing lemma (check held). **derandomise** Conditional expectations. **discrepancy** Beck–Fiala and Spencer's bound with chaining only if proved. **false-independent** Pairwise independence suffices.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *local-lemma* (already held): `prob.finite.local-lemma` and `prob.finite.local-lemma.proof` hold the symmetric conditional-probability proof. Instead: Cite them and add the asymmetric theorem or a constructive variant.
- *local-lemma* (to be made precise): Moser–Tardos requires a variable model and a specified resampling algorithm. Instead: State independent underlying variables, event supports, dependency graph and expected resampling bound.
- *alteration* (already held): `comb.graphs.girth.proof` and `prob.graphs.ramsey.proof` already use random selection and deletion. Instead: Extract the general alteration inequality or give a different application.
- *second-moment* (already held): `prob.finite.second-moment` holds the method and `nt.additive.sidon` holds the distinct-pair-sums problem. Instead: Specify distinct subset sums if intended and prove the quantitative variance bound.
- *dependent-choice* (to be made precise): Dependent choice ordinarily denotes a set-theoretic axiom. Instead: Name dependent random choice and give the common-neighbourhood parameters.
- *nibble* (hard to certify): The full near-perfect hypergraph matching theorem needs iterative concentration and codegree estimates. Instead: Isolate a stated one-round lemma and leave the full iteration open until certified.
- *janson* (to be made precise): General dependent events do not satisfy the usual Janson bound. Instead: Specify increasing containment events in a product space and whether $\Delta$ counts ordered pairs.
- *crossing* (already held): not held. Instead: Prove the simple-graph crossing lemma with explicit threshold and constant, assuming or proving the planar edge bound.
- *discrepancy* (hard to certify): Beck–Fiala and Spencer require different hypotheses and machinery. Instead: Separate the $2t-1$ floating-variable proof from Spencer’s partial-colouring theorem for $n$ sets on $n$ points.
- *false-independent* (already held): `prob.finite.false-pairwise` and `prob.concentration.false-pairwise` refute two related independence claims. Instead: Refute the local lemma with pairwise independence specifically.
- *false-independent* (worth adding): A finite-plane witness meets the numerical local-lemma hypothesis. Instead: Use the four lines through zero in $\mathbf F_3^2$, pairwise independent events of probability $1/3$ covering the space with purported $d=0$.

# U17 | Topology in combinatorics | comb-topological | comb.topological
Needs: W10, U06.
- **tucker** Tucker's lemma. **kneser** *two proofs* (Bárány; Greene). **necklace** **ham-sandwich** **chessboard** Only if proved. **matching-fields** **hom-complex** Lovász's bound by the neighbourhood complex. **van-kampen-flores** The nonembedding of a skeleton, one case. **rainbow** Colourful theorem by topology (check held). **false-chromatic**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *tucker* (already held): `geo.discrete.tucker` holds the antipodal sphere version and alternating-simplex proof. Instead: Cite it or prove the ball version with antipodal boundary labels.
- *kneser* (already held): `geo.discrete.kneser` already has Greene’s `geo.discrete.kneser.proof-on-the-sphere` and a sign-vector proof. Instead: Add only Bárány’s Gale-configuration proof for $n\ge2k$, $k\ge1$.
- *necklace* (already held): `geo.discrete.necklace` holds the two-thief theorem. Instead: Extend to more thieves only with the appropriate equivariant argument and divisibility hypotheses.
- *ham-sandwich* (already held): `geo.discrete.ham-sandwich` holds arbitrary dimension and `top.loops.ham-sandwich` the planar case. Instead: Cite both.
- *chessboard* (hard to certify): General chessboard-complex connectivity requires substantial simplicial-topology infrastructure. Instead: State the precise connectivity bound and prove the required nerve or shelling lemma separately.
- *matching-fields* (to be made precise): No theorem or connection to the stated topology is specified. Instead: Identify the matching-field construction and its exact combinatorial conclusion.
- *hom-complex* (to be made precise): The neighbourhood complex and the Hom complex are different constructions. Instead: State $\operatorname{conn}N(G)\ge k\Rightarrow\chi(G)\ge k+3$ for finite loopless graphs and prove any identification used.
- *hom-complex* (hard to certify): The equivariant comparison and connectivity argument are substantial additional developments. Instead: Separate the complex construction, equivariant obstruction and colouring map.
- *van-kampen-flores* (to be made precise): The dimensions of the skeleton and ambient space matter. Instead: Prove nonembedding of the $d$-skeleton of $\Delta^{2d+2}$ in $\mathbb R^{2d}$, starting with $d=1$.
- *rainbow* (already held): `geo.discrete.colourful-caratheodory` holds the theorem by nearest-point exchange. Instead: Attach the topological proof to that statement and name its topological input.
- *false-chromatic* (to be made precise): No refuted assertion is specified. Instead: Refute equality in the neighbourhood-complex bound using a computed example.

# U18 | Combinatorial species | comb-species | comb.species
Needs: T34, T53.
- **species** Functors on finite sets with bijections. **operations** Sum, product, composition, derivative. **trees** Joyal's proof of Cayley's formula (check held). **cycle-index** Pólya's theorem through species. **molecular** **connected** **virtual** The inverse of the species of sets. **dissymmetry** Unrooted trees. **permutations** Permutations and linear orders have equal numbers but are different. **false-isomorphic**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *operations* (to be made precise): Ordinary species composition can have infinitely many empty components. Instead: Require $G[\varnothing]=\varnothing$ for $F\circ G$.
- *trees* (already held): `comb.graphs.cayley.proof-by-functions` already gives Joyal’s functional-digraph bijection. Instead: Cite it and distinguish a label-order-dependent bijection from a natural species isomorphism.
- *cycle-index* (already held): `grp.actions.cycle-index` and `grp.actions.polya-enumeration` hold the group-action versions. Instead: Develop the species cycle-index series and its substitution law.
- *virtual* (to be made precise): The set species has no compositional inverse in the usual reduced species category. Instead: Distinguish the multiplicative inverse of $E$ from the compositional inverse of $E-1$ in completed virtual species.
- *permutations, false-isomorphic* (same argument): Equal cardinalities of permutations and orders already give the proposed counterexample if used twice. Instead: Make one refutation with the transposition fixed-point counts on two labels.
- *dissymmetry* (worth adding): The centre supplies a natural bijection without generating functions. Instead: Pair each noncentral marked vertex or edge with the directed edge towards the centre and account separately for central markings.

# U19 | Proof theory | logic-proof-theory | logic.proof-theory
Needs: T42, W19, T95.
- **sequents** **cut** Cut elimination for predicate logic. **subformula** **interpolation** Craig's theorem from cut-free proofs. **herbrand** **intuitionistic** Disjunction and existence property. **negative** The double negation translation. **gentzen** Consistency of arithmetic by induction up to ε₀. **speed-up** **false-definability** Beth's theorem and its limits.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *cut* (hard to certify): Full predicate cut elimination needs derivation syntax, substitution, eigenvariable renaming and a terminating reduction measure. Instead: Commission the structural lemmas and principal reductions separately before the general certificate.
- *subformula* (to be made precise): Predicate cut-free proofs can contain term instances absent literally from the conclusion. Instead: State the subformula property modulo substitution and any equality rules.
- *interpolation* (to be made precise): A naive induction on a single implication does not survive all sequent rules. Instead: Prove Maehara’s partitioned-sequent lemma with vocabulary and eigenvariable conditions.
- *herbrand* (to be made precise): Arbitrary first-order sentences do not directly yield finite disjunctions of ground instances. Instead: State a prenex existential version with a nonempty ground-term universe or give the Skolemisation reduction.
- *intuitionistic* (already held): `logic.lambda.disjunction` holds the propositional disjunction property. Instead: Extend to closed first-order theorems and specify the language and witness-term convention for existence.
- *negative* (already held): `logic.lambda.glivenko` and `logic.lambda.glivenko.proof-by-translation` hold the propositional double-negation result. Instead: Give the recursive Gödel–Gentzen translation for predicate logic.
- *gentzen* (to be made precise): Transfinite induction up to $\varepsilon_0$ requires a specified external metatheory and induction principle. Instead: State a relative consistency result with explicit ordinal notations and reduction measure.
- *gentzen* (hard to certify): The pinned library lacks a ready formalisation of Gentzen’s arithmetic reduction. Instead: Commission ordinal assignment, reduction and well-foundedness as separate developments.
- *speed-up* (to be made precise): Proof speed-up has no meaning without calculi, size measure and comparison function. Instead: Name one precise theorem with its encoding and bound.
- *false-definability* (to be made precise): Beth’s theorem affirms implicit-to-explicit definability in classical first-order logic. Instead: Refute the finite-structure analogue and give its counterexample separately.

# U20 | Degrees of unsolvability | logic-degrees | logic.degrees
Needs: T41.
- **reducibility** **jump** **hierarchy** Post's theorem. **kleene-post** Incomparable degrees. **friedberg-muchnik** Finite injury. **simple** Simple sets. **low-basis** **minimal** Only if proved. **pi-one** Trees without computable paths. **randomness** Martin-Löf's universal test. **false-degrees**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *simple* (already held): `logic.diagonal.simple-set` already constructs a simple c.e. set. Instead: Cite it or prove a stronger property.
- *jump* (already held): `logic.diagonal.halting` and `logic.diagonal.halting-listable` hold the ordinary halting-set case. Instead: Develop uniform oracle enumeration and the strict relativised jump.
- *hierarchy* (to be made precise): Post’s theorem requires careful indexing and relativisation. Instead: State $\Sigma^0_{n+1}$ as c.e. in $0^{(n)}$ and $\Delta^0_{n+1}$ as computable in $0^{(n)}$.
- *friedberg-muchnik* (hard to certify): The pinned Turing-degree API does not supply finite-injury priority machinery. Instead: Develop bounded oracle computations, use preservation, restraints and stabilisation separately.
- *low-basis, minimal* (hard to certify): Effective closed classes, jump control and splitting-tree constructions require substantial new infrastructure. Instead: Separate the low-basis theorem from the minimal-degree construction and specify the latter’s nonzero requirement.
- *pi-one* (to be made precise): Infinite trees need not have paths without finite branching. Instead: Construct an infinite computable binary tree with no computable path.
- *pi-one* (worth adding): `logic.diagonal.inseparable` supplies an elementary route. Instead: Take finite separators respecting all enumerations seen by their length and show every path separates the inseparable sets.
- *randomness* (to be made precise): Enumerating arbitrary effectively open sequences does not enforce the measure bounds. Instead: Uniformly truncate enumerated tests and shift indices before taking their union.
- *false-degrees* (to be made precise): The proposed false claim is unspecified. Instead: Refute linear ordering of Turing degrees using the incomparable pair.

# U21 | Infinitesimals and ultraproducts | logic-nonstandard | logic.nonstandard
Needs: T42, V17.
- **ultraproduct** Łoś (check held). **transfer** **standard-part** **continuity** Limits and continuity with infinitesimals. **compactness** Robinson's criterion. **peano** Peano's existence theorem. **loeb** Loeb measure. **ramsey** Ramsey's theorem with a nonstandard number. **arrow** Ultrafilters and Arrow's theorem (check held). **banach-limit** **false-internal**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *ultraproduct* (already held): `logic.models.los` holds Łoś’s theorem and its formula induction. Instead: Cite it.
- *transfer* (already held): `logic.models.los` gives diagonal elementarity and `logic.types.ultrapower` gives countable saturation in its stated setting. Instead: Specialise to the hyperreal structure and distinguish transfer from saturation.
- *transfer* (to be made precise): Transfer does not apply unrestrictedly to external predicates or sets. Instead: Specify the first-order language and internal parameters.
- *standard-part* (to be made precise): Infinite hyperreals lack real standard parts. Instead: Restrict to finite hyperreals and prove uniqueness and the infinitesimal kernel.
- *compactness* (to be made precise): Robinson’s criterion needs sufficient enlargement or saturation for the space under consideration. Instead: State the metric sequential version for a nonprincipal ultrapower or specify the saturation cardinal.
- *peano* (already held): `ana.contract.peano` already has delay and fixed-point proofs. Instead: Attach a hyperfinite Euler-polygon proof with a justified standard-part passage.
- *loeb* (hard to certify): Standard parts of internal probabilities do not by themselves define a complete countably additive measure. Instead: Prove the premeasure using saturation and then perform measure extension and completion.
- *arrow* (already held): `comb.choices.arrow.proof-by-decisive-sets` already gives the ultrafilter proof for finite electorates. Instead: Extend to arbitrary electorates and distinguish principal from free ultrafilters.
- *banach-limit* (already held): `ana.duality.banach-limit` holds the theorem for sequences and a more general invariant mean. Instead: Attach the hyperfinite Cesàro-average proof to the held statement.
- *false-internal* (worth adding): Overspill gives a direct instructive witness. Instead: Show that the standard naturals inside ${}^*\mathbb N$ cannot be internal.

# U22 | Simplicial sets and Kan extensions | cat-simplicial | cat.simplicial
Needs: T53, W22, W11.
- **simplicial-set** **realisation** Nerve and realisation adjunction. **kan-extension** Pointwise formula. **density** The co-Yoneda theorem (check held). **nerve** Nerves of categories and the inner horn condition. **kan-complex** Groupoids. **homotopy** Homotopy groups of a Kan complex, the first one. **quillen-a** Only if proved. **dold-kan** **false-horn**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *realisation* (to be made precise): The ordinary category nerve and geometric realisation are not adjoint to each other. Instead: Separate categorification $\dashv$ nerve from geometric realisation $\dashv$ singular complex.
- *kan-extension* (already held): `cat.adjunction.kan` holds the pointwise left Kan extension formula. Instead: Cite it and add the right-hand limit formula if needed.
- *density* (already held): `cat.adjunction.density` holds presheaf density by the category of elements and `cat.adjunction.cocompletion` its universal application. Instead: Give the coend formulation and prove its equivalence to the held colimit.
- *nerve* (to be made precise): Existence of inner horn fillers characterises a quasicategory. Instead: Require unique fillers for every inner horn to characterise ordinary nerves.
- *kan-complex* (to be made precise): Arbitrary Kan complexes need not be nerves of groupoids. Instead: Prove that a category’s nerve is Kan exactly when the category is a groupoid.
- *homotopy* (to be made precise): The first homotopy group requires a base vertex. Instead: Construct $\pi_1(X,x)$ and prove composition is independent of fillers and representatives.
- *quillen-a* (hard to certify): Contractible comma-category nerves require a substantial homotopy-theoretic comparison argument. Instead: State the comma orientation explicitly and isolate the bisimplicial or fibre argument before promising certification.
- *dold-kan* (hard to certify): Mathlib has the equivalence, but citing it would bypass the commissioned proof. Instead: Assemble the normalisation, decomposition and inverse maps from separately justified intermediate results.
- *false-horn* (worth adding): A composable pair in a poset distinguishes inner from outer horns. Instead: Exhibit the missing inverse horn in the nerve of $[1]$.

# U23 | Stochastic processes in continuous time | prob-processes | prob.processes
Needs: V06, W05.
- **poisson** The Poisson process, *two proofs* of its characterisation. **thinning** **renewal** The elementary renewal theorem and Blackwell for lattices. **branching** Galton–Watson extinction and the critical case. **markov** Continuous-time chains and generators. **queue** M/M/1. **ito** The Itô integral. **ito-formula** **girsanov** Only the constant drift. **dirichlet** Harmonic functions by Brownian motion (check held). **false-inspection** The waiting time paradox.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *poisson* (to be made precise): “Characterisation” does not specify which hypotheses are equivalent. Instead: Fix rate $\lambda>0$, initial value zero and counting-path conventions, then relate independent stationary Poisson increments to iid exponential interarrivals.
- *poisson* (same argument): Two derivations using the same convolution of exponential waiting times would repeat one argument. Instead: Use holding-time memorylessness for one route and conditional uniform order statistics for the other.
- *thinning* (to be made precise): Poisson thinning requires independent marks independent of the original process. Instead: State constant retention probability and prove independence of retained and discarded processes.
- *renewal* (to be made precise): Lattice Blackwell limits depend on maximal span and the sampling convention. Instead: For positive integer interarrivals of span one and finite mean $\mu$, prove $u_n\to1/\mu$ and rescale for general span.
- *branching* (already held): `prob.finite.galton-watson` holds extinction, including critical extinction, for bounded offspring with $p_1\ne1$. Instead: Extend to unbounded offspring or prove critical survival asymptotics under finite positive variance.
- *markov* (to be made precise): A general countable-state generator need not determine a unique conservative chain. Instead: Begin with finite state spaces or impose and prove nonexplosion.
- *queue* (to be made precise): M/M/1 has a stationary probability distribution only for $\lambda<\mu$. Instead: Give the geometric equilibrium and separate the critical and transient regimes.
- *ito* (hard to certify): The pinned Brownian-motion library lacks a ready Itô integration development. Instead: Build predictable step integrals, isometry, density and $L^2$ extension separately.
- *ito-formula* (hard to certify): `prob.brownian.quadratic` alone does not justify weighted quadratic variation and Taylor remainders. Instead: Prove a bounded-derivative finite-horizon version with all convergence lemmas.
- *girsanov* (to be made precise): Constant-drift Brownian laws are singular on the infinite horizon. Instead: Work on $[0,T]$ with density $\exp(\theta B_T-\theta^2T/2)$ and transformed motion $B_t-\theta t$.
- *dirichlet* (already held): `prob.brownian.dirichlet` in W05 holds the exit representation for an existing harmonic function. Instead: Prove existence from boundary data on a ball or a suitably regular domain.
- *false-inspection* (to be made precise): Exponential interarrivals have memoryless residual lifetime. Instead: Distinguish the length-biased containing interval from the remaining wait and specify the observation scheme.
- *girsanov* (worth adding): Constant drift admits a direct proof independent of stochastic integration. Instead: Tilt the joint Gaussian increment density on a finite partition and extend through cylinder events.

# U24 | Quantum mechanics in finite dimension | ana-quantum | ana.quantum
Needs: T07, T72.
- **state** States, measurements, density matrices. **uncertainty** Robertson's inequality. **bell** The CHSH inequality and its violation. **tsirelson** **no-cloning** **schmidt** The Schmidt decomposition. **teleportation** **kochen-specker** By the 18 vectors of Cabello. **kraus** Stinespring and Kraus forms. **peres** Partial transpose; sufficient for two times two only quoted. **deutsch-jozsa** **grover** **false-marginal**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *state* (to be made precise): States, observables and measurement instruments are distinct notions. Instead: Specify finite complex Hilbert spaces, positive trace-one operators, POVMs and any post-measurement rule separately.
- *uncertainty* (to be made precise): Robertson’s bound concerns standard deviations in the same state. Instead: State $\Delta_\rho A\,\Delta_\rho B\ge|\operatorname{tr}(\rho[A,B])|/2$ for self-adjoint observables.
- *bell* (to be made precise): The classical CHSH bound requires locality and a common hidden-variable distribution. Instead: State binary outcomes and derive the bound 2 before exhibiting the quantum value $2\sqrt2$.
- *tsirelson* (to be made precise): Arbitrary unbounded-norm observables invalidate the claimed bound. Instead: Require self-adjoint contractions with commuting opposite parties or dichotomic tensor-factor observables.
- *no-cloning* (to be made precise): Orthogonal families can be cloned. Instead: Exclude a universal fixed-blank isometry by comparing two distinct nonorthogonal rays.
- *schmidt* (already held): `lin.svd.existence` supplies the complex matrix decomposition. Instead: Prove the tensor identification, reduced-state spectra and Schmidt-rank conclusions.
- *teleportation* (to be made precise): A bare circuit identity omits the classical communication and conditional correction. Instead: Specify the shared Bell pair, two classical bits and recovery for inputs entangled with a reference.
- *kochen-specker* (to be made precise): Cabello’s 18-vector parity argument is four-dimensional. Instead: Supply nine orthogonal tetrads, each ray occurring twice, and rule out context-independent one-per-basis assignments.
- *kraus* (to be made precise): Complete positivity alone does not imply a trace-preserving channel or isometric dilation. Instead: Separate CP maps from channels and derive $\sum_iK_i^\dagger K_i=I$ precisely for trace preservation.
- *peres* (to be made precise): Positivity under partial transpose is not sufficient in arbitrary dimensions. Instead: Prove necessity generally and quote sufficiency for $2\times2$ and $2\times3$ only.
- *deutsch-jozsa* (to be made precise): The exact decision guarantee depends on the promise and oracle model. Instead: Specify constant versus balanced Boolean functions, $n\ge1$, and the query convention.
- *grover* (to be made precise): A rounded iteration count does not generally give certainty. Instead: For $0<M<N$ prove success probability $\sin^2((2r+1)\arcsin\sqrt{M/N})$ and treat $M=0,N$ separately.
- *false-marginal* (worth adding): Equal reduced states need not determine a joint state. Instead: Compare two orthogonal Bell states with both marginals $I/2$.
