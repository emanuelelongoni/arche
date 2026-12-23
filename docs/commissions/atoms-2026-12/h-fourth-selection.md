# Fourth selection

Selected by Opus 5.6 on 23 December 2026, after the first 97 families were written. It fills fields in which the library held little or nothing. The families are numbered W01 to W28. The rules are those of the [README](README.md). Corrections found by GPT-6.3 Astra stand under each family and replace the text above them.

# W01 | The Fourier transform on the line | ana-transform | ana.transform
Needs: T28, T82.
- **schwartz** Rapidly decreasing smooth functions on $\mathbb R$; the transform $\hat f(\xi)=\int f(x)e^{-2\pi ix\xi}dx$ exchanges derivative and multiplication. **gauss** $e^{-\pi x^2}$ is fixed. **inversion** On Schwartz functions, *proofs:* (a) by Gaussian averages; (b) every linear map commuting with $x$ and $d/dx$ is a scalar. **plancherel** Extension to $L^2(\mathbb R)$. **riemann-lebesgue** for $L^1$. **convolution** **poisson** Summation for Schwartz functions, *proof* by periodisation. **sampling** Whittaker–Shannon for $L^2$ functions with transform supported in $[-\frac12,\frac12]$. **heat** The heat kernel solves the heat equation for bounded continuous initial values. **hermite** Hermite functions: eigenvectors, orthonormal basis of $L^2(\mathbb R)$. **false-surjective** The transform $L^1\to C_0$ is not onto.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *gauss, poisson* (already held): `ana.gamma.theta.proof` proves the Gaussian transform and Gaussian summation by periodisation, also `nt.modforms.theta-lattices.proof`. Instead: Extract the former result and generalise the latter to Schwartz functions.
- *riemann-lebesgue* (already held): `ana.fourier.riemann-lebesgue` handles continuous functions on compact intervals. Instead: Extend by $L^1$ approximation.
- *heat* (already held): `ana.pde.heat-kernel` already proves the stronger $n$-dimensional statement. Instead: Cite it or add a genuinely Fourier-based proof there.
- *inversion (b)* (to be made precise): The commutant assertion needs a specified domain and does not alone identify the inverse. Instead: On Schwartz space prove divisibility by $x-a$ for functions vanishing at $a$, apply the commutant lemma to reflection composed with $\mathcal F^2$, and evaluate on the Gaussian.
- *sampling* (to be made precise): Point evaluation is undefined on $L^2$ classes. Instead: Use the canonical continuous representative and specify $L^2$ and uniform convergence.
- *hermite* (to be made precise): The usual unscaled Hermite functions use a different Fourier normalisation. Instead: Use the orthonormal dilation by $\sqrt{2\pi}$, with eigenvalues $(-i)^n$.
- *hermite* (worth adding): Completeness deserves its own argument. Instead: Orthogonality to every polynomial times the Gaussian makes every derivative of an entire Fourier transform vanish.

# W02 | Distributions | ana-distributions | ana.distributions
Needs: W01.
- **definition** Continuous linear functionals on test functions; derivative; functions as distributions. **order** Distributions of finite order on compact sets. **point-support** Support $\{0\}$ means a finite combination of derivatives of $\delta$. **constant** On an interval $T'=0$ only for constants; primitives exist. **limits** Pointwise limits of distributions are distributions. **principal-value** $\operatorname{pv}\frac1x$ and $\frac1{x\pm i0}$. **fundamental** Fundamental solutions of the Laplacian in $\mathbb R^2,\mathbb R^3$ and of constant-coefficient ordinary operators. **weyl** Weak harmonic functions are smooth. **false-product** No associative product extends that of smooth functions with distributions (Schwartz: $x,\delta,\operatorname{pv}\frac1x$).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *definition, order* (to be made precise): Neither the test-function topology nor the meaning of order is specified. Instead: Use $C_c^\infty(U)$ with its LF topology, locally integrable functions, and a separate finite derivative bound for each compact support set.
- *point-support* (to be made precise): The zero combination has empty support. Instead: State support contained in $\{0\}$, or require a nonzero combination.
- *limits* (to be made precise): Pointwise convergence of arbitrary nets need not preserve continuity. Instead: State sequential convergence and apply uniform boundedness on each fixed-support Fréchet space.
- *fundamental* (to be made precise): The zero ordinary differential operator has no fundamental solution. Instead: Require a nonzero polynomial in $D$ and fix the sign convention for $\Delta$.
- *weyl* (already held): `ana.pde.weyl-lemma` proves the locally integrable case. Instead: Cite it and extend to arbitrary distributional solutions.
- *false-product* (to be made precise): Associativity alone does not specify which products must agree. Instead: Require a bilinear associative product on distributions agreeing on both sides with multiplication by smooth functions.
- *point-support, limits, weyl* (hard to certify): The pinned distribution library lacks the full chain of fixed-support estimates, jet decomposition and harmonic regularisation. Instead: Commission these auxiliary results separately before the general theorems.

# W03 | Calculus of variations | ana-variations | ana.variations
Needs: T26, T84.
- **lemma** Fundamental lemma and du Bois-Reymond. **euler-lagrange** For $C^1$ minimisers of $\int L(t,x,x')dt$ with $C^1$ Lagrangian. **conserved** Energy if $L$ does not depend on $t$; Noether's theorem for one-parameter groups. **brachistochrone** The cycloid is the unique minimiser, proof by a calibration or convexity after a change of variables. **catenary** **convex** Convex $L$: solutions of the equation are global minimisers. **second-variation** Legendre's necessary condition; Jacobi's conjugate points for quadratic functionals. **direct** Existence for coercive convex $L$ in $H^1$ by weak compactness. **isoperimetric** Lagrange multipliers for an integral constraint. **false-attained** Weierstrass: $\int_{-1}^1t^2x'^2dt$ has no minimiser. **false-smooth** $\int(x'^2-1)^2$: infimum attained by broken lines only.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T26 is contraction theory and T84 elliptic functions. Instead: Use T23, T71, T72 and T82 for differentiation, ODEs, weak compactness and integration.
- *euler-lagrange* (already held): `geo.surfaces.geodesics` already treats constant-speed length minimisers on a surface. Instead: Cite this special case and prove the general first-variation theorem.
- *euler-lagrange, conserved* (to be made precise): A $C^1$ minimiser need not be $C^2$, and arbitrary stationary curves need not conserve energy at this regularity. Instead: State $L_v$ is $C^1$ along the minimiser, prove energy by time variations, and specify the action-preserving symmetry.
- *brachistochrone* (to be made precise): The admissible curves and endpoint geometry determine uniqueness, and the initial cycloidal tangent is vertical. Instead: Specify separated endpoints with positive downward displacement, admissible absolutely continuous graphs of finite travel time, and uniqueness of the graph.
- *catenary* (to be made precise): A stationary catenary need not minimise surface area globally. Instead: Specify the hanging-chain problem with fixed length, or distinguish stationary catenoids from minimising ones.
- *convex, direct* (to be made precise): Convexity in velocity alone does not imply global minimality, and coercivity alone does not supply weak lower semicontinuity. Instead: Require joint convexity for sufficiency, and a proper weakly lower semicontinuous coercive functional on a nonempty weakly closed admissible set for existence.
- *direct* (already held): `ana.hilbert.weak` supplies weak subsequential compactness. Instead: Cite it and prove the functional-specific hypotheses.
- *second-variation, isoperimetric* (to be made precise): Second derivatives, the strengthened Legendre hypothesis and constraint regularity are missing. Instead: Require $C^2$ data, positive leading coefficient for the regular Jacobi criterion, and a nonzero constraint differential for normal multipliers.
- *false-attained* (to be made precise): Constants minimise the displayed functional. Instead: Impose $x(-1)=-1,\ x(1)=1$ in $H^1$, and concentrate the transition near zero.
- *false-smooth* (to be made precise): Arbitrary measurable switches between slopes $1$ and $-1$ also minimise. Instead: Impose equal endpoint values and characterise minimisers by $|x'|=1$ almost everywhere, with no $C^1$ minimiser.
- *brachistochrone, direct, second-variation* (hard to certify): Singular-endpoint calibration, Sobolev traces and the Jacobi index argument require substantial separate infrastructure. Instead: Split these from elementary first variations and certify each underlying theorem.

# W04 | Mechanics and symplectic maps | geo-mechanics | geo.mechanics
Needs: W03, T81.
- **hamilton** Legendre transform for uniformly convex smooth $L$; equivalence with Hamilton's equations. **symplectic** Linear symplectic maps: determinant 1, eigenvalues in pairs. **flow** The flow of a Hamiltonian preserves $\omega=\sum dp_i\wedge dq_i$ and so the volume. **poisson-bracket** Jacobi identity; conserved quantities. **kepler** The three laws from an inverse square force, *proofs:* (a) by the Laplace–Runge–Lenz vector; (b) Hamilton's velocity circle. **oscillators** Action and angle for coupled harmonic oscillators; dense orbits on tori. **averages** Virial theorem for bounded motions. **pendulum** Period by elliptic integral. **rigid** Euler's equations; stability of rotation about the longest and shortest axes and instability about the middle one. **false-hamiltonian** Not every volume-preserving linear map of $\mathbb R^4$ is symplectic.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *kepler (a)* (already held): `ana.ode.kepler` and `ana.ode.kepler.proof` give all three laws by the conserved eccentricity vector. Instead: Retain that statement and its $E<0,\ L\ne0$ hypotheses.
- *kepler (b)* (same argument): The velocity-circle centre is the rotated and rescaled Runge–Lenz vector. Instead: Make the second proof genuinely geometric by constructing the hodograph and deriving the ellipse independently, or use Binet's equation.
- *pendulum* (already held): `x.ana.elliptic.pendulum` and `x.ana.elliptic.pendulum.solution` give the elliptic period, with `ana.ode.eg-pendulum` treating energy. Instead: Cite them or extend to rotations and separatrix asymptotics.
- *hamilton, flow* (to be made precise): Uniform convexity must concern velocities, and a smooth Hamiltonian need not have a complete flow. Instead: Use a full Euclidean velocity fibre with uniformly positive velocity Hessian and assert preservation wherever the flow exists.
- *symplectic* (to be made precise): Eigenvalue pairing needs its field and multiplicities. Instead: State reciprocal pairing over $\mathbb C$ with algebraic multiplicities, conjugate pairing for real matrices and even multiplicity at $\pm1$.
- *oscillators* (to be made precise): Resonances and zero-amplitude modes prevent density on the full torus. Instead: Assume positive definite quadratic energy and rational independence of active frequencies, or describe the orbit closure subtorus.
- *oscillators* (already held): `nt.approx.kronecker` treats the irrational circle rotation underlying the two-frequency case. Instead: Cite it and establish the multidimensional criterion.
- *averages* (to be made precise): Bounded position alone does not justify discarding the virial boundary term or guarantee separate averages. Instead: Require $q\cdot p=o(T)$ at time $T$ and state the averaged difference tends to zero.
- *rigid* (to be made precise): Repeated moments invalidate the middle-axis classification. Instead: Require three distinct principal moments and specify stability in body angular momentum for nonzero steady rotations.
- *flow, rigid* (hard to certify): Smooth dependence of Hamiltonian flows and nonlinear instability require more than the existing elementary ODE atoms. Instead: Separate the variational flow equation and a rigorous instability argument.
- *symplectic* (worth adding): Determinant one is especially transparent through exterior algebra. Instead: Take the top exterior power of the preserved two-form.

# W05 | Brownian motion | prob-brownian | prob.brownian
Needs: T34, T30, T82.
- **definition** Gaussian vectors; Brownian motion on $[0,1]$. **levy** Construction by the Schauder basis, almost surely uniformly convergent. **scaling** Scaling, time inversion. **rough** Almost surely nowhere differentiable (Paley–Wiener–Zygmund). **quadratic** Quadratic variation along dyadic partitions. **markov** Markov property; Blumenthal's 0–1 law. **reflection** Reflection principle, law of the maximum. **zeros** The zero set is almost surely closed, of measure 0 and without isolated points. **arcsine** Last zero in $[0,1]$. **exit** Exit probabilities and expected exit time of an interval by martingales. **dirichlet** Brownian motion in a disc solves the Dirichlet problem. **recurrence** Planar motion comes close to every point but misses a given one; in three dimensions it tends to infinity. **false-lipschitz**.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs, definition* (to be made precise): T34 is generating functions, and a process on $[0,1]$ cannot support the stated time inversion, unrestricted exit or recurrence results. Instead: Use T39, T77 and T82, then construct motion on $[0,\infty)$ and independent-coordinate versions.
- *markov, reflection* (to be made precise): Deterministic-time Markov alone does not justify reflection at a hitting time. Instead: Specify the natural filtration and prove strong Markov or a dyadic stopping-time approximation.
- *exit, dirichlet* (to be made precise): Unbounded stopping needs justification, and boundary data are unspecified. Instead: Start inside a bounded interval or disc, assume continuous boundary data, and prove the required stopping limits.
- *dirichlet* (already held): `ana.pde.poisson-ball` gives the analytic solution. Instead: Prove its equality with Brownian exit expectation.
- *recurrence* (to be made precise): A motion hits its starting point at time zero. Instead: For each fixed point assert almost surely no hit at positive times, alongside simultaneous visits to every open ball arbitrarily late.
- *levy, rough, reflection, arcsine* (hard to certify): The pin has real Brownian process definitions and Gaussian laws but lacks this complete Schauder construction and stopping-time development. Instead: Separate construction, path regularity and stopping-time theory.
- *dirichlet, recurrence* (hard to certify): Multidimensional Brownian exit laws and harmonic martingales are major missing prerequisites. Instead: Establish stopped harmonic martingales on bounded annuli before the recurrence and Dirichlet applications.
- *arcsine* (worth adding): The last-zero law has an elementary route. Instead: Condition on $B_t$, apply reflection to the remaining interval, and evaluate a planar Gaussian angle.

# W06 | Percolation | prob-percolation | prob.percolation
Needs: T34, T61.
- **definition** Bond percolation on an infinite connected locally finite graph; critical value by coupling. **bounds** $\frac13\le p_c(\mathbb Z^2)\le\frac23$ by paths and contours. **tree** $p_c=\frac1d$ on the tree with $d$ children. **zero-one** An infinite cluster has probability 0 or 1. **harris** Harris's inequality for increasing events, by induction on edges. **uniqueness** Burton–Keane on $\mathbb Z^d$. **russo** Russo's formula. **duality** Crossing a square: probability $\frac12$ at $p=\frac12$ by self-duality. **harris-theorem** No infinite cluster on $\mathbb Z^2$ at $p=\frac12$ (Zhang's argument). **hex** **false-line** $p_c(\mathbb Z)=1$. **false-many** On a tree there can be infinitely many infinite clusters.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T34 is generating functions. Instead: Use T37, T39, T77 and T82 for graphs, probability and countable products.
- *tree, false-many* (to be made precise): The branching parameter and supercritical range matter. Instead: Require integer $d\ge1$ for $p_c=1/d$, and $d\ge2,\ 1/d<p<1$ for infinitely many infinite clusters almost surely.
- *tree* (already held): `prob.finite.galton-watson` gives the extinction criterion. Instead: Apply it to binomial offspring and handle the deterministic line separately.
- *zero-one* (to be made precise): The origin belonging to an infinite cluster need not have probability zero or one. Instead: State existence somewhere, invariant under finite edge changes.
- *zero-one* (already held): `prob.limits.zero-one` gives the tail-event theorem. Instead: Prove the finite-modification invariance and cite it.
- *harris, russo* (to be made precise): Edge induction proves the finite case only, and Russo's formula needs convergence hypotheses on infinitely many edges. Instead: Prove Harris first for cylinders and pass by conditional approximation, and state Russo for finite increasing events.
- *duality* (to be made precise): An ordinary finite square lattice box is not exactly self-dual with free boundaries. Instead: Use the horizontal crossing of $[0,n+1]\times[0,n]\cap\mathbb Z^2$ and its rotated complementary dual crossing.
- *harris-theorem* (to be made precise): Self-duality and uniqueness alone do not rule out coexistence without a planar separation argument. Instead: Include Zhang's four alternating arms argument, positive association and uniqueness for both lattices.
- *uniqueness, harris-theorem* (hard to certify): Burton–Keane encounter-point counting and planar primal-dual separation lack ready infrastructure. Instead: Split finite energy, translation ergodicity, boundary counting and planar separation into separate results.
- *bounds* (worth adding): A direct contour sum near $2/3$ need not be below one. Instead: Force a large box open and bound the remaining long surrounding contours for each $p>2/3$.

# W07 | Random graphs | prob-graphs | prob.graphs
Needs: T35, T34.
- **model** $G(n,p)$; thresholds for monotone properties exist (Bollobás–Thomason). **triangles** Threshold $\frac1n$ by second moments. **subgraphs** Balanced graphs. **isolated** Poisson limit of the number of isolated vertices at $p=\frac{\log n+c}n$. **connected** Connectivity threshold. **giant** Largest component for $p=\frac cn$, $c<1$ logarithmic, $c>1$ linear, *proof* by exploration. **chromatic** Concentration of the chromatic number by martingales. **clique** Two-point concentration of the clique number for $p=\frac12$ (upper and lower bound along the usual exceptional set). **girth** (check held) **alteration** Lower bounds for off-diagonal Ramsey numbers. **false-expectation** A large expectation does not force existence with probability near 1.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T34 is generating functions. Instead: Use T37, T39 and T77 alongside T35.
- *model* (to be made precise): Constant monotone properties have no nontrivial threshold. Instead: Require nontrivial increasing properties and define the multiplicative threshold convention.
- *subgraphs* (to be made precise): The threshold depends on the densest subgraph, not necessarily the whole graph. Instead: For fixed $H$ with an edge use $n^{-1/m(H)}$, where $m(H)=\max_{J\subseteq H,v(J)>0}e(J)/v(J)$.
- *giant* (to be made precise): At $c=0$ the largest component has size one. Instead: Require fixed $0<c<1$ or $c>1$, and specify the high-probability conclusions.
- *clique* (to be made precise): Two-point concentration is an all-$n$ asymptotic statement. Instead: Give the exact pair and rounding convention, with exceptional subsequences reserved for finer one-point or limiting-law claims.
- *girth* (already held): `comb.graphs.girth` and `comb.graphs.girth.proof` already give high girth and high chromatic number by random deletion. Instead: Cite them or commission the limiting law of short cycles instead.
- *chromatic* (already held): `prob.finite.azuma` gives the concentration inequality. Instead: Add the vertex-exposure martingale and its bounded differences.
- *giant, clique* (hard to certify): Uniform exploration-process control and the sharp overlap estimates for growing cliques are substantial independent developments. Instead: Commission the exploration bounds and clique second-moment estimates explicitly.
- *isolated* (worth adding): Factorial moments avoid an independence approximation. Instead: Count ordered isolated $k$-tuples exactly and prove convergence to $\operatorname{Poisson}(e^{-c})$.

# W08 | Surfaces up to homeomorphism | top-surfaces | top.surfaces
Needs: T31, T75.
- **words** Polygons with paired edges; every connected closed triangulated surface is one. **classification** Normal forms: sphere, $g$ handles, $k$ crosscaps. **handle-crosscap** Three crosscaps are a handle and a crosscap. **euler** The Euler characteristic and orientability decide. **group** Fundamental groups and their abelianisations. **coverings** Euler characteristic of coverings; the orientable double covering. **maps** Heawood's bound for $\chi\le0$. **regular** Regular maps: finitely many on each surface with $\chi<0$, Hurwitz's bound 84(g−1) for the rotation group of a map. **false-klein** The Klein bottle is not a torus, though both have $\chi=0$. All homeomorphism statements for triangulated surfaces with the combinatorial equivalence made explicit.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *words, euler* (already held): `comb.graphs.maps`, `comb.graphs.genus` and `top.simplicial.euler` hold orientable permutation maps, their numerical genus and simplicial Euler characteristic. Instead: Add polygon realisation, nonorientable identifications and classification invariance.
- *group, coverings* (already held): `top.coverings.examples` gives the torus and projective-space groups and sphere double covers. Instead: Extend to arbitrary surface presentations and the orientation cover.
- *false-klein* (already held): `grp.free.eg-z2-and-klein-bottle-group` gives the relevant algebraic distinction. Instead: Identify the two fundamental groups geometrically and cite the example.
- *words, classification* (to be made precise): Arbitrary edge pairings require explicit manifold checks and polygon moves do not automatically certify homeomorphism. Instead: Specify vertex links, admissible moves and their geometric realisations, with sphere $g=0$ and nonorientable $k\ge1$.
- *coverings, maps* (to be made precise): Euler multiplicativity needs finite degree, and Heawood's bound concerns simple embedded graphs. Instead: State finite-sheeted coverings and the integer upper bound $\lfloor(7+\sqrt{49-24\chi})/2\rfloor$.
- *regular* (to be made precise): The Hurwitz expression uses orientable genus and orientation-preserving automorphisms. Instead: Require a connected orientable cellular map with $g\ge2$, and state the nonorientable version separately.
- *classification, euler, group* (hard to certify): Polygon rewriting alone cannot certify topological classification or the fundamental-group presentation. Instead: Separate PL realisation, invariance under arbitrary homeomorphisms and the required van Kampen argument.
- *regular* (worth adding): The bound has a short combinatorial proof. Instead: Count darts for type $\{p,q\}$ and minimise the positive deficit $1-2/p-2/q$ at $\{3,7\}$.

# W09 | Morse theory | top-morse | top.morse
Needs: T75, T26.
- **lemma** Morse's lemma for smooth functions near a nondegenerate critical point. **generic** Almost every linear perturbation of a smooth function on an open set has only nondegenerate critical points (Sard for maps between spaces of equal dimension proved). **discrete** Forman's discrete Morse functions and gradient matchings. **collapse** A complex collapses between critical values. **inequalities** Weak and strong Morse inequalities over a field. **acyclic** Matchings and acyclicity. **perfect** Optimal matchings on spheres and tori. **mountain** Peaks, passes and pits on a triangulated closed surface: $\#\text{peaks}-\#\text{passes}+\#\text{pits}=\chi$. **reeb** A closed combinatorial surface with two critical cells is a sphere. **false-minimal** The dunce hat is contractible but not collapsible.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T26 is contraction theory. Instead: Add T23 and the inverse-function and multivariable differentiation prerequisites.
- *collapse, inequalities* (to be made precise): Smooth and discrete Morse assertions are conflated. Instead: Specify finite simplicial complexes, Forman sublevel subcomplexes and intervals containing no critical value, and distinguish smooth Morse inequalities if intended.
- *collapse* (already held): `top.simplicial.collapse` gives elementary collapse and homology preservation. Instead: Prove the ordered sequence of free-face removals.
- *perfect* (to be made precise): Arbitrary triangulated higher-dimensional spheres need not admit perfect discrete Morse functions. Instead: Give explicit triangulations, or restrict the universal assertion to triangulated closed surfaces.
- *mountain* (to be made precise): A degenerate saddle can contribute more than one pass. Instead: Count index-one critical cells, or weight a vertex with $r$ lower-link components by $r-1$.
- *mountain* (already held): `top.simplicial.euler` supplies Euler's alternating count. Instead: Show that matched pairs cancel.
- *false-minimal* (to be made precise): The negative claim requires an actual finite simplicial model, not just the usual one-face quotient. Instead: Exhibit a triangulation, prove contractibility and show there is no free face.
- *generic, false-minimal* (hard to certify): Equal-dimensional Sard and the geometric contractibility of a triangulated dunce hat need substantial independent proofs. Instead: Split the critical-image measure estimate and explicit simplicial realisation from the applications.
- *inequalities* (worth adding): Acyclic matching gives a direct algebraic proof. Instead: Cancel matched boundary pivots and read the strong inequalities from ranks of the remaining differentials.

# W10 | Cohomology of simplicial complexes | top-cohomology | top.cohomology
Needs: T75.
- **cochains** Simplicial cohomology; functoriality. **universal** Over a field dual to homology; over $\mathbb Z$ the coefficient sequence. **cup** Cup product, associative, graded commutative up to coboundary. **torus** The torus and the wedge of a sphere and two circles have equal homology but different products. **projective** The ring of $\mathbb RP^2$ modulo 2. **duality** Poincaré duality for closed triangulated surfaces by dual cells. **kunneth** For fields. **alexander** Combinatorial Alexander duality. **subdivision** Invariance under barycentric subdivision. **degree-one** $H^1$ and functions to the circle up to homotopy: $\mathbb Z$-valued classes and edge cocycles. **false-homology** Homology groups alone do not determine the homotopy type.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *cochains, subdivision* (already held): `top.simplicial.complex`, `top.simplicial.boundary` and `top.simplicial.sperner` supply chains, induced maps and barycentric subdivision. Instead: Add dualisation and a subdivision chain homotopy.
- *torus, projective* (already held): `top.simplicial.torus` and `top.simplicial.projective-plane` compute integral homology of explicit triangulations. Instead: Reuse those triangulations for the cup calculations.
- *false-homology* (already held): `top.simplicial.false-homology` and `top.simplicial.false-homology.witness` already refute the claim. Instead: Add the connected cup-product witness under the held claim.
- *cup* (to be made precise): The front-face formula depends on vertex order, and graded commutativity modulo coboundaries concerns cocycles. Instead: Specify ordered simplices, the cochain homotopy and naturality on cohomology.
- *duality* (to be made precise): Untwisted integral duality fails on nonorientable surfaces. Instead: Assume orientability over the coefficient ring, use mod-two coefficients, or introduce the orientation system.
- *alexander* (to be made precise): The degree shift and empty-face conventions matter. Instead: State $\widetilde H_i(K;R)\cong\widetilde H^{n-i-3}(K^\vee;R)$ on a fixed $n$-vertex ground set with augmented conventions.
- *degree-one* (already held): `top.loops.degree-homotopy` treats the circle domain and `x.top.coverings.circle-maps` the simply connected case. Instead: Prove the general finite-complex classification by integral edge cocycles.
- *cup, duality, kunneth, degree-one* (hard to certify): The pin lacks a complete bridge between finite simplicial chains, products, realisations and homotopy. Instead: Commission chain homotopies, product triangulations and the geometric comparison separately.
- *universal* (worth adding): The integral coefficient sequence can be made concrete. Instead: Reduce the finite free chain complex to elementary two-term complexes by Smith normal form.

# W11 | Fibrations | top-fibrations | top.fibrations
Needs: T32.
- **hopf** The Hopf map $S^3\to S^2$ and its linked circles. **bundles** Locally trivial maps; homotopy lifting over cubes. **sequence** The long exact sequence of homotopy groups. **spheres** $\pi_k(S^n)=0$ for $k<n$, *proof* by simplicial approximation. **pi-n** $\pi_n(S^n)\cong\mathbb Z$ and $\pi_3(S^2)\cong\mathbb Z$ from $\pi_3(S^3)$. **abelian** Higher homotopy groups are commutative (Eckmann–Hilton). **groups** $\pi_1(\mathrm{SO}(n))$, $\pi_2$ of the classical groups in the bundles used. **suspension** **eilenberg-maclane** The circle, and coverings kill nothing above degree one. **false-section** The Hopf map has no section. **whitehead** Cite only if proved for the complexes used.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *hopf* (already held): `geo.quaternions.hopf` proves surjectivity and describes the circle fibres. Instead: Add local trivialisations and the linking-number argument.
- *bundles* (already held): `top.coverings.homotopy-lifting` gives the covering case. Instead: Prove cube lifting for general locally trivial bundles without asserting uniqueness.
- *spheres, pi-n* (already held): `top.loops.sphere` gives simple connectivity for $n\ge2$, and `top.coverings.examples` gives $\pi_1(S^1)$. Instead: Add higher dimensions and state $n\ge1$ for $\pi_n(S^n)\cong\mathbb Z$.
- *abelian* (already held): `top.interchange.higher`, `top.interchange.sphere` and `top.interchange.laws` already give the Eckmann–Hilton route. Instead: Cite them.
- *eilenberg-maclane* (already held): `x.top.coverings.circle-maps` and its solution prove the unbased higher-sphere null-homotopy case. Instead: Add based lifting and the general covering-induced isomorphism for $k\ge2$.
- *sequence, groups* (to be made precise): The low-degree tail uses pointed sets, and the orthogonal groups have exceptional small ranks. Instead: Specify basepoints and $\pi_0$, with $\pi_1SO(1)=0,\ \pi_1SO(2)=\mathbb Z,\ \pi_1SO(n)=\mathbb Z/2$ for $n\ge3$.
- *suspension, whitehead* (to be made precise): Neither item names a precise theorem. Instead: Specify the suspension map and intended range, and restrict Whitehead to a proved CW or simplicial version.
- *sequence, spheres, pi-n, groups* (hard to certify): The pin lacks a usable complete fibration exact sequence, relative simplicial approximation and sphere-degree classification. Instead: Make these separate prerequisite projects before deriving the Hopf and classical-group calculations.
- *false-section* (worth adding): Exact sequences are unnecessary for this obstruction. Instead: A section trivialises the principal circle bundle, contradicting $\pi_1(S^3)=0$ versus $\pi_1(S^2\times S^1)=\mathbb Z$.

# W12 | Dimension of rings | ring-dimension | ring.dimension
Needs: T53, T57.
- **krull** Chains of primes; dimension of $K[x_1,\ldots,x_n]$. **integral** Integral extensions: lying over, going up, incomparability. **normalisation** Noether normalisation, *proofs:* (a) by exponents (Nagata); (b) by linear changes for infinite fields. **nullstellensatz** From normalisation. **principal** Krull's principal ideal theorem. **height** Ideals with $r$ generators. **transcendence** Dimension equals transcendence degree for finitely generated domains. **regular** Regular local rings of dimension 1 are discrete valuation rings; a regular local ring is a domain. **hilbert** Hilbert polynomial of a graded module and its degree. **going-down** For integrally closed domains. **false-finite** Nagata's Noetherian ring of infinite dimension. **false-catenary** left out.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T53 is adjunctions and T57 measure theory. Instead: Use T51 and T48.
- *krull, integral* (already held): `ring.comm.dimension`, `ring.comm.integral`, `ring.comm.integral-closure` and `ring.comm.going-up` already cover these assertions. Instead: Cite them.
- *normalisation* (already held): `ring.comm.normalisation` and `ring.comm.normalisation-linear` already have the two proposed proofs. Instead: Cite both and `ring.comm.false-linear` for the finite-field obstruction.
- *nullstellensatz* (already held): `ring.comm.zariski.proof-by-normalisation`, `ring.comm.weak-nullstellensatz` and `geo.vanish.strong` supply the route and conclusions. Instead: Cite them.
- *principal* (already held): `ring.comm.principal-ideal` already proves Krull's principal ideal theorem. Instead: Extend to the general height theorem.
- *transcendence* (already held): `ring.comm.dimension` (c) gives the dimension of a normalising polynomial subring. Instead: Prove that its generators form a transcendence basis of the fraction field.
- *regular* (already held): `ring.comm.valuation` gives the one-dimensional local-domain criterion. Instead: Prove domainhood independently before invoking it.
- *height, going-down* (to be made precise): The ring and extension hypotheses are missing. Instead: Bound heights of primes minimal over an $r$-generated proper ideal in a Noetherian ring, and require an integral extension of domains with normal base for going down.
- *hilbert* (to be made precise): Arbitrary gradings need not give eventual polynomials, and dimension zero gives the zero polynomial. Instead: Use a finite graded module over a standard graded finitely generated field algebra, with degree $\dim M-1$ for positive dimension.
- *regular, false-finite* (hard to certify): The general regular-local domain theorem and Nagata's example require substantial auxiliary commutative algebra. Instead: Separate the associated-graded dimension argument and the localisation proof of Noetherianity.

# W13 | Valuations and Dedekind rings | ring-valuations | ring.valuations
Needs: W12, T18.
- **valuation-ring** Valuation rings, value groups; ideals are ordered. **discrete** Equivalent descriptions of discrete valuation rings. **dedekind** Integrally closed, Noetherian, dimension one $\iff$ unique factorisation of ideals $\iff$ every nonzero ideal invertible. **two-generators** Every ideal needs at most two generators, one of them arbitrary. **extension** Integral closure in finite separable extensions; $\sum e_if_i=n$. **galois** Transitive action on the primes above; decomposition and inertia. **ostrowski** (check held). **chevalley** Extension of a homomorphism to a valuation ring; integral closure as an intersection. **steinitz** Finitely generated torsion-free modules. **gauss-extension** **false-principal**.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T18 is arithmetic functions. Instead: Use T51, T68, T19 and T48 alongside W12.
- *discrete* (already held): `ring.comm.valuation` already gives the local Noetherian DVR equivalences. Instead: Add the ordered value-group formulation.
- *dedekind* (already held): `ring.comm.dedekind` proves factorisation, with `nt.ideals.factorisation` and `nt.ideals.classes` treating quadratic rings. Instead: Add the converse implications and fractional-ideal invertibility.
- *dedekind* (to be made precise): Fields satisfy the ideal conditions but have dimension zero. Instead: Require a nonfield domain or use dimension at most one, and factor nonzero proper ideals into nonzero prime ideals.
- *two-generators* (to be made precise): Zero cannot be prescribed in a nonprincipal ideal. Instead: For $I\ne0$ prescribe any $0\ne a\in I$, then find $b\in I$ with $I=(a,b)$.
- *extension, galois* (already held): `nt.ideals.split` supplies the quadratic splitting and ramification cases. Instead: Generalise to nonzero primes of Dedekind domains and finite separable fraction-field extensions, assuming Galois for transitivity.
- *galois* (to be made precise): The inertia order need not equal $e$ for inseparable residue extensions. Instead: Require separable residue extensions for that equality or include the inseparable residue degree.
- *ostrowski* (already held): `nt.padic.ostrowski`. Instead: Cite it.
- *chevalley* (to be made precise): A ring homomorphism cannot generally be extended to a prescribed target field without hypotheses. Instead: For $A\subseteq K$ and $A\to\Omega$ with $\Omega$ algebraically closed, extend to a valuation ring of $K$ containing $A$.
- *steinitz* (already held): `mod.pid.torsion-free` gives the PID case. Instead: Prove the Dedekind decomposition $R^{r-1}\oplus I$ for positive rank and uniqueness of the ideal class.
- *false-principal* (already held): `nt.ideals.five` exhibits the nonprincipal class of $(2,1+\sqrt{-5})$. Instead: Cite that witness or use a different Dedekind domain.
- *two-generators* (worth adding): The prescribed generator has a short local explanation. Instead: Use CRT to choose $b$ generating $I_{\mathfrak p}$ at precisely the primes where $a$ has excess valuation.

# W14 | Central simple algebras | ring-simple-algebras | ring.simple-algebras
Needs: T52, T50.
- **tensor** Tensor products of central simple algebras. **double-centraliser** Dimension formula for simple subalgebras. **skolem-noether** **splitting** Maximal subfields split; the dimension is a square. **brauer** The Brauer group; $\operatorname{Br}(\mathbb R)$. **norm** Reduced norm and trace. **crossed** Crossed products and $H^2(G,L^\times)$ (use held factor sets). **cyclic-algebras** Norm criterion. **quaternion** Quaternion algebras and conics: split iff the conic has a point. **frobenius-theorem** (check held) as a consequence. **wedderburn-little** (check held) by Skolem–Noether. **exponent** The index kills the class. **false-division** A tensor product of division algebras need not be a division algebra.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *tensor, skolem-noether* (already held): `ring.noncomm.central-tensor` and `ring.noncomm.skolem-noether` already prove these results. Instead: Cite them.
- *double-centraliser* (already held): `ring.noncomm.double-centraliser` proves the semisimple endomorphism-algebra case. Instead: Add the central-simple ambient dimension formula for unital simple subalgebras.
- *splitting* (already held): `ring.noncomm.maximal-subfield` and its proof establish the division-algebra square dimension and splitting action. Instead: Extend via `ring.noncomm.simple-algebra` to finite-dimensional central simple algebras.
- *crossed, cyclic-algebras* (already held): `grp.extensions.factor-set`, `grp.extensions.group-from-cocycle`, `grp.extensions.h2-of-cyclic` and `grp.extensions.cyclic-extension-lift-and-norm-formulas` supply the group-cohomological calculations. Instead: Add the semilinear algebra construction and relative Brauer-group identification for finite Galois extensions.
- *quaternion* (already held): `geo.quaternions.general` proves splitting iff the norm form is isotropic. Instead: Add the ternary conic $X^2-aY^2-bZ^2=0$ for $ab\ne0$ in characteristic different from two.
- *frobenius-theorem* (already held): `ring.noncomm.frobenius`. Instead: Add a Brauer-theoretic proof under that ID only if $\operatorname{Br}(\mathbb R)$ is computed independently.
- *wedderburn-little* (already held): `ring.witt.wedderburn` already has `ring.witt.wedderburn.proof-by-conjugates` using Skolem–Noether. Instead: Cite it.
- *false-division* (already held): `ring.noncomm.false-tensor.witness` already gives $\mathbb C\otimes_{\mathbb R}\mathbb C$ with zero divisors. Instead: Strengthen to central division algebras using $\mathbb H\otimes_{\mathbb R}\mathbb H^{op}\cong M_4(\mathbb R)$.
- *exponent* (to be made precise): A maximal subfield need not be separable, so an unrestricted Galois transfer argument is incomplete. Instead: Produce a separable maximal subfield of the division representative before applying restriction and corestriction.
- *brauer, norm, crossed, exponent* (hard to certify): The pinned Brauer library supplies equivalence and quotient definitions, without the full group, descent, reduced invariants or transfer development. Instead: Split tensor compatibility and inverses, splitting-field descent, relative $H^2$, and corestriction into separate commissions.

# W15 | Quivers and persistence | ring-quivers | ring.quivers
Needs: T44.
- **representation** Quivers, representations, path algebra. **krull-schmidt** For finite-dimensional representations. **interval** Representations of a line quiver with any orientation are sums of interval modules. **persistence** Barcodes of filtered finite complexes; the matching algorithm. **stability** Bottleneck distance bound for sublevel persistence of functions on a finite complex. **kronecker** Pairs of matrices: Kronecker's classification over an algebraically closed field. **tits-form** Finite type implies a positive definite form (dimension count over finite fields or infinite fields). **dynkin** Graphs with positive definite form. **gabriel** By reflection functors. **four-subspaces** Infinitely many indecomposables with a parameter. **false-commuting** Two-parameter persistence has no finite list of types.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *representation, krull-schmidt* (to be made precise): Finite support and finite total dimension matter. Instead: Use finite quivers, field coefficients and finite-dimensional representations.
- *interval* (to be made precise): An infinite line with unrestricted representations is too general. Instead: State the theorem for finite type $A_n$, with arbitrary orientation.
- *persistence, stability* (to be made precise): Arbitrary functions on finite complexes need not give finite barcodes. Instead: Use face-monotone simplex filtrations or PL functions, field coefficients and $d_B\leq\|f-g\|_\infty$.
- *kronecker* (to be made precise): The equivalence relation is unspecified. Instead: Classify rectangular matrix pencils under simultaneous left-right equivalence, including singular blocks.
- *tits-form* (to be made precise): Counting over one fixed finite field needs control of decompositions and stabilisers. Instead: Use multiples of a nonzero nonnegative integral vector with $q(d)\leq0$, and bound the finitely many possible decomposition types.
- *four-subspaces, false-commuting* (to be made precise): A scalar parameter needs an infinite field, and infinitely many types alone do not distinguish two-parameter persistence. Instead: Give a fixed finite grid and dimension vector with infinitely many pairwise nonisomorphic indecomposables over an infinite field.
- *persistence, stability* (hard to certify): The barcode reduction algorithm and algebraic stability require substantial new infrastructure. Instead: Separate matrix reduction, interval decomposition, interleavings and matching.
- *kronecker, gabriel* (hard to certify): Pencil classification and reflection functors each require a major formal development. Instead: Commission separately after the representation and root-system foundations.
- *interval* (worth adding): The equioriented case has a particularly transparent second proof. Instead: Regard a persistence module as a graded $k[t]$-module and prove graded elementary-divisor decomposition.

# W16 | Quadratic forms over the rational numbers | nt-quadratic | nt.quadratic
Needs: T17, T45, T13.
- **witt** (check held) Cancellation over fields of characteristic not 2. **padic-squares** (check held). **hilbert-symbol** Definition, bilinear, formulas for all $p$ including 2. **product** Product formula equals quadratic reciprocity. **ternary** Legendre's theorem as Hasse–Minkowski for three variables. **hasse-minkowski** For all numbers of variables, with Dirichlet's theorem cited from the library. **hasse-invariant** Classification over $\mathbb Q_p$ and over $\mathbb Q$. **universal** Forms in five variables over $\mathbb Q_p$ are isotropic; four over finite residue. **three-squares** Gauss: sums of three squares through a rational representation and Davenport–Cassels. **ramanujan** Every positive integer is a sum of three triangular numbers. **false-local** Selmer's cubic, only the local part certified; or a genus-one counterexample with full proof.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T17 and T45 concern approximation and groups acting on trees. Instead: Use T09, T15, T16, T19 and T87.
- *witt* (already held): `lin.forms.cancellation`. Instead: Cite it, retaining its nondegenerate cancelled summand.
- *padic-squares* (already held): `nt.padic.squares` includes the valuation criterion and $p=2$. Instead: Cite it.
- *product* (to be made precise): The infinite place and supplementary laws are essential. Instead: State reciprocity for all places of $\mathbb Q$, and prove equivalence with quadratic reciprocity and its supplements.
- *product* (already held): `nt.reciprocity.reciprocity`, `nt.reciprocity.minus-one`, `nt.reciprocity.two`. Instead: Cite these laws and prove the Hilbert-symbol equivalence.
- *hasse-minkowski* (already held): `nt.analytic.dirichlet` supplies the required prime theorem. Instead: Cite it explicitly.
- *hasse-invariant* (to be made precise): The Hasse invariant alone does not classify forms. Instead: Require nondegeneracy, dimension, determinant square class and local Hasse invariants, plus real signature over $\mathbb Q$.
- *universal* (to be made precise): Four variables over finite fields is unnecessarily weak. Instead: State isotropy in at least three variables over every finite field and at least five over $\mathbb Q_p$.
- *universal* (already held): `nt.modular.chevalley-warning` gives finite-field isotropy directly, with `lin.forms.finite-values` covering odd-field representation. Instead: Cite these and develop the local-field result.
- *three-squares* (already held): `nt.squares.not-three` proves necessity. Instead: Add sufficiency and the rational-to-integral descent.
- *ramanujan* (to be made precise): The triangular-number theorem is Gauss's, and zero summands are needed. Instead: Rename `gauss-triangular` and allow three nonnegative triangular numbers.
- *false-local* (already held): `nt.padic.local-global-fails` already refutes the unrestricted local-global assertion. Instead: Target smooth projective genus-one curves specifically.
- *hilbert-symbol, hasse-minkowski* (hard to certify): Dyadic norm groups, local classification and the global induction form several substantial certificates. Instead: Split local formulas, reciprocity, ternary descent and higher-dimensional induction.
- *false-local* (hard to certify): Local solubility alone cannot certify a counterexample. Instead: Leave the counterexample open until global insolubility is certified.

# W17 | Equations over finite fields | nt-finite-equations | nt.finite-equations
Needs: T17, T45.
- **gauss-sums** Gauss sums of all characters, absolute value. **jacobi-sums** **diagonal** Number of solutions of $a_0x_0^{n_0}+\cdots=b$. **zeta** The zeta function of a diagonal hypersurface is rational (Weil). **hasse-davenport** **chevalley-warning** (check held). **ax** divisibility by $q$ (Ax's theorem in Warning's form). **stepanov** The bound $|N-p|\le C\sqrt p$ for $y^2=f(x)$ with explicit $C$, by polynomials of high vanishing order. **kloosterman** Kloosterman's elementary bound $p^{3/4}$. **cubic-residues** Consecutive residues. **sato** Gauss's count for $x^3+y^3=1$. **false-independent** The number of points modulo $p$ is not determined by the degree.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T17 and T45 are unrelated. Instead: Use T14, T15, T27 and T48.
- *gauss-sums* (already held): `nt.reciprocity.gauss-sum-square` covers the quadratic prime-field case. Instead: Generalise to arbitrary finite fields and characters.
- *gauss-sums, jacobi-sums* (to be made precise): Trivial characters and trivial products have exceptional values. Instead: Specify extension at zero, a nontrivial additive character and all exceptional cases.
- *diagonal* (already held): `nt.reciprocity.circle-count` and `nt.reciprocity.sphere-count` cover special quadratic counts. Instead: Cite them and derive the general character formula.
- *zeta, hasse-davenport* (to be made precise): A formula over the ground field alone does not count all extensions. Instead: State the lifting identity and handle Frobenius orbits, or initially assume all exponents divide $q-1$.
- *chevalley-warning* (already held): `nt.modular.chevalley-warning` and `nt.modular.warning-count`. Instead: Cite both and retain Ax's stronger $q$-divisibility.
- *stepanov* (to be made precise): Squares such as $f=x^2$ violate the proposed bound. Instead: Require odd $p$, nonconstant squarefree $f$, affine counting and an explicit degree-dependent constant.
- *kloosterman* (to be made precise): The classical elementary estimate has a constant and excludes two zero parameters. Instead: State an explicit $C p^{3/4}$ estimate for nonzero parameters.
- *cubic-residues* (to be made precise): Consecutive nonzero cubic residues need not exist for small primes. Instead: Give a proved threshold and inspect the exceptional primes separately.
- *sato* (to be made precise): The count changes with $p\bmod3$ and affine versus projective convention. Instead: State Gauss's affine count with the normalised representation of $4p$ and treat $p=3$.
- *ax, stepanov* (hard to certify): Characteristic divisibility and ordinary root counting do not supply the required lifting or multiplicity arguments. Instead: Separate the Ax lifting machinery and Stepanov auxiliary-polynomial construction.
- *hasse-davenport* (worth adding): An elementary route explains why extension counts exponentiate. Instead: Use the Euler product over monic polynomials weighted by constant and penultimate coefficients.

# W18 | Analysis over the p-adic numbers | nt-padic-analysis | nt.padic-analysis
Needs: T17.
- **series** Convergence, rearrangement. **exponential** Exponential and logarithm with their radii. **strassmann** Zeros of power series. **mahler** Continuous functions $\mathbb Z_p\to\mathbb Q_p$ by binomials, *proofs:* (a) Bojanić; (b) reduction modulo $p$. **newton-polygon** (check held) for power series. **skolem** Skolem–Mahler–Lech over $\mathbb Q$ by embedding in $\mathbb Q_p$. **equation** $x^3-2y^3=1$ or Ramanujan–Nagell by Skolem's method. **gamma** Morita's gamma function. **kummer** Kummer's congruences for Bernoulli numbers. **von-staudt** **extension** The absolute value extends uniquely to finite extensions. **complex** The algebraic closure of $\mathbb Q_p$ is not complete. **false-locally-constant** A nonconstant $p$-adic function with derivative zero, even injective.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T17 is approximation. Instead: Use T19.
- *series* (already held): `nt.padic.ultrametric` proves convergence iff terms tend to zero. Instead: Add unconditional summability and rearrangement.
- *exponential* (already held): `x.nt.padic.exponential` and `x.nt.padic.exponential.solution` give the exact exponential radius. Instead: Add logarithm, inverse identities and the common domain.
- *strassmann* (to be made precise): The zero series and open-disc convergence invalidate an unrestricted finite-zero assertion. Instead: Require a nonzero restricted series on the closed unit disc and use the last maximal coefficient.
- *mahler* (to be made precise): Reduction modulo $p$ is unavailable for arbitrary $\mathbb Q_p$-valued functions. Instead: Scale into $\mathbb Z_p$, approximate modulo successive powers and prove uniform convergence and uniqueness.
- *newton-polygon* (to be made precise): not held; boundary convergence and root field are unspecified. Instead: State the slope–valuation correspondence with multiplicities on closed discs of convergence over $\mathbb C_p$.
- *skolem* (to be made precise): An embedding of $\mathbb Q$ alone does not provide analytic interpolation. Instead: Remove the nilpotent part, choose a good prime and raise the invertible recurrence matrix to a power sufficiently close to identity.
- *kummer* (to be made precise): Unqualified Bernoulli congruences fail at exceptional indices. Instead: State the Euler-corrected $B_n/n$ congruences for positive even indices outside the exceptional residue class.
- *newton-polygon, equation* (hard to certify): Restricted-series factorisation and the arithmetic reduction of a Diophantine equation are separate major developments. Instead: Start with polynomial slopes and commission the cubic's unit-group reduction separately.
- *complex* (worth adding): Incompleteness has a short conceptual proof. Instead: Apply Baire category to the closed sets of elements of bounded algebraic degree and prove each has empty interior.

# W19 | Lambda calculus and proofs | logic-lambda | logic.lambda
Needs: T41.
- **terms** Terms up to renaming (de Bruijn indices). **church-rosser** By parallel reduction with complete developments. **normal-order** **fixed-point** **church-numerals** All computable functions are definable. **undecidable** No nontrivial set closed under conversion is decidable (Scott–Curry). **types** Simple types, subject reduction. **normalisation** Strong normalisation by reducibility. **curry-howard** Proofs in the implicational fragment. **intuitionistic** Kripke models; Peirce's law is not provable. **disjunction** Disjunction property. **glivenko** **system-t** Gödel's T: definable functions are total. **false-typable** $\lambda x.xx$ has no simple type. **false-normal** Not every term has a normal form.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *types* (already held): `cat.closed.lambda` describes the simply typed syntax and categorical interpretation. Instead: Cite the dictionary and add formal substitution and subject reduction.
- *normal-order* (to be made precise): Normal-order reduction need not terminate on every term. Instead: State that it reaches normal form whenever one exists.
- *church-numerals* (to be made precise): Partial computability requires a divergence convention. Instead: Represent partial recursive functions on Church numerals, requiring no normal form on undefined inputs.
- *disjunction, glivenko* (to be made precise): The implicational language lacks disjunction and negation. Instead: Introduce propositional intuitionistic logic with $\bot,\land,\lor,\to$, and restrict Glivenko to propositional formulas.
- *system-t* (to be made precise): Totality needs an observation type and closed inputs. Instead: Prove that closed terms of natural-number type reduce to numerals, then deduce numerical totality.
- *church-rosser, normal-order* (hard to certify): Complete developments prove confluence but normal-order completeness requires an additional argument. Instead: Separate substitution, parallel reduction, confluence and standardisation.
- *normalisation, system-t* (hard to certify): Reducibility for simple types does not automatically handle primitive recursion. Instead: Build the reducibility lemmas first and add a separate recursor case.
- *undecidable* (worth adding): The fixed-point route directly explains Scott–Curry. Instead: Construct a term that chooses between two inequivalent membership outcomes using its own code.

# W20 | Real closed fields | logic-real | logic.real
Needs: T42, T53.
- **ordered-field** Orders and sums of squares (Artin–Schreier). **closed** Equivalent descriptions; $R(i)$ algebraically closed, *proof* by Galois theory and Sylow. **closure** Existence and uniqueness of the real closure. **sturm** Sturm's theorem over any real closed field. **elimination** Tarski: quantifier elimination. **transfer** Completeness of the theory. **seventeen** Hilbert's 17th problem by transfer. **positivstellensatz** **motzkin** Motzkin's polynomial is nonnegative but no sum of squares of polynomials. **semialgebraic** Finitely many connected components on the line; o-minimality. **uniform** Bounds uniform in parameters. **false-archimedean** A real closed field with infinitely large elements. **false-integers** The integers are not definable.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T53 concerns adjunctions. Instead: Use T42, T48 and T65.
- *ordered-field, closed* (to be made precise): Formal reality and a chosen ordering have different roles. Instead: State orderability iff $-1$ is not a sum of squares, then give the ordered-field characterisations of real closedness.
- *closure* (to be made precise): Real closure is not unique independently of ordering. Instead: Fix the ordering and prove uniqueness up to unique order-preserving base-field isomorphism.
- *sturm* (already held): `ring.roots.sturm` covers squarefree real polynomials. Instead: Extend to arbitrary real closed fields and handle repeated roots by squarefree reduction.
- *seventeen* (to be made precise): Polynomial and rational-function sums of squares must be distinguished. Instead: State that a globally nonnegative polynomial over a real closed field is a sum of squares in its fraction field.
- *semialgebraic* (to be made precise): Intervals can be disconnected in the order topology of a noncomplete real closed field. Instead: State finitely many definably connected components, or ordinary connected components over $\mathbb R$.
- *uniform* (to be made precise): No complexity measure or quantity is specified. Instead: Bound the number of interval and point components uniformly for each fixed formula.
- *elimination, positivstellensatz* (hard to certify): HexRCF handles a single real quantifier in one variable, not general real closed fields or multivariate certificates. Instead: Separate the algebraic sign-determination machinery, general elimination and a precisely stated Positivstellensatz.
- *false-archimedean* (worth adding): A direct model-theoretic construction illuminates transfer. Instead: Apply compactness to a constant larger than every standard integer.

# W21 | Definable sets and infinite games | logic-games | logic.games
Needs: T40, T32.
- **borel** Borel hierarchy on Cantor and Baire space, universal sets, hierarchy strict. **perfect** Cantor–Bendixson; uncountable closed sets contain a Cantor set. **gale-stewart** Open and closed games are determined. **undetermined** A game without a winning strategy, by choice. **banach-mazur** The Banach–Mazur game characterises meagre sets. **analytic** Analytic sets; universal analytic set, not Borel. **suslin** Separation and Suslin's theorem. **perfect-analytic** Perfect set property of analytic sets, by a game or by trees. **baire-space** Every Polish space is a continuous image of Baire space. **measurable** Analytic sets are Lebesgue measurable. **kuratowski-ulam** **false-projection** Projections of Borel sets need not be Borel (Lebesgue's error).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T32 concerns coverings. Instead: Use T30, T40, T43, T57 and T95.
- *gale-stewart* (already held): `comb.games.open-games` proves open determinacy. Instead: Deduce closed determinacy by exchanging players with an initial dummy move.
- *undetermined* (already held): `comb.games.false-determined` and `comb.games.false-determined.witness` give the choice diagonalisation. Instead: Cite them.
- *borel* (to be made precise): A universal set cannot belong to a self-dual pointclass it universally parametrises. Instead: Use separate universal $\Sigma^0_\alpha$ and $\Pi^0_\alpha$ sets for nonzero countable ordinals.
- *banach-mazur* (to be made precise): The winner depends on the opening convention and payoff. Instead: Specify nested nonempty open moves, the payoff and which player's winning strategy characterises meagreness.
- *baire-space* (to be made precise): The empty Polish space is not a continuous image of Baire space. Instead: Require nonempty Polish spaces.
- *measurable* (to be made precise): Lebesgue measure is not intrinsic to arbitrary Polish spaces. Instead: Prove universal measurability for finite Borel measures and deduce Lebesgue measurability in Euclidean space.
- *borel, suslin, measurable* (hard to certify): Transfinite Borel coding, separation and measurable envelopes need distinct formal foundations. Instead: Separate universal codes, separation and the capacitability or measurable-envelope argument.
- *false-projection* (worth adding): The universal analytic set already supplies the example. Instead: Diagonalise against its complement and exhibit its closed-set projection representation.

# W22 | Monads and algebras | cat-monads | cat.monads
Needs: T56, T58.
- **monad** Monads from adjunctions. **eilenberg-moore** The two extreme adjunctions. **examples** Lists, power set (complete semilattices), ultrafilters (compact Hausdorff spaces, Manes). **beck** Beck's monadicity theorem. **groups** Algebraic structures are monadic over sets. **kleisli** **distributive** Distributive laws and composite monads. **comonad** Comonads; coalgebras. **descent** Descent for faithfully flat ring maps as comonadicity. **closure** Monads on ordered sets are closure operators. **limits** Algebras have the limits of the base. **false-compose** Monadic functors do not compose. **false-spaces** Topological spaces are not monadic over sets.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T56 and T58 concern projective geometry and matroids. Instead: Use T53, T50 and T51.
- *monad* (already held): `cat.adjunction.monad` contains both the induced monad and free-algebra adjunction. Instead: Cite it.
- *eilenberg-moore* (already held): `cat.adjunction.to-algebras` gives the comparison construction. Instead: Add the precise initial and terminal universal properties for adjunctions inducing a fixed monad.
- *kleisli* (already held): `cat.adjunction.kleisli` gives composition and the fully faithful free-algebra embedding. Instead: Add the Kleisli adjunction and its initiality only.
- *examples* (already held): `cat.adjunction.eg-words` identifies list algebras with monoids. Instead: Retain powersets and ultrafilters.
- *closure* (already held): `cat.polarity.monad`, `cat.polarity.closures` and `grp.order.closure-operator` contain the concrete example and definition. Instead: Prove the general poset equivalence.
- *false-spaces* (already held): `cat.adjunction.false-monadic.witness` is exactly the topological-spaces counterexample. Instead: Cite it.
- *groups* (to be made precise): Arbitrary algebraic structures need not form a monadic category over sets. Instead: State the theorem for single-sorted equational varieties and give groups as an example.
- *descent* (to be made precise): The category and functor are unspecified. Instead: State comonadicity of extension of scalars on modules for faithfully flat commutative ring maps.
- *limits* (to be made precise): Existence alone understates the construction. Instead: Prove that the forgetful functor creates every limit existing in the base.
- *examples, descent* (hard to certify): Manes's theorem and faithfully flat descent each need substantial independent infrastructure. Instead: Commission separately from Beck's theorem and the elementary examples.

# W23 | Polytopes | geo-polytopes | geo.polytopes
Needs: T55, T47.
- **faces** Vertices and facets: the two descriptions (Weyl–Minkowski). **lattice** Face lattice, duality. **euler** Euler–Poincaré relation, *proofs:* (a) sweeping a hyperplane; (b) valuations. **dehn-sommerville** **cyclic** Cyclic polytopes are neighbourly. **upper-bound** For small cases or via shellings. **shelling** Line shellings (Bruggesser–Mani). **regular** Classification of regular polytopes in all dimensions. **balinski** The graph of a $d$-polytope is $d$-connected. **kalai** Simple polytopes are determined by their graphs. **cauchy** Rigidity of convex polyhedra. **dehn** Dehn invariant: cube and tetrahedron (check held). **false-graph** Graphs do not determine polytopes in general. **birkhoff** (held).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T55 supplies lattice geometry but omits convexity. Instead: Add T11 and T75.
- *faces* (already held): `geo.convex.extreme` supplies the compact convex extreme-point direction. Instead: Add finiteness of vertices and both finite-description implications.
- *faces, lattice* (to be made precise): Lower-dimensional polytopes need relative facets and a suitable polar. Instead: Work in the affine hull, translating a relative interior point to zero.
- *euler* (already held): `top.simplicial.euler` gives the simplicial Euler identity and `geo.surfaces.polyhedra` the angle-defect relation. Instead: Add the general convex face-count relation on the specified routes.
- *dehn-sommerville* (to be made precise): The usual face-number equations do not hold for arbitrary polytopes. Instead: Restrict to simplicial polytopes or state the appropriate flag-vector version.
- *regular* (already held): `grp.reflections.platonic` gives the three-dimensional numerical possibilities. Instead: Add geometric existence, uniqueness and the higher-dimensional classification for convex regular polytopes.
- *balinski, kalai* (to be made precise): The dimension and simplicity hypotheses must survive reconstruction. Instead: Use $d\ge1$ for Balinski and reconstruct the face lattice within the class of simple convex polytopes.
- *cauchy* (to be made precise): Combinatorial equivalence alone does not imply rigidity. Instead: Require combinatorially corresponding congruent faces of convex three-dimensional polyhedra.
- *dehn* (to be made precise): not held; an arbitrary tetrahedron need not give the obstruction. Instead: Compare a cube with an equal-volume regular tetrahedron and prove its dihedral angle is not a rational multiple of $\pi$.
- *birkhoff* (already held): `geo.convex.birkhoff`. Instead: Cite it.
- *shelling, upper-bound, regular, kalai, cauchy* (hard to certify): Each needs substantial face-lattice or geometric infrastructure beyond convex hulls. Instead: Separate these commissions and specify the exact small-dimensional upper bounds first.
- *false-graph* (worth adding): A small explicit witness avoids classification. Instead: Compare the four-simplex with the cyclic four-polytope on five vertices only after changing dimension or example; use the four-simplex and a four-dimensional pyramid only if graphs genuinely coincide.

# W24 | Designs and finite geometries | comb-designs | comb.designs
Needs: T38, T46.
- **parameters** $t$-designs, divisibility. **fisher** *Proofs:* (a) rank; (b) variance count. **symmetric** Intersections, duals; Bruck–Ryser (held). **steiner** Steiner triple systems exist exactly for $v\equiv1,3\pmod6$ (Bose, Skolem). **difference-sets** Paley, Singer. **hadamard** Hadamard matrices: Sylvester, Paley; order 1, 2 or divisible by 4; Hadamard's inequality equality. **latin** Mutually orthogonal squares and affine planes. **euler-squares** Orders not $2$ mod $4$; Bose–Shrikhande–Parker example of order 10 by a computer-checked square. **golay** The binary Golay code and $S(5,8,24)$. **mathieu** $M_{24}$ is 5-transitive. **strongly-regular** Integrality; friendship theorem (check held). **false-parameters** Divisibility is not enough: no $S(2,6,36)$ (cite order 6 if not proved).

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T46 concerns groups as spaces. Instead: Use T38, T56, T59 and T62.
- *fisher* (already held): `comb.algebraic.fisher` and `comb.algebraic.fisher.proof` give the dual incidence rank argument, with `comb.algebraic.lines.proof-by-fishers-inequality` illustrating dualisation. Instead: Derive the design version and retain a genuinely separate block-intersection variance proof.
- *fisher* (to be made precise): Trivial designs violate the usual inequality. Instead: Require $2\le k<v$ and $\lambda>0$.
- *symmetric* (already held): `geo.projective.bruck-ryser` covers projective planes only. Instead: Cite that case and distinguish the general Bruck–Ryser–Chowla theorem for symmetric designs.
- *steiner* (to be made precise): The order-one convention is ambiguous. Instead: Require $v\ge3$, or allow the empty block family on one point explicitly.
- *hadamard* (already held): `comb.algebraic.hadamard` covers the order restriction, Sylvester and Paley for $q\equiv3\bmod4$. Instead: Add Paley's second construction for $q\equiv1\bmod4$.
- *hadamard* (already held): `lin.svd.hadamard` proves the determinant bound and orthogonality sufficiency. Instead: Add necessity for nonzero columns and the $\{\pm1\}$-matrix equality characterisation.
- *latin* (already held): `geo.projective.completion` supplies affine-to-projective completion. Instead: Add the equivalence between $n-1$ mutually orthogonal Latin squares and an affine plane of order $n\ge2$.
- *euler-squares* (to be made precise): The number of squares and small orders are unspecified. Instead: Construct a pair for $n>1$ odd or divisible by four and certify an explicit order-ten pair.
- *strongly-regular* (already held): `comb.graphs.friendship` and `comb.graphs.friendship.regular`. Instead: Cite them and add the general eigenvalue multiplicity conditions.
- *false-parameters* (already held): `geo.projective.bruck-ryser` excludes order six and `geo.projective.completion` supplies completion. Instead: Prove that an $S(2,6,36)$ would be an affine plane of order six.
- *golay, mathieu* (hard to certify): A code enumeration alone does not prove five-transitivity. Instead: Certify the weight distribution, Steiner incidence and an explicit automorphism subgroup with the requisite orbit-stabiliser chain.

# W25 | Packings of spheres | geo-packing | geo.packing
Needs: T18, T54.
- **density** Lattice and general packings. **thue** The hexagonal packing is densest in the plane, *proof* by Delaunay triangles in a saturated packing. **lattice-three** Gauss: densest lattice packing in $\mathbb R^3$. **minkowski-hlawka** Averaging lower bound $\zeta(n)2^{1-n}$ or weaker, stated as proved. **blichfeldt** Upper bound. **kissing-two** Six in the plane. **delsarte** Linear programming bound for spherical codes. **kissing-eight** 240 in dimension 8 by Delsarte's polynomial. **eeight** The lattice $E_8$: even, unimodular, 240 minimal vectors. **leech** Construction from the Golay code, no vectors of norm 2. **cohn-elkies** Linear programming bound for density. **theta** Theta functions of even unimodular lattices are modular forms (use T86); dimension divisible by 8. **false-face-centred** Lattice packing is not the only densest candidate: equal density of non-lattice stackings.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T18 and T54 omit the principal lattice and code prerequisites. Instead: Use T55, T86, W24 and the Fourier results needed for Poisson summation.
- *density, thue* (to be made precise): Arbitrary packings need not have an asymptotic density. Instead: Define upper density, saturation and the boundary error in the triangle count.
- *minkowski-hlawka* (to be made precise): The zeta expression is undefined at $n=1$. Instead: Require $n\ge2$ and distinguish an attained lower bound from a supremum bound.
- *delsarte* (to be made precise): Positivity depends on the dimension and polynomial normalisation. Instead: Require nonnegative Gegenbauer coefficients, positive constant coefficient and nonpositivity on the allowed inner products.
- *eeight* (already held): `nt.modforms.e8` gives the lattice, even unimodularity and all shell counts, including 240 minimal vectors. Instead: Add only a direct coordinate-count proof if desired.
- *theta* (already held): `nt.modforms.theta-lattices` proves modularity and divisibility by eight. Instead: Cite it.
- *leech* (to be made precise): Ordinary Construction A from Golay has roots. Instead: Specify the modified construction or neighbour lattice and prove that squared norm two is excluded.
- *cohn-elkies* (to be made precise): A lattice-only Poisson calculation does not establish a general packing bound. Instead: Treat periodic packings with all cross terms and justify reduction from arbitrary packings.
- *false-face-centred* (to be made precise): Equal density does not prove optimality. Instead: Exhibit a non-lattice Barlow stacking of the same density as FCC without claiming a proof of Kepler.
- *thue, lattice-three, cohn-elkies* (hard to certify): Infinite triangulations, three-dimensional reduction and periodic approximation are substantial separate developments. Instead: Isolate the finite geometric estimates, lattice reduction and analytic approximation certificates.
- *eeight* (worth adding): The modular-form count conceals the geometry. Instead: Count 112 integral roots and 128 half-integral roots directly.

# W26 | Optimisation | ana-optimisation | ana.optimisation
Needs: T25, T55.
- **gradient** Gradient descent: rate $O(1/k)$ for convex functions with Lipschitz gradient, linear for strongly convex. **nesterov** Accelerated rate $O(1/k^2)$. **lower-bound** No first-order method is faster (span condition stated). **conjugate** Conjugate gradients: finite termination and the Chebyshev rate. **kkt** Karush–Kuhn–Tucker conditions with Slater's condition. **simplex** The simplex method with Bland's rule ends. **duality-lp** (check held) from the simplex method. **ellipsoid** Volume decrease and polynomially many steps for a stated feasibility problem. **mirror** Multiplicative weights; minimax (compare held). **newton** Quadratic convergence (check held). **stochastic** Stochastic gradient descent, expected error $O(1/\sqrt k)$. **false-local** Steepest descent need not converge to a minimum. **false-fast** Exact line search zigzags.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T55 is lattice geometry. Instead: Add T11, T23, T26 and T93.
- *gradient, nesterov* (to be made precise): The rates lack a minimiser, step rule and error quantity. Instead: State objective gaps for unconstrained $L$-smooth convex objectives with a minimiser and explicit iterations, adding strong convexity for linear convergence.
- *lower-bound* (to be made precise): No fixed-dimensional asymptotic lower bound follows from the span condition alone. Instead: Give a worst-case $k$-step bound with dimension growing with $k$, fixed smoothness and initial-distance bounds.
- *conjugate* (to be made precise): Finite termination and the Chebyshev rate require additional hypotheses. Instead: Use symmetric positive-definite systems in exact arithmetic, stop on zero residual and state the energy-norm bound.
- *kkt* (to be made precise): Slater alone is insufficient for arbitrary nonlinear programmes. Instead: Require convex inequalities, affine equalities, differentiability or subgradients, and an attained optimum.
- *simplex* (to be made precise): Termination requires a starting basis or phase I. Instead: Specify standard form, both Bland tie rules and the infeasible and unbounded outcomes.
- *duality-lp* (already held): `geo.convex.duality` proves strong duality by Farkas. Instead: Attach a simplex proof to that statement.
- *ellipsoid* (to be made precise): Volume decrease cannot decide unrestricted lower-dimensional feasibility. Instead: Give an outer-radius and inner-ball promise with a separation oracle, distinguishing iteration and bit complexity.
- *mirror* (already held): `geo.convex.minimax` has duality and separation proofs. Instead: Add the multiplicative-weights proof to the held statement.
- *newton* (already held): `ana.deriv.newton` proves scalar local quadratic convergence. Instead: Add multivariate optimisation with locally Lipschitz Hessian and positive-definite Hessian at the minimiser.
- *stochastic* (to be made precise): The stated rate lacks noise, step and output hypotheses. Instead: Use unbiased bounded-second-moment subgradients, a bounded initial distance and averaged iterates with horizon-dependent steps.
- *false-local, false-fast* (to be made precise): The failure predicates are unspecified. Instead: Give a nonminimum stationary point and an SPD quadratic with explicitly alternating exact-search directions and slow linear rate.
- *simplex, ellipsoid* (hard to certify): Full phase-I correctness and bit-complexity analysis exceed an iteration argument. Instead: Separate pivot termination from phase I, and certify the geometric oracle bound first.

# W27 | Ergodic theory | ana-ergodic | ana.ergodic
Needs: T28, T72, T74.
- **birkhoff** Pointwise ergodic theorem, *proofs:* (a) by the maximal inequality; (b) by Katznelson–Weiss's covering argument. **ergodic** Equivalent descriptions; rotations; doubling map. **mixing** Mixing and weak mixing; doubling map mixes, rotations do not. **gauss-map** Gauss's map preserves $\frac{dx}{(1+x)\log2}$ and is ergodic; digits of continued fractions, Khinchin's mean. **unique** Unique ergodicity and uniform convergence; equidistribution. **invariant-measure** Existence (Krylov–Bogolyubov). **kac** (compare held). **entropy** Kolmogorov–Sinai entropy, generators, Bernoulli shifts with different entropy are not isomorphic. **furstenberg** Correspondence principle; Roth's theorem ergodically or reference to T88. **hopf** Geodesics or linear hyperbolic torus maps: ergodicity by Hopf's argument. **false-mean** Time means of integrable functions need not converge at every point. **false-ergodic**.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): The measure-theoretic prerequisite is missing. Instead: Add T57, T61 and T82.
- *birkhoff* (to be made precise): The pointwise limit is not always the space mean. Instead: State almost-everywhere convergence for $L^1$ on a probability space to conditional expectation on the invariant sigma-algebra.
- *ergodic* (already held): `ana.measure.rotation` proves irrational rotation ergodicity and gives the rational counterexample. Instead: Cite it and add the equivalent characterisations and doubling.
- *unique* (already held): `nt.approx.equidistribution` and `ana.fourier.weyl` cover irrational rotation equidistribution and its criterion. Instead: Add the unique-ergodicity route and uniformity in the starting point.
- *unique, invariant-measure* (to be made precise): Compactness, continuity and the class of observables matter. Instead: Use a continuous self-map of a nonempty compact metric space and uniform averages of continuous functions.
- *gauss-map* (to be made precise): Rational endpoints and exceptional digit sequences need conventions. Instead: Work on irrationals in $(0,1)$ and state the almost-everywhere geometric mean of the digits.
- *kac* (already held): `prob.chains.kac` gives the irreducible finite-chain case. Instead: Add the measurable-set return theorem for probability-preserving systems.
- *kac* (to be made precise): The reciprocal formula fails without ergodicity or full saturation. Instead: Give the saturation-measure integral formula and derive $1/\mu(A)$ for ergodic systems with $\mu(A)>0$.
- *entropy* (already held): `top.dynamics.entropy` covers topological shift entropy only. Instead: Develop measure entropy and generators separately, specifying finite alphabet and Bernoulli weights.
- *furstenberg* (already held): `nt.additive.roth` already proves Roth's theorem. Instead: Add the correspondence principle and, if commissioned, a distinct ergodic proof.
- *false-mean* (to be made precise): An $L^1$ equivalence class has no intrinsic values at every point. Instead: Choose an explicit measurable representative and an exceptional orbit with divergent averages.
- *false-ergodic* (to be made precise): No claim is specified. Instead: Refute the assertion that ergodicity implies mixing by an irrational rotation.
- *entropy, furstenberg, hopf* (hard to certify): Generator approximation, multiple recurrence and stable/unstable foliations are separate substantial projects. Instead: Separate them, choosing the linear torus route for Hopf.
- *mixing* (worth adding): A direct elementary proof explains the doubling map. Instead: Prove exact independence for sufficiently separated dyadic cylinders and extend by approximation.

# W28 | Invariants | ring-invariants | ring.invariants
Needs: T53, T47, T44.
- **noether** Finite groups: finitely generated, degree bound in characteristic 0. **hilbert** Finiteness for groups with a Reynolds operator. **molien** Molien's series. **chevalley** Reflection groups have polynomial invariants; degrees and order. **alternating** Invariants of the alternating group. **binary-forms** Covariants of binary quadratics and cubics; discriminants. **vectors** First fundamental theorem for the orthogonal group and for $\mathrm{SL}_2$ (brackets, Plücker relations). **matrices** Conjugation invariants of one matrix are polynomials in the coefficients of the characteristic polynomial. **klein** The icosahedral invariants of degree 12, 20, 30 and their relation. **cohen-macaulay** Free over parameters for finite groups in characteristic 0. **separate** Invariants separate orbits of finite groups. **false-closed** Invariants do not separate orbits of infinite groups. **false-additive** Degree bound fails in characteristic $p$.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *Needs* (to be made precise): T53 is adjunctions and the commutative-algebra foundations are missing. Instead: Add T51, T66 and T67.
- *noether, hilbert* (to be made precise): The algebra, action and Reynolds hypotheses are unspecified. Instead: Use finite-dimensional linear actions on polynomial rings, and a graded invariant-linear Reynolds projection in the Hilbert argument.
- *molien* (to be made precise): Modular characteristic invalidates ordinary averaging. Instead: State the complex finite-group formula with the correct dual representation convention.
- *chevalley* (to be made precise): Arbitrary reflection groups and modular actions are too broad. Instead: Use finite complex pseudoreflection groups, proving polynomiality and the product-of-degrees formula.
- *alternating* (to be made precise): The standard Vandermonde decomposition fails in characteristic two. Instead: Specify the natural permutation action and characteristic different from two.
- *binary-forms* (already held): `ring.roots.discriminant` contains monic quadratic and depressed cubic discriminants. Instead: Add the homogeneous binary formulas, transformation laws and covariant generators.
- *vectors* (to be made precise): Plücker relations are the second fundamental theorem for $\mathrm{SL}_2$. Instead: Separate generation from relations and state field, characteristic, dimension and the orthogonal form.
- *matrices* (to be made precise): Finite-field rational-point invariance need not imply algebraic-group invariance. Instead: Use an infinite field or algebraic-group invariants and specify polynomial functions on $M_n$.
- *klein* (to be made precise): The acting group and normalisation are missing. Instead: Use the binary icosahedral subgroup of $\mathrm{SL}_2(\mathbb C)$, with explicitly normalised generators and relation.
- *cohen-macaulay* (to be made precise): Arbitrary parameters need not give the intended graded statement. Instead: Specify a homogeneous system of parameters and finite graded freeness over its polynomial subalgebra.
- *false-closed* (to be made precise): Infinite groups can separate their orbits. Instead: Exhibit scalar $\mathbb G_m$ acting on the affine line with constant invariants and two distinct orbits.
- *false-additive* (to be made precise): Positive characteristic alone does not invalidate Noether's bound. Instead: Give a modular action with $p\mid |G|$ and prove an invariant of degree above $|G|$ is indecomposable.
- *chevalley, vectors, klein, cohen-macaulay* (hard to certify): Reflection invariant theory, straightening, explicit generators and graded freeness each require extensive independent certificates. Instead: Split them into separate commissions with explicit intermediate lemmas.
- *matrices* (worth adding): A short proof connects invariant theory with elementary matrix theory. Instead: Restrict to diagonals, apply symmetric-polynomial generation and use density of matrices with distinct eigenvalues.
- *separate* (worth adding): Averaging unnecessarily excludes modular characteristic. Instead: Interpolate zero and one on the two finite orbits and multiply all translates.
