# Third selection

Selected by Opus 5.6 on 23 December 2026, after the first 77 families were written. It fills fields in which the library held nothing. The rules are those of the [README](README.md). Corrections found by GPT-6.3 Astra stand under each family and replace the text above them.

# T78 | Curves in the plane and in space | geo-curves | geo.curves
Needs: T24, T25, T27.
- **curvature** Regular $C^2$ curves, arc length, signed curvature; a plane curve is determined by its curvature up to a direct isometry. **frenet** Space curves with positive curvature: Frenet's equations, existence and uniqueness. **rotation-index** Hopf: a simple closed $C^1$ plane curve has rotation index 1 or −1. **convex** A simple closed curve is convex exactly if its curvature does not change sign. **four-vertex** For convex closed $C^3$ curves. **fenchel** Total curvature of a closed space curve is at least $2\pi$. **crofton** Length as a mean number of intersections with lines. **barbier** Curves of constant width $w$ have length $\pi w$, *proofs:* (a) Crofton; (b) support function. **isoperimetric** A new proof by the support function or by Crofton (the Fourier proof is held). **cycloid** The cycloid is the curve of equal descent times. **evolute** **false-closed** A closed curve whose curvature is periodic need not close.

# T79 | Surfaces | geo-surfaces | geo.surfaces
Needs: T78, T07.
- **forms** First and second fundamental form of a regular $C^3$ patch. **gauss-curvature** Principal curvatures, Gauss and mean curvature. **egregium** Theorema egregium. **geodesics** Equation, constant speed, shortest curves are geodesics. **clairaut** Surfaces of revolution. **angle-defect** Girard's theorem for the sphere. **gauss-bonnet-polyhedra** Angle defects of a closed polyhedral surface sum to $2\pi\chi$. **gauss-bonnet-local** For a geodesic polar triangle or an isothermal patch, only with a complete proof. **minimal** Mean curvature zero is the condition for stationary area; catenoid and helicoid are locally isometric. **false-isometric** Cylinder and plane: equal Gauss but different mean curvature. **compact-positive** A compact surface has a point of positive curvature.

# T80 | Hyperbolic geometry | geo-hyperbolic | geo.hyperbolic
Needs: T53, T57.
- **half-plane** Length, isometries by $\mathrm{PSL}_2(\mathbb R)$. **geodesics** Half circles and vertical lines are the shortest paths. **distance** $\cosh d=1+|z-w|^2/(2\,\mathrm{Im}z\,\mathrm{Im}w)$. **disc** The Cayley map. **classification** Elliptic, parabolic, hyperbolic. **area** The area of a triangle is $\pi$ minus its angles, *proofs:* (a) ideal vertices and integration; (b) additivity. **angles-determine** Triangles with equal angles are congruent. **laws** Hyperbolic cosine laws. **parallels** Several lines through a point miss a given line. **triangle-exists** Triangles with given angles of sum below $\pi$. **modular** A fundamental domain of $\mathrm{PSL}_2(\mathbb Z)$ has area $\pi/3$. **circle-growth** Circumference and area of discs.

# T81 | Differential forms | ana-forms | ana.forms
Needs: T09, T24, T26.
- **form** Forms on open sets of $\mathbb R^n$, exterior derivative, $dd=0$. **pullback** **stokes-cube** Stokes for smooth singular cubes and chains. **green** Green's theorem for a region between graphs. **poincare-lemma** On star-shaped open sets, by an explicit operator. **winding** Closed but not exact on the punctured plane; the integral is the winding number. **cauchy** Cauchy's theorem for $C^1$ holomorphic functions as a case. **no-retraction** No smooth retraction of a ball onto its sphere. **divergence** Divergence theorem for a ball or a box. **false-exact** **maxwell** Gradient, rotation and divergence as one operator. **degree** Change of variables for proper maps, only with a complete proof.

# T82 | Lebesgue measure and differentiation | ana-lebesgue | ana.lebesgue
Needs: T28.
- **caratheodory** Outer measures and measurable sets. **lebesgue** Lebesgue measure on $\mathbb R^n$ exists and is the only translation invariant Borel measure with value 1 on the unit cube. **linear** $\lambda(AE)=|\det A|\lambda(E)$. **change-of-variables** For $C^1$ diffeomorphisms of open sets. **vitali-cover** The covering lemma with factor 3. **maximal** The Hardy–Littlewood weak inequality. **differentiation** Lebesgue's differentiation theorem. **monotone** Monotone functions are differentiable almost everywhere, by the rising sun lemma. **absolutely-continuous** The fundamental theorem for absolutely continuous functions. **false-cantor** The Cantor function. **brunn-minkowski** For compact sets, by boxes; isoperimetric inequality as a consequence. **polar**

# T83 | Conformal maps and entire functions | ana-conformal | ana.conformal
Needs: T27.
- **hurwitz** **montel** Locally bounded families are normal. **riemann-mapping** Nonempty simply connected proper open subsets of $\mathbb C$ (with holomorphic square roots). **annuli** Conformal annuli have equal ratios of radii. **products** Convergent infinite products. **weierstrass** Entire functions with given zeros. **mittag-leffler** Principal parts prescribed. **jensen** Jensen's formula. **hadamard-order** Order and exponent of convergence, only the inequality. **runge** For compact sets with connected complement. **bloch-picard** Little Picard theorem. **phragmen-lindeloef** Three lines theorem. **false-runge** $1/z$ on a circle.

# T84 | Elliptic functions | ana-elliptic | ana.elliptic
Needs: T27, T57.
- **liouville** Residue sum zero, equally many zeros and poles, sum of zeros minus poles in the lattice. **weierstrass** $\wp$ converges and is periodic. **equation** $\wp'^2=4\wp^3-g_2\wp-g_3$ with nonzero discriminant. **field** All elliptic functions are rational in $\wp,\wp'$. **addition** The addition theorem, *proofs:* (a) three collinear points; (b) comparison of poles. **curve** Bijection of $\mathbb C/\Lambda$ with the cubic. **sigma** Functions with given divisor. **pendulum** An elliptic integral gives the period. **agm** Gauss: the arithmetic–geometric mean and a complete integral. **false-one-pole** No elliptic function has exactly one simple pole.

# T85 | Elliptic curves | nt-elliptic | nt.elliptic
Needs: T56, T68.
- **group** The chord and tangent law on $y^2=x^3+ax+b$ with nonzero discriminant, characteristic not 2 or 3, associativity by a complete route. **torsion-reduction** Reduction at good odd primes is injective on torsion prime to $p$. **nagell-lutz** **two-torsion** **descent** Weak Mordell for full rational 2-torsion. **height** Heights and the quadratic behaviour. **mordell** Finite generation for full rational 2-torsion. **congruent** The congruent number problem and $y^2=x^3-n^2x$; $1$ is not congruent, cite held infinite descent. **singular** Nodal and cuspidal cubics. **count** Points modulo $p$ for $y^2=x^3-x$, $p\equiv3$ mod 4. **false-cubic** A smooth cubic without rational point: $3x^3+4y^3+5z^3=0$ is hard; use an example with a local obstruction.

# T86 | Modular forms | nt-modular-forms | nt.modforms
Needs: T73, T84, T80.
- **forms** Holomorphic forms for $\mathrm{SL}_2(\mathbb Z)$. **eisenstein** $q$-expansions with divisor sums. **valence** The formula $k/12$. **dimension** $M_*=\mathbb C[E_4,E_6]$. **delta** $\Delta=(E_4^3-E_6^2)/1728$. **sigma-seven** $\sigma_7(n)=\sigma_3(n)+120\sum\sigma_3(m)\sigma_3(n-m)$. **product** $\Delta=q\prod(1-q^n)^{24}$. **hecke** $\tau$ is multiplicative, by Hecke operators. **j** The invariant $j$ is a bijection from the quotient. **theta-lattices** Theta series of even unimodular lattices, rank divisible by 8. **e8** $240\sigma_3(n)$ vectors. **four-squares** Jacobi's formula, only with a complete proof.

# T87 | Primes and analysis | nt-analytic | nt.analytic
Needs: T27, T14, T73.
- **euler-product** For real $s>1$ and complex half planes. **zeta-strip** Continuation to $\mathrm{Re}\,s>0$ with a simple pole. **no-zeros** No zeros on $\mathrm{Re}\,s=1$, by $3+4\cos+\cos2$. **tauberian** Newman's theorem. **prime-number-theorem** *Proof:* Newman. **characters** Orthogonality (cite). **l-one** $L(1,\chi)\ne0$, *proofs:* (a) Landau's lemma; (b) an elementary sum for real characters. **dirichlet** Dirichlet's theorem on progressions. **density** The Dirichlet density. **mertens** Mertens' estimates with elementary proof. **von-mangoldt** **false-density** A set of primes with Dirichlet density but no natural density, only with a complete proof.

# T88 | Additive number theory | nt-additive | nt.additive
Needs: T19, T76.
- **egz** Erdős–Ginzburg–Ziv, *proofs:* (a) Chevalley–Warning; (b) Cauchy–Davenport. **schnirelmann** Schnirelmann density, sums of sequences with positive density. **mann** Only if complete. **brun** Upper bound for twin primes and convergence of the reciprocals. **goldbach-schnirelmann** Every integer above 1 is a sum of boundedly many primes. **roth** Three-term progressions by Fourier analysis. **behrend** Large sets without three-term progressions. **sidon** Sets with different sums: upper bound and Singer or Erdős–Turán construction. **schur** cite held. **waring-hilbert** Only if complete. **false-basis** The primes with 0 and 1 have Schnirelmann density zero.

# T89 | Transcendental numbers | nt-transcendence | nt.transc
Needs: T18, T67.
- **e-irrational** (cite if held) **pi-irrational** Niven. **e-transcendental** Hermite. **pi-transcendental** Lindemann. **lindemann-weierstrass** Linear independence of exponentials of distinct algebraic numbers. **consequences** Logarithms, sines, squaring the circle. **zeta-three** Apéry by Beukers' integrals, only if complete. **gelfond-schneider** $2^{\sqrt2}$, only if complete. **thue-siegel-lemma** Small integer solutions of linear equations. **false-sum** Sums of transcendental numbers can be algebraic.

# T90 | Group cohomology | grp-cohomology | grp.cohomology
Needs: T50.
- **cochains** $H^0,H^1,H^2$ by cocycles for a $G$-module. **derivations** $H^1$ and complements. **extensions** $H^2$ and extensions with abelian kernel (cite held forms). **kill** $|G|$ kills $H^n$, $n\ge1$. **schur-zassenhaus** Existence of complements; conjugacy if one factor is solvable. **hilbert90** Cite, as vanishing. **inflation-restriction** **transfer** Transfer and Burnside's normal complement theorem. **cyclic** Periodicity. **shapiro** **schur-multiplier** $H^2(G,\mathbb C^\times)$ and projective representations. **false-split** $Q_8$ does not split.

# T91 | Haar measure and compact groups | top-haar | top.haar
Needs: T28, T72.
- **haar-compact** Existence for compact groups, *proofs:* (a) fixed point theorem of Kakutani type or Markov averaging; (b) covering numbers. **unique** **unitary-trick** Finite-dimensional representations are sums of irreducible ones. **schur-orthogonality** **peter-weyl** Matrix coefficients are dense, by compact operators. **faithful** A compact group with no small subgroups is a matrix group. **circle** Fourier series as a case. **su2** All irreducible representations of $\mathrm{SU}(2)$, characters, Weyl's integration formula. **so3** **false-invariant** No invariant probability on the Borel sets of $\mathbb R$. **von-neumann** Closed subgroups of $\mathrm{GL}_n(\mathbb R)$ have Lie algebras.

# T92 | Partial differential equations | ana-pde | ana.pde
Needs: T72, T82.
- **mean-value** Harmonic functions in $\mathbb R^n$ and mean values. **maximum** Maximum principles for Laplace and heat equation on bounded sets. **poisson-ball** Poisson's formula for the ball. **harnack** **liouville** Bounded harmonic functions on $\mathbb R^n$, *proofs:* (a) two large balls; (b) derivative bounds. **perron** Dirichlet's problem with barriers. **false-dirichlet** The punctured disc. **weyl-lemma** **heat-kernel** Solution on $\mathbb R^n$ for bounded continuous data. **wave** d'Alembert's formula, energy, finite speed. **burgers** Characteristics and breakdown. **eigenvalues** Dirichlet eigenvalues on an interval and a box, Weyl's count.

# T93 | Approximation and numerical analysis | ana-approximation | ana.approx
Needs: T24, T29.
- **interpolation** Lagrange, error formula. **chebyshev** Extremal property. **equioscillation** Best uniform approximation. **legendre** Orthogonal polynomials: recursion and real simple zeros. **gauss-quadrature** Positive weights and exactness. **runge-phenomenon** Interpolation at equal steps can diverge, with proof. **newton** Quadratic convergence. **splines** Cubic splines minimise bending. **power-iteration** **qr-condition** Condition numbers. **euler-method** Error bound. **jackson** **false-interpolation** Faber: for every table some continuous function fails.

# T94 | Algorithms and complexity | logic-complexity | logic.complexity
Needs: T41.
- **turing-time** Time and space classes, with a fixed machine model. **hierarchy** Time hierarchy for time-constructible bounds. **np** Certificates. **cook-levin** SAT is NP-complete. **reductions** 3-colouring, clique, subset sum. **savitch** **immerman** Nondeterministic space is closed under complement. **sorting** Comparison bound. **fast-fourier** The FFT and polynomial multiplication. **strassen** **miller-rabin** Correctness and error bound. **karp-lipton** Only if complete. **baker-gill-solovay** Oracles relative to which P is or is not NP. **false-search** Decision is easier than search: for SAT it is not.

# T95 | Ordinals and combinatorial set theory | logic-sets | logic.sets
Needs: T40.
- **ordinal** Von Neumann ordinals, induction and recursion. **arithmetic** Sum, product, power; Cantor normal form. **goodstein** Goodstein sequences end. **hydra** Hercules always wins. **alephs** Cofinality, regular successors, König's theorem. **fodor** Pressing down. **club** Club sets and Solovay's splitting only for the easy case. **ramsey-uncountable** $2^{\aleph_0}\not\to(\aleph_1)^2_2$ and Erdős–Rado. **suslin** Aronszajn trees. **ch-equivalents** Sierpiński's theorem on the plane; Erdős on analytic functions. **ultraproduct** Łoś' theorem (cite if held). **false-power** Ordinal and cardinal exponentiation differ.

# T96 | Knots | top-knots | top.knots
Needs: T67.
- **diagram** Knots as diagrams modulo Reidemeister moves; the geometric theorem is quoted, never used in a certificate. **tricolour** Fox colourings by a linear system. **trefoil** It is not trivial. **linking** Linking number. **bracket** Kauffman's bracket. **jones** The Jones polynomial distinguishes the two trefoils. **skein** **alternating** Span of the bracket and crossing numbers of reduced alternating diagrams. **group** Wirtinger presentation, invariant under the moves. **determinant** **unknotting** Unknotting number bounds. **false-linking** The Whitehead link has linking number zero.

# T97 | Symmetric group representations | grp-symmetric | grp.symmetric
Needs: T44, T66.
- **modules** Tabloids and Specht modules over $\mathbb Q$. **submodule** James' submodule theorem. **irreducible** Specht modules are all irreducible modules in characteristic 0. **basis** Standard polytabloids, dimension. **branching** *Proofs:* (a) polytabloids; (b) Jucys–Murphy elements. **frobenius** Frobenius' character formula. **murnaghan** The Murnaghan–Nakayama rule. **young-rule** **schur-weyl** Double centraliser on tensors. **jucys-murphy** Contents as eigenvalues. **s4** The table of $S_4$ as an example. **false-restriction** Restriction is not always irreducible.
