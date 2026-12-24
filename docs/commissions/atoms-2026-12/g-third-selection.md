# Third selection

Selected by Opus 5.6 on 23 December 2026, after the first 77 families were written. It fills fields in which the library held nothing. The rules are those of the [README](README.md). Corrections found by GPT-6.3 Astra stand under each family and replace the text above them.

# T78 | Curves in the plane and in space | geo-curves | geo.curves
Needs: T24, T25, T27.
- **curvature** Regular $C^2$ curves, arc length, signed curvature; a plane curve is determined by its curvature up to a direct isometry. **frenet** Space curves with positive curvature: Frenet's equations, existence and uniqueness. **rotation-index** Hopf: a simple closed $C^1$ plane curve has rotation index 1 or −1. **convex** A simple closed curve is convex exactly if its curvature does not change sign. **four-vertex** For convex closed $C^3$ curves. **fenchel** Total curvature of a closed space curve is at least $2\pi$. **crofton** Length as a mean number of intersections with lines. **barbier** Curves of constant width $w$ have length $\pi w$, *proofs:* (a) Crofton; (b) support function. **isoperimetric** A new proof by the support function or by Crofton (the Fourier proof is held). **cycloid** The cycloid is the curve of equal descent times. **evolute** **false-closed** A closed curve whose curvature is periodic need not close.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *curvature* (to be made precise): Curvature as a function of an arbitrary parameter does not determine the curve. Instead: Prescribe signed curvature as a function of oriented arc length on a fixed interval.
- *frenet* (to be made precise): Positive curvature alone does not determine a space curve. Instead: Prescribe curvature and torsion, with arc length and initial oriented frame, for regular $C^3$ curves.
- *rotation-index, convex, four-vertex* (to be made precise): Regularity, simplicity and endpoint matching matter. Instead: Use regular embeddings of the circle, respectively $C^1,C^2,C^3$, and count distinct critical points of curvature, including the circle case.
- *fenchel* (to be made precise): An arbitrary closed curve can be constant. Instead: Require a regular closed $C^2$ curve or define total curvature for nonconstant rectifiable curves.
- *crofton* (to be made precise): There is no uniform probability measure on all lines. Instead: Write $L=\tfrac12\int_0^\pi\int_{\mathbb R}N(\theta,p)\,dp\,d\theta$, counting parameter preimages.
- *barbier* (to be made precise): The support-function differentiation route excludes nonsmooth constant-width bodies. Instead: Prove the perimeter formula by approximation or state the smooth positive-curvature restriction explicitly.
- *isoperimetric* (already held): `ana.fourier.isoperimetric` already covers signed area of arbitrary periodic constant-speed $C^1$ curves, with equality. Instead: Attach a new proof there only if it covers that scope. A convex support-function proof alone does not.
- *cycloid* (to be made precise): Equal descent times need a specified dynamical problem. Instead: State frictionless descent from rest under uniform gravity to the lowest point of an inverted cycloidal arch.
- *false-closed* (to be made precise): A closed curve necessarily closes. Instead: Refute “periodic curvature implies closure” using $\kappa(s)=\cos s$, whose tangent has strictly positive horizontal component.
- *rotation-index, convex, four-vertex* (hard to certify): The global turning theorem and supporting-line arguments require substantial plane-curve topology absent from the pin. Instead: Commission the turning theorem and its polygonal approximation separately.
- *crofton, fenchel* (hard to certify): Counting intersections and integrating them needs substantial geometric integration machinery. Instead: Establish polygonal Crofton and an explicit limiting theorem before the smooth versions.
- *fenchel* (worth adding): The tangent indicatrix explains the constant geometrically. Instead: Show that a closed curve’s unit tangents cannot lie in an open hemisphere, then prove the spherical length bound.

# T79 | Surfaces | geo-surfaces | geo.surfaces
Needs: T78, T07.
- **forms** First and second fundamental form of a regular $C^3$ patch. **gauss-curvature** Principal curvatures, Gauss and mean curvature. **egregium** Theorema egregium. **geodesics** Equation, constant speed, shortest curves are geodesics. **clairaut** Surfaces of revolution. **angle-defect** Girard's theorem for the sphere. **gauss-bonnet-polyhedra** Angle defects of a closed polyhedral surface sum to $2\pi\chi$. **gauss-bonnet-local** For a geodesic polar triangle or an isothermal patch, only with a complete proof. **minimal** Mean curvature zero is the condition for stationary area; catenoid and helicoid are locally isometric. **false-isometric** Cylinder and plane: equal Gauss but different mean curvature. **compact-positive** A compact surface has a point of positive curvature.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *forms, gauss-curvature* (to be made precise): The second fundamental form and signed mean curvature depend on the normal. Instead: Choose a unit normal and fix the shape-operator sign and mean-curvature convention.
- *geodesics* (to be made precise): Arbitrarily parametrised minimisers need not satisfy the affine geodesic equation. Instead: Require constant speed and interior local minimisation among competing curves.
- *angle-defect* (to be made precise): Girard’s formula needs a radius and a specified triangular region. Instead: Use a convex geodesic triangle on a sphere of radius $R$, with area $R^2(A+B+C-\pi)$.
- *gauss-bonnet-local* (to be made precise): An isothermal patch alone specifies neither region nor boundary contributions. Instead: Give the oriented disc formula with geodesic curvature and exterior turning angles.
- *minimal* (to be made precise): Stationarity depends on allowed variations. Instead: Use compactly supported normal variations or fixed boundary, and distinguish stationarity from minimisation.
- *false-isometric* (to be made precise): The cylinder and plane are locally isometric, globally different. Instead: Specify the false implication, either equal Gaussian curvature forces equal mean curvature or local isometry preserves mean curvature.
- *compact-positive* (to be made precise): A compact planar disc is a counterexample. Instead: Require a nonempty compact boundaryless regular surface immersed in $\mathbb R^3$.
- *egregium, geodesics, gauss-bonnet-local, minimal* (hard to certify): The pin lacks a ready surface-patch calculus covering these routes. Instead: Split off coordinate identities, first variation and oriented boundary integration before commissioning the global claims.
- *compact-positive* (worth adding): A supporting sphere gives a short extrinsic proof. Instead: Maximise squared distance from a fixed point and bound both principal curvatures using the Hessian.
- *gauss-bonnet-polyhedra* (worth adding): The intrinsic combinatorial proof needs no embedding. Instead: Triangulate, sum face angles and use $3F=2E$ and Euler characteristic.

# T80 | Hyperbolic geometry | geo-hyperbolic | geo.hyperbolic
Needs: T53, T57.
- **half-plane** Length, isometries by $\mathrm{PSL}_2(\mathbb R)$. **geodesics** Half circles and vertical lines are the shortest paths. **distance** $\cosh d=1+|z-w|^2/(2\,\mathrm{Im}z\,\mathrm{Im}w)$. **disc** The Cayley map. **classification** Elliptic, parabolic, hyperbolic. **area** The area of a triangle is $\pi$ minus its angles, *proofs:* (a) ideal vertices and integration; (b) additivity. **angles-determine** Triangles with equal angles are congruent. **laws** Hyperbolic cosine laws. **parallels** Several lines through a point miss a given line. **triangle-exists** Triangles with given angles of sum below $\pi$. **modular** A fundamental domain of $\mathrm{PSL}_2(\mathbb Z)$ has area $\pi/3$. **circle-growth** Circumference and area of discs.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *half-plane, classification* (to be made precise): $\mathrm{PSL}_2(\mathbb R)$ gives the orientation-preserving isometries, and the identity needs separate treatment. Instead: Classify nonidentity orientation-preserving elements by absolute trace and fixed points.
- *disc, geodesics* (already held): `geo.projective.mobius-circles` holds preservation of generalised circles and `ana.complex.disc-automorphisms` holds the disc automorphism classification. Instead: Cite both and prove the metric transport and minimising property.
- *geodesics* (to be made precise): Whole lines are not finite shortest paths. Instead: State that the intervening vertical or orthogonal semicircular arc uniquely minimises length up to monotone reparametrisation.
- *area, circle-growth* (to be made precise): The constants depend on metric normalisation. Instead: Fix $ds=|dz|/\operatorname{Im}z$, with curvature $-1$, throughout.
- *area (a), (b)* (same argument): Subdivision into ideal triangles already uses additivity, which alone cannot determine the area constant. Instead: Keep direct integration and give a separate connection-form or Gauss–Bonnet proof.
- *parallels, triangle-exists* (to be made precise): The point must be off the line and ordinary triangle angles must be positive. Instead: Require $A,B,C>0$ with sum below $\pi$, treating ideal vertices separately.
- *modular* (already held): `geo.lattice.half-plane` and `geo.lattice.half-plane-unique` hold existence and interior uniqueness of reduced representatives. Instead: Cite them, handle boundary identifications up to null sets and integrate $y^{-2}$ over the region.
- *area, angles-determine, triangle-exists* (hard to certify): The pinned half-plane metric supplies distances but little synthetic triangle geometry or region integration. Instead: Build explicit normalised triangles and their angle and integration lemmas first.
- *geodesics* (worth adding): A vertical calibration explains both shortest length and uniqueness. Instead: Bound length below by the absolute change in $\log y$, analyse equality and transport by Möbius maps.

# T81 | Differential forms | ana-forms | ana.forms
Needs: T09, T24, T26.
- **form** Forms on open sets of $\mathbb R^n$, exterior derivative, $dd=0$. **pullback** **stokes-cube** Stokes for smooth singular cubes and chains. **green** Green's theorem for a region between graphs. **poincare-lemma** On star-shaped open sets, by an explicit operator. **winding** Closed but not exact on the punctured plane; the integral is the winding number. **cauchy** Cauchy's theorem for $C^1$ holomorphic functions as a case. **no-retraction** No smooth retraction of a ball onto its sphere. **divergence** Divergence theorem for a ball or a box. **false-exact** **maxwell** Gradient, rotation and divergence as one operator. **degree** Change of variables for proper maps, only with a complete proof.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *form, pullback* (to be made precise): $d^2=0$ and naturality require differentiability hypotheses. Instead: Use smooth forms and smooth maps, or state the precise finite regularity separately.
- *poincare-lemma* (to be made precise): Closed zero-forms need not be exact. Instead: Require positive degree and give the degree-zero constant-function exception.
- *winding* (already held): `top.loops.winding` holds lift-based winding and `top.loops.degree-homotopy` holds the circle degree criterion. Instead: Prove the integral identification for piecewise $C^1$ loops using $(x\,dy-y\,dx)/(2\pi(x^2+y^2))$.
- *cauchy* (already held): `ana.complex.goursat`, `ana.complex.primitive` and `ana.complex.cauchy-formula` hold triangle and disc cases. Instead: Give the forms proof for boundaries of specified regions lying entirely in the holomorphic domain.
- *no-retraction* (already held): `top.loops.no-retraction` already excludes even continuous retractions in dimension two. Instead: Give the smooth arbitrary-dimensional Stokes proof, with positive radius and dimension.
- *false-exact, winding* (same argument): The punctured-plane angular form already refutes closed implies exact. Instead: Make the angular form the witness of the false claim and link its period computation.
- *maxwell* (to be made precise): Gradient, curl and divergence require identifications beyond $d$. Instead: Specify oriented Euclidean three-space, metric duality and the Hodge star.
- *degree* (to be made precise): Unsigned change of variables counts multiplicity, not degree. Instead: Require oriented equal-dimensional manifolds, proper smooth map, connected target and compactly supported top form, using signed pullback.
- *stokes-cube, no-retraction, degree* (hard to certify): The pin has exterior differentiation and box divergence but lacks this full chain, sphere and degree infrastructure. Instead: Separate cubical Stokes, boundary parametrisation and regular-value degree theory into successive tickets.
- *poincare-lemma* (worth adding): A homotopy identity explains why the operator works. Instead: Derive $dK+Kd=H_1^*-H_0^*$ by integration along the interval and specialise to radial contraction.

# T82 | Lebesgue measure and differentiation | ana-lebesgue | ana.lebesgue
Needs: T28.
- **caratheodory** Outer measures and measurable sets. **lebesgue** Lebesgue measure on $\mathbb R^n$ exists and is the only translation invariant Borel measure with value 1 on the unit cube. **linear** $\lambda(AE)=|\det A|\lambda(E)$. **change-of-variables** For $C^1$ diffeomorphisms of open sets. **vitali-cover** The covering lemma with factor 3. **maximal** The Hardy–Littlewood weak inequality. **differentiation** Lebesgue's differentiation theorem. **monotone** Monotone functions are differentiable almost everywhere, by the rising sun lemma. **absolutely-continuous** The fundamental theorem for absolutely continuous functions. **false-cantor** The Cantor function. **brunn-minkowski** For compact sets, by boxes; isoperimetric inequality as a consequence. **polar**

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *lebesgue* (to be made precise): Borel measure and its completion are different objects. Instead: State uniqueness on the Borel sigma-algebra, then construct the completed Lebesgue measure separately.
- *linear* (to be made precise): Singular maps and infinite measure require the $0\cdot\infty$ case. Instead: State the measurable-set version, prove singular images null separately and specify completed measurability.
- *vitali-cover* (to be made precise): Factor three is unjustified for an arbitrary infinite family selected by approximate maximal radii. Instead: Use a finite family of balls with largest-first selection, or factor five for bounded-radius arbitrary families.
- *maximal, differentiation* (to be made precise): The averaging basis and integrability class determine the claims. Instead: Specify centred Euclidean balls, $L^1$ weak type and $L^1_{\mathrm{loc}}$ differentiation almost everywhere.
- *absolutely-continuous* (to be made precise): Almost-everywhere differentiability alone does not yield the fundamental theorem. Instead: State the equivalence on a compact interval with representation by an $L^1$ indefinite integral.
- *false-cantor* (already held): `ana.measure.cantor-set` holds compactness, cardinality and nullity of the underlying set. Instead: Cite it and construct the continuous nonconstant staircase with derivative zero almost everywhere.
- *brunn-minkowski* (to be made precise): Empty compact sets invalidate the sum inequality. Instead: Require nonempty compact sets and dimension $n\ge1$. Specify the perimeter notion and limiting argument for isoperimetry.
- *brunn-minkowski* (already held): `ana.fourier.isoperimetric` holds the planar curve inequality. Instead: Distinguish the higher-dimensional perimeter theorem and identify exactly which planar corollary follows.
- *polar* (already held): `ana.integral.gaussian` and its proof comparison already use the planar radial Gaussian calculation. Instead: Prove the general polar integration theorem with its Jacobian and angular measure.
- *monotone* (hard to certify): The rising-sun route needs a full interval decomposition and Dini-derivative comparison. Instead: Commission those lemmas explicitly before the almost-everywhere theorem.
- *brunn-minkowski* (hard to certify): The box approximation, dissection and passage from parallel volume to perimeter are separate major developments. Instead: Split the finite-box inequality, compact approximation and smooth-boundary consequence.
- *differentiation* (worth adding): The weak maximal inequality has a particularly transparent application. Instead: Approximate by continuous compactly supported functions and bound the exceptional oscillation sets.

# T83 | Conformal maps and entire functions | ana-conformal | ana.conformal
Needs: T27.
- **hurwitz** **montel** Locally bounded families are normal. **riemann-mapping** Nonempty simply connected proper open subsets of $\mathbb C$ (with holomorphic square roots). **annuli** Conformal annuli have equal ratios of radii. **products** Convergent infinite products. **weierstrass** Entire functions with given zeros. **mittag-leffler** Principal parts prescribed. **jensen** Jensen's formula. **hadamard-order** Order and exponent of convergence, only the inequality. **runge** For compact sets with connected complement. **bloch-picard** Little Picard theorem. **phragmen-lindeloef** Three lines theorem. **false-runge** $1/z$ on a circle.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *hurwitz, montel* (to be made precise): Connectedness and the identically-zero exception matter for Hurwitz, and Montel needs holomorphic families. Instead: State locally uniform convergence on a domain, with zero-free limit or identically zero, and sequential compactness on compact subsets.
- *annuli* (to be made precise): A radii ratio requires genuine finite annuli. Instead: Use $0<r<R<\infty$ and biholomorphic equivalence, treating punctured and unbounded cases separately.
- *products* (already held): `ana.gamma.sine` holds the real sine product. Instead: Give the general locally uniform holomorphic product criterion, distinguishing convergence from nonzero convergence.
- *weierstrass, mittag-leffler* (to be made precise): Arbitrary prescribed sets can accumulate in the domain. Instead: Require locally finite supports, finite positive zero multiplicities and finite principal parts.
- *jensen, hadamard-order* (to be made precise): The centre may be a zero and the zero function has no finite zero divisor. Instead: Exclude the zero function, factor the central zero and state boundary-zero conventions and the exponent inequality.
- *runge, false-runge* (to be made precise): Continuity on a compact set is insufficient for the elementary Runge route, and rational approximation permits $1/z$ itself. Instead: Assume holomorphicity on a neighbourhood and ask for uniform polynomial approximation. Use the unit circle witness.
- *phragmen-lindeloef* (to be made precise): Boundary bounds alone do not control an infinite strip. Instead: Require boundedness on the strip and continuity up to its boundaries, or an explicit growth condition.
- *riemann-mapping* (hard to certify): The pinned `RiemannMapping.lean` explicitly contains only partial private results. Instead: Budget separate normal-family, extremal-map and omitted-value square-root steps.
- *bloch-picard* (hard to certify): Bloch discs alone do not contradict omission of two points. Instead: Supply the logarithmic lifting and quantitative omitted-set argument, including a complete Bloch estimate.
- *annuli* (worth adding): The modulus has an elementary invariant proof. Instead: Lift to vertical strips and compare the circular means of the real part using the induced winding number and the inverse map.
- *hurwitz* (worth adding): The local zero-count argument is already accessible. Instead: Apply `ana.complex.rouche` on a small circle isolating a putative zero of the nonzero limit.

# T84 | Elliptic functions | ana-elliptic | ana.elliptic
Needs: T27, T57.
- **liouville** Residue sum zero, equally many zeros and poles, sum of zeros minus poles in the lattice. **weierstrass** $\wp$ converges and is periodic. **equation** $\wp'^2=4\wp^3-g_2\wp-g_3$ with nonzero discriminant. **field** All elliptic functions are rational in $\wp,\wp'$. **addition** The addition theorem, *proofs:* (a) three collinear points; (b) comparison of poles. **curve** Bijection of $\mathbb C/\Lambda$ with the cubic. **sigma** Functions with given divisor. **pendulum** An elliptic integral gives the period. **agm** Gauss: the arithmetic–geometric mean and a complete integral. **false-one-pole** No elliptic function has exactly one simple pole.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *liouville* (to be made precise): The zero function has no finite zero divisor, and counting on a closed cell duplicates boundary points. Instead: Use a nonzero meromorphic elliptic function, multiplicities and a translated fundamental parallelogram avoiding divisor points on its boundary.
- *liouville* (already held): `ana.complex.residue` and `ana.complex.argument` hold the disc residue and zero-count formulas. Instead: Extend to parallelograms and meromorphic logarithmic derivatives before pairing opposite edges.
- *weierstrass, equation* (to be made precise): The series and differential equation require exclusions at lattice poles. Instead: Use a rank-two real lattice, locally uniform convergence off it and meromorphic identities, with a separate nonzero-discriminant proof.
- *addition, curve* (to be made precise): The generic slope formula fails at equal or opposite points and the origin is a pole. Instead: State the generic identity, tangent and vertical exceptions, and send the lattice class to the projective point at infinity.
- *sigma* (to be made precise): Arbitrary divisors are not principal on the torus. Instead: Require degree zero and Abel sum zero modulo the lattice, then supply the exponential correction to the sigma product.
- *pendulum* (already held): `ana.ode.eg-pendulum` holds energy conservation and the period comparison. Instead: Derive $T=4K(\sin(\theta_0/2))$ in its normalised units for release from rest with $0<\theta_0<\pi$.
- *agm* (to be made precise): Zero arguments can make the complete integral divergent. Instead: Require $a,b>0$ and state the normalisation $\int_0^{\pi/2}(a^2\cos^2t+b^2\sin^2t)^{-1/2}dt=\pi/(2\operatorname{AGM}(a,b))$.
- *false-one-pole* (to be made precise): The proposed refuted claim is true if the simple pole is the sole pole modulo the lattice. Instead: Refute existence of an elliptic function with exactly one pole modulo the lattice, of order one, using its nonzero residue.
- *field, addition, curve, sigma* (hard to certify): The pin supplies $\wp,\wp'$ and their equation but lacks the full torus divisor, sigma and uniformisation development. Instead: Split the divisor calculus and degree-two fibre theorem from the field, cubic and sigma applications.
- *field* (worth adding): The even-odd decomposition exposes the quadratic extension. Instead: Show every even elliptic function descends through $\wp$, then divide the odd part by $\wp'$.

# T85 | Elliptic curves | nt-elliptic | nt.elliptic
Needs: T56, T68.
- **group** The chord and tangent law on $y^2=x^3+ax+b$ with nonzero discriminant, characteristic not 2 or 3, associativity by a complete route. **torsion-reduction** Reduction at good odd primes is injective on torsion prime to $p$. **nagell-lutz** **two-torsion** **descent** Weak Mordell for full rational 2-torsion. **height** Heights and the quadratic behaviour. **mordell** Finite generation for full rational 2-torsion. **congruent** The congruent number problem and $y^2=x^3-n^2x$; $1$ is not congruent, cite held infinite descent. **singular** Nodal and cuspidal cubics. **count** Points modulo $p$ for $y^2=x^3-x$, $p\equiv3$ mod 4. **false-cubic** A smooth cubic without rational point: $3x^3+4y^3+5z^3=0$ is hard; use an example with a local obstruction.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *group, two-torsion* (to be made precise): The affine cubic omits the identity and rational two-torsion depends on the base field. Instead: Include $O$, all exceptional chord cases and precisely the points $(r,0)$ for roots in the field.
- *torsion-reduction* (to be made precise): The field, integral model and reduction map have not been specified. Instead: Work over $\mathbb Q$ with good reduction at $p$, mapping the prime-to-$p$ torsion into $E(\mathbb F_p)$.
- *nagell-lutz* (to be made precise): Integral coefficients and a discriminant convention are essential. Instead: For integral $a,b$ and nonidentity rational torsion require integral coordinates and $y=0$ or $y^2\mid4a^3+27b^2$.
- *descent, mordell* (to be made precise): Full rational two-torsion alone does not specify the arithmetic field or weak conclusion. Instead: Over $\mathbb Q$ prove finiteness of $E(\mathbb Q)/2E(\mathbb Q)$, including exceptional Kummer-map values at roots and $O$.
- *height* (to be made precise): Naïve height is not exactly quadratic. Instead: State bounded duplication error for logarithmic $x$-height and exact quadraticity for canonical height, fixing the factor of two.
- *congruent* (already held): `nt.squares.fermat-four` rules out two square legs, not square area. Instead: Supply the distinct descent excluding integer right triangles of nonzero square area, then deduce that $1$ is not congruent.
- *congruent* (to be made precise): The point at infinity and rational two-torsion do not produce triangles. Instead: Require positive integer $n$ and a rational point with $y\ne0$, giving both conversion formulas.
- *singular* (to be made precise): A nonsplit node need not give the multiplicative group over the ground field. Instead: Describe the smooth locus with identity, distinguishing split node, nonsplit torus and cusp.
- *count* (to be made precise): The affine and projective counts differ. Instead: State $p$ affine points and $p+1$ projective points for primes $p\equiv3\pmod4$.
- *torsion-reduction, nagell-lutz* (hard to certify): Good-reduction definitions do not supply the required formal-group kernel argument. Instead: Commission local parameter expansions, valuation estimates and torsion exclusion separately.
- *descent, mordell* (hard to certify): The pinned height parallelogram law does not provide complete arithmetic two-descent. Instead: Split off Kummer kernel, finite square-class support, height finiteness and descent to generators.
- *false-cubic* (worth adding): A direct local obstruction avoids the Selmer cubic. Instead: Use $X^3+2Y^3+4Z^3=0$. The three nonzero terms have distinct $2$-adic valuations modulo three.
- *count* (worth adding): Cancellation explains the exact count. Instead: Pair $x$ with $-x$ in the quadratic-character sum, retaining the zero terms.

# T86 | Modular forms | nt-modular-forms | nt.modforms
Needs: T73, T84, T80.
- **forms** Holomorphic forms for $\mathrm{SL}_2(\mathbb Z)$. **eisenstein** $q$-expansions with divisor sums. **valence** The formula $k/12$. **dimension** $M_*=\mathbb C[E_4,E_6]$. **delta** $\Delta=(E_4^3-E_6^2)/1728$. **sigma-seven** $\sigma_7(n)=\sigma_3(n)+120\sum\sigma_3(m)\sigma_3(n-m)$. **product** $\Delta=q\prod(1-q^n)^{24}$. **hecke** $\tau$ is multiplicative, by Hecke operators. **j** The invariant $j$ is a bijection from the quotient. **theta-lattices** Theta series of even unimodular lattices, rank divisible by 8. **e8** $240\sigma_3(n)$ vectors. **four-squares** Jacobi's formula, only with a complete proof.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *forms, eisenstein* (to be made precise): Holomorphicity at the cusp and the weight-two exception matter. Instead: Define the cusp condition and use normalised $E_k$ for even $k\ge4$, treating $E_2$ separately.
- *valence* (to be made precise): Unweighted zero counts are wrong at elliptic points. Instead: For a nonzero meromorphic modular form include cusp order and weights $1/2$ at $i$, $1/3$ at $\rho$, counting other orbits once.
- *dimension* (to be made precise): The polynomial-ring claim alone leaves the requested dimensions implicit. Instead: Prove graded generation and algebraic independence and state the dimension formula including weights zero and two.
- *delta, product* (to be made precise): Normalisation and nome determine the constant. Instead: Use $q=e^{2\pi iz}$, $E_4,E_6$ with constant term one and $\Delta=q+O(q^2)$.
- *sigma-seven* (to be made precise): The convolution endpoints are undefined. Instead: Take $n\ge1$ and sum over $1\le m<n$. The coefficient $120$ is correct.
- *hecke* (to be made precise): Multiplicativity is not complete multiplicativity. Instead: State the coprime law and the prime-power recurrence with coefficient $p^{11}$.
- *j* (to be made precise): The quotient and codomain are unspecified. Instead: Give $\mathrm{PSL}_2(\mathbb Z)\backslash\mathbb H\to\mathbb C$, or its compactification to the Riemann sphere.
- *theta-lattices* (already held): `ana.gamma.theta` holds the one-dimensional Gaussian theta transformation. Instead: Prove the lattice Poisson transformation for positive-definite even unimodular lattices and derive rank divisibility by eight.
- *e8* (to be made precise): The norm convention and zero coefficient are missing. Instead: Count vectors of squared norm $2n$ for $n\ge1$, with one vector at zero.
- *four-squares* (already held): `nt.squares.four-squares` holds existence and `nt.squares.euler-four` the four-square identity. Instead: Prove the ordered signed count $r_4(n)=8\sum_{d\mid n,\,4\nmid d}d$ for $n\ge1$.
- *valence, j* (hard to certify): The pinned level-one ring and dimension results do not supply the requested contour and orbit-multiplicity argument. Instead: Commission boundary-zero perturbation, elliptic stabilisers and the valence calculation separately.
- *hecke, four-squares* (hard to certify): The pin lacks a complete Hecke action on classical forms and the required level-four theta comparison. Instead: Split Hecke coefficient formulas from multiplicativity and commission the level-four transformation and dimension argument separately.
- *dimension* (worth adding): Division by the discriminant makes the dimension recurrence transparent. Instead: Subtract a monomial with matching constant term, divide the cusp remainder by the nowhere-vanishing $\Delta$, and induct on weight.

# T87 | Primes and analysis | nt-analytic | nt.analytic
Needs: T27, T14, T73.
- **euler-product** For real $s>1$ and complex half planes. **zeta-strip** Continuation to $\mathrm{Re}\,s>0$ with a simple pole. **no-zeros** No zeros on $\mathrm{Re}\,s=1$, by $3+4\cos+\cos2$. **tauberian** Newman's theorem. **prime-number-theorem** *Proof:* Newman. **characters** Orthogonality (cite). **l-one** $L(1,\chi)\ne0$, *proofs:* (a) Landau's lemma; (b) an elementary sum for real characters. **dirichlet** Dirichlet's theorem on progressions. **density** The Dirichlet density. **mertens** Mertens' estimates with elementary proof. **von-mangoldt** **false-density** A set of primes with Dirichlet density but no natural density, only with a complete proof.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *euler-product* (already held): `nt.primes.euler-product` holds a finite harmonic-product bound, not the infinite zeta identity. Instead: Cite the finite expansion and prove absolute and locally uniform convergence for $\operatorname{Re}s>1$.
- *zeta-strip* (already held): `ana.gamma.zeta-functional` holds the completed theta-integral identity for real $s>1$ and its real continuation. Instead: Prove complex holomorphic continuation off $1$ and residue one, spelling out the complex convergence argument.
- *no-zeros* (to be made precise): The point $s=1$ is a pole, and the trigonometric expression is incomplete. Instead: Use $3+4\cos t+\cos(2t)\ge0$ and prove nonvanishing at $1+it$ for $t\ne0$.
- *tauberian* (to be made precise): Newman’s theorem needs precise boundary continuation and boundedness. Instead: Require bounded locally integrable $f$ on $[0,\infty)$ whose Laplace transform extends holomorphically to a neighbourhood of the closed right half-plane.
- *prime-number-theorem* (already held): `nt.functions.chebyshev-order` and `nt.primes.chebyshev-upper` hold preliminary prime-counting bounds. Instead: Cite the applicable bounds, prove the required Chebyshev-function estimate and derive $\pi(x)\sim x/\log x$.
- *characters* (already held): `grp.abelian.orthogonality-relations` holds both finite abelian orthogonality relations. Instead: Specialise to the unit group and extend characters by zero on nonunits.
- *l-one* (to be made precise): The principal character has a pole and the elementary real-character proof has narrower scope. Instead: Require nonprincipal characters and separate the real-character statement or add the nonreal argument to route (b).
- *dirichlet* (already held): `nt.primes.one-mod-n`, `nt.primes.one-mod-four` and `nt.primes.mod-four` hold special progressions. Instead: Prove the general result for $q\ge1$ and $\gcd(a,q)=1$.
- *density, false-density* (to be made precise): Every set of primes has natural density zero among the positive integers. Instead: Specify relative natural density among primes and Dirichlet density normalised by $\log(1/(s-1))$.
- *mertens* (already held): `nt.functions.mertens-first` holds the first estimate with explicit error at most four, and `nt.primes.reciprocals` holds divergence. Instead: Cite both and commission the reciprocal-sum asymptotic and product estimate with their constants.
- *tauberian, prime-number-theorem* (hard to certify): The pinned Wiener–Ikehara development does not certify Newman’s contour route. Instead: Commission the truncated Laplace transforms, contour deformation and boundary estimates independently.
- *zeta-strip* (worth adding): Partial summation provides a direct continuation independent of theta functions. Instead: Derive $\zeta(s)=s/(s-1)-s\int_1^\infty\{x\}x^{-s-1}\,dx$.
- *false-density* (worth adding): Alternating geometric intervals give a tractable witness. Instead: Take primes in $[4^k,2\cdot4^k)$. Use PNT for relative subsequential limits $1/3,2/3$ and partial summation for Dirichlet density $1/2$.

# T88 | Additive number theory | nt-additive | nt.additive
Needs: T19, T76.
- **egz** Erdős–Ginzburg–Ziv, *proofs:* (a) Chevalley–Warning; (b) Cauchy–Davenport. **schnirelmann** Schnirelmann density, sums of sequences with positive density. **mann** Only if complete. **brun** Upper bound for twin primes and convergence of the reciprocals. **goldbach-schnirelmann** Every integer above 1 is a sum of boundedly many primes. **roth** Three-term progressions by Fourier analysis. **behrend** Large sets without three-term progressions. **sidon** Sets with different sums: upper bound and Singer or Erdős–Turán construction. **schur** cite held. **waring-hilbert** Only if complete. **false-basis** The primes with 0 and 1 have Schnirelmann density zero.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *egz* (already held): `nt.modular.egz`, `nt.modular.egz-prime`, `nt.modular.egz-prime.proof-two-equations`. Instead: Cite all three.
- *egz (b)* (same argument): `nt.modular.egz-prime.proof-sort-and-exchange` already proves the two-element Cauchy–Davenport step. Instead: Cite it.
- *roth* (already held): `ana.finfourier.three-terms` holds the Fourier counting identity and estimate. Instead: Add the density increment and iteration.
- *schur* (already held): `comb.ramsey.schur`. Instead: Cite.
- *schnirelmann, mann* (to be made precise): Sumset inequalities need both sets to contain 0. Instead: Define density using positive integers and adjoin 0 to both sets.
- *goldbach-schnirelmann* (to be made precise): Positive density of sums of primes needs a separate sieve argument. Instead: Prove the second-moment estimate and remove artificial 1s explicitly.
- *false-basis* (to be made precise): The stated density-zero assertion is true. Instead: Refute “every additive basis has positive Schnirelmann density”.
- *brun, goldbach-schnirelmann* (hard to certify): Pinned Selberg sieve lacks the required evaluated sieve estimates. Instead: Separate the sieve estimates and their applications.
- *roth* (hard to certify): Mathlib's combinatorial Roth route does not certify Fourier density increment. Instead: Commission the Fourier increment separately.
- *mann, waring-hilbert* (hard to certify): Full proofs require substantial additional additive machinery. Instead: Leave open pending complete route-specific certificates.
- *sidon* (worth adding): Elementary construction avoids finite projective geometry. Instead: Use $2pi+(i^2\bmod p)$, $0\le i<p$, for odd prime $p$.

# T89 | Transcendental numbers | nt-transcendence | nt.transc
Needs: T18, T67.
- **e-irrational** (cite if held) **pi-irrational** Niven. **e-transcendental** Hermite. **pi-transcendental** Lindemann. **lindemann-weierstrass** Linear independence of exponentials of distinct algebraic numbers. **consequences** Logarithms, sines, squaring the circle. **zeta-three** Apéry by Beukers' integrals, only if complete. **gelfond-schneider** $2^{\sqrt2}$, only if complete. **thue-siegel-lemma** Small integer solutions of linear equations. **false-sum** Sums of transcendental numbers can be algebraic.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *e-irrational* (already held): `nt.approx.e`, `nt.approx.e.proof`. Instead: Cite.
- *pi-irrational* (already held): `nt.approx.pi`, `nt.approx.pi.proof` already give Niven's integral. Instead: Cite.
- *consequences* (already held): `fld.draw.forward`, `fld.draw.required` hold the constructibility obstruction. Instead: Add the application to $\sqrt\pi$.
- *lindemann-weierstrass* (to be made precise): Coefficient field unspecified. Instead: Linear independence over $\overline{\mathbb Q}$.
- *consequences* (to be made precise): Zero arguments and logarithms of 1 need exceptions. Instead: Every nonzero logarithm of a nonzero algebraic number and every sine of a nonzero algebraic number are transcendental.
- *thue-siegel-lemma* (to be made precise): Arbitrary linear systems need not have nonzero small integer solutions. Instead: Give homogeneous integer equations, fewer equations than unknowns, and an explicit height bound.
- *false-sum* (to be made precise): The stated possibility is true. Instead: Refute closure under addition with $t,-t$.
- *e-transcendental, pi-transcendental, lindemann-weierstrass* (hard to certify): Pinned Lindemann development supplies the analytical part only. Instead: Separate Hermite's argument, algebraic symmetrisation and divisibility estimates.
- *zeta-three, gelfond-schneider* (hard to certify): Beukers' denominator estimates and transcendence machinery respectively require substantial independent developments. Instead: Leave open.
- *e-irrational* (worth adding): A different route from the held factorial-tail proof. Instead: Use the positive integral of $e^x x^n(1-x)^n/n!$ and repeated integration by parts.

# T90 | Group cohomology | grp-cohomology | grp.cohomology
Needs: T50.
- **cochains** $H^0,H^1,H^2$ by cocycles for a $G$-module. **derivations** $H^1$ and complements. **extensions** $H^2$ and extensions with abelian kernel (cite held forms). **kill** $|G|$ kills $H^n$, $n\ge1$. **schur-zassenhaus** Existence of complements; conjugacy if one factor is solvable. **hilbert90** Cite, as vanishing. **inflation-restriction** **transfer** Transfer and Burnside's normal complement theorem. **cyclic** Periodicity. **shapiro** **schur-multiplier** $H^2(G,\mathbb C^\times)$ and projective representations. **false-split** $Q_8$ does not split.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *cochains* (already held): `grp.extensions.derivation`, `grp.extensions.first-cohomology-from-derivations`, `grp.extensions.two-cocycle`, `grp.extensions.normalised-cochains-compute-second-cohomology`. Instead: Add $H^0$ and the general differential.
- *derivations* (already held): `grp.extensions.complements-and-h1`, `grp.products.complements-and-crossed-homomorphisms`. Instead: Cite, distinguishing complements from conjugacy classes.
- *extensions* (already held): `grp.extensions.factor-set`, `grp.extensions.group-from-cocycle`, `grp.extensions.split-iff-class-zero`. Instead: Cite the fixed-action classification up to extension equivalence.
- *kill* (already held): `grp.extensions.order-kills-cohomology` holds degrees 1 and 2. Instead: Extend to all positive degrees for finite $G$.
- *schur-zassenhaus* (already held): `grp.solvable.schur-zassenhaus`, `grp.solvable.schur-zassenhaus-conjugacy`, `grp.extensions.schur-zassenhaus-abelian-kernel`. Instead: Cite.
- *hilbert90* (already held): `fld.galois.theorem-90` holds the finite Galois cocycle formulation. Instead: Identify it with $H^1(G,L^\times)=0$.
- *transfer* (already held): `grp.extensions.transfer`, `grp.extensions.transfer-homomorphism-and-transversal-independence`, `grp.extensions.transfer-cycle-formula`, `grp.extensions.burnside-normal-complement`. Instead: Add cohomological corestriction and its relation to ordinary transfer.
- *cyclic* (already held): `grp.extensions.h1-of-cyclic`, `grp.extensions.h2-of-cyclic`. Instead: Add the periodic resolution and higher degrees.
- *cyclic* (to be made precise): Ordinary $H^0$ need not equal $H^2$. Instead: State two-periodicity for finite cyclic groups in positive degrees, or all Tate degrees.
- *shapiro* (to be made precise): Induction and coinduction differ at infinite index. Instead: Use coinduction for cohomology.
- *schur-multiplier* (to be made precise): $H^2(G,\mathbb C^\times)$ classifies multiplier classes, not projective representations individually. Instead: Specify trivial action and classify factor sets up to coboundary.
- *false-split* (already held): `grp.pgroups.false-q8-is-split`, `grp.extensions.pair-d4-and-q8-over-c4`, `grp.extensions.pair-q8-and-c4xc2-over-c2`. Instead: Cite the relevant extension.
- *kill* (worth adding): Conceptually distinct from summing cocycles. Instead: Restrict to the trivial subgroup and corestrict.

# T91 | Haar measure and compact groups | top-haar | top.haar
Needs: T28, T72.
- **haar-compact** Existence for compact groups, *proofs:* (a) fixed point theorem of Kakutani type or Markov averaging; (b) covering numbers. **unique** **unitary-trick** Finite-dimensional representations are sums of irreducible ones. **schur-orthogonality** **peter-weyl** Matrix coefficients are dense, by compact operators. **faithful** A compact group with no small subgroups is a matrix group. **circle** Fourier series as a case. **su2** All irreducible representations of $\mathrm{SU}(2)$, characters, Weyl's integration formula. **so3** **false-invariant** No invariant probability on the Borel sets of $\mathbb R$. **von-neumann** Closed subgroups of $\mathrm{GL}_n(\mathbb R)$ have Lie algebras.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *haar-compact (a)* (to be made precise): Markov–Kakutani requires commuting maps, which nonabelian translations need not be. Instead: Use a compact-group affine fixed-point theorem proved independently of Haar measure, or prove stationary-measure invariance.
- *haar-compact, unique* (to be made precise): Normalisation and regularity unspecified. Instead: Compact Hausdorff group, regular Borel probability, uniqueness among such left-invariant measures.
- *unitary-trick, schur-orthogonality* (to be made precise): Arbitrary abstract representations and arbitrary fields are too broad. Instead: Continuous finite-dimensional complex representations with normalised Haar measure.
- *unitary-trick, schur-orthogonality* (already held): `grp.extensions.maschke-over-real-or-complex`, `grp.extensions.character-orthogonality` hold finite-group cases. Instead: Extend averaging to Haar integration and prove matrix-entry orthogonality.
- *peter-weyl* (to be made precise): Density topology unspecified. Instead: Uniform density in $C(G,\mathbb C)$ and density in $L^2(G)$.
- *circle* (already held): `ana.fourier.coefficients`, `ana.fourier.fejer`, `ana.fourier.parseval`, `ana.fourier.unique`. Instead: Identify the continuous irreducibles and recover the held results.
- *false-invariant* (to be made precise): The negative assertion is true. Instead: Refute existence of a translation-invariant Borel probability on $\mathbb R$.
- *von-neumann* (to be made precise): Having a matrix Lie algebra alone does not establish the closed subgroup theorem. Instead: Specify the exponential definition and whether local manifold structure is claimed.
- *peter-weyl, faithful* (hard to certify): General compact-group convolution, approximation and separation need substantial development. Instead: Separate these lemmas before deriving the faithful representation.
- *su2, so3, von-neumann* (hard to certify): Full representation classification, Weyl integration and closed subgroup theory exceed the pinned infrastructure. Instead: Split into independent commissions.
- *haar-compact* (worth adding): A route avoiding commuting translations. Instead: For compact metrizable groups take a full-support random walk, a stationary probability and apply the maximum principle to its averages.

# T92 | Partial differential equations | ana-pde | ana.pde
Needs: T72, T82.
- **mean-value** Harmonic functions in $\mathbb R^n$ and mean values. **maximum** Maximum principles for Laplace and heat equation on bounded sets. **poisson-ball** Poisson's formula for the ball. **harnack** **liouville** Bounded harmonic functions on $\mathbb R^n$, *proofs:* (a) two large balls; (b) derivative bounds. **perron** Dirichlet's problem with barriers. **false-dirichlet** The punctured disc. **weyl-lemma** **heat-kernel** Solution on $\mathbb R^n$ for bounded continuous data. **wave** d'Alembert's formula, energy, finite speed. **burgers** Characteristics and breakdown. **eigenvalues** Dirichlet eigenvalues on an interval and a box, Weyl's count.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *mean-value, maximum* (to be made precise): Boundary regularity, interior regularity and time boundary unspecified. Instead: Require closed balls inside the domain, classical interior solutions, continuous boundary values and the parabolic boundary for heat.
- *poisson-ball* (already held): `ana.fourier.disc` holds the continuous planar disc case. Instead: Extend to arbitrary dimension.
- *harnack* (to be made precise): No uniform comparison throughout an arbitrary domain. Instead: Compare nonnegative harmonic functions on compact subsets of a connected domain.
- *perron* (to be made precise): Barriers must cover every boundary point for arbitrary continuous data. Instead: State the bounded-domain theorem with a barrier at each boundary point.
- *false-dirichlet* (to be made precise): A punctured disc alone gives no counterexample. Instead: Prescribe 1 at the puncture and 0 on the outer circle, then use removable singularities.
- *weyl-lemma* (to be made precise): Distributional harmonicity need not imply pointwise smoothness of the given representative. Instead: Assert equality almost everywhere with a smooth harmonic function.
- *heat-kernel* (already held): `ana.fourier.heat` holds the periodic one-dimensional analogue. Instead: Prove the Euclidean Gaussian formula separately.
- *heat-kernel* (to be made precise): Bounded continuous data need not give uniform convergence at time zero. Instead: Claim locally uniform convergence, or require uniform continuity.
- *wave* (to be made precise): d'Alembert's formula is one-dimensional and total energy may be infinite. Instead: Specify one space dimension, classical data and finite-energy hypotheses.
- *burgers* (to be made precise): Smooth solutions need not break down. Instead: For inviscid Burgers give the negative initial-slope criterion and first breakdown time.
- *eigenvalues* (to be made precise): Counting constants depend on multiplicities and frequency convention. Instead: Count eigenvalues of $-\Delta$ with multiplicity, $N(\lambda)\sim\omega_n|\Omega|\lambda^{n/2}/(2\pi)^n$.
- *mean-value, poisson-ball, perron, weyl-lemma* (hard to certify): Pinned harmonic mean-value and Poisson developments are principally planar. Instead: Separate spherical integration, Green identities, barriers and mollification.
- *wave, eigenvalues* (hard to certify): General energy identities and box spectral completeness require independent analysis. Instead: Split off one-dimensional formulas and lattice counting.
- *liouville* (worth adding): A third route using positivity. Instead: Apply the sharp ball Harnack inequality to a positive translate and let the radius tend to infinity.

# T93 | Approximation and numerical analysis | ana-approximation | ana.approx
Needs: T24, T29.
- **interpolation** Lagrange, error formula. **chebyshev** Extremal property. **equioscillation** Best uniform approximation. **legendre** Orthogonal polynomials: recursion and real simple zeros. **gauss-quadrature** Positive weights and exactness. **runge-phenomenon** Interpolation at equal steps can diverge, with proof. **newton** Quadratic convergence. **splines** Cubic splines minimise bending. **power-iteration** **qr-condition** Condition numbers. **euler-method** Error bound. **jackson** **false-interpolation** Faber: for every table some continuous function fails.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *interpolation* (already held): `ring.interpolation.lagrange` holds existence, formula and uniqueness. Instead: Add the real remainder formula with distinct nodes and sufficient differentiability.
- *newton* (already held): `ana.deriv.newton` already gives local quadratic convergence at a simple zero. Instead: Cite.
- *chebyshev* (to be made precise): Extremal property needs a normalisation. Instead: For degree $n\ge1$, the unique monic minimiser on $[-1,1]$ is $2^{1-n}T_n$.
- *equioscillation* (to be made precise): Zero error needs separate treatment. Instead: For positive error require $n+2$ ordered alternating extrema for degree at most $n$.
- *gauss-quadrature* (to be made precise): Positivity and exactness depend on the measure. Instead: Positive measure with sufficient moments and support, $n$ nodes, exact through degree $2n-1$.
- *splines* (to be made precise): Arbitrary cubic splines do not minimise bending. Instead: Natural cubic interpolant minimises $\int |f''|^2$ among $H^2$ interpolants.
- *power-iteration* (to be made precise): Equal dominant moduli, zero dominant projection and sign changes obstruct convergence. Instead: Require a simple strictly dominant eigenvalue and nonzero dominant spectral projection, and state convergence of lines.
- *qr-condition* (to be made precise): QR and conditioning are different assertions. Instead: Specify a norm, full rank and $\kappa_2(A)=\kappa_2(R)$ for thin QR.
- *euler-method* (to be made precise): First-order global error requires stability and local truncation control. Instead: State a fixed interval, Lipschitz bound and bounded second derivative along the solution.
- *false-interpolation* (to be made precise): Faber guarantees failure of uniform convergence, without automatically specifying a fixed point. Instead: Quantify over distinct-node triangular arrays on a nondegenerate compact interval and continuous functions.
- *false-interpolation* (hard to certify): Uniform boundedness alone does not prove Faber. Instead: Supply a universal unboundedness proof for interpolation Lebesgue constants.
- *runge-phenomenon* (hard to certify): Faber alone does not certify divergence for Runge's particular rational function. Instead: Prove the explicit nodal-product estimates or state only existential divergence.
- *gauss-quadrature* (worth adding): Spectral interpretation complements polynomial division. Instead: Derive nodes and weights from the Jacobi matrix and its first-coordinate spectral measure.

# T94 | Algorithms and complexity | logic-complexity | logic.complexity
Needs: T41.
- **turing-time** Time and space classes, with a fixed machine model. **hierarchy** Time hierarchy for time-constructible bounds. **np** Certificates. **cook-levin** SAT is NP-complete. **reductions** 3-colouring, clique, subset sum. **savitch** **immerman** Nondeterministic space is closed under complement. **sorting** Comparison bound. **fast-fourier** The FFT and polynomial multiplication. **strassen** **miller-rabin** Correctness and error bound. **karp-lipton** Only if complete. **baker-gill-solovay** Oracles relative to which P is or is not NP. **false-search** Decision is easier than search: for SAT it is not.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *hierarchy* (to be made precise): Time constructibility alone does not specify the simulation gap. Instead: For deterministic multitape machines require $t_1\log t_1=o(t_2)$, constructible $t_2\ge n$.
- *savitch, immerman* (to be made precise): Space bounds and machine conventions missing. Instead: Use space-constructible $s(n)\ge\log n$, read-only input and counted work space.
- *reductions* (to be made precise): Direction and encoding unspecified. Instead: Give polynomial many-one reductions from known NP-complete problems, with binary subset-sum weights.
- *sorting* (to be made precise): Comparison lower bound is model-dependent. Instead: Deterministic worst case on $n$ distinct keys requires at least $\lceil\log_2(n!)\rceil$ comparisons.
- *fast-fourier* (already held): `ana.finfourier.fast`, `ana.finfourier.convolution` hold the transform recurrence, operation counts and convolution theorem. Instead: Add zero-padding and polynomial multiplication with an explicit arithmetic model.
- *miller-rabin* (to be made precise): Error probability requires a distribution and exceptional inputs. Instead: Handle small and even inputs separately, then give the $4^{-k}$ bound for independent uniform rounds on odd composites.
- *false-search* (to be made precise): SAT decision and witness production have different output types. Instead: State polynomial-time oracle equivalence and recover a witness through variable restrictions.
- *hierarchy, np, cook-levin, reductions* (hard to certify): Pinned machine models lack a developed polynomial-time simulation and reduction library. Instead: Build the cost model, encodings and tableau simulation first.
- *savitch, immerman* (hard to certify): Abstract reachability proofs omit machine-space accounting. Instead: Separate bounded configurations, traversal and counters from the simulations.
- *karp-lipton, baker-gill-solovay* (hard to certify): Nonuniform circuits, polynomial hierarchy and clocked oracle machines require separate developments. Instead: Leave open.
- *sorting* (worth adding): An adversary formulation makes the information bound tangible. Instead: Preserve the larger set of consistent permutations after each comparison.

# T95 | Ordinals and combinatorial set theory | logic-sets | logic.sets
Needs: T40.
- **ordinal** Von Neumann ordinals, induction and recursion. **arithmetic** Sum, product, power; Cantor normal form. **goodstein** Goodstein sequences end. **hydra** Hercules always wins. **alephs** Cofinality, regular successors, König's theorem. **fodor** Pressing down. **club** Club sets and Solovay's splitting only for the easy case. **ramsey-uncountable** $2^{\aleph_0}\not\to(\aleph_1)^2_2$ and Erdős–Rado. **suslin** Aronszajn trees. **ch-equivalents** Sierpiński's theorem on the plane; Erdős on analytic functions. **ultraproduct** Łoś' theorem (cite if held). **false-power** Ordinal and cardinal exponentiation differ.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *alephs* (already held): `set.size.konig-sum` holds König's inequality and the continuum cofinality consequence. Instead: Cite and derive the remaining cofinality results.
- *ultraproduct* (already held): `logic.models.los`, `logic.models.los.proof`. Instead: Cite.
- *ordinal* (to be made precise): Lean's quotient of well-orders is not literally the von Neumann membership model. Instead: Specify an ordinal representation and prove the correspondence if claiming von Neumann ordinals.
- *goodstein* (to be made precise): Ordinary and hereditary base change define different sequences. Instead: Specify hereditary notation, increasing bases and subtraction after base change.
- *hydra* (to be made precise): The game and regrowth rules are unspecified. Instead: Fix Kirby–Paris rules or explicitly choose the labelled multiset game.
- *alephs* (to be made precise): Regularity of successor cardinals uses choice and excludes finite exceptions. Instead: State regularity of infinite successor cardinals in ZFC.
- *fodor, club* (to be made precise): Pressing down and stationary splitting need cardinal and stationarity hypotheses. Instead: Use regular uncountable $\kappa$, regressive maps on stationary sets, and specify successor-cardinal splitting.
- *suslin* (to be made precise): Aronszajn trees and Suslin trees are different. Instead: Construct an $\omega_1$-Aronszajn tree in ZFC, without claiming a Suslin tree.
- *ch-equivalents* (to be made precise): Erdős' equivalence needs the precise pointwise countability condition. Instead: CH iff there exists an uncountable family of entire functions with countable value set at every point.
- *false-power* (to be made precise): The stated difference is true. Instead: Refute equality using ordinal $2^\omega=\omega$ and cardinal $2^{\aleph_0}>\aleph_0$.
- *goodstein, hydra* (hard to certify): Pinned `Logic/Hydra` proves labelled multiset descent, not hereditary base change or Kirby–Paris regrowth. Instead: Supply the corresponding ordinal measures and descent proofs.
- *ramsey-uncountable, suslin, ch-equivalents* (hard to certify): Full Erdős–Rado, transfinite tree construction and entire interpolation are separate substantial projects. Instead: Separate the elementary negative partition relation and plane equivalence first.
- *ramsey-uncountable* (worth adding): Direct negative colouring. Instead: Compare a well-order of the reals with their usual order and rule out uncountable monotone sequences.

# T96 | Knots | top-knots | top.knots
Needs: T67.
- **diagram** Knots as diagrams modulo Reidemeister moves; the geometric theorem is quoted, never used in a certificate. **tricolour** Fox colourings by a linear system. **trefoil** It is not trivial. **linking** Linking number. **bracket** Kauffman's bracket. **jones** The Jones polynomial distinguishes the two trefoils. **skein** **alternating** Span of the bracket and crossing numbers of reduced alternating diagrams. **group** Wirtinger presentation, invariant under the moves. **determinant** **unknotting** Unknotting number bounds. **false-linking** The Whitehead link has linking number zero.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *diagram* (to be made precise): Reidemeister moves alone on unspecified diagrams omit planar equivalence. Instead: Define combinatorial planar diagrams, planar isomorphism and all local moves.
- *tricolour* (to be made precise): Constant Fox colourings exist for every knot. Instead: Require a nonconstant solution over $\mathbb F_3$ and prove move invariance.
- *linking* (to be made precise): Sign and normalisation unspecified. Instead: For oriented distinct components take half the signed mixed-crossing sum.
- *bracket, jones* (to be made precise): The bracket changes under Reidemeister I. Instead: Fix smoothing conventions, loop value and writhe normalisation before defining Jones.
- *alternating* (to be made precise): The $4c$ bracket-span formula fails for disconnected projections. Instead: Require connected reduced alternating diagrams and specify the $A$-variable.
- *group, trefoil* (already held): `grp.free.trefoil-two-presentations`, `grp.free.trefoil-presentation-isomorphism`, `grp.free.trefoil-quotients-and-abelianisation`. Instead: Add the diagram-to-presentation derivation and move invariance.
- *unknotting* (to be made precise): A diagram-specific crossing count need not be the knot invariant. Instead: Minimise over all equivalent diagrams and prove the chosen bounds.
- *false-linking* (to be made precise): Zero linking number alone does not exhibit a nonsplit link. Instead: Prove the Whitehead link is nonsplit as well as having linking number zero.
- *diagram, bracket, group, alternating* (hard to certify): Pinned Mathlib lacks a planar knot-diagram and Reidemeister framework. Instead: Commission diagram encoding, local replacement and invariant descent first.
- *false-linking* (hard to certify): A computed zero linking number does not certify nonsplitting. Instead: Supply a complete diagrammatic invariant distinguishing it from the split unlink.
- *trefoil* (worth adding): A second obstruction independent of Jones. Instead: Compare the six nonconstant Fox 3-colourings with none for the unknot.

# T97 | Symmetric group representations | grp-symmetric | grp.symmetric
Needs: T44, T66.
- **modules** Tabloids and Specht modules over $\mathbb Q$. **submodule** James' submodule theorem. **irreducible** Specht modules are all irreducible modules in characteristic 0. **basis** Standard polytabloids, dimension. **branching** *Proofs:* (a) polytabloids; (b) Jucys–Murphy elements. **frobenius** Frobenius' character formula. **murnaghan** The Murnaghan–Nakayama rule. **young-rule** **schur-weyl** Double centraliser on tensors. **jucys-murphy** Contents as eigenvalues. **s4** The table of $S_4$ as an example. **false-restriction** Restriction is not always irreducible.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *basis* (already held): `comb.tableaux.tableau`, `comb.tableaux.hook`, `comb.tableaux.square-sum` hold the combinatorial dimension ingredients. Instead: Add standard-polytabloid spanning and independence.
- *frobenius* (already held): `comb.tableaux.schur`, `comb.tableaux.jacobi-trudi` hold symmetric-function ingredients. Instead: Add the character correspondence and coefficient formula.
- *s4* (already held): `grp.extensions.eg-table-of-s4`. Instead: Identify its rows by partitions and recover them from the new machinery.
- *false-restriction* (already held): `x.grp.extensions.representations-and-maschke.12.solution` already gives the standard $S_3$ representation. Instead: Cite and identify the two $S_2$ constituents.
- *irreducible* (to be made precise): Irreducibility alone does not prove classification. Instead: Prove pairwise inequivalence and exhaustion over the stated characteristic-zero field.
- *branching (b)* (to be made precise): Deriving the Jucys–Murphy eigenbasis from branching would be circular. Instead: Construct the seminormal basis independently before restricting.
- *schur-weyl* (to be made precise): The symmetric-group algebra action need not be faithful when $\dim V<n$. Instead: State mutual centralisers of the two images on $V^{\otimes n}$.
- *jucys-murphy* (to be made precise): Individual contents need not distinguish tableaux. Instead: Use the joint content sequence and specify column minus row.
- *basis, branching, jucys-murphy* (hard to certify): Pinned Mathlib lacks Specht straightening and seminormal representation infrastructure. Instead: Separate Garnir relations, standard bases and independent seminormal construction.
- *frobenius, murnaghan, young-rule, schur-weyl* (hard to certify): The held tableau identities do not supply a characteristic map or tensor centraliser theorem. Instead: Commission these bridges separately.
- *irreducible* (worth adding): Exhaustion without character calculations. Instead: Combine pairwise inequivalence with the held tableau square-sum identity and the regular representation.
