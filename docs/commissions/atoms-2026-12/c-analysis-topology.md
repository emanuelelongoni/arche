# T20 | The line has no gaps | ana-line | ana.line
Needs: nothing. Start from ℝ as an ordered field in which every nonempty set bounded above has a least upper bound.
- **archimedean** ℕ is unbounded in ℝ. **dense** Rational and irrational numbers are dense. **monotone** A bounded monotone sequence converges. **nested** Nested nonempty closed bounded intervals have a common point. **cauchy** Every Cauchy sequence converges.
- **bolzano-weierstrass** A bounded sequence has a convergent subsequence. *Proofs:* (a) bisection; (b) every sequence has a monotone subsequence (peaks); (c) the limit superior.
- **equivalent-forms** For an ordered field: least upper bounds; monotone convergence; nested intervals with the Archimedean property; Cauchy completeness with the Archimedean property; connectedness; the intermediate value property. *Proof:* a cycle of implications. **false-without-archimedes** A Cauchy complete ordered field need not have least upper bounds.
- **unique** Two complete ordered fields are isomorphic in exactly one way.
- **uncountable** ℝ is uncountable. *Proofs:* (a) nested intervals; (b) decimal digits; (c) Baire's theorem; (d) an interval of length 1 cannot be covered by countably many intervals of total length <1. **false-rational-complete** The rationals with x²<2.
- **heine-borel** [a,b] is compact. *Proofs:* (a) least upper bound of the points reached; (b) bisection; (c) from sequences with a Lebesgue number.
- **subgroups** A subgroup of (ℝ,+) is dense or cyclic.

# T21 | Continuous functions on an interval | ana-continuity | ana.cont
Needs: T20. f:[a,b]→ℝ is continuous, a<b.
- **intermediate** f takes every value between f(a) and f(b). *Proofs:* (a) least upper bound; (b) bisection; (c) connectedness. **false-converse** sin(1/x) extended by 0 has the intermediate value property and is not continuous.
- **extreme** f has a maximum. *Proofs:* (a) Bolzano–Weierstrass; (b) open covers; (c) least upper bound without subsequences. **uniform** f is uniformly continuous. *Proofs:* (a) sequences; (b) covers. **false-open** 1/x on (0,1].
- **fixed-point** A continuous map [0,1]→[0,1] has a fixed point. **universal-chord** If f(0)=f(1) on [0,1], then for every n≥1 there is x with f(x)=f(x+1/n); for a length in (0,1) not of this form a counterexample exists.
- **injective-monotone** A continuous injective f is strictly monotone and its inverse is continuous. **odd-degree** A real polynomial of odd degree has a real root.
- **period-three** If a continuous map of an interval to itself has a point of period 3, it has points of every period. 
- **additive** A continuous additive f:ℝ→ℝ is linear. *Then* with continuity at one point, boundedness on an interval, or monotone in place of continuity. **false-additive** With choice, a discontinuous additive function has a graph dense in the plane.
- **discontinuities** A monotone function has at most countably many discontinuities. **no-rational-continuity** No function is continuous exactly at the rationals; one is continuous exactly at the irrationals.

# T22 | Sequences and series | ana-series | ana.series
Needs: T20.
- **tests** Comparison; ratio; root; Cauchy condensation; Leibniz; Dirichlet's test by summation by parts; one statement and proof each. **harmonic** Σ1/n diverges. *Proofs:* (a) grouping; (b) condensation; (c) comparison with the logarithm; (d) if S is the sum then S>S.
- **rearrangement** An absolutely convergent series keeps its sum under rearrangement. **riemann** A conditionally convergent real series can be rearranged to any sum. **product** Mertens: the Cauchy product of convergent series converges to the product if one converges absolutely. **false-product** Σ(-1)^n/√(n+1) squared.
- **cesaro** If a_n→a then the averages tend to a. **false-cesaro** (-1)^n. **stolz** The Stolz–Cesàro theorem. **fekete** For a subadditive real sequence a_n/n tends to its infimum (possibly -∞).
- **e** (1+1/n)^n increases, (1+1/n)^(n+1) decreases, and the common limit is Σ1/k!. *Proofs of monotonicity:* (a) binomial theorem; (b) inequality of means.
- **basel** Σ1/n²=π²/6. *Proofs:* (a) the identity for Σcot²; (b) Parseval; (c) a double integral. **telescoping** Σ1/(n(n+1))=1.
- **wallis** and **stirling** n!/(√(2πn)(n/e)^n)→1. *Proof:* monotone logarithm, constant by Wallis.
- **abel** If Σa_n converges to s then Σa_n x^n→s as x→1 from below. **radius** The radius of convergence by the n-th root formula.
- **slow** No divergent series of positive terms diverges most slowly: with partial sums S_n>0, Σa_n/S_n diverges and Σa_n/S_n² converges.

# T23 | What a derivative knows | ana-derivative | ana.deriv
Needs: T21.
- **rolle**, **mean-value** *Proofs of the mean value theorem:* (a) from Rolle; (b) for the inequality |f(b)-f(a)|≤M(b-a) alone, by a least upper bound, valid for functions with values in a normed space. **false-vector** e^(it) refutes the equality for complex values.
- **monotone** f'≥0 on an interval gives an increasing f. **zero** f'=0 on an interval gives a constant. **darboux** A derivative has the intermediate value property. *Proofs:* (a) extreme value; (b) slopes of chords.
- **chain** *Proof:* linear approximation, with the gap in the quotient proof as a false argument. **inverse-derivative**. **leibniz** The n-th derivative of a product.
- **taylor** With Lagrange's remainder; with the integral remainder. *Two statements.* **false-taylor** exp(-1/x²) is not given by its Taylor series at 0. **bernstein-positive** If f and all its derivatives are ≥0 on [0,R), the Taylor series at 0 converges to f there.
- **lhopital** The case 0/0. **convex** A differentiable f is convex iff f' increases iff the graph lies above its tangents. **second** With f''≥0.
- **nowhere** There is a continuous function on ℝ with no derivative anywhere. *Proofs:* (a) an explicit series; (b) Baire's theorem in C[0,1].
- **newton-quadratic** For f twice continuously differentiable with a simple zero, Newton's iteration started close enough converges quadratically.

# T24 | The integral and the derivative | ana-integral | ana.integral
Needs: T23. The Riemann integral of a bounded function on [a,b].
- **continuous**, **monotone** Such functions are integrable. **fundamental-one** x↦∫_a^x f has derivative f(x) where f is continuous. **fundamental-two** If F'=f is integrable then ∫_a^b f=F(b)-F(a). *Proofs:* (a) mean value theorem on a partition; (b) for continuous f, from the first part.
- **parts**, **substitution**, **mean-value-integral**. **uniform-limit** A uniform limit passes through the integral. **false-pointwise** Moving bumps of area 1.
- **dirichlet-function** The indicator of ℚ on [0,1] is not integrable; Thomae's function is, with integral 0. **lebesgue-criterion** Integrable iff bounded and continuous outside a set of measure 0.
- **integral-test** and the existence of Euler's constant. **gaussian** ∫_ℝ e^(-x²)=√π. *Proofs:* (a) polar coordinates; (b) differentiate two auxiliary functions of a parameter; (c) Wallis.
- **weierstrass** Polynomials are uniformly dense in C[0,1]. *Proofs:* (a) Bernstein polynomials and Chebyshev's inequality; (b) convolution with (1-x²)^n; (c) from Fejér's theorem; (d) Lebesgue: approximate |x|. **moments** A continuous f on [0,1] with ∫x^n f=0 for all n≥0 is 0.
- **fubini-continuous** For continuous f on a rectangle the order of integration does not matter.

# T25 | Inequalities | ana-inequalities | ana.ineq
Needs: nothing.
- **amgm** The arithmetic mean of n nonnegative numbers is at least the geometric. *Proofs:* (a) Cauchy's forward and backward induction; (b) convexity of exp; (c) 1+x≤e^x (Pólya); (d) replace two numbers at a time; (e) rearrangement. **comparison** Where equality is visible in each.
- **cauchy-schwarz** *Proofs:* (a) a quadratic polynomial has no two real roots; (b) Lagrange's identity; (c) normalise and use 2ab≤a²+b²; (d) projection to a line; (e) the tensor-power argument. Equality.
- **bernoulli** (1+x)^n≥1+nx for x≥-1, n≥0. **jensen** For convex functions and finite weights. **young**, **holder**, **minkowski** For finite sums. *Two proofs of Hölder:* (a) Young; (b) convexity. *Two of Minkowski:* (a) Hölder; (b) convexity of the unit ball.
- **power-means** The power mean increases with its exponent. **rearrangement** Σa_ib_σ(i) is greatest when both are sorted alike. **chebyshev-sum**. **schur** For real x,y,z≥0, t≥0. **nesbitt** *with three proofs.*
- **triangle** Σ|x_i| and the reverse inequality. **hardy** For p>1 with constant (p/(p-1))^p, finite or infinite sums of nonnegative terms. **hilbert** Σa_mb_n/(m+n) with constant π.
- **isoperimetric-rectangle** and **isoperimetric** For piecewise C¹ closed curves 4πA≤L². *Proof:* Hurwitz, by Fourier series and Wirtinger's inequality.

# T26 | Repeating a step | ana-contraction | ana.contract
Needs: nothing.
- **banach** A contraction of a nonempty complete metric space has exactly one fixed point, with the estimate of the error. *Proofs:* (a) the orbit is Cauchy; (b) nested closed sets {d(x,Tx)≤ε} (Palais's inequality). **power** If a power of T is a contraction, T has one fixed point. **false-weak** |Tx-Ty|<|x-y| on ℝ without a fixed point; on a compact space it has one. **converse-complete** Quoted only: a converse for completeness.
- **c-complete** C[a,b] is complete in the sup norm. **picard** x'=F(t,x), F continuous and Lipschitz in x near the initial point, has a unique local solution. **gronwall**. **dependence** Continuous dependence on the initial value. **false-unique** x'=3x^(2/3), x(0)=0. **peano** Existence for continuous F. *Proof:* Arzelà–Ascoli and polygons.
- **inverse-function** For C¹ maps of Banach or finite-dimensional spaces with invertible derivative. **implicit-function** *Proofs:* (a) from the inverse function theorem; (b) directly by contraction; (c) in two variables by monotonicity. **lagrange-multiplier** For one constraint.
- **neumann-perturb** The invertible operators on a Banach space form an open set. **volterra** A Volterra equation with continuous kernel has one solution.
- **arzela-ascoli** For C(K), K compact metric. *Proof:* diagonal sequence.

# T27 | Waves on a finite group | ana-finite-fourier | ana.finfourier
Needs: nothing. G is a finite abelian group, Ĝ its group of characters into ℂ*.
- **orthogonal** Characters are orthonormal for the averaged product, and |Ĝ|=|G|. *Proofs of the second:* (a) structure theorem; (b) extension of characters from subgroups; (c) simultaneous diagonalisation of translations. **bidual** G≅ double dual, naturally. **false-natural** G≅Ĝ has no natural choice.
- **inversion**, **parseval**, **convolution** The transform turns convolution into a product. **poisson** For a subgroup H: the average over H of f is the sum of f̂ over the characters trivial on H.
- **uncertainty** |supp f||supp f̂|≥|G| for f≠0. *Proofs:* (a) norms; (b) rank. **chebotarev** For G of prime order p, |supp f|+|supp f̂|≥p+1, from the nonvanishing of the minors.
- **circulant** The eigenvalues of a circulant matrix. **fft** The transform on ℤ/2^k needs O(k2^k) operations; *state the exact recursion as the theorem.*
- **sum-free** Every finite set of nonzero integers A has a sum-free subset of more than |A|/3 elements. **roth-counting** The number of three-term progressions as a sum over characters. **cauchy-davenport** |A+B|≥min(p,|A|+|B|-1) for nonempty A,B in ℤ/p. *Proofs:* (a) transform of the pair; (b) polynomial method.
- **random-walk** The walk ±1 on ℤ/n, n odd, tends to the uniform distribution, with rate given by the largest |cos(2πk/n)|, k≠0.

# T28 | Waves on the circle | ana-fourier | ana.fourier
Needs: T24.
- **orthogonal**, **bessel**. **riemann-lebesgue** For continuous f. **fejer** The Cesàro means of the Fourier series of a continuous periodic f converge uniformly. **unique** Two continuous functions with equal coefficients are equal. **parseval** For continuous f. *Proofs:* (a) Fejér; (b) a complete orthonormal system in L².
- **dini** Convergence at a point where f is differentiable. **smooth** The coefficients of a C^k function are o(|n|^(-k)). **absolute** A C¹ function is the sum of its Fourier series, uniformly.
- **weyl-criterion** A sequence is equidistributed mod 1 iff its exponential sums average to 0 for every nonzero frequency. **wirtinger** For C¹ periodic f of mean 0.
- **heat** The heat equation on the circle with continuous initial value has a solution smooth for t>0. **poisson-kernel** The Dirichlet problem in the disc.
- **divergence** Some continuous function has a Fourier series that diverges at 0, by uniform boundedness. **uniform-boundedness** *Proofs:* (a) Baire; (b) gliding hump.

# T29 | One complex derivative | ana-complex | ana.complex
Needs: T24.
- **cauchy-riemann**. **goursat** The integral of a holomorphic f over a triangle inside its domain (with its interior) is 0. **cauchy-disc** Cauchy's theorem and formula for a disc. **analytic** Holomorphic functions are locally power series. **liouville** *Proofs:* (a) Cauchy's estimate; (b) comparison of averages over two large discs (Nelson, for bounded harmonic functions).
- **algebra-theorem** A nonconstant complex polynomial has a root. *Proofs:* (a) Liouville; (b) the minimum of |p| and a direction of descent; (c) winding numbers; (d) real polynomials of odd degree and 2-groups (Galois theory); (e) linear algebra: commuting operators on spaces of odd dimension (Derksen). **comparison** What each uses of the real numbers.
- **identity**, **maximum**, **open-mapping**, **schwarz**. **morera**. **weierstrass-limit** Locally uniform limits of holomorphic functions are holomorphic. **removable** Riemann's theorem.
- **residue** For a disc and finitely many singularities. **argument** and **rouche** For a circle. **disc-automorphisms**. **casorati-weierstrass**.
- **false-real-analogue** A bounded nonconstant smooth function on ℝ: sin.

# T30 | Metric and compact spaces | top-compact | top.compact
Needs: nothing.
- **three-forms** For metric spaces: compact, sequentially compact, complete and totally bounded are equivalent. **lebesgue-number**. **heine-cantor**. **false-bounded-closed** The unit ball of ℓ² is closed and bounded and not compact. **riesz-ball** The closed unit ball of a normed space over ℝ is compact iff the dimension is finite.
- **completion** Every metric space has a completion, unique up to a unique isometry fixing the space. *Proofs:* (a) Cauchy sequences; (b) x↦d(x,·)-d(a,·) into bounded functions. 
- **ultrafilter-compact** A space is compact iff every ultrafilter converges. **tychonoff** *Proofs:* (a) ultrafilters; (b) Alexander's subbase lemma; (c) for countably many metric spaces, a diagonal sequence. **tychonoff-choice** Tychonoff's theorem for all families implies the axiom of choice.
- **tube**, **closed-map** X is compact iff X×Y→Y is closed for all Y. **compact-hausdorff-bijection** A continuous bijection from a compact to a Hausdorff space is a homeomorphism. **false-bijection** [0,1)→circle.
- **urysohn**, **tietze** For normal spaces. **urysohn-metric** For metric spaces by a formula. **metrisation** A second countable regular Hausdorff space is metrisable.
- **cantor** Every nonempty compact metric space is a continuous image of the Cantor set. **peano-curve** [0,1] maps continuously onto [0,1]². **stone-weierstrass**. **dini-monotone**.

# T31 | Loops | top-homotopy | top.loops
Needs: nothing.
- **path-lifting**, **homotopy-lifting** For ℝ→S¹. *Two proofs of path lifting:* (a) Lebesgue number; (b) least upper bound. **circle** π_1(S¹)≅ℤ. **degree** Homotopic maps S¹→S¹ have equal degree and conversely.
- **no-retraction** The disc does not retract to its boundary. *Proofs:* (a) π_1; (b) Sperner's lemma through Brouwer. **brouwer-disc** *Proofs:* (a) from no retraction; (b) Sperner's lemma; (c) the game of Hex. **perron-from-brouwer** A 3×3 matrix with positive entries has a positive eigenvector.
- **borsuk-ulam-plane** A continuous map S²→ℝ² identifies some antipodal pair. **ham-sandwich-plane** Two bounded open sets in the plane are bisected by one line.
- **base-point** A path gives an isomorphism of fundamental groups, changed by conjugation. **product** π_1 of a product. **sphere** S^n is simply connected for n≥2. **topological-group** π_1 of a topological group is abelian. *Proofs:* (a) Eckmann–Hilton; (b) a homotopy written down.
- **eckmann-hilton**. **plane-minus-point** ℝ² is not homeomorphic to ℝ^n for n≥3. **hairy-ball-plane** *State only what is proved:* a tangent field on S¹ exists, on S² none without zero, by winding numbers.

# T32 | Coverings | top-coverings | top.coverings
Needs: T31.
- **covering** Definition. **sheets** The number of sheets is constant over a connected base. **unique-lift**, **path-lifting**, **homotopy-lifting**. **fibre-action** π_1(X,x) acts on the fibre; for X and the total space path connected the fibre is π_1(X,x)/p_*π_1(E,e) as a set with action, so the number of sheets is an index. *Relate to orbit and stabiliser.*
- **criterion** The lifting criterion for path connected and locally path connected sources. **universal** Existence for path connected, locally path connected, semilocally simply connected spaces. **classification** By conjugacy classes of subgroups. **deck** The deck group is N(H)/H; the covering is normal iff H is.
- **free-quotient** If a group acts by homeomorphisms so that each point has a neighbourhood disjoint from its translates, the quotient map is a covering, and π_1 of the quotient of a simply connected space is the group. **examples** ℝ^n→torus; S^n→projective space; z^n.
- **graph-free** The fundamental group of a connected graph is free. **nielsen-schreier-topological** Subgroups of free groups are free, with the index formula by Euler characteristic. *Compare with the algebraic proofs in the library.*
- **false-local-homeomorphism** A surjective local homeomorphism that is not a covering.
