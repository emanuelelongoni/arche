# T20 | The line has no gaps | ana-line | ana.line
Needs: nothing. Start from ℝ as an ordered field in which every nonempty set bounded above has a least upper bound.
- **archimedean** ℕ is unbounded in ℝ. **dense** Rational and irrational numbers are dense. **monotone** A bounded monotone sequence converges. **nested** Nested nonempty closed bounded intervals have a common point. **cauchy** Every Cauchy sequence converges.
- **bolzano-weierstrass** A bounded sequence has a convergent subsequence. *Proofs:* (a) bisection; (b) every sequence has a monotone subsequence (peaks); (c) the limit superior.
- **equivalent-forms** For an ordered field: least upper bounds; monotone convergence; nested intervals with the Archimedean property; Cauchy completeness with the Archimedean property; connectedness; the intermediate value property. *Proof:* a cycle of implications. **false-without-archimedes** A Cauchy complete ordered field need not have least upper bounds.
- **unique** Two complete ordered fields are isomorphic in exactly one way.
- **uncountable** ℝ is uncountable. *Proofs:* (a) nested intervals; (b) decimal digits; (c) Baire's theorem; (d) an interval of length 1 cannot be covered by countably many intervals of total length <1. **false-rational-complete** The rationals with x²<2.
- **heine-borel** [a,b] is compact. *Proofs:* (a) least upper bound of the points reached; (b) bisection; (c) from sequences with a Lebesgue number.
- **subgroups** A subgroup of (ℝ,+) is dense or cyclic.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *unique*: Cauchy completeness alone does not determine the ordered field, as false-without-archimedes itself shows. Instead: Require Dedekind completeness, or Archimedean Cauchy completeness.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *archimedean*: `top.dyadic.floor`, partly: the stronger unboundedness of powers of two is stated. Supply the derivation from least upper bounds.
- *dense*: `top.dyadic.between.proof`, partly: dyadic density on the nonnegative half-line is proved. Extend to ℝ and prove irrational density.
- *cauchy*: `top.baire.real`, exact: completeness is stated. Supply the proof from least upper bounds.
- *uncountable*: `top.trace.interval-uncountable`, partly: the stronger interval statement is already present.
- *uncountable (c)*: `x.top.baire.strip.solution`, exact: the Baire argument already avoids any prescribed sequence in any nonempty open interval.
- *false-rational-complete*: `top.baire.lost.witness`, partly: incompleteness of ℚ is proved by a different witness. The square-root cut remains.
- *heine-borel*: `top.trace.box`, exact: interval compactness is stated. The three proposed proofs remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *equivalent-forms*: The full implication cycle needs substantial infrastructure relating sequential completeness, order completeness and connectedness over arbitrary ordered fields.
- *false-without-archimedes*: A concrete non-Archimedean example needs a proof of completeness for the order uniformity, which is distinct from merely having a complete valuation.

**Begin with:** archimedean, monotone, nested.

# T21 | Continuous functions on an interval | ana-continuity | ana.cont
Needs: T20. f:[a,b]→ℝ is continuous, a<b.
- **intermediate** f takes every value between f(a) and f(b). *Proofs:* (a) least upper bound; (b) bisection; (c) connectedness. **false-converse** sin(1/x) extended by 0 has the intermediate value property and is not continuous.
- **extreme** f has a maximum. *Proofs:* (a) Bolzano–Weierstrass; (b) open covers; (c) least upper bound without subsequences. **uniform** f is uniformly continuous. *Proofs:* (a) sequences; (b) covers. **false-open** 1/x on (0,1].
- **fixed-point** A continuous map [0,1]→[0,1] has a fixed point. **universal-chord** If f(0)=f(1) on [0,1], then for every n≥1 there is x with f(x)=f(x+1/n); for a length in (0,1) not of this form a counterexample exists.
- **injective-monotone** A continuous injective f is strictly monotone and its inverse is continuous. **odd-degree** A real polynomial of odd degree has a real root.
- **period-three** If a continuous map of an interval to itself has a point of period 3, it has points of every period. 
- **additive** A continuous additive f:ℝ→ℝ is linear. *Then* with continuity at one point, boundedness on an interval, or monotone in place of continuity. **false-additive** With choice, a discontinuous additive function has a graph dense in the plane.
- **discontinuities** A monotone function has at most countably many discontinuities. **no-rational-continuity** No function is continuous exactly at the rationals; one is continuous exactly at the irrationals.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *additive*: Every additive function is bounded on a singleton interval, including discontinuous ones. Instead: Require boundedness on an interval of positive length.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *intermediate*: `top.loops.interval`, exact: the intermediate value theorem is already quoted for continuous real functions on connected spaces. Supply the proofs.
- *intermediate (c)*: `top.trace.intervals`, partly: interval connectedness is stated and top.trace.image supplies preservation of connectedness. Complete the argument using the order separation.
- *extreme*: `top.trace.extrema`, partly: compact images and greatest elements of nonempty compact real sets are stated. The proposed proofs remain.
- *false-converse*: `top.trace.aim`, partly: attainment of every height arbitrarily close to zero is stated. The extension, intermediate value property and discontinuity remain.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *period-three*: The interval covering itinerary and least-period construction need a substantial development of one-dimensional dynamics.

**Begin with:** intermediate, extreme, uniform.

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

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *harmonic (d)*, the proof: S>S names a contradiction without identifying the argument. Comparing each odd term with the following even term risks duplicating grouping. Instead: Use the strict comparison of the odd subseries with the even subseries of sum S/2, justifying the positive gap by the first pair. Keep (a) as dyadic blocks.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *basel (a)*: The finite cotangent-square identity and its limiting squeeze require a separate trigonometric development.
- *riemann*: A proof by alternating positive and negative blocks needs a genuine permutation construction and convergence estimates at every intermediate index.

**Begin with:** telescoping, cesaro, harmonic.

# T23 | What a derivative knows | ana-derivative | ana.deriv
Needs: T21.
- **rolle**, **mean-value** *Proofs of the mean value theorem:* (a) from Rolle; (b) for the inequality |f(b)-f(a)|≤M(b-a) alone, by a least upper bound, valid for functions with values in a normed space. **false-vector** e^(it) refutes the equality for complex values.
- **monotone** f'≥0 on an interval gives an increasing f. **zero** f'=0 on an interval gives a constant. **darboux** A derivative has the intermediate value property. *Proofs:* (a) extreme value; (b) slopes of chords.
- **chain** *Proof:* linear approximation, with the gap in the quotient proof as a false argument. **inverse-derivative**. **leibniz** The n-th derivative of a product.
- **taylor** With Lagrange's remainder; with the integral remainder. *Two statements.* **false-taylor** exp(-1/x²) is not given by its Taylor series at 0. **bernstein-positive** If f and all its derivatives are ≥0 on [0,R), the Taylor series at 0 converges to f there.
- **lhopital** The case 0/0. **convex** A differentiable f is convex iff f' increases iff the graph lies above its tangents. **second** With f''≥0.
- **nowhere** There is a continuous function on ℝ with no derivative anywhere. *Proofs:* (a) an explicit series; (b) Baire's theorem in C[0,1].
- **newton-quadratic** For f twice continuously differentiable with a simple zero, Newton's iteration started close enough converges quadratically.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *false-taylor*: The displayed expression is undefined at zero as an ordinary real formula. Instead: Define f(0)=0 and f(x)=exp(−1/x²) for x≠0. Then all derivatives at zero vanish.
- *convex*: An increasing derivative characterises convexity only if increasing allows equality. A constant function refutes the strict reading. Instead: Use nondecreasing throughout, including monotone.
- *nowhere (b)*, the proof: Baire in C[0,1] alone gives a function on the interval, while the statement requires all of ℝ. Instead: Obtain failure of differentiability at every interior point, restrict to a smaller closed interval, subtract an affine function to match endpoint values and extend periodically.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *nowhere*: Both the explicit series estimates and the Baire construction of dense open sets of functions with large difference quotients need substantial new work.
- *bernstein-positive*: The Taylor remainder argument for absolute monotonicity on the full half-open interval needs additional estimates beyond the local Taylor API.

**Begin with:** rolle, mean-value, zero.

# T24 | The integral and the derivative | ana-integral | ana.integral
Needs: T23. The Riemann integral of a bounded function on [a,b].
- **continuous**, **monotone** Such functions are integrable. **fundamental-one** x↦∫_a^x f has derivative f(x) where f is continuous. **fundamental-two** If F'=f is integrable then ∫_a^b f=F(b)-F(a). *Proofs:* (a) mean value theorem on a partition; (b) for continuous f, from the first part.
- **parts**, **substitution**, **mean-value-integral**. **uniform-limit** A uniform limit passes through the integral. **false-pointwise** Moving bumps of area 1.
- **dirichlet-function** The indicator of ℚ on [0,1] is not integrable; Thomae's function is, with integral 0. **lebesgue-criterion** Integrable iff bounded and continuous outside a set of measure 0.
- **integral-test** and the existence of Euler's constant. **gaussian** ∫_ℝ e^(-x²)=√π. *Proofs:* (a) polar coordinates; (b) differentiate two auxiliary functions of a parameter; (c) Wallis.
- **weierstrass** Polynomials are uniformly dense in C[0,1]. *Proofs:* (a) Bernstein polynomials and Chebyshev's inequality; (b) convolution with (1-x²)^n; (c) from Fejér's theorem; (d) Lebesgue: approximate |x|. **moments** A continuous f on [0,1] with ∫x^n f=0 for all n≥0 is 0.
- **fubini-continuous** For continuous f on a rectangle the order of integration does not matter.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *fundamental-one*: Boundedness alone does not define the Riemann integral. A bounded function can be continuous at one point and nonintegrable elsewhere. Instead: Assume f is Riemann integrable on [a,b]. Assert the ordinary derivative at interior continuity points and the appropriate one-sided derivatives at endpoints.
- *fundamental-two (b)*, the proof: The first fundamental theorem only gives this argument for continuous f. It does not prove the full integrable-derivative statement. Instead: Give (b) a separate continuous-case target, or explicitly attach it to a corollary.
- *weierstrass (c)*, the proof: Fejér gives trigonometric polynomials, which are not algebraic polynomials in x. Instead: Apply Fejér to the even periodic function f((1+cos θ)/2), preserve evenness and express cos(kθ) as a polynomial in cos θ. Establish Fejér independently of this density result.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *lebesgue-criterion*: The local Mathlib integral infrastructure does not supply the full classical Riemann integrability criterion via oscillation and null discontinuity sets.
- *fundamental-two*: The partition proof for arbitrary Riemann-integrable derivatives needs a Riemann-sum convergence bridge to the integral used in Mathlib.
- *weierstrass (c)*: The Fejér kernel, uniform approximation and conversion of even trigonometric polynomials all need route-specific infrastructure.

**Begin with:** continuous, fundamental-one, moments.

# T25 | Inequalities | ana-inequalities | ana.ineq
Needs: nothing.
- **amgm** The arithmetic mean of n nonnegative numbers is at least the geometric. *Proofs:* (a) Cauchy's forward and backward induction; (b) convexity of exp; (c) 1+x≤e^x (Pólya); (d) replace two numbers at a time; (e) rearrangement. **comparison** Where equality is visible in each.
- **cauchy-schwarz** *Proofs:* (a) a quadratic polynomial has no two real roots; (b) Lagrange's identity; (c) normalise and use 2ab≤a²+b²; (d) projection to a line; (e) the tensor-power argument. Equality.
- **bernoulli** (1+x)^n≥1+nx for x≥-1, n≥0. **jensen** For convex functions and finite weights. **young**, **holder**, **minkowski** For finite sums. *Two proofs of Hölder:* (a) Young; (b) convexity. *Two of Minkowski:* (a) Hölder; (b) convexity of the unit ball.
- **power-means** The power mean increases with its exponent. **rearrangement** Σa_ib_σ(i) is greatest when both are sorted alike. **chebyshev-sum**. **schur** For real x,y,z≥0, t≥0. **nesbitt** *with three proofs.*
- **triangle** Σ|x_i| and the reverse inequality. **hardy** For p>1 with constant (p/(p-1))^p, finite or infinite sums of nonnegative terms. **hilbert** Σa_mb_n/(m+n) with constant π.
- **isoperimetric-rectangle** and **isoperimetric** For piecewise C¹ closed curves 4πA≤L². *Proof:* Hurwitz, by Fourier series and Wirtinger's inequality.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *amgm*: The empty arithmetic and geometric means are undefined. Instead: Take an integer n≥1.
- *power-means*: Zero entries make the usual negative-exponent formula undefined. Equal entries also preclude strict increase. Instead: For positive entries the power mean is nondecreasing for all real exponents, with the geometric mean at zero. Specify the zero-entry extension separately.
- *hilbert*: The denominator vanishes at m=n=0 if indexing starts at zero, and no sequence hypotheses are given. Instead: For real or complex square-summable sequences indexed from 1, the absolute value of the double sum is at most π‖a‖₂‖b‖₂. Use m+n+1 for zero-based indexing.
- *isoperimetric*: An arbitrary closed curve need not determine a unique enclosed area. Instead: Require a simple closed piecewise C¹ curve with enclosed area, or define the absolute signed area by the line integral for arbitrary closed curves.
- *cauchy-schwarz (a)*, the proof: Nonnegativity alone does not exclude two distinct roots of the zero polynomial. The usual quadratic degenerates for a zero vector. Instead: Handle the zero vector separately and apply the discriminant argument to a genuine quadratic.
- *cauchy-schwarz (e)*, the proof: Tensoring a dimension-dependent bound such as √n loses nothing after taking tensor roots. Instead: Group tensor coordinates by multiplicity type to obtain a polynomial loss in the tensor exponent before taking roots, or supply another subexponential bound.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *isoperimetric*: Hurwitz's route needs arc-length reparametrisation, the area formula and Fourier or Wirtinger estimates for piecewise smooth curves.
- *hilbert*: The sharp π bound needs a weighted kernel estimate and passage to infinite sums.

**Begin with:** bernoulli, cauchy-schwarz, jensen.

# T26 | Repeating a step | ana-contraction | ana.contract
Needs: nothing.
- **banach** A contraction of a nonempty complete metric space has exactly one fixed point, with the estimate of the error. *Proofs:* (a) the orbit is Cauchy; (b) nested closed sets {d(x,Tx)≤ε} (Palais's inequality). **power** If a power of T is a contraction, T has one fixed point. **false-weak** |Tx-Ty|<|x-y| on ℝ without a fixed point; on a compact space it has one. **converse-complete** Quoted only: a converse for completeness.
- **c-complete** C[a,b] is complete in the sup norm. **picard** x'=F(t,x), F continuous and Lipschitz in x near the initial point, has a unique local solution. **gronwall**. **dependence** Continuous dependence on the initial value. **false-unique** x'=3x^(2/3), x(0)=0. **peano** Existence for continuous F. *Proof:* Arzelà–Ascoli and polygons.
- **inverse-function** For C¹ maps of Banach or finite-dimensional spaces with invertible derivative. **implicit-function** *Proofs:* (a) from the inverse function theorem; (b) directly by contraction; (c) in two variables by monotonicity. **lagrange-multiplier** For one constraint.
- **neumann-perturb** The invertible operators on a Banach space form an open set. **volterra** A Volterra equation with continuous kernel has one solution.
- **arzela-ascoli** For C(K), K compact metric. *Proof:* diagonal sequence.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *power*: Without retaining the Banach hypotheses, even a contraction itself can lack a fixed point on an incomplete or empty space. Instead: Let T be a self-map of a nonempty complete metric space and assume Tⁿ is a contraction for some positive integer n.
- *false-weak*: The displayed strict inequality fails when x=y. The compact-space conclusion also fails on the empty space. Instead: Require strict decrease for distinct points and a nonempty compact metric space for the fixed-point conclusion.
- *converse-complete*: The ordinary fixed-point property for contractions on the space itself does not imply completeness. Instead: A metric space is complete iff every contraction of every nonempty closed subspace into itself has a fixed point.
- *peano*: Continuity alone does not guarantee local existence in arbitrary Banach spaces. Instead: Require finite-dimensional state space. For example, on c₀ the continuous field F(x)ₙ=√|xₙ|+1/n admits no solution starting at zero, since each coordinate would be at least t²/4 for t>0.
- *lagrange-multiplier*: A constraint with zero derivative can invalidate the multiplier conclusion, as minimising x subject to x²=0 shows. Instead: Require a regular constraint at the constrained local extremum.
- *volterra*: A continuous kernel alone gives neither existence nor uniqueness for arbitrary Volterra equations, in particular first-kind equations with zero kernel. Instead: Specify the linear second-kind equation u(t)=g(t)+∫ₐᵗK(t,s)u(s)ds with continuous g and K on a compact interval and its integration triangle.
- *implicit-function (c)*, the proof: Monotonicity in two variables only proves the scalar special case, and existence and uniqueness alone do not give differentiability. Instead: Give it a two-variable target with nonzero relevant partial derivative and prove continuity and the derivative formula.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *peano*: Euler polygons, uniform control of their residuals and compactness extraction into a solution require substantial additional ODE infrastructure.
- *implicit-function (b)*: A direct contraction proof still needs uniform parameter estimates and differentiability of the resulting solution map independently of the inverse function theorem.

**Begin with:** banach, power, c-complete.

# T27 | Waves on a finite group | ana-finite-fourier | ana.finfourier
Needs: nothing. G is a finite abelian group, Ĝ its group of characters into ℂ*.
- **orthogonal** Characters are orthonormal for the averaged product, and |Ĝ|=|G|. *Proofs of the second:* (a) structure theorem; (b) extension of characters from subgroups; (c) simultaneous diagonalisation of translations. **bidual** G≅ double dual, naturally. **false-natural** G≅Ĝ has no natural choice.
- **inversion**, **parseval**, **convolution** The transform turns convolution into a product. **poisson** For a subgroup H: the average over H of f is the sum of f̂ over the characters trivial on H.
- **uncertainty** |supp f||supp f̂|≥|G| for f≠0. *Proofs:* (a) norms; (b) rank. **chebotarev** For G of prime order p, |supp f|+|supp f̂|≥p+1, from the nonvanishing of the minors.
- **circulant** The eigenvalues of a circulant matrix. **fft** The transform on ℤ/2^k needs O(k2^k) operations; *state the exact recursion as the theorem.*
- **sum-free** Every finite set of nonzero integers A has a sum-free subset of more than |A|/3 elements. **roth-counting** The number of three-term progressions as a sum over characters. **cauchy-davenport** |A+B|≥min(p,|A|+|B|-1) for nonempty A,B in ℤ/p. *Proofs:* (a) transform of the pair; (b) polynomial method.
- **random-walk** The walk ±1 on ℤ/n, n odd, tends to the uniform distribution, with rate given by the largest |cos(2πk/n)|, k≠0.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *false-natural*: Some individual groups do have automorphism-compatible self-dualities, including the trivial group and C₂. Ordinary naturality also requires addressing the contravariance of duality. Instead: There is no family of self-dualities compatible with every group isomorphism under inverse pullback. C₅ alone obstructs such a family.
- *chebotarev*: The zero function has both supports empty. Instead: Require f≠0.
- *sum-free*: The empty set has no subset of size strictly greater than zero. Instead: Require A nonempty.
- *random-walk*: For n=1 there is no nonzero frequency and the displayed maximum is undefined. Instead: Require odd n≥3 for the spectral rate and handle n=1 as an already uniform walk.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *orthogonal*: `grp.abelian.orthogonality-relations`, exact: character orthogonality is already proved by translation and by inversion of the character table.
- *orthogonal (a)*: `grp.abelian.character-extension.proof-count-the-restrictions`, exact: the structure-theorem count is the first step of this proof.
- *orthogonal (b)*: `grp.abelian.character-extension.proof-one-element-at-a-time`, exact: the extension count and its specialisation to the trivial subgroup give the proposed proof.
- *orthogonal*: `grp.abelian.character-extension`, exact: part 3 states the cardinality. Simultaneous diagonalisation remains a separate route.
- *bidual*: `grp.abelian.double-dual`, partly: evaluation is proved to be an isomorphism by two routes. Full naturality for arbitrary homomorphisms remains.
- *false-natural*: `x.grp.abelian.characters.17.solution`, exact: C₅ is the obstruction and the compatible cyclic cases are classified. Part (c) also handles bidual compatibility under automorphisms.
- *inversion*: `x.grp.abelian.characters.10.solution`, exact: part (a) proves inversion with the unnormalised transform. Rescale consistently for the proposed convention.
- *parseval*: `x.grp.abelian.characters.10.solution`, exact: part (b) proves Parseval with the unnormalised transform.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *chebotarev*: The nonvanishing of every prime Fourier minor needs a substantial cyclotomic determinant argument unless explicitly taken as an input.
- *fft*: The exact recursion needs a careful even-odd equivalence of finite index types and compatible roots of unity at successive sizes.

**Begin with:** convolution, poisson, uncertainty.

# T28 | Waves on the circle | ana-fourier | ana.fourier
Needs: T24.
- **orthogonal**, **bessel**. **riemann-lebesgue** For continuous f. **fejer** The Cesàro means of the Fourier series of a continuous periodic f converge uniformly. **unique** Two continuous functions with equal coefficients are equal. **parseval** For continuous f. *Proofs:* (a) Fejér; (b) a complete orthonormal system in L².
- **dini** Convergence at a point where f is differentiable. **smooth** The coefficients of a C^k function are o(|n|^(-k)). **absolute** A C¹ function is the sum of its Fourier series, uniformly.
- **weyl-criterion** A sequence is equidistributed mod 1 iff its exponential sums average to 0 for every nonzero frequency. **wirtinger** For C¹ periodic f of mean 0.
- **heat** The heat equation on the circle with continuous initial value has a solution smooth for t>0. **poisson-kernel** The Dirichlet problem in the disc.
- **divergence** Some continuous function has a Fourier series that diverges at 0, by uniform boundedness. **uniform-boundedness** *Proofs:* (a) Baire; (b) gliding hump.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *dini*: Differentiability at one point alone does not ensure the Fourier coefficients exist. Instead: Assume an integrable periodic function differentiable at the point, or retain global continuity.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *fejer*: The local Fourier library lacks the full Fejér kernel approximate-identity proof of uniform convergence.
- *divergence*: Uniform boundedness needs the unbounded operator norms of partial sums, including the Dirichlet-kernel L¹ lower bound and continuous test functions.
- *heat*: The Fourier construction requires repeated termwise spatial and time differentiation and recovery of continuous initial data.

**Begin with:** orthogonal, bessel, riemann-lebesgue.

# T29 | One complex derivative | ana-complex | ana.complex
Needs: T24.
- **cauchy-riemann**. **goursat** The integral of a holomorphic f over a triangle inside its domain (with its interior) is 0. **cauchy-disc** Cauchy's theorem and formula for a disc. **analytic** Holomorphic functions are locally power series. **liouville** *Proofs:* (a) Cauchy's estimate; (b) comparison of averages over two large discs (Nelson, for bounded harmonic functions).
- **algebra-theorem** A nonconstant complex polynomial has a root. *Proofs:* (a) Liouville; (b) the minimum of |p| and a direction of descent; (c) winding numbers; (d) real polynomials of odd degree and 2-groups (Galois theory); (e) linear algebra: commuting operators on spaces of odd dimension (Derksen). **comparison** What each uses of the real numbers.
- **identity**, **maximum**, **open-mapping**, **schwarz**. **morera**. **weierstrass-limit** Locally uniform limits of holomorphic functions are holomorphic. **removable** Riemann's theorem.
- **residue** For a disc and finitely many singularities. **argument** and **rouche** For a circle. **disc-automorphisms**. **casorati-weierstrass**.
- **false-real-analogue** A bounded nonconstant smooth function on ℝ: sin.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *algebra-theorem (e)*, the proof: The odd-dimensional commuting-operator lemma alone does not cover complex matrices of arbitrary dimension. Instead: Include Derksen's dimension reduction using the two commuting real operators on Hermitian matrices, with induction on the power of two dividing the dimension.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *algebra-theorem*: `fld.choices.real-facts`, partly: the stronger splitting assertion is quoted. The five proofs remain.
- *algebra-theorem*: `ring.splitting.closures`, partly: algebraic closedness of ℂ is quoted. Avoid using it as a premise in any proposed proof.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *algebra-theorem (e)*: The Hermitian-matrix induction and common-eigenvector argument require a dedicated development avoiding existing algebraic-closedness instances.
- *argument*: The general circle argument principle requires a multiplicity-counting connection between logarithmic derivatives, residues and winding.
- *rouche*: The stated circle route needs the argument principle and a winding-invariance or equivalent contour argument.

**Begin with:** goursat, cauchy-disc, liouville.

# T30 | Metric and compact spaces | top-compact | top.compact
Needs: nothing.
- **three-forms** For metric spaces: compact, sequentially compact, complete and totally bounded are equivalent. **lebesgue-number**. **heine-cantor**. **false-bounded-closed** The unit ball of ℓ² is closed and bounded and not compact. **riesz-ball** The closed unit ball of a normed space over ℝ is compact iff the dimension is finite.
- **completion** Every metric space has a completion, unique up to a unique isometry fixing the space. *Proofs:* (a) Cauchy sequences; (b) x↦d(x,·)-d(a,·) into bounded functions. 
- **ultrafilter-compact** A space is compact iff every ultrafilter converges. **tychonoff** *Proofs:* (a) ultrafilters; (b) Alexander's subbase lemma; (c) for countably many metric spaces, a diagonal sequence. **tychonoff-choice** Tychonoff's theorem for all families implies the axiom of choice.
- **tube**, **closed-map** X is compact iff X×Y→Y is closed for all Y. **compact-hausdorff-bijection** A continuous bijection from a compact to a Hausdorff space is a homeomorphism. **false-bijection** [0,1)→circle.
- **urysohn**, **tietze** For normal spaces. **urysohn-metric** For metric spaces by a formula. **metrisation** A second countable regular Hausdorff space is metrisable.
- **cantor** Every nonempty compact metric space is a continuous image of the Cantor set. **peano-curve** [0,1] maps continuously onto [0,1]². **stone-weierstrass**. **dini-monotone**.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *completion (b)*, the proof: The base point a cannot be chosen in the empty metric space. Instead: Treat the empty completion separately, then choose a in the nonempty case.
- *tychonoff (c)*, the proof: A diagonal subsequence proves only the countable compact-metric special case. Sequential compactness alone does not settle the general product theorem. Instead: Give it a separate countable compact-metric target and establish metrisability of the product.
- *tychonoff-choice*, the proof: Invoking the usual choice-dependent product nonemptiness or compactness machinery would assume the conclusion. Instead: Work in ZF. Adjoin a distinguished point to each factor, use a compact topology in which the original set is closed, and apply the finite intersection property inside the product with its distinguished tuple.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *tube*: `top.family.tube`, exact: the stronger rectangle formulation is proved in top.tube.widen.proof.
- *closed-map*: `top.tube.projection`, partly: the forward implication is proved in top.tube.projection.proof. The converse remains.
- *compact-hausdorff-bijection*: `top.infinity.bijection`, exact: the statement is already present. Supply the proof.
- *false-bijection*: `cat.arrows.continuous`, partly: the general false claim is present with the discrete-to-indiscrete witness in cat.arrows.continuous.witness. The half-open interval witness is new.
- *urysohn*: `top.dyadic.separator`, exact: the normal-space statement and dyadic proof in top.dyadic.separator.proof are present, including empty closed sets.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *tychonoff-choice*: An ordinary Lean theorem using classical choice cannot certify the claimed ZF implication. A choice-free foundations development or an internal model is needed.
- *peano-curve*: A direct construction needs compatible refinements, continuity and surjectivity, or a separately established Cantor extension route.

**Begin with:** three-forms, lebesgue-number, heine-cantor.

# T31 | Loops | top-homotopy | top.loops
Needs: nothing.
- **path-lifting**, **homotopy-lifting** For ℝ→S¹. *Two proofs of path lifting:* (a) Lebesgue number; (b) least upper bound. **circle** π_1(S¹)≅ℤ. **degree** Homotopic maps S¹→S¹ have equal degree and conversely.
- **no-retraction** The disc does not retract to its boundary. *Proofs:* (a) π_1; (b) Sperner's lemma through Brouwer. **brouwer-disc** *Proofs:* (a) from no retraction; (b) Sperner's lemma; (c) the game of Hex. **perron-from-brouwer** A 3×3 matrix with positive entries has a positive eigenvector.
- **borsuk-ulam-plane** A continuous map S²→ℝ² identifies some antipodal pair. **ham-sandwich-plane** Two bounded open sets in the plane are bisected by one line.
- **base-point** A path gives an isomorphism of fundamental groups, changed by conjugation. **product** π_1 of a product. **sphere** S^n is simply connected for n≥2. **topological-group** π_1 of a topological group is abelian. *Proofs:* (a) Eckmann–Hilton; (b) a homotopy written down.
- **eckmann-hilton**. **plane-minus-point** ℝ² is not homeomorphic to ℝ^n for n≥3. **hairy-ball-plane** *State only what is proved:* a tangent field on S¹ exists, on S² none without zero, by winding numbers.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *no-retraction (b)*, the proof: This route and brouwer-disc (a) would be circular if the latter supplies the cited Brouwer theorem. Instead: Cite only the independently proved Sperner route for Brouwer. Record the reverse implication separately.
- *topological-group (b)*, the proof: Writing down the interchange homotopy alone can reproduce the Eckmann–Hilton proof. Instead: Give a direct homotopy between the two concatenations using the two boundary routes in the square (s,t)↦α(s)β(t), without invoking the abstract interchange argument.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *path-lifting*: `top.gear.lifting`, partly: unique path lifting for general coverings is stated. The two proposed proofs for the real cover remain.
- *homotopy-lifting*: `top.gear.lifting`, partly: invariance of the lifted endpoint under endpoint-fixed homotopy is stated. Full continuous lifting of the homotopy remains.
- *circle*: `top.gear.winding`, exact: winding gives the isomorphism for ℝ/ℤ at zero. Supply the proof.
- *circle*: `top.loops.winding`, exact: the arbitrary-base-point version for ℝ/4ℤ is stated.
- *eckmann-hilton*: `top.interchange.laws`, exact: the common-unit statement and proof in top.interchange.laws.proof are present. top.interchange.units-agree also treats initially separate units.
- *product*: `grp.free.eg-fundamental-groups-stated-without-proof`, partly: the torus case is quoted. The general product theorem remains.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *brouwer-disc*: The Sperner and Hex routes require substantial planar combinatorics, triangulations and a limiting construction.
- *borsuk-ulam-plane*: The antipodal degree obstruction and its relation to extension over the hemisphere need additional topology.
- *hairy-ball-plane*: The winding-number proof requires tangent-field coordinates on both hemispheres and a rigorous transition-degree calculation.

**Begin with:** base-point, product, circle.

# T32 | Coverings | top-coverings | top.coverings
Needs: T31.
- **covering** Definition. **sheets** The number of sheets is constant over a connected base. **unique-lift**, **path-lifting**, **homotopy-lifting**. **fibre-action** π_1(X,x) acts on the fibre; for X and the total space path connected the fibre is π_1(X,x)/p_*π_1(E,e) as a set with action, so the number of sheets is an index. *Relate to orbit and stabiliser.*
- **criterion** The lifting criterion for path connected and locally path connected sources. **universal** Existence for path connected, locally path connected, semilocally simply connected spaces. **classification** By conjugacy classes of subgroups. **deck** The deck group is N(H)/H; the covering is normal iff H is.
- **free-quotient** If a group acts by homeomorphisms so that each point has a neighbourhood disjoint from its translates, the quotient map is a covering, and π_1 of the quotient of a simply connected space is the group. **examples** ℝ^n→torus; S^n→projective space; z^n.
- **graph-free** The fundamental group of a connected graph is free. **nielsen-schreier-topological** Subgroups of free groups are free, with the index formula by Euler characteristic. *Compare with the algebraic proofs in the library.*
- **false-local-homeomorphism** A surjective local homeomorphism that is not a covering.

**Corrections.** Found by GPT-6.3 Astra when it checked this selection. They replace the text above.

- *unique-lift*: Agreement at one point does not determine a lift on other connected components. Instead: Require a connected source, or agreement at a point of every connected component.
- *classification*: Conjugacy classes of subgroups classify connected coverings under the usual base hypotheses, not arbitrary coverings. Even a point has disconnected coverings of every positive cardinality. Instead: For a path-connected, locally path-connected, semilocally simply connected base classify path-connected coverings up to isomorphism by conjugacy classes of subgroups. Use π₁-sets for arbitrary coverings.
- *deck*: The normaliser formula fails for disconnected coverings. A two-point covering of a point has deck group S₂ and trivial base fundamental group. Instead: Require a path-connected covering over a path-connected locally path-connected base, with H the image of the based fundamental group.
- *examples*: S⁰ is disconnected, S¹ is not simply connected, and zⁿ on all of ℂ is branched at zero for n>1. Instead: For the universal sphere cover take n≥2. Treat S¹→ℝP¹ as a two-sheeted nonuniversal cover. Use z↦zⁿ on ℂ× or S¹ with nonzero integer n.
- *nielsen-schreier-topological*: The ordinary numerical Euler-characteristic formula requires finite rank and finite index. Infinite index alone does not determine subgroup rank. Instead: State freeness without restrictions, the numerical rank formula for finite rank and finite index, and the infinite-rank finite-index case separately.

**Already in the library.** Open these first. Cite them, and write only what is missing.

- *covering*: `top.gear.lifting`, exact: the evenly covered neighbourhood definition is present.
- *path-lifting*: `top.gear.lifting`, exact: existence and uniqueness with a prescribed starting point are stated. Supply the general proof.
- *homotopy-lifting*: `top.gear.lifting`, partly: the endpoint-invariance consequence is stated. The full lifting theorem remains.
- *fibre-action*: `top.gear.motion`, partly: the transitive action is proved for the threefold circle cover. top.gear.returns computes its stabiliser. The general theorem remains.
- *free-quotient*: `grp.free.free-action-implies-free.proof-fundamental-group-of-the-quotient-graph`, partly: the simply connected quotient assertion is explicitly quoted in fact 2. Supply the covering construction and proof.
- *graph-free*: `grp.free.free-action-implies-free.proof-fundamental-group-of-the-quotient-graph`, partly: fact 3 quotes the full statement with the spanning-tree basis. Supply the topological proof.
- *nielsen-schreier-topological*: `grp.free.nielsen-schreier`, exact: unrestricted freeness is already established algebraically. The covering-space derivation remains.
- *nielsen-schreier-topological*: `grp.free.schreier-index-formula`, exact: the finite-index rank statements are present, including infinite ambient rank.
- *nielsen-schreier-topological*: `grp.free.schreier-index-formula.proof-edges-minus-vertices-of-the-coset-graph`, partly: the Euler count on the coset graph is already proved. The new contribution must establish the topological covering and fundamental-group identifications.

**Hard to certify with the pinned Mathlib.** Do these last, and leave them open if the route cannot be formalised.

- *universal*: The path-class construction, its topology and the general simply connected covering existence theorem need substantial additional infrastructure.
- *classification*: Realisation of arbitrary subgroups by coverings and the conjugacy classification require a general covering-space classification development.
- *nielsen-schreier-topological*: The bridge from geometric realisations of arbitrary graphs to free fundamental groups and covering graphs is substantial, especially for infinite graphs.

**Begin with:** covering, unique-lift, path-lifting.
