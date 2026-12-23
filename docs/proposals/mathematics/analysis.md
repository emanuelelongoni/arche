# A river for analysis

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory, and the owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms.

## The shape

An analyst wants something that cannot be written down: the solution of an equation, the value of an integral, the best shape. They build approximations that can be written down, prove one bound that holds for all of them at once, and pass to the limit. Most of the day goes into the bound.

The arrangement follows from that one idea: **approximate, bound uniformly, pass to the limit.** What changes from one part of analysis to another is what is approximated, and in which sense the limit is taken.

A tree would mislead, because the parts of analysis separate and then meet again. I would draw a river. Its **source** is the theory of limits. The **main stream** is calculus and measure. It divides into three **channels**: functions of a complex variable, frequencies, and functions regarded as points of a space. The channels run together again in the **delta**, where the equations are. The Laplace operator $\Delta$ shows why. In the plane, the real functions with $\Delta u = 0$ are locally the real parts of holomorphic functions. On the whole space, away from frequency zero, solving $-\Delta u = f$ becomes division by $|\xi|^2$. On a bounded region it is solved by a projection in a Hilbert space.

## The river

The marks are those of the group theory proposal. **Exists**: readings are written. **Enough**: a first spine could be written on what the library states and proves. **Some**: useful statements exist, but the central idea is missing. **Nothing**: at most a passing mention.

### Source: limits

It teaches one to say exactly how close is close enough, and to find one bound that serves infinitely many cases.

*Limits of numbers and functions*
- What does it mean that the line has no gaps? **Some**: planned in the frozen graph, and used in topology
- When does an infinite sum have a value, and may its terms be moved? **Nothing**
- What survives when functions converge, and what is lost? (Uniform convergence.) **Nothing**

*Limits that must exist*
- When does repeating a step lead to a solution? (The contraction principle.) **Nothing**: only the fixed point theorem for ordered sets
- When must a sequence of functions have a convergent subsequence? (Arzelà–Ascoli.) **Nothing**: compactness itself is held in topology

### Main stream: change and size

It teaches one to replace a function by a simpler one near a point, and to measure sets and functions so that limits behave.

*Change*
- What does the derivative know about the function? (The mean value theorem, Taylor's formula.) **Nothing**: only formal derivatives of polynomials
- How does Newton's method find a root? **Nothing**
- When can an equation be solved for some of its variables? (The inverse and implicit function theorems.) **Nothing**
- What does the boundary know about the inside? (The fundamental theorem of calculus, Stokes's theorem.) **Nothing**

*Size*
- What can be measured, and what cannot? (Lebesgue measure.) **Nothing**: a set of representatives for $\mathbb{R}/\mathbb{Q}$ is there, but no measure
- When may a limit pass through an integral? **Nothing**
- When is a function recovered from its averages? (Lebesgue's differentiation theorem, maximal functions.) **Nothing**

### Channel 1. One complex variable

It teaches how much follows from a single strong hypothesis, and how to compute by moving a path.

- Why does one complex derivative on an open set give all the others? (Cauchy's theorem.) **Nothing**
- What does an integral round a loop pick up? (Residues.) **Nothing**
- How far can a function be continued beyond its power series? **Nothing**: power series are only formal
- When can one region be carried onto another without changing angles? (The Riemann mapping theorem.) **Nothing**
- What do the zeros of a function say about it as a whole? (Growth, products, the zeta function.) **Nothing**

### Channel 2. Frequencies

It teaches one to take a function apart into waves, and to find out which operations on the waves are harmless.

- Of which pure waves is a function made? (Fourier series.) **Some**: finite abelian groups, not the circle
- When does a Fourier series give the function back? **Nothing**
- Why can a function and its frequencies not both be concentrated? **Nothing**
- Which operations on frequencies are bounded? (Singular integrals, multipliers.) **Nothing**
- What does curvature do to a wave? (Oscillatory integrals, the restriction problem.) **Nothing**

### Channel 3. Functions as points

It teaches one to do geometry in spaces of functions, and to notice which finite-dimensional habits fail there.

*Spaces*
- What goes wrong in infinitely many dimensions? (Norms, compactness, weak limits.) **Some**: the algebraic dual only, with no norm
- Are there enough continuous linear measurements? (Hahn–Banach, separation of convex sets.) **Nothing**
- What does completeness force on a family of operators? (Uniform boundedness, open mappings.) **Some**: Baire's theorem is proved in topology, but no operator appears

*Operators*
- Which operators on a Hilbert space have enough eigenvectors? **Some**: finite dimension only
- What replaces eigenvectors when there are none? (The spectral theorem for self-adjoint operators.) **Nothing**
- What can be known about an operator by counting solutions? (The Fredholm index.) **Nothing**
- When does an algebra of operators come from a space? (Gelfand duality, $C^*$-algebras.) **Nothing**

### Delta: equations and best choices

It teaches one to prove that something exists before knowing what it looks like, and then to find out what it looks like.

*One variable of time*
- When does a law of change fix the future? (Picard–Lindelöf, Peano.) **Nothing**
- What happens to the solutions on a walk round a singular point? (Monodromy.) **Nothing**

*Several variables*
- What can it mean to solve an equation without differentiating? (Distributions, weak solutions.) **Nothing**
- How much does control of the derivative say about the function? (Sobolev's inequality.) **Nothing**
- Why are some solutions smoother than anyone asked? (Harmonic functions, elliptic regularity.) **Nothing**
- How does heat forget, and how does a wave remember? **Nothing**
- When does a smooth solution stop being smooth? (Shocks, blow-up.) **Nothing**

*Best choices*
- When is there a best function? (Convexity, the direct method.) **Nothing**
- What equation must a best function satisfy? (Euler–Lagrange, and the regularity of minimisers.) **Nothing**

## Turning it

**From functions to what tests them.** A function need not be known by its values. A locally integrable function is determined almost everywhere by its integrals against test functions. Measures, distributions and weak limits now stand in one place, which is the dual of a space of functions. The turn is real by a theorem of Riesz and Markov: for a compact Hausdorff space $K$, the continuous linear functionals on the real continuous functions on $K$ are exactly the integrals against finite regular signed Borel measures. So measure theory can be reached from functional analysis as well as the other way round.

**From position to frequency.** The Fourier transform exchanges translation with multiplication by a wave, and differentiation with multiplication by a coordinate. Smoothness on one side becomes decay on the other, so Sobolev spaces move next to Fourier series, and equations with constant coefficients move next to algebra. The turn loses nothing: a function $f$ in $L^2(\mathbb{R}^n)$ has all weak derivatives up to order $k$ in $L^2$ exactly when $(1+|\xi|)^k \hat f(\xi)$ is in $L^2$.

**From solving to minimising.** Many equations say that something is as small as it can be. The Dirichlet problem moves next to the projection onto a subspace. For a bounded open set $\Omega \subset \mathbb{R}^n$ and $f \in L^2(\Omega)$, a function $u \in H^1_0(\Omega)$ is a weak solution of $-\Delta u = f$ exactly when it minimises $\tfrac12 \int |\nabla u|^2 - \int fu$ over $H^1_0(\Omega)$. There is exactly one such $u$. Not every equation has such a form.

**By change of scale.** Stretch the variable and see which inequalities can survive. For $1 \le p < n$, a bound $\lVert f \rVert_q \le C \lVert \nabla f \rVert_p$ for all smooth $f$ of compact support in $\mathbb{R}^n$ can hold only for $q = np/(n-p)$. This is found by scaling alone, and Sobolev's theorem says that for this $q$ the bound is true. Seen this way, Sobolev's inequality, the restriction problem and the blow-up of solutions belong together, since in each scaling finds the critical exponents and suggests where the difficult estimates lie.

## Bridges

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---|---|---|---|---|
| Of which pure waves is a function made? | group-theory | What do its maps to the circle know about an abelian group? | same theorem | The characters of a compact abelian group form an orthonormal basis of its square-integrable functions; finite groups and the circle are two cases. |
| How does Newton's method find a root? | ring-theory | What can be solved in power series that could not be solved before? | same proof | Hensel's lemma for a simple root is Newton's iteration, with convergence measured by powers of an ideal in a complete ring. |
| Are there enough continuous linear measurements? | linear-algebra | When does a system of linear inequalities have a solution? | is a case of | Farkas's lemma separates a point from a finitely generated cone, which is closed and convex; the separation theorem does this for any closed convex set in a normed space. |
| Which operators on a Hilbert space have enough eigenvectors? | linear-algebra | Which operators have perpendicular eigenvectors? | is a case of | A compact normal operator on a complex Hilbert space has an orthonormal basis of eigenvectors; the finite-dimensional theorem there is a case of this one. |
| What does completeness force on a family of operators? | topology | What does completeness force to exist? | uses | By Baire's theorem, a family of bounded operators on a Banach space that is bounded at each point is bounded in norm. |
| What can be known about an operator by counting solutions? | topology | What does a loop remember after it is deformed? | same theorem | The Toeplitz operator of a continuous nowhere zero function on the circle is Fredholm, and its index is minus the winding number of the function. |
| What can be known about an operator by counting solutions? | topology | How twisted can a family of vector spaces be? | dictionary | Atiyah and Jänich: for compact Hausdorff $X$, homotopy classes of maps from $X$ to the Fredholm operators on a separable infinite-dimensional complex Hilbert space correspond to elements of $K^0(X)$. |
| When does an algebra of operators come from a space? | ring-theory | What shape do the prime ideals of a ring make? | dictionary | For compact Hausdorff $X$ the points of $X$ are the maximal ideals of $C(X)$, and every commutative unital $C^*$-algebra is $C(X)$ for such an $X$ (Gelfand). |
| What does the boundary know about the inside? | topology | What can integrals of differential forms detect? | uses | By Stokes's theorem the integral of a closed form over a cycle does not change when a boundary or an exact form is added. |
| What happens to the solutions on a walk round a singular point? | topology | Which spaces lie evenly over a given one? | uses | Away from singularities, germs of solutions of a linear holomorphic equation form a covering space, whose path lifting gives the monodromy representation. |
| How much does control of the derivative say about the function? | geometry | Which shape encloses the most? | same theorem | In $\mathbb{R}^n$, $n \ge 2$, the isoperimetric inequality is equivalent to the sharp bound of $\lVert f \rVert_{n/(n-1)}$ by $\lVert \nabla f \rVert_1$. |
| When does a law of change fix the future? | geometry | What is a straight path, and when is it shortest? | uses | A geodesic solves an ordinary differential equation of second order, so a point and a velocity determine it. |
| What can be measured, and what cannot? | logic-and-set-theory | What does it cost to choose? | uses | The axiom of choice gives one number from each coset of $\mathbb{Q}$ in $\mathbb{R}$, taken in $[0,1]$, and the set of these numbers is not Lebesgue measurable (Vitali). |
| When is a function recovered from its averages? | probability | Can a fair game be beaten? | same proof | The averages of an integrable function over smaller and smaller dyadic cubes form a martingale, and the weak bound for the dyadic maximal function is Doob's inequality. |
| How does heat forget, and how does a wave remember? | probability | What does a random walk look like from far away? | dictionary | For bounded continuous $f$, the mean of $f(x + B_t)$ over Brownian motion $B$ solves $\partial_t u = \tfrac12 \Delta u$ with initial value $f$. |
| What do the zeros of a function say about it as a whole? | number-theory | How are the primes spread among the numbers? | uses | The prime number theorem is equivalent to the statement that the zeta function has no zero with real part $1$. |
| Why can a function and its frequencies not both be concentrated? | physics | Why can position and momentum not both be sharp? | same theorem | For a unit vector in $L^2(\mathbb{R})$, Heisenberg's inequality bounds from below the product of the spreads of the function and of its Fourier transform. |
| What equation must a best function satisfy? | physics | Why does a motion make its action stationary? | same theorem | A smooth path is stationary for $\int L(q, \dot q, t)\,dt$ with fixed ends exactly when it satisfies the Euler–Lagrange equations. |

**False friends.** The formal derivative of a polynomial agrees with the analyst's derivative over $\mathbb{R}$, and its rules carry over to any field, but the theorems that recover a function from its derivative do not: in characteristic $p$ the polynomial $x^p$ has derivative zero. The Knaster–Tarski theorem and the contraction principle both find fixed points, but one rests on order and the other on distance, and neither gives the other.

## What is there now

The atom library has no analysis. There is no prefix for it, and a search of all 23,451 atoms finds no occurrence of "Lebesgue", "Banach", "Hilbert space", "holomorphic", "differential equation", "uniform convergence" or "mean value theorem". "Fourier" occurs in one atom.

Around the edges there is more than this suggests.

- **Finite Fourier analysis.** Characters of finite abelian groups and their orthogonality are proved among the group atoms. Inversion and Parseval's identity are there as the solution of one exercise.
- **Topology.** Complete metric spaces and Baire's theorem, with a proof; compactness; the compact-open topology.
- **Linear algebra.** Orthogonal projection, and the spectral theorem for normal operators on a finite-dimensional complex space.
- **Algebra.** Formal power series, and formal derivatives as a test for repeated roots.

The frozen graph has seventeen nodes that belong here: five on sequences and continuity on the line, and twelve on metric spaces, norms and sequential compactness. It also has one on least upper bounds. They are plans with lists of points to know, not atoms. They stop before the derivative.

My marks rest on word searches for some eighty terms of analysis and its neighbours, on the openings of a few dozen atoms, and on the linear algebra proposal for that field. I checked no proofs.

## An order of growth

1. **Of which pure waves is a function made?** It can start with few new atoms, since the finite case is proved, and its strongest bridge goes to an inquiry in group theory. Missing: convolution on a finite group; then, for the circle, the integral of a continuous function, orthogonality, Bessel's inequality, Fejér's theorem and Parseval's identity.
2. **What does it mean that the line has no gaps?** Everything later rests on it, and the frozen graph gives a plan. Missing as atoms: least upper bounds, monotone sequences, Bolzano–Weierstrass, the intermediate value theorem, extreme values.
3. **What does the derivative know about the function?** Missing: everything from the definition to Taylor's formula with a remainder.
4. **When does repeating a step lead to a solution?** One short proof with many uses. Missing: the contraction principle; completeness of $C[a,b]$; the inverse function theorem. Newton's method can follow at once and opens the bridge to Hensel's lemma.
5. **When does a law of change fix the future?** The first reward, and dynamics and geometry wait for it. Missing: the theorem of Picard and Lindelöf; Gronwall's inequality; dependence on the initial value; an equation with more than one solution.
6. **When may a limit pass through an integral?** It needs the inquiry on measure beside it. Missing: Lebesgue measure, the integral, monotone and dominated convergence, completeness of $L^p$, Fubini's theorem. Probability waits for this one.
7. **What does completeness force on a family of operators?** Baire's theorem is ready. Missing: bounded operators; the principle of uniform boundedness; the open mapping theorem; a continuous function whose Fourier series diverges at a point.
8. **Why does one complex derivative on an open set give all the others?** It opens the first channel. Missing: path integrals, Cauchy's theorem and formula, Liouville's theorem. The library could then prove that $\mathbb{C}$ is algebraically closed, which its algebra now quotes.
9. **Which operators on a Hilbert space have enough eigenvectors?** Missing: the projection theorem in a Hilbert space; compact operators; the theorem itself.
10. **What can it mean to solve an equation without differentiating?** It opens the delta. Missing: weak derivatives, $H^1_0$, Poincaré's inequality, the Dirichlet problem.

## What I am unsure of

1. **Whether the river hides too much.** Real analysis feeds all three channels, but operators also feed frequencies, and complex analysis feeds operators. I drew only the main current.
2. **How the foundations should be taught.** Items 2 and 3 are long and hold few surprises. One could teach them only as far as the first Fourier inquiry needs. I would, but fluency in estimates comes from doing many of them.
3. **How much may be quoted.** The modern theory of nonlinear equations, the restriction problem and the regularity of minimisers have long proofs. Carleson's theorem, that the Fourier series of a square-integrable function converges almost everywhere, can only be quoted. Whether smooth solutions of the Navier–Stokes equations in three dimensions can break down is open.
4. **Where equations live.** Ordinary equations could belong to dynamics and variational problems to geometry. I kept existence and regularity here, and sent long-time behaviour to dynamics.
5. **Whether the frozen graph should be used.** Its nodes on metric spaces overlap the topology atoms. Somebody has to decide which of the two is the source.
