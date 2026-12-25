<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Atoms still to be written

133 atoms that the proposed readings need and the library does not hold: 115 statement, 8 definition, 1 example, 6 proof, 1 construction, 2 comparison.

They are grouped by the iteration that needs them first. Nobody has checked the wording but its author: check each statement before an atom is written from it.

## Iteration 2: The inquiries that already hold readings, complete

2 atoms.

### Linear algebra in iteration 2

| Kind | What | For | Why |
|---|---|---|---|
| statement | An invertible square matrix over a field has a factorisation $A = LU$, with ones on the diagonal of $L$, exactly when all its leading principal minors are nonzero | When is elimination a factorisation? | The library defines the factorisation, shows one matrix without it, and proves uniqueness. It has no test for existence. |
| statement | For every invertible square matrix $A$ over a field there is a permutation matrix $P$ with $PA = LU$. The permutation need not be unique | When is elimination a factorisation? | It says what elimination with exchanges gives. The rows $(1,0)$ and $(1,1)$ in either order show that $P$ is not unique. |

## Iteration 3: The first arc from end to end, with pieces and averages

2 atoms.

### Groups in iteration 3

| Kind | What | For | Why |
|---|---|---|---|
| definition | The Hall polynomial: the number of subgroups of type $\mu$ with quotient of type $\nu$ in a finite abelian $p$-group of type $\lambda$ | How many subgroups does it have? | The bridge to symmetric functions; the library counts subgroups case by case. |
| statement | Hall's algebra: the products of types under Hall polynomials are associative and commutative | How many subgroups does it have? | Carries the bridge from abelian groups to partitions and tableaux. |

## Iteration 4: The first treatises

4 atoms.

### Groups in iteration 4

| Kind | What | For | Why |
|---|---|---|---|
| statement | The universal embedding theorem of Krasner and Kaloujnine: every extension of $N$ by $Q$ embeds in the wreath product of $N$ by $Q$ | Which group holds every extension of one group by another? | It is what makes the wreath product the home of all extensions; nothing in the library states it. |
| statement | A wreath product $A \wr Q$ with $A \ne 1$ is finitely presented only if $A$ is finitely presented and $Q$ is finite (Baumslag), with the lamplighter group as the first case | Which group holds every extension of one group by another? | The centre is held as a witness; the lamplighter group, which two readings on groups from afar need, is not. |

### Algebras in iteration 4

| Kind | What | For | Why |
|---|---|---|---|
| comparison | The Baer sum of module extensions beside that of group extensions (grp.cohomology.baer-sum, which is held): one construction, with the place where commutativity of the kernel is used | What is common to extensions of modules and of groups? | The bridge's whole content. |
| statement | The balance of Tor read from the two spectral sequences of a double complex (mod.spectral.double, which is held) | What does a filtered complex converge to? | First use, and a second proof of a theorem already held. |

## Later

125 atoms.

### Groups

| Kind | What | For | Why |
|---|---|---|---|
| comparison | Jordan–Hölder for groups with operators, for modules and for subspaces: the same refinement, with what each instance adds | How is the same argument used for modules and for groups? | The bridge reading would otherwise invent the comparison in prose. |
| proof | Huppert: a finite group whose maximal subgroups all have prime index is supersolvable | What does it mean that every chief factor is cyclic? | `grp.solvable.huppert-converse` proves two steps and leaves the last case. |
| statement | Ulm's theorem for countable abelian $p$-groups (statement, Ulm invariants, and the case of finite length) | When does a group fail to be a sum? | Says how far the description does reach; without it the inquiry has no end. |
| statement | Frobenius's criterion for a normal $p$-complement | When does a normal complement at a prime exist? | The library has Burnside's; the reading compares them. |
| statement | Alperin's fusion theorem: conjugation of subsets of a Sylow subgroup is a chain of conjugations in normalisers of its subgroups | Where is the conjugacy of $p$-elements decided? | The atlas asks whether the pattern can be studied without the group. This is the first theorem of that study. |
| definition | A fusion system on a finite $p$-group, with the fusion system of a group | Where is the conjugacy of $p$-elements decided? | Needed to state the question of the inquiry at all. |
| statement | The Lie ring attached to a central series: the commutator induces a bracket on the sum of the factors | What bracket do commutators leave on the layers? | Carries "linear algebra sees" beyond elementary abelian groups; also the bridge to Lie algebras. |
| statement | A $p$-group of maximal class of order $p^n$ is generated by two elements and has exactly one normal subgroup of each index $p^k$ with $2 \le k \le n$ | How slowly can a central series descend? | A place to see that the sorting never becomes a list. |
| proof | Gaschütz: a finite $p$-group of order at least $p^2$ has an outer automorphism of order a power of $p$ | How large can the automorphism group be? | `grp.pgroups.outer-automorphism-of-p-power-order` proves the abelian case only. |
| statement | The theorem of O'Nan and Scott: the types of finite primitive groups by their socle | What do the orbits on pairs draw? | The answer to the inquiry's question. The library has the affine case and the product action only. |
| statement | Zassenhaus's theorem on sharply 2-transitive finite groups: they come from near-fields (statement and the reduction to an elementary abelian normal subgroup) | What is a group in which only the identity fixes two points? | The library has the examples and Frobenius groups, not the reason the examples are all. |
| statement | Schreier's lemma turned into the algorithm of Schreier and Sims, with its invariant and its proof of termination | What does a base with stabilisers say about the order? | The reading is about this algorithm and it is not in the library (only fr/135 and the base bound). |
| example | The Schreier–Sims run for the group of the $2\times2\times2$ cube | What does a base with stabilisers say about the order? | One worked case the reader can follow by hand. |
| definition | A building as a set of chambers with a distance in a Coxeter group | Which axioms does this pattern satisfy? | The question of the atlas "of which geometry is it the shadow" cannot be stated without it. |
| statement | A group with a BN-pair acts strongly transitively on a building, and a strongly transitive action on a thick building gives a BN-pair | Which axioms does this pattern satisfy? | The answer. |
| statement | The seventeen plane crystallographic groups up to isomorphism (with the point groups and the lattice types; classification proved for one point group in full) | How many patterns can fill the plane? | The library stops at the possible rotations. |
| statement | Bieberbach's first theorem: a crystallographic group contains a lattice of translations of finite index | How many patterns can fill the plane? | Turns a pattern into an extension; joins this inquiry to cocycles. |
| statement | A Coxeter group acts faithfully on its Tits cone, so every Coxeter group is linear | What does the element that turns everything over do? | The library proves the relations for finite groups; the infinite ones need this. |
| statement | Congruence subgroups: reduction $\mathrm{SL}_n(\mathbb{Z}) \to \mathrm{SL}_n(\mathbb{Z}/m)$ is onto | Does some congruence see every subgroup of finite index? | Needed for every statement about finite quotients of integer matrices. |
| statement | The congruence subgroup property fails for $\mathrm{SL}_2(\mathbb{Z})$ (a subgroup of finite index that is not a congruence subgroup) | Does some congruence see every subgroup of finite index? | The surprise on which the inquiry turns; holds from free quotients already in the library. |
| proof | $\mathrm{GL}_4(\mathbb{F}_2) \cong A_8$ | When are two simple groups the same? | `grp.linear.exceptional-isomorphisms` lists it and leaves this row unproved. |
| proof | Groups of exponent 3 and of exponent 4 with finitely many generators are finite | Why are groups of matrices no counterexamples? | grp.free.burnside-small-exponents quotes both; exponent 3 has a short proof. |
| statement | A finitely presented group with unsolvable word problem exists (Novikov–Boone), with the embedding steps from a machine to HNN extensions | When do finite quotients decide equality of words? | The library has HNN extensions and halting, and nothing that joins them. |
| statement | The theorem of Adian and Rabin: no procedure decides a Markov property | When do finite quotients decide equality of words? | The inquiry's strongest answer. |
| statement | The structure theorem of Bass and Serre: a group acting on a tree is the fundamental group of a graph of groups | How is a group read off from any tree it acts on? | The library has the two one-edge cases only. |
| statement | Kurosh's theorem on subgroups of free products | How is a group read off from any tree it acts on? | The natural first use of the structure theorem. |
| statement | Gromov's theorem on polynomial growth (quoted), with the theorem of Milnor and Wolf for solvable groups proved | How fast can a group grow? | Two readings already speak of growth types and cannot say which groups grow polynomially. |
| definition | The number of ends of a finitely generated group, with $0, 1, 2$ or infinitely many | How many ways lead to infinity? | The atlas asks what can be seen at infinity. |
| statement | A group with two ends is virtually infinite cyclic | How many ways lead to infinity? | First theorem about ends. |
| definition | Kazhdan's property (T) | Which groups refuse to be averaged over? | The atlas's opposite of amenability; nothing in the library. |
| statement | A discrete amenable group with property (T) is finite; $\mathrm{SL}_3(\mathbb{Z})$ has property (T) (the second part quoted) | Which groups refuse to be averaged over? | Gives the opposite its content and a bridge to expanders. |
| proof | Markov's theorem: braids with isotopic closures are joined by conjugations and stabilisations | Which braids close to the same knot? | `grp.braids.markov` quotes the hard direction, and two readings rest on it. |
| statement | The principal series and cuspidal pattern for $\mathrm{GL}_n(\mathbb{F}_q)$: every irreducible lies in the induction of a cuspidal of a Levi subgroup | Which do not? | Says what of the $2\times2$ case is general. |
| definition | Blocks of a group algebra and the defect group | How do the modules fall into blocks? | The last step of the inquiry: how the modules are linked. |
| statement | Brauer's first main theorem | How do the modules fall into blocks? | What the defect groups are for. |
| statement | A homomorphism between the Lie algebras of two closed groups of matrices comes from a homomorphism of the groups if the first one is connected and simply connected | When are two groups the same near the identity and yet different? | The covering of SO(3) by SU(2) shows why the hypothesis is needed. |
| statement | The connected Lie subgroups of a Lie group correspond to the subalgebras of its Lie algebra | Which subgroups does the Lie algebra see? | Rests on the theorem of Frobenius on fields of planes. |
| statement | In a compact connected Lie group every element lies in a maximal torus, and all maximal tori are conjugate | Why does every element turn about some axis? | The spectral theorem for unitary matrices is the first case. |
| statement | Weyl's integration formula for the unitary groups | What does the torus remember of a representation? | It turns characters into symmetric functions. |
| statement | The Jordan decomposition in a linear algebraic group over an algebraically closed field stays inside the group and is respected by homomorphisms | Can every element be split into a semisimple and a unipotent part? | The first theorem that uses the equations and not only the matrices. |
| statement | Borel's fixed point theorem: a connected solvable linear algebraic group over an algebraically closed field has a fixed point on every nonempty projective variety on which it acts | Why has a connected solvable group a fixed point? | It generalises the common eigenvector and gives the conjugacy of Borel subgroups. |

### Algebras

| Kind | What | For | Why |
|---|---|---|---|
| statement | The Lindenbaum–Tarski algebra: the propositional formulas up to provable equivalence form the free Boolean algebra on the variables, and a formula is provable exactly if it equals 1 there | Is a proof with "and", "or" and "not" a calculation in an algebra? | The bridge is on this theorem. Completeness then says that the algebra with two elements satisfies no law that is not derivable. |
| statement | The deformations of the first order of an associative algebra, up to equivalence, are the second Hochschild cohomology group | What must the first step of a deformation satisfy? | The same pattern as extensions of groups, one subject further. |
| statement | The loop algebra of a simple complex Lie algebra has, up to equivalence and scale, one nontrivial central extension by a line | Why does a term appear that commutes with everything? | The beginning of affine Lie algebras. |

### Topology

| Kind | What | For | Why |
|---|---|---|---|
| statement | A filtered finite complex has, over a field, a homology that splits into intervals in one way | What does it mean that a hole lasts? | The structure theorem over a principal ideal domain, read as a bar code. |
| statement | The bar codes of two functions on a finite complex are no further apart than the functions | What does it mean that a hole lasts? | Stability makes the picture usable for data with errors. |
| statement | Every closed orientable triangulated three-manifold has a Heegaard splitting | Why can every closed three-dimensional space be cut into two simple halves? | The first general statement about three-manifolds. |
| statement | Every closed orientable three-manifold is a connected sum of finitely many prime ones (Kneser), in one way up to order (Milnor) | What are the prime pieces? | May have to be quoted in part. |
| statement | Freudenthal's suspension theorem | When do homotopy groups stop changing? | It makes the stable groups possible. |
| statement | The Steenrod squares: existence and the rules that determine them | What does cohomology know beyond its product? | They show that some maps of spheres are essential after every suspension. |

### Geometry

| Kind | What | For | Why |
|---|---|---|---|
| construction | The reduced basis of Lenstra, Lenstra and Lovász, with its bounds and running time | Can a set without lattice points be thick? | Ticket 1004 (X46, lattices and reduction) was set aside. This and the next two lines stand for it. |
| statement | Minkowski's second theorem on successive minima | Can a set without lattice points be thick? | Part of ticket 1004. |
| statement | Babai's nearest plane algorithm and its error; an integer relation or a small root found by reduction | Can a set without lattice points be thick? | Part of ticket 1004. |
| statement | Darboux's theorem: near every point a symplectic form has the standard form in suitable coordinates | Why has a symplectic space no local shape? | It is the contrast to curvature. |
| statement | The reduction of Marsden and Weinstein for a free and proper action at a regular value of the moment map | What happens to a phase space when a symmetry is divided out? | It explains why each symmetry removes two dimensions. |
| statement | Hodge's theorem: on a closed oriented Riemannian manifold every class of closed forms contains one harmonic form | Why does every class contain exactly one harmonic form? | The method of the nearest point, for cohomology. |
| statement | The Hodge decomposition of the cohomology of a compact Kähler manifold | How do complex coordinates split the holes? | May have to be quoted; Riemann surfaces are the case that the library proves. |
| statement | The cohomology of the line bundles on projective space over a field | What is the cohomology of projective space? | The calculation on which all finiteness theorems rest. |
| statement | Serre's theorem: the cohomology of a coherent sheaf on a projective scheme over a field has finite dimension and vanishes after enough twisting | Why is it always finite? | It gives the Hilbert polynomial its meaning. |
| statement | There is one symmetric bilinear intersection number for divisors on a smooth projective surface that respects linear equivalence and counts the points of transversal curves | How does one count when nothing can be moved? | It makes sense of the self-intersection minus one. |
| statement | A fan of rational cones determines a normal toric variety, complete exactly if the cones fill the space | What does a picture of cones know about a variety? | The dictionary between polytopes and varieties. |
| statement | The Weil conjectures for curves: rationality, functional equation and the bound for the zeros of the zeta function | How can one count points by a trace? | Proved for elliptic curves here; the general case may have to be quoted. |

### Analysis

| Kind | What | For | Why |
|---|---|---|---|
| statement | Taylor's formula of order two for a real function on an open set of a normed space, with an error smaller than the square of the step | What does the second derivative decide? | The library has the formula in one variable and the symmetry of the second derivative, but not this step between them. |
| statement | At a critical point of a twice differentiable function on an open set of n-space, a positive definite second derivative gives a strict local minimum, a negative definite one a strict local maximum, and an indefinite one neither | What does the second derivative decide? | The test by the Hessian matrix is in every first course on several variables. |
| statement | A twice differentiable function on an open convex set of n-space is convex exactly if its second derivative is positive semidefinite at every point | When is a lowest point nearby the lowest of all? | The test in one variable is here; the test in several is used by the pages on descent. |
| statement | A regular linear boundary problem of second order whose homogeneous problem has only the zero solution is solved, for every continuous right-hand side, by integration against one continuous kernel | What does a push at one place do everywhere? | Green's function is here for a loaded string only. |
| statement | The eigenfunctions of a regular Sturm–Liouville problem form an orthogonal basis of the weighted space of square integrable functions, and the eigenvalues are simple and tend to infinity | Which tones does an uneven string have? | It carries the spectral theorem for compact operators to all separated equations. |
| statement | At a regular singular point a linear equation of second order has a solution that is a power times a convergent power series, and the second one may need a logarithm | What do solutions do near a point where the equation breaks down? | Frobenius's method; Bessel's and the hypergeometric equation are its examples. |
| statement | Two continuous functions of at most exponential growth on the half-line with the same Laplace transform are equal | What does a weighted sum over all times remember? | Lerch's theorem lets one calculate with transforms at all. |
| statement | The Laplace transform turns derivative into multiplication, with a term for the start, and convolution into product | What does a weighted sum over all times remember? | The rules that solve linear equations with a source. |
| statement | The solution of a linear equation with constant coefficients that begins at rest is the convolution of the source with the answer to a unit impulse | How does a system answer a sudden push? | It joins the transform to the variation of constants. |
| statement | For an integral of an analytic function along a path that can be moved through a simple saddle, so that the real part of the exponent is greatest only there, the first term of the asymptotic expansion is given by the saddle | Which way leads through the pass? | The method of steepest descent joins the two methods before it. |
| statement | A linear equation of second order with a large parameter and a positive smooth coefficient on a closed interval has two solutions given by the Liouville–Green formula, with a bounded relative error | What does a fast wave do in a medium that changes slowly? | The WKB method away from turning points. |
| statement | For the linear problem with a small positive coefficient before the second derivative and a coefficient of the first derivative that is bounded below by a positive number, the solution is close to the reduced solution outside a thin layer at one end, and the layer has the width of the small coefficient | Where does the solution hurry? | The simplest boundary layer that can be proved in full. |
| statement | Kantorovich's duality: for a continuous cost on compact metric spaces the least cost of a plan is the greatest value of a pair of prices | What do prices prove about the cheapest plan? | The infinite form of the duality of linear programs. |
| statement | On a compact metric space the least cost of transport, with the distance as cost, is a metric for the convergence of laws | How far apart are two heaps? | It gives the space of probability measures a geometry. |
| statement | Brenier's theorem: for the square of the distance and a source with a density, the cheapest plan is the gradient of a convex function | How far apart are two heaps? | The theorem that joins transport to convexity and to the Monge–Ampère equation. |
| statement | The heat equation is the steepest descent of the entropy in the metric of transport with squared distance (Jordan, Kinderlehrer and Otto) | Is the spreading of heat a way downhill? | May have to be quoted. |
| statement | The travelling waves of the Korteweg–de Vries equation that vanish at infinity with their derivatives, and their speed as a function of their height | Why does a lonely wave keep its shape? | A calculation that shows the balance between steepening and spreading. |
| statement | If a self-adjoint family satisfies Lax's equation with a skew-adjoint partner that generates a unitary propagator, its spectrum does not change | What stays constant in a pair of operators that move together? | It explains the infinitely many conserved quantities. |

### Numbers

| Kind | What | For | Why |
|---|---|---|---|
| proof | Chebotarev's density theorem for every Galois extension, by reduction to cyclic and cyclotomic ones | How often does each symmetry occur as a Frobenius element? | nt.frobenius.density states it without proof; the cyclotomic case is proved. |

### Probability

| Kind | What | For | Why |
|---|---|---|---|
| statement | Donsker's theorem: rescaled random walks converge to Brownian motion | Why do all walks have the same limit? | The question of the inquiry is this theorem. |
| statement | The theorem of Gauss and Markov: among the linear unbiased estimators, least squares has the least variance if the errors are uncorrelated with mean zero and equal variance | Why squares? | It says what the method of least squares is best at. |
| statement | For independent normal errors, the fitted values and the residual sum of squares are independent, and the latter divided by the variance has a chi-squared law | How does one measure the noise with the same data? | The theorem behind Student's t and Fisher's F. |
| statement | Under the smaller of two nested normal linear models the quotient of mean squares has an F law | Which terms of the model are needed? | Analysis of variance as the theorem of Pythagoras. |
| statement | In a regular exponential family the derivatives of the logarithm of the normalising sum are the mean and the variance of the statistic, and the equation of maximum likelihood says that the observed mean equals the expected one | What have the common laws in common? | Exponential families unite the binomial, Poisson and normal laws. |
| statement | The logarithm of the likelihood of logistic regression is concave, and it has a maximum exactly if no linear predictor puts all the answers weakly on the right side and one of them strictly | How can a line predict a chance? | It says when the most used model of all has an answer. |
| statement | In a one-period market with finitely many states there is no arbitrage exactly if there is a law with positive weights under which discounted prices are fair | What does it force that nobody wins for nothing? | The separation of convex sets, read as a statement about prices. |
| statement | The price of a European call in the model of Black and Scholes, as the expectation under the fair law and as the solution of a heat equation | Why does the growth of the share not matter? | It needs the change of measure and shows what it is for. |
| statement | A stochastic differential equation with Lipschitz coefficients of at most linear growth has one strong solution, up to events of probability zero | Does the noise fix the path? | The contraction theorem on a space of processes. |
| statement | The formula of Feynman and Kac for the heat equation with a bounded continuous potential | Why is a solution of an equation an average over paths? | It lets chance solve equations and equations find chances. |

### Dynamics

| Kind | What | For | Why |
|---|---|---|---|
| statement | Period doubling in a one-parameter family of interval maps (the bifurcation theorem) | What does period three imply? | The library has the start and the end of the passage. |
| statement | The kneading sequence decides the order of the quadratic family (statement, first cases) | What does period three imply? | Links intervals to symbols. |
| statement | Furstenberg's correspondence principle | What does Furstenberg's idea say about numbers? | The bridge between dense sets of integers and measure-preserving systems. |
| statement | The variational principle: topological entropy is the supremum of the measure entropies | How fast do orbits separate? | Both entropies are held and never compared. |
| statement | The Mandelbrot set is connected (Douady and Hubbard) | What does the map of all the parameters look like? | The family has the dichotomy and the definition; this is the theorem of the picture. |
| statement | Mahler's compactness criterion | What is the space of lattices? | The first theorem on the space of lattices. |
| statement | Dani's correspondence: a number is badly approximable exactly when an orbit is bounded | What is the space of lattices? | The answer to the question; nt-continued-fractions/2 is the other side. |
| statement | Siegel's theorem on linearisation near an irrationally indifferent fixed point, for Diophantine rotation numbers | What survives when a regular motion is disturbed? | No atom on small divisors. This is the simplest complete case. |
| statement | The theorem of Kolmogorov, Arnold and Moser (statement for the standard map, quoted) | What survives when a regular motion is disturbed? | Where the road leads. |

### Computation

| Kind | What | For | Why |
|---|---|---|---|
| statement | Multiplying integers with $n$ digits, with the carries counted, by three products of halves | Is there a faster way to multiply than the one from school? | The theorems count operations on coefficients. The question is about numbers, and the carries need a bound of their own. |
| statement | If a fast algorithm with coins is wrong with a probability of at most $\frac13$ at every input, then the majority of $t$ independent runs is wrong with a probability of at most $e^{-t/18}$. So the error can be made smaller than $2^{-\|x\|}$ for every input $x$ in polynomial time. | How can chance show that a number is not prime? | The definition of BPP takes the number $\frac13$, and the reader has to see that nothing depends on it. The proof is one line from prob.finite.hoeffding (b), with $t$ variables that take the values $0$ and $1$. |
| statement | For every problem in BPP and every length $n$ there is one word of random bits, of polynomial length, that gives the right answer for all inputs of length $n$. So every problem in BPP has circuits of polynomial size (Adleman). | Can the coins be replaced? | One list of coins for all inputs is the first answer to the question of the title. The proof makes the error smaller than $2^{-n}$ by repetition and adds the errors over the $2^n$ inputs. |
| statement | The class BPP lies in the second level of the polynomial hierarchy (Sipser, Gács, Lautemann) | Can the coins be replaced? | It says that coins are not stronger than two alternations of "there is" and "for all". The proof covers all words by few translates of the set of good words, which is possible if and only if the set is large. |
| statement | A two-approximation for vertex cover, a logarithmic one for set cover, and the $0.878$ approximation of Goemans and Williamson for the largest cut | When does a simple rule come close? | The inquiry has no approximation algorithm at all. |
| statement | If the travelling salesman problem without the triangle inequality has a polynomial-time approximation within a constant factor then P = NP | When does a simple rule come close? | The other half. |
| statement | A method that uses only the operations of a group of prime order $p$ needs at least a multiple of $\sqrt p$ operations to find the exponent with a fixed probability (Shoup) | How hard is it to undo a power? | It says why the square root cannot be improved without knowing more about the group, and why the group of an elliptic curve is used. The library has the curve and the method, and the bound that gives trust is missing. |
| statement | Let $N$ be a product of two different odd primes. A machine that gives a square root modulo $N$ for every unit that is a square finds the two primes with a probability of at least $\frac12$ in each trial (Rabin). | Which powers can be undone without any effort? | It would be the first example in the inquiry where breaking a method is proved to be as hard as factoring. The proof chooses a random unit $x$ and asks for a root $y$ of $x^2$. With probability $\frac12$ the root $y$ is neither $x$ nor $-x$, and then $\gcd(x-y,N)$ is one of the primes. |
| definition | An interactive proof and a zero-knowledge proof, with the protocols for graph non-isomorphism and three-colouring | What does an interactive proof add? | No atom on the inquiry. |
| statement | The sum-check protocol | What does an interactive proof add? | The one algebraic idea behind the strong theorems. |
| statement | Shor's algorithm: period finding by the Fourier transform on $\mathbb{Z}/N$ and the reduction from factoring | What does one question instead of many mean? | The finite Fourier transform and continued fractions are held; the algorithm everyone asks for is absent. |
| statement | Solving a linear system by orthogonal triangularisation in floating point gives the exact solution of a nearby system | Where do the digits go? | Backward stability separates the fault of the method from the difficulty of the problem. |
| statement | A splitting iteration converges from every start exactly if the spectral radius of its matrix is below one; the methods of Jacobi and of Gauss and Seidel converge for strictly diagonally dominant matrices | Can one solve a system without changing the matrix? | The stationary methods, of which conjugate gradients are the improvement. |
| statement | The unshifted QR algorithm converges to triangular form for an invertible matrix whose eigenvalues have different absolute values and whose inverse matrix of eigenvectors has nonzero leading minors | How does a machine find all eigenvalues at once? | The method that every program uses, explained as the power method on all subspaces at once. |
| statement | A one-step method that is consistent of order p, with an increment that is Lipschitz in the state, converges with order p on a bounded time interval | Do many small errors stay small? | Euler, Runge and Kutta in one theorem. |
| statement | Dahlquist's equivalence: a linear multistep method converges for all Lipschitz equations and all starting values that converge exactly if it is consistent and satisfies the root condition | Why can a more exact rule give nonsense? | The first place where accuracy and stability part. |
| statement | No explicit Runge–Kutta method is stable in the whole left half-plane | Why must some steps be tiny although nothing happens? | Stiff equations force implicit methods. |
| statement | Lax's equivalence theorem: for a well-posed linear initial value problem and a consistent scheme, stability is the same as convergence | What must be proved besides exactness? | The principle of uniform boundedness at work. |
| statement | An explicit scheme for the transport equation can converge for all smooth initial values only if its domain of dependence contains that of the equation in the limit | How fast must a grid pass on the news? | The condition of Courant, Friedrichs and Lewy. |
| statement | Céa's lemma: the Galerkin solution is, up to the quotient of the two constants of the form, as near to the solution as anything in the chosen subspace | Why is the calculated answer nearly the best one? | It turns an equation into a question of approximation. |
| statement | For piecewise linear functions on triangulations of a convex polygon without thin angles, the energy error for Poisson's equation is at most a constant times the mesh width | How does the error fall when the pieces shrink? | The first error estimate of the finite element method. |

### Mathematics of nature

| Kind | What | For | Why |
|---|---|---|---|
| statement | The Legendre transform carries the Lagrangian equations to Hamilton's | What is phase space? | Both sides are held and the passage is not. |
| statement | The Lorentz group as the isometries of the form $t^2 - x^2 - y^2 - z^2$, its components, and its double cover by $\mathrm{SL}_2(\mathbb{C})$ | What follows if light has the same speed for everyone? | Forms, spinors and Möbius maps are held; the example that joins them is absent. |
| statement | Addition of velocities, time dilation and the reversed triangle inequality | What follows if light has the same speed for everyone? | The physical content. |
| definition | A connection on a vector bundle, its curvature, and Maxwell's equations as $dF = 0$, $d{\star}F = J$ | What does parallel transport measure? | The question of the inquiry. |
