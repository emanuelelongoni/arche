<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Computation

What a finite procedure can do, and at what cost.

## Machines

From finite memory to all programs.

<a id="finite-memory"></a>

### What can be recognised with a finite memory?

1. **Why is guessing not necessary?** 4 atoms.
   - *Needs, traced:* [When is an automaton the smallest?](#finite-memory)
2. **When is an automaton the smallest?** 3 atoms.
3. **What is out of reach?** 4 atoms.
   - *Needs, traced:* [What does a determinant say where one cannot divide?](linear.md#determinant) · [Why is guessing not necessary?](#finite-memory) · [Which orders have no infinite bad sequence?](logic.md#strength)

<a id="no-procedure"></a>

### Is there a question that no procedure can answer?

1. **What is a universal machine?** 4 atoms.
   - *Needs, traced:* [What does a term compute?](logic.md#proofs-programs)
2. **How does one unsolvable question make others?** 3 atoms.
   - *Needs, traced:* [What does an oracle add?](logic.md#degrees) · [What is a universal machine?](#no-procedure)

## What it costs

Good methods and the proofs that there are no better ones.

<a id="algorithms"></a>

### Why is an algorithm right, and how fast is it?

1. **How does one sort?** 4 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence)
2. **What is the shortest way?** 4 atoms.
   - *Needs, traced:* [Why is the largest flow the smallest cut?](combinatorics.md#network)
3. **How are numbers multiplied quickly?** 5 atoms.
4. **How fast can matrices be multiplied?** *(tangent)* 1 atoms.

<a id="hard"></a>

### What separates easy problems from hard ones?

1. **What does it mean to reduce one problem to another?** 5 atoms.
2. **What do more time and space buy?** 3 atoms.
3. **Why is the question P = NP difficult?** 1 atoms.
   - *Needs, traced:* [What do more time and space buy?](#hard)
4. **What does a program prove?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does a term compute?](logic.md#proofs-programs)

<a id="lower"></a>

### How can one prove that a thing is hard to compute?

1. **What does a conversation cost?** 6 atoms.
2. **Why can few layers not count?** 4 atoms.
   - *Needs, traced:* [How do two counts of one thing prove something?](combinatorics.md#count-first) · [How much must two subspaces share?](linear.md#dimension)
3. **What do almost all functions need?** 2 atoms.
   - *Needs, traced:* [Why can few layers not count?](#lower)

<a id="coins-help"></a>

### Does tossing coins help a machine?

1. **How can one test with chance?** 4 atoms.
   - *Needs, traced:* [For which $n$ are the units modulo $n$ cyclic?](groups.md#cyclic) · [When does a power return to 1?](numbers.md#division) · [When is the power of a sum the sum of the powers?](rings.md#first-rings) · [When do the powers of an element come back?](groups.md#order-of-element) · [Do its values determine a polynomial?](rings.md#polynomial-choices)
2. **What does a function with yes and no look like as waves?** 4 atoms.
   - *Needs, traced:* [How does entropy count?](probability.md#entropy) · [Why may expectations always be added?](probability.md#independence)
3. **Which coordinates matter?** 4 atoms.
   - *Needs, traced:* [What does a function with yes and no look like as waves?](#coins-help) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [What does convexity give for nothing?](analysis.md#inequalities-ana) · [What is $e$?](analysis.md#series)
4. **Can the coins be replaced?** 0 atoms.
   - *Missing, statement:* The class BPP has polynomial circuits (Adleman) and lies in the second level of the polynomial hierarchy (Sipser, Gács, Lautemann). The question of the title.

<a id="nearly-best"></a>

### How near can one come to a best answer that is too hard to find?

1. **When does a simple rule come close?** 4 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence)
   - *Missing, statement:* A two-approximation for vertex cover, a logarithmic one for set cover, and the $0.878$ approximation of Goemans and Williamson for the largest cut. The inquiry has no approximation algorithm at all.
   - *Missing, statement:* If the travelling salesman problem without the triangle inequality has a polynomial-time approximation within a constant factor then P = NP. The other half.

## Secrets and certainty

Number theory at work.

<a id="share-secret"></a>

### How can two strangers share a secret?

1. **Why does decryption give the message back?** 3 atoms.
   - *Needs, traced:* [When is a product of cyclic groups cyclic?](groups.md#direct) · [When does a power return to 1?](numbers.md#division) · [How many solutions does a system of linear equations have?](linear.md#elimination) · [Why may brackets be forgotten?](groups.md#group-laws) · [Do its values determine a polynomial?](rings.md#polynomial-choices)
2. **How is a large prime found and certified?** 6 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [When does a power return to 1?](numbers.md#division) · [When is the power of a sum the sum of the powers?](rings.md#first-rings)
3. **How hard is it to undo a power?** 5 atoms.
   - *Missing, statement:* The group of an elliptic curve in key exchange, and why the generic square-root methods are the best generic ones (Shoup). The library has the methods and the curve; the bound that gives trust is missing.

<a id="convince"></a>

### How can one be convinced without being shown why?

1. **What does an interactive proof add?** 1 atoms.
   - *Needs, traced:* [Do its values determine a polynomial?](rings.md#polynomial-choices) · [What does a binomial coefficient know about primes?](numbers.md#primes-first)
   - *Missing, definition:* An interactive proof and a zero-knowledge proof, with the protocols for graph non-isomorphism and three-colouring. No atom on the inquiry.
   - *Missing, statement:* The sum-check protocol. The one algebraic idea behind the strong theorems.

<a id="quantum-comp"></a>

### What can a quantum computer do sooner?

1. **What does one question instead of many mean?** 2 atoms.
   - *Missing, statement:* Shor's algorithm: period finding by the Fourier transform on $\mathbb{Z}/N$ and the reduction from factoring. The finite Fourier transform and continued fractions are held; the algorithm everyone asks for is absent.

## Calculating with real numbers

A machine keeps finitely many digits and takes finitely many steps. What can still be promised?

<a id="large-systems"></a>

### How does a machine solve a large linear system?

1. **Where do the digits go?** 1 atoms.
   - *Needs, traced:* [Which axes does a map prefer?](linear.md#svd)
   - *Missing, statement:* Solving a linear system by orthogonal triangularisation in floating point gives the exact solution of a nearby system. Backward stability separates the fault of the method from the difficulty of the problem.
2. **Can one solve a system without changing the matrix?** 1 atoms.
   - *Needs, traced:* [Where should one sample a function?](analysis.md#orthogonal-polys)
   - *Missing, statement:* A splitting iteration converges from every start exactly if the spectral radius of its matrix is below one; the methods of Jacobi and of Gauss and Seidel converge for strictly diagonally dominant matrices. The stationary methods, of which conjugate gradients are the improvement.
3. **How does a machine find all eigenvalues at once?** 1 atoms.
   - *Needs, traced:* [What do the powers of a matrix do in the long run?](linear.md#exponential)
   - *Missing, statement:* The unshifted QR algorithm converges to triangular form for an invertible matrix whose eigenvalues have different absolute values and whose inverse matrix of eigenvectors has nonzero leading minors. The method that every program uses, explained as the power method on all subspaces at once.

<a id="small-steps"></a>

### How can a motion be calculated in steps?

1. **Do many small errors stay small?** 1 atoms.
   - *Missing, statement:* A one-step method that is consistent of order p, with an increment that is Lipschitz in the state, converges with order p on a bounded time interval. Euler, Runge and Kutta in one theorem.
2. **Why can a more exact rule give nonsense?** 0 atoms.
   - *Missing, statement:* Dahlquist's equivalence: a linear multistep method converges for all Lipschitz equations and all starting values that converge exactly if it is consistent and satisfies the root condition. The first place where accuracy and stability part.
3. **Why must some steps be tiny although nothing happens?** 0 atoms.
   - *Missing, statement:* No explicit Runge–Kutta method is stable in the whole left half-plane. Stiff equations force implicit methods.

<a id="grid"></a>

### When may a grid replace the space?

1. **What must be proved besides exactness?** 1 atoms.
   - *Missing, statement:* Lax's equivalence theorem: for a well-posed linear initial value problem and a consistent scheme, stability is the same as convergence. The principle of uniform boundedness at work.
2. **How fast must a grid pass on the news?** 1 atoms.
   - *Needs, traced:* [Why are area and slope inverse to each other?](analysis.md#riemann-integral)
   - *Missing, statement:* An explicit scheme for the transport equation can converge for all smooth initial values only if its domain of dependence contains that of the equation in the limit. The condition of Courant, Friedrichs and Lewy.
3. **What if one calculates with waves instead of points?** 2 atoms.

<a id="finite-pieces"></a>

### How good is the best answer made of simple pieces?

1. **Why is the calculated answer nearly the best one?** 1 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [When does repeating a step lead to a solution?](analysis.md#contraction)
   - *Missing, statement:* Céa's lemma: the Galerkin solution is, up to the quotient of the two constants of the form, as near to the solution as anything in the chosen subspace. It turns an equation into a question of approximation.
2. **How does the error fall when the pieces shrink?** 1 atoms.
   - *Needs, traced:* [What is a distribution?](analysis.md#distributions)
   - *Missing, statement:* For piecewise linear functions on triangulations of a convex polygon without thin angles, the energy error for Poisson's equation is at most a constant times the mesh width. The first error estimate of the finite element method.
