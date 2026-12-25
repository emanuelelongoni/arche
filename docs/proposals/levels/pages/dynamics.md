<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Dynamics

One map, repeated.

## Orbits

Points, circles and intervals.

<a id="fixed"></a>

### What happens near a point that stays put?

1. **What do the eigenvalues promise?** 6 atoms.
   - *Needs, traced:* [How is a linear law of change solved?](linear.md#exponential)
2. **When is a map the same as its linear part?** 5 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](analysis.md#holomorphic)

<a id="circle"></a>

### When is a map of the circle a rotation in disguise?

1. **Where does an irrational rotation send a point?** 4 atoms.
   - *Needs, traced:* [What does a continued fraction give?](numbers.md#continued) · [May one integrate in either order?](analysis.md#limit-integral)
2. **What is a rotation number?** 3 atoms.
   - *Needs, traced:* [Where does an irrational rotation send a point?](#circle)
3. **When is there a change of coordinates?** 3 atoms.
   - *Needs, traced:* [What is a rotation number?](#circle) · [Where does an irrational rotation send a point?](#circle)
4. **What do families of circle maps do?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What is a rotation number?](#circle) · [Why is no value skipped?](analysis.md#continuity) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [How much of such a function decides all of it?](analysis.md#holomorphic)

<a id="interval"></a>

### How does a simple family of maps pass from order to chaos?

1. **What does period three imply?** 4 atoms.
   - *Needs, traced:* [Why is no value skipped?](analysis.md#continuity)
   - *Missing, statement:* Period doubling in a one-parameter family of interval maps (the bifurcation theorem). The library has the start and the end of the passage.
   - *Missing, statement:* The kneading sequence decides the order of the quadratic family (statement, first cases). Links intervals to symbols.

<a id="plane-flow"></a>

### What can happen on a plane?

1. **Where does a bounded solution end up?** 6 atoms.
   - *Needs, traced:* [What can integrals of differential forms detect?](topology.md#cohomology)
2. **When does a system oscillate for ever?** 6 atoms.

## Coming back

Measure and time.

<a id="return"></a>

### Must a system come back to where it started?

1. **Why does almost every point return?** 4 atoms.
   - *Needs, traced:* [What does it look like backwards?](probability.md#chains) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [When does a chain settle?](linear.md#positive-matrices)
2. **When must patterns repeat?** 4 atoms.
   - *Needs, traced:* [How do local facts become finite ones?](topology.md#compact) · [Which averages along an orbit converge?](#ergodic) · [Which patterns survive every colouring?](combinatorics.md#ramsey) · [Why does almost every point return?](#return)
3. **What does Furstenberg's idea say about numbers?** *(bridge)* 3 atoms.
   - *Needs, traced:* [How do local facts become finite ones?](topology.md#compact) · [Which averages along an orbit converge?](#ergodic) · [When must patterns repeat?](#return) · [Why does almost every point return?](#return) · [What does every large graph look like from afar?](combinatorics.md#turan)
   - Joins: [What must a dense set contain?](numbers.md#additive)
   - *Missing, statement:* Furstenberg's correspondence principle. The bridge between dense sets of integers and measure-preserving systems.

<a id="ergodic"></a>

### When does the average over time equal the average over space?

1. **Which averages along an orbit converge?** 6 atoms.
2. **Which digits are typical?** 4 atoms.
   - *Needs, traced:* [How can every number be given a name in whole numbers?](numbers.md#approximations) · [Why does the average of coins converge?](probability.md#averages-settle) · [Which averages along an orbit converge?](#ergodic) · [What is length for a complicated set?](analysis.md#measure)
3. **What is stronger than ergodic?** 2 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral) · [What is length for a complicated set?](analysis.md#measure)

## Disorder

Symbols, entropy, stretching.

<a id="symbols"></a>

### How can a motion be written as a sequence of symbols?

1. **What is a subshift?** 5 atoms.
2. **How complicated must a sequence be?** 5 atoms.
3. **When are two shifts the same?** 2 atoms.
   - *Needs, traced:* [Why is there one dominant direction?](linear.md#positive-matrices)

<a id="entropy-dyn"></a>

### How is disorder measured?

1. **How fast do orbits separate?** 3 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [How do local facts become finite ones?](topology.md#compact) · [How is uncertainty measured?](probability.md#entropy) · [Why is there one dominant direction?](linear.md#positive-matrices)
   - *Missing, statement:* The variational principle: topological entropy is the supremum of the measure entropies. Both entropies are held and never compared.

<a id="hyperbolic-dyn"></a>

### What must happen when a map stretches and folds?

1. **What does a horseshoe contain?** 3 atoms.
   - *Needs, traced:* [When does repeating a step lead to a solution?](analysis.md#contraction) · [When is a map the same as its linear part?](#fixed) · [What does an invertible derivative give?](analysis.md#implicit)
2. **Why does chaos survive small changes?** 5 atoms.

<a id="complex-dyn"></a>

### What does iterating a quadratic polynomial draw?

1. **What is the Julia set?** 4 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin) · [What can a function omit?](analysis.md#conformal) · [When do families of functions have limits?](analysis.md#conformal) · [Where can such a function be largest?](analysis.md#holomorphic) · [How does an integral count zeros?](analysis.md#residues)
2. **What does the critical point decide?** 4 atoms.
   - *Needs, traced:* [What is the Julia set?](#complex-dyn) · [When do families of functions have limits?](analysis.md#conformal) · [When is a map the same as its linear part?](#fixed) · [What does self-similarity give?](#fractals) · [How much of such a function decides all of it?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [Where can such a function be largest?](analysis.md#holomorphic)
3. **Which starting point finds which root?** *(tangent)* 1 atoms.
4. **What does the map of all the parameters look like?** 0 atoms.
   - *Missing, statement:* The Mandelbrot set is connected (Douady and Hubbard). The family has the dichotomy and the definition; this is the theorem of the picture.

<a id="fractals"></a>

### What dimension has a set that repeats itself?

1. **How are boxes counted?** 3 atoms.
2. **What does self-similarity give?** 4 atoms.
   - *Needs, traced:* [What does compactness mean for a distance?](topology.md#compact) · [How are boxes counted?](#fractals) · [What is length for a complicated set?](analysis.md#measure)

<a id="lattices-flow"></a>

### What can a flow on a space of lattices say about numbers?

1. **What is the space of lattices?** 4 atoms.
   - *Needs, traced:* [What do angles determine?](geometry.md#hyperbolic)
   - *Missing, statement:* Mahler's compactness criterion. The first theorem on the space of lattices.
   - *Missing, statement:* Dani's correspondence: a number is badly approximable exactly when an orbit is bounded. The answer to the question; nt-continued-fractions/2 is the other side.

<a id="small-divisors"></a>

### What survives when a regular motion is disturbed?

- *Missing, statement:* Siegel's theorem on linearisation near an irrationally indifferent fixed point, for Diophantine rotation numbers. No atom on small divisors. This is the simplest complete case.
- *Missing, statement:* The theorem of Kolmogorov, Arnold and Moser (statement for the standard map, quoted). Where the road leads.
- No reading can be written yet.
