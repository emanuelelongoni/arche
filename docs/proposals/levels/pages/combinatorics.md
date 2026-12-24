<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Combinatorics

A loom: the threads are ways of counting, and the pattern is graphs, orders and chance.

## Counting

Without making a list.

<a id="count-first"></a>

### What can be counted without making a list?

1. **How do two counts of one thing prove something?** 7 atoms.
2. **What do words that never go below zero count?** 6 atoms.
3. **What does inclusion and exclusion undo?** 5 atoms.
4. **What do Fibonacci's numbers count?** *(tangent)* 3 atoms.

<a id="generating"></a>

### What does a whole sequence know as one function?

1. **What is a recursion as a function?** 5 atoms.
2. **How is a series inverted?** 3 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first)
3. **What is a species?** 6 atoms.

<a id="partitions"></a>

### How do partitions count?

1. **What does a diagram show?** 5 atoms.
2. **What does a $q$ add to a binomial coefficient?** 4 atoms.
   - *Needs, traced:* [How many invertible matrices are there?](groups.md#gl)

<a id="tableaux"></a>

### Why do pairs of standard tableaux count permutations?

1. **How does a permutation become two tableaux?** 4 atoms.
2. **How many tableaux are there?** 3 atoms.
3. **What is a Schur polynomial?** 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](groups.md#characters) · [How is a determinant computed cleverly?](linear.md#determinant) · [Where do the irreducible ones live?](groups.md#symmetric-reps) · [How many tableaux are there?](#tableaux)

<a id="tilings"></a>

### How many ways are there to tile a region?

1. **When is there none?** 4 atoms.
2. **How does a determinant count tilings?** 7 atoms.
   - *Needs, traced:* [How many tableaux are there?](#tableaux)
3. **How are two tilings joined?** 3 atoms.
   - *Needs, traced:* [How is one basis exchanged for another?](linear.md#dimension)

<a id="closed-forms"></a>

### When has a sum a closed form?

1. **How does a machine prove an identity?** 3 atoms.
   - *Needs, traced:* [How many solutions does a system of linear equations have?](linear.md#elimination) · [Which tests decide?](analysis.md#series)
2. **Which are the classical sums?** 7 atoms.
   - *Needs, traced:* [How do two counts of one thing prove something?](#count-first)

## Orders and inversion

What is comparable, and what is not.

<a id="orders-first"></a>

### How can a sum over an order be undone?

1. **What is the Möbius function of an order?** 3 atoms.
   - *Needs, traced:* [Why does the count not depend on the cutting?](topology.md#euler)
2. **How wide is an order?** 4 atoms.
   - *Needs, traced:* [Why must six people contain three?](#ramsey)

<a id="matching-c"></a>

### When can everyone be matched?

1. **What prevents a matching?** 6 atoms.
2. **What if there are no two sides?** 7 atoms.
3. **How is a matching found by algebra?** 2 atoms.
   - *Needs, traced:* [When does a polynomial have a nonzero value?](#algebra-counts)
4. **When is nobody tempted to leave?** 3 atoms.
   - *Needs, traced:* [What is the best value of a linear function?](linear.md#inequalities) · [When does a chain settle?](linear.md#positive-matrices)

<a id="network"></a>

### How much can flow through a network?

1. **Why is the largest flow the smallest cut?** 5 atoms.
2. **How many smallest cuts are there?** 3 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first)
3. **When is a flow cheapest?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does equal dimension buy?](linear.md#dimension) · [Why does the count not depend on the cutting?](topology.md#euler) · [What certifies that there is none?](linear.md#inequalities)

<a id="matroids"></a>

### What do cycles in a graph share with dependent vectors?

1. **What is independence without vectors?** 5 atoms.
2. **When does greed succeed?** 2 atoms.
3. **What do two notions of independence share?** 7 atoms.
   - *Needs, traced:* [What is independence without vectors?](#matroids)

## Graphs

Points and lines, coloured, cut and drawn.

<a id="graphs-first"></a>

### What does one know of a graph from its degrees?

1. **What makes a graph a tree?** 4 atoms.
2. **Can one walk along every edge, or through every point?** 3 atoms.
   - *Needs, traced:* [What is a minor?](#minors)
3. **How many friends must one have?** 3 atoms.
   - *Needs, traced:* [Why has a symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)

<a id="colouring"></a>

### How many colours does a graph need?

1. **What do greedy colours cost?** 6 atoms.
2. **Can a graph need many colours without a reason one can see?** 4 atoms.
   - *Needs, traced:* [What do greedy colours cost?](#colouring) · [What do combinatorial coverings of a sphere prove?](topology.md#degree) · [Why may expectations always be added?](probability.md#independence)
3. **What does the chromatic polynomial count?** 4 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first)

<a id="minors"></a>

### What does it mean that one graph is inside another?

1. **What is a minor?** 3 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first) · [Which are the only obstacles?](#planar)
2. **How much is a graph like a tree?** 5 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first)
   - *Missing, statement:* The theorem of Robertson and Seymour (quoted) with the case of trees by Kruskal. logic-termination/3 proves the case of trees; the two trees of the library do not know each other.

<a id="planar"></a>

### When can a graph be drawn without crossings?

1. **What does Euler's formula forbid?** 4 atoms.
   - *Needs, traced:* [What is the sign?](groups.md#cycles) · [What does a closed curve do to the plane?](topology.md#fixed-hex)
2. **Which are the only obstacles?** 6 atoms.
   - *Needs, traced:* [What does Euler's formula forbid?](#planar)

<a id="spectra"></a>

### What do the eigenvalues of a graph know?

1. **What do powers of the matrix count?** 5 atoms.
   - *Needs, traced:* [How does an extremal principle find an eigenvalue?](linear.md#perturb)
2. **How well is a graph connected?** 3 atoms.
   - *Needs, traced:* [How does an extremal principle find an eigenvalue?](linear.md#perturb) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
3. **What does electricity know about spanning trees?** 4 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first) · [How well is a graph connected?](#spectra)
   - *Missing, example:* An explicit family of expanders (Margulis or a zig-zag product) with a bound for the gap. Expanders are used and none is shown.

## How much disorder is possible?

Large structures contain small orderly ones.

<a id="ramsey"></a>

### How much disorder is possible?

1. **Why must six people contain three?** 6 atoms.
2. **What happens in infinite sets?** 3 atoms.
   - *Needs, traced:* [Why must six people contain three?](#ramsey)
3. **Which patterns survive every colouring?** 4 atoms.
   - *Needs, traced:* [Why must six people contain three?](#ramsey)
4. **How many points force a convex polygon?** 5 atoms.

<a id="turan"></a>

### How many edges can a graph have before a given piece must appear?

1. **When does a triangle appear?** 5 atoms.
2. **What about other pieces?** 3 atoms.
3. **What does every large graph look like from afar?** 3 atoms.

<a id="chance-exists"></a>

### How can chance prove that a thing exists?

1. **What does an average guarantee?** 7 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence)
2. **What if bad events hardly depend on each other?** 3 atoms.
3. **What else can chance be made to do?** 4 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence) · [How is the critical point found?](probability.md#thresholds)

<a id="algebra-counts"></a>

### When does algebra bound a combinatorial quantity?

1. **Why do clubs need members?** 6 atoms.
2. **When does a polynomial have a nonzero value?** 5 atoms.
3. **Which families of sets avoid a pattern?** *(tangent)* 4 atoms.

## Perfectly even arrangements

Designs, codes, squares.

<a id="designs"></a>

### Which arrangements are perfectly even?

1. **When may a design exist?** 5 atoms.
2. **What are orthogonal squares?** 3 atoms.
   - *Needs, traced:* [What prevents a matching?](#matching-c) · [What is a point at infinity?](geometry.md#projective)
3. **What do matrices of signs give?** 2 atoms.
4. **Which designs are the exceptions?** *(tangent)* 3 atoms.
   - *Needs, traced:* [When may a design exist?](#designs)

<a id="games"></a>

### Who wins?

1. **When has a game a winner before it begins?** 3 atoms.
2. **Why is every impartial game a heap?** 3 atoms.
   - *Needs, traced:* [Do they come near every place?](numbers.md#spread)
3. **What does an invariant forbid?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What is the sign?](groups.md#cycles)

<a id="together-c"></a>

### How do many people decide?

1. **Can votes be added up fairly?** 4 atoms.
2. **What is a stable bargain?** 6 atoms.
3. **What makes honesty pay?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence) · [May one integrate in either order?](analysis.md#limit-integral)
