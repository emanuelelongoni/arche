<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Topology

A trellis: methods grow upwards, dimensions run across.

## Open sets

What is left of distance.

<a id="opens"></a>

### What is left of distance when only the open sets are kept?

After: [When do two infinite sets have the same size?](logic.md#sizes)

1. **What do maps to two points say?** 6 atoms.
2. **What do countable lists buy?** 6 atoms.
3. **What replaces sequences when sequences are not enough?** 6 atoms.
4. **When are there enough opens to tell points apart?** 15 atoms.

<a id="gluing-spaces"></a>

### What is a glued space, and what are the continuous maps out of it?

Together with: [How is something made by setting things equal?](categories.md#gluing-cats)

1. **What topology does a construction deserve?** 7 atoms.
2. **How do gluing and matching work with spaces?** 8 atoms.

<a id="compact"></a>

### What does compactness let one do?

After: [What is left of distance when only the open sets are kept?](#opens)

1. **How do local facts become finite ones?** 9 atoms.
2. **Why are products of compact spaces compact?** 7 atoms.
3. **What does compactness mean for a distance?** 5 atoms.
4. **What can be added to a space to make it compact?** 9 atoms.
5. **What do sequences do on their way to infinity?** *(tangent)* 9 atoms.

<a id="connected"></a>

### When is a space in one piece, and when can one walk across it?

After: [What is a glued space, and what are the continuous maps out of it?](#gluing-spaces) · [What is left of distance when only the open sets are kept?](#opens) · [When can functions themselves be an object?](categories.md#functions-objects)

1. **What does a map to two colours detect?** 5 atoms.
2. **What lies in one piece without a path?** 7 atoms.
3. **What are the pieces of a space?** 8 atoms.
4. **What are the images of an interval?** *(tangent)* 8 atoms.

<a id="functions-enough"></a>

### When are there enough continuous functions to tell points apart?

After: [What is left of distance when only the open sets are kept?](#opens) · [What does compactness let one do?](#compact)

1. **How is a function made from open sets only?** 7 atoms.
2. **When does a function extend?** 3 atoms.
3. **How are local functions added up?** 7 atoms.
4. **When does a topology come from a distance?** 4 atoms.

<a id="function-spaces"></a>

### When do the maps between two spaces form a space?

After: [When can functions themselves be an object?](categories.md#functions-objects) · [What is a glued space, and what are the continuous maps out of it?](#gluing-spaces)

1. **What does it mean for a family of maps to vary continuously?** 8 atoms.
2. **When must a sequence of functions have a convergent subsequence?** 4 atoms.

<a id="baire"></a>

### What does completeness force to exist?

After: [What does it mean that the line has no gaps?](analysis.md#line-gaps) · [What is left of distance when only the open sets are kept?](#opens)

1. **Why can small sets not fill a complete space?** 8 atoms.
2. **What exists because most things are like it?** 3 atoms.

<a id="recognise"></a>

### How is a familiar space recognised among strangers?

After: [What does compactness let one do?](#compact) · [When is a space in one piece, and when can one walk across it?](#connected) · [When are there enough continuous functions to tell points apart?](#functions-enough)

1. **What is the Cantor space?** 5 atoms.
2. **What are the interval, the line and the rationals?** 4 atoms.
3. **How strange can a continuum be?** *(tangent)* 5 atoms.

<a id="dimension-top"></a>

### What is the dimension of a space?

After: [What does compactness let one do?](#compact) · [When are there enough continuous functions to tell points apart?](#functions-enough) · [How can algebra count holes?](#homology) · [What is left of distance when only the open sets are kept?](#opens)

1. **Why is a cube not a square?** 4 atoms.
2. **Do all definitions agree?** 5 atoms.
3. **How does dimension add?** 4 atoms.
4. **Where does a space of dimension $n$ fit?** 2 atoms.

## Loops and coverings

One-dimensional probes.

<a id="loops-first"></a>

### What does a loop remember after it is deformed?

After: [What does compactness let one do?](#compact)

1. **Why do loops form a group?** 5 atoms.
2. **How does one measure the angle along a path?** 5 atoms.
3. **What can a turning number prove?** 7 atoms.

<a id="van-kampen"></a>

### How do the loops of the pieces determine the loops of the whole?

After: [What is a glued space, and what are the continuous maps out of it?](#gluing-spaces) · [What does a homomorphism forget, and what does it keep?](groups.md#homs) · [What does a loop remember after it is deformed?](#loops-first)

1. **What is the group of a union?** 6 atoms.
2. **What if the overlap is in two pieces?** 4 atoms.

<a id="coverings"></a>

### Which spaces lie evenly over a given one?

After: [Which closed surfaces are there?](#surfaces) · [What does a loop remember after it is deformed?](#loops-first)

1. **What can be lifted?** 5 atoms.
2. **How do coverings match subgroups?** 8 atoms.
3. **Where do coverings come from?** 4 atoms.
4. **What do coverings, field extensions and actions have in common?** *(bridge)* 6 atoms.
   - Joins: [How do the fields in between match the subgroups?](fields.md#galois) · [What does a group look like through its action on the cosets of a subgroup?](groups.md#coset-actions) · [What does an infinite extension know that its finite parts do not?](fields.md#infinite-galois)
   - *Missing, statement:* The category of coverings of a connected, locally simply connected space is equivalent to the category of sets with an action of its fundamental group. The bridge's exact content, stated as an equivalence of categories.
5. **What do coverings do for curved spaces and for complex curves?** *(bridge)* 6 atoms.
   - Joins: [What does a bound on curvature forbid?](geometry.md#riemannian) · [How many functions have only the poles one allows?](geometry.md#riemann-surfaces)

<a id="interchange"></a>

### Why do higher loops commute?

After: [When do the maps between two spaces form a space?](#function-spaces) · [What is a glued space, and what are the continuous maps out of it?](#gluing-spaces) · [What does a homomorphism forget, and what does it keep?](groups.md#homs)

1. **What happens when two compositions share a unit?** 6 atoms.
2. **What are the higher groups of loops?** 3 atoms.

## Counting holes

Algebra from pieces.

<a id="homology"></a>

### How can algebra count holes?

After: [In how many ways can two modules be stuck together?](algebra.md#extensions-modules)

1. **Why has a boundary no boundary?** 6 atoms.
2. **How are holes computed from two halves?** 4 atoms.
3. **What follows from the bare fact that a sphere cannot be shrunk to a point?** 4 atoms.
   - *Missing, statement:* Homology is a homotopy invariant (chain homotopy from the prism), and simplicial and singular homology agree. The library works with simplicial complexes and quotes invariance; every later use depends on it.
   - *Missing, statement:* Singular homology of a pair, excision, and the long exact sequence. The standard tools are held only in simplicial form.

<a id="euler"></a>

### What does an alternating sum know about a space?

After: [What does the shape of a permutation decide?](groups.md#cycles) · [How can algebra count holes?](#homology)

1. **Why does the count not depend on the cutting?** 4 atoms.
2. **When must a map have a fixed point?** 4 atoms.
3. **Why does a trace count fixed points?** *(bridge)* 6 atoms.
   - Joins: [How does one count things that a group confuses?](groups.md#orbit-counting) · [What do the eigenvalues of a graph know?](combinatorics.md#spectra) · [What must happen when a map stretches and folds?](dynamics.md#hyperbolic-dyn) · [Why does the trace remember the whole representation?](groups.md#characters) · [What do remainders know about an equation?](numbers.md#remainders)

<a id="cohomology"></a>

### What is gained by measuring cycles instead of counting them?

After: [How can algebra count holes?](#homology) · [What does a loop remember after it is deformed?](#loops-first)

1. **What can be multiplied?** 4 atoms.
2. **Why does a closed manifold look the same from both ends of its dimensions?** 2 atoms.
   - *Missing, statement:* Poincaré duality for closed triangulated manifolds of every dimension. The library proves it for surfaces only.
3. **What can integrals of differential forms detect?** *(bridge)* 4 atoms.
   - *Missing, statement:* De Rham's theorem. The joint between forms and cohomology; both sides are held.

<a id="sheaves"></a>

### What stops local choices from agreeing everywhere?

1. **What is a sheaf?** 3 atoms.
2. **Where is surjectivity lost?** 3 atoms.
3. **When is there nothing to obstruct?** 2 atoms.

<a id="degree"></a>

### How often must two things meet?

After: [What is a smooth space?](#manifolds) · [When can an equation be solved for some of its variables?](analysis.md#implicit) · [What can be measured, and what cannot?](analysis.md#measure) · [What do the critical points of a function say about its domain?](#morse)

1. **How often does a map cover a sphere?** 6 atoms.
2. **What do zeros of a vector field add up to?** 4 atoms.
3. **When are two curves linked?** 4 atoms.
4. **What do combinatorial coverings of a sphere prove?** *(bridge)* 8 atoms.
   - Joins: [How many colours does a graph need?](combinatorics.md#colouring)

<a id="fixed-hex"></a>

### Why can a game not end in a draw?

After: [How can algebra count holes?](#homology) · [What does a loop remember after it is deformed?](#loops-first)

1. **What has Hex to do with fixed points?** 5 atoms.
2. **What does a closed curve do to the plane?** 6 atoms.
3. **What can be shared without envy?** *(tangent)* 3 atoms.

## Shapes

Surfaces, manifolds, knots and bundles.

<a id="surfaces"></a>

### Which closed surfaces are there?

After: [What does an alternating sum know about a space?](#euler)

1. **How is a surface cut open and sewn up?** 3 atoms.
2. **How does one tell two surfaces apart?** 4 atoms.

<a id="morse"></a>

### What do the critical points of a function say about its domain?

After: [In how many ways can two modules be stuck together?](algebra.md#extensions-modules) · [What does an alternating sum know about a space?](#euler) · [How can algebra count holes?](#homology) · [When can an equation be solved for some of its variables?](analysis.md#implicit) · [What can be measured, and what cannot?](analysis.md#measure)

1. **What does a pass look like?** 4 atoms.
2. **How many critical points must there be?** 4 atoms.
   - *Missing, statement:* A manifold is built by attaching one cell for each critical point. The library has the discrete theorem and the inequalities; the smooth theorem is the picture.

<a id="manifolds"></a>

### What is a smooth space?

After: [When does repeating a step lead to a solution?](analysis.md#contraction) · [When are there enough continuous functions to tell points apart?](#functions-enough)

1. **What are the charts for?** 5 atoms.
2. **How does a vector field move points?** 4 atoms.
3. **What is true of almost every value?** 5 atoms.
   - *Missing, statement:* The tangent bundle and cotangent bundle as manifolds, and the exterior derivative on a manifold. ana-forms works on cubes in space; geometry and mechanics need the global form.
   - *Missing, statement:* Stokes's theorem on a compact oriented manifold with boundary. Same reason.

<a id="bundles"></a>

### How twisted can a family of vector spaces be?

After: [When is a projective module free, and what does $K_0$ see of the difference?](rings.md#k0)

1. **What does a clutching map glue?** 4 atoms.
2. **Where do all bundles come from?** 5 atoms.
   - *Missing, construction:* Stiefel–Whitney classes and the first Chern class, constructed (from the projective bundle or from the clutching map), with their axioms proved. top.bundles.stiefel-whitney quotes the axioms and uses them once.
   - *Missing, statement:* Bott periodicity for complex $K$-theory (statement, and the computation for spheres). Joins bundles, Clifford algebras and Fredholm operators, all held.

<a id="fibrations"></a>

### How does a map come apart into a base and a fibre?

After: [How often must two things meet?](#degree) · [Which groups can be the symmetries of a pattern or a solid?](groups.md#rotations)

1. **What does the Hopf map show?** 4 atoms.
2. **What does the long sequence compute?** 5 atoms.
3. **What do maps between spheres count?** 2 atoms.
   - *Missing, statement:* Whitehead's theorem: a map of CW complexes inducing isomorphisms on homotopy groups is a homotopy equivalence. The atlas's "when are two spaces the same up to deformation?".
   - *Missing, definition:* A CW complex, with cellular homology. Used silently by half of this treatise.
   - *Missing, statement:* Hurewicz's theorem. Joins loops to holes.

<a id="knots"></a>

### How does one prove that a knot cannot be undone?

After: [What does a list of relations know about its group?](groups.md#presentations) · [What does a homomorphism forget, and what does it keep?](groups.md#homs)

1. **What does colouring a diagram prove?** 3 atoms.
2. **What does a polynomial attached to a knot detect?** 4 atoms.
3. **How many crossings must be changed?** *(tangent)* 2 atoms.
   - *Missing, definition:* The Alexander polynomial, from colourings or from the infinite cyclic covering. What does the space around a knot know?
   - *Missing, statement:* Seifert surfaces exist, and genus is additive. Gives unique factorisation of knots.
4. **Why have the two presentations of the trefoil the same group?** *(bridge)* 3 atoms.
