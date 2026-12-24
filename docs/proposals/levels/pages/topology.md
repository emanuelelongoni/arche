<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Topology

A trellis: methods grow upwards, dimensions run across.

## Open sets

What is left of distance.

<a id="opens"></a>

### What is left of distance when only the open sets are kept?

Which sequences converge to which points and which maps are continuous, but not what is bounded, complete or Cauchy. In exchange there are spaces that no distance describes. An open set is the same as a continuous map to one space with two points, so a topology is known by maps. In a space with a distance sequences see everything. In general nets and filters take their place, and how well the open sets tell points apart becomes a question of its own.

*What belongs here.* A reading belongs if it asks what a topology alone knows about points, sequences and maps. New spaces made from old ones, and compactness for its own sake, belong elsewhere.

1. **What is left of distance when only the open sets are kept?** **Exists:** `dev.top.limits.continuity.open-sets-only`. 3 atoms.
   - *Answer:* Exactly what can be said by "contains some ball around the point": which sequences converge to which points, and which maps are continuous. Boundedness, completeness and the word Cauchy are lost. What remains of a space is the collection of its continuous maps to the space with two points of which one is open.
   - *Opening:* Crow, taxi and king give the distance from $(0,0)$ to $(3,4)$ as 5, 7 and 4. They never agree on lengths, and always agree on whether a moving point comes to rest at a given place.
   - *Afterwards the reader can* decide whether a set is open in a given space
   - *Afterwards the reader can* prove that continuity by $\varepsilon$ and $\delta$ is the same as open sets having open inverse images
   - *Afterwards the reader can* find two distances with the same open sets that disagree about a property, and conclude that open sets do not know it
   - *Afterwards the reader can* list the open sets, the limits and the continuous maps of a finite space
   - *Leads to* [When are there enough opens to tell points apart?](#opens): A sequence with two limits. Which spaces forbid it?
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): A theorem whose hypotheses open sets cannot see and whose conclusion they can.
   - *Leads to* [What does a product know of its factors?](categories.md#uniqueness): Again a thing is known by maps, this time by the maps into it.
2. **What do maps to two points say?** *(tangent)* 6 atoms.
   - *Answer:* Everything the topology says. The continuous maps to the space with the open sets $\varnothing$, $\{1\}$ and the whole are the open sets, each once. If $\{0\}$ is declared open instead of $\{1\}$, the points sent to 1 form a closed set, and still nothing is lost. A continuously varying family of open sets can be read one point at a time.
   - *Opening:* Someone has lost the list of open sets of a space, but still has the list of its continuous maps to two points. Can the first list be restored?
   - *Afterwards the reader can* restore a topology from its continuous maps to two points
   - *Afterwards the reader can* tell what changes when the other point is the open one
   - *Afterwards the reader can* find a map to two points that detects a given failure of continuity
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): The space with two points, and the bijection.
3. **What do countable lists buy?** 6 atoms.
   - *Answer:* That sequences and countable choices are enough. In a space with a distance each point has a countable list of balls that suffices around it. For the whole space one countable list of open sets suffices exactly when some countable set of points comes near every point. Without a distance the two are no longer equivalent.
   - *Opening:* The open sets of the real line are more than anyone could list. But every one of them is a union of intervals with rational ends, and those can be listed.
   - *Afterwards the reader can* build a countable base from a countable dense set in a metric space, and the other way round
   - *Afterwards the reader can* say which half of this needs no distance
   - *Afterwards the reader can* give a space with countable local lists and no countable list for the whole
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): Open sets, and balls as a source of them.
4. **What replaces sequences when sequences are not enough?** 6 atoms.
   - *Answer:* Families indexed by a set in which any two stages have a common later one. Such a net remembers which sets it finally stays in, and these form a proper filter. Every proper filter arises in this way, and the net and the filter converge to the same points.
   - *Opening:* Partial sums of a sum over an uncountable set have no first, second, third. But any two finite parts lie in a common larger one, and that is enough to say "from some stage on".
   - *Afterwards the reader can* check that a set of stages is directed, and say what fails without a common later stage
   - *Afterwards the reader can* pass from a net to its filter and back
   - *Afterwards the reader can* show that a sequence has subnets that are not subsequences
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): Convergence said with open sets only.
   - *Needs* [What do countable lists buy?](#opens): When sequences do suffice, so that one knows what is being repaired.
5. **When are there enough opens to tell points apart?** 9 atoms.
   - *Answer:* There is a ladder of answers. An open set may contain one of two points and not the other, or one may choose which, or the two may lie in disjoint open sets. The last rules out a sequence with two limits, and makes compact sets closed. Points and closed sets, and two closed sets, can be asked about in the same way, and compactness lifts a space up the ladder.
   - *Opening:* In one space with two points the sequence $1, 1, 1, \dots$ converges to both. In the natural numbers, with the sets that leave out finitely many as open sets, a sequence of different numbers converges to every number.
   - *Afterwards the reader can* place a space on the ladder, and refute the next rung for it
   - *Afterwards the reader can* separate a point from a compact set by choosing finitely many of many open sets
   - *Afterwards the reader can* prove that compact Hausdorff spaces separate closed sets
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): Spaces that no distance describes.
   - *Helped by* [What replaces sequences when sequences are not enough?](#opens): Uniqueness of limits, said in full generality.

<a id="gluing-spaces"></a>

### What is a glued space, and what are the continuous maps out of it?

1. **What topology does a construction deserve?** 7 atoms.
2. **How do gluing and matching work with spaces?** 8 atoms.
   - *Needs, traced:* [What topology does a construction deserve?](#gluing-spaces)

<a id="compact"></a>

### What does compactness let one do?

1. **How do local facts become finite ones?** 9 atoms.
2. **Why are products of compact spaces compact?** 7 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
3. **What does compactness mean for a distance?** 5 atoms.
   - *Needs, traced:* [How do local facts become finite ones?](#compact)
4. **What can be added to a space to make it compact?** 9 atoms.
5. **What do sequences do on their way to infinity?** *(tangent)* 9 atoms.

<a id="connected"></a>

### When is a space in one piece, and when can one walk across it?

1. **What does a map to two colours detect?** 5 atoms.
   - *Needs, traced:* [Which spaces have function spaces?](categories.md#functions-objects) · [What topology does a construction deserve?](#gluing-spaces)
2. **What lies in one piece without a path?** 7 atoms.
   - *Needs, traced:* [What are the images of an interval?](#connected) · [What topology does a construction deserve?](#gluing-spaces) · [When are there enough opens to tell points apart?](#opens)
3. **What are the pieces of a space?** 8 atoms.
4. **What are the images of an interval?** *(tangent)* 8 atoms.
   - *Needs, traced:* [What does a map to two colours detect?](#connected) · [What topology does a construction deserve?](#gluing-spaces) · [In how many ways can one say it?](analysis.md#line-gaps)

<a id="functions-enough"></a>

### When are there enough continuous functions to tell points apart?

1. **How is a function made from open sets only?** 7 atoms.
2. **When does a function extend?** 3 atoms.
   - *Needs, traced:* [Why are products of compact spaces compact?](#compact) · [How is a function made from open sets only?](#functions-enough) · [When are there enough opens to tell points apart?](#opens)
3. **How are local functions added up?** 7 atoms.
4. **When does a topology come from a distance?** 4 atoms.
   - *Needs, traced:* [How is a function made from open sets only?](#functions-enough) · [How are local functions added up?](#functions-enough) · [What do countable lists buy?](#opens)

<a id="function-spaces"></a>

### When do the maps between two spaces form a space?

1. **What does it mean for a family of maps to vary continuously?** 8 atoms.
   - *Needs, traced:* [Which spaces have function spaces?](categories.md#functions-objects) · [What topology does a construction deserve?](#gluing-spaces)
2. **When must a sequence of functions have a convergent subsequence?** 4 atoms.
   - *Needs, traced:* [Can polynomials imitate every function?](analysis.md#function-limits) · [In how many ways can one say it?](analysis.md#line-gaps)

<a id="baire"></a>

### What does completeness force to exist?

1. **Why can small sets not fill a complete space?** 8 atoms.
2. **What exists because most things are like it?** 3 atoms.
   - *Needs, traced:* [Can polynomials imitate every function?](analysis.md#function-limits) · [When must a sequence of functions have a convergent subsequence?](#function-spaces) · [In how many ways can one say it?](analysis.md#line-gaps) · [Which tests decide?](analysis.md#series)

<a id="recognise"></a>

### How is a familiar space recognised among strangers?

1. **What is the Cantor space?** 5 atoms.
   - *Needs, traced:* [What does compactness mean for a distance?](#compact)
2. **What are the interval, the line and the rationals?** 4 atoms.
   - *Needs, traced:* [How does one go back and forth?](logic.md#categorical) · [What is the Cantor space?](#recognise) · [How are two injections turned into a bijection?](logic.md#sizes)
3. **How strange can a continuum be?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What are the pieces of a space?](#connected)

<a id="dimension-top"></a>

### What is the dimension of a space?

1. **Why is a cube not a square?** 4 atoms.
   - *Needs, traced:* [What does compactness mean for a distance?](#compact) · [Do all definitions agree?](#dimension-top) · [What follows from the bare fact that a sphere cannot be shrunk to a point?](#homology)
2. **Do all definitions agree?** 5 atoms.
   - *Needs, traced:* [How is a function made from open sets only?](#functions-enough) · [What do countable lists buy?](#opens)
3. **How does dimension add?** 4 atoms.
   - *Needs, traced:* [How do local facts become finite ones?](#compact) · [Do all definitions agree?](#dimension-top) · [Why is a cube not a square?](#dimension-top) · [What do countable lists buy?](#opens)
4. **Where does a space of dimension $n$ fit?** 2 atoms.
   - *Needs, traced:* [Why can small sets not fill a complete space?](#baire) · [What does compactness mean for a distance?](#compact) · [How are local functions added up?](#functions-enough) · [What is true of almost every value?](#manifolds)

## Loops and coverings

One-dimensional probes.

<a id="loops-first"></a>

### What does a loop remember after it is deformed?

1. **Why do loops form a group?** 5 atoms.
2. **How does one measure the angle along a path?** 5 atoms.
   - *Needs, traced:* [How do local facts become finite ones?](#compact)
3. **What can a turning number prove?** 7 atoms.
   - *Needs, traced:* [How does one measure the angle along a path?](#loops-first)

<a id="van-kampen"></a>

### How do the loops of the pieces determine the loops of the whole?

1. **What is the group of a union?** 6 atoms.
   - *Needs, traced:* [What topology does a construction deserve?](#gluing-spaces) · [What does an isomorphism keep?](groups.md#homs) · [How does one measure the angle along a path?](#loops-first)
2. **What if the overlap is in two pieces?** 4 atoms.
   - *Needs, traced:* [What topology does a construction deserve?](#gluing-spaces) · [What does an isomorphism keep?](groups.md#homs) · [How does one measure the angle along a path?](#loops-first) · [What is the group of a union?](#van-kampen)

<a id="coverings"></a>

### Which spaces lie evenly over a given one?

1. **What can be lifted?** 5 atoms.
2. **How do coverings match subgroups?** 8 atoms.
   - *Needs, traced:* [What can be lifted?](#coverings) · [How does one measure the angle along a path?](#loops-first)
3. **Where do coverings come from?** 4 atoms.
   - *Needs, traced:* [How do coverings match subgroups?](#coverings) · [What can be lifted?](#coverings) · [How is a surface cut open and sewn up?](#surfaces)
4. **What do coverings, field extensions and actions have in common?** *(bridge)* 6 atoms.
   - *Needs, traced:* [When do two subgroups give the same action?](groups.md#coset-actions) · [Is every transitive action an action on cosets?](groups.md#coset-actions) · [How do coverings match subgroups?](#coverings) · [What can be lifted?](#coverings)
   - Joins: [How do the fields in between match the subgroups?](fields.md#galois) · [What does a group look like through its action on the cosets of a subgroup?](groups.md#coset-actions) · [What does an infinite extension know that its finite parts do not?](fields.md#infinite-galois)
   - *Missing, statement:* The category of coverings of a connected, locally simply connected space is equivalent to the category of sets with an action of its fundamental group. The bridge's exact content, stated as an equivalence of categories.
5. **What do coverings do for curved spaces and for complex curves?** *(bridge)* 6 atoms.
   - *Needs, traced:* [How do coverings match subgroups?](#coverings) · [What can be lifted?](#coverings) · [When can every two points be joined?](geometry.md#riemannian)
   - Joins: [What does a bound on curvature forbid?](geometry.md#riemannian) · [How many functions have only the poles one allows?](geometry.md#riemann-surfaces)

<a id="interchange"></a>

### Why do higher loops commute?

1. **What happens when two compositions share a unit?** 6 atoms.
2. **What are the higher groups of loops?** 3 atoms.
   - *Needs, traced:* [What does an isomorphism keep?](groups.md#homs) · [What happens when two compositions share a unit?](#interchange)

## Counting holes

Algebra from pieces.

<a id="homology"></a>

### How can algebra count holes?

1. **Why has a boundary no boundary?** 6 atoms.
2. **How are holes computed from two halves?** 4 atoms.
   - *Needs, traced:* [What do Tor and Ext continue?](algebra.md#extensions-modules) · [Why has a boundary no boundary?](#homology)
3. **What follows from the bare fact that a sphere cannot be shrunk to a point?** 4 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [How often does a map cover a sphere?](#degree)
4. **Why does the count not depend on the triangles?** 0 atoms.
   - *Missing, statement:* Homology is a homotopy invariant (chain homotopy from the prism), and simplicial and singular homology agree. The library works with simplicial complexes and quotes invariance; every later use depends on it.
   - *Missing, statement:* Singular homology of a pair, excision, and the long exact sequence. The standard tools are held only in simplicial form.

<a id="euler"></a>

### What does an alternating sum know about a space?

1. **Why does the count not depend on the cutting?** 4 atoms.
   - *Needs, traced:* [What does inclusion and exclusion undo?](combinatorics.md#count-first) · [What is the sign?](groups.md#cycles) · [What is a face?](geometry.md#polytopes)
2. **When must a map have a fixed point?** 4 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [Why does the count not depend on the cutting?](#euler) · [What do few points decide?](geometry.md#helly) · [What follows from the bare fact that a sphere cannot be shrunk to a point?](#homology)
3. **Why does a trace count fixed points?** *(bridge)* 6 atoms.
   - Joins: [How does one count things that a group confuses?](groups.md#orbit-counting) · [What do the eigenvalues of a graph know?](combinatorics.md#spectra) · [What must happen when a map stretches and folds?](dynamics.md#hyperbolic-dyn) · [Why does the trace remember the whole representation?](groups.md#characters) · [What do remainders know about an equation?](numbers.md#remainders)

<a id="cohomology"></a>

### What is gained by measuring cycles instead of counting them?

1. **What can be multiplied?** 4 atoms.
   - *Needs, traced:* [What can be lifted?](#coverings) · [How are holes computed from two halves?](#homology) · [Why has a boundary no boundary?](#homology) · [Which matrices are equivalent over the integers?](rings.md#pid-modules)
2. **Why does a closed manifold look the same from both ends of its dimensions?** 2 atoms.
   - *Needs, traced:* [What can be multiplied?](#cohomology) · [How are holes computed from two halves?](#homology) · [Why has a boundary no boundary?](#homology) · [Why are there only even dimensions?](linear.md#symplectic)
   - *Missing, statement:* Poincaré duality for closed triangulated manifolds of every dimension: with integer coefficients when the manifold is oriented, and with coefficients modulo 2 always. The library proves it for surfaces only.
3. **What can integrals of differential forms detect?** *(bridge)* 4 atoms.
   - *Needs, traced:* [What does complex differentiability say about directions?](analysis.md#holomorphic) · [How does one measure the angle along a path?](#loops-first) · [Why are area and slope inverse to each other?](analysis.md#riemann-integral)
   - *Missing, statement:* De Rham's theorem. The joint between forms and cohomology; both sides are held.

<a id="sheaves"></a>

### What stops local choices from agreeing everywhere?

1. **What is a sheaf?** 3 atoms.
2. **Where is surjectivity lost?** 3 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation) · [What is a sheaf?](#sheaves)
3. **When is there nothing to obstruct?** 2 atoms.

<a id="degree"></a>

### How often must two things meet?

1. **How often does a map cover a sphere?** 6 atoms.
   - *Needs, traced:* [What does an invertible derivative give?](analysis.md#implicit) · [What are the charts for?](#manifolds) · [What does a determinant do to volume?](analysis.md#measure) · [What does a pass look like?](#morse)
2. **What do zeros of a vector field add up to?** 4 atoms.
   - *Needs, traced:* [How often does a map cover a sphere?](#degree) · [What does an invertible derivative give?](analysis.md#implicit) · [How is bending measured?](geometry.md#inside-surface)
3. **When are two curves linked?** 4 atoms.
   - *Needs, traced:* [How often does a map cover a sphere?](#degree) · [What does an invertible derivative give?](analysis.md#implicit) · [What does a determinant do to volume?](analysis.md#measure)
4. **What do combinatorial coverings of a sphere prove?** *(bridge)* 8 atoms.
   - Joins: [How many colours does a graph need?](combinatorics.md#colouring)

<a id="fixed-hex"></a>

### Why can a game not end in a draw?

1. **What has Hex to do with fixed points?** 5 atoms.
2. **What does a closed curve do to the plane?** 6 atoms.
3. **What can be shared without envy?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What follows from the bare fact that a sphere cannot be shrunk to a point?](#homology)

## Shapes

Surfaces, manifolds, knots and bundles.

<a id="surfaces"></a>

### Which closed surfaces are there?

1. **How is a surface cut open and sewn up?** 3 atoms.
2. **How does one tell two surfaces apart?** 4 atoms.
   - *Needs, traced:* [How do coverings match subgroups?](#coverings) · [Where do coverings come from?](#coverings) · [Why does the count not depend on the cutting?](#euler) · [How is a surface cut open and sewn up?](#surfaces) · [What is the group of a union?](#van-kampen)

<a id="morse"></a>

### What do the critical points of a function say about its domain?

1. **What does a pass look like?** 4 atoms.
   - *Needs, traced:* [How do local facts become finite ones?](#compact) · [What does an invertible derivative give?](analysis.md#implicit) · [What does a determinant do to volume?](analysis.md#measure) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
2. **How many critical points must there be?** 4 atoms.
   - *Needs, traced:* [Why does the count not depend on the cutting?](#euler) · [Why has a boundary no boundary?](#homology)
3. **What happens to the shape when a critical height is passed?** 0 atoms.
   - *Missing, statement:* For a Morse function on a compact manifold, passing a critical point of index $k$ attaches a cell of dimension $k$, up to homotopy equivalence, so the manifold has the homotopy type of a complex with one cell for each critical point. The library has the discrete theorem and the inequalities; the smooth theorem is the picture.

<a id="manifolds"></a>

### What is a smooth space?

1. **What are the charts for?** 5 atoms.
2. **How does a vector field move points?** 4 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](analysis.md#contraction) · [What are the charts for?](#manifolds)
3. **What is true of almost every value?** 5 atoms.
   - *Needs, traced:* [What are the charts for?](#manifolds)
4. **What can be integrated over a smooth space?** 0 atoms.
   - *Missing, statement:* The tangent bundle and cotangent bundle as manifolds, and the exterior derivative on a manifold. ana-forms works on cubes in space; geometry and mechanics need the global form.
   - *Missing, statement:* Stokes's theorem on a compact oriented manifold with boundary. Same reason.

<a id="bundles"></a>

### How twisted can a family of vector spaces be?

1. **What does a clutching map glue?** 4 atoms.
   - *Needs, traced:* [Where do all bundles come from?](#bundles) · [What does compactness mean for a distance?](#compact) · [Why is no value skipped?](analysis.md#continuity) · [How often does a map cover a sphere?](#degree)
2. **Where do all bundles come from?** 5 atoms.
3. **How is a twist measured?** 0 atoms.
   - *Missing, construction:* Stiefel–Whitney classes and the first Chern class, constructed (from the projective bundle or from the clutching map), with their axioms proved. top.bundles.stiefel-whitney quotes the axioms and uses them once.
   - *Missing, statement:* Bott periodicity for complex $K$-theory (statement, and the computation for spheres). Joins bundles, Clifford algebras and Fredholm operators, all held.

<a id="fibrations"></a>

### How does a map come apart into a base and a fibre?

1. **What does the Hopf map show?** 4 atoms.
   - *Needs, traced:* [How often does a map cover a sphere?](#degree) · [When are two curves linked?](#degree) · [What does the long sequence compute?](#fibrations) · [Why has a boundary no boundary?](#homology) · [Which matrices turn a sphere, and why two for each turn?](groups.md#rotations)
2. **What does the long sequence compute?** 5 atoms.
   - *Needs, traced:* [What do maps between spheres count?](#fibrations)
3. **What do maps between spheres count?** 2 atoms.
   - *Needs, traced:* [How does a group of matrices become a vector space?](algebra.md#bracket) · [How often does a map cover a sphere?](#degree) · [What does equal dimension buy?](linear.md#dimension)
4. **What do all the homotopy groups together know about a space?** 0 atoms.
   - *Missing, statement:* Whitehead's theorem: a map of connected CW complexes inducing isomorphisms on all homotopy groups is a homotopy equivalence (without connectedness, a bijection on components and isomorphisms at every base point). The atlas's "when are two spaces the same up to deformation?".
   - *Missing, definition:* A CW complex, with cellular homology. Used silently by half of this treatise.
   - *Missing, statement:* Hurewicz's theorem. Joins loops to holes.

<a id="knots"></a>

### How does one prove that a knot cannot be undone?

1. **What does colouring a diagram prove?** 3 atoms.
2. **What does a polynomial attached to a knot detect?** 4 atoms.
3. **How many crossings must be changed?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does colouring a diagram prove?](#knots)
   - *Missing, definition:* The Alexander polynomial, from colourings or from the infinite cyclic covering. What does the space around a knot know?
   - *Missing, statement:* Seifert surfaces exist, and genus is additive. Gives unique factorisation of knots.
4. **Why have the two presentations of the trefoil the same group?** *(bridge)* 3 atoms.
   - *Needs, traced:* [What is the largest group that obeys given relations?](groups.md#presentations) · [When are two presentations the same group?](groups.md#presentations) · [What does a set of elements generate?](groups.md#subgroups)
