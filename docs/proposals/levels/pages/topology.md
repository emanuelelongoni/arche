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

<a id="without-distance"></a>

### What is a space when there is no distance?

A set together with a rule, subject to a few conditions, that says which sets lie all around a point. The rule can be given by open sets, by neighbourhoods, or by the points that a set touches, and each of the three determines the other two. A few sets, a base, often suffice to describe all open sets. Two spaces are the same if their points can be matched so that the open sets match. On a finite set a topology is nothing but a way to compare points.

*What belongs here.* A reading belongs if it says in another way what a topology is, or when two spaces are the same. Why one keeps the open sets of a distance at all is the subject of *Open sets*, which comes first. New spaces made from old ones, and convergence beyond sequences, have inquiries of their own.

1. **Which sets lie all around a point?** 3 atoms.
   - *Answer:* The neighbourhoods of the point, that is, the sets that contain an open set around it. Four rules describe them, and any families with these rules come from exactly one topology. The fourth rule says that a neighbourhood of a point is also a neighbourhood of all points close enough to it. For a distance it follows from the triangle inequality. With neighbourhoods one can ask for continuity at a single point.
   - *Opening:* On an endless strip of pixels call a set a neighbourhood of a pixel if it contains this pixel and the two next to it. A near point of a near point need not be near, and by many small steps one gets everywhere. No topology has these neighbourhoods. Which rule is broken?
   - *Afterwards the reader can* decide whether a set is a neighbourhood of a given point
   - *Afterwards the reader can* recover the open sets from the neighbourhoods, and find the rule that fails for a given notion of nearness
   - *Afterwards the reader can* prove that two distances give the same open sets by fitting balls into balls
   - *Afterwards the reader can* decide at which points a function is continuous
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): What a topology and a continuous map are, and how a distance gives open sets.
   - *Leads to* [What can be said with distances alone?](analysis.md#nearness): Distances in their own right. By [[ana.near.same-limits]] two distances have the same limits exactly if they have the same open sets.
   - *Leads to* [What is a sheaf?](#sheaves): What a function does near a point, on some neighbourhood or other, is called its germ there.
   - *Leads to* [Why is a topology needed?](fields.md#infinite-galois): On a group of field automorphisms the neighbourhoods of the identity are given by finite extensions. By shifting them one obtains all others.
   - *Leads to* [What replaces sequences when sequences are not enough?](#opens): The neighbourhoods of a point form a filter, by the first three rules.
   - *For the writer:* Say in the margin what a union and an intersection of a family are. The proof of the axioms has one idea, the set of points of which $N$ is a neighbourhood. Draw it as a blob with a smaller open blob inside. The picture for the opening is a strip of integers in which each one sees its two neighbours. In the example eg-one-point the irrational numbers are used, and that they lie in every interval is quoted from ana.line.dense.
2. **Which points does a set touch?** 5 atoms.
   - *Answer:* The points of which every neighbourhood meets the set. Together they form its closure, the smallest closed set around it. Four rules for this operation describe the topology again, and a map is continuous exactly if it preserves touching. Closure respects the union of two sets, but not intersections and not infinite unions.
   - *Opening:* Add to a set all points that it touches, then take the complement, then add again all points that it touches, and so on. How many different sets can one get? One expects that a complicated set gives infinitely many. The answer is that there are never more than fourteen.
   - *Afterwards the reader can* find closure, interior and boundary of a set on the line and in a finite space
   - *Afterwards the reader can* pass from open sets to closures and back
   - *Afterwards the reader can* prove or refute a rule about closures and unions, intersections, balls
   - *Afterwards the reader can* show continuity by following the points that a set touches
   - *Needs* [Which sets lie all around a point?](#without-distance): The test for a point of the closure uses neighbourhoods.
   - *Helped by* [What does every closed family of sets share?](logic.md#order-laws): Closure operators on the subsets of a set in general. A topology is one that also respects finite unions.
   - *Leads to* [What does the box say of space?](logic.md#modal): The interior behaves like the word "necessarily" in a logic. This is a theorem, [[logic.modal.topology]].
   - *Leads to* [What does every closed family of sets share?](logic.md#order-laws): The subgroup generated by a set is a closure too, but it does not respect unions. Both contain the set they start from, give nothing new when repeated and respect inclusion. The generated subgroup of the empty set is not empty, and unions are in general not respected.
   - *Leads to* [What do open sets mean?](rings.md#spectrum): A topology on the prime ideals of a ring, in which a single point may touch many others.
   - *For the writer:* Closure is one of the recurring ideas of the plan and is met here for the first time in this tree. The page needs one picture for all three words, a region with part of its rim. For the fourteen sets draw the seven sets of the example as seven bars under one line, and let the reader find them before they are shown. The proof for the fourteen sets is a calculation with two letters. Say first that a point touches a set if every neighbourhood of the point meets the set, so that each point of a set touches it. Give one finite space, such as three points with the open sets $\varnothing,\{2\},\{1,2\},\{2,3\}$ and the whole, for a first drill. The problem x.top.nearness.boundary closes the page.
3. **How few open sets does one have to name?** 3 atoms.
   - *Answer:* A base is enough, that is, a family of open sets of which all open sets are unions. A family is a base of some topology if it covers the set and if inside the intersection of two members there is room for a member around each point. Any family at all generates a topology once its finite intersections are added. Continuity needs to be tested on the generating sets only.
   - *Opening:* Among the integers let the arithmetic progressions, infinite in both directions, play the part of the intervals. Then the numbers $1,2,6,24,120,\dots$ converge to $0$. No finite set except the empty one is open, and each progression is closed as well. From these two facts one can read that there are infinitely many primes.
   - *Afterwards the reader can* decide whether a family is a base of a topology, and compare the topologies of two bases
   - *Afterwards the reader can* find the coarsest topology in which given sets are open
   - *Afterwards the reader can* test continuity on a subbase
   - *Afterwards the reader can* find the limits of a sequence from a base
   - *Needs* [Which sets lie all around a point?](#without-distance): Open sets of a distance, given by balls.
   - *Needs* [Which points does a set touch?](#without-distance): Open and closed sets, which the proof on primes uses together.
   - *Leads to* [What is a $p$-adic number?](numbers.md#hasse): If only the progressions whose step is a power of one prime $p$ are allowed, one gets the topology of the $p$-adic distance on the integers. The completion for this distance is the $p$-adic integers. The two topologies are built alike.
   - *Leads to* [What do countable lists buy?](#opens): Bases that can be listed.
   - *Leads to* [What does it mean for a family of maps to vary continuously?](#function-spaces): A topology on a set of maps is given by a subbase.
   - *For the writer:* The second countability in top.base.lists is not needed here, only the word base. In Fürstenberg's proof the only topological step is that a finite union of closed sets is closed. The rest is that progressions are closed, that open sets are infinite or empty, and that every integer except $1$ and $-1$ has a prime divisor. That proof writes a progression as $a+d\mathbb Z$ and calls a set open if it contains a progression around each of its points. This is the topology with the base $P(a,n)$, and the page uses one notation and quotes [[top.limits.continuity]] for the axioms. Limits can be tested on the members of a base, since each open set around a point contains one. Say this in a line. The picture shows two progressions as combs on the line and their common teeth. The problem x.top.nearness.bases-of-the-line closes the page.
4. **When are two spaces the same?** 2 atoms.
   - *Answer:* When there is a bijection that is continuous in both directions. For a continuous bijection it is enough that it carries open sets to open sets, or closed sets to closed sets. Continuity in one direction does not suffice. The homeomorphisms of a space to itself form a group, and its orbits say which points look alike. Length and completeness belong to the distance and are lost.
   - *Opening:* The whole real line fits into an interval, by the formula $\frac x{1+|x|}$, and nothing is torn. But the interval with its two ends is different from the line. In the line all points look alike, and in the interval with ends two of them are special.
   - *Afterwards the reader can* show that two given spaces are homeomorphic by giving both maps
   - *Afterwards the reader can* test a continuous bijection with open or closed sets
   - *Afterwards the reader can* name properties that a homeomorphism need not keep, and say why every property that is said with open sets alone is kept
   - *Afterwards the reader can* find the orbits of the group of homeomorphisms of a simple space
   - *Needs* [Which sets lie all around a point?](#without-distance): Continuity, and distances with the same open sets.
   - *Helped by* [What does an isomorphism keep?](groups.md#homs): The same question for groups, where a bijective homomorphism always has an inverse homomorphism.
   - *Helped by* [Which points does a set touch?](#without-distance): Closed sets and continuity.
   - *Leads to* [What can be added to a space to make it compact?](#compact): From a compact space to a Hausdorff space a continuous bijection is always a homeomorphism.
   - *Leads to* [What does a map to two colours detect?](#connected): A property that open sets can see is a way to prove that two spaces are different.
   - *Leads to* [Is every transitive action an action on cosets?](groups.md#coset-actions): A nonempty space in which all points look alike corresponds, as a set, to the group of its homeomorphisms modulo the stabiliser of a point.
   - *For the writer:* Orbits of a group action are recalled in the margin. The word complete is the only one needed from top.compact.sequential. That the interval with its ends differs from the line is shown by the problem on moving points, one orbit against two. Leave out the paragraph on products in top.tube.closed-map and the one on homeomorphisms over $X$. The words compact and Hausdorff belong to the lead and not to the page. The interval $[0,1)$ and the circle carry the usual distances. The page should end with the plan for proving that two spaces are different, find a property that open sets can see. The example top.compact.eg-circle mentions compactness, so show only its first paragraph. The picture for the opening is the line above the interval with the points $0,1,2,3$ joined to their images. The problem x.top.nearness.moving-points closes the page.
5. **What is a topology on a finite set?** *(tangent)* 1 atoms.
   - *Answer:* A preorder, that is, a relation $x\le y$ that is reflexive and transitive. The open sets are the sets that contain with a point all points above it, and the continuous maps are the monotone maps. On three points there are $29$ topologies. For infinite spaces the preorder is still there, but it may be mere equality, and then it does not determine the topology.
   - *Opening:* How many topologies are there on three points? One can try to list all families of subsets that satisfy the rules. It is much easier to draw arrows between the points.
   - *Afterwards the reader can* pass from a finite space to its preorder and back
   - *Afterwards the reader can* draw a finite space, and read closures and continuous maps from the drawing
   - *Afterwards the reader can* count the topologies on a small set
   - *Afterwards the reader can* say why the argument fails for the real line
   - *Needs* [Which sets lie all around a point?](#without-distance): Open sets and neighbourhoods.
   - *Needs* [Which points does a set touch?](#without-distance): That one point can touch another.
   - *Helped by* [What does every closed family of sets share?](logic.md#order-laws): Orders and preorders.
   - *Leads to* [What do maps to two points say?](#opens): The space with two points of which one is open is the preorder with $0\le1$.
   - *Leads to* [What is true in all frames?](logic.md#modal): A preorder is also what one needs to interpret one of the logics of necessity.
   - *Leads to* [What is seen at a prime?](rings.md#spectrum): For prime ideals this preorder is inclusion, read backwards.
   - *For the writer:* Two languages for one thing, with a theorem that translates in both directions. In the examples of monotone maps only the definition is needed. Recall classes of an equivalence relation, and say when an order is partial and when it is total. Write the preorder with one sign. The convention is that open sets go up. Some authors choose the opposite one. The picture shows the nine shapes of a space with three points.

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
4. **What do coverings, field extensions and actions have in common?** *(bridge)* 7 atoms.
   - *Needs, traced:* [When do two subgroups give the same action?](groups.md#coset-actions) · [Is every transitive action an action on cosets?](groups.md#coset-actions) · [How do coverings match subgroups?](#coverings) · [What can be lifted?](#coverings)
   - Joins: [How do the fields in between match the subgroups?](fields.md#galois) · [What does a group look like through its action on the cosets of a subgroup?](groups.md#coset-actions) · [What does an infinite extension know that its finite parts do not?](fields.md#infinite-galois)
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
4. **Why does the count not depend on the triangles?** 4 atoms.
   - *Needs, traced:* [What does chasing a diagram really prove?](algebra.md#exact) · [What do Tor and Ext continue?](algebra.md#extensions-modules) · [How are holes computed from two halves?](#homology) · [Why has a boundary no boundary?](#homology)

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
2. **Why does a closed manifold look the same from both ends of its dimensions?** 3 atoms.
   - *Needs, traced:* [What can be multiplied?](#cohomology) · [What does chasing a diagram really prove?](algebra.md#exact) · [What do maps and tensor products keep of an exact sequence?](algebra.md#exact) · [How are holes computed from two halves?](#homology) · [Why does the count not depend on the triangles?](#homology) · [Why has a boundary no boundary?](#homology) · [Why are there only even dimensions?](linear.md#symplectic)
3. **What can integrals of differential forms detect?** *(bridge)* 5 atoms.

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
   - *Needs, traced:* [How do local facts become finite ones?](#compact) · [What does an invertible derivative give?](analysis.md#implicit) · [What does a determinant do to volume?](analysis.md#measure) · [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
2. **How many critical points must there be?** 4 atoms.
   - *Needs, traced:* [Why does the count not depend on the cutting?](#euler) · [Why has a boundary no boundary?](#homology)
3. **What happens to the shape when a critical height is passed?** 1 atoms.
   - *Needs, traced:* [What do all the homotopy groups together know about a space?](#fibrations) · [How are local functions added up?](#functions-enough) · [How does a vector field move points?](#manifolds) · [What does a pass look like?](#morse)

<a id="manifolds"></a>

### What is a smooth space?

1. **What are the charts for?** 5 atoms.
2. **How does a vector field move points?** 4 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](analysis.md#contraction) · [What are the charts for?](#manifolds)
3. **What is true of almost every value?** 5 atoms.
   - *Needs, traced:* [What are the charts for?](#manifolds)
4. **What can be integrated over a smooth space?** 3 atoms.
   - *Needs, traced:* [What are the charts for?](#manifolds) · [What does a determinant do to volume?](analysis.md#measure)

<a id="bundles"></a>

### How twisted can a family of vector spaces be?

1. **What does a clutching map glue?** 4 atoms.
   - *Needs, traced:* [Where do all bundles come from?](#bundles) · [What does compactness mean for a distance?](#compact) · [Why is no value skipped?](analysis.md#continuity) · [How often does a map cover a sphere?](#degree)
2. **Where do all bundles come from?** 5 atoms.
3. **How is a twist measured?** 4 atoms.
   - *Needs, traced:* [What does a clutching map glue?](#bundles) · [Where do all bundles come from?](#bundles) · [What does chasing a diagram really prove?](algebra.md#exact) · [Why does the count not depend on the triangles?](#homology)

<a id="fibrations"></a>

### How does a map come apart into a base and a fibre?

1. **What does the Hopf map show?** 4 atoms.
   - *Needs, traced:* [How often does a map cover a sphere?](#degree) · [When are two curves linked?](#degree) · [What does the long sequence compute?](#fibrations) · [Why has a boundary no boundary?](#homology) · [Which matrices turn a sphere, and why two for each turn?](groups.md#rotations)
2. **What does the long sequence compute?** 5 atoms.
   - *Needs, traced:* [What do maps between spheres count?](#fibrations)
3. **What do maps between spheres count?** 2 atoms.
   - *Needs, traced:* [How does a group of matrices become a vector space?](algebra.md#bracket) · [How often does a map cover a sphere?](#degree) · [How much must two subspaces share?](linear.md#dimension)
4. **What do all the homotopy groups together know about a space?** 4 atoms.
   - *Needs, traced:* [What does chasing a diagram really prove?](algebra.md#exact) · [What do maps and tensor products keep of an exact sequence?](algebra.md#exact) · [Why does the count not depend on the triangles?](#homology)

<a id="knots"></a>

### How does one prove that a knot cannot be undone?

1. **What does colouring a diagram prove?** 3 atoms.
2. **What does a polynomial attached to a knot detect?** 4 atoms.
3. **How many crossings must be changed?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What does colouring a diagram prove?](#knots)
4. **Why have the two presentations of the trefoil the same group?** *(bridge)* 3 atoms.
   - *Needs, traced:* [What is the largest group that obeys given relations?](groups.md#presentations) · [When are two presentations the same group?](groups.md#presentations) · [What does a set of elements generate?](groups.md#subgroups)
