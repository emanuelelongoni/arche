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
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): In a complete metric space that is not empty every contraction has exactly one fixed point. Open sets can see that a point is fixed and that a sequence converges to it. They cannot see completeness, or that a map is a contraction.
   - *Leads to* [What does a product know of its factors?](categories.md#uniqueness): Which sets of pairs of real numbers should be open? The projections must be continuous, and a map to the pairs must be continuous whenever both of its coordinates are. Exactly one topology meets both demands, the usual one of the plane.
2. **What do maps to two points say?** *(tangent)* **Exists:** `dev.top.sierpinski.restore.two-point-maps`. 6 atoms.
   - *Answer:* Everything the topology says. The continuous maps to the space with the open sets $\varnothing$, $\{1\}$ and the whole are the open sets, each once. If $\{0\}$ is declared open instead of $\{1\}$, the points sent to 1 form a closed set, and still nothing is lost. A continuously varying family of open sets can be read one point at a time.
   - *Opening:* Someone has lost the list of open sets of a space, but still has the list of its continuous maps to two points. Can the first list be restored?
   - *Afterwards the reader can* restore a topology from its continuous maps to two points
   - *Afterwards the reader can* tell what changes when the other point is the open one
   - *Afterwards the reader can* find a map to two points that detects a given failure of continuity
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): The space with two points, and the bijection.
   - *Leads to* [What does a product know of its factors?](categories.md#uniqueness): A space can be restored from the continuous maps out of it to one space. A product is known by the maps into it.
   - *Leads to* [Which points does a set touch?](#without-distance): Closed sets, here the zeros of a map, described by the points that touch them.
3. **What do countable lists buy?** **Exists:** `dev.top.base.construct.countable-lists`. 6 atoms.
   - *Answer:* That sequences and countable choices are enough. In a space with a distance each point has a countable list of balls that suffices around it. For the whole space one countable list of open sets suffices exactly when some countable set of points comes near every point. Without a distance the two are no longer equivalent.
   - *Opening:* The open sets of the real line are more than anyone could list. But every one of them is a union of intervals with rational ends, and those can be listed.
   - *Afterwards the reader can* build a countable base from a countable dense set in a metric space, and the other way round
   - *Afterwards the reader can* say which half of this needs no distance
   - *Afterwards the reader can* give a space with countable local lists and no countable list for the whole
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): Open sets, and balls as a source of them.
   - *Leads to* [What can be said with distances alone?](analysis.md#nearness): The balls around $p$ with the radii $1, \frac12, \frac13, \dots$ decide which sequences converge to $p$. A distance says more: it also decides which sequences settle down, even if there is no point to which they converge.
   - *Leads to* [What can be reached from a few vectors?](linear.md#adding-scaling): Vectors span a space by their combinations, and a base gives all open sets by unions. A union may have infinitely many members, but a combination is a finite sum. So lists with a single $1$ do not span $(1, 1, 1, \dots)$.
4. **What replaces sequences when sequences are not enough?** **Exists:** `dev.top.net.recover.stages`. 6 atoms.
   - *Answer:* Families indexed by a set in which any two stages have a common later one. Such a net remembers which sets it finally stays in, and these form a proper filter. Every proper filter arises in this way, and the net and the filter converge to the same points.
   - *Opening:* Partial sums of a sum over an uncountable set have no first, second, third. But any two finite parts lie in a common larger one, and that is enough to say "from some stage on".
   - *Afterwards the reader can* check that a set of stages is directed, and say what fails without a common later stage
   - *Afterwards the reader can* pass from a net to its filter and back
   - *Afterwards the reader can* show that a sequence has subnets that are not subsequences
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): Convergence said with open sets only.
   - *Needs* [What do countable lists buy?](#opens): When sequences do suffice, so that one knows what is being repaired.
   - *Leads to* [What can be said with distances alone?](analysis.md#nearness): With a distance sequences are enough, and there the convergent sequences determine the open sets.
5. **When are there enough opens to tell points apart?** **Exists:** `dev.top.separation.compact.enough-opens`. 9 atoms.
   - *Answer:* There is a ladder of answers. An open set may contain one of two points and not the other, or one may choose which, or the two may lie in disjoint open sets. The last rules out a sequence with two limits, and makes compact sets closed. Points and closed sets, and two closed sets, can be asked about in the same way, and compactness lifts a space up the ladder.
   - *Opening:* In one space with two points the sequence $1, 1, 1, \dots$ converges to both. In the natural numbers, with the sets that leave out finitely many as open sets, a sequence of different numbers converges to every number.
   - *Afterwards the reader can* place a space on the ladder, and refute the next rung for it
   - *Afterwards the reader can* separate a point from a compact set by choosing finitely many of many open sets
   - *Afterwards the reader can* prove that compact Hausdorff spaces separate closed sets
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): Spaces that no distance describes.
   - *Helped by* [What replaces sequences when sequences are not enough?](#opens): Uniqueness of limits, said in full generality.
   - *Leads to* [What can be said with distances alone?](analysis.md#nearness): With a distance two points always have disjoint balls, so limits are unique without a further condition.

<a id="without-distance"></a>

### What is a space when there is no distance?

A set together with a rule, subject to a few conditions, that says which sets lie all around a point. The rule can be given by open sets, by neighbourhoods, or by the points that a set touches, and each of the three determines the other two. A few sets, a base, often suffice to describe all open sets. Two spaces are the same if their points can be matched so that the open sets match. On a finite set a topology is nothing but a way to compare points.

*What belongs here.* A reading belongs if it says in another way what a topology is, or when two spaces are the same. Why one keeps the open sets of a distance at all is the subject of *Open sets*, which comes first. New spaces made from old ones, and convergence beyond sequences, have inquiries of their own.

1. **Which sets lie all around a point?** **Exists:** `dev.top.nearness.axioms.all-around`. 3 atoms.
   - *Answer:* The neighbourhoods of the point, that is, the sets that contain an open set around it. Four rules describe them, and any families with these rules come from exactly one topology. The fourth rule says that a neighbourhood of a point is also a neighbourhood of all points close enough to it. For a distance it follows from the triangle inequality. With neighbourhoods one can ask for continuity at a single point.
   - *Opening:* On an endless strip of pixels call a set a neighbourhood of a pixel if it contains this pixel and the two next to it. A near point of a near point need not be near, and by many small steps one gets everywhere. No topology has these neighbourhoods. Which rule is broken?
   - *Afterwards the reader can* decide whether a set is a neighbourhood of a given point
   - *Afterwards the reader can* recover the open sets from the neighbourhoods, and find the rule that fails for a given notion of nearness
   - *Afterwards the reader can* prove that two distances give the same open sets by fitting balls into balls
   - *Afterwards the reader can* decide at which points a function is continuous
   - *Needs* [What is left of distance when only the open sets are kept?](#opens): What a topology and a continuous map are, and how a distance gives open sets.
   - *Leads to* [What can be said with distances alone?](analysis.md#nearness): Distances in their own right. By [[ana.near.same-limits]] two distances have the same limits exactly if they have the same open sets.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): In a finite group let the sets around $x$ be those that contain $xS$. The fourth rule holds exactly if $S$, which contains the identity, is a subgroup, and then the open sets are the unions of its cosets.
   - *Leads to* [Which properties can be checked near each point?](#sheaves): What a function does near a point, on some neighbourhood or other, is called its germ there.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): Let $S$ be a subset of a finite group that contains the identity. The sets that contain $xS$ are the neighbourhoods of $x$ in a topology exactly if $S$ is a subgroup. Its open sets are the unions of the cosets $xS$.
   - *Leads to* [What is a sheaf?](#sheaves): What a function does near a point, on some neighbourhood or other, is called its germ there.
   - *Leads to* [Why is a topology needed?](fields.md#infinite-galois): On a group of field automorphisms the neighbourhoods of the identity are given by finite extensions. By shifting them one obtains all others.
   - *Leads to* [What replaces sequences when sequences are not enough?](#opens): The neighbourhoods of a point form a filter, by the first three rules.
   - *For the writer:* Say in the margin what a union and an intersection of a family are. The proof of the axioms has one idea, the set of points of which $N$ is a neighbourhood. Draw it as a blob with a smaller open blob inside. The picture for the opening is a strip of integers in which each one sees its two neighbours. In the example eg-one-point the irrational numbers are used, and that they lie in every interval is quoted from ana.line.dense.
2. **Which points does a set touch?** **Exists:** `dev.top.nearness.touching.from-outside`. 5 atoms.
   - *Answer:* The points of which every neighbourhood meets the set. Together they form its closure, the smallest closed set around it. Four rules for this operation describe the topology again, and a map is continuous exactly if it preserves touching. Closure respects the union of two sets, but not intersections and not infinite unions.
   - *Opening:* Add to a set all points that it touches, then take the complement, then add again all points that it touches, and so on. How many different sets can one get? One expects that a complicated set gives infinitely many. The answer is that there are never more than fourteen.
   - *Afterwards the reader can* find closure, interior and boundary of a set on the line and in a finite space
   - *Afterwards the reader can* pass from open sets to closures and back
   - *Afterwards the reader can* prove or refute a rule about closures and unions, intersections, balls
   - *Afterwards the reader can* show continuity by following the points that a set touches
   - *Needs* [Which sets lie all around a point?](#without-distance): The test for a point of the closure uses neighbourhoods.
   - *Leads to* [What does the box say of space?](logic.md#modal): The interior behaves like the word "necessarily" in a logic. This is a theorem, [[logic.modal.topology]].
   - *Leads to* [What does every closed family of sets share?](logic.md#order-laws): The closure of a set in a space and the subgroup generated by a set contain the set, respect inclusion and give nothing new when repeated. Only the first also respects unions of two sets and leaves the empty set empty.
   - *Leads to* [Which primes touch a given set of primes?](rings.md#spectrum): The prime ideals of a ring form a space in which one point can be touched by many others. For the integers every prime ideal touches the point $\{0\}$, but $\{0\}$ touches none of the other points.
   - *For the writer:* Closure is one of the recurring ideas of the plan and is met here for the first time in this tree. The page needs one picture for all three words, a region with part of its rim. For the fourteen sets draw the seven sets of the example as seven bars under one line, and let the reader find them before they are shown. The proof for the fourteen sets is a calculation with two letters. Say first that a point touches a set if every neighbourhood of the point meets the set, so that each point of a set touches it. Give one finite space, such as three points with the open sets $\varnothing,\{2\},\{1,2\},\{2,3\}$ and the whole, for a first drill. The problem x.top.nearness.boundary closes the page.
3. **How few open sets does one have to name?** **Exists:** `dev.top.nearness.base-criterion.a-few-sets`. 3 atoms.
   - *Answer:* A base is enough, that is, a family of open sets of which all open sets are unions. A family is a base of some topology if it covers the set and if inside the intersection of two members there is room for a member around each point. Any family at all generates a topology once its finite intersections are added. Continuity needs to be tested on the generating sets only.
   - *Opening:* Among the integers let the arithmetic progressions, infinite in both directions, play the part of the intervals. Then the numbers $1,2,6,24,120,\dots$ converge to $0$. No finite set except the empty one is open, and each progression is closed as well. From these two facts one can read that there are infinitely many primes.
   - *Afterwards the reader can* decide whether a family is a base of a topology, and compare the topologies of two bases
   - *Afterwards the reader can* find the coarsest topology in which given sets are open
   - *Afterwards the reader can* test continuity on a subbase
   - *Afterwards the reader can* find the limits of a sequence from a base
   - *Needs* [Which sets lie all around a point?](#without-distance): Open sets of a distance, given by balls.
   - *Needs* [Which points does a set touch?](#without-distance): Open and closed sets, which the proof on primes uses together.
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): If only the progressions whose step is a power of one prime $p$ are allowed, one gets the topology of the $p$-adic distance on the integers. The completion for this distance is the $p$-adic integers. The two topologies are built alike.
   - *Leads to* [What is a $p$-adic number?](numbers.md#hasse): Call a set of integers open if around each of its elements it contains a whole progression. If only steps that are powers of one prime $p$ are allowed, this is the $p$-adic topology. Completing the integers for it gives the $p$-adic integers.
   - *Leads to* [What do countable lists buy?](#opens): Bases that can be listed.
   - *Leads to* [What does it mean for a family of maps to vary continuously?](#function-spaces): A topology on a set of maps is given by a subbase.
   - *For the writer:* The second countability in top.base.lists is not needed here, only the word base. In Fürstenberg's proof the only topological step is that a finite union of closed sets is closed. The rest is that progressions are closed, that open sets are infinite or empty, and that every integer except $1$ and $-1$ has a prime divisor. That proof writes a progression as $a+d\mathbb Z$ and calls a set open if it contains a progression around each of its points. This is the topology with the base $P(a,n)$, and the page uses one notation and quotes [[top.limits.continuity]] for the axioms. Limits can be tested on the members of a base, since each open set around a point contains one. Say this in a line. The picture shows two progressions as combs on the line and their common teeth. The problem x.top.nearness.bases-of-the-line closes the page.
4. **When are two spaces the same?** **Exists:** `dev.top.nearness.homeomorphism-tests.the-same-space`. 2 atoms.
   - *Answer:* When there is a bijection that is continuous in both directions. For a continuous bijection it is enough that it carries open sets to open sets, or closed sets to closed sets. Continuity in one direction does not suffice. The homeomorphisms of a space to itself form a group, and its orbits say which points look alike. Length and completeness belong to the distance and are lost.
   - *Opening:* The whole real line fits into an interval, by the formula $\frac x{1+|x|}$, and nothing is torn. But the interval with its two ends is different from the line. In the line all points look alike, and in the interval with ends two of them are special.
   - *Afterwards the reader can* show that two given spaces are homeomorphic by giving both maps
   - *Afterwards the reader can* test a continuous bijection with open or closed sets
   - *Afterwards the reader can* name properties that a homeomorphism need not keep, and say why every property that is said with open sets alone is kept
   - *Afterwards the reader can* find the orbits of the group of homeomorphisms of a simple space
   - *Needs* [Which sets lie all around a point?](#without-distance): Continuity, and distances with the same open sets.
   - *Helped by* [What does an isomorphism keep?](groups.md#homs): If a homomorphism of groups is a bijection, its inverse is a homomorphism. If a continuous map is a bijection, its inverse need not be continuous. So for spaces one has to ask for the inverse as well.
   - *Helped by* [Which points does a set touch?](#without-distance): Closed sets and continuity.
   - *Leads to* [What can be added to a space to make it compact?](#compact): From a compact space to a Hausdorff space a continuous bijection is always a homeomorphism.
   - *Leads to* [What does a map to two colours detect?](#connected): A property that open sets can see is a way to prove that two spaces are different.
   - *Leads to* [Is every transitive action an action on cosets?](groups.md#coset-actions): A nonempty space in which all points look alike corresponds, as a set, to the group of its homeomorphisms modulo the stabiliser of a point.
   - *For the writer:* Orbits of a group action are recalled in the margin. The word complete is the only one needed from top.compact.sequential. That the interval with its ends differs from the line is shown by the problem on moving points, one orbit against two. Leave out the paragraph on products in top.tube.closed-map and the one on homeomorphisms over $X$. The words compact and Hausdorff belong to the lead and not to the page. The interval $[0,1)$ and the circle carry the usual distances. The page should end with the plan for proving that two spaces are different, find a property that open sets can see. The example top.compact.eg-circle mentions compactness, so show only its first paragraph. The picture for the opening is the line above the interval with the points $0,1,2,3$ joined to their images. The problem x.top.nearness.moving-points closes the page.
5. **What is a topology on a finite set?** *(tangent)* **Exists:** `dev.top.nearness.preorders.arrows-between-points`. 1 atoms.
   - *Answer:* A preorder, that is, a relation $x\le y$ that is reflexive and transitive. The open sets are the sets that contain with a point all points above it, and the continuous maps are the monotone maps. On three points there are $29$ topologies. For infinite spaces the preorder is still there, but it may be mere equality, and then it does not determine the topology.
   - *Opening:* How many topologies are there on three points? One can try to list all families of subsets that satisfy the rules. It is much easier to draw arrows between the points.
   - *Afterwards the reader can* pass from a finite space to its preorder and back
   - *Afterwards the reader can* draw a finite space, and read closures and continuous maps from the drawing
   - *Afterwards the reader can* count the topologies on a small set
   - *Afterwards the reader can* say why the argument fails for the real line
   - *Needs* [Which sets lie all around a point?](#without-distance): Open sets and neighbourhoods.
   - *Needs* [Which points does a set touch?](#without-distance): That one point can touch another.
   - *Leads to* [What do maps to two points say?](#opens): The space with two points of which one is open is the preorder with $0\le1$.
   - *Leads to* [What is true in all frames?](logic.md#modal): Call a statement necessary at $x$ if it is true at every $y$ with $x \le y$. If $\le$ is a preorder, then what is necessary is true, and it is necessarily necessary. Conversely these two laws hold for all statements only if $\le$ is a preorder.
   - *Leads to* [Which primes touch a given set of primes?](rings.md#spectrum): In a space write $x \le y$ if every open set that contains $x$ contains $y$. For prime ideals $P$ and $Q$ of a ring $P \le Q$ says that $Q \subseteq P$. So this preorder is inclusion, read backwards.
   - *For the writer:* Two languages for one thing, with a theorem that translates in both directions. In the examples of monotone maps only the definition is needed. Recall classes of an equivalence relation, and say when an order is partial and when it is total. Write the preorder with one sign. The convention is that open sets go up. Some authors choose the opposite one. The picture shows the nine shapes of a space with three points.

<a id="gluing-spaces"></a>

### How is a new space made from old ones?

By taking a part, by taking lists of points, by putting spaces side by side and by gluing points. In each case the set is known at once, and the open sets are chosen so that one can say which maps are continuous. Maps into a part are tested in the whole, maps into a product by their coordinates, and maps out of a disjoint union or a glued space are tested on the pieces. No other topology passes this test.

*What belongs here.* A reading belongs if it makes a space from given ones and says which maps go in or out. What a topology is comes before, in *Open sets* and *Nearness without distance*. Which properties the new spaces have, such as compactness, is the subject of later inquiries.

1. **What does a part of a space inherit?** **Exists:** `dev.top.built.patching.cut-and-join`. 2 atoms.
   - *Answer:* The sets $U\cap A$ with $U$ open in the whole, called the traces of the open sets. With them a map into the part is continuous exactly if it is continuous as a map into the whole. Closed sets and closures are traces too. Whether a set is open depends on the space in which one asks. Continuous maps on pieces that agree wherever two pieces overlap make up one continuous map, if all pieces are open, or if they are closed and finite in number.
   - *Opening:* Cut the line into single points. On each of these pieces every function is continuous. So is every function on the line continuous? Of course not. But cut the line at $0$ into two pieces that both contain $0$, and a function that is continuous on each piece is continuous. Where is the border between good and bad cuts?
   - *Afterwards the reader can* find the open and the closed sets of a part, and say in which space a set is open
   - *Afterwards the reader can* find the closure of a set inside a part
   - *Afterwards the reader can* prove that a map given by several formulas is continuous
   - *Afterwards the reader can* find the piece at which a patched map goes wrong
   - *Needs* [Which points does a set touch?](#without-distance): Closed sets and closures.
   - *Leads to* [Which properties can be checked near each point?](#sheaves): Continuous maps on open pieces that agree on the overlaps come from exactly one map on the union. This is the property by which sheaves are defined.
   - *Leads to* [What does a map to two colours detect?](#connected): If a space is the union of two disjoint nonempty open pieces, a continuous map may take one value on the first and another on the second.
   - *Leads to* [How does one recognise a subgroup?](groups.md#subgroups): A subgroup is a subset with the rule of the whole group too. But not every subset is a subgroup, whereas every subset of a space is a space. The two are only alike.
   - *For the writer:* In the inquiry before this one passed from points to the whole space, and here one passes from pieces to the whole. Give this the name local to global. Begin the page with somebody who lives in $[0,2]$ and knows no other numbers. For them $[0,1)$ contains everything near $0$. The picture shows the interval $[0,2]$ cut out of the line with the trace of an open interval around $0$. For patching draw two formulas that meet, such as $x$ and $-x$ at $0$. In part (f) of the first theorem distances are used, recall balls in the margin. The proof of the patching theorem uses that continuity can be tested on closed sets, [[top.limits.closed-test]], which the reading *Which points does a set touch?* has shown.
2. **How many coordinates may an open set restrict?** **Exists:** `dev.top.built.product-map.all-coordinates`. 1 atoms.
   - *Answer:* A set of the base restricts finitely many, and every open set is a union of such sets. This is the only topology for which a map into a product is continuous exactly if all its coordinates are. A map out of a product is a different matter, because it can be continuous in each variable and still jump. Projections carry open sets to open sets, but closed sets not always to closed sets.
   - *Opening:* Send a number $t$ to the endless list $(t,t,t,\dots)$. Nothing could be more harmless. Now let the first entry be allowed an error of $1$, the second of $\frac12$, the third of $\frac13$, and so on. Around $(0,0,0,\dots)$ only one of these lists is left. If such a condition counted as open, the harmless map would not be continuous.
   - *Afterwards the reader can* describe the open sets of a finite and of an infinite product
   - *Afterwards the reader can* prove continuity of a map into a product by its coordinates
   - *Afterwards the reader can* decide whether a sequence in a product converges
   - *Afterwards the reader can* find a function that is continuous in each variable and not continuous
   - *Needs* [How few open sets does one have to name?](#without-distance): Bases and the topology that a family of sets generates.
   - *Needs* [When are two spaces the same?](#without-distance): Open maps and closed maps.
   - *Helped by* [What does a product know of its factors?](categories.md#uniqueness): The same property, that maps into a product are pairs of maps, in any category.
   - *Helped by* [What does a product receive, and what does it send?](groups.md#direct): A map into a product of spaces is continuous exactly if all its coordinates are. In the same way a map into $G \times H$ is a homomorphism exactly if both of its coordinates are.
   - *Leads to* [What does a product look like in twelve places?](categories.md#uniqueness): Products of groups, rings, spaces and orders have one description by the maps into them. For spaces this is a theorem, [[cat.families.rings-and-spaces]].
   - *Leads to* [Why are products of compact spaces compact?](#compact): With this topology every product of compact spaces is compact. With all products of open sets this fails.
   - *Leads to* [What does compactness mean for a distance?](#compact): The projection along a compact factor is a closed map, and this property characterises compact spaces.
   - *Leads to* [What is the Cantor space?](#recognise): The product of a countably infinite family of discrete spaces with two points.
   - *For the writer:* The words *universal property* belong here. The page calls the test for maps by this name and says that part (c) is the reason for the definition. A reader who knows products from a category meets them again and nothing is defined twice. The picture for the opening shows bars of length $1,\frac12,\frac13,\dots$ above the numbers $1,2,3,\dots$ and one horizontal line that has to fit into all of them. Draw also the function $xy/(x^2+y^2)$ by its values on lines through the origin. The part on sequences needs [[top.infinity.tail]]. Compactness is named only in the leads. Recall that in a Hausdorff space two different points have disjoint open sets around them, and quote that $(x,y)\mapsto xy$ is continuous on the plane. In the witness on closed projections leave out its last paragraph or mark it as a look ahead. The problems x.top.built.graph and x.top.built.diagonal close the page. The third part of the second one shows that the condition cannot be left out.
3. **How are points glued?** **Exists:** `dev.top.built.quotient-map.the-superfluous-point`. 3 atoms.
   - *Answer:* First the spaces are put side by side. A set is open if its part in each piece is open. Then points are set equal by an equivalence relation. A set of classes is open if the points behind it form an open set. Then a continuous map out of the glued space is a continuous map out of the old one that takes the same value at glued points. To recognise the result one looks for a continuous surjection that identifies the right points. From a compact space to a Hausdorff space nothing more has to be checked.
   - *Opening:* Glue the two ends of $[0,1]$ and you get a circle. The end $1$ seems superfluous, since it falls on $0$ anyway. But if one leaves it out first, nothing is glued at all and the interval $[0,1)$ remains, which is not a circle. The superfluous point carries the information that the other end is near.
   - *Afterwards the reader can* find the open sets of a quotient
   - *Afterwards the reader can* define a continuous map on a glued space, and say what has to be checked
   - *Afterwards the reader can* show that a glued space is homeomorphic to a familiar one
   - *Afterwards the reader can* say why a continuous surjection may fail to be a quotient map
   - *Needs* [What does a part of a space inherit?](#gluing-spaces): The circle and the pieces are subspaces.
   - *Needs* [When are two spaces the same?](#without-distance): Homeomorphisms, and the interval that is wound around the circle.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The torus is a product of two circles.
   - *Helped by* [How do the cosets form a group?](groups.md#quotient-group): Every equivalence relation on a space gives a space of classes. In a group the classes can be multiplied through their members only if they are the cosets of a normal subgroup.
   - *Helped by* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): A continuous map out of a glued space is a continuous map on the old space with equal values at glued points. In the same way a ring map out of $R/I$ is a ring map out of $R$ that sends $I$ to zero.
   - *Leads to* [What does it cost to force an agreement?](categories.md#gluing-cats): Quotients in any category, described by the maps out of them. For spaces this is a theorem, [[cat.coequalisers.spaces]].
   - *Leads to* [What can be lifted?](#coverings): The line lies over the circle like a spiral staircase, and above each point there is a copy of the integers.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): Above each point of the circle the points of the line form a torsor under the integers, as a coset does under its subgroup.
   - *Leads to* [What does an isomorphism keep?](groups.md#homs): A homomorphism of groups that is a bijection has an inverse that is a homomorphism. A continuous bijection can have an inverse that is not continuous: the numbers $t$ with $0 \le t < 1$, wound once around the circle, show it.
   - *For the writer:* The page tells first how quotients are recalled, equivalence relations and their classes in the margin. The words compact and Hausdorff are used only in part (b) of the recognition theorem. Say in one line each what they mean, that whenever open sets have the whole space as their union, finitely many of them already do, and that two different points have disjoint open sets around them. The closed interval is compact by [[ana.line.heine-borel]], which is quoted. The picture is the square with arrows on its sides, bent to a tube and closed to a ring. A second picture shows the line as a spiral above the circle. The proofs of the tests for maps out of disjoint unions and quotients can stand side by side, because they are the same argument. Three things are quoted. A continuous bijection from a compact space to a Hausdorff space is a homeomorphism, [[top.infinity.bijection]]. The reason is that closed parts of a compact space are compact, images of compact spaces are compact, and compact parts of a Hausdorff space are closed. A product of two compact spaces is compact. And shifts: say only that exactly one integer takes any point above a given one to any other, and that a set moved by a group in this way is called a torsor. That $[0,1)$ is not a circle follows because the circle is an image of a compact space, and the sets $[0,1-\frac1n)$ cover $[0,1)$ while finitely many of them do not.
4. **When do the orbits of a group form a good space?** *(tangent)* **Exists:** `dev.top.built.orbit-space.when-orbits-stay-apart`. 1 atoms.
   - *Answer:* The map to the space of orbits is always open. The orbits can be separated by open sets exactly if the pairs of points in one orbit form a closed set. For a finite group acting on a Hausdorff space this is always so. For an infinite group it can fail completely.
   - *Opening:* Call two real numbers equal if their difference is rational. There are uncountably many classes. But the space of classes has only two open sets, the empty one and the whole. Every continuous function from it to the real numbers is constant, and no open set tells one class from another.
   - *Afterwards the reader can* find the open sets of a space of orbits
   - *Afterwards the reader can* decide whether a space of orbits is a Hausdorff space
   - *Afterwards the reader can* find the continuous functions that do not change under a group
   - *Needs* [How are points glued?](#gluing-spaces): Quotient spaces.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): Closed sets of pairs.
   - *Needs* [When are there enough opens to tell points apart?](#opens): Hausdorff spaces.
   - *Needs* [Why are the fibres of an orbit map cosets?](groups.md#fibres): If a group acts on a space, the orbit of a point $x$ consists of all points $gx$. The space of orbits has one point for each orbit.
   - *Helped by* [What is a topology on a finite set?](#without-distance): The space of three orbits in the problem is described by a preorder.
   - *Leads to* [Where do coverings come from?](#coverings): If a group moves small neighbourhoods off themselves, the space of orbits is covered by the space. The theorem is [[top.coverings.free-quotient]].
   - *Leads to* [What is a point at infinity?](geometry.md#projective): The lines through the origin, each without the origin, are the orbits of the nonzero numbers on the nonzero vectors.
   - *For the writer:* Group actions and orbits are recalled in the margin, and that a Hausdorff space is one in which two different points have disjoint open sets around them. For the problem recall that $x\preceq y$ if every open set that contains $x$ contains $y$. That there are uncountably many classes in the opening follows because each class is countable, say it in half a sentence. The picture shows the plane $X\times X$ with the set of pairs in one orbit, for shifts by integers as parallel lines, and for rational shifts as lines that lie dense. The problem x.top.built.signs closes the page.
5. **What topology does a construction deserve?** **Exists:** `dev.top.built.initial.every-open-set-has-a-price`. 3 atoms.
   - *Answer:* The one that makes the test for maps true. If the new set comes with maps out of it, as a part or a product does, take the coarsest topology that makes these maps continuous. If it comes with maps into it, as a disjoint union or a quotient does, take the finest. In both cases no other topology on the set has the test. All topologies on a set form an order in which every family has a least upper and a greatest lower bound.
   - *Opening:* Parts, products, disjoint unions and quotients were defined by four different rules. In two of them there are as few open sets as possible, in the other two as many as possible. What decides which?
   - *Afterwards the reader can* say which topology a set deserves when maps out of it or into it are given
   - *Afterwards the reader can* prove that a topology is the only one with a given property of maps
   - *Afterwards the reader can* find the coarsest topology finer than two given ones, and the finest topology coarser than both
   - *Afterwards the reader can* turn a proof about maps in into a proof about maps out
   - *Needs* [What does a part of a space inherit?](#gluing-spaces): The first case of maps out of the new set.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The second case.
   - *Needs* [How are points glued?](#gluing-spaces): The two cases of maps into the new set.
   - *Needs* [How few open sets does one have to name?](#without-distance): The topology that a family of sets generates.
   - *Helped by* [What do maps to two points say?](#opens): Open sets are maps into the space with two points. With this the two halves of the page can be compared.
   - *Leads to* [Where has this been met before?](categories.md#adjoint-order): A function carries topologies forward and back, and each of the two operations undoes the other as far as possible. Such a pair is called a Galois connection.
   - *Leads to* [What does it mean for a family of maps to vary continuously?](#function-spaces): A set of maps gets its topology from the wish that families of maps can be tested.
   - *Leads to* [What does every closed family of sets share?](logic.md#order-laws): The operation that generates a topology from a family of sets is a closure, as generating a subgroup is. The topologies are the families that it does not change.
   - *Leads to* [Which lattices have a dimension?](algebra.md#lattices): The topologies on a set form a lattice, and so do the subspaces of a vector space. In dimension $n$ every maximal chain of subspaces has $n$ steps. For topologies this fails: on three points some maximal chains have $4$ steps and others $5$.
   - *For the writer:* The page has the form of a table with two columns, maps in and maps out, coarsest and finest. The proofs stand side by side, and the steps on uniqueness mirror each other. But the two are not dual in every respect. The final topology is given directly and the initial one has to be generated, because the final topology is an intersection of topologies, one for each map, and the initial one has to contain a union of topologies, which need not be a topology. Say this. It is the place to name duality. The older statements [[top.choice.map-in]] and [[top.choice.map-out]] are the cases of two maps. The page does not have to show them.
6. **How do gluing and matching work with spaces?** **Exists:** `dev.top.limits.pushout.factor.two-climbers`. 4 atoms.
   - *Answer:* Two spaces are glued along a third by a disjoint union followed by a quotient. Two maps into one space are matched by a product followed by a part. So all four constructions are used, and each of the two results has the property one expects, that maps which agree where they must are one map.
   - *Opening:* Take one disc and glue its whole boundary to a single point. You get a sphere. Take two discs and glue them along their boundary circles. You get a sphere again, with the circle as its equator. So a continuous map out of the sphere can be given in two ways, by one map that is constant on the boundary of a disc, or by two maps that agree there.
   - *Afterwards the reader can* form the space that results from gluing along a map, and define maps out of it
   - *Afterwards the reader can* form the space of matching pairs of two maps, and define maps into it
   - *Needs* [What does a part of a space inherit?](#gluing-spaces): The space of matching pairs is a part of a product.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The space of matching pairs is a part of a product.
   - *Needs* [How are points glued?](#gluing-spaces): Gluing along a map is a quotient of a disjoint union.
   - *Helped by* [What is glued along what?](categories.md#gluing-cats): Two spaces glued along a third are known by the maps out of them: two maps that agree on the seam are one map. This property makes sense in every category, and there the glued object is called a pushout.
   - *Leads to* [What is the group of a union?](#van-kampen): The loops of a glued space, from the loops of its pieces.
   - *Leads to* [What does a product over a common subgroup look like?](groups.md#trees): A homomorphism out of the product of two groups over a common subgroup is a pair of homomorphisms that agree on it. In the same way a continuous map out of two glued spaces is a pair of continuous maps that agree on the seam.
   - *Leads to* [How are all limits built from two?](categories.md#matching): A product followed by a part gives every limit in the sense of categories, not only the space of matching pairs.
   - *For the writer:* The proofs are short because everything has been proved before. The page can therefore spend its room on pictures, two discs and a sphere, a disc with its boundary drawn together, a strip glued to a disc. That the two results in the opening are spheres follows from the recognition theorem in *How are points glued?*. The disc is a closed part of a square, so it is compact, and so are two discs side by side. The two constructions of glued spaces and of matching pairs stand before the statements about them. A good drill is to write down the two maps. The space of matching pairs of a map with itself is the equivalence relation of the map, see [[top.limits.kernel-pair.underlying]].

<a id="convergence"></a>

### What replaces a sequence?

A net, which is a family of points whose stages are compared and not counted, or a filter, for example the collection of all sets in which a net finally stays. With nets and filters, what sequences say in metric spaces about closure, continuity and compactness holds in every space, and nearly with the same proofs. The proper filters that decide every set are the ultrafilters. A space is compact exactly if they all converge. If one also wants to say that a family settles down before one knows where, a topology is not enough, and one needs a uniform space.

*What belongs here.* A reading belongs if it says what convergence can see of a space. That sequences are not always enough, and how a filter is turned into a net, is told in *Open sets*. What compactness is good for has an inquiry of its own.

1. **What can sequences see?** **Exists:** `dev.top.filters.first-countable.a-lamp-for-every-number`. 1 atoms.
   - *Answer:* The whole topology, if each point has a countable local base. Then sequences find the closure of a set and test the continuity of a map. In other spaces they can miss a point that lies in the closure, and a function can respect the limits of all sequences without being continuous.
   - *Opening:* Take all functions from the real numbers to $\{0,1\}$ that have the value $1$ at only countably many places. Name any finitely many places. One of our functions has the value $1$ at all of them, so there it cannot be told from the constant function $1$. But no sequence of our functions converges to the constant function $1$ at every place. A sequence can only collect countably many countable sets.
   - *Afterwards the reader can* prove a statement on closures or continuity with sequences, and say where a countable local base is used
   - *Afterwards the reader can* show that sequences suffice in a given space, or find a set for which they do not
   - *Afterwards the reader can* show that a point of the closure is not the limit of a sequence
   - *Needs* [Which points does a set touch?](#without-distance): Closure, and closed sets.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The example lies in a product, and sequences in a product converge in each coordinate.
   - *Needs* [What do countable lists buy?](#opens): Countable local bases.
   - *Leads to* [What can be said with distances alone?](analysis.md#nearness): In metric spaces sequences also test whether a map is uniformly continuous, [[ana.near.sequences]].
   - *Leads to* [What can be added to a space to make it compact?](#compact): There is an infinite compact Hausdorff space with a countable dense set in which only the sequences that finally stand still converge.
   - *For the writer:* The proof has one idea, to choose one point from each set of a decreasing local base. The next reading but one repeats it with other stages, so set it out in steps that can be reused. Say in the margin that a union of countably many countable sets is countable and that the real numbers are not, [[top.trace.interval-uncountable]]. The picture shows the functions as rows of dots with finitely many places marked. Countable local bases are sufficient and not necessary, so say that a space without them may still be fine. The remark on filters and nets in the witness is a look ahead. The problem x.top.filters.two-topologies belongs after the reading on filters, because its first part needs them.
2. **What does a limit remember of a family?** **Exists:** `dev.top.filters.filters-suffice.close-enough`. 2 atoms.
   - *Answer:* Only which sets contain all values from some moment on, or all values close enough to a point. These sets form a filter, and all limits of calculus with a finite value are limits along suitable filters. Filters see the whole topology. A point lies in the closure of a set exactly if a proper filter that contains the set converges to it, a map is continuous exactly if it carries convergent filters to convergent ones with the right limits, and every proper filter has at most one limit exactly if the space is a Hausdorff space.
   - *Opening:* In calculus one learns a new definition for each kind of limit, for $n\to\infty$, for $t\to\infty$, for $t\to x$, for $t\to x$ from the right. How many definitions are there? Only one. What changes is the family of sets that count as "close enough".
   - *Afterwards the reader can* write a given notion of limit as the convergence of the image of a filter
   - *Afterwards the reader can* calculate with a base of a filter instead of the filter
   - *Afterwards the reader can* prove facts on closures, continuity and separation with filters
   - *Afterwards the reader can* decide whether a family of sets can be contained in a proper filter
   - *Needs* [What can sequences see?](#convergence): What is missing if one has only sequences.
   - *Needs* [What topology does a construction deserve?](#gluing-spaces): Convergence in an initial topology.
   - *Needs* [Which sets lie all around a point?](#without-distance): The neighbourhoods of a point.
   - *Needs* [When are there enough opens to tell points apart?](#opens): Hausdorff spaces.
   - *Helped by* [What replaces sequences when sequences are not enough?](#opens): Nets, and the way from a net to its filter and back.
   - *Leads to* [What do dense sets ask of a filter?](logic.md#forcing): In logic a filter consists of conditions. With a condition it contains every weaker one, and any two members have a common stronger one in it. If the conditions are the non-empty subsets of a set, smaller ones being stronger, these are its proper filters.
   - *Leads to* [What does any relation between two sets give?](categories.md#adjoint-order): To a set of points belongs the filter of all sets that contain it, and to a family of sets the points common to all. Both maps reverse inclusions. Every relation gives two such maps. Here it is "the point lies in the set".
   - *Leads to* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): The complements of the sets of a filter form an ideal in the ring of all subsets. There $S + T$ consists of the points in exactly one of them. In the quotient two subsets are equal if they agree on some member of the filter.
   - *For the writer:* The page begins with the four phrases of the definition of a filter base as a table, and asks the reader for a fifth. In parts (a) and (b) of [[top.filters.filters-suffice]] the filter of neighbourhoods is the key, since no point has to be chosen. Compare the proof with the one on sequences side by side. Of [[top.net.limits]] show only the first paragraph here, on filters. The second, on nets, belongs to the next reading. The problem x.top.filters.two-topologies closes the page.
3. **How does one converge without counting?** **Exists:** `dev.top.filters.nets-suffice.many-early-stages`. 2 atoms.
   - *Answer:* By stages of which any two have a common later one. The open sets around a point are such stages, and with them the proofs on closure, continuity and unique limits become proofs with nets. A net comes back near a point again and again exactly if a subnet converges to it. But a net can have infinitely many early stages, so a convergent net of numbers need not be bounded.
   - *Opening:* Let the numbers $2^{-n}$ be given for all integers $n$, the negative ones included. If $n$ grows, they converge to $0$. But among them are $2,4,8,16,\dots$ So a convergent family of numbers need not be bounded. Which step of the usual proof fails?
   - *Afterwards the reader can* check that a set of stages is directed
   - *Afterwards the reader can* turn a proof with sequences into a proof with nets
   - *Afterwards the reader can* find a subnet that converges to a given cluster point
   - *Afterwards the reader can* say which facts on sequences fail for nets, and why
   - *Needs* [What can sequences see?](#convergence): The proofs that are translated here.
   - *Needs* [What replaces sequences when sequences are not enough?](#opens): Nets and their filters.
   - *Leads to* [How are all limits built from two?](categories.md#matching): Let each stage carry a set, with compatible maps from later to earlier stages. The limit in the sense of categories, not of nets, consists of the families that match under these maps. An equaliser cuts it out of a product.
   - *Leads to* [Why is a topology needed?](fields.md#infinite-galois): The finite extensions inside an infinite one are the stages of a directed set.
   - *For the writer:* Show the proof of the first theorem next to the one for sequences, with the same step names, so that the reader sees that only the stages have changed. The problem x.top.filters.countable-stages closes the page. Its second part shows a directed set on which a net of real numbers converges only if it finally has the value of its limit. Recall how a filter gives a net, [[top.net.recover]], in one sentence.
4. **What is a sum without an order?** *(tangent)* **Exists:** `dev.top.filters.unordered-sums.no-first-term`. 2 atoms.
   - *Answer:* The limit of the net of all finite sums. It exists for real numbers exactly if the absolute values have bounded finite sums, and then at most countably many terms are different from zero. The integral is a limit of the same kind, with tagged partitions as stages.
   - *Opening:* Can uncountably many positive numbers have a finite sum? Never. If numbers that are not negative have a finite sum, all but countably many of them are zero.
   - *Afterwards the reader can* decide whether a family of real numbers has an unordered sum, and find it
   - *Afterwards the reader can* compare the unordered sum with the sum of a series
   - *Afterwards the reader can* describe the integral as a limit, with its set of stages
   - *Needs* [How does one converge without counting?](#convergence): Nets.
   - *Helped by* [Which areas can be calculated?](analysis.md#riemann-integral): Let $f \ge 0$ be continuous and never rise. The numbers $f(1), f(2), f(3), \dots$ have an unordered sum exactly if the areas under $f$ from $1$ to $n$ stay below a bound. So an area can decide whether a sum exists.
   - *Leads to* [What are the three theorems?](analysis.md#limit-integral): An unordered sum of nonnegative numbers is an integral for the measure that counts points.
   - *Leads to* [Why does the average of coins converge?](probability.md#averages-settle): Count heads as $1$ and tails as $-1$. The fourth power of the average of $n$ throws has expectation at most $\frac{3}{n^2}$, and these numbers have an unordered sum. So almost surely the fourth powers have one too, and the averages tend to $0$.
   - *For the writer:* The words series, absolutely convergent and rearrangement come from analysis and are recalled in the margin, with the facts that the harmonic series diverges and the alternating one converges. The picture shows the finite sets of indices as a branching order, with the path $\{1\},\{1,2\},\{1,2,3\},\dots$ that a series takes through it. For the integral the tags play no part in the order, so two different tagged partitions can each be later than the other. This is why antisymmetry is not demanded of stages.
5. **What if a filter decides about every set?** **Exists:** `dev.top.filters.compact-tests.every-set-decided`. 4 atoms.
   - *Answer:* If it is a proper filter, then no larger proper filter exists, and it is called an ultrafilter. In a compact space every ultrafilter converges, and this is what compactness means. In a compact Hausdorff space each has exactly one limit, and a map between two such spaces is continuous exactly if it commutes with these limits. Instead of subsequences one has subnets, since a sequence in a compact space need not have a convergent subsequence.
   - *Opening:* Give every bounded sequence of real numbers a limit, also $0,1,0,1,\dots$ A sequence that converges must keep its usual limit, and limits must respect sums and products. Can this be done? It can. But the limit of $0,1,0,1,\dots$ is then $0$ or $1$, and the shifted sequence $1,0,1,0,\dots$ gets the other value.
   - *Afterwards the reader can* prove that a filter is an ultrafilter by any of three tests
   - *Afterwards the reader can* extend a filter to an ultrafilter and use it to find a point
   - *Afterwards the reader can* pass between coverings, nets, filters and ultrafilters in questions on compactness
   - *Afterwards the reader can* say which statements on subsequences fail in a general compact space
   - *Needs* [What does a limit remember of a family?](#convergence): Filters, their images and their limits.
   - *Needs* [How does one converge without counting?](#convergence): Nets, subnets and cluster points.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The example is a product.
   - *Helped by* [Why are products of compact spaces compact?](#compact): Tychonoff's theorem, with one proof by ultrafilters.
   - *Leads to* [How does an ultraproduct prove it again?](logic.md#compactness): An ultrafilter also decides which statements are true for most factors of a product of structures.
   - *Leads to* [How does one calculate with them?](logic.md#nonstandard): Along an ultrafilter without finite sets each sequence of real numbers gives a hyperreal number. Sequences that agree on a set of the ultrafilter give the same one. For a bounded sequence the limit along the ultrafilter is the real number infinitely close to it.
   - *Leads to* [What can be added to a space to make it compact?](#compact): The ultrafilters on a set form a compact Hausdorff space themselves.
   - *For the writer:* Existence of ultrafilters uses Zorn's lemma, which is recalled in the margin with a link, [[grp.order.zorn]]. Tychonoff's theorem is quoted in the witness, and proved in the inquiry on compactness. The proof that a maximal filter splits unions is worth a comparison with the proof that a maximal ideal is prime. In [[top.filters.limit-map]] compactness and separation are existence and uniqueness of limits. Say in one sentence that the topology is determined by the operation that gives each ultrafilter its limit, with a link to [[cat.monads.compact]]. The problem x.top.filters.ultralimit closes the page and answers the opening.
6. **What does "equally close everywhere" mean without a distance?** *(tangent)* **Exists:** `dev.top.filters.extend.settling-down`. 4 atoms.
   - *Answer:* It means that sets of pairs are given, one for each degree of closeness, with three rules in place of the rules for a distance. With such a uniformity one can speak of uniformly continuous maps and of Cauchy filters. Each topological group has one, because two elements $x$ and $y$ can be compared by $x^{-1}y$. On a compact space every continuous map is uniformly continuous. A uniformly continuous map into a complete Hausdorff space extends from a dense part to the whole.
   - *Opening:* Does the sum $1!+2!+3!+4!+\cdots$ settle down? For the usual distance certainly not. But call two integers the closer, the larger the $k$ for which their difference is divisible by all of $1,2,\dots,k$. Any given number divides all late terms, so the partial sums get closer and closer to each other. Still there is no integer to which they converge. Something is missing among the integers.
   - *Afterwards the reader can* check the rules for a uniformity, and find its topology
   - *Afterwards the reader can* compare points of a topological group in the same way everywhere
   - *Afterwards the reader can* prove that a family settles down without knowing its limit
   - *Afterwards the reader can* extend a map from a dense part, and say what goes wrong without completeness
   - *Needs* [What does a limit remember of a family?](#convergence): Filters, on which both the definition and Cauchy filters rest.
   - *Needs* [What if a filter decides about every set?](#convergence): Compact spaces.
   - *Needs* [How few open sets does one have to name?](#without-distance): The topology of the progressions, in which the sum of factorials is studied.
   - *Helped by* [What can be said with distances alone?](analysis.md#nearness): Uniformly continuous maps between metric spaces.
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): If closeness is measured with powers of one prime $p$ only, filling the gaps gives the $p$-adic integers.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): Whether $y$ lies near $x$ in a group is decided by the one element that takes $x$ to $y$. It is $x^{-1}y$ if one multiplies on the right and $yx^{-1}$ if one multiplies on the left. So a torsor under a topological group is a uniform space too.
   - *Leads to* [What is a completion?](rings.md#completion): The completion of a ring adds a limit for each family that settles down.
   - *Leads to* [Can what is missing be added?](analysis.md#nearness): The completion of a metric space, with the same description by maps out of it.
   - *Helped by* [What can be said with distances alone?](analysis.md#nearness): A map between metric spaces is uniformly continuous if for each $\varepsilon$ one $\delta$ serves at all points. Without a distance, sets of pairs of close points take the place of $\varepsilon$ and $\delta$.
   - *Leads to* [What is a $p$-adic number?](numbers.md#hasse): Call two integers close if their difference is divisible by a high power of one prime $p$. Then some sequences of integers settle down and have no integer as limit. If one adds the missing limits, one gets the $p$-adic integers.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): In a torsor under a group exactly one element of the group takes a point $x$ to a point $y$. If the group is topological, call $x$ and $y$ close if this element is near the identity. So every such torsor is a uniform space.
   - *Leads to* [What is a completion?](rings.md#completion): Call two elements of a commutative ring close if their difference lies in a high power of an ideal. The completion adds limits for the sequences that settle down in this sense. For integers and the ideal $(10)$, the last digits settle one after another.
   - *Leads to* [Can what is missing be added?](analysis.md#nearness): The completion of a metric space is known by the maps out of it: a uniformly continuous map into a complete space extends to it in exactly one way. For uniform spaces this is true as well, if the target is also a Hausdorff space.
   - *For the writer:* Two spaces can be homeomorphic and only one of them complete, as the line and an open interval show, [[top.nearness.squeeze]]. So the words of this page do not belong to the topology. The picture shows the square $X\times X$ with a strip around the diagonal, for the line and for the group of the circle. In the witness the space from the first reading comes back, and the two pages should use the same letters. Name the pattern of the last theorem, that a uniformly continuous map into a complete Hausdorff space is the same on the whole as on the dense part. The problem x.top.filters.factorials closes the page and answers the opening.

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
   - *Needs, traced:* [Which spaces have function spaces?](categories.md#functions-objects)
2. **What lies in one piece without a path?** 7 atoms.
   - *Needs, traced:* [What are the images of an interval?](#connected) · [When are there enough opens to tell points apart?](#opens)
3. **What are the pieces of a space?** 8 atoms.
4. **What are the images of an interval?** *(tangent)* 8 atoms.
   - *Needs, traced:* [What does a map to two colours detect?](#connected) · [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps)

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
   - *Needs, traced:* [Which spaces have function spaces?](categories.md#functions-objects)
2. **When must a sequence of functions have a convergent subsequence?** 4 atoms.
   - *Needs, traced:* [Can polynomials imitate every function?](analysis.md#function-limits) · [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps)

<a id="baire"></a>

### What does completeness force to exist?

1. **Why can small sets not fill a complete space?** 8 atoms.
2. **What exists because most things are like it?** 3 atoms.
   - *Needs, traced:* [Can polynomials imitate every function?](analysis.md#function-limits) · [When must a sequence of functions have a convergent subsequence?](#function-spaces) · [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps) · [How can one see whether an infinite sum has a value?](analysis.md#series)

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
   - *Needs, traced:* [What does an isomorphism keep?](groups.md#homs) · [How does one measure the angle along a path?](#loops-first)
2. **What if the overlap is in two pieces?** 4 atoms.
   - *Needs, traced:* [What does an isomorphism keep?](groups.md#homs) · [How does one measure the angle along a path?](#loops-first) · [What is the group of a union?](#van-kampen)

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
   - *Needs, traced:* [What does inclusion and exclusion undo?](combinatorics.md#count-first) · [What is the sign of a permutation?](groups.md#cycles) · [What is a face?](geometry.md#polytopes)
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

Near each point there are solutions, and two of them differ by a section of a sheaf of abelian groups. Where three sets of a cover meet, these differences satisfy one rule, $f_{ij}+f_{jk}=f_{ik}$. Corrections of the local solutions change them in a known way, and what no correction can remove is a class in the first cohomology group of the cover. There is a solution everywhere exactly if this class is zero. Every class occurs for some problem. Which corrections are allowed decides everything: with whole numbers a circle has an obstruction, with continuous real functions no metric space has one.

*What belongs here.* A reading belongs if it puts together local solutions of one problem, or says why this fails. How spaces themselves are glued belongs to *New spaces from old*. Differences on a graph belong to *What a graph can mean*; here they are one case. Choices of representatives in a group belong to *What a choice leaves behind*. Cohomology in higher degrees belongs to *How can algebra count holes?* and to its successors.

1. **Which properties can be checked near each point?** **Exists:** `dev.top.sheaves.sheaf.near-each-point`. 2 atoms.
   - *Answer:* Those for which local pieces that agree on the overlaps always come from exactly one whole. A rule that gives each open set its functions of some kind, with restrictions, and has this property, is a sheaf. A section of a sheaf is known from its germs. A map of sheaves is called surjective if every section is an image near each point. A rule without the property can be repaired: take all families of germs that near each point come from one section.
   - *Opening:* Take the function $x$ on the interval from $-n$ to $n$, for $n=1,2,3,\ldots$. Each of these functions is bounded, and any two agree where both are defined. Put them together, and the result is not bounded. With *continuous* instead of *bounded* this cannot happen. What is the difference between the two words?
   - *Afterwards the reader can* decide whether a rule for functions can be glued, and say whether existence or uniqueness fails
   - *Afterwards the reader can* prove an equation between sections from their germs
   - *Afterwards the reader can* repair a rule that cannot be glued
   - *Needs* [What does a part of a space inherit?](#gluing-spaces): Continuous functions on open pieces that agree on the overlaps are glued to one.
   - *Leads to* [Which properties can be checked at each point?](rings.md#local): For modules over a commutative ring one asks the same question, with prime ideals as points. Some properties can be checked at every prime ideal and others cannot.
   - *Leads to* [What is an affine scheme?](geometry.md#schemes): The fractions of a commutative ring are glued by the same rule, and then every commutative ring is the ring of sections over the whole of its spectrum. These behave like functions, but a section that is not zero can have the value zero at every point.
   - *Leads to* [Where is the best solution simply the first one?](categories.md#best-solution): The repaired rule is a best solution. Every map to a sheaf goes through it in exactly one way.
   - *For the writer:* The wrong turn: to be safe, use only conditions at single points. On the plane without $0$ let $P(U)$ be the functions $e^f$ with $f$ continuous on $U$. Is this a condition near each point? The function $z$ has this form near every point, but not on the whole. Existence of the glued section fails, and uniqueness does not. Do not prove here that $z$ has no logarithm; announce it, the next reading does it. Use continuous functions, so that nobody needs complex analysis. The group operation in $P$ is multiplication. Constant functions on two separate intervals are the second example, for the constant sheaf: say why *constant* fails and *locally constant* does not. If finitely many pieces are bounded, so is the whole; say why the opening needs infinitely many. The empty set: over it a sheaf has exactly one section. Say it in the margin. Germ, stalk and section are defined only inside the definition of a sheaf; the page must define them in its own words.
2. **Where is surjectivity lost?** **Exists:** `dev.top.sheaves.exact.around-the-lamp`. 2 atoms.
   - *Answer:* Between near and everywhere. If each section of $H$ comes near each point from a section of $G$, choose such lifts on the sets of a cover. Their differences lie in the kernel $F$ and form a cocycle. The section comes from a section of $G$ on the whole space exactly if this cocycle is a difference of sections of $F$.
   - *Opening:* Give each place around a lamp its direction in degrees, so that the number does not jump between places that are close to each other. Three friends share the work. Each takes a little more than a third of the way around and writes a number at each place there, without a jump. The first and the second agree at the places they share, and so do the second and the third. The third and the first differ by $360$. Which of them has made a mistake?
   - *Afterwards the reader can* compute the differences of local lifts and test the cocycle rule
   - *Afterwards the reader can* change local lifts and say what remains
   - *Afterwards the reader can* show that the function $z$ on the plane without the origin has no continuous logarithm
   - *Needs* [Which properties can be checked near each point?](#sheaves): Sheaves, stalks, and surjective maps between sheaves.
   - *Needs* [When may an argument pass from the quotient to the group?](groups.md#quotient-group): Two lifts of the same element differ by an element of the kernel.
   - *Helped by* [When do differences come from heights?](combinatorics.md#graph-means): The same test, with the edges of a graph in place of the overlaps.
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): Cover a finite graph without loops or double edges by the stars of its vertices. Then the cocycles with values in an abelian group are the differences on the graph, and the differences that come from heights are those that can be corrected away. This is a theorem, proved in the reading on patterns of overlaps.
   - *Leads to* [What do functions with given zeros and poles look like?](analysis.md#continuation): For holomorphic functions without zeros the same three sectors show that $z$ has no holomorphic logarithm. On a disc every such function has one.
   - *Leads to* [How does one measure the angle along a path?](#loops-first): Along a path the angle can be followed without a jump, and after a closed path it has changed by a whole number of turns. Here an angle belongs to a place and not to a moment, and one compares fixed local angles.
   - *For the writer:* The wrong turn: the third friend subtracts $360$. Now the first and the third agree, and the second and the third do not. Let the reader look for the best corrections: whole turns $n_0,n_1,n_2$ change the three differences by $n_1-n_0$, $n_2-n_1$, $n_2-n_0$, and $c_{01}+c_{12}-c_{02}$ stays $-1$. It breaks when one adds the three changes. The numbers $0,0,-1$ break no rule, because no place belongs to all three friends; say this before the rule for three sets is stated. Three open sectors of the angles $(-75,75)$, $(45,195)$, $(165,315)$ with overlaps $(45,75)$, $(165,195)$, $(285,315)$ and no common point. In the theorem the cover is finite and the section has lifts on its sets. Surjectivity near each point gives only some cover, perhaps an infinite one. Say so, and say what is assumed. In the margin: a space is connected if every locally constant function on it is constant, and arcs are connected. The definition of the groups uses all degrees; the page needs only $H^0$ and $H^1$ and should define only these. Prove the continuous case on the page: the continuous functions to $\mathbb R$, to the circle, and the kernel $\mathbb Z$. The exponential sequence for holomorphic functions is quoted, for readers who know complex analysis.
3. **What do all local solutions together make?** **Exists:** `dev.top.choices.classes.paper-rings`. 2 atoms.
   - *Answer:* A torsor under the sheaf of their differences: near each point there are solutions, and any two differ by exactly one section. Torsors with solutions on the sets of a finite cover are the same, up to isomorphism, as classes in its first cohomology group. The class is zero exactly if there is a solution on the whole. Every cocycle belongs to such a problem.
   - *Opening:* Cut a paper ring into three strips and glue them again. At each of the three joints you may glue the strip as it was or turned over. Turned over means that the upper side is glued to the lower side. That makes eight ways. Now you may also turn over whole strips before gluing. Count two ways as the same if one becomes the other in this manner. How many are left?
   - *Afterwards the reader can* recognise the solutions of a problem as a torsor and say under which sheaf
   - *Afterwards the reader can* build a problem that has a given cocycle
   - *Afterwards the reader can* decide with a cocycle whether two such problems are isomorphic
   - *Needs* [Where is surjectivity lost?](#sheaves): Cocycles, corrections and classes.
   - *Needs* [What can one do with points when none of them is zero?](geometry.md#affine): A set in which one can only take differences.
   - *Leads to* [Which tables of errors come from a group?](groups.md#cocycle): There too every table that passes one test comes from an object, and one builds the object from the table. The test there has three factors of a group and here three sets of a cover. The two theorems have the same form, and neither is a case of the other.
   - *Leads to* [How is a twist measured?](#bundles): Families of vector spaces are glued from matrices with the same rule. For dimension one this is the theorem here. For higher dimension the matrices do not commute, and the classes are only a set.
   - *Leads to* [Why is there no preferred square root of minus one?](fields.md#places-for-a-field): There a finite group acts on the choices without a preferred one. Over a space the choices move with the point, and going around can exchange them.
   - *For the writer:* The wrong turn: a number other than $1$ at a joint means a twist. Glue three strips with stretching factors $1,1,2$. With constant corrections this cannot be undone. But a strip can be stretched more and more from one end to the other, with factors that go continuously from $1$ to $2$, and then all joints fit. It breaks at the words *which corrections are allowed*, that is, at the sheaf. So a problem has two parts, the local solutions and the sheaf of their differences. Problem: x.top.choices.roots, on roots of a power on the circle. In the opening an even number of turned joints gives the plain ring and an odd number the Möbius strip; turning over one strip changes two joints. So two are left. A local solution is the choice of an upper side on a part of the ring, and the sheaf is that of the signs. The construction in the proof uses families with $s_i-s_j=f_{ij}$, while the choices satisfy $t_j-t_i=f_{ij}$; warn the reader. Forget here how a ring lies in space: a ring with two half turns lies there differently. Show the construction of the torsor from the cocycle as families $(s_i)$ with given differences. In the proof the isomorphism is glued too, so the definition of a sheaf is used three times. Of the theorem on line bundles show (a) as a case and quote (b).
4. **When is there nothing to obstruct?** 4 atoms.
   - *Answer:* When one may take averages. For continuous real functions on a metric space and a finite cover there are weights that add up to one, each of them zero near every point outside its set. The weighted average of the differences is a correction, so every class is zero. The same calculation works for fractions, with multiples of the denominators as weights. The average must again be a section. For whole numbers, signs and constant real numbers it is not one, since the weights are not constant. Then there can be an obstruction, but there need not be one.
   - *Opening:* The third friend's numbers are greater by $360$ than those of the first where both have written some. Now the first changes his numbers: nothing where the second has written too, then more and more, and by the full $360$ where the third has written. Nothing jumps, and all three agree. On what? Is it still the direction?
   - *Afterwards the reader can* write down a correction as a weighted average
   - *Afterwards the reader can* say for which sheaves this is allowed and for which it is not
   - *Afterwards the reader can* reduce a problem with continuous functions to one with signs or whole numbers
   - *Needs* [What do all local solutions together make?](#sheaves): Classes, and that the sheaf of corrections matters.
   - *Needs* [Where is surjectivity lost?](#sheaves): The circle has a class with whole numbers that is not zero.
   - *Leads to* [Why do coprime orders always split?](groups.md#cocycle): There too an average removes the error, over the elements of a finite group, and one has to be able to divide by their number. The two proofs have the same form.
   - *Leads to* [What do open sets mean?](rings.md#spectrum): That finitely many elements have a combination equal to $1$ means that the sets where one may divide by them cover the spectrum.
   - *For the writer:* The wrong turn: average the differences, and hope for whole numbers. The averages $g_i=\sum_k\chi_kf_{ki}$ have the right differences but are not whole. It breaks at $\chi_k$. And yet nothing is lost: modulo $1$ the $g_i$ agree, and together they are the map to the circle that has this class. So every class with whole numbers comes from a map to the circle. Show the fractions inside $\mathbb Q$, without the spectrum. Allowed are denominators that are powers of $6$, of $10$ and of $15$. No two of these numbers are coprime, but $6+10-15=1$. For $s_{12}=-\frac1{15}$, $s_{23}=-\frac1{30}$, $s_{13}=-\frac1{10}$ the average with the weights $6,10,-15$ gives $g_1=-\frac56$, $g_2=-\frac9{10}$, $g_3=-\frac{14}{15}$. The general theorem is linked, and the signs become a problem. The contrast is the problem x.top.choices.missing-point: on the plane without the origin the theorem does not apply, since no combination of positive powers of $x$ and $y$ is $1$, and one sees from its two negative exponents that $\frac1{xy}$ is not a difference. For the page do the case of degree one only. The weights are constructed from distances; the distance to the complement alone is not enough, since a weight has to be zero near the border. That distances are continuous goes in the margin. State that the cover is finite. The friends' corrections with continuous functions are no longer directions. They have agreed on a continuous function with the values that the first two had, and its remainder modulo $360$ is a map to the circle that can be deformed to a constant one.
5. **What does the pattern of the overlaps know?** 3 atoms.
   - *Answer:* If the values are constants, and every set of the cover and every intersection is connected or empty, then the pattern alone decides: the group is that of a simplicial complex, and for the stars of a graph it consists of differences modulo heights. In general the group depends on the cover. A finer cover sees at least as much, and nothing is forgotten.
   - *Opening:* Here is a drawing of three bars that seem to form a triangle and cannot. Cover two of its corners with your hands. What is left is a perfectly good picture of a corner, and this is so for each of the three. Any two neighbouring corners fit together as well. Put your finger on the place where the drawing is wrong.
   - *Afterwards the reader can* compute the first cohomology group of a cover with constants from a drawing of its overlaps
   - *Afterwards the reader can* say what a cover cannot see
   - *Afterwards the reader can* decide whether pieces of a drawing are a picture of one object
   - *Needs* [What do all local solutions together make?](#sheaves): A class is a problem, and whether it has a solution does not depend on a cover.
   - *Needs* [When is there nothing to obstruct?](#sheaves): Which corrections are allowed decides whether there is an obstruction.
   - *Needs* [When do differences come from heights?](combinatorics.md#graph-means): Differences on a graph and heights.
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): Differences on a graph are the cocycles for the cover by the stars of the vertices. For a connected graph with $n$ vertices and $e$ edges the group consists of lists of $e-n+1$ elements.
   - *Leads to* [Why does the count not depend on the triangles?](#homology): The pattern of a cover with connected intersections still depends on the cover. When the homology of the pattern depends only on the space is a theorem of that inquiry.
   - *For the writer:* The wrong turn: the group belongs to the space, so any cover will do. Cover the circle by one set: the group is $0$. Cover it by two arcs: they overlap in two places. Count the overlap once, and the pattern is one edge and the group $0$, as for two overlapping intervals. But a locally constant function on two separate arcs is two numbers, and the group is $\mathbb Z$. It breaks where the overlap falls into two parts. One set sees nothing for another reason: it allows only problems that already have a solution on the whole circle. Problems: x.top.choices.impossible-figure and x.top.sheaves.twisted. The impossible triangle is due to Penrose, and so is this use of cohomology (Structural Topology 17, 1991, 11–16). The distances from the eye are positive numbers with multiplication, so the reader has to translate sums into products. Draw your own triangle. The proof that finer covers forget nothing is one sentence with torsors and a page without them. State the theorem at the end and fold its proof. The main line is triangle, pattern, graph. For the drawing take three pieces with the factors $d_{12}=d_{23}=d_{31}=2$, whose product is $8$ and not $1$. If the reader answers that the bars need not be straight, they are right, and the previous reading says so: with continuous corrections nothing is wrong. Of the theorem on the nerve only degree one is needed; the simplicial complex is then a graph with filled triangles. Do not presuppose simplicial cohomology.
6. **Does a choice without jumps respect products?** *(tangent)* 1 atoms.
   - *Answer:* Yes, if the kernel is discrete, the quotient is connected and the choice begins at the identity. The error of a product is a continuous function with values in a discrete set, so it never changes, and at the identity it is trivial. So an algebraic obstacle forbids a continuous choice.
   - *Opening:* There is no way to choose a square root for every complex number of absolute value $1$ that respects products, because $(-1)(-1)=1$. Someone asks only for a choice without a jump and does not care about products. Is that easier?
   - *Afterwards the reader can* show with one relation in a group that a map has no continuous section
   - *Afterwards the reader can* say which hypothesis fails if there is a continuous section that is not a homomorphism
   - *Needs* [What does a section fail by?](groups.md#cocycle): The error of a section.
   - *Needs* [What does a map to two colours detect?](#connected): A continuous map from a connected space to a discrete one is constant.
   - *Leads to* [What does a section fail by?](groups.md#cocycle): On that page the square root is treated by hand. Here the same argument is a theorem about topological groups.
   - *Leads to* [What can be lifted?](#coverings): A homomorphism with a discrete kernel is, under mild conditions, a covering. Whether it has a continuous section is then a question about loops, and here one relation answers it.
   - *For the writer:* The wrong turn: near $0$ a number modulo $1$ has a representative that depends continuously on it, so it has one everywhere. Look for the hypothesis that a counterexample must break: on $\mathbb R/\mathbb Z$ every section jumps. If the kernel is not discrete, the theorem is false: project $\mathbb R^2$ to the first coordinate and take $s(x)=(x,x^2)$.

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

## Shapes in data, in dimension three, and after suspending

Three subjects of a master's course that begin with homology.

<a id="persist"></a>

### Which holes in a cloud of points are real?

1. **What does it mean that a hole lasts?** 2 atoms.
   - *Needs, traced:* [What do Tor and Ext continue?](algebra.md#extensions-modules) · [Why has a boundary no boundary?](#homology) · [Which matrices are equivalent over the integers?](rings.md#pid-modules)
   - *Missing, statement:* A filtered finite complex has, over a field, a homology that splits into intervals in one way. The structure theorem over a principal ideal domain, read as a bar code.
   - *Missing, statement:* The bar codes of two functions on a finite complex are no further apart than the functions. Stability makes the picture usable for data with errors.

<a id="three-dim"></a>

### Along which surfaces does a three-dimensional space come apart?

1. **Why can every closed three-dimensional space be cut into two simple halves?** 1 atoms.
   - *Needs, traced:* [What do all the homotopy groups together know about a space?](#fibrations) · [How are local functions added up?](#functions-enough) · [How does a vector field move points?](#manifolds) · [What does a pass look like?](#morse)
   - *Missing, statement:* Every closed orientable triangulated three-manifold has a Heegaard splitting. The first general statement about three-manifolds.
2. **What are the prime pieces?** 0 atoms.
   - *Missing, statement:* Every closed orientable three-manifold is a connected sum of finitely many prime ones (Kneser), in one way up to order (Milnor). May have to be quoted in part.

<a id="suspend-for-ever"></a>

### What remains after suspending for ever?

1. **When do homotopy groups stop changing?** 1 atoms.
   - *Needs, traced:* [What do all the homotopy groups together know about a space?](#fibrations) · [Why does the count not depend on the triangles?](#homology)
   - *Missing, statement:* Freudenthal's suspension theorem. It makes the stable groups possible.
2. **What does cohomology know beyond its product?** 1 atoms.
   - *Needs, traced:* [How are holes computed from two halves?](#homology)
   - *Missing, statement:* The Steenrod squares: existence and the rules that determine them. They show that some maps of spheres are essential after every suspension.
