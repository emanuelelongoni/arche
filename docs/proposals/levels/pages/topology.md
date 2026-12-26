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
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): Let $S$ be a subset of a finite group that contains the identity. The sets that contain $xS$ are the neighbourhoods of $x$ in a topology exactly if $S$ is a subgroup. Its open sets are the unions of the cosets $xS$.
   - *Leads to* [Which properties can be checked near each point?](#sheaves): What a function does near a point, on some neighbourhood or other, is called its germ there.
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
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): Call a set of integers open if around each of its elements it contains a whole progression. If only steps that are powers of one prime $p$ are allowed, this is the $p$-adic topology. Completing the integers for it gives the $p$-adic integers.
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
   - *Leads to* [Where do the points go that run away?](#compact): From a compact space to a Hausdorff space a continuous bijection is always a homeomorphism.
   - *Leads to* [Can a space be painted in two colours so that nobody lives at a border?](#connected): A property that open sets can see is a way to prove that two spaces are different.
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
   - *Leads to* [Can a space be painted in two colours so that nobody lives at a border?](#connected): If a space is the union of two disjoint nonempty open pieces, a continuous map may take one value on the first and another on the second.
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
   - *Leads to* [What does it cost that every product of compact spaces is compact?](#compact): With this topology every product of compact spaces is compact. With all products of open sets this fails.
   - *Leads to* [Is a limit of solvable problems solvable?](#compact): The projection along a compact factor is a closed map, and this property characterises compact spaces.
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
   - *Leads to* [If I undo as well as possible, and then undo this as well as possible, am I back?](categories.md#adjoint-order): A function carries topologies forward and back. The topology carried back from $\sigma$ lies in $\tau$ exactly if $\sigma$ lies in the one carried forward from $\tau$. Such a pair is an adjunction between ordered sets, and its two sides are not alike.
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
   - *Helped by* [What is left of two things when they are glued along a third?](categories.md#gluing-cats): Two spaces glued along a third are known by the maps out of them: two maps that agree on the seam are one map. This property makes sense in every category, and there the glued object is called a pushout.
   - *Leads to* [What is the group of a union?](#van-kampen): The loops of a glued space, from the loops of its pieces.
   - *Leads to* [What does a product over a common subgroup look like?](groups.md#trees): A homomorphism out of the product of two groups over a common subgroup is a pair of homomorphisms that agree on it. In the same way a continuous map out of two glued spaces is a pair of continuous maps that agree on the seam.
   - *Leads to* [How many constructions are needed for all limits?](categories.md#matching): A product followed by a part gives every limit in the sense of categories, not only the space of matching pairs.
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
   - *Leads to* [How many new points does it take until every bounded sequence extends?](#compact): There is an infinite compact Hausdorff space with a countable dense set in which only the sequences that finally stand still converge.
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
   - *Leads to* [How many constructions are needed for all limits?](categories.md#matching): Let each stage carry a set, with compatible maps from later to earlier stages. The limit in the sense of categories, not of nets, consists of the families that match under these maps. An equaliser cuts it out of a product.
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
   - *Helped by* [What does it cost that every product of compact spaces is compact?](#compact): Tychonoff's theorem, with one proof by ultrafilters.
   - *Leads to* [How does an ultraproduct prove it again?](logic.md#compactness): An ultrafilter also decides which statements are true for most factors of a product of structures.
   - *Leads to* [How does one calculate with them?](logic.md#nonstandard): Along an ultrafilter without finite sets each sequence of real numbers gives a hyperreal number. Sequences that agree on a set of the ultrafilter give the same one. For a bounded sequence the limit along the ultrafilter is the real number infinitely close to it.
   - *Leads to* [How many new points does it take until every bounded sequence extends?](#compact): The ultrafilters on a set form a compact Hausdorff space themselves.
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
   - *Helped by* [What can be said with distances alone?](analysis.md#nearness): A map between metric spaces is uniformly continuous if for each $\varepsilon$ one $\delta$ serves at all points. Without a distance, sets of pairs of close points take the place of $\varepsilon$ and $\delta$.
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): Call two integers close if their difference is divisible by a high power of one prime $p$. Then some sequences of integers settle down and have no integer as limit. If one adds the missing limits, one gets the $p$-adic integers.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): In a torsor under a group exactly one element of the group takes a point $x$ to a point $y$. If the group is topological, call $x$ and $y$ close if this element is near the identity. So every such torsor is a uniform space.
   - *Leads to* [What is a completion?](rings.md#completion): Call two elements of a commutative ring close if their difference lies in a high power of an ideal. The completion adds limits for the sequences that settle down in this sense. For integers and the ideal $(10)$, the last digits settle one after another.
   - *Leads to* [Can what is missing be added?](analysis.md#nearness): The completion of a metric space is known by the maps out of it: a uniformly continuous map into a complete space extends to it in exactly one way. For uniform spaces this is true as well, if the target is also a Hausdorff space.
   - *For the writer:* Two spaces can be homeomorphic and only one of them complete, as the line and an open interval show, [[top.nearness.squeeze]]. So the words of this page do not belong to the topology. The picture shows the square $X\times X$ with a strip around the diagonal, for the line and for the group of the circle. In the witness the space from the first reading comes back, and the two pages should use the same letters. Name the pattern of the last theorem, that a uniformly continuous map into a complete Hausdorff space is the same on the whole as on the dense part. The problem x.top.filters.factorials closes the page and answers the opening.

<a id="compact"></a>

### What does compactness let one do?

Two things, and they are the same thing seen from two sides. What is known near each point becomes known for the whole space with one bound for all points. And closed conditions of which any finitely many can be met can all be met by one point, even if nobody can say which. In a space with a distance compactness means that nothing is missing and that finitely many balls of any given radius are enough. A space without it can sometimes be completed by new points, by a single one or by as many as there are ultrafilters.

*What belongs here.* A reading belongs if it uses the finite choice from a covering, or asks where a point goes that leaves every compact set. That limits of ultrafilters describe compact spaces is told in *Convergence without counting*. Compact sets of functions belong to the maps between two spaces, and the extension of functions from closed subsets belongs to the question whether there are enough functions.

1. **Is there one margin for all points?** 3 atoms.
   - *Answer:* In a compact space, yes. If a property holds for the empty set, passes to subsets and to unions of two sets, and holds for some open set around every point, then it holds for the whole space. This is an induction on the space, and only compact spaces have it. With a distance it gives one radius that serves at every point.
   - *Opening:* Give every $x>0$ in $[0,1]$ the numbers between $0$ and $2x$, and give $0$ the numbers below $\frac1{10}$. In its own set the point $\frac1{1000}$ has a margin of only $\frac1{1000}$, and the point $\frac1{1000000}$ has still less. No margin above $0$ seems to be good for all points. Yet everything closer than $\frac1{20}$ to any point you like lies together in one of the given sets. The point $0$ with its small interval has rescued all small numbers. Does something like this always happen?
   - *Afterwards the reader can* turn a statement of the form "every point has some" into "one is good for all", or say why this fails
   - *Afterwards the reader can* decide which properties of sets pass to subsets and to unions of two sets
   - *Afterwards the reader can* find the best margin for a covering of an interval
   - *Afterwards the reader can* prove that an infinite subset of a compact space accumulates somewhere
   - *Needs* [What if a filter decides about every set?](#convergence): The word compact in its general sense, for spaces with and without a distance.
   - *Needs* [What can be said with distances alone?](analysis.md#nearness): Balls, and what uniformly continuous means.
   - *Helped by* [What does a limit remember of a family?](#convergence): Filters contain with a set all larger ones, and with two sets their intersection. The families of this page contain with a set all smaller ones, and with two sets their union.
   - *Leads to* [Is a limit of solvable problems solvable?](#compact): The same induction proves that a closed condition with a compact unknown gives a closed condition on the parameter.
   - *Leads to* [Can an element be put together from fractions?](rings.md#spectrum): The prime ideals of a commutative ring with $1$ always form a compact space, by a theorem, ring.primary.spectrum-topology. There the reason is that a sum equal to $1$ has only finitely many terms.
   - *Leads to* [Why are area and slope inverse to each other?](analysis.md#riemann-integral): For a continuous function the sums over thinner and thinner strips come close to the area because one $\delta$ serves for the whole interval. That is the theorem on uniform continuity of this page.
   - *Leads to* [When is there a smallest closed set around every set?](algebra.md#two-orders): Induction on the natural numbers also says that a set with certain closure properties is everything. The two inductions are only alike.
   - *For the writer:* The margin of a point is the radius of the largest ball around it that lies in the chosen set. Begin by saying the word compact again in one sentence, that every covering by open sets has a finite part that covers, and keep filters out of the main text. Two wrong turns. The first is to take the least of all margins. They are infinitely many, and here their greatest lower bound is $0$. The second is better and still wrong. Choose finitely many of the sets that cover $[0,1]$, namely $U_0$ and $U_1$, and take the smaller of the margins $\frac1{10}$ and $1$ of the points $0$ and $1$. The number $\frac1{10}$ fails at $\frac1{20}$. A point near the end of a set is covered and has little room. The repair is to halve each ball, and this is Step 2 of the proof. Then take $0$ away with its interval. The set $U_1$ is now the whole space, so a common margin is still there. Take smaller sets instead, for $x$ the numbers between $\frac x2$ and $2x$. For $y<\delta$ the ball of radius $\delta$ around $y$ contains all numbers from $0$ to $y$, and no single set does. With $0$ and its interval put back, a common margin exists again. Say that the family of good sets is called an ideal of subsets. In the ring of all subsets of a set, with symmetric difference as sum and intersection as product, these are the ideals. Recall that a subset is compact as a space of its own. Separation of a point from a compact set in a Hausdorff space, known from *Open sets*, is a good second use, and the reader can write it again as an induction. The theorem on uniform continuity takes two lines after the theorem on margins. Picture, the unit interval with the triangle of the sets $U_x$ drawn above it, and a ribbon of width $\frac1{20}$ to each side. The problem x.top.finite.crowded closes the page, and part (b) of it is used again on the page about distances.
2. **Is a limit of solvable problems solvable?** 4 atoms.
   - *Answer:* If the unknown ranges over a compact space and the condition is closed, yes. The parameters for which a solution exists then form a closed set. If the unknown can run away, a limit of solvable problems may have no solution. Compact spaces are exactly the spaces of unknowns for which this never happens, whatever the space of parameters is.
   - *Opening:* The equation $ax=1$ can be solved for $a=\frac1{10}$, for $\frac1{100}$, for $\frac1{1000}$ and so on, but not for the limit $0$. Now allow only solutions from $-10$ to $10$, both ends included. Then $\frac1{10}$ is still good, and $\frac1{100}$ and $\frac1{1000}$ no longer are. The set of all good $a$ has become smaller, and it now contains all its limits. How can a prohibition bring about that nothing is lost at the limit?
   - *Afterwards the reader can* decide whether the parameters for which something exists form a closed set
   - *Afterwards the reader can* find what runs away when they do not
   - *Afterwards the reader can* prove that a strict inequality between continuous functions which holds for all points of a compact space survives a small change of the parameter
   - *Afterwards the reader can* show that the greatest value depends continuously on a parameter
   - *Needs* [Is there one margin for all points?](#compact): The induction on a compact space, which proves the tube lemma.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The topology of a product, and that projections need not carry closed sets to closed sets.
   - *Leads to* [What does it cost that every product of compact spaces is compact?](#compact): The second half of the page puts compactness into closed sets. In this form it chooses points.
   - *Leads to* [What do fibres and projections do?](geometry.md#varieties-dict): For equations with polynomials over an algebraically closed field projective space plays the part of the compact space, by a theorem, geo.varieties.complete. The two theorems are alike and neither follows from the other, since the closed sets are different.
   - *Leads to* [Is there a best one at all?](analysis.md#best-function): Among functions closed and bounded is not enough for compactness. A best answer may be missing, and to find one a weaker sense of convergence is used, in which bounded sequences have convergent subsequences again.
   - *Leads to* [When does a law of change fix the future?](analysis.md#contraction): There too a solution depends continuously on the data, for another reason.
   - *For the writer:* Let $a$ be the parameter, drawn horizontally, and $x$ the unknown, drawn vertically, and let $C$ be a closed set of pairs $(a,x)$. Its shadow is the set of all $a$ with some $x$ above. The atoms use other letters, and the page changes them to these. The reader has met the hole at $0$ on the page about products, so begin there in one sentence and refute no old claim again. The first attempt is by subsequences, and it is right for real parameters and $x$ in $[-10,10]$. In general it breaks, because a compact space can have a sequence without a convergent subsequence and a point of the closure need not be the limit of a sequence. The second attempt takes, for a parameter $a$ without a solution, an open rectangle around each $(a,x)$ that misses $C$, and then intersects infinitely many neighbourhoods of $a$. Only $a$ itself may be left. That is the wrong turn, and top.tube.puncture is its picture. Two neighbourhoods can be intersected, so the induction of the page before helps, and it gives the tube lemma. Here the lemma is needed for a whole compact space only. State it for open sets, and add at once the form with inequalities. From the form with open sets the theorem on shadows takes two lines. The proof by ultrafilters is a remark in the margin. The second half turns the question round. That compactness means that closed sets, any finitely many of which have a common point, have a common point, is recalled with a link to the page on ultrafilters and proved in two lines by complements. Speak of a nonempty family of closed sets. The proof that teaches most is the converse in top.compact.closed-projection. From a nonempty family $\mathcal F$ of closed sets, any finitely many of which have a common point, one builds a space of parameters. Its points are the points of $X$, each of them now open by itself, and one more point $\infty$, whose open sets are those that contain a finite intersection of sets of $\mathcal F$. So the old points have in general another topology here than as unknowns, and another one than on the later page about new points. The problem with the parameter $z$ is to find an unknown equal to $z$. Take the closure of all pairs $(z,z)$. Above $\infty$ it contains exactly the common points of all sets of $\mathcal F$. Prove this on the page. As an example take the sets of all $x\ge n$ on the line. Nothing lies above $\infty$, and if the parameter $z>0$ gets the name $a=\frac1z$ and the unknown keeps its own, the pairs $(z,z)$ become the right branch of the hyperbola $ax=1$, with $\infty$ in the place of $a=0$. Drills. For which $a$ is there a real $x$ with $x^2=a$, with $ax^2=1$, with $ax^2+x+1=0$? The first and the third set are closed although the unknown is not bounded, so the converse holds only for all conditions together. End with a table. "For some $x$" always keeps an open condition open, and "for all $x$" always keeps a closed one closed. If the unknown is compact, "for some" keeps closed conditions closed, and "for all" keeps open ones open. Picture, the hyperbola with light from above and the same curve cut off at the heights $10$ and $-10$. The problem x.top.finite.best-answer closes the page. Its last part says that a best answer varies continuously if it is always the only one.
3. **What does compactness mean for a distance?** 3 atoms.
   - *Answer:* That the space is complete and that, for every radius, it is a union of finitely many balls of this radius. This is the same as compactness, and the same as the existence of a convergent subsequence for every sequence. For subsets of a space of vectors of finite dimension it means closed and bounded. A normed space has a compact unit ball only if its dimension is finite.
   - *Opening:* How many balls of radius $1$ fit into a ball of radius $2.5$, if they may touch and not overlap? In our space fewer than sixteen, because $2.5^3$ is less than $16$. Now take the space of all sequences with a finite sum of squares. There infinitely many of them fit. Put one centre on every axis, that is, take the sequences with $\sqrt2$ at one place and $0$ elsewhere. Any two centres are at distance $2$, and $\sqrt2+1$ is less than $2.5$. So this ball is not small in the way a ball of our space is. What is the difference?
   - *Afterwards the reader can* pass between coverings, subsequences and finite nets of points
   - *Afterwards the reader can* decide whether a subset of $\mathbb R^n$ or of the space of sequences is compact
   - *Afterwards the reader can* explain why closed and bounded is enough in finite dimension and not in general
   - *Afterwards the reader can* prove that a map of a compact space into itself that keeps all distances reaches every point
   - *Needs* [Is there one margin for all points?](#compact): Coverings, and that an infinite subset of a compact space accumulates somewhere, which its last problem shows.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness): Completeness, and the closed subsets of a complete space.
   - *Needs* [When does a distance come from a length?](analysis.md#nearness): Norms, and that in finite dimension they all give the same limits.
   - *Leads to* [When must a sequence of functions have a convergent subsequence?](#function-spaces): Which sets of functions are small in this sense? A new condition is needed besides boundedness.
   - *Leads to* [Which operators are almost finite?](analysis.md#compact-operators): If the unit ball is not compact, one looks for linear maps that send it into a compact set.
   - *Leads to* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): For a symmetric matrix $T$ there is a unit vector $v$ for which the product of $Tv$ with $v$ is largest, because the unit sphere of $\mathbb R^n$ is compact. It is an eigenvector.
   - *Leads to* [How is a packing bounded from above?](geometry.md#packing): In finite dimension volume bounds the number of disjoint balls. How good is this bound?
   - *Leads to* [What is a straight path, and when is it shortest?](geometry.md#inside-surface): On a connected complete surface closed bounded sets are compact again, by a theorem of Hopf and Rinow, geo.riemannian.hopf-rinow, and shortest paths exist.
   - *For the writer:* The wrong turn is the rule from school that closed and bounded is enough. Try to choose a convergent subsequence from the centres of the opening. Each coordinate converges to $0$, and the centres keep their distance $2$ from each other. A second try is to demand that the directions become thinner. This is not enough either, as the box with edges $\frac1{\sqrt n}$ shows, while the box with edges $\frac1n$ is compact. The main proof is Step 3 of the first theorem, in which bad balls shrink to a point. The proof that teaches most is part (c) of the theorem on the unit ball. A finite net of the unit ball for the radius $\frac12$ gives one for every radius. Scale it and put it into itself again and again. Part (b) follows at once from ana.near.finite-dimension and ana.near.closed. For part (a) add that a box in $\mathbb R^n$ is a union of finitely many small boxes, so that bounded sets are totally bounded. That the space of sequences is complete is quoted. The volume of a ball of radius $r$ in space is $r^3$ times that of a ball of radius $1$. Picture, the large ball with small balls on three axes and a row of dots, and the box as bars of falling height. The problem x.top.compact.isometry closes the page, and x.top.compact.distance is a drill, with the hyperbola of an earlier page.
4. **What does it cost that every product of compact spaces is compact?** 4 atoms.
   - *Answer:* Exactly the axiom of choice. The theorem lets one pick an element from each of infinitely many nonempty sets, so it cannot be proved without the axiom. With the axiom it can be proved by looking at one coordinate at a time. Only coverings by sets that restrict one coordinate have to be tested, by a lemma of Alexander. The axiom is used twice, for a covering that is as large as possible and for a point in each factor.
   - *Opening:* From infinitely many pairs of shoes one can take all the left ones. From infinitely many pairs of socks nobody can say which to take. So let infinitely many nonempty sets be given, and no rule. Put into every set one additional point with a name. Now one list can be written down, the list of all the additional points. Call few sets open, so that each enlarged set is compact, and use the theorem that products of compact spaces are compact. Out comes a list of elements of the old sets. How can a theorem about open sets choose?
   - *Afterwards the reader can* test compactness on a subbase
   - *Afterwards the reader can* decide which ordered sets are compact
   - *Afterwards the reader can* name the two places where the proof of Tychonoff's theorem uses the axiom of choice, and show that it must use it
   - *Afterwards the reader can* explain why the theorem fails if every product of open sets is called open
   - *Needs* [Is a limit of solvable problems solvable?](#compact): Closed sets of which any finitely many have a common point.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The product topology and its subbase.
   - *Needs* [How few open sets does one have to name?](#without-distance): What it means that a family of sets generates a topology.
   - *Helped by* [What if a filter decides about every set?](#convergence): The last problem there proves the theorem with ultrafilters, and the two proofs can be laid side by side.
   - *Leads to* [If any finitely many wishes can be granted, can all?](#compact): What does one win if one has a compact space of all attempts?
   - *Leads to* [Which theorems of other fields are choice in disguise?](logic.md#choice): That every vector space has a basis also needs the axiom of choice. The theorem of this page is another statement of the same strength.
   - *Leads to* [What is a profinite group?](fields.md#infinite-galois): The automorphisms of an infinite Galois extension form a closed subset of a product of finite sets, so they form a compact space, by this theorem.
   - *Leads to* [Why do finiteness theorems become compactness?](numbers.md#adeles): A product of infinitely many spaces that are only locally compact is a different matter, and one has to restrict almost all coordinates.
   - *For the writer:* Tell the price first, since the opening asks for it. The reader knows the theorem from the last problem of the page on ultrafilters. Kelley's proof uses only the theorem and closed sets with common points. The enlarged set gets four open sets, the empty one, the additional point, the old set and the whole. So it is compact however large the old set is, and the old set is closed. Any new point with a name will do, for instance the set itself. Then ask where a proof of the theorem hides the choice, and give the proof without limits. The wrong turn there is to replace every open set of a covering by one of the sets that look at one coordinate and contain it. These are larger, and a finite part of the new covering says nothing about the old one. Alexander's lemma repairs this with a covering that is as large as it can be without a finite part. The whole space counts as the intersection of no sets of the subbase. Zorn's lemma is recalled in the margin. After the lemma the proof for products has four lines. Both uses of the axiom are marked. Say without proof, or leave out, that for factors that are Hausdorff spaces less than the full axiom suffices. That the theorem fails with all products of open sets is known from the page on ultrafilters. Picture, a row of columns, each with the old set as a cloud and the additional point above it, and a path along the upper points that dips into finitely many clouds. The page closes with top.finite.order as a proof that the reader writes. In an ordered set, coverings by rays are enough, and two rays suffice. The compactness of $[a,b]$ comes out once more, and for the rational numbers between $0$ and $1$ one sees a least upper bound that is missing.
5. **If any finitely many wishes can be granted, can all?** 3 atoms.
   - *Answer:* Yes, if the wishes are closed sets in a compact space. The art is to find this space. Often it is the space of all attempts, right or wrong, and each wish looks at finitely many places of an attempt. So an infinite graph can be coloured with $k$ colours if its finite parts can, and the plane can be tiled with finitely many kinds of tiles if every square can. In the other direction, what is impossible is already impossible for finitely many reasons.
   - *Opening:* Colour the points of the plane so that two points at distance exactly $1$ never have the same colour. Three colours are not enough, and seven points show it. Nobody has settled how many one needs. In 2018 a set of $1581$ points was found that shows that four are not enough either. Was it luck that a finite set does it? Could it have been that every finite set of points can be coloured with four colours and only the plane as a whole cannot?
   - *Afterwards the reader can* pass from every finite part to the whole by choosing a compact space of attempts
   - *Afterwards the reader can* read the same theorem backwards and find that an impossibility has a finite reason
   - *Afterwards the reader can* check that a wish is a closed set by naming the places it looks at
   - *Afterwards the reader can* show with an example what goes wrong with infinitely many colours or infinitely many kinds of tiles
   - *Needs* [Is a limit of solvable problems solvable?](#compact): Compactness said with closed sets.
   - *Needs* [What does it cost that every product of compact spaces is compact?](#compact): The space of all attempts is a product of finite sets.
   - *Needs* [How few colours keep neighbours apart?](combinatorics.md#graph-means): What it means to colour a graph.
   - *Leads to* [What is compactness, and what does it build?](logic.md#compactness): A set of sentences has a model if every finite part has one. The colouring theorem follows from this too, and the space of all complete theories is compact.
   - *Leads to* [What happens in infinite sets?](combinatorics.md#ramsey): From infinite sets back to finite ones, by the same kind of argument.
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): A polynomial with whole coefficients that has a zero modulo every power of a prime $p$ has a zero in the $p$-adic integers, because these form a compact space.
   - *Leads to* [How does one unsolvable question make others?](computation.md#no-procedure): That a finite set of tiles cannot tile the plane is seen on some square. But no procedure decides for every finite set of tiles whether it can.
   - *For the writer:* The wrong turn is to colour point after point, each time with a colour that is still allowed. An early choice can be wrong and show it only much later, and a good colouring of one finite set need not continue to a larger one. The smaller wrong turn is to forget compactness. Any finitely many of the wishes "larger than $n$" can be granted by a natural number, and all together cannot. The opening needs seven points and eleven segments, drawn as two pairs of triangles with a common corner. The proof that every finite set decides is the colouring theorem, and the finiteness of the number of colours is used at one place only, the compactness of the factors. The history has moved since 2018. In autumn 2026 a proof was announced that five colours are not enough either, so that only six and seven would remain, without a finite set that shows it. If this is confirmed, it suits the page better than the $1581$ points, because the theorem of the page says that such a finite set exists. Look up the state before writing and say only what is confirmed. Hall's theorem for finite sets is quoted from comb.order.hall in one sentence, that finitely many people with lists of candidates can all get different ones if any $m$ of them have at least $m$ candidates together. König's lemma, comb.ramsey.konig, is the case of a list and fits in the margin. That no procedure decides about tiles is quoted (Berger 1966). Picture, the seven points with their eleven segments, right beside the opening, and later a box of all colourings from which each edge cuts a piece. The problem x.top.finite.tiles closes the page.
6. **Where do the points go that run away?** 3 atoms.
   - *Answer:* To one new point, if one wants no more than one. If the result is to be a compact Hausdorff space, the open sets around it are forced. They are the complements of the compact subsets of the old space. For a Hausdorff space this works exactly if every point has a compact neighbourhood. A line becomes a circle, a plane becomes a sphere.
   - *Opening:* Solve $\varepsilon x^2-x+1=0$ for small $\varepsilon$. For $\varepsilon=0.01$ the solutions are about $1.01$ and $98.99$, for $\varepsilon=-0.01$ they are about $0.99$ and $-100.99$. The first one walks quietly through $1$. The second one jumps from the far right to the far left, and at $\varepsilon=0$ it is missing. Bend the line to a circle and add one point. Now it does not jump at all.
   - *Afterwards the reader can* find the space that arises from a given one by one new point
   - *Afterwards the reader can* decide whether a sequence tends to the new point, and which functions extend to it
   - *Afterwards the reader can* show that the new space has no other compact Hausdorff topology in which the old space keeps its own
   - *Afterwards the reader can* use that a continuous bijection from a compact space to a Hausdorff space is a homeomorphism
   - *Needs* [Is there one margin for all points?](#compact): The definition of compactness, and coverings.
   - *Needs* [When are there enough opens to tell points apart?](#opens): Hausdorff spaces, and that their compact subsets are closed.
   - *Needs* [When are two spaces the same?](#without-distance): Homeomorphisms, and continuous bijections that are none.
   - *Helped by* [Is a limit of solvable problems solvable?](#compact): There a point at infinity was added in order to test a space. The old points had in general another topology there.
   - *Helped by* [What is a point at infinity?](geometry.md#projective): In geometry the plane gets a whole line of new points, one for each direction.
   - *Leads to* [How many new points does it take until every bounded sequence extends?](#compact): Only functions with a limit extend to the new point. How many points does one need for the others?
   - *Leads to* [Can a part of a ring have a one of its own?](rings.md#first-rings): The continuous functions on the numbers $1,2,3,\dots$ with one new point are the convergent sequences, by part (e) of the theorem. Those with limit $0$ form a ring without a one.
   - *Leads to* [What does one complex coordinate force on a surface?](geometry.md#riemann-surfaces): The plane of complex numbers with one new point is the first compact surface on which one can calculate with one complex coordinate.
   - *Leads to* [How are points glued?](#gluing-spaces): A disc whose whole boundary is glued to one point is a sphere. The disc without its boundary, with one new point, is the same space.
   - *For the writer:* Find the definition before giving it. Suppose that the line lies in a compact Hausdorff space with one more point, and ask what an open set around this point must look like. Its complement is closed in a compact space, so it is compact. This is part (d) of the theorem, read as a discovery, and it teaches most. The first wrong turn is to add one point to the rational numbers. The space is compact, and the new point cannot be separated from any old one, since no interval of rational numbers lies in a compact set of rational numbers. The proof breaks where a compact neighbourhood of an old point is needed. The second wrong turn is that a sequence without a limit must tend to the new point. The sequence $0,1,0,3,0,5,\dots$ does not. The theorem on bijections is known from a problem on the page about the separation of points, and it is recalled with its proof in three lines. The reader may try $u=\frac1x$ in the opening and find the missing solution $u=0$. Ask then what to do in a space without such a formula. Say how the line is bent, by the projection of a circle from its top. Of the theorem on the sphere show parts (a) and (b), with the distance of the image of $1000$ from the pole, about $0.002$. Quote that the formula and its inverse are continuous. Picture, the line rolled up to a circle, with the second solution for $\varepsilon=\pm0.01$ on both sides of the top. The problem x.top.finite.what-becomes closes the page.
7. **How many new points does it take until every bounded sequence extends?** *(tangent)* 3 atoms.
   - *Answer:* At least as many as there are real numbers, and there is one largest way to add them. Around $1,2,3,\dots$ the largest compact Hausdorff space in which the numbers are dense is the space of all ultrafilters, and every bounded sequence extends to it. The space with one new point is the smallest. All others lie between the two. In the largest one a sequence converges only if it finally stands still.
   - *Opening:* Put one new point behind the numbers $1,2,3,\dots$ Then every convergent sequence of reals gets its limit as its value there. The sequence $0,1,0,1,\dots$ needs two new points, one behind the odd places and one behind the even ones. The last three digits of $n$, as $n$ runs through $1,2,3,\dots$, need a thousand. Is there a compact space in which every bounded sequence has a value at each new point and nothing jumps there? And can one still walk to its new points by a sequence of numbers?
   - *Afterwards the reader can* describe the neighbourhoods of an ultrafilter in the space of all ultrafilters
   - *Afterwards the reader can* extend a map from a discrete space to all ultrafilters by taking limits
   - *Afterwards the reader can* decide whether there is a continuous map between two compact spaces around the same dense discrete space that leaves its points fixed
   - *Afterwards the reader can* show that in an infinite compact space it can happen that only the sequences that finally stand still converge
   - *Needs* [Where do the points go that run away?](#compact): The space with one new point.
   - *Needs* [What if a filter decides about every set?](#convergence): Ultrafilters, and their limits in compact Hausdorff spaces.
   - *Leads to* [What do all functions together know about a space?](#functions-enough): For spaces that are not discrete one first has to know that there are enough continuous functions.
   - *Leads to* [How does one calculate with them?](logic.md#nonstandard): There each sequence of real numbers gives a hyperreal number. For a bounded sequence the limit along the ultrafilter is the real number infinitely close to it.
   - *Leads to* [What does a product know of its factors?](categories.md#uniqueness): The largest space is known by the maps out of it, as a product is known by the maps into it. This is part (c) of the theorem on ultrafilters. A further theorem, cat.monads.compact, says that compact Hausdorff spaces are nothing but sets with a suitable rule for the limits of ultrafilters.
   - *Leads to* [What is always larger?](logic.md#sizes): There are always more sets of things than things. The number of ultrafilters on the natural numbers is that of all families of sets of numbers, which is quoted. The proof here gives only as many as there are real numbers.
   - *For the writer:* The wrong turn is to add for each bounded sequence the points that it needs, one sequence after the other. The points added for one sequence may have to be split for the next, and no list of sequences takes care of all bounded ones. Ask then what a new point is after all splitting has been done. It is a decision about every set of places, and the reader has met such decisions. In the opening, that the places are counted from $1$ matters for the words odd and even. With three digits there are a thousand remainders, and each occurs infinitely often. Proof that teaches most, Steps 3 and 4 of the extension theorem. A map carries an ultrafilter to an ultrafilter, and compactness and separation give it exactly one limit. In top.finite.standing-still the new points are allowed as terms, and the pattern is to unite every second set. The number of new points needed can be shown without ultrafilters, for every compact Hausdorff space in which the numbers are dense, each of them open by itself. For each set $A$ of the family in x.top.finite.how-many extend the sequence that is $1$ on $A$ and $0$ elsewhere. Some new point has the value $1$, because the infinite set $A$ accumulates somewhere, and not at a number. New points at which different sequences of this kind have the value $1$ are different, since the product of two of them is $0$ at all but finitely many places. The exact number of ultrafilters is quoted, if it is said at all (Pospíšil 1937). Picture, three stages, the numbers with one point behind them, with two, with four, and arrows back from each stage to the one before. The problem x.top.finite.how-many closes the page.
8. **How does one name every point with yes and no?** *(tangent)* 3 atoms.
   - *Answer:* By an endless list of answers. In a nonempty compact space with a distance the questions can be chosen so that every list names one point, every point has at least one list, and close lists name close points. So every such space is a continuous image of one single space, that of all sequences of zeros and ones. If the lists are laid into an interval of time and the gaps are crossed in a straight line, one gets a curve that passes through every point of a square.
   - *Opening:* Write a time between $0$ and $1$ in base three, for example $\frac34=0.202020\dots$ If only the digits $0$ and $2$ occur, read them as no and yes. Write $1$ for yes and $0$ for no, deal them out in turn, to $x$ and to $y$, and read both in base two. At the time $\frac34$ one is at $x=0.111\dots=1$ and $y=0$. At $\frac14=0.020202\dots$ one is at the opposite corner. At $\frac13=0.0222\dots$ one is at $(\frac12,1)$ and at $\frac23=0.2000\dots$ at $(\frac12,0)$. In between there is no such time, so one walks straight from one to the other, and so in every gap. This walk has no jump and leaves out no point of the square.
   - *Afterwards the reader can* compute the place from the time, and a time from the place
   - *Afterwards the reader can* name the points of a compact metric space by lists of zeros and ones
   - *Afterwards the reader can* extend a continuous map from a closed set of times to a square to the whole interval
   - *Afterwards the reader can* find a point through which the curve passes twice
   - *Needs* [What does compactness mean for a distance?](#compact): Finitely many small sets cover the space, at every scale.
   - *Needs* [Is a limit of solvable problems solvable?](#compact): Shrinking closed sets have a common point.
   - *Helped by* [What happens if the digits go on to the left?](numbers.md#approximations): Numbers as lists of digits. There the lists go on to the left and each number has one list, here they go on to the right and some numbers have two.
   - *Leads to* [What is the Cantor space?](#recognise): The space of all lists of zeros and ones can be recognised by a few properties.
   - *Leads to* [What does self-similarity give?](dynamics.md#fractals): A compact set made of smaller copies of itself has addresses in as many letters as there are copies. The two constructions are alike. There the pieces are given and here they have to be found.
   - *Leads to* [Can a space be painted in two colours so that nobody lives at a border?](#connected): The curve cannot be one to one. A square stays in one piece if a point is removed, and an interval does not if the point is an inner one.
   - *Leads to* [What is a subshift?](dynamics.md#symbols): If the list records in which piece a point lies at each time, a map becomes the shift of the list by one place.
   - *For the writer:* The wrong turn is to think that points and lists are the same. The lists $1,0,0,0,\dots$ and $0,1,1,1,\dots$ give the same number $\frac12$. That no better naming avoids this is quoted. An interval cannot be cut into two disjoint nonempty closed pieces, and the space of lists can, while a continuous bijection from a compact space to a Hausdorff space is a homeomorphism, top.infinity.bijection. Join the two halves of the page by saying that dealing out the digits is cutting the square into four parts, with two answers at a time. The general theorem does the same with pieces of any shape. Recall in the margin that each number in $[0,1]$ has a list of digits in every base, and sometimes two. For countable products only the proof by the diagonal sequence is new. With Tychonoff's theorem part (b) would need no proof, but here no axiom of choice for uncountable families is used. In top.compact.cantor the first step takes a drawing, a square cut into four, each piece into four again, with the pieces named by two, then four digits. The proof that teaches most is the last one, that short gaps give short walks. The old proof with Tietze's theorem waits for the inquiry on functions. Of the continuity at a time $t$ in the closed set write out only the case that the set has points as close to $t$ as one likes on the right, and give the other cases a line each. Picture, two stages of the walk. The first has corners at the times $0,\frac13,\frac23,1$, the second at $0,\frac19,\frac29,\frac13,\frac23,\frac79,\frac89,1$ with the places $(0,0),(\frac12,\frac12),(0,\frac12),(\frac12,1),(\frac12,0),(1,\frac12),(\frac12,\frac12),(1,1)$. In the second stage the middle of the square is passed at $\frac19$, at $\frac12$ inside the long gap, and at $\frac89$. Mark the times $\frac14$ and $\frac34$ separately at $(0,1)$ and $(1,0)$. A drill asks for the place at the time $\frac1{13}$, which in base three is $0.002002\dots$ The halved digits are $0,0,1,0,0,1,\dots$ Dealt out in turn they give $x=0.010010\dots=\frac27$ and $y=0.001001\dots=\frac17$. The page closes with the task to find all times of the closed set at which one is in the middle of the square. There are four, $\frac19,\frac{11}{36},\frac{25}{36},\frac89$, because each of the two coordinates has two lists.

<a id="connected"></a>

### When is a space in one piece, and when can one walk across it?

A space with at least one point is in one piece if it cannot be painted in two colours, both of them used, so that every point has a neighbourhood in its own colour. If any two points of it are joined by a path, it is in one piece, but there are spaces in one piece that no path crosses. Where every point has a neighbourhood in which one can walk between any two points, the two properties are the same.

*What belongs here.* A reading belongs if it uses that a map which is constant near every point is constant on a space in one piece, or asks where this fails. Which spaces are images of an interval, and how a space is recognised by the points that cut it, is asked in *How is a familiar space recognised among strangers?* What loops see that single points do not belongs to *Loops and coverings*.

1. **Can a space be painted in two colours so that nobody lives at a border?** 3 atoms.
   - *Answer:* If both colours are to be used, only if it falls into two disjoint nonempty open parts. A space that is not empty and does not is called connected. A nonempty part of the line is connected exactly if it contains with two numbers all numbers between them, and the image of a connected space under a continuous map is connected.
   - *Opening:* Paint a positive fraction blue if its square is less than $2$, and red if its square is greater. No fraction is left over. So $1.41421356$ is blue and $1.41421357$ is red, and around each fraction there is a stretch, to both sides, in which all fractions have its own colour. Nobody lives at a border. Now paint all real numbers from $1$ to $2$, so that $1$ is blue, $2$ is red, and around each number there is a stretch, however short, of its own colour. Can it be done?
   - *Afterwards the reader can* decide whether a given subset of the line is connected
   - *Afterwards the reader can* show that a space is not connected by giving a continuous map onto two colours
   - *Afterwards the reader can* prove that a continuous real function on a connected space takes every value between two of its values
   - *Afterwards the reader can* prove that a countable metric space with at least two points is not connected
   - *Needs* [What is missing between the fractions?](analysis.md#line-gaps): Least upper bounds, and that the root of $2$ is not a fraction.
   - *Needs* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): No interval with more than one point is countable.
   - *Needs* [Which sets lie all around a point?](#without-distance): Open sets, neighbourhoods and continuous maps without a distance.
   - *Needs* [What does a part of a space inherit?](#gluing-spaces): The open sets of a part of a space.
   - *Helped by* [Why is no value skipped?](analysis.md#continuity): The theorem that a continuous function on an interval skips no value. Here it becomes a statement about all connected spaces.
   - *Leads to* [How many numbers have the square one?](rings.md#first-rings): For the continuous real functions on a space the equation $f^2=1$ has exactly two solutions if and only if the space is connected. That is a theorem, and x.ring.cancel.connected proves it.
   - *Leads to* [When can one get from every point to every other?](combinatorics.md#graph-means): A graph with at least one vertex is connected exactly if every map on its vertices that has the same value at neighbours is constant. Its space is connected exactly if the graph is. Both are theorems, comb.walks.connected and comb.walks.space.
   - *For the writer:* The wrong turn is to walk from $1$ to $2$ in small steps, since every point agrees with its neighbours. The stretches may become shorter and shorter, and the steps need not get past some number. Among the fractions this happens at the root of $2$. In the real numbers the point where the steps pile up exists, it has a colour, and its own stretch reaches back over the last steps. This is the proof of top.connected.intervals. The fractions $1,\frac43,\frac75,\frac{24}{17}$, each made from the last by $r\mapsto\frac{2r+2}{r+2}$, are all blue and climb without end. The page about parts of a space has already shown that the fractions fall apart at the root of $2$. So recall this in two sentences, and give the room to the real numbers. Prove it first for the interval from $1$ to $2$, and then read the proof again for any set. Define the topology on two colours, in which every subset is open, in the margin. Say that a connected space is not empty. The older atoms top.trace.connected and top.trace.test let the empty space pass, and the page corrects this in one sentence. The map $x\mapsto|x|$ shows that the inverse image of a connected set need not be connected. The problem x.top.connected.distances closes the page. It uses both theorems, and its last part is an instance of a border at a distance that does not occur.
2. **How many holes does it take to stop a walker?** 2 atoms.
   - *Answer:* On the line one hole is enough. In the plane countably many never are, even if every disc contains some of them. So a continuous function on the plane takes every value strictly between two of its values at uncountably many points.
   - *Opening:* Take out of the plane every point with two rational coordinates. No disc is left whole, however small. Can one still walk from $(\sqrt2,0)$ to $(0,\sqrt2)$? Yes, straight ahead. On the way $x+y=\sqrt2$, and the sum of two rational numbers is rational. That was luck. What about any two points that are left, and any other countable set of holes?
   - *Afterwards the reader can* show that two spaces are not homeomorphic by removing points
   - *Afterwards the reader can* prove that a set is path connected by offering more routes than there are obstacles
   - *Afterwards the reader can* conclude that a continuous function of two variables with only countably many zeros does not change its sign
   - *Needs* [Can a space be painted in two colours so that nobody lives at a border?](#connected): Connected spaces and their images, and the connected subsets of the line.
   - *Needs* [When are two spaces the same?](#without-distance): Homeomorphisms, walks, and that the line is not the plane, by one point that stands in the way.
   - *Needs* [What does a part of a space inherit?](#gluing-spaces): Two walks, one after the other, are a walk.
   - *Needs* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): No interval with more than one point is countable.
   - *Leads to* [Can a space be in one piece although one cannot walk across it?](#connected): A path connected space with at least one point is connected. The next page asks whether the converse holds.
   - *Leads to* [What are the interval, the line and the rationals?](#recognise): The points that can be removed without cutting a space help to recognise the interval.
   - *Leads to* [What can a turning number prove?](#loops-first): If one removes countably many points, both the plane and space stay in one piece. So removing points and counting pieces, as on this page, does not tell them apart. A loop around one removed point does, by a theorem, top.loops.plane-and-space.
   - *For the writer:* The first wrong turn says that every path meets a hole, because the holes are dense. Dense means that every disc contains a hole, and a path of two segments contains no disc. The page about spaces that are the same has shown that one point stops a walker on the line and not in the plane, and the reader has met the fan of routes there for two holes. So recall the difference of line and plane in one sentence. New are countably many holes, dense ones included, and part (b). The points called harmless in the problem at the end are close to those that are not gates on that page. The idea of the page is in the first two steps of the proof. One does not look for a path around the holes. One offers a route for each real number, and each hole spoils at most one. Picture, two points with a fan of routes of two segments and a dust of holes. In the plane as a landscape part (b) says that every height strictly between two others is reached at uncountably many places. That no continuous function on the plane is injective was known, and now one sees how far it is from injective. The problem x.top.connected.count-holes closes the page, and x.top.connected.few-zeros is a second one for a reader who knows derivatives. Uncountably many holes may stop a walker or not. A circle around the starting point does, and a segment beside it does not. Say so in a sentence. Say first that a path cannot change its colour on the way, and that a path connected space is not empty here, although the older atoms top.trace.paths and top.trace.forward let the empty space pass.
3. **Can a space be in one piece although one cannot walk across it?** 5 atoms.
   - *Answer:* Yes. The curve $y=\sin\frac1x$ for $0<x\le1$, together with the segment that it approaches, is connected, because a connected set stays connected if one adds points that it touches. No path leads from the segment to the curve, since in every short time after it leaves the segment it would have to reach both the height $1$ and the height $-1$.
   - *Opening:* Walk to the left along the curve $y=\sin\frac1x$. Between $x=0.02$ and $x=0.01$ it goes up and down about $8$ times, between $0.002$ and $0.001$ about $80$ times, and on the way to $0$ there is no last wave. Now add a wall, all points $(0,y)$ with $-1\le y\le1$. The curve for $0<x\le1$ is in one piece, so it has one colour, say blue. Can a point of the wall be red? No, for every disc around it contains points of the curve. So this is one piece. Now start on the wall and step onto the curve. Where do you go first?
   - *Afterwards the reader can* show that a space is connected by finding a connected part that touches all its points
   - *Afterwards the reader can* build connected spaces by unions and products
   - *Afterwards the reader can* prove that no path joins two given points, by two heights that it would have to reach in any short time
   - *Needs* [How many holes does it take to stop a walker?](#connected): Paths, and that a path connected space is connected.
   - *Needs* [Which points does a set touch?](#without-distance): The closure of a set.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The topology of a product.
   - *Leads to* [Is a space nothing but its pieces side by side?](#connected): The wall and the curve are one piece for colours and two for walkers. When do the two meanings agree?
   - *Leads to* [How strange can a continuum be?](#recognise): The curve with its wall is compact and connected, but no interval can be mapped onto it continuously, since the image would be path connected. Which spaces are images of $[0,1]$ is said by a theorem of Hahn and Mazurkiewicz.
   - *Leads to* [Where does a bounded solution end up?](dynamics.md#plane-flow): The points to which a solution of a differential equation returns again and again, as closely as one likes, form a connected set too, if the solution stays in a compact part of the domain. That is a theorem, ana.plane-flows.limit-sets, and its proof uses compactness.
   - *For the writer:* Call the union of curve and wall $K$ and take only this space. The statement top.trace.obstruction speaks about a larger set $F$ with all $x>0$, and $K$ lies in it, so there is no path in $K$ either. The wrong turn is to walk along the curve until the wall is reached. At which height does one arrive? A path from the wall to the curve has a last moment $s$ on the wall, since the times on the wall have a least upper bound, and by continuity it is one of them. Shortly after $s$ its height differs from the height at $s$ by less than $1$. But its first coordinate becomes positive and takes all small positive values, so it passes a point of height $1$ and a point of height $-1$, whose distance is $2$. Do this proof in full. The same argument excludes a path from any point of the wall to any point of the curve, and the page says so. That $K$ is connected follows from part (b) of top.connected.building, so do not tell the older proof of top.trace.whole. Of top.trace.close the page needs only that each point of the wall is touched. Leave out the last sentence of top.trace.curve, on continua. Then come to unions, which the last problem needs, and to products, with the picture of two slices. Picture, a small disc around a point of the wall in which the curve appears as infinitely many separate strokes. The older problem x.top.trace.wall is this page itself, so do not set it. The problem x.top.connected.one-wall-point closes the page.
4. **Is a space nothing but its pieces side by side?** 2 atoms.
   - *Answer:* Every point lies in a largest connected part, and these parts divide the space. But the space is their disjoint union only if each of them is open. This is so if every point has a path connected neighbourhood, and then two points lie in one piece exactly if a path joins them.
   - *Opening:* Three people stand at three different places. They may move, but no two may ever be at the same place. Call two arrangements of the same kind if one can be changed into the other. How many kinds are there? On a line there are six, one for each order. On a circular track there are two, since the order in which one meets them is kept. In a field there is only one. The arrangements are the points of a space, and we have counted its pieces. If we know the pieces, do we know the space?
   - *Afterwards the reader can* find the components of a space, and decide whether they are open
   - *Afterwards the reader can* count the components of an open set, by continuous functions without zeros whose signs tell the parts apart and by paths inside each part
   - *Afterwards the reader can* conclude in an open subset of $\mathbb R^n$ from connected to path connected
   - *Needs* [Can a space be in one piece although one cannot walk across it?](#connected): Unions of connected sets with a common point, and closures.
   - *Needs* [How many holes does it take to stop a walker?](#connected): One can walk around finitely many points of the plane.
   - *Needs* [What does a part of a space inherit?](#gluing-spaces): Walks can be joined, the points of a space fall into classes by walking, and what is open in an open part is open.
   - *Helped by* [How are points glued?](#gluing-spaces): The disjoint union of spaces.
   - *Leads to* [How far apart can two maps with the same derivative be?](analysis.md#best-linear): A function on an open set with derivative zero is constant on each piece. With several pieces there are several constants, and ana.linearise.false-zero is an example with two.
   - *Leads to* [Why has a boundary no boundary?](#homology): For a space built from triangles the classes of corners that are joined by edges are counted by the rank of a group, by a theorem, top.simplicial.components. That each piece of the space contains exactly one such class is an easy second step.
   - *Leads to* [What can be done with slides alone?](groups.md#gl): The real matrices of determinant $1$ form one piece, because each slide can be done gradually.
   - *Leads to* [What are the relations between crossings?](groups.md#braids): In the plane there is one piece. What is left to study are the ways after which the same places are taken again, perhaps by other people.
   - *For the writer:* Count on the line by hand, and prove that the answer is six with the signs of the three differences. The wrong turn is to paint each piece as one likes. For the numbers $0,1,\frac12,\frac13,\dots$ the pieces are the single points. Paint $0$ red and all others blue. Then every neighbourhood of $0$ contains blue points. The set $\{0\}$ is a piece and it is not open. The proof that teaches most is Step 3 for the components. The points that can be reached form an open set, and so do those that cannot. That the assumption is needed is shown by the curve with its wall. It is one component and two path components, the curve and the wall, and a point of the wall has no path connected neighbourhood, by the page before. Local connectedness is not mentioned. The word piece has had two meanings since that page. Say at the opening that there one counts by moving, that is, by paths, and that for these spaces both counts agree in the end. The classes by walking are known from the page about parts of a space. New are the classes by colours, and the comparison of the two. Prove the counts of the opening after the theorem, and for three people only. State as a tool that disjoint nonempty open path connected sets which fill a space are its components, Step 1 of the proof. On the line there are eight patterns of signs for the three differences, and two of them are impossible. For the circle turn everything so that the first person stands at $1$, and let the angles $0<b<c<2\pi$ of the other two in one order move straight. The product of complex numbers and the homeomorphism from an open interval to the circle without a point are recalled in the margin. In the plane one person walks while the others wait. The general numbers $n!$, $(n-1)!$ and $1$ are stated with a link to the proof. That an open subset of the line is a union of countably many disjoint open intervals is a drill. Permuting the names moves the $n!$ pieces for the line, and for any two pieces there is exactly one permutation that moves the first to the second. The problem x.top.connected.cubics closes the page. Recall for it that a real polynomial of odd degree has a real root, ana.cont.odd-degree, and that with a complex root it has the conjugate one too.
5. **Can countably many points hold together?** *(tangent)* 1 atoms.
   - *Answer:* Countably many points with a distance cannot, if there are at least two. Seen from one of them, some distance smaller than that of another point never occurs, and there the space falls apart. But the positive integers have a topology in which any two of them lie in disjoint open sets and which is connected. On it every continuous real function is constant.
   - *Opening:* Paint the positive integers in two colours by the following rule. Each number $a$ chooses a step $b$ that has no common factor with it, and $a$, $a+b$, $a+2b$ and so on all have the colour of $a$. Suppose that $7$ is blue and has chosen the step $10$, so $17$, $27$ and so on are blue. Suppose that $4$ is red and has chosen the step $15$, so $19$, $34$ and so on are red. These two rows never meet. What colour has $30$?
   - *Afterwards the reader can* check that a family of progressions is a base of a topology
   - *Afterwards the reader can* show that a space has no continuous real functions except the constant ones
   - *Afterwards the reader can* say what a space without a distance can do that a space with one cannot
   - *Needs* [Can a space be painted in two colours so that nobody lives at a border?](#connected): Colourings, and that countable metric spaces with at least two points are not connected.
   - *Needs* [How few open sets does one have to name?](#without-distance): Bases of a topology.
   - *Needs* [Which points does a set touch?](#without-distance): The closure of a set.
   - *Needs* [Which pairs of remainders occur?](rings.md#split-ring): Two conditions on remainders can be met together if the two steps have no common factor.
   - *Leads to* [How is a function made from open sets only?](#functions-enough): Here open sets separate any two points and continuous functions separate none. What must one ask of the open sets?
   - *Leads to* [Why is there no zero at one?](numbers.md#progressions): That every nonempty open set of this space contains a prime number says the same as Dirichlet's theorem on primes in progressions. The problem at the end proves that the two are equivalent.
   - *For the writer:* The blue numbers leave the remainder $2$ after division by $5$ and the red ones the remainder $4$, so the two rows do not meet. Yet $30$ cannot be painted. Its own step $e$ has no common factor with $30$, so none with $10$ and none with $15$. So among $30$, $30+e$, $30+2e$ and so on there is a number that ends in $7$, and it is blue, and one that leaves the remainder $4$ after division by $15$, and it is red. Let the reader find this. Then say that the rule of the game is a topology, in which a set is open if it contains with each number $a$ such a row. The wrong turn is to paint the even numbers blue and the odd ones red. If the steps are free this is allowed, and in the topology with all progressions as a base it is a colouring. Here $2$ must choose an odd step and has an odd number in its colour. The general proof replaces $30$ by a common multiple of the two steps. It shows more, that two nonempty open sets always have a common point in their closures, and from this it follows at once that a continuous map to any metric space is constant. The problem x.top.connected.primes-dense closes the page.
6. **What does a group gain from being in one piece?** *(tangent)* 2 atoms.
   - *Answer:* Small steps lead everywhere, since every neighbourhood of the neutral element generates the group. And a normal subgroup whose points stand apart commutes with every element, because a conjugate that moves continuously among separate points does not move at all.
   - *Opening:* The rotations that carry a cube to itself have a normal subgroup of four elements, the half turns about the three axes through the centres of its faces, and the rotation that does nothing. Now take all rotations of space around one point. Have they a finite normal subgroup with more than one element? One could look for a suitable solid, and never be sure. It can be decided without any solid, from two facts. This group is in one piece, and only the rotation that does nothing commutes with all others.
   - *Afterwards the reader can* prove a property of a connected group by checking it near the neutral element
   - *Afterwards the reader can* find every discrete normal subgroup of a connected group inside its centre
   - *Afterwards the reader can* show that a group with an open subgroup smaller than itself is not connected
   - *Needs* [Is a space nothing but its pieces side by side?](#connected): Components, that they are closed, and that a space crossed by paths is in one piece.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): The topology of a product, for a multiplication that is continuous in both factors.
   - *Needs* [How is normality tested without testing everything?](groups.md#quotient-group): Normal subgroups.
   - *Needs* [What does an orthogonal map look like?](linear.md#spectral): Rotations of space, each with an axis and an angle.
   - *Leads to* [How does a group come out of its velocities?](groups.md#at-the-identity): A connected group is generated by any neighbourhood of the neutral element. For groups of matrices one step along an exponential need not be enough, as grp.lie.false-surjective shows.
   - *Leads to* [How do coverings match subgroups?](#coverings): If a covering is a homomorphism between connected groups, its kernel is discrete, so by this page it lies in the centre.
   - *For the writer:* For rotations there is a short answer by pictures, and it is the first attempt. A rotation $n$ about a line $L$ is carried by $g$ into a rotation about the line $gL$, and there are infinitely many lines. Let the reader find this. Then ask what one could do in a group without a picture. What helped was that $gng^{-1}$ moves gradually with $g$. Among points that stand apart it cannot move at all. That is part (b), two lines, and the heart of the page. A second way joins the two halves of the page. The elements $g$ with $gng^{-1}=n$ form a subgroup, it is open because $\{n\}$ is open in $N$, and an open subgroup of a connected group is everything. So $n$ commutes with all rotations. If $u$ is a unit vector on its axis, then $n(gu)=g(nu)=gu$, and $gu$ can be any unit vector, so $n$ does nothing. Now show what each assumption does. The rotations of the plane are in one piece and have finite normal subgroups of every order, all in the centre. In the group of the rotations and reflections of the plane that fix the origin the rotations by $0$, $120$ and $240$ degrees form a normal subgroup, and a reflection exchanges the last two. That group is in two pieces, and the piece of the neutral element are the rotations. Discrete is more than finite if the topology does not separate points. Give the six permutations of three things only the two open sets that every space has. Then the group is connected, and its subgroup of order three does not lie in the centre. The rational numbers are generated by every neighbourhood of $0$ and are not connected, so the converse of part (a) is false. Say on the page when two rotations are near, by the nine entries of the matrix, and that products and inverses are continuous because they are given by polynomials in the entries. Picture, the group of rotations and reflections as two circles with the three rotations on one of them. Quote Euler's theorem that each rotation has an axis. The problem x.top.connected.small-commute closes the page. It says what small steps are good for.

<a id="functions-enough"></a>

### When are there enough continuous functions to tell points apart?

A continuous function that separates two sets needs a whole scale of open sets between them, and it exists whenever there is always room for one more set. If points are closed and functions tell points from closed sets, their values are coordinates, and the space is a part of a cube. If countably many functions tell the points of a compact space apart, it has a distance. A distance gives in return weights with which local choices are averaged. For compact Hausdorff spaces the ring of all functions knows the whole space.

*What belongs here.* Function means here a continuous map to the real numbers, unless a page says otherwise. A reading belongs if it makes such functions, or asks what they know about their space. When the functions form a space themselves, and which of them converge, is asked in *When do the maps between two spaces form a space?* Which open sets are needed to tell points apart was asked in *When are there enough opens to tell points apart?*

1. **How is a function made from open sets only?** 2 atoms.
   - *Answer:* Like a mountain from its contour lines. If between a closed set and an open set around it there is always room for one more open set together with its closure, one inserts sets again and again. The height of a point is read off from the sets that contain it, and this height is continuous. Spaces with such room are called normal. All metric spaces and all compact Hausdorff spaces are normal.
   - *Opening:* A map shows only the coast, at height $0$, and the line around the summit, at height $1$. Draw one contour line between them, then one more in each gap, and go on. After ten rounds there are $1023$ lines between the two, and each point knows its height up to $\frac1{1024}$. Nobody has measured a distance. If one goes on for ever, every point has a height. Is it a continuous function? And what must one ask of the lines?
   - *Afterwards the reader can* build a function from a scale of open sets, and say whether it is continuous
   - *Afterwards the reader can* pass between disjoint neighbourhoods, room for one more set, and functions
   - *Afterwards the reader can* decide whether a closed set in a normal space is exactly the set of zeros of some function
   - *Needs* [When are there enough opens to tell points apart?](#opens): Hausdorff spaces, and that disjoint closed sets in a compact Hausdorff space have disjoint open neighbourhoods.
   - *Needs* [Which points does a set touch?](#without-distance): The closure of a set.
   - *Needs* [What is missing between the fractions?](analysis.md#line-gaps): Greatest lower bounds.
   - *Needs* [What can be said with distances alone?](analysis.md#nearness): Metric spaces, and continuous functions on them.
   - *Helped by* [Does it matter which limit is taken first?](analysis.md#exchange): A uniformly convergent series of continuous functions has a continuous sum. The last problem uses it, and the page quotes it.
   - *Helped by* [Can countably many points hold together?](#connected): A space in which any two points have disjoint neighbourhoods and every function is constant.
   - *Leads to* [When does a function extend?](#functions-enough): Part (d) of the theorem says that functions extend from closed subsets. A later page proves it.
   - *Leads to* [What are the interval, the line and the rationals?](#recognise): There too there is always one more element between any two. Here it is made, and there it is found. The two are only alike.
   - *For the writer:* After the opening give the formula with a distance, and then ask what one can do without it. Say for each fraction which open set belongs to it, the points that lie on the side of $0$ of its line. The wrong turn is that nested open sets are enough. On the line let all lines but the last run along $0$. The heights jump there. This is top.functions.false-nested, and it shows that the closures have to be nested too. The heart of the page are the two equations of Step 3. The first is the definition of the height, and only the second needs the closures. Part (d) is only announced here, so leave Step 5 to the page on extension. The function need not be $0$ only on the first set. When that can be reached is the problem x.top.functions.zero-set, which closes the page. If the reader has seen the page about countably many points, recall that there the closures of any two nonempty open sets meet. So between two points one finds the first set of a scale and then no second one. Picture, a map with contour lines that never touch, and below it the staircases with one, three and seven steps between the lowest and the highest. The older problem x.top.dyadic.line, a scale of half-lines, is a drill.
2. **What do all functions together know about a space?** 3 atoms.
   - *Answer:* The list of the values of all continuous functions to $[0,1]$ maps the space into a cube with one direction for each function. If points are closed and functions tell each point from each closed set that does not contain it, the space is a part of the cube, and these are the only spaces that are parts of a cube. To tell points from points is enough if the space is compact. In general it is not, and two different topologies can have the same functions. For a space with enough functions, and with all of them as coordinates, the closure of the image is the largest compact Hausdorff space in which the space lies densely.
   - *Opening:* Three distances fix a place in the plane if the three centres are not on one line. Now take as coordinates of a point the values of all continuous functions with values between $0$ and $1$. On the line surely nothing is lost. Now change the line a little. Allow in addition that the points $1,\frac12,\frac13,\dots$ are taken out of an open interval, and call the rest open. In this space the sequence $\frac1n$ no longer converges to $0$, for the rest of an interval around $0$ is a neighbourhood that contains none of these points. What do the functions say about it?
   - *Afterwards the reader can* prove that a space is a part of a cube by choosing a family of functions
   - *Afterwards the reader can* say for a given space whether functions tell points from points, and whether they tell points from closed sets
   - *Afterwards the reader can* separate a compact set from a closed one in a space that has enough functions
   - *Needs* [How is a function made from open sets only?](#functions-enough): Normal spaces have functions that tell points from closed sets, if points are closed.
   - *Needs* [What does it cost that every product of compact spaces is compact?](#compact): Cubes are compact, for any number of directions.
   - *Needs* [Where do the points go that run away?](#compact): A continuous bijection from a compact space to a Hausdorff space is a homeomorphism, and what an embedding is.
   - *Needs* [How many coordinates may an open set restrict?](#gluing-spaces): Maps into a product are given by their coordinates.
   - *Needs* [Can a space be painted in two colours so that nobody lives at a border?](#connected): The image of a connected space is connected, for the problem at the end.
   - *Needs* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): An interval is not countable, for the same problem.
   - *Helped by* [Can countably many points hold together?](#connected): A Hausdorff space on which all functions are constant.
   - *Helped by* [How many new points does it take until every bounded sequence extends?](#compact): The largest compact space around a discrete one, made of ultrafilters.
   - *Leads to* [When does a topology come from a distance?](#functions-enough): What if countably many functions are enough?
   - *Leads to* [When must a sequence of functions have a convergent subsequence?](#function-spaces): On a compact space functions that tell points apart come close to every continuous function, if one may add and multiply them and all constants belong to them. That is a theorem, top.compact.stone-weierstrass.
   - *For the writer:* The answer to the opening is that every function $f$ on the changed line still has $f(\frac1n)\to f(0)$. The functions tell all points apart, and yet they claim a convergence that does not take place. This is top.functions.false-points-enough and the wrong turn of the page. The proof gives more. The continuous functions on the changed line are exactly those of the usual line, so the image in the cube is the usual line. Then say where the condition on closed sets is used, in Step 3 of the proof for completely regular spaces. For single points it makes the map one to one, and for all closed sets it makes the inverse continuous. The proof works for any family of functions that tells points from closed sets, so say it for a family. Show with a picture what compactness does. For $0\le t<2\pi$ the two functions $\cos t$ and $\sin t$ tell all points apart, but the map to the plane is not an embedding, because points near $2\pi$ come close to the image of $0$. On the circle the same two functions are enough. In a compact space the inverse is continuous for free. From the statement on completely regular spaces take the definition, part (a) and part (c), and of part (b) only that subspaces keep the property. For the largest compact space take the closure of the image. Every continuous function to an interval extends to it, since it is one of the coordinates. For a map to another compact Hausdorff space take the coordinates of that space in its own cube. This is Step 2 of the proof and belongs in the text, since the word largest means it. That for the positive integers one gets the space of ultrafilters again goes to the margin. Products of normal spaces need not be normal, top.metrisation.false-product, while enough functions pass to products. Tell this in one sentence. Picture, beside the ladder of *When are there enough opens to tell points apart?* the same ladder for functions, for spaces whose points are closed. Below its first rung stands a space on which all functions are constant. The problem x.top.functions.many-points closes the page.
3. **When does a topology come from a distance?** 4 atoms.
   - *Answer:* For a compact Hausdorff space exactly if countably many functions tell its points apart. If their values are between $0$ and $1$, their differences, added with the weights $\frac12$, $\frac14$, $\frac18$ and so on, are a distance. For uncountably many coordinates with two values each there is none. In general a regular Hausdorff space with a countable base has a distance, and a full answer for all spaces exists too.
   - *Opening:* Two endless lists of the digits $0$ and $1$ have a distance. Add $\frac1{2^n}$ for every place $n$ where they differ. Lists that agree at the first three places and differ at all later ones have the distance $\frac18$. Now take a digit for every real number instead of every place $n$. Call a set of such lists open if it contains with each list all lists that agree with it at some finitely many places. This space is compact and Hausdorff. Is there a distance that has exactly these open sets?
   - *Afterwards the reader can* write down a distance from countably many functions
   - *Afterwards the reader can* show for a given compact space that no distance gives its topology
   - *Afterwards the reader can* decide for products and for images of compact metric spaces whether they have one
   - *Needs* [What do all functions together know about a space?](#functions-enough): On a compact space functions that tell points apart determine the topology.
   - *Needs* [How is a function made from open sets only?](#functions-enough): Separating functions, for the theorem with a countable base.
   - *Needs* [What does compactness mean for a distance?](#compact): A compact metric space is covered by finitely many balls of any given radius.
   - *Needs* [What do countable lists buy?](#opens): Countable bases.
   - *Needs* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): The real numbers are not countable.
   - *Helped by* [Does it matter which limit is taken first?](analysis.md#exchange): A uniformly convergent series of continuous functions has a continuous sum. The page quotes it for the distance.
   - *Helped by* [What is a sum without an order?](#convergence): Uncountably many positive numbers have no finite sum.
   - *Leads to* [What does it mean for a family of maps to vary continuously?](#function-spaces): Every metric space lies, with all its distances, in a space of bounded functions, by a theorem, top.metrisation.kuratowski. How does one measure the distance of two functions?
   - *Leads to* [How strange can a continuum be?](#recognise): All separable metric spaces are parts of one cube with countably many directions, by a theorem, top.characterisations.universal.
   - *Leads to* [When do local choices give one choice for the whole space?](#functions-enough): The full answer speaks of families of open sets of which only finitely many come near a point. A later page shows what they are good for.
   - *For the writer:* The wrong turn is to add up the differences of all functions. For the lists with a digit for every real number no positive weights work. The list of zeros and the list of ones differ everywhere, and uncountably many positive numbers have no finite sum. This excludes one formula and not every distance. The proof that no distance exists has one idea. A continuous function on the big space that is $0$ at one point is $0$ at many others, while a distance from a point is $0$ only there. Say what a list with a digit for every real number is, a set of real numbers. Say once that a space has a distance is short for the statement that some distance gives its topology. The proof for countably many functions is short and uses everything that came before. Give it in full. In the theorem with a countable base give Steps 2 and 3, and let Step 1, that such a space is normal, be a fold. State the theorem of Nagata and Smirnov without a proof, as the full answer, and explain there what locally finite means. A countable dense subset is not enough for a distance. The line with the intervals that contain their left end has one and is normal, and it has no distance, top.characterisations.sorgenfrey. Picture, a row of dials, one for each function, each half as large as the one before. The problem x.top.functions.distance-or-not closes the page.
4. **When does a function extend?** 3 atoms.
   - *Answer:* From a closed subset of a normal space every continuous real function extends, and only normal spaces have this property. One extends a rough guess that is right up to two thirds of the largest value, and then corrects the error again and again. So a metric space on which every continuous function is bounded is compact.
   - *Opening:* On a nonempty closed set of numbers a continuous function is given. It extends to the whole line, and one can draw how. Each gap has two ends, so join the two values by a straight line, and continue with a constant if a gap has only one end. Now let a continuous function be given on a closed subset of the plane, on a spiral together with its limit circle, or on a dust of points without any segment. What is left out no longer has two ends. Is there always an extension?
   - *Afterwards the reader can* decide whether a function extends, by looking at the subset and at the target
   - *Afterwards the reader can* carry out a step of the correction, and say how large the error still is
   - *Afterwards the reader can* give an unbounded continuous function on a metric space that is not compact
   - *Needs* [How is a function made from open sets only?](#functions-enough): Normal spaces, and a function that is $0$ on one closed set and $1$ on another.
   - *Needs* [What does compactness mean for a distance?](#compact): A metric space that is not compact has a sequence without a convergent subsequence. The ball of sequences with a finite sum of squares is an example.
   - *Needs* [Can a space be painted in two colours so that nobody lives at a border?](#connected): An interval is in one piece.
   - *Helped by* [Does it matter which limit is taken first?](analysis.md#exchange): A uniformly convergent series of continuous functions has a continuous sum. The page quotes it.
   - *Helped by* [Can what is missing be added?](analysis.md#nearness): Extension from a dense subset, for uniformly continuous maps.
   - *Leads to* [When do local choices give one choice for the whole space?](#functions-enough): There one continues local choices instead of values on a closed set. On a metric space both are done with functions made from distances.
   - *Leads to* [Do all definitions agree?](#dimension-top): For a separable metric space maps to the sphere of dimension $n$ extend from every closed subset exactly if the dimension of the space is at most $n$. That is a theorem, top.dimension.maps.
   - *Leads to* [What does compactness mean for a distance?](#compact): Compactness said by functions, one more form beside coverings, sequences and nets.
   - *For the writer:* Two wrong turns. The function $\sin\frac1x$ for $0<x\le1$ is continuous and bounded and does not extend to $0$. The subset is not closed. The second is about the target. The function on the two points $0$ and $1$ with the values $0$ and $1$ extends to the interval, but not with values in the set $\{0,1\}$, since the interval is in one piece. The proof that teaches most is Step 2 of the correction. The errors are at most $\frac23$, $\frac49$, $\frac8{27}$ of the first bound, and after twelve corrections less than one hundredth. For functions that are not bounded one goes through an open interval and needs a second separating function, so say why. The second proof, by the sets where the function is below a number, is a line in the margin. Then use the theorem for a metric space that is not compact, and prescribe the value $n$ at the point with the number $n$ of a sequence that has no convergent subsequence. In the ball of sequences one can do this with cones around the points, and the theorem does it everywhere. From a dense subset there is at most one extension, and from a closed subset of a normal space at least one. The problem x.top.functions.targets closes the page.
5. **When do local choices give one choice for the whole space?** 3 atoms.
   - *Answer:* In a metric space they do if a mean of allowed values is always allowed. For every covering by open sets there are continuous weights with sum one, each at work only inside one of the sets, and near each point only finitely many of them at work. With these weights one averages the local choices. Otherwise it can fail. Square roots cannot be averaged, and on the circle they have no continuous choice.
   - *Opening:* For each point $z$ of the circle $|z|=1$ in the complex numbers choose a number $w$ with $w^2=z$, so that $w$ depends continuously on $z$. Near each point this can be done, in two ways. Now start at $z=1$ with $w=1$ and go round once. You come back with $w=-1$. Another task is to walk round the circle in a corridor. At the point $z$ the floor has the height $g(z)$ and the ceiling the height $h(z)$, both have steps at irregular places, and your head has to stay strictly between them at a height that changes continuously. Near each point some constant height will do. Does this always go all the way round? What is the difference?
   - *Afterwards the reader can* write down weights with sum one for a covering of the line by two or three intervals
   - *Afterwards the reader can* decide which local choices can be averaged
   - *Afterwards the reader can* find a continuous function above or between functions that are not continuous
   - *Needs* [How is a function made from open sets only?](#functions-enough): The distance from a closed set as a continuous function.
   - *Needs* [When does a function extend?](#functions-enough): A metric space that is not compact has an unbounded continuous function, for the last part of the problem at the end.
   - *Needs* [Is there one margin for all points?](#compact): The finite choice from a covering.
   - *Needs* [What can be said with distances alone?](analysis.md#nearness): Metric spaces.
   - *Needs* [Can a space be painted in two colours so that nobody lives at a border?](#connected): A continuous map from a connected space to two points is constant.
   - *Helped by* [When does a topology come from a distance?](#functions-enough): Families of sets of which only finitely many come near a point.
   - *Leads to* [When is there nothing to obstruct?](#sheaves): For a finite covering of a metric space the same averaging shows that nothing obstructs the step from local to global, for functions with values in the numbers. That is a theorem, top.sheaves.partition.
   - *Leads to* [What can be lifted?](#coverings): The square root on the circle again. What decides whether a choice can be continued along a path and back?
   - *Leads to* [What are the charts for?](#manifolds): On a manifold the weights can be smooth, by a theorem, geo.manifolds.partition.
   - *For the writer:* In the corridor each step is a jump. The opening asks only that near each point some constant height fits, and the theorem needs no more. It is so, for example, if the points with $g(z)<c$ and those with $h(z)>c$ form open sets for every number $c$. This is the condition of the closing problem. That the circle has no continuous choice of square roots is also proved in an optional part of *What does a section fail by?*, so link it. New are the proof with the quotient of the values at opposite points, which follows no angle and needs only that the circle is connected, and the comparison with the corridor. In the picture for the local root $1+u$ is the diagonal of a rhombus with the sides $1$ and $u$. Build the weights from the distance to the outside. A first attempt divides these distances by their sum. On the interval from $0$ to $1$, with one set that ends at $1$ and one that begins at $0$, the second weight is $x$. If the choice on the second set is $\frac1x$, its share is $1$ up to $0$ and then disappears at once. So a weight has to stop before the border, and this is why one keeps only what exceeds half of the greatest weight. Compute this for the line and the three sets $x<1$, $0<x<3$ and $x>2$. At $x=0.4$ the weights are $\frac34$, $\frac14$ and $0$. The set on which a weight is at work means the closure of the set where it is not $0$. Only finitely many weights at each point are not enough. On the interval from $0$ to $1$ take the weight $1-x$, and $x$ times a row of hats with their peaks at $1,\frac12,\frac13,\dots$ whose sum is $1$ for $x>0$. The sum of all weights is $1$ everywhere, but with the constant choices $0$ for the first and $n$ for the hat at $\frac1n$ the mean jumps at $0$. Then the theorem on convex choices. Call a set convex if it contains with two points the segment between them, and show that it contains every mean of finitely many of its points with positive weights. For a compact space finitely many neighbourhoods suffice, and everything is proved on the page. For other metric spaces quote in one sentence that every covering by open sets has a covering by smaller ones of which only finitely many come near each point, with a link to top.metrisation.paracompact. The wrong turn is to average the two square roots as well. The mean of $w$ and $-w$ is $0$, and $0^2$ is not $z$. Convexity is what makes averaging allowed. Without it a choice may exist or not. Picture, three overlapping hats on a line and the three weights that arise from them. The problem x.top.functions.between closes the page.
6. **Can every compact space be found again in its ring of functions?** *(tangent)* 1 atoms.
   - *Answer:* Yes, if it is a Hausdorff space. Its points are the maximal ideals of the ring, and which points a set touches can be read off from inclusions of ideals. So two compact Hausdorff spaces are homeomorphic exactly if their rings of functions are isomorphic, and every homomorphism between such rings that sends $1$ to $1$ comes from exactly one continuous map in the other direction.
   - *Opening:* Someone hides a compact Hausdorff space and gives you only the ring of its continuous real functions. You can add and multiply its elements, but you do not see which function each one is. Ask how many solutions the equation $f^2=f$ has. The answer is eight. So the space consists of exactly three pieces. But are they three points or three circles? What else can you find out?
   - *Afterwards the reader can* read off from the ring how many pieces a space has, if there are finitely many, and which points are open
   - *Afterwards the reader can* find a maximal ideal that belongs to no point, for a space that is not compact
   - *Afterwards the reader can* turn a homomorphism of rings of functions into a map of spaces
   - *Needs* [How is a function made from open sets only?](#functions-enough): On a compact Hausdorff space there is a function that is $0$ on a closed set and $1$ at a point outside.
   - *Needs* [What do all functions together know about a space?](#functions-enough): On a compact space functions that tell points apart determine the topology.
   - *Needs* [Can a space be found again in its ring of functions?](rings.md#ideal-points): That the maximal ideals of the ring for a closed bounded interval belong to its points, and what an ideal is.
   - *Needs* [Is a space nothing but its pieces side by side?](#connected): The pieces of a space.
   - *Leads to* [Which primes touch a given set of primes?](rings.md#spectrum): For any commutative ring a set of prime ideals gets its closed sets from ideals in the same way.
   - *Leads to* [When does an algebra come from functions?](analysis.md#operator-algebras): Which algebras are rings of functions at all? For complex functions and with a norm a theorem of Gelfand answers this.
   - *Leads to* [How many numbers have the square one?](rings.md#first-rings): The solutions of $f^2=f$ and of $f^2=1$ correspond to each other, by $f\mapsto2f-1$.
   - *For the writer:* The reader knows from the interval that a proper ideal has a common zero, by a sum of squares. Repeat this in two sentences and give the room to what is new, that the topology can be found too. A solution of $f^2=f$ is $0$ on one part and $1$ on the rest, both open. So eight solutions mean eight sets that are open and closed. The wrong turn is to believe that the ring knows every space. The line that was changed near $0$ on the page about all functions has the same functions as the usual line, and the two are not homeomorphic. And for the positive integers there are maximal ideals that belong to no point, as the page on the interval has shown for all functions on an infinite set. Recall it in one sentence. The proof that teaches most is part (b), where touching becomes an inclusion. Picture, the points on the left, the ideals on the right, and a closed set joined to its ideal. The problem x.top.functions.maps-from-rings closes the page. The reader has solved its parts (a) and (b) for two intervals, so recall them in two sentences. New is part (c). On an interval the function $s\mapsto s$ gave the map, and here all functions together do its work. Say with it that sums, products and the $1$ are enough, and no norm is given.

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
   - *Needs, traced:* [How does one go back and forth?](logic.md#categorical) · [What is the Cantor space?](#recognise) · [Has a square more points than its side?](logic.md#sizes)
3. **How strange can a continuum be?** *(tangent)* 5 atoms.
   - *Needs, traced:* [Is a space nothing but its pieces side by side?](#connected)

<a id="dimension-top"></a>

### What is the dimension of a space?

1. **Why is a cube not a square?** 4 atoms.
   - *Needs, traced:* [What does compactness mean for a distance?](#compact) · [Do all definitions agree?](#dimension-top) · [What follows from the bare fact that a sphere cannot be shrunk to a point?](#homology)
2. **Do all definitions agree?** 5 atoms.
   - *Needs, traced:* [How is a function made from open sets only?](#functions-enough) · [What do countable lists buy?](#opens)
3. **How does dimension add?** 4 atoms.
   - *Needs, traced:* [Is there one margin for all points?](#compact) · [Do all definitions agree?](#dimension-top) · [Why is a cube not a square?](#dimension-top) · [What do countable lists buy?](#opens)
4. **Where does a space of dimension $n$ fit?** 2 atoms.
   - *Needs, traced:* [Why can small sets not fill a complete space?](#baire) · [Where do the points go that run away?](#compact) · [What does compactness mean for a distance?](#compact) · [When do local choices give one choice for the whole space?](#functions-enough) · [What is true of almost every value?](#manifolds)

## Loops and coverings

One-dimensional probes.

<a id="loops-first"></a>

### What does a loop remember after it is deformed?

1. **Why do loops form a group?** 5 atoms.
2. **How does one measure the angle along a path?** 5 atoms.
   - *Needs, traced:* [Is there one margin for all points?](#compact)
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
   - *Needs, traced:* [What is the sign of a permutation?](groups.md#cycles) · [What is a face?](geometry.md#polytopes)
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
   - *Leads to* [What may be checked near each point?](rings.md#local): For modules over a commutative ring one asks the same question, with prime ideals as points. Some properties can be checked at every prime ideal and others cannot.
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
4. **When is there nothing to obstruct?** **Exists:** `dev.top.sheaves.partition.everybody-gives-way`. 4 atoms.
   - *Answer:* When one may take averages. For continuous real functions on a metric space and a finite cover there are weights that add up to one, each of them zero near every point outside its set. The weighted average of the differences is a correction, so every class is zero. The same calculation works for fractions, with multiples of the denominators as weights. The average must again be a section. For whole numbers, signs and constant real numbers it is not one, since the weights are not constant. Then there can be an obstruction, but there need not be one.
   - *Opening:* The third friend's numbers are greater by $360$ than those of the first where both have written some. Now the first changes his numbers: nothing where the second has written too, then more and more, and by the full $360$ where the third has written. Nothing jumps, and all three agree. On what? Is it still the direction?
   - *Afterwards the reader can* write down a correction as a weighted average
   - *Afterwards the reader can* say for which sheaves this is allowed and for which it is not
   - *Afterwards the reader can* reduce a problem with continuous functions to one with signs or whole numbers
   - *Needs* [What do all local solutions together make?](#sheaves): Classes, and that the sheaf of corrections matters.
   - *Needs* [Where is surjectivity lost?](#sheaves): The circle has a class with whole numbers that is not zero.
   - *Leads to* [Why do coprime orders always split?](groups.md#cocycle): There too an average removes the error, over the elements of a finite group, and one has to be able to divide by their number. The two proofs have the same form.
   - *Leads to* [Which primes touch a given set of primes?](rings.md#spectrum): That finitely many elements have a combination equal to $1$ means that the sets where one may divide by them cover the spectrum.
   - *For the writer:* The wrong turn: average the differences, and hope for whole numbers. The averages $g_i=\sum_k\chi_kf_{ki}$ have the right differences but are not whole. It breaks at $\chi_k$. And yet nothing is lost: modulo $1$ the $g_i$ agree, and together they are the map to the circle that has this class. So every class with whole numbers comes from a map to the circle. Show the fractions inside $\mathbb Q$, without the spectrum. Allowed are denominators that are powers of $6$, of $10$ and of $15$. No two of these numbers are coprime, but $6+10-15=1$. For $s_{12}=-\frac1{15}$, $s_{23}=-\frac1{30}$, $s_{13}=-\frac1{10}$ the average with the weights $6,10,-15$ gives $g_1=-\frac56$, $g_2=-\frac9{10}$, $g_3=-\frac{14}{15}$. The general theorem is linked, and the signs become a problem. The contrast is the problem x.top.choices.missing-point: on the plane without the origin the theorem does not apply, since no combination of positive powers of $x$ and $y$ is $1$, and one sees from its two negative exponents that $\frac1{xy}$ is not a difference. For the page do the case of degree one only. The weights are constructed from distances; the distance to the complement alone is not enough, since a weight has to be zero near the border. That distances are continuous goes in the margin. State that the cover is finite. The friends' corrections with continuous functions are no longer directions. They have agreed on a continuous function with the values that the first two had, and its remainder modulo $360$ is a map to the circle that can be deformed to a constant one.
5. **What does the pattern of the overlaps know?** **Exists:** `dev.top.sheaves.nerve.impossible-triangle`. 3 atoms.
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
   - *Needs* [Can a space be painted in two colours so that nobody lives at a border?](#connected): A continuous map from a connected space to a discrete one is constant.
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
   - *Needs, traced:* [Is there one margin for all points?](#compact) · [What does an invertible derivative give?](analysis.md#implicit) · [What does a determinant do to volume?](analysis.md#measure) · [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
2. **How many critical points must there be?** 4 atoms.
   - *Needs, traced:* [Why does the count not depend on the cutting?](#euler) · [Why has a boundary no boundary?](#homology)
3. **What happens to the shape when a critical height is passed?** 1 atoms.
   - *Needs, traced:* [What do all the homotopy groups together know about a space?](#fibrations) · [When do local choices give one choice for the whole space?](#functions-enough) · [How does a vector field move points?](#manifolds) · [What does a pass look like?](#morse)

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
   - *Needs, traced:* [Where do all bundles come from?](#bundles) · [Is a limit of solvable problems solvable?](#compact) · [Why is no value skipped?](analysis.md#continuity) · [How often does a map cover a sphere?](#degree)
2. **Where do all bundles come from?** 5 atoms.
3. **How is a twist measured?** 4 atoms.
   - *Needs, traced:* [What does a clutching map glue?](#bundles) · [Where do all bundles come from?](#bundles) · [What does chasing a diagram really prove?](algebra.md#exact) · [Why does the count not depend on the triangles?](#homology)

<a id="fibrations"></a>

### How does a map come apart into a base and a fibre?

1. **What does the Hopf map show?** 4 atoms.
   - *Needs, traced:* [How often does a map cover a sphere?](#degree) · [When are two curves linked?](#degree) · [What does the long sequence compute?](#fibrations) · [Why has a boundary no boundary?](#homology) · [Why does a rotation of space have two quaternions?](groups.md#rotations)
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
   - *Needs, traced:* [What is the largest group that obeys given relations?](groups.md#presentations) · [When are two lists the same group?](groups.md#presentations) · [What does a set of elements generate?](groups.md#subgroups)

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
   - *Needs, traced:* [What do all the homotopy groups together know about a space?](#fibrations) · [When do local choices give one choice for the whole space?](#functions-enough) · [How does a vector field move points?](#manifolds) · [What does a pass look like?](#morse)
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
