<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Geometry

A wheel whose hub is the geometries governed by a group. The spokes are the plane, curves, curvature, convexity and equations.

## The plane

What can be proved with little, and what it already contains.

<a id="affine"></a>

### What is geometry before anyone has chosen an origin?

The study of what everybody finds, wherever they put zero. Differences of points are vectors, and averages of points are points. No other sum of multiples of points has a meaning, and these are enough for lines, parallels, ratios on a line, centres and the maps that respect them. Three points in the plane serve as coordinates as well as an origin and a basis. Conversely, a plane in which parallels behave well and Desargues's theorem holds has its numbers built in.

*What belongs here.* A reading belongs if its statements and proofs use points, shifts and averages, and neither lengths nor angles. Convex sets, where the weights must be positive, have an inquiry of their own.

1. **What can one do with points when none of them is zero?** **Exists:** `dev.grp.actions.torsor.points-without-origin`. 5 atoms.
   - *Answer:* Subtract two of them, which gives a shift, and take averages with weights of sum 1, which gives a point. Every other combination depends on the origin. An average is the point where the pulls cancel. Averages may be taken step by step, three points can serve as coordinates, and the maps that respect averages are the linear maps followed by a shift. All this is what the solutions of a linear equation have in common.
   - *Opening:* Ten and twenty degrees Celsius are 50 and 68 in Fahrenheit. The two scales disagree about the sum and about "twice as warm", and agree about the mean.
   - *Afterwards the reader can* tell from the weights whether a combination of points is a point, a shift or neither
   - *Afterwards the reader can* find balance points step by step, and prove that lines meet by doing it in several ways
   - *Afterwards the reader can* find the three weights of a point of the plane, and read its position from their signs
   - *Afterwards the reader can* recover the linear part of a map that respects averages
   - *Leads to* [When do three lines meet, and what if they are parallel?](#affine): Masses in the corners, used with other weights.
   - *Leads to* [When do two flat pieces of a space meet?](#affine): The sets that contain all averages of their points.
   - *Leads to* [How much of a map must one know to know all of it?](#affine): Averages as names of points, and a map known from three images.
   - *Leads to* [Where do the numbers of a plane come from?](#affine): One begins with points and lines and asks where the numbers come from.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): Replace each point by the midpoint between it and a fixed point $C$. This step halves the distance between any two points. If it is repeated, it leads from every starting point as close to $C$ as one likes, and only $C$ stays.
2. **When do two flat pieces of a space meet?** **Exists:** `dev.geo.affine.meet.when-flats-meet`. 3 atoms.
   - *Answer:* A flat is one point moved along a subspace. Two flats meet when the shift from a point of the first to a point of the second, whichever points one takes, can be made of a shift inside the first and a shift inside the second. If the two directions together fill the space, this is always so. If not, the flats may miss each other without being parallel. And every flat of $K^n$ is the set of solutions of linear equations, one for each dimension that is lost.
   - *Opening:* Two different planes in space that have one point in common have a whole line in common. The places of two ships on the sea are four numbers. The states in which the first is in the harbour form a plane, and so do those in which the second is at the lighthouse. These planes have exactly one common point.
   - *Afterwards the reader can* find the direction of a flat, and see whether two flats meet and in what
   - *Afterwards the reader can* compute the dimension of the smallest flat around two others, whether they meet or not
   - *Afterwards the reader can* write a flat with equations, and count how many are needed
   - *Afterwards the reader can* decide whether a set of points is a flat by looking at averages
   - *Needs* [What can one do with points when none of them is zero?](#affine): Points, shifts and averages.
   - *Helped by* [How many solutions does a system of linear equations have?](linear.md#elimination): If a system of linear equations has a solution, all its solutions form a flat: one solution, shifted by all solutions of the system with right side zero. Conversely every flat in $K^n$ is the set of solutions of such a system.
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): A flat can be named by any of its points, and for the same reason a coset by any of its elements.
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): The flats $P+U$ and $Q+W$ have a common point exactly when $Q-P$ lies in $U+W$. In the same way the remainders $r$ modulo $I$ and $s$ modulo $J$ occur together exactly when $r-s$ lies in $I+J$.
   - *Leads to* [What is a point at infinity?](#projective): The formula for the dimension has two cases. When points at infinity are added, one is left.
   - *Leads to* [What lies between two points, and between many?](#positive-weights): Only the averages with weights from 0 to 1 are kept, and the sets become much richer.
   - *For the writer:* Picture: a line and a plane in space, and two skew lines drawn at two heights. For the argument that is refuted: in the plane "no common point" gives "parallel" because the two directions would fill the plane; the witness shows the place where this fails. Tools from elsewhere: subspaces, their sum, dimension, rank and nullity. Say that the field with two elements needs averages of three points, and do not dwell on it. The first part of geo.affine.flat-averages is a solved problem of the first reading: recall it, and spend the time on the test by lines. Problem: x.geo.affine.planes-in-four.
3. **How much of a map must one know to know all of it?** **Exists:** `dev.geo.affine.determined.three-points`. 4 atoms.
   - *Answer:* In the plane, the images of three points that are not on one line. They may be chosen freely, because every point has exactly one name made of three weights, and the map must send it to the point with the same name. So exactly one invertible affine map sends the corners of one triangle, in a given order, to those of another: the triangles with ordered corners are a torsor under the affine group. After a point has been chosen, but not before, such a map splits into a linear map and a shift.
   - *Opening:* A photograph of a flat floor, taken from far above and at an angle, shows three corners of a room and a coin that lies on the floor. On the plan the three corners are marked, and the coin is not. Can you mark it?
   - *Afterwards the reader can* find the barycentric coordinates of a point, and the image of a point from them
   - *Afterwards the reader can* write down the affine map with three given images
   - *Afterwards the reader can* split an affine map into a linear map and a shift, and say how this depends on the chosen point
   - *Afterwards the reader can* find the fixed points of an affine map, or show that there are none
   - *Needs* [What can one do with points when none of them is zero?](#affine): Affine maps respect averages.
   - *Needs* [When do two flat pieces of a space meet?](#affine): The points at which one coordinate is 0, and the fixed points of a map, form flats.
   - *Leads to* [Which maps keep distances?](#plane-motions): The maps among these that also keep lengths.
   - *Leads to* [What does the twist of a semidirect product do?](groups.md#complements): Choose a point $O$ of the plane. Every invertible affine map is then an invertible linear map about $O$ followed by a shift, in exactly one way. The linear maps act on the shifts, and so the affine group is a semidirect product.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): A smaller plan of a hall lies on its floor. Exactly one point of the hall lies under its own picture. A linear equation gives this point, and so does repeating the step from a point to the place of its picture.
   - *For the writer:* Picture: two triangles with the same net of parallels drawn into them, and one point marked in both. The torsor is met here for the second time in this inquiry: first the points under the shifts, now the frames under the affine group. Tools from elsewhere: bases, and a linear map given on a basis. The opening needs a sentence on why the photograph respects averages: from far away the rays are nearly parallel, and a projection along parallels is an affine map; from near by the map is projective, and that is the subject of `projective`. Problem: x.geo.affine.midpoints.
4. **What can be measured without a ruler?** **Exists:** `dev.geo.affine.thales.without-a-ruler`. 1 atoms.
   - *Answer:* Shifts in one direction can be compared, and shifts in different directions cannot. Parallel lines carry such a comparison from one line to another. This is the theorem of Thales, and its proof forgets everything that happens along the parallels.
   - *Opening:* Is this street longer than that tower is high? Without a ruler, and without turning anything, the question has no answer. Is the tree five times as high as the stick? That question has one, and the two shadows on the ground tell it.
   - *Afterwards the reader can* say which ratios have a meaning in an affine space
   - *Afterwards the reader can* prove the theorem of Thales by disregarding one direction
   - *Afterwards the reader can* tell when equal ratios make lines parallel, and give an example in which they do not
   - *Afterwards the reader can* prove that points lie on one line with the help of homotheties
   - *Needs* [What can one do with points when none of them is zero?](#affine): Affine maps and their linear part.
   - *Needs* [When do two flat pieces of a space meet?](#affine): Lines, directions and parallels.
   - *Helped by* [How much of a map must one know to know all of it?](#affine): Fixed points of affine maps, used in the problem.
   - *Leads to* [When do three lines meet, and what if they are parallel?](#affine): The theorems of Ceva and Menelaus are about products of such ratios.
   - *Leads to* [Where do the numbers of a plane come from?](#affine): Read backwards, the theorem of Thales defines the multiplication of numbers.
   - *Leads to* [What does a photograph of a plane keep?](#projective): If the lines of light come from a lamp, ratios change, and a ratio of ratios is kept.
   - *For the writer:* Picture: three parallels across two lines, and beside it what is left when the direction of the parallels is forgotten, a single line with three points. "To disregard a direction" is a quotient, met here in its simplest case; name it. The tempting converse breaks where one passes from "the same ratio" to "the same unit": equal ratios on two lines do not say that parallels carry the unit of one line to the unit of the other. Define a homothety here. For the opening, move the stick until the tips of the two shadows are one point. Problem: x.geo.affine.trapezium.
5. **When do three lines meet, and what if they are parallel?** **Exists:** `dev.geo.affine.ceva.masses-and-water`. 4 atoms.
   - *Answer:* Put masses in the corners of a triangle. Two of them balance on a side, and the whole balances on the line from there to the third corner. So three lines from the corners meet exactly when the ratios on the three sides come from one choice of masses, and then the product of the ratios is 1. If the masses add up to 0, there is no balance point, and the lines are parallel.
   - *Opening:* Divide each side of a triangle in the ratio 1 to 2, going round, and join the corners to these points. The three lines do not meet. How large is the triangle between them?
   - *Afterwards the reader can* find masses for given ratios, or show that there are none
   - *Afterwards the reader can* prove the theorems of Ceva and Menelaus in this way
   - *Afterwards the reader can* say what happens when a sum of masses is 0
   - *Needs* [What can one do with points when none of them is zero?](#affine): Averages step by step.
   - *Helped by* [What can be measured without a ruler?](#affine): What the ratios on the sides mean.
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): Three ratios come from masses exactly if their product round the triangle is $1$. In any network, steps come from heights exactly if every round trip adds up to $0$. That page also finds how many round trips one has to test.
6. **Where do the numbers of a plane come from?** **Exists:** `dev.geo.affine.coordinates.nine-players`. 5 atoms.
   - *Answer:* From its shifts. Suppose only that two points lie on one line, that there is one parallel through each point, and that Desargues's theorem holds. Then the shifts form a commutative group that carries any point to any other in one way, and the maps of this group that keep every direction form a division ring. With it the plane has coordinates. The numbers commute exactly when Pappus's theorem holds.
   - *Opening:* Four points, and all six pairs of them as lines. Each line has exactly one parallel through each point outside it. Which numbers does this plane have?
   - *Afterwards the reader can* construct shifts by parallelograms
   - *Afterwards the reader can* find the numbers of a small plane
   - *Afterwards the reader can* say what the theorems of Desargues and Pappus mean for calculation
   - *Needs* [What can one do with points when none of them is zero?](#affine): Shifts, and a space on which they act without a preferred point.
   - *Leads to* [How does one recognise a direct product from inside?](groups.md#direct): Two shifts in different directions commute because each keeps the lines of the other. That page has the same argument for any group. If two normal subgroups have only the identity in common, every element of one commutes with every element of the other.
7. **Must a map that keeps straight lines be linear?** **Exists:** `dev.geo.affine.lines.where-did-it-go`. 1 atoms.
   - *Answer:* For a bijection in dimension at least 2 over a field with more than two elements: up to a shift and an automorphism of the numbers, yes. A bijection that sends lines to lines keeps parallels, so it keeps parallelograms, so it keeps sums. Then it treats the multiples of every vector by one and the same rule, and this rule is an automorphism of the field. The real numbers have no automorphism except the identity. The complex numbers have others, and conjugation keeps all complex lines.
   - *Opening:* Someone rearranges the points of the plane. No point is lost or used twice, and the points of every straight line form a straight line again. Nothing is said about distances, and not even that neighbouring points stay near each other. Yet the new places are given by two formulas of the first degree. Why?
   - *Afterwards the reader can* prove that parallels go to parallels, and find where a third number is needed
   - *Afterwards the reader can* get a sum from a parallelogram and an automorphism from the multiples of a vector
   - *Afterwards the reader can* give a map that keeps lines and is not affine, over the complex numbers and in a space of eight points
   - *Afterwards the reader can* prove that the real numbers have only one automorphism
   - *Needs* [What can one do with points when none of them is zero?](#affine): What an affine map is.
   - *Needs* [When do two flat pieces of a space meet?](#affine): Two lines of a plane without a common point are parallel.
   - *Helped by* [How much of a map must one know to know all of it?](#affine): Counting the affine maps of a plane with four points.
   - *Helped by* [Where do the numbers of a plane come from?](#affine): There the numbers are made from the lines, so that it is less surprising that the lines keep them.
   - *Leads to* [How much of a projective map must one know to know all of it?](#projective): The same question for maps that may send a point to infinity.
   - *Leads to* [What do all algebraically closed fields have in common?](fields.md#transcendence): The real numbers have only one automorphism, and so every bijection of the real plane that sends lines to lines is affine. The complex numbers have very many. Each of them, applied to both coordinates, gives a bijection of $\mathbb{C}^2$ that sends lines to lines.
   - *Leads to* [For which $n$ does the stabiliser of a point in $S_n$ have a normal complement?](groups.md#complements): Over the field with two elements all $24$ rearrangements of the four points of the plane are affine. So $S_4$ is made of the four shifts and the six maps fixing one point. For five or more points $S_n$ does not split like this.
   - *For the writer:* Picture: the plane of two crossing lines, with a third point caught on a line through both; this is the step that needs a third number. Tools from elsewhere: what an automorphism of a field is, with conjugation as the example, and that between two real numbers lies a rational one. The proof is long. Divide it as the atom does, and let the reader do the case of dependent vectors. A second exercise: which bijections of a line keep its only line? This shows why the dimension must be at least 2.
8. **What does an average prove?** *(bridge)* **Exists:** `dev.geo.affine.average.ask-everybody`. 2 atoms.
   - *Answer:* That a question with a symmetry has a symmetric answer, if averages of answers are answers. Let a finite group with $N$ elements act on a non-empty flat by affine maps, and let it be possible to divide by $N$. Then the average of the points to which the group carries one point is left alone by the whole group. The points may be places, answers of an equation, projections or cosets. So one proof gives the centre of a figure, invariant complements and the conjugacy of complements. One flat, the ways to share a loaf among the elements of the group, decides for all others.
   - *Opening:* Three people share a loaf, $x+y+z=1$. The question treats them alike, and one of its answers does so too. If they have found a coin that cannot be cut, there are many answers and no such answer.
   - *Afterwards the reader can* look at all answers of a question at once and let its symmetries act on them
   - *Afterwards the reader can* replace something that has no averages by something that has them, a subspace by a projection
   - *Afterwards the reader can* say where the proof divides, and find a flat without a fixed point if one cannot divide
   - *Afterwards the reader can* state the theorem for points with a commutative group of shifts, without a field
   - *Needs* [What can one do with points when none of them is zero?](#affine): Averages of points, and the maps that respect them.
   - *Helped by* [Which groups can a figure in the plane have?](#plane-motions): The centre of a figure with finitely many symmetries is found by the same average.
   - *Helped by* [How many complements are there?](groups.md#complements): Complements of a normal subgroup, and an example where they are not conjugate.
   - *Helped by* [What does an isomorphism keep?](groups.md#homs): Homomorphisms of groups.
   - *Helped by* [Why is there always a basis?](linear.md#basis): A basis of a subspace can be completed to a basis of the space.
   - *Leads to* [What does averaging prove, and over what may one average?](groups.md#complete-reducibility): Over what else may one average? There compact groups and some infinite ones take the place of finite groups.
   - *Leads to* [How is the shadow of a vector computed?](linear.md#nearest): A finite group of real matrices leaves some inner product alone. For this inner product the vectors perpendicular to an invariant subspace form an invariant complement.
   - *Leads to* [When does the middle fall apart into the two ends?](algebra.md#sequences): A projection that keeps $W$ is a way back for the inclusion of $W$. The average makes a way back that agrees with the group.
   - *Leads to* [What does it mean to be free on something?](categories.md#free-forget): The maps from this flat to a flat $X$ that respect averages and the group correspond to the points of $X$. So it is free on one point.
   - Joins: [When does a subgroup map isomorphically onto the quotient?](groups.md#complements) · [What can be done to the plane without changing any distance?](#plane-motions) · [What is the nearest point of a subspace?](linear.md#nearest)
   - *For the writer:* The general theorem, for a torsor under a commutative group on which multiplication by $N$ is a bijection, and the flat that decides for all are proved in the page and need certificates. The conjugacy of complements is a use of the general theorem: the other complement acts on the cosets of the first. Do not claim that dividing by $N$ is necessary in each single case. The proof with an inner product needs positive weights and is a problem.

<a id="plane-motions"></a>

### What can be done to the plane without changing any distance?

Only shifts, turns, reflections and glides. A map that keeps distances is affine, although nothing was asked about lines, and three mirrors are enough for each of them. Each finite group of such maps consists of the turns by the parts of a full turn around one point, alone or together with mirrors through this point. In space there are five regular solids, and they add only three groups of rotations.

*What belongs here.* A reading belongs if its statements use lengths and right angles, and follow from the inner product.

1. **Which maps keep distances?** **Exists:** `dev.geo.motions.isometry.seven-trees`. 5 atoms.
   - *Answer:* Affine maps whose linear part keeps the inner product, and no others. For distances show which points lie between two others. Two lists of finitely many points with the same distances can be laid on each other, with at most one mirror for each point: the mirror between a point and its goal leaves alone everything that is already in place. So in the plane three mirrors are enough.
   - *Opening:* Two friends have the same list of all distances between seven trees, and each of them draws a plan from it. Can one plan always be laid on the other? And may one have to turn the paper over?
   - *Afterwards the reader can* prove that a map that keeps distances is affine, in two ways
   - *Afterwards the reader can* find the reflection that exchanges two points
   - *Afterwards the reader can* lay a figure on a congruent one with the help of mirrors
   - *Afterwards the reader can* decide from the distances whether two figures are congruent, and say why the sides of a quadrilateral are not enough
   - *Needs* [What can one do with points when none of them is zero?](#affine): Affine maps respect averages, and conversely.
   - *Needs* [How much of a map must one know to know all of it?](#affine): An affine map is known from its values at a frame.
   - *Needs* [What lies between two points, and between many?](#positive-weights): The two sides of a hyperplane.
   - *Leads to* [Which groups can a figure in the plane have?](#plane-motions): The maps that keep one figure form a group.
   - *Leads to* [How many mirrors does a symmetry need?](linear.md#form-symmetries): Every isometry of a Euclidean space of dimension $n$ is made of at most $n+1$ reflections. If it is linear, the least number is known exactly: it is $n$ minus the dimension of the space of vectors that stay where they are.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): A map that keeps all distances may leave no point in its place, as a shift shows. If a map shrinks all distances at least by one common factor $q<1$, and the space is complete and not empty, exactly one point stays.
   - *For the writer:* Picture: a triangle laid on a congruent one with three mirrors, one after the other. The two proofs differ in what they see: one computes the length of an error, the other asks when a detour is longer. Put the example with the corner beside the second. Tools from elsewhere: the inner product; do not assume more than its three laws. Say once what it adds to an affine space: lengths in different directions can be compared. The older atoms geo.plane.isometry and grp.linear.isometry-determined-by-three-points are the cases of coordinates and of the plane; say so. Problems: x.geo.motions.two-mirrors, x.geo.motions.mirror-path.
2. **Which groups can a figure in the plane have?** **Exists:** `dev.geo.motions.centre.impossible-brooch`. 5 atoms.
   - *Answer:* Every map of the plane that keeps distances is a shift, a turn, a reflection or a glide, or does nothing. The shifts form a normal subgroup, and what is left after they are forgotten is the part that fixes a point. If a figure has only finitely many symmetries, they have a common fixed point, and the group is cyclic or dihedral.
   - *Opening:* A figure in the plane can be turned into itself by a third of a full turn around one point and by a half turn around another point. Then it is not bounded. Why?
   - *Afterwards the reader can* find the kind of a map from its fixed points and from whether it turns the plane over
   - *Afterwards the reader can* find the common fixed point of a finite group as a centre
   - *Afterwards the reader can* list the possible groups of a bounded figure with finitely many symmetries
   - *Needs* [Which maps keep distances?](#plane-motions): Isometries are affine, and three mirrors are enough.
   - *Needs* [What does the twist of a semidirect product do?](groups.md#complements): Every isometry of the plane is a turn or reflection $A$ that fixes $0$, followed by a shift. Conjugation by $A$ makes the shift by $v$ into the shift by $Av$. This is the twist of a semidirect product.
   - *Leads to* [Which regular solids are there, and why no others?](#plane-motions): The same question in space.
   - *Leads to* [How many patterns can fill the plane?](groups.md#rotations): No symmetry of a bounded figure is a shift, except the one that moves nothing. The symmetries of a wallpaper contain shifts in two directions, none of them arbitrarily short. Up to isomorphism there are seventeen groups of this kind.
   - *For the writer:* Picture: the pinwheel and the regular pentagon, a group without and one with mirrors; and a row of footprints for the glide. The common fixed point is an average, the centre of one orbit, and an affine map keeps averages. The opening is answered by the commutator of the two turns: it is a shift, and it is not trivial because the centres are different. Repeated, it carries a point of the figure as far as one likes. Do this computation in the text. That a finite group has a common fixed point shows only that this group is infinite. The words cyclic, dihedral and orbit come from the first readings on groups; recall them.
3. **What does the right angle prove?** **Exists:** `dev.geo.motions.right-angle.squared-paper`. 4 atoms.
   - *Answer:* That squares of lengths add up. From this follow the circle over a segment, the construction of square roots, and the fact that no triangle with three equal sides has its corners on squared paper.
   - *Opening:* Try to draw a triangle with three equal sides on squared paper with all corners at crossings of the lines. With larger and larger triangles one comes as close as one likes, and one never succeeds.
   - *Afterwards the reader can* prove the theorem of Pythagoras by moving four triangles and by similar triangles, and say what each proof assumes
   - *Afterwards the reader can* find all points from which a segment is seen at a right angle
   - *Afterwards the reader can* use an area or a square of a length to show that a figure is impossible
   - *Needs* [Which maps keep distances?](#plane-motions): The inner product and its two rules.
   - *Leads to* [How is the shadow of a vector computed?](linear.md#nearest): By the theorem of Pythagoras the foot of the perpendicular from a point to a line is nearer to the point than any other point of the line. The same holds for every subspace of finite dimension in a space with an inner product.
   - *Leads to* [When is a prime a sum of two squares?](numbers.md#sums-squares): On paper with squares of side $1$ the distance of two crossings is $\sqrt{a^2+b^2}$ with whole numbers $a$ and $b$. So $\sqrt5$ is such a distance and $\sqrt3$ is not. For which primes $p$ is $\sqrt p$ one?
   - *For the writer:* With an inner product the theorem of Pythagoras is one line. The proofs by triangles start from areas, congruence and similarity instead; say what each of them takes for granted. The area of a triangle with corners on squared paper needs a line of its own. The inequality of Ptolemy and the theorem of Varignon stand beside this as facts on four points; the second uses no length at all. Picture: the circle over a segment with one right angle in it, and its foot. Problem: x.geo.motions.right-angle.
4. **Which regular solids are there, and why no others?** *(bridge)* **Exists:** `dev.geo.motions.solids.three-pentagons`. 4 atoms.
   - *Answer:* Five. Around each corner there must be room for at least three equal regular polygons, which leaves five cases. A count of corners, edges and faces leaves the same five without angles. The five solids exist, and their rotations form only three groups, which appear again in the list of all finite groups of rotations.
   - *Opening:* Six equal triangles around a point lie flat, and so do four squares and three hexagons. Three regular pentagons leave a gap. What can be folded up from such corners?
   - *Afterwards the reader can* find the five cases by a count of corners, edges and faces
   - *Afterwards the reader can* match the solids with the groups of rotations
   - *Needs* [Which groups can a figure in the plane have?](#plane-motions): Finite groups of isometries.
   - Joins: [Which groups can be the symmetries of a pattern or a solid?](groups.md#rotations) · [How can someone inside a surface know that it is curved?](#inside-surface) · [What does an alternating sum know about a space?](topology.md#euler)
5. **What does a group leave alone?** *(bridge)* **Exists:** `dev.geo.motions.invariants.rubber-sheet`. 1 atoms.
   - *Answer:* Exactly the quantities that are constant on its orbits. So a map that carries one figure to another proves that nothing distinguishes them, and if all figures are in one orbit, a kept statement needs to be tested on one of them only. A larger group keeps less. Conversely, on a finite set one relation with enough places tells the whole group. On an infinite set relations with finitely many places see a map only on finite lists.
   - *Opening:* A triangle is drawn on a rubber sheet, and the sheet is stretched. Lengths and right angles are lost. How can one be certain that no clever construction finds a number for two points that is the same before and after?
   - *Afterwards the reader can* prove that something cannot be measured by carrying one figure to another
   - *Afterwards the reader can* find all kept quantities from the orbits
   - *Afterwards the reader can* say which maps keep a statement, and test it on the best figure of an orbit
   - *Afterwards the reader can* write down a relation that only the elements of a given finite permutation group keep
   - *Needs* [Which maps keep distances?](#plane-motions): The maps that keep distances, the first group of the list.
   - *Needs* [How much of a map must one know to know all of it?](#affine): An affine map is decided by three points, whose images may be chosen.
   - *Helped by* [What does a photograph of a plane keep?](#projective): Photographs, and the cross ratio of four points.
   - *Helped by* [How likely is it that two elements commute?](groups.md#orbit-counting): Orbits of a group on pairs of elements.
   - *Helped by* [What is the sign of a permutation?](groups.md#cycles): Even and odd permutations, for a group that relations with few places cannot see.
   - *Leads to* [Is there always a reason why an operation cannot be built?](algebra.md#two-orders): Operations with several inputs take the place of bijections. On a finite set relations tell again what can be built.
   - *Leads to* [What can a language say about the elements of a structure?](logic.md#sentences): What can be said is kept by all symmetries. But something may be kept by all of them, and no sentence says it.
   - *Leads to* [What does a subspace become among the measurements?](linear.md#dual): Vectors and equations are the two sides, and the closed sets are the subspaces.
   - *Leads to* [Why is nothing lost in either direction?](fields.md#galois): For a finite Galois extension the two sides are automorphisms and elements of the field, and again every subgroup is closed.
   - Joins: [What is geometry before anyone has chosen an origin?](#affine) · [What survives when only straight lines are kept?](#projective) · [When do two orders answer each other?](algebra.md#two-orders) · [What is a sentence, and when is it true?](logic.md#sentences)
   - *For the writer:* The statements on kept quantities, on the relation that knows the group, on even permutations and on infinite sets are proved in the page and need certificates. Do not say that the statement on heights is not kept. It is true for every triangle, so it is constant. One only cannot see this in advance.

<a id="triangle"></a>

### What does a triangle know?

1. **When do three lines meet in a point?** 4 atoms.
2. **Which points belong to a triangle?** 6 atoms.
3. **How are its circles placed?** 3 atoms.
   - *Needs, traced:* [Which points belong to a triangle?](#triangle)
4. **Why do strange triangles come out equilateral?** *(tangent)* 3 atoms.

<a id="circles"></a>

### What survives when circles may become lines?

1. **What does inversion keep?** 4 atoms.
   - *Needs, traced:* [Which maps of the sphere are these?](#circles) · [How much of a matrix can be read off from lines?](groups.md#gl) · [What does the right angle prove?](#plane-motions)
2. **How do circles fit together?** 5 atoms.
   - *Needs, traced:* [What does inversion keep?](#circles)
3. **Which maps of the sphere are these?** 4 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [What does a determinant say where one cannot divide?](linear.md#determinant) · [Which groups are sharply transitive on triples?](groups.md#multiply)

<a id="incidence"></a>

### What does a set of points force on its lines?

1. **Is there a line through exactly two points?** 3 atoms.
   - *Needs, traced:* [How is a product of sums bounded?](analysis.md#inequalities-ana)
2. **How often can points and lines meet?** 4 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence) · [How is a product of sums bounded?](analysis.md#inequalities-ana)
3. **How much area does a lattice polygon have?** *(tangent)* 3 atoms.
   - *Needs, traced:* [How does a matrix describe an abelian group?](groups.md#fg-abelian) · [How many lattice points are there?](#lattice-points)

## Lines only

Projective geometry and conics.

<a id="projective"></a>

### What survives when only straight lines are kept?

Neither lengths nor midpoints nor parallels. Under projective maps the cross ratio of four points on a line is kept, and over the real numbers every bijection that keeps lines is a projective map. To say this without exceptions one adds to every affine space its directions as points at infinity. Then two lines of a plane always meet, a photograph of a plane is given by a linear map with one dimension more, four points take the place of three, and in every theorem on all such spaces of one finite dimension over a field points and hyperplanes may change places. Conversely, the figures of Pappus and Desargues decide whether a plane that is made only of points and lines comes from numbers.

*What belongs here.* A reading belongs if its statements are about points, lines and flats and stay true under every projective map. Curves of degree two have an inquiry of their own.

1. **What is a point at infinity?** **Exists:** `dev.geo.infinity.height.two-rails`. 4 atoms.
   - *Answer:* A direction. Put a plane at the height 1 above the zero of a space. Every point of the plane is a line through zero, and the lines through zero that never reach the plane are its directions. So all lines through zero together are the plane with its points at infinity, one for each class of parallel lines. With them the formula for the dimension of an intersection has no exceptions.
   - *Opening:* Two parallel rails run straight towards the horizon. On a drawing they meet there. On the ground they never do. So of what is that point the picture?
   - *Afterwards the reader can* find the points at infinity of a flat
   - *Afterwards the reader can* pass from equations with a constant term to homogeneous equations and back
   - *Afterwards the reader can* compute the dimension of the intersection of two flats from that of their join
   - *Afterwards the reader can* explain why a line gets one point at infinity and not two
   - *Needs* [When do two flat pieces of a space meet?](#affine): Flats, directions, and the two cases in the formula for the dimension.
   - *Needs* [What can one do with points when none of them is zero?](#affine): The sum of the weights is the height.
   - *Leads to* [What does a photograph of a plane keep?](#projective): The maps between such planes.
   - *Leads to* [Why do distances, cones and equations give the same curves?](#conics): Circle, parabola and hyperbola differ only in their points at infinity.
   - *Leads to* [How does one count a meeting point?](#bezout): With points at infinity the number of common points of curves can be counted.
   - *For the writer:* Picture: a plane at the height 1 over a point, with one line through the point that meets the plane and one that does not; beside it two parallel lines of the plane and the two planes through the point that contain them, which meet in a line of height 0. The height is the sum of the weights from the reading on averages: height 1 is a point, height 0 a shift. This is the place to see why. A projective space is a quotient, namely of the vectors different from 0 by the factors; name it. The axioms of a projective plane come second here, as what remains true if one forgets the numbers. Tools from elsewhere: the dimension formula for subspaces. The height is written first in the new atoms and last in geo.projective.plane. Choose one order for the reading and say so.
2. **What does a photograph of a plane keep?** **Exists:** `dev.geo.infinity.cross-ratio.the-car`. 4 atoms.
   - *Answer:* Straight lines, and on each line the cross ratio of four points. Taking a picture is a linear map between spaces of three dimensions, seen on the lines through zero. If it sends infinity to infinity, it is an affine map, and then it also keeps ratios. The ratio of an affine line is itself a cross ratio, with the point at infinity as one of the four points.
   - *Opening:* On a photograph of a straight railway line the first three sleepers are at 0, 10 and 15 millimetres. Where is the fourth? And where does the line end?
   - *Afterwards the reader can* compute the picture of a point under a central projection
   - *Afterwards the reader can* decide whether a projective map is affine
   - *Afterwards the reader can* compute a cross ratio, also with a point at infinity, and use it to find a point
   - *Afterwards the reader can* construct the fourth harmonic point with a ruler
   - *Needs* [What is a point at infinity?](#projective): Homogeneous coordinates and the hyperplane at infinity.
   - *Needs* [What can be measured without a ruler?](#affine): The ratio on a line.
   - *Helped by* [How much of a map must one know to know all of it?](#affine): The splitting of an affine map.
   - *Leads to* [How much of a projective map must one know to know all of it?](#projective): Three points of a line are enough to know such a map. How many of a plane?
   - *Leads to* [Which maps of the sphere are these?](#circles): On the line of complex numbers these maps send circles to circles.
   - *Leads to* [What lies between two points, and between many?](#positive-weights): What a photograph does to the points between two others.
   - *For the writer:* Picture: an eye, two planes and the ray through both; and a quadrilateral with its two diagonal points and the four harmonic points on the line through them. Say why the ratio is not kept: the point at infinity moves, and it is one of the four points of the cross ratio. The refuted claim breaks at exactly this step. The quadrilateral also constructs midpoints with a ruler if a parallel to the segment is given; the remark after the proof says how, and the reader should do it. In the cross ratio the letters A to D are points of one line, in the quadrilateral they are its corners: use other letters in one of the two. Problems: x.geo.infinity.sleepers, x.geo.infinity.conics, and for readers of `positive-weights` x.geo.infinity.convex.
3. **How much of a projective map must one know to know all of it?** **Exists:** `dev.geo.infinity.frames.boat-in-the-painting`. 2 atoms.
   - *Answer:* In a plane, the images of four points of which no three lie on one line, and they may be chosen freely. So the lists of such points are a torsor under the group of projective maps. And from dimension 2 on one need not even know that the map is projective: over the real numbers every bijection that sends lines to lines is.
   - *Opening:* A painting hangs in a hall, and a photograph shows it from the side. One wants to compute how it looks from the front, and nobody knows where the camera stood. Is it enough to know the width of the frame? Is the height needed, too?
   - *Afterwards the reader can* find the projective map with given images of four points
   - *Afterwards the reader can* explain why the fourth point is needed, and why it is enough
   - *Afterwards the reader can* deduce the theorem on maps that keep lines from the one for affine spaces
   - *Needs* [What does a photograph of a plane keep?](#projective): Projective maps, and the affine ones among them.
   - *Needs* [Must a map that keeps straight lines be linear?](#affine): The theorem for affine spaces.
   - *Helped by* [How much of a map must one know to know all of it?](#affine): The same question for affine maps, with three points.
   - *Leads to* [What do Pappus and Desargues know about numbers?](#projective): If a plane is given by its lines alone, the numbers must be found first.
   - *Leads to* [Which groups are sharply transitive on triples?](groups.md#multiply): For three different points of a projective line and three different places on it, exactly one projective map sends the points to the places in the given order. Which other groups of permutations have this property for lists of three points?
   - *Leads to* [How is a simple group of order $168$ pinned down?](groups.md#no-simple-order): The projective line over the numbers modulo $7$ has eight points, and three different ones are a frame. So there are $8 \cdot 7 \cdot 6 = 336$ projective maps. Half of them form the only simple group with $168$ elements.
   - *For the writer:* Picture: the painting as a quadrilateral and as a rectangle, with the crossing of the diagonals in both. The torsor is met again: shifts and points, affine maps and frames, projective maps and projective frames. Put the three in one table with the number of points, n+1 and n+2. The atom on frames writes n for the dimension of the vector space, one more than that of our projective space, and its frames have n+1 points where we count one more than the dimension plus 1, and PGL is the group of projective maps; translate it. The computation for the kite in geo.infinity.false-four-points.witness is the example. The step from "every three span" to "one common factor" is the whole proof for frames. The proof on lines removes a hyperplane and uses the theorem for what is left; the field with two elements needs its own three lines.
4. **What if points and equations change places?** *(bridge)* **Exists:** `dev.geo.infinity.duality.off-the-paper`. 4 atoms.
   - *Answer:* A hyperplane is a linear equation up to a factor, and so it is a point of another projective space. Every relation between flats is turned round: contained becomes contains, and the join becomes the intersection. So each theorem on points and lines of the plane gives a second one. The theorem of Desargues gives its own converse. In linear algebra this is the passage from a space to its dual.
   - *Opening:* Two points determine a line, and two lines determine a point. The sentences differ only by an exchange of two words. Can one always do this?
   - *Afterwards the reader can* find the dual of a statement and of a figure
   - *Afterwards the reader can* translate between a subspace and the equations that hold on it
   - *Afterwards the reader can* prove the theorem of Desargues with three sums, and get its converse from duality
   - *Afterwards the reader can* say what exactly has to be known before a theorem may be dualised
   - *Needs* [What is a point at infinity?](#projective): Flats, joins and intersections.
   - *Needs* [What does a subspace become among the measurements?](linear.md#dual): Let $W$ have dimension $3$. A line of the projective plane of $W$ is a plane $U$ in $W$. The linear functions that are $0$ on $U$ form a space of dimension $1$, and this is a point of the projective plane of $W^*$.
   - *Leads to* [What certifies that there is none?](linear.md#inequalities): A linear equation $f=0$ stays the same if $f$ is multiplied by any number other than $0$, an inequality $f\ge0$ only for positive numbers. It follows from finitely many $f_i\ge0$ over $\mathbb{R}$ exactly if $f=\sum c_if_i$ with all $c_i\ge0$.
   - *Leads to* [What do Pappus and Desargues know about numbers?](#projective): The theorem of Desargues as a law of calculation.
   - Joins: [What do the linear measurements of a space know about it?](linear.md#dual)
   - *For the writer:* This is the bridge between linear algebra and geometry. The theorem on it is geo.infinity.duality, which in linear algebra is the theorem on annihilators. Recall from lin.further.annihilators what is used, and translate the matrix language of grp.linear.points-and-hyperplanes. Picture: the figure of Desargues, ten points and ten lines, drawn twice, the second time with every point replaced by a line. Name duality. Say that the space and its dual are not the same: a choice is needed to compare them, and the group acts differently on both. Problem: x.geo.infinity.dual-desargues.
5. **What do Pappus and Desargues know about numbers?** **Exists:** `dev.geo.projective.moulton.half-of-glass`. 4 atoms.
   - *Answer:* The theorem of Pappus says that the multiplication of the numbers is commutative. The theorem of Desargues says that there are numbers at all, as the next reading shows: there are planes made only of points and lines in which it is false. That three diagonal points lie on one line says that 1 + 1 = 0.
   - *Opening:* Bend some of the lines of the plane at the vertical axis, all by the same rule. Two points still determine one line. Which theorem of geometry is now false?
   - *Afterwards the reader can* translate a figure into a law of calculation
   - *Afterwards the reader can* find in the plane of Moulton a figure of Desargues that does not close
   - *Needs* [What if points and equations change places?](#projective): The theorem of Desargues over a field.
   - *Helped by* [Where do the numbers of a plane come from?](#affine): The same in the affine plane, with the construction of the numbers.
6. **When does a plane made only of points and lines have coordinates?** **Exists:** `dev.geo.projective.order.one-picture-in-common`. 4 atoms.
   - *Answer:* If the theorem of Desargues holds in it. A finite plane has n squared plus n plus 1 points for some number n. If n is a power of a prime, there is one. For other n none is known, and for some, such as 6, there is a proof that there is none.
   - *Opening:* There is a plane with 7 points and 7 lines, one with 13, one with 21 and one with 31, and in each of them any two lines meet and any two points are joined. The next number would be 43. Is there one?
   - *Afterwards the reader can* translate between finite planes and families of Latin squares
   - *Afterwards the reader can* use the theorem of Bruck and Ryser to exclude an order
   - *Needs* [What is a point at infinity?](#projective): The axioms of a projective plane and its order.
   - *Needs* [What do Pappus and Desargues know about numbers?](#projective): What the theorem of Desargues means for the numbers.
   - *Needs* [Where do the numbers of a plane come from?](#affine): The shifts of a plane without coordinates.
   - *For the writer:* The theorem on coordinates and the one on Latin squares are about affine planes. Say that a projective plane without one of its lines is an affine plane, and that geo.projective.completion leads back. The proof of the theorem of Bruck and Ryser uses the theorems on sums of two and of four squares; state them.

<a id="conics"></a>

### What is a conic?

1. **Why do distances, cones and equations give the same curves?** 6 atoms.
2. **Where do rays of light go?** 4 atoms.
   - *Needs, traced:* [Why do distances, cones and equations give the same curves?](#conics) · [What does an invertible derivative give?](analysis.md#implicit)
3. **How many points fix a conic?** 6 atoms.
   - *Needs, traced:* [How does one count a meeting point?](#bezout)
4. **When does a chain of tangents close?** 3 atoms.

## Curves and surfaces

Curvature, seen from outside and from inside.

<a id="curves"></a>

### What does bending say about a curve?

1. **Does curvature determine a curve?** 3 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](analysis.md#contraction) · [How does one measure the angle along a path?](topology.md#loops-first)
2. **What must every closed curve do?** 6 atoms.
3. **Which curves roll, swing and keep their width?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Is there a best one at all?](analysis.md#best-function) · [How is a linear law of change solved?](linear.md#exponential) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [Which areas can be calculated?](analysis.md#riemann-integral)

<a id="inside-surface"></a>

### How can someone inside a surface know that it is curved?

1. **How is bending measured?** 3 atoms.
   - *Needs, traced:* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
2. **What does not change when a surface is bent?** 2 atoms.
   - *Needs, traced:* [How is bending measured?](#inside-surface)
3. **What is a straight path, and when is it shortest?** 4 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](analysis.md#contraction) · [What does an invertible derivative give?](analysis.md#implicit) · [What does carrying a direction round a loop do to it?](#riemannian)
4. **What does the total curvature know?** 4 atoms.
   - *Needs, traced:* [How often does a map cover a sphere?](topology.md#degree) · [How is bending measured?](#inside-surface)

<a id="riemannian"></a>

### What does a bound on curvature forbid?

1. **What does carrying a direction round a loop do to it?** 4 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](analysis.md#contraction)
2. **When can every two points be joined?** 3 atoms.
   - *Needs, traced:* [What does an invertible derivative give?](analysis.md#implicit) · [What is a straight path, and when is it shortest?](#inside-surface) · [What does carrying a direction round a loop do to it?](#riemannian)
3. **What do neighbouring geodesics do?** 3 atoms.
   - *Needs, traced:* [What is a straight path, and when is it shortest?](#inside-surface) · [What does carrying a direction round a loop do to it?](#riemannian) · [When can every two points be joined?](#riemannian)
4. **What does curvature say about the whole space?** 5 atoms.
   - *Needs, traced:* [What can be lifted?](topology.md#coverings) · [What does carrying a direction round a loop do to it?](#riemannian) · [What do neighbouring geodesics do?](#riemannian) · [When can every two points be joined?](#riemannian)
5. **What can be heard of a shape?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What is a weak derivative worth?](analysis.md#distributions) · [When does a weak solution exist?](analysis.md#distributions) · [Why do the coefficients determine the function?](analysis.md#fourier-series) · [How is a function recovered from its transform?](analysis.md#fourier-transform)

<a id="hyperbolic"></a>

### What if there is more than one parallel?

1. **What does the hyperbolic plane look like from inside?** 4 atoms.
   - *Needs, traced:* [Which maps of the sphere are these?](#circles)
2. **What do angles determine?** 4 atoms.
   - *Needs, traced:* [What does the hyperbolic plane look like from inside?](#hyperbolic) · [What are its motions?](#hyperbolic) · [What does a determinant do to volume?](analysis.md#measure)
3. **What are its motions?** 4 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [Which maps of the sphere are these?](#circles) · [What does the hyperbolic plane look like from inside?](#hyperbolic)
4. **Which triangles tile which surface?** *(tangent)* 6 atoms.
   - *Needs, traced:* [Which few permutations give all of them?](groups.md#cycles) · [What does not change when a surface is bent?](#inside-surface) · [What is the largest group that obeys given relations?](groups.md#presentations)

## Convexity

Flat walls and what they force.

<a id="positive-weights"></a>

### What changes when the weights must not be negative?

Lines shrink to segments, and flats become convex sets, of which there are very many more. What is lost is the easy way to describe them by equations. What is gained is a second side: a hyperplane now has two sides, and to change sides one must cross it. A convex set is described from inside, by averages of its points. A closed convex set in a real space of finite dimension is also described from outside, by its walls: for every point outside there is one that cuts it off. This is a theorem, and it uses the real numbers.

*What belongs here.* A reading belongs if its statements use the order of the numbers and averages, and need neither the theorem of Helly nor extreme points. These have an inquiry of their own, for which this one is the preparation.

1. **What lies between two points, and between many?** **Exists:** `dev.geo.between.hull.the-dog-is-home`. 5 atoms.
   - *Answer:* The averages with weights that are not negative. Together they form the smallest convex set around the given points, the hull. Shadows of hulls are hulls of shadows. A hyperplane cuts the space into two convex sides, and a closed path with no corner on it crosses it an even number of times. The three lines through the sides of a triangle cut the plane into seven parts and not into eight, because three negative numbers cannot have the sum 1, and all other patterns of signs occur.
   - *Opening:* Draw a closed path with twenty corners, as tangled as you like, and a straight line that avoids the corners. Count how often the path crosses the line. The number is even. Why?
   - *Afterwards the reader can* find the convex hull of a few points, and write each of its points as an average
   - *Afterwards the reader can* prove that a set is convex, or find a segment that leaves it
   - *Afterwards the reader can* tell from the values of an affine function where a segment crosses a hyperplane
   - *Afterwards the reader can* say which patterns of signs the barycentric coordinates can have, and where each of them lies
   - *Needs* [What can one do with points when none of them is zero?](#affine): Averages, and taking them step by step.
   - *Needs* [How much of a map must one know to know all of it?](#affine): Barycentric coordinates.
   - *Needs* [When do two flat pieces of a space meet?](#affine): Flats and hyperplanes, and one equation for a hyperplane.
   - *Leads to* [When does a wall fit between two sets?](#positive-weights): A hyperplane has two sides. When can two sets be put on different sides?
   - *Leads to* [What do few points decide?](#helly): How many points does one need for an average?
   - *Leads to* [What does a photograph of a plane keep?](#projective): Betweenness is also kept by a photograph, as long as nothing disappears at infinity.
   - *For the writer:* Picture: a triangle with its three lines, each of the seven parts marked with its three signs. Give one hull with numbers, one set that is not convex with a segment that leaves it, and one crossing computed from two values. The hull is a closure: the smallest set of a kind around a given one, as for subgroups and flats. Name it so, and compare the two descriptions, from above by an intersection and from below by averages. Say what an ordered field is by the rational and the real numbers, and that the complex numbers cannot be ordered, so that "between" has no meaning there. Tools from elsewhere: induction. The proof for the closed path is a product of signs in which every sign occurs twice. Let the reader find it before it is told. For triangles the statement was found missing in Euclid by Pasch. Problems: x.geo.between.four-points, and for readers who know closed sets x.geo.between.midpoints. x.geo.between.keep-segments needs the theorem of affine/maps-that-keep-lines; offer it only to those who have read it.
2. **When does a wall fit between two sets?** **Exists:** `dev.geo.between.wall.sea-and-garden`. 3 atoms.
   - *Answer:* For two convex sets that are not empty and have no common point, in a real space of finite dimension, always, if they may touch the wall. Over any ordered field and in any dimension the space can at least be divided into two convex parts, one around each set. But the border of these parts may be missing. It is missing at the square root of 2 on the line of rational numbers, and in a space of polynomials there is no hyperplane between zero and the polynomials with a positive leading coefficient. Between two closed sets there need not be any room.
   - *Opening:* Take the half of the plane below the horizontal axis, with the axis, and the region above the curve y = 1/x for positive x. They never meet. Draw a straight line between them that touches neither.
   - *Afterwards the reader can* find the hull of two convex sets by drawing segments
   - *Afterwards the reader can* follow the construction of a largest convex set that avoids another one
   - *Afterwards the reader can* find a separating hyperplane from the differences of points
   - *Afterwards the reader can* say where finite dimension, the real numbers and compactness are used, with an example for each
   - *Afterwards the reader can* describe a closed convex set by half-spaces
   - *Needs* [What lies between two points, and between many?](#positive-weights): Hulls, and the two sides of a hyperplane.
   - *Helped by* [What is left of distance when only the open sets are kept?](topology.md#opens): A set is closed if the points outside it form an open set. If two non-empty convex sets in $\mathbb{R}^n$ have no common point, one is closed and the other closed and bounded, then a wall fits between them that touches neither.
   - *Leads to* [When can a wall be put between?](#helly): What walls say about the points of a convex set, and which of them are corners.
   - *Leads to* [What certifies that there is none?](linear.md#inequalities): If finitely many linear inequalities over $\mathbb{R}$ have no common solution, one can add multiples of them, with factors that are not negative, and get $0\le-1$. The factors come from a wall between a closed convex cone and a point outside it.
   - *For the writer:* Picture: a half-plane and a branch of a hyperbola with the only line that fits between them; and the triangle of three points with a segment entering it, for the proof of the division. Tools from elsewhere: Zorn's lemma, which may be replaced by adding one point after another if the space is countable; compactness of the sphere; least upper bounds. State each of them in the text before it is used, with "if any finitely many of the closed sets meet, all of them meet". Three of the refuted claims remove one assumption each: put each beside the step where the assumption is used. The fourth, on the hull of a closed set, belongs to the step in which the hull of finitely many points is closed. A second surprise after the opening: on the rational line paint red every negative number and every number whose square is less than 2, and the rest blue. No red number lies between two blue ones, and no blue one between two red ones, and there is no border. This division is a cut in the sense of Dedekind. Say so. The proof that takes a wall for finitely many steps and then for all is a compactness argument; name it. The separation of a point from a closed convex set (geo.convex.separation) is taken up in `helly`. Prove it here in a few lines by the nearest point, since otherwise the case of one point looks circular. Say that "wall" means a hyperplane that separates, and that both sets may lie in the wall. Problem: x.geo.between.half-spaces.

<a id="helly"></a>

### When must many convex sets share a point?

1. **What do few points decide?** 6 atoms.
2. **When can a wall be put between?** 4 atoms.
   - *Needs, traced:* [What do few points decide?](#helly)

<a id="lattice-points"></a>

### When must a convex body contain a lattice point?

1. **What does volume force?** 6 atoms.
2. **What is a good basis of a lattice?** 3 atoms.
   - *Needs, traced:* [What does volume force?](#lattice-points)
3. **How many lattice points are there?** 7 atoms.
   - *Needs, traced:* [In how many ways can one choose?](combinatorics.md#counting-means) · [Can a set without lattice points be thick?](#lattice-points)
4. **Can a set without lattice points be thick?** *(tangent)* 4 atoms.
   - *Needs, traced:* [In how many ways can one choose?](combinatorics.md#counting-means) · [What does volume force?](#lattice-points) · [What prevents a matching?](combinatorics.md#matching-c)
   - *Missing, construction:* The reduced basis of Lenstra, Lenstra and Lovász, with its bounds and running time. Ticket 1004 (X46, lattices and reduction) was set aside. This and the next two lines stand for it.
   - *Missing, statement:* Minkowski's second theorem on successive minima. Part of ticket 1004.
   - *Missing, statement:* Babai's nearest plane algorithm and its error; an integer relation or a small root found by reduction. Part of ticket 1004.
5. **Why does a convex body bound a class number?** *(bridge)* 7 atoms.
   - *Needs, traced:* [What does volume force?](#lattice-points) · [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers)
   - Joins: [How do primes behave in larger rings of numbers?](numbers.md#ideals)

<a id="polytopes"></a>

### How many faces can a polytope have?

1. **What is a face?** 3 atoms.
   - *Needs, traced:* [When can a wall be put between?](#helly) · [What certifies that there is none?](linear.md#inequalities)
2. **Which counts are possible?** 3 atoms.
   - *Needs, traced:* [What is a face?](#polytopes)
3. **What do the edges alone determine?** *(tangent)* 1 atoms.
   - *Needs, traced:* [What is a face?](#polytopes) · [Which counts are possible?](#polytopes)

<a id="cut-and-paste"></a>

### When can one solid be cut up and made into another?

1. **Is equal area enough?** 2 atoms.
   - *Needs, traced:* [What is a face?](#polytopes)
2. **When does a frame stand still?** 4 atoms.
   - *Needs, traced:* [How does one check a factorisation in many variables without multiplying out?](rings.md#polynomials) · [How does the rank show without any choice?](linear.md#rank) · [Why is the row rank the column rank?](linear.md#rank)
3. **Can a closed surface move?** 3 atoms.
   - *Needs, traced:* [When does a frame stand still?](#cut-and-paste) · [Why does the count not depend on the cutting?](topology.md#euler) · [What does an invertible derivative give?](analysis.md#implicit) · [What is a face?](#polytopes) · [Which counts are possible?](#polytopes)

<a id="isoperimetric"></a>

### Which shape encloses the most?

1. **Why the circle?** 3 atoms.
   - *Needs, traced:* [What does smoothness do to coefficients?](analysis.md#fourier-series) · [Why do the coefficients determine the function?](analysis.md#fourier-series) · [What do needles know about length?](#isoperimetric) · [What does a determinant do to volume?](analysis.md#measure)
2. **Why the ball?** 5 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral)
3. **What do needles know about length?** *(tangent)* 8 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [What does a determinant do to volume?](analysis.md#measure)

<a id="high-dim"></a>

### What is strange about convex bodies in many dimensions?

1. **How far is a norm from a Euclidean one?** 5 atoms.
2. **What do slices and sections look like?** 4 atoms.
   - *Needs, traced:* [What is the Gamma function?](analysis.md#continuation) · [When can a wall be put between?](#helly) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [Why the ball?](#isoperimetric) · [May one integrate in either order?](analysis.md#limit-integral)

<a id="packing"></a>

### How tightly can balls be packed?

1. **How is a packing bounded from above?** 4 atoms.
   - *Needs, traced:* [How does one take the mean over infinitely many elements?](groups.md#compact-groups) · [What does a determinant do to volume?](analysis.md#measure) · [How does orthogonality make a recursion?](analysis.md#orthogonal-polys) · [Which lattices are best?](#packing)
2. **Which lattices are best?** 5 atoms.

## Equations

Shapes given by polynomials.

<a id="varieties-dict"></a>

### What do equations know about their solutions, and solutions about their equations?

1. **What is a variety?** 6 atoms.
   - *Needs, traced:* [What do points say about polynomials?](rings.md#nullstellensatz)
2. **What do fibres and projections do?** 2 atoms.
   - *Needs, traced:* [What does one equation do?](rings.md#dimension-ring) · [Which primes lie over a given one?](rings.md#integral) · [Why are maximal ideals points?](rings.md#nullstellensatz) · [What is a variety?](#varieties-dict)
3. **What space do all the lines form?** 2 atoms.
4. **Why are there twenty-seven lines?** 4 atoms.
   - *Needs, traced:* [How does one count a meeting point?](#bezout) · [Do two polynomials share a root, if nobody can find the roots?](rings.md#polynomials)
5. **Which classical curves and surfaces should one know?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Which curves can be drawn by a formula?](#cubic-group) · [How much of a matrix can be read off from lines?](groups.md#gl) · [How is a form made diagonal?](linear.md#quadratic) · [What is a variety?](#varieties-dict)

<a id="bezout"></a>

### In how many points do two curves meet?

1. **How does one count a meeting point?** 5 atoms.
2. **What do many common points force?** 3 atoms.
   - *Needs, traced:* [How does one count a meeting point?](#bezout)
3. **What does a curve look like at a bad point?** 5 atoms.
   - *Needs, traced:* [When does a factorisation lift?](rings.md#completion)

<a id="cubic-group"></a>

### Why can the points of a cubic be added?

1. **Why is the addition associative?** 3 atoms.
   - *Needs, traced:* [How does one count a meeting point?](#bezout) · [What do many common points force?](#bezout)
2. **What do doubly periodic functions have to do with it?** *(bridge)* 5 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](analysis.md#holomorphic)
   - Joins: [Which functions repeat in two directions?](analysis.md#elliptic-functions)
3. **Which curves can be drawn by a formula?** *(tangent)* 3 atoms.
   - *Needs, traced:* [Can fractions help to factor an integer polynomial?](rings.md#polynomials) · [What does a small field see in a larger one?](fields.md#seen-from-below) · [Is every field between $k$ and $k(t)$ again a field of rational functions?](fields.md#transcendence)

<a id="riemann-surfaces"></a>

### How many functions have only the poles one allows?

1. **What does one complex coordinate force on a surface?** 4 atoms.
   - *Needs, traced:* [How rigid is such a function?](analysis.md#holomorphic) · [What does an invertible derivative give?](analysis.md#implicit) · [Why does unique factorisation survive one more variable?](rings.md#polynomials) · [What happens near a hole?](analysis.md#residues)
2. **What does counting branch points give?** 5 atoms.
   - *Needs, traced:* [How do coverings match subgroups?](topology.md#coverings) · [What can be lifted?](topology.md#coverings) · [What does one complex coordinate force on a surface?](#riemann-surfaces)
3. **What corrects the first count of functions with given poles?** 3 atoms.
   - *Needs, traced:* [How do complex coordinates split the holes?](#harmonic-forms) · [What happens near a hole?](analysis.md#residues) · [What does counting branch points give?](#riemann-surfaces) · [What does one complex coordinate force on a surface?](#riemann-surfaces)
4. **Which points can be the zeros and poles of one function?** 2 atoms.
   - *Needs, traced:* [How do complex coordinates split the holes?](#harmonic-forms) · [How rigid is such a function?](analysis.md#holomorphic) · [What does an invertible derivative give?](analysis.md#implicit) · [What happens near a hole?](analysis.md#residues) · [What corrects the first count of functions with given poles?](#riemann-surfaces) · [What does counting branch points give?](#riemann-surfaces) · [What does one complex coordinate force on a surface?](#riemann-surfaces)

<a id="schemes"></a>

### What is gained by treating every ring as a space of functions?

1. **What is an affine scheme?** 6 atoms.
   - *Needs, traced:* [What is a sheaf?](topology.md#sheaves)
2. **What is a scheme known by?** 4 atoms.
   - *Needs, traced:* [What is an affine scheme?](#schemes)
3. **What replaces Hausdorff and compact?** 2 atoms.
   - *Needs, traced:* [What is an integral element?](rings.md#integral) · [Which primes lie over a given one?](rings.md#integral) · [What may be checked near each point?](rings.md#local) · [What is an affine scheme?](#schemes) · [What is a scheme known by?](#schemes) · [What do many coprime ideals give?](rings.md#split-ring)
4. **What does $\operatorname{Spec} \mathbb{Z}$ know about primes and curves?** *(bridge)* 4 atoms.
   - *Needs, traced:* [What can be lifted?](topology.md#coverings) · [What do modules over such a ring look like?](rings.md#dedekind) · [Which rings have this property?](rings.md#dedekind) · [Which primes lie over a given one?](rings.md#integral) · [What are the modules over a principal ideal domain?](rings.md#pid-modules) · [What does counting branch points give?](#riemann-surfaces) · [What do many coprime ideals give?](rings.md#split-ring) · [How does one tell two surfaces apart?](topology.md#surfaces) · [How is a surface cut open and sewn up?](topology.md#surfaces) · [What does an extension look like from inside itself?](fields.md#symmetric-extension) · [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers)
   - Joins: [When is every ideal a product of primes?](rings.md#dedekind) · [What happens to the primes when the ring is enlarged?](rings.md#integral) · [How many functions have only the poles one allows?](#riemann-surfaces)

<a id="tropical"></a>

### What remains of a curve when only sizes are kept?

1. **What is a tropical curve?** 4 atoms.
   - *Needs, traced:* [What certifies that there is none?](linear.md#inequalities)
2. **What survives of the classical theorems?** 3 atoms.
   - *Needs, traced:* [What is a tropical curve?](#tropical)

## Spaces with a form, spaces over the complex numbers

Where mechanics, complex analysis and algebra give a manifold its structure.

<a id="phase-space"></a>

### What is left of mechanics when all coordinates are forgotten?

1. **Why has a symplectic space no local shape?** 2 atoms.
   - *Needs, traced:* [What does an invertible derivative give?](analysis.md#implicit) · [What do symplectic matrices preserve?](linear.md#symplectic)
   - *Missing, statement:* Darboux's theorem: near every point a symplectic form has the standard form in suitable coordinates. It is the contrast to curvature.
2. **What happens to a phase space when a symmetry is divided out?** 1 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](analysis.md#contraction)
   - *Missing, statement:* The reduction of Marsden and Weinstein for a free and proper action at a regular value of the moment map. It explains why each symmetry removes two dimensions.

<a id="harmonic-forms"></a>

### Which form represents a hole best?

1. **Why does every class contain exactly one harmonic form?** 1 atoms.
   - *Needs, traced:* [What can integrals of differential forms detect?](topology.md#cohomology) · [What does chasing a diagram really prove?](algebra.md#exact) · [How are local functions added up?](topology.md#functions-enough) · [Why does the count not depend on the triangles?](topology.md#homology) · [What does a determinant do to volume?](analysis.md#measure)
   - *Missing, statement:* Hodge's theorem: on a closed oriented Riemannian manifold every class of closed forms contains one harmonic form. The method of the nearest point, for cohomology.
2. **How do complex coordinates split the holes?** 1 atoms.
   - *Needs, traced:* [When do families of functions have limits?](analysis.md#conformal) · [What does a circle know about its inside?](analysis.md#holomorphic)
   - *Missing, statement:* The Hodge decomposition of the cohomology of a compact Kähler manifold. May have to be quoted; Riemann surfaces are the case that the library proves.

<a id="coherent"></a>

### How many functions with given poles has a variety of any dimension?

1. **What is the cohomology of projective space?** 2 atoms.
   - *Needs, traced:* [Can an element be put together from fractions?](rings.md#spectrum)
   - *Missing, statement:* The cohomology of the line bundles on projective space over a field. The calculation on which all finiteness theorems rest.
2. **Why is it always finite?** 1 atoms.
   - *Needs, traced:* [What does one equation do?](rings.md#dimension-ring) · [What does finite generation give?](rings.md#noetherian) · [What replaces prime factorisation for an ideal that is not a product of primes?](rings.md#noetherian) · [Why does one more variable do no harm?](rings.md#noetherian)
   - *Missing, statement:* Serre's theorem: the cohomology of a coherent sheaf on a projective scheme over a field has finite dimension and vanishes after enough twisting. It gives the Hilbert polynomial its meaning.

<a id="curves-on-surface"></a>

### How can a curve meet itself a negative number of times?

1. **How does one count when nothing can be moved?** 2 atoms.
   - *Needs, traced:* [What does a curve look like at a bad point?](#bezout) · [Why are there twenty-seven lines?](#varieties-dict)
   - *Missing, statement:* There is one symmetric bilinear intersection number for divisors on a smooth projective surface that respects linear equivalence and counts the points of transversal curves. It makes sense of the self-intersection minus one.
2. **What does a picture of cones know about a variety?** *(tangent)* 1 atoms.
   - *Needs, traced:* [In how many ways can one choose?](combinatorics.md#counting-means) · [Can a set without lattice points be thick?](#lattice-points)
   - *Missing, statement:* A fan of rational cones determines a normal toric variety, complete exactly if the cones fill the space. The dictionary between polytopes and varieties.

<a id="points-and-holes"></a>

### What do solutions modulo $p$ know about the complex solutions?

1. **How can one count points by a trace?** 2 atoms.
   - *Needs, traced:* [How do coverings match subgroups?](topology.md#coverings) · [How many points are there modulo a prime?](numbers.md#elliptic-curves) · [What does counting branch points give?](#riemann-surfaces)
   - *Missing, statement:* The Weil conjectures for curves: rationality, functional equation and the bound for the zeros of the zeta function. Proved for elliptic curves here; the general case may have to be quoted.
