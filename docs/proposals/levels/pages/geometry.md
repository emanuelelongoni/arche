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
6. **Where do the numbers of a plane come from?** **Exists:** `dev.geo.affine.coordinates.nine-players`. 5 atoms.
   - *Answer:* From its shifts. Suppose only that two points lie on one line, that there is one parallel through each point, and that Desargues's theorem holds. Then the shifts form a commutative group that carries any point to any other in one way, and the maps of this group that keep every direction form a division ring. With it the plane has coordinates. The numbers commute exactly when Pappus's theorem holds.
   - *Opening:* Four points, and all six pairs of them as lines. Each line has exactly one parallel through each point outside it. Which numbers does this plane have?
   - *Afterwards the reader can* construct shifts by parallelograms
   - *Afterwards the reader can* find the numbers of a small plane
   - *Afterwards the reader can* say what the theorems of Desargues and Pappus mean for calculation
   - *Needs* [What can one do with points when none of them is zero?](#affine): Shifts, and a space on which they act without a preferred point.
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
   - *For the writer:* Picture: the plane of two crossing lines, with a third point caught on a line through both; this is the step that needs a third number. Tools from elsewhere: what an automorphism of a field is, with conjugation as the example, and that between two real numbers lies a rational one. The proof is long. Divide it as the atom does, and let the reader do the case of dependent vectors. A second exercise: which bijections of a line keep its only line? This shows why the dimension must be at least 2.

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
   - *Leads to* [How does one get from a multiple of a prime to the prime itself?](numbers.md#sums-squares): On paper with squares of side $1$ the distance of two crossings is $\sqrt{a^2+b^2}$ with whole numbers $a$ and $b$. So $\sqrt5$ is such a distance and $\sqrt3$ is not. For which primes $p$ is $\sqrt p$ one?
   - *For the writer:* With an inner product the theorem of Pythagoras is one line. The proofs by triangles start from areas, congruence and similarity instead; say what each of them takes for granted. The area of a triangle with corners on squared paper needs a line of its own. The inequality of Ptolemy and the theorem of Varignon stand beside this as facts on four points; the second uses no length at all. Picture: the circle over a segment with one right angle in it, and its foot. Problem: x.geo.motions.right-angle.
4. **Which regular solids are there, and why no others?** *(bridge)* **Exists:** `dev.geo.motions.solids.three-pentagons`. 4 atoms.
   - *Answer:* Five. Around each corner there must be room for at least three equal regular polygons, which leaves five cases. A count of corners, edges and faces leaves the same five without angles. The five solids exist, and their rotations form only three groups, which appear again in the list of all finite groups of rotations.
   - *Opening:* Six equal triangles around a point lie flat, and so do four squares and three hexagons. Three regular pentagons leave a gap. What can be folded up from such corners?
   - *Afterwards the reader can* find the five cases by a count of corners, edges and faces
   - *Afterwards the reader can* match the solids with the groups of rotations
   - *Needs* [Which groups can a figure in the plane have?](#plane-motions): Finite groups of isometries.
   - Joins: [Which groups can turn a sphere or a pattern into itself?](groups.md#rotations) · [How can someone inside a surface know that it is curved?](#inside-surface) · [What does an alternating sum know about a space?](topology.md#euler)

<a id="triangle"></a>

### What does a triangle know?

Three points of the plane are their mean plus the corners of two equilateral triangles that run round in opposite directions. Call the distance from the centre of such a part to its corners the size of the part. The area is a multiple of the difference of the squares of the two sizes, and the sum of the squares of the sides is a multiple of their sum. The larger part, after a half turn, is the outer triangle of Napoleon, and three times its size is the length of the shortest roads that join the corners, if no angle is larger than $120°$. The centres come from other sources. A rule that goes along with every affine map can only give the centroid. The circumcentre and the orthocentre need right angles, and the incentre is a sum of products of square roots.

*What belongs here.* A reading belongs if it is about three points of the plane and their lengths and angles, or if it carries a theorem on them further, as from triangles to polygons. What holds for three points without lengths, such as the theorems of Ceva and Menelaus, stands with the points without an origin. Chains of tangents between two circles belong to conics, and circles that may become lines to the next inquiry.

1. **What do the three sides know?** 2 atoms.
   - *Answer:* Everything that does not change when the triangle is moved or reflected, because triangles with the same sides are congruent. Two sides alone do not know the area. All three do, and Heron's formula says how it is computed. The same formula decides which three positive numbers are the sides of a triangle. For a given perimeter the equilateral triangle has the largest area.
   - *Opening:* Two rods of length 5 are joined by a hinge. Open them until the free ends are 6 apart, and the triangle has the area 12. Open them further, until the ends are 8 apart. The area is 12 again.
   - *Afterwards the reader can* compute an area and an altitude from the three sides
   - *Afterwards the reader can* decide from one product whether three numbers are the sides of a triangle
   - *Afterwards the reader can* find two triangles with two equal sides and equal area
   - *Needs* [Which maps keep distances?](#plane-motions): Two triangles with the same sides can be laid on each other.
   - *Helped by* [What does positivity add?](linear.md#nearest): An inner product is computed from lengths alone, and this is the first step of the proof.
   - *Leads to* [What is a triangle made of?](#triangle): The squares of the sides fill a round cone. What is the direction around its axis?
   - *Leads to* [What certifies that there is none?](linear.md#inequalities): Three linear inequalities say which numbers are the sides of a triangle. If a system of linear inequalities has no solution, how can one prove it?
   - *Leads to* [Why the circle?](#isoperimetric): The largest area for a given perimeter, now among all closed curves instead of all triangles.
   - *For the writer:* The wrong turn is that the area grows as the hinge opens. It grows only up to the right angle. The two factorisations in the proof of Heron's formula teach most, because they show why the answer is symmetric in the three sides although the calculation begins at one corner. In the second atom, let the reader find why no two of the last three factors can be negative. The picture is the hinge in its positions 6 and 8, with the two altitudes. The cone in the remark of geo.shapes.from-sides.proof is for the readers who will go on to the sphere of shapes. State that the geometric mean is at most the arithmetic mean. Close with x.geo.shapes.twins.
2. **May one trust a drawing?** *(tangent)* 1 atoms.
   - *Answer:* Not about the order of points, and not about whether three points are exactly on one line. The known proof that every triangle is isosceles uses only true congruences, and its one mistake is that a point is drawn on the wrong side of a corner. With numbers the mistake is found at once. A sign also decides which converse is true. Two equal bisectors make a triangle isosceles, and two equal exterior bisectors need not.
   - *Opening:* Here is a proof that every triangle has two equal sides. Each congruence in it is correct. Find the mistake.
   - *Afterwards the reader can* test a proof by a drawing on one triangle with numbers
   - *Afterwards the reader can* prove a converse by comparing the two unequal cases
   - *Afterwards the reader can* say where the sign of a quantity is used in a calculation
   - *Needs* [What do the three sides know?](#triangle): The sides determine the triangle, and quantities can be computed from them.
   - *Needs* [What lies between two points, and between many?](#positive-weights): What it means that a point is between two others.
   - *Leads to* [How are its circles placed?](#triangle): The point in which the two lines of the false proof meet is the midpoint of an arc of the circumcircle. There it becomes useful.
   - *Leads to* [What is a proof?](logic.md#sentences): A drawing shows one triangle, and a proof must hold for all. What a proof takes from a drawing has to be written down as a line of its own.
   - *For the writer:* Give the false proof in full, with its drawing, and let the reader look for the mistake before the triangle with the sides 3, 4 and 5 is calculated. The wrong turn is to look for it among the congruences. For the theorem of Steiner and Lehmus the first attempt is to use the equality of the bisectors directly. The proof that teaches most compares instead. If one side is longer, its bisector is shorter, so equality is possible only for equal sides. The second proof shows why some inequality is needed. The same identities hold for exterior bisectors, where the theorem is false. The picture is the false drawing beside the true one. As a problem ask for the same question with medians and with altitudes, where the converse is easy.
3. **Why do three centres lie on one line?** 2 atoms.
   - *Answer:* The three perpendiculars in the middle of the sides meet in one point, the circumcentre. The three altitudes meet in the orthocentre, and the three lines from the corners to the midpoints in the centroid. Put the circumcentre at zero. Then the centroid is a third of the sum of the corners, the orthocentre is the whole sum, and half the sum is the centre of a circle through nine points of the triangle. So, unless the triangle is equilateral and all of them are one point, they lie on one line, in fixed ratios.
   - *Opening:* Draw three circles with the same coin, all through one point, so that no two of them touch there. They meet in three other points. Lay the coin on these three. It fits exactly.
   - *Afterwards the reader can* find the orthocentre of three points on a circle around zero by adding them
   - *Afterwards the reader can* prove that nine points lie on one circle by shrinking the circumcircle in two ways
   - *Afterwards the reader can* see in the figure of a triangle and its orthocentre four triangles with one common nine-point circle
   - *Needs* [What can one do with points when none of them is zero?](#affine): The centroid, and the question which sums of points have a meaning.
   - *Needs* [What does the right angle prove?](#plane-motions): An inner product that is zero, and the points that see a segment at a right angle.
   - *Leads to* [Which points belong to a triangle?](#triangle): Three centres are found by adding. What makes a point a centre at all?
   - *Leads to* [How are its circles placed?](#triangle): The incentre of the example is not on the line, but it is very near the centre of the nine-point circle.
   - *Leads to* [What can be measured without a ruler?](#affine): A homothety is an affine map, so it carries the whole figure at once, and the ratio $1:2$ of centroid and corners becomes the ratio of the centres.
   - *For the writer:* The wrong turn is to add points without an origin. Three points have no sum. Here the circumcentre is the origin, and in weights the orthocentre is $A+B+C-2O$, with the sum of weights 1. Say this where the sum first appears. The proof that teaches most is that of the coins, a rhombus for each pair of circles. After it the orthocentre needs no further idea, since the point where all three circles meet is the orthocentre of the three other points. Of the two proofs for the nine points show the one with the two homotheties, and give the other as a check by calculation. Of geo.triangles.centres only the names circumcentre, orthocentre and nine-point circle are needed here. Say that some of the nine points may be equal. In a triangle with a right angle at most five of them are different. The picture is the three coins, and then the same drawing with the altitudes. A half turn exchanges the triangle of the three coin centres with the triangle of the three meeting points, since it carries $x$ to $y+z$. Its centre is the centre of the nine-point circle, and so the line begins. Close with x.geo.shapes.four-orthocentres, and with the example of the triangle with the sides 13, 14 and 15, of which the reader computes the circumcentre, the orthocentre and the nine-point circle.
4. **Which points belong to a triangle?** 1 atoms.
   - *Answer:* Those that are given by a rule for all triangles at once, which does not ask for the names of the corners and moves with the triangle. If the rule goes along with every affine map, it gives the centroid. If it goes along with similarities only, it is tied down by the symmetries of each triangle. In an equilateral triangle it can give only one point, in an isosceles one only points of the axis, and in a triangle with three different sides it may give any point.
   - *Opening:* More than seventy thousand points of a triangle have been named and listed as its centres. In an equilateral triangle all of them that exist are the same point. Every triangle is an equilateral one that has been stretched. So why are they not always the same?
   - *Afterwards the reader can* decide whether a rule gives a centre, and whether it survives an affine map
   - *Afterwards the reader can* use a symmetry of a figure to find a point without calculation
   - *Afterwards the reader can* find the hidden assumption in an argument that carries a property over by a map
   - *Needs* [How much of a map must one know to know all of it?](#affine): An affine map is known from three points, and a point has unique weights.
   - *Needs* [Which groups can a figure in the plane have?](#plane-motions): The symmetries of a figure, and points that they leave fixed.
   - *Helped by* [Why do three centres lie on one line?](#triangle): Three centres that are already known.
   - *Leads to* [Why is the incentre harder to find than the orthocentre?](#triangle): Which centres can be written with fixed weights, and which not?
   - *Leads to* [Which maps respect the action?](groups.md#coset-actions): Triangles without names form one orbit of the affine group. A rule that goes along with a group is known from one member of an orbit, and there the value must be a fixed point of the stabiliser. The theorem there is the same, for an orbit written as a set of cosets.
   - *Leads to* [What is a rule that works for all groups alike?](categories.md#same-everywhere): A centre is a choice that is made in the same way for all triangles, and if it has to go along with all affine maps, one can prove that there is only one.
   - *For the writer:* The opening is the wrong turn. Let the reader believe it for a moment and then test it with the triangle $(0,0)$, $(4,0)$, $(0,3)$. The stretching carries the common centre to a point with well-defined meaning, the centroid, and also the centre of an ellipse through the corners. It is no longer the centre of a circle, since the map does not respect distances. The proof that teaches most is Step 1 of geo.shapes.centre-symmetry.proof, one line that turns symmetry into a fixed point. Part (b) is the honest limit. A triangle without symmetry forbids nothing, and one may choose any point for one shape and carry it along. Some listed centres do not exist for every triangle. The definition here asks for a point in every triangle; say so. The number in the opening is taken from Kimberling's Encyclopedia of Triangle Centers, which grows; look it up again when the page is written. The picture is three triangles, equilateral, isosceles and neither, each with the set of points that a centre may give, one point, the axis and the plane. That every point of the axis occurs is a remark after the proof. Close with the question which of these are centres, namely the corner at the largest angle, the midpoint of the longest side, and the foot of the altitude from the largest angle, each tried on an isosceles and on an equilateral triangle.
5. **Why do strange triangles come out equilateral?** 3 atoms.
   - *Answer:* Because three turns cancel. Go once around a triangle by three turns, each of which carries one corner to the next. So one corner comes back to its place. If the angles of the turns add up to a full turn, their product is a shift, and a shift that leaves a point in its place does nothing. The centres of three such turns are the corners of a triangle whose angles are half the angles of the turns, unless all three are the same point. This holds whatever triangle was in the middle. With three turns by $120°$ it is equilateral.
   - *Opening:* A letter says: walk from the gallows to the oak, turn right, walk as far again and drive in a stake. Do the same with the pine, but turn left there. The treasure lies in the middle between the stakes. The gallows are gone. Dig anyway.
   - *Afterwards the reader can* find the product of two or three turns as a turn or a shift
   - *Afterwards the reader can* predict the angles of a triangle whose corners are centres of turns that cancel
   - *Afterwards the reader can* solve a problem in which an unknown starting point drops out
   - *Needs* [Which groups can a figure in the plane have?](#plane-motions): Shifts and turns, and that the turning part of a product is the product of the turning parts. So turns whose angles add up to a full turn give a shift.
   - *Needs* [Which maps keep distances?](#plane-motions): Reflections in the plane, and that a map which keeps distances is known from three points.
   - *Leads to* [What is a triangle made of?](#triangle): The same theorem of Napoleon by calculation. One of two parts is deleted.
   - *Leads to* [What do the thirds of the angles make?](#triangle): Three turns by twice the angles of a triangle, and what their thirds do.
   - *Leads to* [What do angles determine?](#hyperbolic): The proof with six mirrors holds in the hyperbolic plane too. There the three angles have a sum smaller than two right angles, and they determine the triangle and not only its shape.
   - *For the writer:* The wrong turn is to put squares on all three sides and to hope for a beautiful triangle of their centres. Three quarter turns are not a full turn, so nothing cancels. With squares on two sides and the midpoint of the third side the angles are $90°$, $90°$ and $180°$, and this is the treasure map. The proof that teaches most is that of geo.shapes.three-turns. Each turn is written with two mirrors, and equal mirrors meet. That two mirrors through a point give the turn by twice the angle between them is grp.linear.rotation-reflection-rules; prove it with one picture. Name the technique, to forget the figure and compose the moves. The order of the turns must be fixed once and kept. A right turn at the oak is seen from above, so drawing and formula have to agree on the orientation; the solution of x.geo.shapes.treasure does this. The picture is the gallows in three different places with the same treasure. The opening is this theorem with other angles; go from it to equilateral triangles on the three sides, and say there that Napoleon's name is only tradition. Close with x.geo.shapes.treasure, and leave Step 3 of its solution, a calculation with complex numbers, for the next reading.
6. **What is a triangle made of?** 1 atoms.
   - *Answer:* Of two equilateral triangles that run round in opposite directions, added corner by corner around the centroid. The size of a part is the distance from its centre to its corners. The larger part decides the orientation, and if both have the same size, the three points lie on one line. The sum of the squares of the two sizes gives the sum of the squares of the sides, and their difference gives the area. So the area is at most a fixed multiple of the sum of the squares of the sides.
   - *Opening:* Take any triangle, as crooked as you like. There are two equilateral triangles, one with its corners named in one direction round and one in the other, such that adding equal letters gives your triangle, up to a shift. (If yours is equilateral, one of the two shrinks to a point.)
   - *Afterwards the reader can* find the two parts of a given triangle, and tell its orientation from their sizes
   - *Afterwards the reader can* compute the area and the sum of the squares of the sides from the two parts
   - *Afterwards the reader can* see at once what a construction on the sides does, by its effect on each part
   - *Needs* [What can one do with points when none of them is zero?](#affine): The mean of the corners, and arrows from it.
   - *Needs* [Why do strange triangles come out equilateral?](#triangle): Napoleon's theorem, which is explained here a second time.
   - *Helped by* [What do the three sides know?](#triangle): Heron's formula and the round cone of the squares of the sides.
   - *Leads to* [How many shapes of triangles are there?](#triangle): The two parts up to a common factor are a point of a sphere.
   - *Leads to* [Where should three towns dig one well?](#triangle): Three times the size of the larger part is a length of roads.
   - *Leads to* [How does one make any polygon regular?](#triangle): The same for polygons with more corners.
   - *Leads to* [What is the same in every Fourier transform?](analysis.md#fourier-transform): The two parts and the mean are the Fourier transform of a function on the group with three elements. For this group the theorem of Peter and Weyl there gives the sum of the squares, hence the sum of the squares of the distances from the mean, and from it part (b) follows.
   - *Leads to* [What can real root signs do if all roots are real?](fields.md#radicals): The three solutions of a cubic equation are three points of the plane, and the known formula finds them as the mean plus these two parts, as geo.shapes.ellipse shows. For three different real solutions the parts are not real.
   - *For the writer:* This is the first page of the inquiry that calculates with complex numbers, and no earlier reading teaches them. So it says what they are for the plane, in half a page. A point is a number $x+iy$, adding adds arrows, multiplying by a number of absolute value 1 is a turn about zero, and the conjugate is the mirror image. The turn by a third of a full turn is $\omega$, and $1+\omega+\omega^2=0$, because the turn leaves the sum of the three arrows as it is, and it leaves only zero in place. The wrong turn is to look for one equilateral triangle that is nearest and to expect the rest to have no form. The rest is the second triangle. Let the reader find the two parts by asking which combination of $a,b,c$ vanishes for an equilateral triangle. The proof that teaches most is that of geo.shapes.parts. Show Step 2, the length of one side, since the next readings use it, and then Step 3, where the mixed terms cancel and only the two sizes are left. Then prove Napoleon's theorem again in one line, with the remark after that proof. The picture is a scalene triangle and its two parts, with the three pairs of arrows that are added. As a problem let the reader find the parts of the triangle $1,\ i,\ -1$, and check the area with them.
7. **Where should three towns dig one well?** 2 atoms.
   - *Answer:* Where the three roads make equal angles, if no angle of the triangle reaches $120°$, and otherwise in the town at the large angle. The proof does not search. It turns two of the three arrows by $120°$ and $240°$, adds all three, and the place of the well drops out. What remains is a lower bound, three times the size of the larger equilateral part. If no angle is larger than $120°$, there is one place where nothing is lost, and this is the best. Otherwise something is lost everywhere, and least in the town.
   - *Opening:* Three towns lie 1, 2 and 3 kilometres from a well, on straight roads that make equal angles. No other place has a smaller sum of the three distances. Now the third town moves 27 kilometres further out along its road. Where is the sum smallest now? Where it was.
   - *Afterwards the reader can* prove that a place is the best one by a bound that does not depend on the place
   - *Afterwards the reader can* decide in which of the two cases a triangle is
   - *Afterwards the reader can* compute the shortest sum of the roads from the sides and the area
   - *Needs* [What is a triangle made of?](#triangle): The size of the larger part, and what the sides and the area say about it.
   - *Helped by* [Which maps keep distances?](#plane-motions): The shortest way between two points, by a reflection.
   - *Leads to* [What certifies that there is none?](linear.md#inequalities): If all angles are smaller than $120°$, the altitude of the largest equilateral triangle around the three towns is as long as the shortest roads together, and each proves that the other is best. For linear inequalities a general theorem gives such a proof whenever there is no solution. It does not cover this case, since distances are not linear.
   - *Leads to* [What does the slope promise?](analysis.md#optimise): At a point that is no town the slope of the sum of the distances is minus the sum of the three unit vectors towards the towns, and at the well it is zero. In a town there is no slope, and yet the best place may be there.
   - *For the writer:* The wrong turn is the centroid. It is the best place for the squares of the distances, and in the opening it runs 9 kilometres after the town. The proof that teaches most is Step 1 of geo.shapes.well.proof, two lines. Give it before the theorem of Fermat, and let the reader ask when the bound is reached. That there is a best place at all needs the argument from geo.plane.fermat.proof, a continuous function that grows far away. State what is used. The case of a large angle is a second surprise. Then the bound is not reached, and it is still true. The picture is the three arrows, turned and laid end to end, so that they form a straight line exactly for the best place, in a triangle whose angles are all smaller than $120°$. Close with x.geo.shapes.around, which gives the same number as a largest altitude.
8. **How many shapes of triangles are there?** 2 atoms.
   - *Answer:* As many as points of a sphere. Here the corners have names, a mirror image counts as another shape, and three points on one line are allowed if they are not all equal. The poles are the two equilateral triangles, the equator consists of three points on one line, and the height above the equator is the area divided by the sum of the squares of the sides, up to a fixed factor. The shapes with an angle of at least a right angle fill three round caps, one for each corner. Two caps touch in one point, the shape in which two corners are equal. Each cap takes a quarter of the area of the sphere, and this is why three quarters of all triangles are obtuse, if chance has no preferred place on the sphere.
   - *Opening:* Throw three darts at a wall, all aimed at one point, with a normal law that scatters equally in all directions. The triangle has an obtuse angle with the probability of exactly three quarters, a quarter for each corner. A quarter of what?
   - *Afterwards the reader can* find the point of the sphere that belongs to a triangle, and a triangle for a point
   - *Afterwards the reader can* describe on the sphere the isosceles, the flat and the right-angled triangles
   - *Afterwards the reader can* compute the probability of an obtuse angle, and say which law of chance was assumed
   - *Needs* [What is a triangle made of?](#triangle): The two parts, the area and the squares of the sides.
   - *Needs* [What does the right angle prove?](#plane-motions): The circle over a segment. The same calculation shows that the angle is obtuse inside and acute outside.
   - *Helped by* [When are cases equally likely?](probability.md#chance-means): What must be said before one speaks of a random triangle.
   - *Helped by* [What is a point at infinity?](#projective): Pairs of numbers up to a common factor.
   - *Leads to* [Which maps keep all circles?](#circles): The ratio of the two parts is a complex number or infinity, and the sphere of these ratios is the one on which circles and lines are the same.
   - *Leads to* [What does the Hopf map show?](topology.md#fibrations): The map from the two parts to the sphere is the Hopf map in other letters. Over each shape lie the triangles of one size, one for each direction.
   - *Leads to* [Can one draw a whole number, all with the same chance?](probability.md#chance-means): No whole number can be drawn so that all are equally likely. No point of the plane can be chosen so that all unit squares are equally likely either, and the reason is the same, infinitely many equal numbers cannot have the sum 1.
   - *For the writer:* The wrong turn is to answer the question of the opening without a law of chance, or to choose three points of the plane so that all places are equally likely, which is impossible. State two facts on the normal law and use nothing else, that an orthogonal change of the coordinates changes nothing (prob.gaussian.maxwell), and that a point of the plane with two independent normal coordinates of variance 1 has a distance larger than $\sqrt t$ from zero with the probability $e^{-t/2}$. No earlier reading teaches this law, so the reader takes both facts from here. The proof for the probability needs no sphere. Give it first. It compares a median with half a side. Then draw the sphere and let the reader see the same quarter as a cap. That the shape of the three normal points has no preferred place on the sphere is said in a remark of the proof, and it is not proved there; say so. The theorem of Archimedes on the area between two parallel planes is quoted. The picture is the sphere with three touching caps, the great circles of the isosceles shapes through the poles, and a small triangle drawn at each of some ten points. Let the reader find the point of the triangle with the sides 3, 4 and 5, which is on the edge of a cap. Close with x.geo.shapes.circle-points, where three quarters comes out for another law, and then with x.geo.shapes.longest-side, where it does not. Without the second one the reader would believe that the law does not matter.
9. **How are its circles placed?** 5 atoms.
   - *Answer:* The bisectors of the angles are the altitudes of another triangle, whose corners are the midpoints of the three arcs. So the incentre is a sum of three points of the circumcircle, and since halving an arc is taking a square root, it is a sum of products of square roots of the corners. The line from a corner through the incentre is a chord, and its two pieces have the product $2Rr$, where $R$ and $r$ are the radii of the circumcircle and the incircle. So the two radii know the distance of the centres, and every two radii with $R\ge2r$ occur. The sum of three roots also shows that the nine-point circle touches the three excircles and the incircle. In an equilateral triangle the incircle is the nine-point circle.
   - *Opening:* A ring has the radius 8, and a coin has the radius 3. A triangle with its corners on the ring is to fit closely around the coin. The centre of the coin must then lie exactly 4 from the centre of the ring, and there is more than one such triangle. With a coin of radius 5 there is no place at all, although the coin lies easily in the ring.
   - *Afterwards the reader can* find the incentre and the excentres of a triangle from the midpoints of its arcs
   - *Afterwards the reader can* decide whether there is a triangle with two given radii, construct one, and compute the distance of the centres
   - *Afterwards the reader can* prove that two circles touch by comparing one distance with two radii
   - *Needs* [Why do three centres lie on one line?](#triangle): With the circumcentre at zero the orthocentre is the sum of the corners.
   - *Needs* [What is a triangle made of?](#triangle): Points of the plane as complex numbers, and multiplication as a turn.
   - *Needs* [What does the right angle prove?](#plane-motions): The circle over a segment.
   - *Leads to* [Why is the incentre harder to find than the orthocentre?](#triangle): Why do square roots appear for this centre and not for the others?
   - *Leads to* [If one triangle fits between two ellipses, do others fit?](#conics): If the distance is right, not only some points of the ring but all are corners of such a triangle around the coin. The theorem is there.
   - *Leads to* [Why is there no preferred square root of minus one?](fields.md#places-for-a-field): A corner has two square roots, and none is preferred. Changing one sign turns the incentre into an excentre, and the four centres are four choices.
   - *For the writer:* The wrong turn is to add the corners again, as for the orthocentre, and to look for the incentre on the Euler line. In the example with the sides 13, 14 and 15 it is very near the line and not on it. Its distance from the nine-point centre, which is on the line, is a sixteenth, and at the end one sees that this is $\frac R2-r$. The tool is that a point of the unit circle has its conjugate as inverse. Teach the rule for the direction of a chord first, in geo.shapes.chords. It contains the theorem on the angle on the circle. The proof that teaches most is that of geo.shapes.arcs, in which the difficult centre becomes the easy centre of another triangle. Then cut the chord through the incentre in two ways, as in geo.shapes.radii.proof. This gives $|j|^2=1-2r$ and $|j_a|^2=1+2r_a$, which geo.triangles.euler-distance states and geo.triangles.feuerbach.proof takes from geo.triangles.square-roots, an older way to the same formulas with signed distances. The page does not need it. Write $j$ for the incentre throughout. Say why there are three minus signs, since the product of the three midpoints of arcs is $-abc$ and not $abc$. Say once when two circles touch, namely if the distance of the centres is the sum or the difference of the radii and not zero. The two triangles of the opening are in the remark after geo.shapes.radii.proof, with sides in the ratios $2:2:1$ and $2:2:3$. The picture is a triangle with the three midpoints of arcs and their triangle, whose altitudes meet in the incentre. Drill with x.geo.triangles.two-radii, and close with x.geo.shapes.excentres, in which the idea of the page is used one storey higher.
10. **Why is the incentre harder to find than the orthocentre?** *(tangent)* 3 atoms.
   - *Answer:* Give the circumcentre a weight too. Then the centroid, the orthocentre and the nine-point centre are averages of the circumcentre and the corners, with weights that are the same numbers for all triangles and equal for the three corners. All such points lie on the Euler line. In a triangle that is not equilateral the incentre lies on this line exactly if two sides are equal, so no fixed weights give it. It is not even a polynomial in the corners and their conjugates. Square roots of the corners give it, and the choice of these roots depends on the whole triangle.
   - *Opening:* Three points on a circle around zero have their orthocentre at $a+b+c$. Try to find such a formula for the incentre, with sums and products of numbers, the corners and their conjugates, as long as you like. There is none, and one can prove it with one triangle whose corner moves.
   - *Afterwards the reader can* prove that a point is not on a line for a whole class of triangles
   - *Afterwards the reader can* show by odd and even powers that a quantity is not a polynomial in given numbers
   - *Afterwards the reader can* say which freedom of choice a formula with square roots hides
   - *Needs* [Which points belong to a triangle?](#triangle): Centres, and the line on which they lie in an isosceles triangle.
   - *Needs* [How are its circles placed?](#triangle): The incentre in terms of three square roots.
   - *Leads to* [Which permutations of the roots are symmetries?](fields.md#symmetric-extension): The incentre and the three excentres change places when the signs of the roots change. Which changes of signs respect every equation between the roots?
   - *Leads to* [Which lengths are out of reach?](fields.md#constructible): The incentre can be drawn with ruler and compass although it is no polynomial, since the compass takes square roots.
   - *For the writer:* The wrong turn is to think that no polynomial means no construction. The compass takes square roots. In geo.shapes.no-formula the corner moves on half the circle, and the formula for the incentre there has one odd power of the root. Let the reader calculate it. In geo.shapes.incentre-line let them check the identity with three factors at one place, such as $u=2$, $v=w=1$, before it is expanded. The proof that teaches most is Step 2 of geo.shapes.no-formula.proof, a comparison of odd and even. The picture is the Euler line of a triangle that is slowly made isosceles, with the incentre moving onto it. As a problem let $j$ be the incentre and ask whether $|j|^2$ is a polynomial in the corners and their conjugates. It is not, by the same moving corner.
11. **What does a point see in the three sides?** *(tangent)* 4 atoms.
   - *Answer:* Three feet. They form a triangle, which may be flat. Its sides are the distances to the corners, each multiplied by a weight that depends on the triangle and not on the point. So the inequality of Ptolemy is the triangle inequality for the feet, and equality, the case in which the feet lie on one line, belongs to the points of the circumcircle. The inequality of Erdős and Mordell comes from the same small triangle, because a side is not shorter than its shadow.
   - *Opening:* Take an equilateral triangle and any point, inside or far away. Cut three sticks as long as its distances from the corners. They can always be laid together to a triangle, unless the point is on the circumcircle, and then the longest stick is exactly as long as the two others together.
   - *Afterwards the reader can* find the three feet of a point and the sides and the area of their triangle
   - *Afterwards the reader can* decide from the six distances between four points whether they lie on one circle or on one line
   - *Afterwards the reader can* prove the inequalities of Ptolemy and of Erdős and Mordell from one picture
   - *Needs* [How are its circles placed?](#triangle): Points of the unit circle as numbers, and a side as the diameter times a sine.
   - *Needs* [What does the right angle prove?](#plane-motions): The inequality of Ptolemy, which is met there as a fact on four points. Here one sees a triangle behind it, and why equality belongs to the circle.
   - *Leads to* [What does inversion keep?](#circles): The shape of the triangle of the feet is a cross ratio of the four points, up to a reflection. So a map of the sphere that keeps cross ratios keeps this shape, as long as the images of the four points are points of the plane and those of the corners are not on one line. An inversion gives the mirror image.
   - *Leads to* [What does a photograph of a plane keep?](#projective): On a line the cross ratio is what a photograph keeps. Here it belongs to four points of the plane, read as complex numbers.
   - *For the writer:* The wrong turn is to call the opening the triangle inequality. For the points themselves it gives only $|PC|\le|PA|+|AC|$, with a side where $|PB|$ should stand. In an equilateral triangle with the side 7 a point at the distances 3 and 5 from two corners has at most the distance 8 from the third, and not only at most 10. The proof that teaches most is Step 1 of geo.shapes.feet.proof, in which the difference of two feet factors. For the inequality of Erdős and Mordell use part (d), divide by the sides and add, with $t+\frac1t\ge2$; the case of equality is in geo.triangles.erdos-mordell.proof. The second part of geo.triangles.simson, on the midpoint, may be left to the reader. The picture is four small drawings of one triangle, with the point at the circumcentre, inside, on the circumcircle and outside, and the triangle of the feet becoming flat and turning over. As a problem let the reader find the distances of a point from the corners of an equilateral triangle for which the feet are on one line.
12. **What does the derivative know about the triangle?** *(bridge)* 1 atoms.
   - *Answer:* The foci of an ellipse. Take the corners as complex numbers, and the polynomial of degree three that has them as zeros. The two zeros of its derivative are the foci of the ellipse that touches the three sides at their midpoints. In an equilateral triangle both are the centre, and the ellipse is a circle. Write each of the two equilateral parts of the triangle as the complex number $P$ or $Q$ that belongs to its first corner. The sizes $|P|$ and $|Q|$ give the half axes, the square roots of $PQ$ are the arrows from the centroid to the foci, and $P$ and $Q$ solve the cubic equation.
   - *Opening:* The derivative of $z^3-6z-9$ vanishes at $\sqrt2$ and $-\sqrt2$. The three zeros of the polynomial itself are the corners of a triangle. Put two nails at $\pm\sqrt2$, tie one end of a thread of length 3 to each, and draw an ellipse. It touches all three sides, each at its midpoint.
   - *Afterwards the reader can* find the ellipse of a triangle from the two parts, and all triangles that have the same ellipse
   - *Afterwards the reader can* prove that a bijective affine map carries a circle to an ellipse, and find the axes and the foci
   - *Afterwards the reader can* solve a cubic equation by looking for two numbers with given product and given sum of cubes
   - *Needs* [What is a triangle made of?](#triangle): The two parts of a triangle, and which is the larger.
   - *Needs* [How much of a map must one know to know all of it?](#affine): The affine map that carries one triangle to another.
   - *Needs* [Why do distances, cones and equations give the same curves?](#conics): An ellipse by its axes and by its foci.
   - *Helped by* [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first): The derivative of a polynomial, here with complex numbers and only as a rule of calculation.
   - *Leads to* [What can real root signs do if all roots are real?](fields.md#radicals): If the three zeros are real and different, the triangle is flat and the two parts are not real, but conjugate to each other. So the formula goes through complex numbers although the answer is real. For an irreducible cubic with rational coefficients this cannot be avoided, and that is a theorem there.
   - *Leads to* [Where do the roots of the derivative lie?](rings.md#real-roots): For every polynomial of degree at least 2 the zeros of the derivative lie in the convex hull of its zeros. For three zeros one knows the place.
   - Joins: [What is a conic?](#conics) · [How does one tell whether a polynomial factors?](rings.md#polynomials)
   - *For the writer:* The wrong turn is that the ellipse needs calculus or a search for tangents. An affine map carries a circle in an equilateral triangle to it, and midpoints and tangents go along. The proof that teaches most is Step 3 of geo.shapes.ellipse.proof, where a sum of two turning arrows becomes a cosine and a sine. The two arrows turn in opposite directions, and this is a picture of its own, two wheels that draw an ellipse. A triangle with a double focus is equilateral. The statement says that this ellipse touches the sides at their midpoints. It does not say that it is the only one. The theorem on zeros of derivatives in general is ring.roots.gauss-lucas; quote it. For the first ability turn $P$ by an angle and $Q$ by the same angle backwards. The sizes and the product stay, so the ellipse stays, and the triangle slides around it. As a problem let the reader solve $z^3-9z-28=0$ with $P=1$ and $Q=3$, and draw its triangle and its ellipse.
13. **How does one make any polygon regular?** *(tangent)* 1 atoms.
   - *Answer:* By building on its sides, again and again, but each time with another angle. In one round isosceles triangles with the same angle at the tips are put on all sides, and the tips are the new corners. The angles are multiples of $\frac{360°}n$ for a polygon with $n$ corners, and each round deletes one part of the polygon. After $n-2$ rounds, with all these angles except the first or the last, the polygon is regular, or it has shrunk to a point. The order of the rounds does not matter.
   - *Opening:* Draw any quadrilateral without a corner that points inwards. Put squares outside on the four sides and mark their centres. Then take the midpoints between neighbouring centres. They are the corners of a square, whatever the quadrilateral was.
   - *Afterwards the reader can* carry out the rounds for a given quadrilateral with complex numbers
   - *Afterwards the reader can* find which part of a polygon a round deletes
   - *Afterwards the reader can* say for which polygons only a single point is left
   - *Needs* [What is a triangle made of?](#triangle): A triangle as a sum of its mean and two regular parts.
   - *Leads to* [What happens on a finite group?](analysis.md#uncertainty): The parts of a polygon are the frequencies of a function on a finite group. How few parts can a polygon with few corners different from zero have?
   - *Leads to* [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral): The $n$ lists of powers are a basis of common eigenvectors of all the rounds, and so the rounds may change places. Do operators that change places always have such a basis?
   - *For the writer:* The wrong turn is to try the rounds in one order only and to think that the order matters, or to expect that each round makes the polygon a little more regular. After the first round of the example the four points are not a square, although their diagonals are already equal and perpendicular. Two rounds of squares do not give a square, and two rounds of midpoints do not either. Let the reader try both. The proof that teaches most is Step 2 of geo.shapes.polygons.proof, with a factor that is zero. State from ana.finfourier.transform only that every list of $n$ numbers is a sum of multiples of the $n$ lists of powers, with exactly one choice of the factors. For $n=3$ one round is enough, and it is the theorem of Napoleon. For $n=4$ the two rounds are a round of squares and a round of midpoints. If the round of midpoints comes first, one gets the squares on a parallelogram. The picture is a crooked pentagon and its three rounds. Close with x.geo.shapes.parallelogram.
14. **What do the thirds of the angles make?** *(tangent)* 1 atoms.
   - *Answer:* An equilateral triangle, for every triangle. One proof builds the figure from the inside, beginning with the equilateral triangle and fitting six others around it. Another one takes three turns whose cubes cancel, and calculates. The first proof can be checked at once and does not say how it was found.
   - *Opening:* Divide each angle of a triangle into three equal parts by two rays. Beside each side run two of these rays, one from each end, and they meet in a point. Measure the distances between the three points. They are equal, for every triangle. Frank Morley found this only in 1899.
   - *Afterwards the reader can* prove Morley's theorem by building the figure around an equilateral triangle
   - *Afterwards the reader can* explain why it is allowed to begin with the end
   - *Afterwards the reader can* find the fixed point of a product of two turns
   - *Needs* [Why do strange triangles come out equilateral?](#triangle): Turns about the corners by twice the angles cancel.
   - *Needs* [How are its circles placed?](#triangle): The sides of a triangle as the diameter times a sine.
   - *Leads to* [Which lengths are out of reach?](fields.md#constructible): An angle cannot in general be divided into three equal parts with ruler and compass; this is geo.constructions.false-trisect. So in general this figure cannot be drawn with them, and yet the theorem on it has a proof in a few lines.
   - *For the writer:* Recall from school that triangles with the same angles are similar, and also triangles with one equal angle between proportional sides. The wrong turn is to calculate forwards from the angles. It leads to long formulas with sines. The proof from the inside begins with the answer, and one has to say why this is allowed. The figure that is built has the angles of the given triangle, so it is similar to it, and similarities carry thirds of angles to thirds. The step in which the angles around one point add up to a full turn is the one to do slowly. For the proof with turns show Steps 1 and 2, which use the product of two mirrors, and fold the calculation. The picture is the seven triangles, drawn apart and then together. As a problem let the reader find the seven triangles for the angles $90°$, $60°$ and $30°$.

<a id="circles"></a>

### What survives when circles may become lines?

Four points still know whether they lie on one circle or line, by one complex number, and two circles still know how they lie to each other, by one real number. Inversions keep the first up to conjugation and the second up to its sign. Centres and straightness are lost, because an inversion in a circle carries another point to infinity, and lengths are lost with them. This loss is also the tool of the inquiry. One chooses which point is at infinity, and a hard figure becomes an easy one. The bijections that keep all circles and lines are products of inversions, and those with an even number of factors are the fractional linear maps.

*What belongs here.* A reading belongs if circles and lines are treated in it as one kind of figure. Theorems on lines alone belong to projective geometry. Straight chains of tangents between two circles belong to conics, since an inversion bends their sides. The disc with its own lines, which are arcs, belongs to hyperbolic geometry.

1. **What does inversion keep?** 1 atoms.
   - *Answer:* It carries circles and lines to circles and lines, and it keeps the size of angles. It keeps touching too, if parallel lines are said to touch at infinity. It does not keep lengths, and it does not carry centres to centres. If all circles of a figure that make trouble pass through one point, send this point to infinity, and they become lines.
   - *Opening:* In a circle of radius 1 lie two circles of radius $\frac12$ side by side. Put a circle into the gap above them that touches all three, then one between this, the large circle and the left half, and so on. The radii are $\frac13,\frac16,\frac1{11},\frac1{18}$. Why should they all be 1 divided by a whole number?
   - *Afterwards the reader can* find the image of a circle or a line under an inversion, with its centre and radius
   - *Afterwards the reader can* choose the centre of an inversion so that a figure becomes easy
   - *Afterwards the reader can* say which facts may be carried back to the old figure
   - *Needs* [What does the right angle prove?](#plane-motions): The theorem of Pythagoras, and the circle over a segment.
   - *Needs* [What is a triangle made of?](#triangle): Points of the plane as complex numbers, and conjugation as a mirror.
   - *Leads to* [How does a number know that four points lie on a circle?](#circles): Inversion conjugates the cross ratio. So what does this number say about circles?
   - *Leads to* [What can a ruler do alone?](fields.md#constructible): With inversions one draws with the compass alone every point that ruler and compass can reach. The theorem is there.
   - *Leads to* [What is a point at infinity?](#projective): There a plane gets one new point for each direction, and here only one for all. The two completions are alike in their purpose and different as sets.
   - *For the writer:* The wrong turn is to carry the centres back too. The witness of the false claim refutes it, and what saves the proof is that centre and radius are multiplied by the same factor, seen from the centre of inversion. This holds up to a sign, which is minus if that centre lies inside the circle. Here it lies outside each circle of the chain, and the page must say so. The proof that teaches most is Step 2 of geo.inversion.circles.proof. The page may argue as in geo.projective.mobius-circles.proof-by-one-equation, with the equation $\alpha|z|^2-2\operatorname{Re}(\bar wz)+\gamma=0$ and the condition $|w|^2>\alpha\gamma$. Inversion in the unit circle exchanges $\alpha$ and $\gamma$, a line is the case $\alpha=0$, and a shift and a stretching reduce every inversion to this one. Add in one line what the atom does not say, that a line at the distance $h$ from the centre goes to a circle of the radius $\frac{r^2}{2h}$. That angles keep their size is cited here. Leave parts (c) and (d) for the next reading. The next radius of the opening is $\frac1{27}$, since the $n$-th is $\frac1{n^2+2}$, and x.geo.inversion.arbelos is the same chain in any shoemaker's knife. The picture is the figure of the opening beside a stack of equal coins between two walls. Close with x.geo.circles.linkage, a machine of rods that draws a straight line.
2. **How does a number know that four points lie on a circle?** 4 atoms.
   - *Answer:* Send three of the points to $\infty$, $0$ and $1$ by a fractional linear map. The circle or line through them becomes the real line, and the fourth point becomes the cross ratio. So four different points lie on one circle or line exactly if their cross ratio is real.
   - *Opening:* Do the points $0$, $4$, $3+3i$ and $2i$ lie on one circle? One can look for a centre, and $2+i$ is one. Do $0$, $1+2i$, $2+4i$ and $4+7i$ lie on one line? One can compare slopes. Now look for one calculation that answers both questions at once, for any four points, before one knows whether a circle or a line is asked for.
   - *Afterwards the reader can* decide by a calculation whether four points lie on one circle or line
   - *Afterwards the reader can* find the fractional linear map that carries three given points to three others
   - *Afterwards the reader can* read a theorem on circles as a theorem on lines by sending a point to infinity
   - *Needs* [What does inversion keep?](#circles): Circles and lines as one kind of figure, and the point at infinity.
   - *Needs* [What does a photograph of a plane keep?](#projective): The cross ratio of four points on a line.
   - *Leads to* [Which maps keep all circles?](#circles): Three points may be sent anywhere. Which maps do this and keep circles?
   - *Leads to* [What does a point see in the three sides?](#triangle): The shape of the triangle of the feet of a point is a cross ratio, up to a reflection.
   - *For the writer:* The wrong turn is to look for centres. For points on a line there is none, and for points almost on a line it is far away. Then show what the number is good for, with a figure to draw. Take the triangle $(0,0)$, $(6,0)$, $(0,6)$ and mark $(2,0)$, $(3,3)$ and $(0,2)$ on its sides. The three circles through a corner and its two neighbouring marks all pass through $(2,2)$, and they keep a common point when the marks move. One can chase angles, but that proof has to be changed when the common point leaves the triangle. A real number does not ask on which side a point lies. The proof that teaches most is that of geo.inversion.miquel. Four cross ratios are combined, the differences $z_j-w_j$ cancel, and two cross ratios remain. The triangle is its case with one point at infinity. The theorem excludes the positions in which the common point is a corner or a mark, as for the marks $(3,0)$, $(5,1)$ and $(0,1)$, and the page says so. Fix the order of the four letters once, since it differs from page to page, and say that the test does not depend on it. The picture is a cube with the eight points at its corners and the six circles as its faces. For the triangle one corner is at infinity. As a problem let the reader decide for which real $t\ne0$ the point $t(1+i)$ is on the circle through $1$, $i$ and $-1$, first by the cross ratio and then by looking.
3. **When does a ring of beads close?** 3 atoms.
   - *Answer:* That depends on the two circles between which the beads lie, and not on the first bead. If the coin does not touch the ring, an inversion gives the two circles one centre. Then all beads have the same size, and each is the one before, turned by a fixed angle. So the ring closes exactly if this angle is a rational part of a full turn, perhaps after several rounds.
   - *Opening:* In a ring of radius 6 lies a coin of radius 1, with its centre 1 away from the middle. Four beads fit exactly between them, each touching the ring, the coin and both neighbours. Their radii are $3$, $\frac{12}5$, $2$ and $\frac{12}5$. Begin with a bead of another size, and again exactly four fit. Now put the coin into the middle, and four beads never fit.
   - *Afterwards the reader can* find the two points that are mirror images in both of two circles, one inside the other, with different centres
   - *Afterwards the reader can* prove that a figure closes by moving it to a symmetric one
   - *Afterwards the reader can* say what an inversion may move and what it leaves alone
   - *Needs* [What does inversion keep?](#circles): Inversions carry circles to circles and keep touching.
   - *Needs* [How does a number know that four points lie on a circle?](#circles): Two fractional linear maps that agree in three points are equal.
   - *Leads to* [What do two circles know about each other if lengths do not count?](#circles): How does one see from the radii and the distance of the centres how many beads fit?
   - *Leads to* [When does a chain of tangents close?](#conics): For polygons between two ellipses, one inside the other, the same thing happens. If one closes after $n$ steps, all do. The idea of this page does not prove it, because an inversion bends straight sides.
   - *For the writer:* The wrong turn is that a ring which begins at the narrow side needs more beads. After the inversion there is no narrow side. So the question of the page is which point must go to infinity. The centre of the coin does not work. The coin keeps this centre, but the image of the ring gets another one. A centre is the mirror image of infinity. So one needs a point whose mirror images in both circles agree, and this pair of points is what the page looks for. If the coin touches the ring, there is no such pair. Then the point of contact is sent to infinity, the circles become two walls, and the beads are equal coins that never close. The chain of the first page is of this kind. The proof that teaches most is geo.circles.one-centre.proof, a sum and a product of two numbers. Of geo.inversion.steiner.proof show Steps 1 and 3; the page replaces Step 2 by geo.circles.one-centre. Part (c) of geo.circles.mirror-pairs, the circles of Apollonius, is an exercise. The picture is the four beads and beside them four equal ones between two circles with one centre.
4. **What do two circles know about each other if lengths do not count?** 2 atoms.
   - *Answer:* One number, $g=\frac{s^2+s'^2-\delta^2}{2ss'}$ for two different circles with the radii $s,s'$ and the distance $\delta$ of their centres. An inversion whose centre lies on neither circle changes at most its sign. If the circles cross, $g$ is the cosine of an angle between them. If they touch, it is 1 or $-1$, and if they have no common point, it is larger than 1 or smaller than $-1$. For two circles between which beads lie it says whether the ring closes, and after how many steps.
   - *Opening:* A ring of radius 10 and a coin of radius 3, with the centres 3 apart, leave room for six beads. So do a ring of radius 9 and a coin of radius 3 with the same centre. In the first figure the gap is between 4 and 10 wide, in the second it is 6 everywhere. What do the two figures have in common?
   - *Afterwards the reader can* decide by a calculation whether two circles cross, touch or have no common point, and find the angle
   - *Afterwards the reader can* compute whether a ring of beads closes, and after how many steps
   - *Afterwards the reader can* prove that a number is kept by calculating it for the image
   - *Needs* [When does a ring of beads close?](#circles): Rings of beads, and the inversion that gives two circles one centre.
   - *Leads to* [Why is a circle a vector?](#circles): The formula has two radii and a distance in it. What is the number if one of the circles is a line?
   - *Leads to* [How are its circles placed?](#triangle): The condition $\delta^2=R^2-2Rr$ for a triangle between two circles is of the same kind, one equation between the two radii and the distance. It is not a condition on this number, since the sides of a triangle are straight.
   - *For the writer:* The wrong turn is to compare the gaps, and then the quotients of the radii. The second is right for circles with one centre, and there the number is $\frac12\left(\rho+\frac1\rho\right)$ for the quotient $\rho$. So a formula for all circles must become this one for $\delta=0$. Let the reader try $s^2+s'^2-c\,\delta^2$ over $2ss'$. Circles that touch from inside must give 1, so $c=1$, and then touching from outside gives $-1$ by itself. The first figure goes to the second by the inversion with the centre 30 and the radius $12\sqrt5$, if the ring has the centre 0 and the coin the centre 3. Make this the first picture. The proof that teaches most is Step 1 of geo.circles.invariant.proof, in which the two factors come out of the whole expression. Then let the centre of the inversion walk into the coin and see the sign change. The formula is the cosine rule for the two centres and a common point. In Step 1 of geo.circles.closing-number.proof use geo.circles.invariant in place of the vectors, which come on the next page. Say once that a chain may close after several rounds. As a problem let the reader find all rings of a whole radius around a coin of radius 1, with a whole distance of the centres that is not 0, between which three beads close. There are three, with $(R,\delta)=(14,1)$, $(15,4)$ and $(20,11)$.
5. **Why is a circle a vector?** 3 atoms.
   - *Answer:* Because its equation is known from four coefficients. They are fixed up to one factor, and if the factor is chosen well, only a sign is left, which says on which side of the circle one stands. On these vectors there is a product of the kind of an inner product, with one negative square. Up to its sign it gives the number of the last page, for lines too. An inversion is a reflection of the space of these vectors, so it keeps the product, and the number changes at most its sign. This number is all that two circles have. Two pairs of different circles or lines can be moved to each other by inversions exactly if its absolute value agrees.
   - *Opening:* A circle of radius 5 and a line at the distance 3 from its centre cross at an angle with the cosine $\frac35$. For two circles we have a formula with two radii and the distance of the centres. A line has no radius and no centre, and yet an inversion can turn it into a circle. Look for one formula that covers both. What do a circle and a line have in common on paper?
   - *Afterwards the reader can* write a circle or a line with a side as a vector, and read off its curvature
   - *Afterwards the reader can* calculate from the vectors whether two circles or lines cross, touch or miss each other
   - *Afterwards the reader can* decide whether one pair of circles or lines can be moved to another by inversions
   - *Needs* [What do two circles know about each other if lengths do not count?](#circles): The number that two circles keep.
   - *Needs* [What does inversion keep?](#circles): One equation for circles and lines.
   - *Needs* [What does a form say without lengths?](linear.md#nearest): Products of vectors for which a vector may be perpendicular to itself.
   - *Leads to* [Why are all these radii one over a whole number?](#circles): What does the product say about three circles that touch each other?
   - *Leads to* [What do four-vectors, circles and spinors share?](physics.md#relativity): The product here has three plus signs and one minus sign, like that of space and time with all signs changed. So the same space of dimension 4 holds the circles and the events.
   - *For the writer:* The wrong turn is to make a line a circle with a very large radius and to calculate a limit. This gives the right number and no reason. Start from the equation $k|z|^2-2\operatorname{Re}(\bar wz)+m=0$ of the first page. The proof that teaches most is Step 2 of geo.inversion.touching.proof, in which the vector of a point goes to a positive multiple of the vector of its image. After it the formula is a product that a reflection keeps. Part (c) of geo.inversion.touching, on the sum of the vectors of two circles that touch, belongs to the next page. Of geo.inversion.coaxal cite (a) and (b), and leave the pencils in (c) to the reader who wants them. In geo.circles.pairs.proof do the case of a coin in a ring in the text and give the two cases of lines as one guided question. The picture is three pairs, crossing, touching and apart, each beside its simplest form, with the absolute value of the number underneath, which for two lines is the cosine of their angle. As a problem let the reader find the number for a circle of radius $s$ and a line at the distance $h$ from its centre. It is $\frac hs$ up to its sign.
6. **Why are all these radii one over a whole number?** 3 atoms.
   - *Answer:* Three circles that touch each other in three different points leave exactly two places for a fourth one that touches all three. The curvatures in the two places add up to twice the sum of the three others. So if the three circles and one place have whole curvatures, the other place has one too. Here the curvature is 1 divided by the radius. It is negative for a circle that contains the others, and 0 for a line.
   - *Opening:* Go back to the circle of radius 1 with two halves in it. Fill every gap with the circle that touches all three sides of it, and fill the new gaps for ever. All radii are 1 divided by a whole number, $\frac13,\frac16,\frac1{11},\frac1{14},\frac1{15}$. But $\frac14$, $\frac15$ and $\frac17$ never come.
   - *Afterwards the reader can* find both circles that touch three circles which touch each other in three different points
   - *Afterwards the reader can* prove that all curvatures in such a packing are whole, and exclude some of them by remainders
   - *Afterwards the reader can* see why a square root disappears if both solutions are added
   - *Needs* [Why is a circle a vector?](#circles): Circles as vectors, and what the product says about touching.
   - *Needs* [What does inversion keep?](#circles): The chain of circles with the radii $\frac1{n^2+2}$, which is a part of this packing.
   - *Leads to* [How many balls fit in a ring around three balls that touch?](#circles): What if one direction more is free?
   - *Leads to* [How many lattice points are there?](#lattice-points): Over every fraction stands a circle, and this is the problem at the end. For two neighbours in a Farey sequence the circles touch.
   - *For the writer:* The wrong turn is to solve a quadratic equation for the new circle. Then a root appears in each step, and whole numbers look like luck. The two solutions together have no root, because they are $s+2d$ and $s-2d$. The proof that teaches most is Step 3 of geo.circles.fourth-circle.proof. Of Step 4 show the first equation, which is the answer of the page, and fold the rest. The argument on the sign of the product in Step 2 is needed for the balls as well, so show it here. The equation of Descartes is part (d) in another form; name it and cite geo.inversion.descartes. Say what is not proved, that a remainder which is allowed need not occur. The number 78 has the remainder 6 modulo 12, and by computation it is no curvature of this packing. That every large number with an allowed remainder occurs was conjectured for such packings and was disproved for some of them in 2023, by Haag, Kertzer, Rickards and Stange; look up the state for this packing when the page is written. The picture is the packing with the curvatures written into the circles. Close with x.geo.circles.fractions.
7. **How many balls fit in a ring around three balls that touch?** *(tangent)* 2 atoms.
   - *Answer:* Always six, if each ball of the ring touches all three and its two neighbours. Such a ring exists exactly if the three balls are not all equal. In the plane three touching circles leave two places. In space the vectors of the places fill a circle in a plane, and those of touching neighbours are 60 degrees apart on it. Opposite balls of the ring have the same sum of curvatures.
   - *Opening:* Two balls of radius 1 touch, and a ball of radius $\frac1{12}$ lies in the gap and touches both. Put a ring of balls around them, each touching all three and the one before, and begin with a ball of radius $\frac1{24}$. After six balls the ring is closed, and the six radii are $\frac1{24},\frac1{19},\frac19,\frac14,\frac19,\frac1{19}$. Begin with a ball of any other radius between $\frac1{24}$ and $\frac14$. Again there are six.
   - *Afterwards the reader can* write balls as vectors and read off touching from an inner product
   - *Afterwards the reader can* compute all balls of a ring from two neighbours
   - *Afterwards the reader can* explain why the number six does not depend on the sizes, and when there is no ring
   - *Needs* [Why are all these radii one over a whole number?](#circles): The same argument in the plane. There the vectors perpendicular to three given ones form a line, and here they form a plane.
   - *Leads to* [How is a packing bounded from above?](#packing): If an inversion makes two of the three balls into parallel walls, the ring becomes six equal coins around a seventh. Is this also the densest way to lay equal coins in the plane?
   - *For the writer:* The wrong turn is to expect that the number of balls depends on the three sizes, as the number of beads depends on two circles. The proof that teaches most is Step 3 of geo.circles.six-balls.proof. The vectors that are left have length 2 and the inner product 2, so the angle is 60 degrees. One can also send the point of contact of the two large balls to infinity and see six equal coins around a seventh. Show it as a picture, and say that the vectors give the radii as well. The theorem speaks of balls that touch from outside. In geo.circles.ring-exists the six curvatures are $S+2\sqrt\Sigma\cos(\varphi+60°j)$. For three equal balls at least one of any six places belongs to a plane or to a ball that contains the others. The picture is the ring around the three balls, and beside it six vectors in a plane. As a problem let the reader find the other four radii if two neighbours of a ring around $A$, $B$, $C$ are known.
8. **Which maps keep all circles?** 3 atoms.
   - *Answer:* Among the maps that only rearrange the points, so among the bijections, the products of inversions and no others. An even number of inversions gives a fractional linear map, and an odd number gives one after conjugation. Nothing about continuity has to be assumed. Three points and the choice whether the plane is turned over decide the map.
   - *Opening:* Somebody rearranges the points of the plane and the point $\infty$. You are told only that the points of every circle and of every line form a circle or a line again, and that $0$, $1$ and $\infty$ are in their old places. Then $2+3i$ is in its place too, or it is at $2-3i$, and you know as much of every other point.
   - *Afterwards the reader can* prove that a bijection which keeps circles and lines is fractional linear, perhaps after conjugation
   - *Afterwards the reader can* find such a map from the images of three points and of one more that is not on the circle or line through them
   - *Afterwards the reader can* write a fractional linear map as a product of inversions
   - *Needs* [How does a number know that four points lie on a circle?](#circles): Fractional linear maps, and that three points can be sent to three others.
   - *Needs* [Must a map that keeps straight lines be linear?](#affine): A bijection of the plane that keeps lines is affine.
   - *Leads to* [What does a flat map show when the globe turns?](#circles): Some of these maps are turns of a sphere.
   - *Leads to* [What does the hyperbolic plane look like from inside?](#hyperbolic): The maps among them that carry a half-plane to itself keep the distances of the hyperbolic plane.
   - *For the writer:* The wrong turn is that a map which keeps circles must be a similarity. The map $\frac1z$ is a counterexample, and it shows the hidden assumption, that $\infty$ stays in its place. The same thought is the cure. Bring $\infty$ home by a fractional linear map, and then lines go to lines. The proof that teaches most is Step 3 of geo.circles.circle-maps.proof. After the theorem on lines one circle is enough to exclude all affine maps but the similarities. The older atom grp.linear.mobius-fixed-points-from-eigenlines says a part of what the cited one says. The picture is a net of squares and its image under $\frac1z$. Close with x.geo.circles.antipodes.
9. **What does a flat map show when the globe turns?** 2 atoms.
   - *Answer:* Project the sphere from its north pole to the plane. Circles on the sphere go to circles and lines. A turn of the sphere becomes a fractional linear map $\frac{az+b}{-\bar bz+\bar a}$, and every map of this form with $a,b$ not both 0 is a turn or the identity. One recognises a turn by its fixed points. They are opposite points of the sphere, and if they are sent to $0$ and $\infty$, the map becomes the multiplication by a number of absolute value 1.
   - *Opening:* Take a number, say 3, and compute $\frac{1+z}{1-z}$. Do it again with the result, and again. You get $-2$, $-\frac13$, $\frac12$, and then 3. Try your own number. Every number is home after four steps, if $1$ may go to $\infty$ and $\infty$ to $-1$. Four times the same step and home again, like a thing that is turned by a right angle. Which thing?
   - *Afterwards the reader can* project a point and a circle of the sphere to the plane and back
   - *Afterwards the reader can* write down the fractional linear map of a given turn, and find the axis of a given map
   - *Afterwards the reader can* decide whether a fractional linear map is a turn of this sphere
   - *Needs* [Which maps keep all circles?](#circles): Turns keep circles, so they become fractional linear maps, perhaps after conjugation.
   - *Needs* [Which maps keep distances?](#plane-motions): A map that keeps distances is known from few points.
   - *Leads to* [When does a fractional linear map come home?](#circles): The map $\frac{2z+1}{1-z}$ is home after six steps and is not a turn of this sphere. What is it?
   - *Leads to* [What do quaternions know about rotation?](physics.md#spin): The matrices with the rows $(a,b)$ and $(-\bar b,\bar a)$ and determinant 1 are the unit quaternions, and two of them belong to each turn.
   - *Leads to* [How many shapes of triangles are there?](#triangle): The shapes of triangles are the points of such a sphere.
   - *For the writer:* The wrong turn is that every map which comes home is a turn of the sphere. For $\frac{2z+1}{1-z}$ the fixed points are the solutions of $z^2+z+1=0$, and they are not opposite points. Let the reader find this and keep the question. The proof that teaches most is Step 3 of geo.circles.turns.proof, in which the formula for the chord does not change. The rest of that proof may be cut into exercises. In place of Step 7 the page can say that a turn is the square of the turn by half the angle, and that the square of either kind of map is fractional linear. In Step 4 the map is given on the sphere only, so use the earlier theorem for two lists of points with the same distances. Of geo.inversion.stereographic show (a), (b) and (c), and say (d) without its proof. The picture is a globe that the plane cuts in the equator, with one circle and its shadow, and the stations $3,-2,-\frac13,\frac12$ of the opening and $0,1,\infty,-1$ on one great circle. As a problem let the reader find the two turns about the axis through $\pm1$ by $120°$. The remark in geo.circles.turns.proof reads the angle from the matrix.
10. **When does a fractional linear map come home?** 2 atoms.
   - *Answer:* Look at the map from its fixed points. If there are two, send them to $0$ and $\infty$, and the map multiplies by a number $\kappa$. If there is one, send it to $\infty$, and the map is a shift, which never comes home. The multiplication is home after $n$ steps exactly if $\kappa^n=1$, and one point that is home without being fixed is enough to know this. If the coefficients are rational and the map is not the identity, it is home for the first time after 2, 3, 4 or 6 steps, or never.
   - *Opening:* With whole numbers in the formula, $-z$ comes home after two steps, $\frac1{1-z}$ after three, $\frac{1+z}{1-z}$ after four and $\frac{2z+1}{1-z}$ after six. Is there a formula with whole numbers that needs exactly five steps?
   - *Afterwards the reader can* find the fixed points of a fractional linear map and its simple form
   - *Afterwards the reader can* decide from the trace and the determinant whether a map other than the identity comes home, and when
   - *Afterwards the reader can* explain why only few periods occur with rational coefficients
   - *Needs* [What does a flat map show when the globe turns?](#circles): Maps of this kind that are turns.
   - *Needs* [What do two circles know about each other if lengths do not count?](#circles): The number that says how many beads close a ring.
   - *Leads to* [When does a ring of beads close?](#circles): Some map of this kind, a turn in other coordinates, carries each bead to the next. If one bead comes home, all do.
   - *Leads to* [Which rotations can a lattice have?](groups.md#rotations): A turn that carries a lattice in the plane to itself has the order 1, 2, 3, 4 or 6. There too twice a cosine must be a whole number.
   - *Leads to* [What are its motions?](#hyperbolic): For maps with real coefficients and a positive determinant the same number tells the three kinds of motions.
   - *For the writer:* The wrong turn is to follow one number through many steps. For $\frac{3z+1}{3-z}$ the fractions grow, and no finite table proves that 0 never returns. The trace says it at once, since $\frac{36}{10}$ is not on the list $0,1,2,3$. The proof that teaches most is Step 3 of geo.circles.period.proof, in which a rational number is a zero of a polynomial with leading coefficient 1. Of geo.inversion.moebius show only part (b), with the eigenvectors of the matrix as the two fixed points, and use that conjugate maps are one map in two coordinates. If $\infty$ is the only fixed point, the map is $\alpha z+\beta$, and $\alpha\ne1$ would give a second one. So it is a shift. The picture is the paths of the powers of a map, circles around two points, arcs or spirals from one point to another, and circles that touch in one point. Close with x.geo.circles.whole-rings, where the numbers 3, 4 and 6 return and decide how many beads a ring with whole measures can have.
11. **How many circles touch three given circles?** *(tangent)* 1 atoms.
   - *Answer:* At most eight circles, if the three centres are not on one line, and eight occur. Each circle that is sought touches each given one from outside or from inside. This gives signs, and for fixed signs the equations are linear but one. Three circles that touch each other in three different points have, wherever their centres lie, exactly two other circles or lines that touch all of them.
   - *Opening:* Put three coins of radius 1 with their centres at $(0,0)$, $(4,0)$ and $(0,4)$. Exactly eight circles touch all three. Push the coins together until each touches the two others. Apart from the coins themselves there are now two. Where are the six others?
   - *Afterwards the reader can* turn a question on touching circles into equations with signs
   - *Afterwards the reader can* find all circles that touch three given ones in a numerical example
   - *Afterwards the reader can* say why the two bounds, eight and two, do not contradict each other
   - *Needs* [Why are all these radii one over a whole number?](#circles): The case in which the three circles touch.
   - *Leads to* [How does one count a meeting point?](#bezout): For fixed signs one meets a line with a quadric. That curves of degrees $m$ and $n$ without a common part have at most $mn$ common points is the general theorem for the plane.
   - *For the writer:* The wrong turn is to believe that each of the $2^3$ choices of signs gives one circle. In the opening it does. For the centres $2$, $-2$ and $\frac i{10}$ and the radii $1$, $1$ and $\frac12$ one choice gives two circles and the opposite one none. What holds is this. If the radius that is sought may be negative, opposite choices have the same solutions up to its sign, and each of the four pairs has at most two. The proof that teaches most is Step 2 of geo.inversion.apollonius.proof, in which the difference of two quadratic equations is linear. When the coins touch, three of the four pairs of choices give only the coins themselves. This is Step 3 of geo.circles.fourth-circle.proof. The picture is the eight circles in four pairs. As a problem let the reader find the two radii for three coins of radius 1 that touch, and compare them with the formula for the curvatures.

<a id="incidence"></a>

### What does a set of points force on its lines?

If finitely many points of the real plane do not all lie on one line, some line contains exactly two of them. In a finite plane this can fail. In every plane $n$ points and $n$ lines meet at most about $n^{3/2}$ times, because two points have only one line. In the real plane they meet at most about $n^{4/3}$ times, because lines there are also a drawing, and a drawing with many edges has many crossings. A drawing with circles in place of lines bounds how often one distance occurs. For the points of space in which lines meet in three independent directions a drawing says too little, and a polynomial of small degree takes its place.

*What belongs here.* A reading belongs if finitely many points or lines are given and one counts what they form together, such as meetings, triangles or distances. Numbers belong here if they are drawn as points. Theorems on single figures of lines, such as those of Pappus and Desargues, belong to projective geometry. Lattice points in a large body belong to the inquiry on lattice points, and sums and products of whole numbers to additive number theory.

1. **Is there a line through exactly two points?** 2 atoms.
   - *Answer:* In the real plane there is one for every finite set of points that do not all lie on one line. Take a line through two of the points and another of the points outside it, as close to each other as possible, and this line has exactly two. In the small plane whose points are pairs of numbers modulo three it can fail. What holds in every plane is weaker. If $n$ points do not all lie on one line, at least $n$ lines contain two or more of them.
   - *Opening:* On endless squared paper every line through two crossings contains infinitely many others. Cut out a finite piece in any shape, so that not all its crossings are on one line. Now some line contains exactly two of them. Try to avoid it.
   - *Afterwards the reader can* find a line with exactly two of the given points by following the proof
   - *Afterwards the reader can* say why going from line to line proves nothing until something gets smaller in each step
   - *Afterwards the reader can* prove that $n$ points have at least $n$ lines, and say in which planes the proof works
   - *Needs* [When do two flat pieces of a space meet?](#affine): Lines in a plane over any field. Two different points lie on one line, and two lines have at most one common point.
   - *Needs* [What does the right angle prove?](#plane-motions): The theorem of Pythagoras. By it the foot of the perpendicular is the point of a line that is nearest to a given point.
   - *Leads to* [How often can points and lines meet?](#incidence): The lines through two of the points are at least $n$. How many of them can be rich, with many points on each?
   - *Leads to* [What do many common points force?](#bezout): Over the complex numbers there are nine points like those of the small plane, the inflection points of a smooth cubic curve.
   - *For the writer:* The wrong turn is to begin with any line. If it has a third point, one goes on to another line, and as the set is finite, this must end. It need not end, since one can walk in a circle, and with all nine points modulo three every walk does. The proof must give the walk something that gets smaller. A distance does this, and the small plane has none. Say aloud where the real numbers enter, in the sentence that two of three points are on one side of the foot. The smaller distance follows from the area of one triangle, computed in two ways, and no sine is needed. The proof that teaches most is this one, geo.plane.sylvester-gallai.proof. The picture is the piece of nine points with its twelve lines through two, and beside it the four bent lines that they become modulo three. Say what is known further and quote it. Green and Tao proved in 2013 that for all sufficiently large $n$ there are at least $\frac n2$ such lines, if the $n$ points are not all on one line. Close with x.geo.plane.many-lines, which gives the $n$ lines of the real plane by removing one point. The proof of comb.algebraic.lines by Fisher's inequality belongs to the inquiry on counting with vectors and is only named.
2. **How often can points and lines meet?** 3 atoms.
   - *Answer:* In any plane $n$ points and $n$ lines meet at most $n^{3/2}+n$ times, because two points have only one common line. In the real plane they meet at most $4n^{4/3}+5n$ times. There the lines are a drawing with the points as vertices, too many edges in a drawing must cross, and two lines cross only once.
   - *Opening:* Calculate modulo the prime number 1009. The plane has 1,018,081 points and 1,019,090 lines, and they meet 1,028,261,810 times. Now take as many points and as many lines on real paper, as cleverly placed as you like. They meet fewer than 416 million times.
   - *Afterwards the reader can* bound meetings of points and lines by counting pairs of points
   - *Afterwards the reader can* turn a weak bound into a strong one by looking at a random part
   - *Afterwards the reader can* test a claim on points and lines in a finite plane first
   - *Needs* [Is there a line through exactly two points?](#incidence): Lines in any plane, and what the real plane has more.
   - *Needs* [Why may expectations always be added?](probability.md#independence): The average of a sum is the sum of the averages.
   - *Leads to* [Can a set of numbers have few sums and few products?](#incidence): Where do many lines with many points on each come from, if nobody has drawn any?
   - *Leads to* [How often can the same distance occur?](#incidence): What if the lines are replaced by circles of one size?
   - *For the writer:* The wrong turn is to improve the count of pairs. One looks for a sharper estimate and there is none, because the count uses only that two points have one line, and in the finite plane it is right up to a constant. One must use something that the finite plane does not have. There nobody can draw. The proof that teaches most is Step 2 of comb.probabilistic.crossing.proof. A vertex survives with the probability $p$, an edge with $p^2$ and a crossing only with $p^4$. Euler's formula, that a drawing without crossings and without double edges has at most $3n-6$ edges for $n\ge3$, is quoted. The count of pairs uses that the square of a mean is at most the mean of the squares. Say why in a line. The picture is the grid of comb.probabilistic.incidences for $k=10$, with $2000$ points and $1000$ lines that contain ten points each, and beside it a few of these lines as a graph. It shows that the exponent $\frac43$ is right. Close with x.geo.incidence.rich-lines.
3. **Can a set of numbers have few sums and few products?** *(tangent)* 1 atoms.
   - *Answer:* Not both very few. The sums and the products of $n$ real numbers are the two sides of a grid, and for each pair $a,b$ of the numbers with $a\ne0$ there is a line of its own with $n$ points of this grid. So one of the two sides has at least $\frac1{10}n^{5/4}$ members.
   - *Opening:* The numbers $1,2,\dots,10$ have only 19 different sums of two, equal ones allowed, but 42 products. The powers $1,2,4,\dots,512$ have only 19 products, but 55 sums. Look for ten numbers with fewer than 45 of each.
   - *Afterwards the reader can* turn an equation between numbers into points on lines
   - *Afterwards the reader can* prove that few sums and few products exclude each other
   - *Afterwards the reader can* say where the proof uses that the numbers are real
   - *Needs* [How often can points and lines meet?](#incidence): The bound for points and lines in the real plane.
   - *Leads to* [Can sums and products both be few?](numbers.md#additive): For positive numbers the slopes alone give the exponent $\frac43$, up to a logarithm.
   - *For the writer:* The numbers $1,2,3,4,6,8,12,16,24,48$ have 40 sums and 27 products and solve the opening. The wrong turn is a good feeling with a wrong conclusion. Steps of equal size give few sums, equal factors give few products, and no set of three or more positive numbers has both, so one of the two numbers should be almost $n^2$. Erdős conjectured this in 1976, and it is usually named after him and Szemerédi. For real numbers it is false. Bloom, Sawin, Schildkraut and Zhelezov (arXiv 2605.28781, May 2026) find arbitrarily large sets for which both numbers are smaller than $n^{2-c}$ with a fixed $c>0$. The paper leaves the question open for whole numbers. The page quotes this, after the state has been looked up again. The proof that teaches most is Step 1 of geo.incidence.sums-products.proof, the choice of the lines $y=a(x-b)$. Nothing about numbers is estimated, a question on numbers is only drawn. The picture is the grid for $1,\dots,10$ with 19 columns and 42 rows and a few of the hundred lines. In a finite field the whole field has as few sums and products as elements, and the page says where the proof stops there. As a problem let the reader do the same for the sums $a+b$ and the sums $a^2+b^2$ of the squares of $n$ positive numbers, with the parabolas $y=(x-a)^2+b^2$. They are shifts of one parabola, and the reader has to find which properties of lines the drawing uses.
4. **How often can the same distance occur?** 4 atoms.
   - *Answer:* Among $n$ points of the plane at most $4n^{4/3}+5n$ times. Draw the circles of radius 1 around the points and use the arcs between neighbouring points as edges, as before with lines. A grid of the right size has one distance more than $C$ times as often as it has points, for every number $C$. For 80 years it was believed that no set of $n$ points has $n^{1+\varepsilon}$ such pairs, for a fixed $\varepsilon>0$ and arbitrarily large $n$. This is false.
   - *Opening:* Mark the 400 crossings of a piece of squared paper, 20 by 20. Neighbours at the distance 1 give 760 pairs. Which distance occurs most often? It is $\sqrt{65}$, with 1744 pairs. Why 65, and not 1 or 50 or 100?
   - *Afterwards the reader can* find the most frequent distances of a grid from sums of two squares
   - *Afterwards the reader can* repair a proof when lines become circles, with double edges and with edges that meet twice
   - *Afterwards the reader can* conclude from a bound for one distance that there are many different ones
   - *Needs* [How often can points and lines meet?](#incidence): Lines as a drawing, and the proof with a random part.
   - *Needs* [What becomes of a prime number when i is admitted?](numbers.md#whole-numbers): All ways to write a number as a sum of two squares, from its Gaussian factors.
   - *Leads to* [In how many points can lines in space meet in three directions?](#incidence): The turns of the plane that carry one point to another form a line in space, and so equal distances become lines that meet or are parallel. How often can lines in space meet?
   - *For the writer:* The wrong turn is to put the points as close as the unit allows, like the middles of the cells of a honeycomb. Then each point has at most six partners. It breaks because one looks at nearest neighbours. In a large grid with $\sqrt{65}$ as the unit a point far from the edge has 16. In the opening two things compete, the number of arrows of one length and the room for them. The distance 5 has 12 arrows and 1688 pairs, and $\sqrt{85}$ has 16 longer ones and 1520 pairs. In larger squares other numbers win, such as 325. First take the count of pairs, comb.incidence.unit-distances, in which two circles have at most two common points. It gives the exponent $\frac32$, and for fewer than about 40,000 points it is the better bound. Say this, since the new bound is about growth. Then make a table of the properties of lines that the drawing used, and of what is left of each for circles. The proof that teaches most is geo.incidence.unit-distances.proof, because one sees what has to be mended. Two arcs may join the same points, and arcs with a common end may meet again. For this geo.incidence.crossing says what the crossing lemma really needs. The fact on drawings that it uses is quoted, Euler's formula together with a theorem of Hanani and Tutte. In geo.incidence.grid-distances the number of sums of two squares is taken from nt.q-series.two-squares. For $5^j$ the page can say it in two lines, because the Gaussian integers with the norm $5^j$ are $(2+i)^a(2-i)^{j-a}$ with $0\le a\le j$ times one of the four units. The picture is the 16 arrows of length $\sqrt{65}$ from one crossing. Say what is known and look it up again when the page is written. Erdős conjectured in 1946 that the grid is best up to a factor $n^{o(1)}$. In May 2026 a construction found by a model of OpenAI disproved it, with $n^{1+\varepsilon}$ pairs for a fixed $\varepsilon>0$ and arbitrarily large $n$, and Alon, Bloom, Gowers and six others explained and checked it (arXiv 2605.20695). The points are related to number fields whose degree grows, as the grid is to the Gaussian integers. The upper bound with the exponent $\frac43$ dates from 1984. Look up whether it has been lowered. Close with x.geo.incidence.distinct-distances.
5. **In how many points can lines in space meet in three directions?** 2 atoms.
   - *Answer:* In at most $(2L)^{3/2}$ points, if there are $L$ lines. Among the polynomials other than zero that vanish in all these points take one of the smallest degree. If every line had many of them, the polynomial would vanish on whole lines, and then its derivatives would vanish in all the points too, in three independent directions. They have smaller degree, so this is impossible. So some line has few of the points. Remove it, and repeat.
   - *Opening:* The 12 edges of a cube meet in 8 corners, in three directions each. Can one do better with fewer lines? Take five planes such that any three have exactly one common point and no point is on four. They meet in pairs in 10 lines and by threes in 10 points. In each of these points three of the lines meet that do not lie in one plane.
   - *Afterwards the reader can* find a polynomial of small degree that is zero in given points by counting coefficients
   - *Afterwards the reader can* use that a polynomial with more zeros on a line than its degree is zero on the line
   - *Afterwards the reader can* build sets of lines with many joints
   - *Needs* [How often can points and lines meet?](#incidence): Points and lines in the plane, where one can draw.
   - *Needs* [How often can the same distance occur?](#incidence): Equal distances in the plane, to which the page returns at its end.
   - *Needs* [Do its values determine a polynomial?](rings.md#polynomial-choices): A polynomial of degree $d$ in one variable has at most $d$ zeros.
   - *Needs* [What is a triangle made of?](#triangle): Turns of the plane as maps of complex numbers.
   - *Leads to* [When does a polynomial have a nonzero value?](combinatorics.md#algebra-counts): Other counts in which a polynomial of small degree does the work, such as that of a set over a finite field that contains a line in each direction.
   - *For the writer:* The wrong turn is to project the lines to a plane and to use the bound for points and lines. The points still lie on three lines each, but in the plane this allows far more. The $4m-1$ lines $x=i$, $y=j$ and $x+y=s$ with $1\le i,j\le m$ and $2\le s\le2m$ have $m^2$ such points. The shadow has forgotten that the three directions are independent, and nothing else was given. The proof that teaches most is Step 1 of comb.incidence.joints.proof. It uses that a system of linear equations with more unknowns than equations has a solution other than zero, and partial derivatives of polynomials. Say both in a line. Do it for the real numbers and fold the case of characteristic $p$. The example with planes shows that the exponent $\frac32$ is right, and the cubic grid of x.comb.incidence.grid-joints is the other one. That the planes are asymptotically best is a theorem of Yu and Zhao (arXiv 1911.08605), which is quoted. Then return to distances with geo.incidence.turns-are-lines. Equal distances in the plane are lines in space that meet or are parallel, and so Guth and Katz proved by polynomials that $n\ge2$ points have at least $\frac{cn}{\log n}$ different distances, with a fixed $c>0$. Say that this is quoted and that the bound for the lines there is another theorem than the one for joints. The picture is the five planes with their ten lines. As a problem let the reader show that a set of $J$ points in space is contained in the zeros of a polynomial $f\ne0$ of degree at most $(6J)^{1/3}$, for $J\ge1$, and find the smallest degree for the eight corners of a cube.
6. **How much area does a lattice polygon have?** *(tangent)* 3 atoms.
   - *Answer:* For a convex polygon with its corners on the crossings of squared paper it is $I+\frac B2-1$, if $I$ crossings lie inside and $B$ on the boundary. Cut the polygon into triangles that have crossings as corners and no others in them. There are always $2I+B-2$ triangles, however one cuts, and each has the area $\frac12$.
   - *Opening:* The tilted square on $(0,0)$ and $(3,1)$ has the area 10. It has nine crossings inside and only its four corners on the boundary, and $9+\frac42-1=10$. Now take a square and mark any five points inside it. Cut the square into triangles whose corners are its four corners and the five points, and let no triangle contain one of these nine points except as a corner. You get twelve triangles. Can you get eleven, or thirteen, with other cuts or other points?
   - *Afterwards the reader can* compute the area of a convex lattice polygon by counting
   - *Afterwards the reader can* say how many triangles and how many segments a division has before drawing it
   - *Afterwards the reader can* explain why there is no such formula in space
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The area of a parallelogram is the absolute value of a determinant.
   - *Helped by* [How often can points and lines meet?](#incidence): It shows where the $3n-6$ in Euler's formula comes from, for drawings that cut a convex polygon into triangles.
   - *Leads to* [How many lattice points are there?](#lattice-points): In space the counts for the body and for its double are needed as well.
   - *For the writer:* The wrong turn is that each crossing owns a unit square, so that the area is the number of crossings. The square of side 3 has 16 of them and the area 9. At the boundary the little squares stick out, by half at a side, and at all corners together by one square more. So give each crossing the part of a full turn that the polygon fills there. The sum is $I+\frac B2-1$, and an empty triangle gets $\frac12$. So the number of the triangles is a count of angles. That each has the area $\frac12$ is a second step, by a determinant. The sum of the angles of a triangle is known from school, and for a convex polygon it follows by cutting it into triangles from one corner. The proof that teaches most is Step 3 of geo.incidence.triangles.proof, in which all angles are added twice. Fold Step 4, on the sides. The picture is one polygon with two divisions, long thin triangles and short ones, and one fan of angles around an inner point. In space the tetrahedron with the corners $(0,0,0)$, $(1,0,0)$, $(0,1,0)$ and $(1,1,h)$ has no other lattice points, and its volume $\frac h6$ is as large as one likes. Of geo.lattice-polytopes.reeve show (a) and (b). As a problem let the reader find the area of the triangle with the corners $(0,0)$, $(5,2)$ and $(1,4)$ by counting, and then show that two neighbours in the list of all fractions from 0 to 1 in lowest terms with denominators at most $N$, drawn as the points (denominator, numerator), form an empty triangle with the origin. By geo.incidence.lattice-triangles (a) it has the area $\frac12$.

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
   - *Leads to* [Which maps keep all circles?](#circles): On the line of complex numbers these maps send circles to circles.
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

A conic is a curve with an equation of degree two, and each page finds one more thing that the number two gives. A plane cuts a cone in such a curve, and if the curve is an ellipse, two balls in the cone show its two foci. A mirror of this shape sends light from one focus to the other. If a conic contains no line, each line meets it in at most two points, and any five of its points fix it. With a ruler one then finds as many others as one likes. And if a chain of tangents from an ellipse to another one inside it closes once, it closes from every point.

*What belongs here.* A reading belongs if a conic is studied by its points, its tangents or its equation of degree two, over the real numbers or another field. What projective maps do to conics is taken from the inquiry on projective geometry, circles have their own inquiry, and quadratic forms in more variables belong to bilinear forms. Rational points without a given first one belong to the inquiry on Hasse's principle, and curves of degree three to that on cubic curves.

1. **Why do distances, cones and equations give the same curves?** 6 atoms.
   - *Answer:* If the cut is an ellipse, put into the cone the two balls that touch the cutting plane. From a point of the cut all tangents to one ball are equally long, so the distances to the two points of contact can be read on a line of the cone, and there their sum is constant. For a hyperbola it is the difference, and for a parabola there is one ball and a line. Squaring removes the roots from each of these conditions, and an equation of degree two is left. Conversely every real equation of degree two in two unknowns gives an ellipse, a parabola or a hyperbola, or else at most two lines, one point or nothing.
   - *Opening:* A cone of paper has the slope of $45^\circ$ on all sides. A ball of radius 1 lies in it, and further out one of radius 9. Cut with a plane that passes between the balls and touches both. One end of the cut is much nearer to the tip than the other. And yet the cut has the same shape at both ends. It is 8 long and 6 wide.
   - *Afterwards the reader can* find the foci and the axes of a cut from the cone, the slope of the plane and its distance from the tip
   - *Afterwards the reader can* pass between a condition on distances and an equation
   - *Afterwards the reader can* say from the parallel plane through the tip which kind of curve is cut
   - *Needs* [What does positivity add?](linear.md#nearest): Inner products and lengths.
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): A real symmetric matrix has perpendicular eigenvectors, which remove the mixed term.
   - *Helped by* [What is a point at infinity?](#projective): The lines of the cone in the parallel plane through the tip are the points at infinity of the cut. There are none, one or two.
   - *Leads to* [Where do rays of light go?](#conics): What are the two points of contact good for?
   - *Leads to* [What does the derivative know about the triangle?](#triangle): An ellipse is found inside every triangle, and its foci have a meaning.
   - *For the writer:* The wrong turn is that the cut must be blunt at the wide end of the cone and pointed at the narrow end, like an egg. It breaks because the plane meets the two sides of the cone at different angles, and this cancels the widening exactly. The proof shows it, since it treats the two balls alike and does not know which one is small. The proof that teaches most is that of geo.conics.dandelin-ellipse, told with the two equal tangents. The foci are found in it and not defined. The calculation in geo.conics.dandelin (c) is needed for the converse, that every point with this sum of distances lies on the cone. The picture is the cone from the side with the balls of radius 1 and 9 and the plane as a line, and beside it the cone in space with one point $X$ and its two pairs of equal tangents. Take the cone $x^2+y^2=z^2$ and the plane $\sqrt7x+5z=9\sqrt2$ of geo.table.eg-cone, and keep this ellipse as the table of the later pages. Say why each point of the cut lies between the two circles in which the balls touch the cone, since otherwise the two lengths would have to be subtracted. Say what the word conic means, and name the distance $2\sqrt7\approx5.29$ of its foci, since the next page begins with it. Say that one cone contains every ellipse up to its place, but not every hyperbola. A cone with a right angle at its tip has no hyperbola whose asymptotes form an angle of more than $90^\circ$ around it.
2. **Where do rays of light go?** 4 atoms.
   - *Answer:* From one focus of an ellipse to the other, since the mirror image of the first focus in any tangent has the distance $2a$ from the second. So the tangents are the creases that lay the first focus on a circle around the second. A parabola has a line in place of this circle, and rays parallel to its axis meet in its focus.
   - *Opening:* Light can be studied by folding paper. Cut a disc of radius 8 and mark a point at the distance 5.29 from its centre, which is the distance of the two foci on the last page. Fold the edge so that it lands on the point, and make a crease. Do this forty times with other places of the edge. Nobody has drawn a curve, and yet there it is in the middle, a region 8 long and 6 wide that no crease enters.
   - *Afterwards the reader can* construct tangents of an ellipse by folding
   - *Afterwards the reader can* prove the law of the mirror without derivatives
   - *Afterwards the reader can* follow a ray through the foci over many reflections
   - *Needs* [Why do distances, cones and equations give the same curves?](#conics): The two foci and the sum of the distances.
   - *Leads to* [What does a ball on an elliptic table never cross?](#conics): What does a ray do that misses both foci?
   - *For the writer:* The wrong turn is that light takes the shortest way from the first focus to the wall and on to the second. All these ways have the same length 8. What is shortest at $P$ is the way over the tangent at $P$. If a wall touches the ellipse at $P$ from inside, the way over $P$ is even the longest among the ways over this wall. The law of the mirror depends only on the tangent. The proof that teaches most is that of geo.table.folds. A broken way of constant length is unfolded and becomes the radius of a circle. The mark is at the distance $2\sqrt7\approx5.29$. The picture is the disc with its creases, and then one crease with $F_1$, $G$, $P$ and the equal angles. A ray through the foci tends to the long axis, and quickly. On the table the tangent of half the angle with the axis is divided by about 4.9 each time, once the ray runs away from the other focus. The page proves in a line that the points with the same distance from two points form the line perpendicular to the segment between them. Close with x.geo.conics.feet.
3. **What does a ball on an elliptic table never cross?** 2 atoms.
   - *Answer:* If its first line does not meet the segment between the foci, a smaller ellipse with the same foci, which all its lines touch. The reason is a number that no reflection changes, the product of the signed distances of the two foci from the line. If the product is 0, all lines pass through a focus. If it is negative, all lines pass between the foci, and each touches one hyperbola or is one of its asymptotes, or the ball runs along the short axis.
   - *Opening:* On a table 8 long and 6 wide a ball lies at the end $(0,3)$ of the short axis. Kick it towards $(3,0)$. It is reflected at the edge like light, and however long it runs, a region in the middle stays free, 5.66 long and 2 wide. Kick it towards $(2,0)$ instead. Now there is no such region, and each of its ways crosses the middle part of the long axis. Where is the border between the two cases?
   - *Afterwards the reader can* compute the kept number of a line, and the conic, if there is one, that belongs to it
   - *Afterwards the reader can* decide whether a path will ever cross the segment between the foci
   - *Needs* [Where do rays of light go?](#conics): The ways to the two foci make equal angles with the tangent, and a ray through a focus passes through a focus after each reflection.
   - *Leads to* [Why is the way always 20?](#conics): Can the ball come home?
   - *For the writer:* The wrong turn comes from the page before. A ray through a focus comes as near to the long axis as one likes, so one expects that every ball does so in the end. It breaks at the kept number. For a ray through a focus it is 0 and stays 0. For the kick towards $(3,0)$ it is 1 on every line, and the free region has the half axes $\sqrt8$ and 1. The border in the opening is at $\sqrt7$, the focus. The proof that teaches most is Step 2 of geo.table.caustic.proof. The product is $d_1d_2\langle f_1,n\rangle\langle f_2,n\rangle$. The distances $d_1,d_2$ stay, and the mirror makes the two inner products change places. There is a second way, by folding. Let $G$ and $G'$ be the mirror images of the first focus in a line of the path and in the next one, which meet at $P$. The triangles $F_2PG$ and $F_2PG'$ have two equal sides and the same angle at $P$, so $|F_2-G|=|F_2-G'|$. As $|F_2-G|^2=4(k+c^2)$, this is the kept number again. If $k>0$, the page before says that the line is a tangent of the ellipse that belongs to the circle around $F_2$ through $G$. That the ellipse is smaller than the table needs one line, since a chord of the table has $w^2<16u^2+9v^2$ and so $k<9$. The picture has three paths on one table, one around an ellipse, one through the foci and one between the branches of a hyperbola. State the law of reflection first. Close with x.geo.table.kick, parts (a) and (c). For a ball on the long axis the place alone decides which case it is, unless it is kicked along the axis.
4. **Why is the way always 20?** *(tangent)* 1 atoms.
   - *Answer:* Because the ball runs between the walls of a rectangle. The tangents at its four bounces form a rectangle whose corners lie on the circle of radius 5, and the path crosses this rectangle twice in width and twice in height, always with the same slope up to the sign. So its length is twice the diagonal.
   - *Opening:* Kick the ball on the table from $(4,0)$ to $(0,3)$. It runs around a rhombus and is home after a way of 20. Kick it from $(3.2,\,1.8)$ parallel to the long axis. It runs around a rectangle, and again it is home after 20. From every point of the edge there is such a path with four bounces, and the way is always 20.
   - *Afterwards the reader can* find the points from which the two tangents to an ellipse are perpendicular
   - *Afterwards the reader can* find the closed path with four bounces from a given point of the edge
   - *Needs* [What does a ball on an elliptic table never cross?](#conics): All lines of a path touch the same ellipse, if the first line touches it.
   - *Leads to* [When does a chain of tangents close?](#conics): Four bounces always close around one particular inner ellipse with the same foci. What about three, or five?
   - *For the writer:* The wrong turn is to look for symmetry. The rhombus and the rectangle are symmetric in both axes, but a path from another point is only a parallelogram, and nothing seems to be left. What is left is the four tangents. The proof that teaches most is Step 4 of geo.table.box.proof, where the length is found without a single corner. The picture is one path in its rectangle of tangents, with the circle of radius 5 through the corners, and beside it a second path in another rectangle in the same circle. To find the path from a given point, draw the tangent there, and through its two common points with the circle draw the perpendicular lines. These are the next tangents, and they touch the table at the next and the last bounce. The inner ellipse has the half axes 3.2 and 1.8. The circle is used again at the end of the inquiry. Close with x.geo.table.kick, part (b).
5. **How many points fix a conic?** 3 atoms.
   - *Answer:* Five, if no four of them lie on one line. And if a conic that is not a pair of lines has one smooth point, the lines through this point find all the others, one on each line, except that the tangent gives the point itself. So the points of such a conic correspond to the points of a projective line, over every field.
   - *Opening:* Forget the foci, and take only the equation of degree two. Drive nails into a board at $(\pm4,0)$ and $(0,\pm3)$. Through these four there are many ellipses. Add a nail at $(3,1)$, inside the table, and one of them is left. Now move only this nail, to $(1,2)$. Which ellipse goes through the five nails now? None does. There is exactly one curve of degree two, and it is a hyperbola.
   - *Afterwards the reader can* find the conic through five points
   - *Afterwards the reader can* find all rational points of a conic from one of them
   - *Afterwards the reader can* say why two conics without a common line have at most four common points
   - *Needs* [Why do distances, cones and equations give the same curves?](#conics): Conics as curves with an equation of degree two.
   - *Needs* [What is a point at infinity?](#projective): The projective plane and its lines.
   - *Needs* [What does equal dimension buy?](linear.md#dimension): Five linear equations for six coefficients have a solution other than zero.
   - *Leads to* [When is a sixth point on the conic through five?](#conics): How does one see that a sixth point is on the same conic?
   - *Leads to* [When does $z^2=ax^2+by^2$ have only the solution zero?](numbers.md#hasse): Over the rational numbers one point gives all others. Is there one? The curve $x^2+y^2=3$ has none.
   - *For the writer:* The wrong turn is a count. An ellipse has a centre, a direction and two half axes, which makes five numbers, so five points should fix an ellipse. It breaks twice. Five points may fix a hyperbola. And if four of them lie on a line, this line together with any line through the fifth point will do. Six coefficients up to a common factor is the right count, but one still has to prove that the five conditions are independent. The proof that teaches most is that of geo.projective.five-points, where two conics through the five points are combined into one with a sixth point on a line, and this one breaks into lines. The picture is the four nails with an ellipse, a pair of parallel lines and a hyperbola of the family $\frac{x^2}{16}+\frac{y^2}9+\lambda xy=1$, and beside it the table with the lines from $(-4,0)$. The best use of the count is geo.conics.false-parallel. A curve at a constant distance from an ellipse that is no circle looks like an ellipse, but eight of its points lie on no common conic. Problems are x.geo.projective.pencil, which the nails use, and x.geo.table.rational.
6. **When is a sixth point on the conic through five?** 3 atoms.
   - *Answer:* If no three of the six points lie on one line, exactly if the three pairs of opposite sides of the hexagon meet on one line. So a ruler without marks finds as many points of the conic as one likes. Points and lines may change places, and then the theorem speaks of six tangents.
   - *Opening:* Five points of an ellipse are on the paper, and the ellipse has been rubbed out. You have a ruler without marks, no compass and no numbers. Draw a sixth point of the ellipse. It takes a few lines, and you can go on as long as you like.
   - *Afterwards the reader can* construct a sixth point of a conic with a ruler
   - *Afterwards the reader can* exchange points and lines in a theorem, with its hypotheses
   - *Needs* [How many points fix a conic?](#conics): Five points, and at most two points on each line.
   - *Needs* [What is a point at infinity?](#projective): Any two different lines of the projective plane meet.
   - *Needs* [What if points and equations change places?](#projective): The lines of a plane are the points of the dual plane.
   - *Leads to* [If one triangle fits between two ellipses, do others fit?](#conics): The theorem for points and the one for lines together speak of triangles between two conics.
   - *Leads to* [Why is the addition associative?](#cubic-group): What is Pascal's theorem for curves of degree three?
   - *For the writer:* The wrong turn is to find the equation from the five points and to test the sixth. This works, but it explains nothing, since the answer contains only lines and the equation is thrown away at the end. The proof that teaches most is that of geo.table.pascal-converse. The product of three sides minus a multiple of the product of the three others has degree three. If it has four zeros on a line, the line is a factor, and a conic is left. In Pascal's theorem itself the conic is the factor and the line is left. Show the two side by side. The picture is the construction with the ruler in three steps, and the two hexagons with their lines. On the table take the hexagon $(4,0)$, $(0,3)$, $(0,-3)$, $(-4,0)$, $(3.2,\,-1.8)$, $(-3.2,\,1.8)$. Its opposite sides meet in $(8,-3)$, $(0,0)$ and $(-8,3)$, and these are on one line. Another order of the same six points usually gives another line, and one order is enough for the test. From the dual conic on speak only of real numbers.
7. **If one triangle fits between two ellipses, do others fit?** 3 atoms.
   - *Answer:* Yes, one at every point of the outer ellipse. If two triangles without a common corner have their corners on one conic that is no pair of lines, their six sides touch one conic. Between two ellipses this conic and the inner ellipse have five common tangents, and five tangents fix a conic.
   - *Opening:* Draw around the table, 8 long and 6 wide, a circle of radius 7 with the same centre. Begin at the top of the circle and draw a tangent of the table to the circle, from there the other tangent, and once more. You are back at the top. Now begin somewhere else, wherever you like. After three tangents you are back again. With a circle of radius 6 you are never back after three tangents, wherever you begin.
   - *Afterwards the reader can* choose the order of a hexagon so that Pascal's theorem says what one needs
   - *Afterwards the reader can* decide with one drawing whether triangles fit between two ellipses
   - *Needs* [When is a sixth point on the conic through five?](#conics): Pascal's theorem for points, its converse for lines.
   - *Needs* [How many points fix a conic?](#conics): Five points fix a conic, and in the dual plane five tangents do.
   - *Leads to* [When does a chain of tangents close?](#conics): Do four, five or a hundred steps behave in the same way?
   - *For the writer:* The wrong turn is to turn the triangle a little and to correct its corners. Each correction moves another side off the inner ellipse, and one never sees why the errors should cancel. The proof that teaches most is Step 4 of geo.table.two-triangles.proof. Pascal's theorem for the six points in one order says that $W$, the common point of $AC'$ and $BB'$, lies on the line $UV$. The converse for the six sides in another order needs that $AC'$, $BB'$ and $UV$ pass through one point. This is the same fact. The picture is two triangles between two ellipses, with the three points $U$, $V$, $W$ on their line. The case that the two triangles share a corner is settled first, since then they are equal. Of geo.conics.euler-triangle state only the result. Together with geo.shapes.radii.proof it says which coins fit into a ring of triangles, and this redeems the promise in the inquiry on triangles. That the radius 7 is the sum of the half axes is shown on the next page.
8. **When does a chain of tangents close?** 4 atoms.
   - *Answer:* Let one ellipse lie inside another. Whether the chain of tangents closes after $n$ steps depends on the two ellipses and not on the first point. One can measure the outer curve so that each step has the same length. In this measure the step is a rotation, and if one point returns after $n$ steps, all do.
   - *Opening:* Draw circles with the same centre around the table, 8 long and 6 wide. In the circle of radius 7 every chain of tangents is home after three steps, and in the circle of radius 5 after four, wherever you begin. In a circle of radius about 4.1946 it is six steps, again from every point. The proof for triangles does not help here. Is there one reason for all numbers of steps?
   - *Afterwards the reader can* decide with one chain of $n$ tangents whether all chains close after $n$ steps
   - *Afterwards the reader can* find the circles with the same centre around an ellipse in which three, four or six steps close
   - *Afterwards the reader can* follow an argument that changes the measure and not the picture
   - *Needs* [If one triangle fits between two ellipses, do others fit?](#conics): The case of three steps.
   - *Needs* [Why is the way always 20?](#conics): The circle on which perpendicular tangents meet, and paths of equal length.
   - *Needs* [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first): The derivative of a composed map and of an inverse map.
   - *Needs* [Why are area and slope inverse to each other?](analysis.md#riemann-integral): The derivative of an integral with respect to its upper end, and that a function with the slope 0 is constant.
   - *Helped by* [Has a map of the circle one angle, although each point moves by a different amount?](dynamics.md#circle): The step has a rotation number, and here the measure that makes it a rotation is an explicit integral.
   - *Leads to* [What do doubly periodic functions have to do with it?](#cubic-group): In general the measure is an elliptic integral, and the step is an addition on a curve of degree three. Neither page proves this.
   - *For the writer:* The wrong turn is the idea that worked for the rings of beads, to move the figure until both curves are circles with one centre. An inversion bends the tangents. An affine map makes one of the two ellipses a circle, but both only if one is a shifted and scaled copy of the other, and then the centres need not agree. The step that breaks is that it is enough to change the picture. One leaves the picture and changes the measure on it. The proof that teaches most is Step 3 and Step 4 of geo.conics.tangent-map.proof. A chord turns about its point of contact, its ends move in the ratio of their distances from this point, and on a tangent the quadratic function has a double zero, so that its root has the same ratio. Begin with this picture, and fold the parts of the first two steps that say that everything can be differentiated. Keep the point of contact and the two formulas for $\alpha'$ and $\beta'$. The picture is the table in the circles of radius 5 and 7 with two polygons each, and an outer circle with marks at equal steps of the new measure. With the same foci the closed paths are paths of a ball, and all that touch the same inner ellipse and close after the same number of steps have the same length. The 20 of the table was the first case. Close with x.geo.table.six-steps.

## Curves and surfaces

Curvature, seen from outside and from inside.

<a id="curves"></a>

### What does bending say about a curve?

Almost everything. The record of the steering wheel gives back the whole road, up to the place where it starts and the first direction. The road is closed only if the directions add up to zero, and this one condition forces four vertices on every convex road that is not a circle. On a closed plane road without crossings all bends together make exactly one full turn, so the outer lane is longer by the same amount for every shape, as long as no bend is too sharp for the lanes. In space one full turn is only the least amount, and a knot needs at least two.

*What belongs here.* A reading belongs if the bending of a curve in the plane or in space decides something about the whole curve. That a circle encloses the largest area belongs to the inquiries on Fourier series and on isoperimetric problems. Curves on surfaces, and surfaces themselves, have their own inquiries, and so do curves with an equation.

1. **Does the steering wheel know the road?** 3 atoms.
   - *Answer:* Yes, up to the place where the road starts and the first direction. Add up the record to get the direction, and add up the directions to get the road. So if the record repeats, the road repeats up to one motion of the plane. This motion is a turn about a point or a shift. If the record is not constant, it decides whether the road comes home. In space one needs a second record.
   - *Opening:* Three drivers sway with their steering wheels in the same rhythm, at a constant speed. The first steers as much to the left as to the right. The second holds the wheel a little to the left of that all the time, and the third still more, so that this one never steers to the right at all. Only the second driver comes home. The other two run away for ever.
   - *Afterwards the reader can* draw a road from the record of its curvature
   - *Afterwards the reader can* decide whether a road with a repeating record is closed
   - *Afterwards the reader can* use the uniqueness of the road to find the motion that repeats it
   - *Needs* [Why are area and slope inverse to each other?](analysis.md#riemann-integral): A function is known from its derivative and one value.
   - *Needs* [Which groups can a figure in the plane have?](#plane-motions): A motion of the plane that keeps left and right is a turn about a point or a shift.
   - *Leads to* [How much longer is the outer lane?](#curves): What do all closed roads have in common?
   - *Leads to* [When does a law of change fix the future?](analysis.md#contraction): In space adding up is no longer enough, since turns about different axes do not commute. One needs a law of change for the whole frame.
   - *For the writer:* The wrong turn is that a record that repeats gives a road that repeats. It gives the same piece again, but laid on where the last one ended. The second try is worse, that the turn in each period must then be a full one. This is the case of the third driver, where the motion is a shift. The records are $\cos s$, $\cos s+\frac13$ and $\cos s+1$, and the second road is closed after three periods. The proof that teaches most is Step 1 of geo.roads.periodic.proof. Two roads with the same record, start and direction are one road, so a repetition of the record is a motion. In geo.curves.curvature.proof the angle can be had without lifting a path. Put $\kappa=\det(\gamma',\gamma'')$ and let $\theta$ be an antiderivative that begins with the first direction. Then $\gamma'$ and $(\cos\theta,\sin\theta)$ satisfy the same equation. The picture is the three roads, each with one period in red. The page takes the curvature itself as the record of the steering wheel. For a car this is nearly true for small angles, and one sentence says so. To come home means to be at the same place with the same direction. Of geo.curves.frenet show only the statement and one pair, a circle of radius 2 and the screw line $(\cos t,\sin t,t)$. Both have the curvature $\frac12$, and only the second leaves the plane. The two records determine a road in space only if the curvature is never 0. Close with x.geo.roads.five-rounds.
2. **How much longer is the outer lane?** 3 atoms.
   - *Answer:* On a closed road without crossings by $2\pi$ times the distance of the lanes, for every shape and every length, as long as no bend is too sharp for the lanes. For on such a road the direction makes exactly one full turn. If crossings are allowed, any whole number of turns can occur, and two closed roads can be deformed into each other without a kink exactly if they have the same number.
   - *Opening:* The lanes of a running track are 1.22 m apart. So one round in the next lane outside is 7.67 m longer. Now take a road with two lanes, also 1.22 m apart, that winds once around a whole country, with many bends to both sides. How much longer is the outer lane? Again 7.67 m. And on a road in the shape of a figure eight? There both lanes are equally long.
   - *Afterwards the reader can* count the turns of a closed road
   - *Afterwards the reader can* compute the lengths of its lanes
   - *Afterwards the reader can* say where a proof uses that the road does not cross itself
   - *Needs* [Does the steering wheel know the road?](#curves): The curvature is the derivative of the angle of the direction.
   - *Needs* [How does one measure the angle along a path?](topology.md#loops-first): A continuous angle along a path, and on a square.
   - *Leads to* [Can the radius of an oval rise only once and fall only once?](#curves): One full turn is not enough for a road to close.
   - *Leads to* [How far inside can a lane be?](#curves): How far inside can a lane be?
   - *Leads to* [How much must a rope bend to form a knot?](#curves): What is left of this in space?
   - *For the writer:* The wrong turn is that more bends give more difference. Each bend to the right takes back what a bend to the left gave, so only the sum counts, and it is a multiple of a full turn since the direction comes back. That the multiple is 1 looks obvious, but the figure eight has 0 and the limaçon 2. So the proof must use that there are no crossings, and the tangents alone do not see crossings. The proof that teaches most is that of geo.curves.rotation-index. For two different points of the road there is a direction from one to the other, because there is no crossing. One walks along the edges of the triangle of all pairs and begins at a lowest point. The picture is this triangle, with its diagonal deformed into the other two sides, and beside it the chords on the road. Of top.intersections.whitney-graustein show the case with at least one turn, and fold the other. For the outer lane the only bends that can be too sharp are those to the outside. The inside lane has the condition for the bends to the inside. The curvature of a real running track jumps where a straight piece meets a bend. The lengths of the pieces can be added, and the angle is still continuous. The angle on the triangle is found as in Step 1 of the proof, along the segments from one corner. Of the limaçon show the curve, its turns and its crossing, without the part on the formula, which uses the atom that is left out.
3. **Can the radius of an oval rise only once and fall only once?** 3 atoms.
   - *Answer:* No. On a circle it does neither, and along every other closed convex road the radius of curvature rises at least twice and falls at least twice. The road closes only if the radii are blind to one pair of waves. So the slope of the radius lacks all slow waves, and such a function must change its sign often.
   - *Opening:* Build an oval from its radii. Where the road leads east the radius of the bend is 3, from there it falls steadily to 1 where the road leads west, and then it rises steadily again. Such a road never closes. The rule may be changed as one likes. As long as the radius falls once and rises once, the car does not come home after a full turn.
   - *Afterwards the reader can* build an oval from its radii
   - *Afterwards the reader can* prove that a given rule for the radii cannot close
   - *Afterwards the reader can* find the vertices of a curve
   - *Needs* [How much longer is the outer lane?](#curves): A closed road without crossings makes one full turn.
   - *Needs* [Can a function hide from all waves?](analysis.md#fourier-series): A function that lacks the slow waves changes its sign often.
   - *Leads to* [Must a roller be round?](#curves): What if the radii in opposite directions always have the same sum?
   - *For the writer:* The wrong turn is to close the road by a small correction. For the radii $2+\cos\theta$ the end is $\pi$ away from the start after a full turn, on a road of length $4\pi$. Every correction that keeps one rise and one fall fails. The reason is a weight. Take a combination of $1$, $\cos\theta$ and $\sin\theta$ that changes its sign where the slope of the radius does. Then all products have the same sign, and their sum should be 0. A second trap is that every closed road should have four vertices. The limaçon has two, and it turns twice. The proof that teaches most is Step 1 of geo.roads.oval.proof, where closing becomes the lack of a wave. Compare it with geo.curves.four-vertex.proof. The line there through two vertices follows the same idea with another weight, a function of degree one of the place, against the slope of the curvature. The picture is the radius over the circle of directions, with the line that cuts the circle where the slope changes its sign. With $2+\cos2\theta$ the road closes, and there are four such places. An egg has one bluntest and one sharpest place, and this is no contradiction, because it has two more places where the radius is largest or smallest only among its neighbours. Convex means on this page that the curvature is positive everywhere. Let the reader first settle the opening alone. The bends for the directions $\theta$ and $\pi-\theta$ form pairs, and the eastern one always has the larger radius. Then move the two extreme places, so that they are no longer opposite, and the pairs do not help any more. For two changes of sign the weight can be written down, as $\sin\frac{\theta-a}2\sin\frac{\theta-b}2$. A vertex of a smooth oval is no corner, and the word is explained at once. That the theorem holds for closed roads without crossings that also bend outwards is Kneser's theorem of 1912. It is not proved here, and the page needs a source for it.
4. **Must a roller be round?** *(tangent)* 3 atoms.
   - *Answer:* No. It must only have the same width in all directions, and there are many such shapes. For smooth ones this says that radii in opposite directions have a constant sum. Then the road is its own lane at the distance of the width, run through backwards. So all smooth shapes of the same width have the same length, and by another proof the others too.
   - *Opening:* Draw a triangle with three sides of length 1, and around each corner the arc of radius 1 through the other two corners. A board on three such rollers moves without rising or falling. The border of the shape has the length $\pi$, just like a circle of the same width. But its area is only 0.705, and that of the circle is 0.785.
   - *Afterwards the reader can* make smooth rollers from odd waves
   - *Afterwards the reader can* find the length of a shape from its widths
   - *Afterwards the reader can* say what a test with a calliper shows and what it does not show
   - *Needs* [Can the radius of an oval rise only once and fall only once?](#curves): An oval from its radii, and when it closes.
   - *Needs* [Can a function hide from all waves?](analysis.md#fourier-series): A function that lacks the slow waves changes its sign often.
   - *Helped by* [Why does a circle enclose the largest area?](analysis.md#fourier-series): All shapes of the same width have the same length, so among them the circle has the largest area.
   - *Leads to* [What do needles know about length?](#isoperimetric): Why does counting lines give a length? This is behind Barbier's theorem for shapes with corners.
   - *For the writer:* The wrong turn is that a shape with the same width in every direction must be round. Take the radii $2+\cos3\theta$. In opposite directions the wave cancels, and the width is 4 in every direction. It breaks because the width depends only on the sums of opposite radii, since $w''+w=\varrho(\theta)+\varrho(\theta+\pi)$, and in these sums an odd wave cancels. A second trap is the axle. The board runs level, but the middle of the roller goes up and down. The proof that teaches most is Step 1 of geo.roads.own-lane.proof, where the width and its slope are the two coordinates of one vector. The length can then be seen without an integral. If the road is its own lane at the distance $w$, run through backwards, then the formula for lanes, with its sign, gives $L-2\pi w=-L$. The triangle of arcs has corners, so it is a case of geo.curves.barbier and not of the smooth theorem. The page states geo.curves.barbier and does not prove it. The picture is this triangle in a square in four positions, and the board on its rollers. Close with x.geo.roads.rollers.
5. **How far inside can a lane be?** *(tangent)* 5 atoms.
   - *Answer:* On a road that always bends to the inside, until its distance is the smallest radius of curvature. There its velocity becomes 0. The points where this happens on the lanes are the centres of the circles of curvature. The centres run in the direction of the normal, and as far as the radius changes. So as long as the radius grows, the road is drawn by the end of a string that is unwound from the way of its centres. Where the radius falls, the string is wound up again.
   - *Opening:* A track is an ellipse, 400 m long and 200 m wide. Mark lanes farther and farther inside. The lane at the distance 40 m is a smooth oval. The lane at the distance 100 m has four sharp points, and between some of them it leads backwards. Mark the sharp points of all lanes. They form a star with four tips, and the ellipse itself is drawn by the end of a string that is unwound from this star.
   - *Afterwards the reader can* find the centres of curvature of a curve
   - *Afterwards the reader can* say on which lanes the velocity becomes 0, and where
   - *Afterwards the reader can* explain why a road that bends more and more to one side never returns
   - *Needs* [How much longer is the outer lane?](#curves): The velocity on a lane.
   - *Helped by* [How is a linear law of change solved?](linear.md#exponential): On the cycloid the law of motion is linear in the arc length, and this is why the time does not depend on the swing.
   - *Leads to* [How much must a rope bend to form a knot?](#curves): Here a bend to the left could be told from a bend to the right. What can one still count in space?
   - *For the writer:* The wrong turn is that neighbouring circles of curvature, which are so close to each other, should cut each other near the road. Where the bend tightens all the time, no two of them meet. So the road touches infinitely many circles that lie one inside the other, and crosses each. The proof that teaches most is that of geo.curves.nested. The centres are nearer to each other than the difference of the radii, only because the normal turns. The picture has the lanes of the ellipse with half axes 2 and 1 at the distances $\frac14$, $\frac12$, 1 and 2. On the first the velocity is never 0, the second stops at two tips of the star without a cusp, and the last two have four cusps each, which lie on the star. Beside it are the circles of a spiral without the spiral, which one sees all the same. A lane at a narrow place can meet itself before its velocity becomes 0, and one sentence says so. The second half of the page belongs to Huygens. A pendulum that swings out to $90^\circ$ on each side needs 18 percent more time than one with small swings. Which cheeks for the thread give all swings the same time? The way of the bob must be a cycloid, and so the cheeks are two halves of the same cycloid. That the thread itself changes nothing in the law of motion, because it pulls at a right angle to the way, is physics, and one sentence says so. The page does not claim that no other curve has equal times.
6. **How much must a rope bend to form a knot?** 3 atoms.
   - *Answer:* Every closed road in space bends by at least one full turn in all, and a knotted one by at least two. For the bending counts summits. The sum of the outer angles of a closed polygon is $2\pi$ times the mean number of its summits, over all ways to hold it. A summit is a corner that is higher than both neighbours. If a polygon without crossings can be held such that it has only one summit, it can be straightened height by height.
   - *Opening:* Walk around a square. At its four corners you turn by $360^\circ$ in all. Now lift one corner, so that the four sides no longer lie in a plane. The angles then add up to more. Perhaps a cleverer road in space needs less than $360^\circ$? None does. And if the closed road is knotted, it needs at least $720^\circ$.
   - *Afterwards the reader can* find the total bending of a polygon in space, and count its summits in a direction
   - *Afterwards the reader can* replace a sum over corners by a mean over directions
   - *Afterwards the reader can* straighten a closed polygon without crossings that has only one summit in some direction
   - *Needs* [How much longer is the outer lane?](#curves): The total turn of a plane curve.
   - *Helped by* [What do needles know about length?](#isoperimetric): There a length is half the integral of the number of common points over all lines, by the same exchange.
   - *Leads to* [What does colouring a diagram prove?](topology.md#knots): The trefoil is a knot that cannot be undone. Without this the bound would say nothing about any knot.
   - *For the writer:* The wrong turn is to repeat the count of turns in the plane. In space the direction is a point of a sphere, and bends to the left and to the right have no meaning. What remains is the sum of the sizes. The page says this first, since the plus sign has the sum $360^\circ$ with signs and $1080^\circ$ without. The second try is a shadow in a plane. One shadow can bend less or more than the road, and no single one is right. Go one dimension further down, to the shadow on a line. There each corner turns by $0^\circ$ or by $180^\circ$, and the share of the directions with $180^\circ$ is the outer angle divided by $\pi$. So all becomes a count, and the count is the number of summits. The proof that teaches most is Step 1 of geo.roads.summits.proof, one corner and its two lunes. In geo.roads.knot.proof each height has two points of the road. One shifts, turns and stretches each level until all pairs lie in one plane. The picture is a corner with its two lunes, and a tangled polygon with one summit, cut by three levels. The page is on polygons. For smooth roads geo.curves.fenchel gives the first bound, and that smooth knots need $4\pi$ too is stated without a proof. The theorems are due to Fenchel, Fáry and Milnor. The page must say before the theorem what it means to undo a knot, namely to move the whole space, and that to pull a knot tight until it vanishes is not allowed. To use colours of diagrams for this notion one needs Reidemeister's theorem, and also that deformations of space and moves of polygons give the same knots. Neither is proved here. The page should show a real knot. The closed polygon $(3,2,2)$, $(3,3,0)$, $(-1,-2,-1)$, $(1,1,3)$, $(3,2,-3)$, $(-3,-3,-2)$ has the sum $723.7^\circ$, and a computed diagram of it has the determinant 3, so it is knotted. That the area of a lune is proportional to its angle is assumed, or replaced by the share of a circle in the plane of the two directions. Close with x.geo.roads.four-sides, where the bound in (b) is not enough for (c). The road in the opening has the corners $(0,0,0)$, $(1,0,0)$, $(1,1,0)$, $(0,1,1)$.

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
   - *Needs, traced:* [What can be lifted?](topology.md#coverings) · [What does a loop do to the points above it?](topology.md#coverings) · [What does carrying a direction round a loop do to it?](#riemannian) · [What do neighbouring geodesics do?](#riemannian) · [When can every two points be joined?](#riemannian)
5. **What can be heard of a shape?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What is a weak derivative worth?](analysis.md#distributions) · [When does a weak solution exist?](analysis.md#distributions) · [Can a function hide from all waves?](analysis.md#fourier-series) · [How is a function recovered from its transform?](analysis.md#fourier-transform)

<a id="hyperbolic"></a>

### What if there is more than one parallel?

1. **What does the hyperbolic plane look like from inside?** 4 atoms.
   - *Needs, traced:* [How does a number know that four points lie on a circle?](#circles)
2. **What do angles determine?** 4 atoms.
   - *Needs, traced:* [How does a bent map move volume?](analysis.md#averages) · [What does the hyperbolic plane look like from inside?](#hyperbolic) · [What are its motions?](#hyperbolic)
3. **What are its motions?** 4 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [What does the hyperbolic plane look like from inside?](#hyperbolic)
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
   - *Leads to* [Which points of a convex set do the walls find?](#helly): What walls say about the points of a convex set, and which of them are corners.
   - *Leads to* [What certifies that there is none?](linear.md#inequalities): If finitely many linear inequalities over $\mathbb{R}$ have no common solution, one can add multiples of them, with factors that are not negative, and get $0\le-1$. The factors come from a wall between a closed convex cone and a point outside it.
   - *For the writer:* Picture: a half-plane and a branch of a hyperbola with the only line that fits between them; and the triangle of three points with a segment entering it, for the proof of the division. Tools from elsewhere: Zorn's lemma, which may be replaced by adding one point after another if the space is countable; compactness of the sphere; least upper bounds. State each of them in the text before it is used, with "if any finitely many of the closed sets meet, all of them meet". Three of the refuted claims remove one assumption each: put each beside the step where the assumption is used. The fourth, on the hull of a closed set, belongs to the step in which the hull of finitely many points is closed. A second surprise after the opening: on the rational line paint red every negative number and every number whose square is less than 2, and the rest blue. No red number lies between two blue ones, and no blue one between two red ones, and there is no border. This division is a cut in the sense of Dedekind. Say so. The proof that takes a wall for finitely many steps and then for all is a compactness argument; name it. The separation of a point from a closed convex set (geo.convex.separation) is taken up in `helly`. Prove it here in a few lines by the nearest point, since otherwise the case of one point looks circular. Say that "wall" means a hyperplane that separates, and that both sets may lie in the wall. Problem: x.geo.between.half-spaces.

<a id="helly"></a>

### When must many convex sets share a point?

In a space of dimension $n$, for at least $n+1$ sets, it is enough that any $n+1$ of them do, if there are finitely many or if they are compact. Behind it stand averages, sums with weights that are not negative. Among more than $n+1$ points there is a relation, and one can slide along it until a point drops out. So a cloud can be covered by a coin if any three of its points can, at most three points hold the smallest coin, and at most three walls prove that a coin is too small. The same count gives every cloud a middle.

*What belongs here.* A reading belongs if finitely many points of a convex set, or finitely many convex sets, decide a question about all. That an average is a sum with weights, and that a wall fits between two sets, is taken from the inquiry on positive weights. Systems of linear inequalities belong to the inquiry on inequalities, and faces and edges to polytopes.

1. **What do few points decide?** 4 atoms.
   - *Answer:* If any three of at least three, but finitely many, convex sets in the plane have a common point, all have one. In a space of dimension $n$ one has to test $n+1$ at a time, if there are at least so many. In the same way every average of points in the plane is an average of at most three of them. Both follow from one relation between $n+2$ points.
   - *Opening:* A thousand crumbs lie on a table, and you have a coin. You find that any two crumbs can be covered with it. This says little about three. Now you find that any three can be covered. Then the coin covers all thousand at once, and with a million it would be the same. A place for the centre must be near to each crumb, so this is a question about a common point of a thousand discs.
   - *Afterwards the reader can* write a point as an average of fewer points by sliding along a relation
   - *Afterwards the reader can* divide four points of the plane into two groups whose hulls meet (Radon's theorem)
   - *Afterwards the reader can* turn a question for one thing that suits many into a question for a common point of convex sets
   - *Needs* [What lies between two points, and between many?](#positive-weights): Averages with weights, and hulls.
   - *Needs* [What does equal dimension buy?](linear.md#dimension): A linear map to a space of smaller dimension sends some vector other than zero to zero.
   - *Helped by* [If any finitely many wishes can be granted, can all?](topology.md#compact): If any finitely many of some closed sets in a compact space have a common point, all have one. For convex sets the finite number becomes $n+1$.
   - *Leads to* [Where does the smallest coin lie, and how large is it?](#helly): How small may the coin be?
   - *Leads to* [Has a cloud a middle?](#helly): The convex sets may also be hulls of parts of one cloud.
   - *For the writer:* The wrong turn is to take for four sets a point in each three of them and to hope for the middle of the four points. Let the sets be the hulls of three of the points $(0,0)$, $(4,0)$, $(0,4)$, $(1,1)$. The middle $(\frac54,\frac54)$ is not in the hull of $(0,0)$, $(0,4)$, $(1,1)$. It breaks because $(4,0)$ has a weight in it. So one looks for a point that can be written without $(4,0)$, and also without each of the others. Two groups without a common member do this, and $(1,1)=\frac12(0,0)+\frac14(4,0)+\frac14(0,4)$ is such a point. The proof that teaches most is Step 1 of geo.convex.helly.proof-by-radon. The picture is a square with its middle and four equal weights. The relation is $(1,-1,1,-1)$. Sliding one way ends on one diagonal and sliding the other way on the other. This is geo.helly.two-ways and Radon's theorem in one drawing. A reader of the inquiry on positive weights may have met Radon's relation in a problem there, so be quick with it. Say that infinitely many closed half-lines $[k,\infty)$ refute the theorem without compactness. Give the theorems of Radon and Helly their names here, since later pages use them. Say in the first paragraph what a hull is, the set of all averages. Close with x.geo.convex.transversal, a line through many segments.
2. **Where does the smallest coin lie, and how large is it?** 3 atoms.
   - *Answer:* Around every compact set that is not empty there is exactly one smallest ball. A ball that contains the set is the smallest exactly if its centre is an average of points of the set on its boundary. So at most $n+1$ points hold it. If no two points are farther apart than $d$, its radius is at most $d\sqrt{\frac n{2n+2}}$.
   - *Opening:* No two crumbs on the table are more than 10 cm apart. A disc of the radius 5 does not always cover them all. A disc of the radius 5.78 does, whatever the cloud looks like, if you lay it well. And in a space with a million dimensions a ball of the radius 7.08 is still enough.
   - *Afterwards the reader can* find the smallest disc for a few points and prove by weights that it is the smallest
   - *Afterwards the reader can* bound the size of a cloud from the distances of its points
   - *Afterwards the reader can* decide when the circle through three points is the smallest one around them
   - *Needs* [What do few points decide?](#helly): A coin that covers any three points covers all.
   - *Needs* [When does a wall fit between two sets?](#positive-weights): A wall between a point and a convex set.
   - *Needs* [What does positivity add?](linear.md#nearest): Inner products, and the square of the length of a sum.
   - *Leads to* [How can one show that there is no common point?](#helly): The coin is a little too small. How does one prove it to somebody who does not want to calculate the smallest coin?
   - *Leads to* [What does a variance promise?](probability.md#averages-settle): The identity of this page, with the mean of the squares of the distances from $c$ in place of $R^2$, says that the mean is the place with the smallest mean of the squares of the distances.
   - *For the writer:* The wrong turn is that three crumbs hold the coin, so that one takes the circle through them. For $(-5,0)$, $(5,0)$, $(0,1)$ this circle has the radius 13, and a disc of the radius 5 covers all three. It breaks because the three points lie on one side of its centre. Being on the boundary is not enough, they must lie around the centre. The proof that teaches most is one line, $\sum t_i|x-s_i|^2=|x-c|^2+R^2$, in Step 2 of geo.helly.smallest-ball.proof. Show it first in the general form $\sum t_i|x-s_i|^2=|x-c|^2+\sum t_i|c-s_i|^2$, which holds for every average $c=\sum t_is_i$. It proves that the ball is the smallest and the only one, and with $x=s_j$ it gives Jung's bound. A reader who takes a finite set does not need geo.helly.compact-hull. For Jung's bound do the plane first, where $\frac{10}{\sqrt3}<5.78$. The bound for all dimensions is smaller than $\frac{10}{\sqrt2}<7.08$. The picture is the flat triangle with its large circle and its small disc, and beside it a triangle with three acute angles where the two agree. Then set the smallest coin against the mean. If 999 crumbs lie in one place and one lies 2 cm away, the coin has its centre 1 cm from the heap, and the mean is 0.002 cm from it. Close with x.geo.helly.triangle-coin.
3. **How can one show that there is no common point?** 2 atoms.
   - *Answer:* With a few walls. If finitely many compact convex sets in a space of dimension $n$ have no common point, one can choose at most $n+1$ of them, and for each an affine function that is not negative on its set, such that the functions have the sum $-1$ everywhere. Whoever gets the functions tests each on its own set and adds them, and needs no picture.
   - *Opening:* Three discs of the radius 1 have their centres at $a=(0,0)$, $b=(1.8,\,0)$ and $c=(0.9,\,1.5)$. Any two of them overlap. In a small drawing all three seem to meet in one point. They do not, and one short calculation proves it. For every point $x$ the number $0.34\,|x-a|^2+0.34\,|x-b|^2+0.32\,|x-c|^2$ is at least $1.0404$. Why does this settle it?
   - *Afterwards the reader can* check a proof that several sets have no common point, set by set and then by adding
   - *Afterwards the reader can* build such a proof for discs of the same radius from the smallest circle around their centres
   - *Afterwards the reader can* find a line with the smallest greatest error for a few measured points
   - *Needs* [What do few points decide?](#helly): Sliding along a relation until a weight is zero, and Helly's theorem.
   - *Needs* [Where does the smallest coin lie, and how large is it?](#helly): The smallest circle around three points, and the weights of its centre.
   - *Needs* [When does a wall fit between two sets?](#positive-weights): A wall between two convex sets.
   - *Leads to* [What certifies that there is none?](linear.md#inequalities): If the sets are finitely many half-spaces, the functions are given up to factors that are not negative, and such a sum exists without compactness.
   - *For the writer:* The wrong turn is to put a wall between two of the discs, which cannot be done, since any two overlap. Then one puts a wall between the third disc and the common part of the first two. This wall exists, but it speaks of the common part, and nobody sees what it says about each of the two. Three walls must work together. The proof that teaches most is Step 2 of geo.helly.many-walls.proof. For two sets one looked at the differences $y_1-y_2$, and for three sets one looks at the pairs $(y_1-y_3,\,y_2-y_3)$. Draw this for three intervals on a line, where the pairs fill a convex region of the plane that misses the origin, and then do $k$ sets. The wrong turn can be repaired by hand in the example, and the page may do so. The two circles of the discs around $a$ and $b$ have tangents at the tip of their common part, and the functions $1-0.9x-ty$, $1+0.9(x-1.8)-ty$ and $2t(y-\frac12)$ with $t=\sqrt{0.19}$ have the sum $0.38-t<0$. Of geo.convex.caratheodory show part (b), and say in a sentence why the affine functions on $\mathbb R^n$ have the dimension $n+1$. For infinitely many sets use Helly's theorem first. The remark at the end proves Helly's theorem again for compact sets, and the page should say what is new, a proof that can be handed on. The picture is the three discs, a half-plane around each, and a small empty triangle between the three half-planes. For closed sets that are not bounded such functions need not exist. The two sets of geo.between.false-gap, which come as close to each other as one likes, have none. Close with x.geo.helly.best-line, where three measured points out of many decide which line is best. Its sets are strips that are not bounded, so the theorem of the page does not give the walls, but the remark at the end of the solution shows them.
4. **Which points of a convex set do the walls find?** 5 atoms.
   - *Answer:* The corners, the points that are not in the middle between two others of the set. A compact convex set in a space of finite dimension is the hull of its corners. A wall that touches the set and does not contain it touches it in a flatter part, a wall inside this part touches a still flatter one, and at the end one stands at a corner. So a continuous convex function on the set is largest at a corner.
   - *Opening:* The question of the last page was what walls say about many sets. Now take one set. Lay two equal coins side by side and stretch a rubber band around them. Which points of this shape must you keep, so that averages of them give all the others? The two outer half circles with their four ends, and nothing else. Now look for a line that touches the shape only in one of these four ends.
   - *Afterwards the reader can* find the corners of a given convex set
   - *Afterwards the reader can* find a corner by a wall and then a wall inside the wall
   - *Afterwards the reader can* find the greatest value of a convex function by testing corners
   - *Needs* [Where does the smallest coin lie, and how large is it?](#helly): The hull of a compact set is compact, and at most $n+1$ points are needed for an average.
   - *Needs* [When does a wall fit between two sets?](#positive-weights): A wall between a point and a convex set.
   - *Leads to* [What is a face?](#polytopes): What if a set has only finitely many corners?
   - *Leads to* [When does a chain settle?](linear.md#positive-matrices): The matrices of numbers that are not negative, with the sum 1 in every row and column, form a compact convex set. Its corners are the permutations.
   - *Leads to* [What do convex compact sets look like?](analysis.md#banach): In spaces of infinite dimension averages of corners need not be enough, and one may need limits of them.
   - *For the writer:* The wrong turn is that a corner is a point that some wall touches alone. For the hull of the unit discs around $(-1,0)$ and $(1,0)$ the point $(1,1)$ is a corner, and the only wall there contains the whole segment from $(-1,1)$ to $(1,1)$. But inside this segment the point is an end. So the repair is a wall inside the wall, and this is the induction of the proof. The proof that teaches most is Step 1 of geo.convex.extreme.proof. Say first in a few lines what the nearest point of a closed convex set does, since the last page uses it too. Of geo.convex.separation part (a) is known then, and only the limit in part (b) is new. The picture is the band with the line of height 1, and beside it a cube that is touched in a face, an edge and a corner. A closed half-plane is not bounded and an open disc is not closed, and neither has a corner. In space the corners need not form a closed set. In the induction work in the smallest flat that contains $C$. Otherwise a wall may contain a flat disc in space entirely, and nothing is gained. Close with geo.helly.farthest. A point of the set that is farthest from some place is a corner with a wall of its own. So the point $(1,1)$ of the band is farthest from no place at all, which the reader can also see by trying.
5. **Has a cloud a middle?** 1 atoms.
   - *Answer:* On a line the median has at least half of the points on each side, itself included. In the plane half is too much to ask, but there is always a place such that every closed half-plane that contains it contains at least a third of the points. In a space of dimension $d$ the number is $\frac1{d+1}$, and no larger number works for all clouds.
   - *Opening:* Three friends live at the corners of a triangle and vote on a place to meet. Everybody votes for the nearer of two places. Whatever place is proposed, somebody finds another that gets at least two of the three votes against it. So the voting never ends. How badly can even the best place lose, if there are a thousand friends?
   - *Afterwards the reader can* test whether a place is a middle, and find one for a few points
   - *Afterwards the reader can* use Helly's theorem by choosing large sets and counting what they miss
   - *Afterwards the reader can* say what changes with the dimension
   - *Needs* [What do few points decide?](#helly): Helly's theorem.
   - *Leads to* [Can a cloud be divided into groups around one point?](#helly): Can one see the middle directly, as a point that lies in the hulls of many separate groups at once?
   - *Leads to* [Can votes be added up fairly?](combinatorics.md#together-c): On a line, and for an odd number of voters, the median wins against every other place. How should votes be added up if there is no such place?
   - *Leads to* [What do combinatorial coverings of a sphere prove?](topology.md#degree): One line can halve two areas at once. This is another question, and for $d$ bodies in dimension $d$ the proof there uses topology.
   - *For the writer:* The wrong turn is to take the median of the first coordinates and the median of the second ones. Put 50 crumbs at $(-1,2)$, 50 at $(2,-1)$ and one at $(0,0)$. Both medians are 0, and the half-plane $x+y\le0$ contains only one of the 101 crumbs. It breaks because only two directions were asked. All directions have to be asked at once, and this is a question about a common point of many convex sets. The proof that teaches most is Step 1 of geo.helly.middle.proof. One does not look at the half-planes but at the hulls of all large groups, and counts what each three of them miss. The picture is nine crumbs, the half-planes that contain fewer than three of them, and the convex region that is left. The sentence that the voting goes on for ever is proved in x.geo.helly.vote (a), by the foot of a perpendicular. Close with part (b) of this problem. There is a place against which no other gets more than two thirds of the votes.
6. **Can a cloud be divided into groups around one point?** *(tangent)* 2 atoms.
   - *Answer:* Yes. Any $(r-1)(d+1)+1$ points of a space of dimension $d$ can be divided into $r$ groups whose hulls have a common point. For $r=2$ this is Radon's theorem. The proof gives each point $r$ places in a larger space, one for each group, and lets a nearest choice decide.
   - *Opening:* Put seven crumbs on the table, wherever you like. They can always be divided into three groups whose hulls have a common point, such as a triangle and two segments that cross inside it. With six crumbs this can fail.
   - *Afterwards the reader can* exchange one corner after the other until a coloured triangle contains a given point
   - *Afterwards the reader can* divide seven points of the plane into three groups in an example
   - *Afterwards the reader can* find a middle of a cloud from such a division
   - *Needs* [What do few points decide?](#helly): Radon's theorem, the case of two groups.
   - *Needs* [Has a cloud a middle?](#helly): The middle of a cloud.
   - *Needs* [Which points of a convex set do the walls find?](#helly): The nearest point of a closed convex set, and the wall through it.
   - *Leads to* [What do combinatorial coverings of a sphere prove?](topology.md#degree): Radon's theorem holds for every continuous map of a simplex with $d+2$ corners to a space of dimension $d$, not only for affine ones. Two disjoint faces have images that meet.
   - *For the writer:* The wrong turn is to repeat Radon's theorem. Four crumbs give two groups and a point. Take four such fours and apply the theorem to their four points. This does give a point in four hulls, but it uses 16 crumbs, and 10 are enough. Nothing is wrong, only wasteful, since each step forgets everything but one point. The proof that teaches most is that of geo.discrete.colourful-caratheodory. Three triangles, red, green and blue, contain the origin. Choose one corner of each colour so that the hull comes as near to the origin as possible. If it misses the origin, two of the corners already give the nearest point, and the third can be exchanged for one of its own colour on the other side. Show this first in the plane. Then do the step to geo.discrete.tverberg for $r=3$, with three vectors of the plane that have the sum zero and do not lie on one line. The page may end after the colours if it becomes long. The picture is the three coloured triangles with a bad choice and one exchange, and beside it seven crumbs with their point. Close with x.geo.discrete.centre-point, a second proof that every cloud has a middle.

<a id="lattice-points"></a>

### When must a convex body contain a lattice point?

1. **What does volume force?** 6 atoms.
2. **What is a good basis of a lattice?** 3 atoms.
   - *Needs, traced:* [What does volume force?](#lattice-points)
3. **How many lattice points are there?** 7 atoms.
   - *Needs, traced:* [In how many ways can one choose?](combinatorics.md#counting-means) · [Can a set without lattice points be thick?](#lattice-points)
4. **Can a set without lattice points be thick?** *(tangent)* 4 atoms.
   - *Needs, traced:* [In how many ways can one choose?](combinatorics.md#counting-means) · [What does volume force?](#lattice-points) · [Everybody has a list of candidates. When can all choose at once, each a different one?](combinatorics.md#matching-c)
   - *Missing, construction:* The reduced basis of Lenstra, Lenstra and Lovász, with its bounds and running time. Ticket 1004 (X46, lattices and reduction) was set aside. This and the next two lines stand for it.
   - *Missing, statement:* Minkowski's second theorem on successive minima. Part of ticket 1004.
   - *Missing, statement:* Babai's nearest plane algorithm and its error; an integer relation or a small root found by reduction. Part of ticket 1004.
5. **Why does a convex body bound a class number?** *(bridge)* 7 atoms.
   - *Needs, traced:* [What does volume force?](#lattice-points) · [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers)
   - Joins: [How do primes behave in larger rings of numbers?](numbers.md#ideals)

<a id="polytopes"></a>

### How many faces can a polytope have?

1. **What is a face?** 3 atoms.
   - *Needs, traced:* [Which points of a convex set do the walls find?](#helly) · [What certifies that there is none?](linear.md#inequalities)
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
   - *Needs, traced:* [How does a bent map move volume?](analysis.md#averages) · [What do the shares know about smoothness?](analysis.md#fourier-series) · [Can a function hide from all waves?](analysis.md#fourier-series) · [What do needles know about length?](#isoperimetric)
2. **Why the ball?** 5 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral)
3. **What do needles know about length?** *(tangent)* 8 atoms.
   - *Needs, traced:* [How does a bent map move volume?](analysis.md#averages) · [May one integrate in either order?](analysis.md#limit-integral) · [What if one cuts the values and not the domain?](analysis.md#limit-integral)

<a id="high-dim"></a>

### What is strange about convex bodies in many dimensions?

1. **How far is a norm from a Euclidean one?** 5 atoms.
2. **What do slices and sections look like?** 4 atoms.
   - *Needs, traced:* [What is the Gamma function?](analysis.md#continuation) · [Which points of a convex set do the walls find?](#helly) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [Why the ball?](#isoperimetric) · [May one integrate in either order?](analysis.md#limit-integral)

<a id="packing"></a>

### How tightly can balls be packed?

1. **How is a packing bounded from above?** 4 atoms.
   - *Needs, traced:* [How does a bent map move volume?](analysis.md#averages) · [How does one take the mean over infinitely many elements?](groups.md#compact-groups) · [How does orthogonality make a recursion?](analysis.md#orthogonal-polys) · [Which lattices are best?](#packing)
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
   - Joins: [Which functions repeat in two directions?](analysis.md#elliptic-functions)
3. **Which curves can be drawn by a formula?** *(tangent)* 3 atoms.
   - *Needs, traced:* [Can fractions help to factor an integer polynomial?](rings.md#polynomials) · [What does a small field see in a larger one?](fields.md#seen-from-below) · [Is every field between $k$ and $k(t)$ again a field of rational functions?](fields.md#transcendence)

<a id="riemann-surfaces"></a>

### How many functions have only the poles one allows?

1. **What does one complex coordinate force on a surface?** 4 atoms.
   - *Needs, traced:* [How much of such a function decides all of it?](analysis.md#holomorphic) · [What does an invertible derivative give?](analysis.md#implicit) · [Why does unique factorisation survive one more variable?](rings.md#polynomials) · [What happens near a hole?](analysis.md#residues)
2. **What does counting branch points give?** 5 atoms.
   - *Needs, traced:* [How do coverings match subgroups?](topology.md#coverings) · [What does a loop do to the points above it?](topology.md#coverings) · [What does one complex coordinate force on a surface?](#riemann-surfaces)
3. **What corrects the first count of functions with given poles?** 3 atoms.
   - *Needs, traced:* [How do complex coordinates split the holes?](#harmonic-forms) · [What happens near a hole?](analysis.md#residues) · [What does counting branch points give?](#riemann-surfaces) · [What does one complex coordinate force on a surface?](#riemann-surfaces)
4. **Which points can be the zeros and poles of one function?** 2 atoms.
   - *Needs, traced:* [How do complex coordinates split the holes?](#harmonic-forms) · [Where can such a function be largest?](analysis.md#holomorphic) · [What does an invertible derivative give?](analysis.md#implicit) · [What happens near a hole?](analysis.md#residues) · [What corrects the first count of functions with given poles?](#riemann-surfaces) · [What does counting branch points give?](#riemann-surfaces) · [What does one complex coordinate force on a surface?](#riemann-surfaces)

<a id="schemes"></a>

### What is gained by treating every ring as a space of functions?

1. **What is an affine scheme?** 6 atoms.
   - *Needs, traced:* [Which properties can be checked near each point?](topology.md#sheaves)
2. **What is a scheme known by?** 4 atoms.
   - *Needs, traced:* [What is an affine scheme?](#schemes)
3. **What replaces Hausdorff and compact?** 2 atoms.
   - *Needs, traced:* [What is an integral element?](rings.md#integral) · [Which primes lie over a given one?](rings.md#integral) · [What may be checked near each point?](rings.md#local) · [What is an affine scheme?](#schemes) · [What is a scheme known by?](#schemes) · [What do many coprime ideals give?](rings.md#split-ring)
4. **What does $\operatorname{Spec} \mathbb{Z}$ know about primes and curves?** *(bridge)* 4 atoms.
   - *Needs, traced:* [What does a loop do to the points above it?](topology.md#coverings) · [What do modules over such a ring look like?](rings.md#dedekind) · [Which rings have this property?](rings.md#dedekind) · [Which primes lie over a given one?](rings.md#integral) · [Does a subspace still have a basis?](rings.md#pid-modules) · [What does counting branch points give?](#riemann-surfaces) · [What do many coprime ideals give?](rings.md#split-ring) · [How does one tell two surfaces apart?](topology.md#surfaces) · [How is a surface cut open and sewn up?](topology.md#surfaces) · [What does an extension look like from inside itself?](fields.md#symmetric-extension) · [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers)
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
   - *Needs, traced:* [How does a bent map move volume?](analysis.md#averages) · [What can integrals of differential forms detect?](topology.md#cohomology) · [Where does what is lost go?](algebra.md#exact) · [When do local choices give one choice for the whole space?](topology.md#functions-enough) · [Why does the count not depend on the triangles?](topology.md#homology)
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
   - *Needs, traced:* [What does one equation do?](rings.md#dimension-ring) · [Can a part need more generators than the whole?](rings.md#noetherian) · [If each element of an ideal kills something, is there one thing that all of them kill?](rings.md#noetherian) · [Can infinitely many equations say more than finitely many?](rings.md#noetherian)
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
   - *Needs, traced:* [How do coverings match subgroups?](topology.md#coverings) · [What does a loop do to the points above it?](topology.md#coverings) · [How many points are there modulo a prime?](numbers.md#elliptic-curves) · [What does counting branch points give?](#riemann-surfaces)
   - *Missing, statement:* The Weil conjectures for curves: rationality, functional equation and the bound for the zeros of the zeta function. Proved for elliptic curves here; the general case may have to be quoted.
