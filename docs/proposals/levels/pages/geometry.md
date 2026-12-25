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
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): Halving the distance to a point is an average with that point.
2. **When do two flat pieces of a space meet?** 3 atoms.
   - *Answer:* A flat is one point moved along a subspace. Two flats meet when the shift from a point of the first to a point of the second, whichever points one takes, can be made of a shift inside the first and a shift inside the second. If the two directions together fill the space, this is always so. If not, the flats may miss each other without being parallel. And every flat of $K^n$ is the set of solutions of linear equations, one for each dimension that is lost.
   - *Opening:* Two different planes in space that have one point in common have a whole line in common. Can two planes ever have exactly one common point? In space they cannot. In four dimensions they can.
   - *Afterwards the reader can* find the direction of a flat, and see whether two flats meet and in what
   - *Afterwards the reader can* compute the dimension of the smallest flat around two others, whether they meet or not
   - *Afterwards the reader can* write a flat with equations, and count how many are needed
   - *Afterwards the reader can* decide whether a set of points is a flat by looking at averages
   - *Needs* [What can one do with points when none of them is zero?](#affine): Points, shifts and averages.
   - *Helped by* [How many solutions does a system of linear equations have?](linear.md#elimination): Systems of linear equations are where most flats are met.
   - *Leads to* [What is a point at infinity?](#projective): The formula for the dimension has two cases. When points at infinity are added, one is left.
   - *Leads to* [What do few points decide?](#helly): Only the averages with weights from 0 to 1 are kept, and the sets become much richer.
   - *For the writer:* Picture: a line and a plane in space, and two skew lines drawn at two heights. For the argument that is refuted: in the plane "no common point" gives "parallel" because the two directions would fill the plane; the witness shows the place where this fails. Tools from elsewhere: subspaces, their sum, dimension, rank and nullity. Say that the field with two elements needs averages of three points, and do not dwell on it. The first part of geo.affine.flat-averages is a solved problem of the first reading: recall it, and spend the time on the test by lines. Problem: x.geo.affine.planes-in-four.
3. **How much of a map must one know to know all of it?** 4 atoms.
   - *Answer:* In the plane, the images of three points that are not on one line. They may be chosen freely, because every point has exactly one name made of three weights, and the map must send it to the point with the same name. So exactly one invertible affine map sends the corners of one triangle, in a given order, to those of another: the triangles with ordered corners are a torsor under the affine group. After a point has been chosen, but not before, such a map splits into a linear map and a shift.
   - *Opening:* A photograph of a flat floor, taken from far above and at an angle, shows three corners of a room and a coin that lies on the floor. On the plan the three corners are marked, and the coin is not. Can you mark it?
   - *Afterwards the reader can* find the barycentric coordinates of a point, and the image of a point from them
   - *Afterwards the reader can* write down the affine map with three given images
   - *Afterwards the reader can* split an affine map into a linear map and a shift, and say how this depends on the chosen point
   - *Afterwards the reader can* find the fixed points of an affine map, or show that there are none
   - *Needs* [What can one do with points when none of them is zero?](#affine): Affine maps respect averages.
   - *Needs* [When do two flat pieces of a space meet?](#affine): The points at which one coordinate is 0, and the fixed points of a map, form flats.
   - *Leads to* [Which maps keep distances?](#plane-motions): The maps among these that also keep lengths.
   - *Leads to* [What does the twist of a semidirect product do?](groups.md#complements): The affine group is the first group that is put together from two others with a twist.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): A fixed point found by repetition instead of by an equation.
   - *For the writer:* Picture: two triangles with the same net of parallels drawn into them, and one point marked in both. The torsor is met here for the second time in this inquiry: first the points under the shifts, now the frames under the affine group. Tools from elsewhere: bases, and a linear map given on a basis. The opening needs a sentence on why the photograph respects averages: from far away the rays are nearly parallel, and a projection along parallels is an affine map; from near by the map is projective, and that is the subject of `projective`. Problem: x.geo.affine.midpoints.
4. **What can be measured without a ruler?** 1 atoms.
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
   - *Leads to* [What is a point at infinity?](#projective): If the lines of light come from a lamp, ratios change, and a ratio of ratios is kept.
   - *For the writer:* Picture: three parallels across two lines, and beside it what is left when the direction of the parallels is forgotten, a single line with three points. "To disregard a direction" is a quotient, met here in its simplest case; name it. The tempting converse breaks where one passes from "the same ratio" to "the same unit": equal ratios on two lines do not say that parallels carry the unit of one line to the unit of the other. Define a homothety here. For the opening, move the stick until the tips of the two shadows are one point. Problem: x.geo.affine.trapezium.
5. **When do three lines meet, and what if they are parallel?** 4 atoms.
   - *Answer:* Put masses in the corners of a triangle. Two of them balance on a side, and the whole balances on the line from there to the third corner. So three lines from the corners meet exactly when the ratios on the three sides come from one choice of masses, and then the product of the ratios is 1. If the masses add up to 0, there is no balance point, and the lines are parallel.
   - *Opening:* Divide each side of a triangle in the ratio 1 to 2, going round, and join the corners to these points. The three lines do not meet. How large is the triangle between them?
   - *Afterwards the reader can* find masses for given ratios, or show that there are none
   - *Afterwards the reader can* prove the theorems of Ceva and Menelaus in this way
   - *Afterwards the reader can* say what happens when a sum of masses is 0
   - *Needs* [What can one do with points when none of them is zero?](#affine): Averages step by step.
   - *Helped by* [What can be measured without a ruler?](#affine): What the ratios on the sides mean.
6. **Where do the numbers of a plane come from?** 5 atoms.
   - *Answer:* From its shifts. Suppose only that two points lie on one line, that there is one parallel through each point, and that Desargues's theorem holds. Then the shifts form a commutative group that carries any point to any other in one way, and the maps of this group that keep every direction form a division ring. With it the plane has coordinates. The numbers commute exactly when Pappus's theorem holds.
   - *Opening:* Four points, and all six pairs of them as lines. Each line has exactly one parallel through each point outside it. Which numbers does this plane have?
   - *Afterwards the reader can* construct shifts by parallelograms
   - *Afterwards the reader can* find the numbers of a small plane
   - *Afterwards the reader can* say what the theorems of Desargues and Pappus mean for calculation
   - *Needs* [What can one do with points when none of them is zero?](#affine): Shifts, and a space on which they act without a preferred point.
7. **Must a map that keeps straight lines be linear?** 1 atoms.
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
   - *Leads to* [What is a point at infinity?](#projective): The same question for maps that may send a point to infinity.
   - *Leads to* [What do all algebraically closed fields have in common?](fields.md#transcendence): Automorphisms of fields, met here as the only freedom that is left.
   - *For the writer:* Picture: the plane of two crossing lines, with a third point caught on a line through both; this is the step that needs a third number. Tools from elsewhere: what an automorphism of a field is, with conjugation as the example, and that between two real numbers lies a rational one. The proof is long. Divide it as the atom does, and let the reader do the case of dependent vectors. A second exercise: which bijections of a line keep its only line? This shows why the dimension must be at least 2.

<a id="plane-motions"></a>

### What can be done to the plane without changing any distance?

1. **Which maps keep distances?** 4 atoms.
   - *Needs, traced:* [What does the twist of a semidirect product do?](groups.md#complements) · [What does dividing out the kernel leave?](groups.md#homs) · [What are the motions of a space?](groups.md#rotations) · [Which finite groups lie on a circle?](groups.md#rotations)
2. **What does the right angle prove?** 4 atoms.
3. **Which regular solids are there, and why no others?** *(bridge)* 4 atoms.
   - *Needs, traced:* [What is the sign?](groups.md#cycles) · [What does not change when a surface is bent?](#inside-surface) · [Which finite groups lie on a circle?](groups.md#rotations)
   - Joins: [Which groups can be the symmetries of a pattern or a solid?](groups.md#rotations) · [How can someone inside a surface know that it is curved?](#inside-surface) · [What does an alternating sum know about a space?](topology.md#euler)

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
   - *Needs, traced:* [Which maps of the sphere are these?](#circles) · [How does the group act on lines?](groups.md#gl) · [What does the right angle prove?](#plane-motions)
2. **How do circles fit together?** 5 atoms.
   - *Needs, traced:* [What does inversion keep?](#circles)
3. **Which maps of the sphere are these?** 4 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [How many invertible matrices are there?](groups.md#gl) · [Which groups are sharply transitive on triples?](groups.md#multiply)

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

1. **What is a point at infinity?** 5 atoms.
2. **What do Pappus and Desargues know about numbers?** 4 atoms.
   - *Needs, traced:* [How does the group act on lines?](groups.md#gl) · [What is a point at infinity?](#projective)
3. **When does a plane made only of points and lines have coordinates?** 4 atoms.
   - *Needs, traced:* [Where do the numbers of a plane come from?](#affine) · [What do Pappus and Desargues know about numbers?](#projective) · [What is a point at infinity?](#projective) · [When is a prime a sum of two squares?](numbers.md#sums-squares) · [Why do four squares suffice?](numbers.md#sums-squares)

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
   - *Needs, traced:* [Is there a best one at all?](analysis.md#best-function) · [How is a linear law of change solved?](linear.md#exponential) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [What can be calculated?](analysis.md#riemann-integral)

<a id="inside-surface"></a>

### How can someone inside a surface know that it is curved?

1. **How is bending measured?** 3 atoms.
   - *Needs, traced:* [Why has a symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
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
   - *Needs, traced:* [What generates the symmetric group?](groups.md#cycles) · [What does not change when a surface is bent?](#inside-surface) · [What is the largest group that obeys given relations?](groups.md#presentations)

## Convexity

Flat walls and what they force.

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
   - *Needs, traced:* [What does volume force?](#lattice-points)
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
   - *Needs, traced:* [Which values determine a polynomial?](rings.md#polynomials) · [How is rank seen without choosing?](linear.md#rank) · [Why is the row rank the column rank?](linear.md#rank)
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
   - *Needs, traced:* [What does averaging prove, and over what may one average?](groups.md#complete-reducibility) · [What does a determinant do to volume?](analysis.md#measure) · [How does orthogonality make a recursion?](analysis.md#orthogonal-polys) · [Which lattices are best?](#packing)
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
   - *Needs, traced:* [How does one count a meeting point?](#bezout) · [When do two polynomials share a root?](rings.md#polynomials)
5. **Which classical curves and surfaces should one know?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Which curves can be drawn by a formula?](#cubic-group) · [How does the group act on lines?](groups.md#gl) · [How is a form made diagonal?](linear.md#quadratic) · [What is a variety?](#varieties-dict)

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
   - *Needs, traced:* [What does a small field see in a larger one?](fields.md#seen-from-below) · [Is every field between $k$ and $k(t)$ again a field of rational functions?](fields.md#transcendence)

<a id="riemann-surfaces"></a>

### How many functions have only the poles one allows?

1. **What does one complex coordinate force on a surface?** 4 atoms.
   - *Needs, traced:* [How rigid is such a function?](analysis.md#holomorphic) · [What does an invertible derivative give?](analysis.md#implicit) · [Why does unique factorisation pass to polynomials?](rings.md#polynomials) · [What happens near a hole?](analysis.md#residues)
2. **What does counting branch points give?** 5 atoms.
   - *Needs, traced:* [How do coverings match subgroups?](topology.md#coverings) · [What can be lifted?](topology.md#coverings) · [What does one complex coordinate force on a surface?](#riemann-surfaces)
3. **What corrects the first count of functions with given poles?** 3 atoms.
   - *Needs, traced:* [What happens near a hole?](analysis.md#residues) · [What does counting branch points give?](#riemann-surfaces) · [What does one complex coordinate force on a surface?](#riemann-surfaces)
4. **Which points can be the zeros and poles of one function?** 2 atoms.
   - *Needs, traced:* [How rigid is such a function?](analysis.md#holomorphic) · [What does an invertible derivative give?](analysis.md#implicit) · [What happens near a hole?](analysis.md#residues) · [What corrects the first count of functions with given poles?](#riemann-surfaces) · [What does counting branch points give?](#riemann-surfaces) · [What does one complex coordinate force on a surface?](#riemann-surfaces)

<a id="schemes"></a>

### What is gained by treating every ring as a space of functions?

1. **What is an affine scheme?** 6 atoms.
   - *Needs, traced:* [What is a sheaf?](topology.md#sheaves)
2. **What is a scheme known by?** 4 atoms.
   - *Needs, traced:* [What is an affine scheme?](#schemes)
3. **What replaces Hausdorff and compact?** 2 atoms.
   - *Needs, traced:* [What is an integral element?](rings.md#integral) · [Which primes lie over a given one?](rings.md#integral) · [Which properties can be checked at each point?](rings.md#local) · [What is an affine scheme?](#schemes) · [What is a scheme known by?](#schemes) · [What do many coprime ideals give?](rings.md#split-ring)
4. **What does $\operatorname{Spec} \mathbb{Z}$ know about primes and curves?** *(bridge)* 4 atoms.
   - *Needs, traced:* [What can be lifted?](topology.md#coverings) · [What do modules over such a ring look like?](rings.md#dedekind) · [Which rings have this property?](rings.md#dedekind) · [What are the integers of a field?](numbers.md#ideals) · [Which primes lie over a given one?](rings.md#integral) · [What are the modules over a principal ideal domain?](rings.md#pid-modules) · [What does counting branch points give?](#riemann-surfaces) · [What do many coprime ideals give?](rings.md#split-ring) · [How does one tell two surfaces apart?](topology.md#surfaces) · [How is a surface cut open and sewn up?](topology.md#surfaces) · [What does an extension look like from inside itself?](fields.md#symmetric-extension)
   - Joins: [When is every ideal a product of primes?](rings.md#dedekind) · [What happens to the primes when the ring is enlarged?](rings.md#integral) · [How many functions have only the poles one allows?](#riemann-surfaces)

<a id="tropical"></a>

### What remains of a curve when only sizes are kept?

1. **What is a tropical curve?** 4 atoms.
   - *Needs, traced:* [What certifies that there is none?](linear.md#inequalities)
2. **What survives of the classical theorems?** 3 atoms.
   - *Needs, traced:* [What is a tropical curve?](#tropical)
