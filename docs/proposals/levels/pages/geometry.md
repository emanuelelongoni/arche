<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Geometry

A wheel whose hub is the geometries governed by a group. The spokes are the plane, curves, curvature, convexity and equations.

## The plane

What can be proved with little, and what it already contains.

<a id="affine"></a>

### What is geometry before anyone has chosen an origin?

The study of what everybody finds, wherever they put zero. Differences of points are vectors, and averages of points are points. Nothing else can be formed from points alone, and this is enough for lines, parallels, ratios on a line, centres and the maps that respect them. Three points in the plane serve as coordinates as well as an origin and a basis. Conversely, a plane in which parallels behave well and Desargues's theorem holds has its numbers built in.

*What belongs here.* A reading belongs if its statements and proofs use points, shifts and averages, and neither lengths nor angles. Convex sets, where the weights must be positive, have an inquiry of their own.

1. **What can one do with points when none of them is zero?** **Exists:** `dev.grp.actions.torsor.points-without-origin`. 2 atoms.
   - *Answer:* Subtract two of them, which gives a shift, and take averages with weights of sum 1, which gives a point. Every other combination depends on the origin. An average is the point where the pulls cancel. Averages may be taken step by step, three points can serve as coordinates, and the maps that respect averages are the linear maps followed by a shift. All this is what the solutions of a linear equation have in common.
   - *Opening:* Ten and twenty degrees Celsius are 50 and 68 in Fahrenheit. The two scales disagree about the sum and about "twice as warm", and agree about the mean.
   - *Afterwards the reader can* tell from the weights whether a combination of points is a point, a shift or neither
   - *Afterwards the reader can* find balance points step by step, and prove that lines meet by doing it in several ways
   - *Afterwards the reader can* find the three weights of a point of the plane, and read its position from their signs
   - *Afterwards the reader can* recover the linear part of a map that respects averages
   - *Leads to* [When do three lines meet, and what if they are parallel?](#affine): Masses in the corners, used with other weights.
   - *Leads to* [Where do the numbers of a plane come from?](#affine): One begins with points and lines and asks where the numbers come from.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): Halving the distance to a point is an average with that point.
   - *Missing, statement:* A combination of points is the same point for every origin exactly when the weights have the sum 1. The first theorem of the subject. It is proved on the page and certified there, and should be an atom.
   - *Missing, statement:* A map between affine spaces respects all averages exactly when it is linear up to a shift. It says what the maps of the subject are. It is proved on the page and certified there, and should be an atom.
2. **When do three lines meet, and what if they are parallel?** 4 atoms.
   - *Answer:* Put masses in the corners of a triangle. Two of them balance on a side, and the whole balances on the line from there to the third corner. So three lines from the corners meet exactly when the ratios on the three sides come from one choice of masses, and then the product of the ratios is 1. If the masses add up to 0, there is no balance point, and the lines are parallel.
   - *Opening:* Divide each side of a triangle in the ratio 1 to 2, going round, and join the corners to these points. The three lines do not meet. How large is the triangle between them?
   - *Afterwards the reader can* find masses for given ratios, or show that there are none
   - *Afterwards the reader can* prove the theorems of Ceva and Menelaus in this way
   - *Afterwards the reader can* say what happens when a sum of masses is 0
   - *Needs* [What can one do with points when none of them is zero?](#affine): Averages step by step.
3. **Where do the numbers of a plane come from?** 5 atoms.
   - *Answer:* From its shifts. Suppose only that two points lie on one line, that there is one parallel through each point, and that Desargues's theorem holds. Then the shifts form a commutative group that carries any point to any other in one way, and the maps of this group that keep every direction form a division ring. With it the plane has coordinates. The numbers commute exactly when Pappus's theorem holds.
   - *Opening:* Four points, and all six pairs of them as lines. Each line has exactly one parallel through each point outside it. Which numbers does this plane have?
   - *Afterwards the reader can* construct shifts by parallelograms
   - *Afterwards the reader can* find the numbers of a small plane
   - *Afterwards the reader can* say what the theorems of Desargues and Pappus mean for calculation
   - *Needs* [What can one do with points when none of them is zero?](#affine): Shifts, and a space on which they act without a preferred point.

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
3. **When does a plane made only of points and lines have coordinates?** 3 atoms.
   - *Needs, traced:* [What do Pappus and Desargues know about numbers?](#projective) · [What is a point at infinity?](#projective) · [When is a prime a sum of two squares?](numbers.md#sums-squares) · [Why do four squares suffice?](numbers.md#sums-squares)
   - *Missing, construction:* Coordinates from Desargues: an affine plane, given only by points and lines, in which Desargues's theorem holds is the plane over a division ring. geo.plane.pappus starts from coordinates; the question asks where they come from.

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
5. **What can be heard of a shape?** *(tangent)* 1 atoms.
   - *Needs, traced:* [Why do the coefficients determine the function?](analysis.md#fourier-series)
   - *Missing, statement:* Weyl's law for the number of eigenvalues of the Laplacian of a plane domain. The tangent has a rectangle only.
   - *Missing, refuted-claim:* Two plane domains with the same tones are congruent (the witness of Gordon, Webb and Wolpert, by transplantation). comb.spectra.false-isospectral answers the question for graphs; for drums nothing is held.

<a id="hyperbolic"></a>

### What if there is more than one parallel?

1. **What does the hyperbolic plane look like from inside?** 4 atoms.
   - *Needs, traced:* [Which maps of the sphere are these?](#circles)
2. **What do angles determine?** 4 atoms.
   - *Needs, traced:* [What does the hyperbolic plane look like from inside?](#hyperbolic) · [What are its motions?](#hyperbolic) · [What does a determinant do to volume?](analysis.md#measure)
3. **What are its motions?** 4 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [Which maps of the sphere are these?](#circles) · [What does the hyperbolic plane look like from inside?](#hyperbolic)
4. **Which triangles tile which surface?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What generates the symmetric group?](groups.md#cycles) · [Why does the count not depend on the cutting?](topology.md#euler) · [Why do all the cosets of a subgroup have the same size?](groups.md#fibres) · [What are all the homomorphisms out of a cyclic group?](groups.md#homs) · [What does the tetrahedron show?](groups.md#larger-specimens) · [Why is there only one simple group of order sixty?](groups.md#no-simple-order) · [How is a familiar group recognised from its relations?](groups.md#presentations) · [What is the largest group that obeys given relations?](groups.md#presentations) · [When does a table of cosets come to an end?](groups.md#presentations) · [What does a set of elements generate?](groups.md#subgroups)
   - *Missing, statement:* Poincaré's polygon theorem for triangles: the reflections in a triangle with angles $\pi/p, \pi/q, \pi/r$ tile the plane, sphere or hyperbolic plane. The tangent's theorem; the library has the groups and not the tilings.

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
   - *Needs, traced:* [How do two counts of one thing prove something?](combinatorics.md#count-first) · [Can a set without lattice points be thick?](#lattice-points)
4. **Can a set without lattice points be thick?** *(tangent)* 4 atoms.
   - *Needs, traced:* [How do two counts of one thing prove something?](combinatorics.md#count-first) · [What does volume force?](#lattice-points) · [What prevents a matching?](combinatorics.md#matching-c)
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
3. **Can a closed surface move?** 2 atoms.
   - *Needs, traced:* [When does a frame stand still?](#cut-and-paste) · [Why does the count not depend on the cutting?](topology.md#euler) · [What does an invertible derivative give?](analysis.md#implicit) · [What is a face?](#polytopes)
   - *Missing, statement:* Cauchy's rigidity theorem for convex polyhedra. The library has the arm lemma in the plane, Dehn's infinitesimal theorem and the flexible octahedron, but not the theorem between them.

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
3. **What does a curve look like at a bad point?** 3 atoms.
   - *Needs, traced:* [What is a completion?](rings.md#completion) · [When does a factorisation lift?](rings.md#completion) · [What does the content of a polynomial carry?](rings.md#polynomials) · [Why does unique factorisation pass to polynomials?](rings.md#polynomials)
   - *Missing, statement:* Resolution of a plane curve singularity by finitely many blow-ups. The question's natural end.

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
3. **What corrects the first count of functions with given poles?** 0 atoms.
   - *Missing, statement:* The theorem of Riemann and Roch for compact Riemann surfaces. The question itself. The library has degrees, residues and sheaves and not the theorem.
   - *Missing, statement:* Serre duality on a compact Riemann surface. Its other half.
4. **Which points can be the zeros and poles of one function?** 0 atoms.
   - *Missing, statement:* Abel's theorem and the Jacobian. What the cubic becomes in higher genus.

<a id="schemes"></a>

### What is gained by treating every ring as a space of functions?

1. **What is an affine scheme?** 6 atoms.
   - *Needs, traced:* [What is a sheaf?](topology.md#sheaves)
2. **What is a scheme known by?** 4 atoms.
   - *Needs, traced:* [What is an affine scheme?](#schemes)
3. **What replaces Hausdorff and compact?** 2 atoms.
   - *Needs, traced:* [What is an integral element?](rings.md#integral) · [Which primes lie over a given one?](rings.md#integral) · [Which properties can be checked at each point?](rings.md#local) · [What is an affine scheme?](#schemes) · [What is a scheme known by?](#schemes) · [What do many coprime ideals give?](rings.md#split-ring)
4. **What does $\operatorname{Spec} \mathbb{Z}$ know about primes and curves?** *(bridge)* 4 atoms.
   - *Needs, traced:* [What can be lifted?](topology.md#coverings) · [What do modules over such a ring look like?](rings.md#dedekind) · [Which rings have this property?](rings.md#dedekind) · [What does a group of automorphisms fix?](fields.md#galois) · [What are the integers of a field?](numbers.md#ideals) · [Which primes lie over a given one?](rings.md#integral) · [What are the modules over a principal ideal domain?](rings.md#pid-modules) · [What does counting branch points give?](#riemann-surfaces) · [What do many coprime ideals give?](rings.md#split-ring) · [How does one tell two surfaces apart?](topology.md#surfaces) · [How is a surface cut open and sewn up?](topology.md#surfaces)
   - Joins: [When is every ideal a product of primes?](rings.md#dedekind) · [What happens to the primes when the ring is enlarged?](rings.md#integral) · [How many functions have only the poles one allows?](#riemann-surfaces)

<a id="tropical"></a>

### What remains of a curve when only sizes are kept?

1. **What is a tropical curve?** 4 atoms.
   - *Needs, traced:* [What certifies that there is none?](linear.md#inequalities)
2. **What survives of the classical theorems?** 3 atoms.
   - *Needs, traced:* [What is a tropical curve?](#tropical)
