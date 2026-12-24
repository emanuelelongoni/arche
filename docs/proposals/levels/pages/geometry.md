<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Geometry

A wheel whose hub is the geometries governed by a group. The spokes are the plane, curves, curvature, convexity and equations.

## The plane

What can be proved with little, and what it already contains.

<a id="plane-motions"></a>

### What can be done to the plane without changing any distance?

After: [Which groups can be the symmetries of a pattern or a solid?](groups.md#rotations)

1. **Which maps keep distances?** 4 atoms.
2. **What does the right angle prove?** 4 atoms.
3. **Which regular solids are there, and why no others?** *(bridge)* 4 atoms.
   - Joins: [Which groups can be the symmetries of a pattern or a solid?](groups.md#rotations) · [How can someone inside a surface know that it is curved?](#inside-surface) · [What does an alternating sum know about a space?](topology.md#euler)

<a id="triangle"></a>

### What does a triangle know?

1. **When do three lines meet in a point?** 4 atoms.
2. **Which points belong to a triangle?** 6 atoms.
3. **How are its circles placed?** 3 atoms.
4. **Why do strange triangles come out equilateral?** *(tangent)* 3 atoms.

<a id="circles"></a>

### What survives when circles may become lines?

After: [What does a group of matrices do to projective space?](groups.md#gl) · [How many points can a group send wherever it likes?](groups.md#multiply)

1. **What does inversion keep?** 4 atoms.
2. **How do circles fit together?** 5 atoms.
3. **Which maps of the sphere are these?** 4 atoms.

<a id="incidence"></a>

### What does a set of points force on its lines?

After: [When does algebra bound a combinatorial quantity?](combinatorics.md#algebra-counts) · [When must a convex body contain a lattice point?](#lattice-points) · [Which inequalities are worth knowing by heart?](analysis.md#inequalities-ana)

1. **Is there a line through exactly two points?** 3 atoms.
2. **How often can points and lines meet?** 4 atoms.
3. **How much area does a lattice polygon have?** *(tangent)* 3 atoms.

## Lines only

Projective geometry and conics.

<a id="projective"></a>

### What survives when only straight lines are kept?

After: [Which numbers are sums of squares?](numbers.md#sums-squares)

1. **What is a point at infinity?** 5 atoms.
2. **What do Pappus and Desargues know about numbers?** 4 atoms.
3. **When does a plane made only of points and lines have coordinates?** 3 atoms.
   - *Missing, construction:* Coordinates from Desargues: an affine plane, given only by points and lines, in which Desargues's theorem holds is the plane over a division ring. geo.plane.pappus starts from coordinates; the question asks where they come from.

<a id="conics"></a>

### What is a conic?

After: [When are two quadratic forms the same?](linear.md#quadratic) · [In how many points do two curves meet?](#bezout) · [What survives when only straight lines are kept?](#projective)

1. **Why do distances, cones and equations give the same curves?** 6 atoms.
2. **Where do rays of light go?** 4 atoms.
3. **How many points fix a conic?** 6 atoms.
4. **When does a chain of tangents close?** 3 atoms.

## Curves and surfaces

Curvature, seen from outside and from inside.

<a id="curves"></a>

### What does bending say about a curve?

After: [How often must two things meet?](topology.md#degree) · [When may a limit pass through an integral?](analysis.md#limit-integral) · [What does a loop remember after it is deformed?](topology.md#loops-first)

1. **Does curvature determine a curve?** 3 atoms.
2. **What must every closed curve do?** 6 atoms.
3. **Which curves roll, swing and keep their width?** *(tangent)* 4 atoms.

<a id="inside-surface"></a>

### How can someone inside a surface know that it is curved?

Together with: [What does a bound on curvature forbid?](#riemannian)

1. **How is bending measured?** 3 atoms.
2. **What does not change when a surface is bent?** 2 atoms.
3. **What is a straight path, and when is it shortest?** 4 atoms.
4. **What does the total curvature know?** 4 atoms.

<a id="riemannian"></a>

### What does a bound on curvature forbid?

After: [How can someone inside a surface know that it is curved?](#inside-surface) · [Which spaces lie evenly over a given one?](topology.md#coverings) · [When does repeating a step lead to a solution?](analysis.md#contraction)

1. **What does carrying a direction round a loop do to it?** 4 atoms.
2. **When can every two points be joined?** 3 atoms.
3. **What do neighbouring geodesics do?** 3 atoms.
4. **What does curvature say about the whole space?** 5 atoms.
5. **What can be heard of a shape?** *(tangent)* 1 atoms.
   - *Missing, statement:* Weyl's law for the number of eigenvalues of the Laplacian of a plane domain. The tangent has a rectangle only.
   - *Missing, refuted-claim:* Two plane domains with the same tones are congruent (the witness of Gordon, Webb and Wolpert, by transplantation). comb.spectra.false-isospectral answers the question for graphs; for drums nothing is held.

<a id="hyperbolic"></a>

### What if there is more than one parallel?

After: [What does a group look like from the tree it acts on?](groups.md#trees)

1. **What does the hyperbolic plane look like from inside?** 4 atoms.
2. **What do angles determine?** 4 atoms.
3. **What are its motions?** 4 atoms.
4. **Which triangles tile which surface?** *(tangent)* 3 atoms.
   - *Missing, statement:* Poincaré's polygon theorem for triangles: the reflections in a triangle with angles $\pi/p, \pi/q, \pi/r$ tile the plane, sphere or hyperbolic plane. The tangent's theorem; the library has the groups and not the tilings.

## Convexity

Flat walls and what they force.

<a id="helly"></a>

### When must many convex sets share a point?

1. **What do few points decide?** 6 atoms.
2. **When can a wall be put between?** 4 atoms.

<a id="lattice-points"></a>

### When must a convex body contain a lattice point?

After: [What can be counted without making a list?](combinatorics.md#count-first) · [What is the average of something irregular?](numbers.md#arithmetic-functions)

1. **What does volume force?** 6 atoms.
2. **What is a good basis of a lattice?** 3 atoms.
3. **How many lattice points are there?** 7 atoms.
4. **Can a set without lattice points be thick?** *(tangent)* 4 atoms.
   - *Missing, construction:* The reduced basis of Lenstra, Lenstra and Lovász, with its bounds and running time. Ticket 1004 (X46, lattices and reduction) was set aside. This and the next two lines stand for it.
   - *Missing, statement:* Minkowski's second theorem on successive minima. Part of ticket 1004.
   - *Missing, statement:* Babai's nearest plane algorithm and its error; an integer relation or a small root found by reduction. Part of ticket 1004.
5. **Why does a convex body bound a class number?** *(bridge)* 7 atoms.
   - Joins: [How do primes behave in larger rings of numbers?](numbers.md#ideals)

<a id="polytopes"></a>

### How many faces can a polytope have?

After: [When must many convex sets share a point?](#helly)

1. **What is a face?** 3 atoms.
2. **Which counts are possible?** 3 atoms.
3. **What do the edges alone determine?** *(tangent)* 1 atoms.

<a id="cut-and-paste"></a>

### When can one solid be cut up and made into another?

After: [How many faces can a polytope have?](#polytopes) · [What is left of a map when both bases may be chosen?](linear.md#rank)

1. **Is equal area enough?** 2 atoms.
2. **When does a frame stand still?** 4 atoms.
3. **Can a closed surface move?** 2 atoms.
   - *Missing, statement:* Cauchy's rigidity theorem for convex polyhedra. The library has the arm lemma in the plane, Dehn's infinitesimal theorem and the flexible octahedron, but not the theorem between them.

<a id="isoperimetric"></a>

### Which shape encloses the most?

After: [When may a limit pass through an integral?](analysis.md#limit-integral) · [Of which pure waves is a function made?](analysis.md#fourier-series) · [What can be measured, and what cannot?](analysis.md#measure) · [When must many convex sets share a point?](#helly)

1. **Why the circle?** 3 atoms.
2. **Why the ball?** 5 atoms.
3. **What do needles know about length?** *(tangent)* 8 atoms.

<a id="high-dim"></a>

### What is strange about convex bodies in many dimensions?

After: [When must many convex sets share a point?](#helly) · [Which shape encloses the most?](#isoperimetric)

1. **How far is a norm from a Euclidean one?** 5 atoms.
2. **What do slices and sections look like?** 4 atoms.

<a id="packing"></a>

### How tightly can balls be packed?

After: [What do the coefficients of a modular form count?](numbers.md#modular-forms) · [When must a convex body contain a lattice point?](#lattice-points)

1. **How is a packing bounded from above?** 4 atoms.
2. **Which lattices are best?** 5 atoms.

## Equations

Shapes given by polynomials.

<a id="varieties-dict"></a>

### What do equations know about their solutions, and solutions about their equations?

After: [How many equations does it take to cut a space down to a point?](rings.md#dimension-ring) · [When does a system of polynomial equations have a solution?](rings.md#nullstellensatz)

1. **What is a variety?** 6 atoms.
2. **What do fibres and projections do?** 2 atoms.
3. **What space do all the lines form?** 2 atoms.
4. **Why are there twenty-seven lines?** 4 atoms.
5. **Which classical curves and surfaces should one know?** *(tangent)* 4 atoms.

<a id="bezout"></a>

### In how many points do two curves meet?

1. **How does one count a meeting point?** 5 atoms.
2. **What do many common points force?** 3 atoms.
3. **What does a curve look like at a bad point?** 3 atoms.
   - *Missing, statement:* Resolution of a plane curve singularity by finitely many blow-ups. The question's natural end.

<a id="cubic-group"></a>

### Why can the points of a cubic be added?

After: [Which functions repeat in two directions?](analysis.md#elliptic-functions) · [In how many points do two curves meet?](#bezout)

1. **Why is the addition associative?** 3 atoms.
2. **What do doubly periodic functions have to do with it?** *(bridge)* 5 atoms.
   - Joins: [Which functions repeat in two directions?](analysis.md#elliptic-functions)
3. **Which curves can be drawn by a formula?** *(tangent)* 3 atoms.

<a id="riemann-surfaces"></a>

### How many functions have only the poles one allows?

After: [Which spaces lie evenly over a given one?](topology.md#coverings) · [Why does one complex derivative on an open set give all the others?](analysis.md#holomorphic) · [What does an integral round a loop pick up?](analysis.md#residues) · [Which closed surfaces are there?](topology.md#surfaces)

1. **What does one complex coordinate force on a surface?** 4 atoms.
2. **What does counting branch points give?** 5 atoms.
   - *Missing, statement:* The theorem of Riemann and Roch for compact Riemann surfaces. The question itself. The library has degrees, residues and sheaves and not the theorem.
   - *Missing, statement:* Serre duality on a compact Riemann surface. Its other half.
   - *Missing, statement:* Abel's theorem and the Jacobian. What the cubic becomes in higher genus.

<a id="schemes"></a>

### What is gained by treating every ring as a space of functions?

After: [What shape do the prime ideals of a ring make?](rings.md#spectrum) · [What happens to the primes when the ring is enlarged?](rings.md#integral) · [What stops local choices from agreeing everywhere?](topology.md#sheaves)

1. **What is an affine scheme?** 6 atoms.
2. **What is a scheme known by?** 4 atoms.
3. **What replaces Hausdorff and compact?** 2 atoms.
4. **What does $\operatorname{Spec} \mathbb{Z}$ know about primes and curves?** *(bridge)* 4 atoms.
   - Joins: [When is every ideal a product of primes?](rings.md#dedekind) · [What happens to the primes when the ring is enlarged?](rings.md#integral) · [How many functions have only the poles one allows?](#riemann-surfaces)

<a id="tropical"></a>

### What remains of a curve when only sizes are kept?

1. **What is a tropical curve?** 4 atoms.
2. **What survives of the classical theorems?** 3 atoms.
