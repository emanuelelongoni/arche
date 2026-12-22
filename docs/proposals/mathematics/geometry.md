# A wheel for geometry

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory, and the owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms.

## The shape

A geometer looks for what does not depend on how a thing was described. One changes coordinates, bends, projects or degenerates a space, and asks what stays: a distance, a curvature, a number of intersections. Much of the day goes into finding the right space and computing an example.

One idea arranges the field. **The oldest geometries look the same at every point, because a group moves any point to any other. The other geometries change the structure that is preserved, or let it vary from point to point.** Space may curve. Area may be kept and length forgotten. A space may be cut out by polynomials, or be the hull of some points, or keep nothing but a distance.

So geometry is not a tree: its kinds do not grow from one another, and each touches its neighbours. I would draw a wheel. The **hub** holds the geometries governed by a group. Five **spokes** leave it. The **rim** joins each spoke to the next by a theorem, and the wheel closes.

## The wheel

Italics mark bubbles (level 3); the questions are inquiries (level 2), made of readings (level 1). The marks are those of [the group theory tree](group-theory.md): **Enough** means that a first spine could be written on what the library proves, **Some** that the central theorem is missing or only stated, **Nothing** at most a passing mention. No inquiry in geometry is marked **Exists** yet.

### Hub: geometries made by a group

It teaches one to choose the group first, and to ask what it leaves alone.

*Motions*
- What can be done to the plane without changing any distance? **Enough**
- Which regular solids are there, and why no others? **Some**: the rotation groups are found, not the reason the list ends
- Which patterns can fill the plane? **Nothing**

*Lines without distance*
- What survives when only straight lines are kept? **Some**: frames, incidence and the cross-ratio, but no Desargues or Pappus
- When does a plane made only of points and lines have coordinates? **Nothing**

*Many parallels*
- What if there is more than one parallel? (The hyperbolic plane.) **Nothing**
- Which triangles tile which surface? **Some**: the finite triangle groups, by presentations
- When does a group already contain the space it acts on? (Homogeneous spaces.) **Some**: the case without topology is taught in group theory

### Spoke 1. Curved spaces

It teaches one to work in coordinates and to trust only what does not depend on them.

*Curvature*
- How can someone inside a surface know that it is curved? (Gauss's remarkable theorem.) **Nothing**
- What is a straight path, and when is it shortest? **Nothing**
- What does carrying a direction round a loop do to it? **Nothing**

*From curvature to shape*
- What does the total curvature know? (Gauss–Bonnet.) **Nothing**
- What does a bound on curvature forbid? **Nothing**
- What can be heard of a shape? (The spectrum of the Laplacian.) **Nothing**
- What happens to a shape that is allowed to smooth itself? (Ricci flow.) **Nothing**

### Spoke 2. Areas and complex numbers

It teaches one to see how much rigidity a single extra structure brings.

- What is left when only areas are measured? (Symplectic geometry.) **Nothing**: alternating forms occur only over finite fields, in group theory
- When does a continuous symmetry give a conserved quantity? **Nothing**
- What does one complex coordinate force on a surface? (Riemann surfaces.) **Nothing**
- What happens when length, area and complex numbers agree? (Kähler geometry.) **Nothing**

### Spoke 3. Spaces cut out by equations

It teaches one to pass between a space and its functions, and to let a space vary in a family.

*Points and functions*
- What do equations know about their solutions, and solutions about their equations? **Some**: the correspondence is proved, Hilbert's Nullstellensatz only stated
- In how many points do two curves meet? **Nothing**
- What does a curve look like at a bad point? **Nothing**

*Curves*
- Why can the points of a cubic be added? **Some**: only the points of a conic
- Which curves can be drawn by a formula? **Nothing**
- How many functions have only the poles one allows? (Riemann–Roch.) **Nothing**

*Families*
- What is gained by treating every ring as a space of functions? (Schemes.) **Some**: the prime spectrum and its topology, no sheaf
- What space do all the lines form? (Grassmannians, Schubert calculus.) **Some**: flags, cells and counts over finite fields
- What do solutions modulo $p$ know about the complex solutions? **Nothing**

### Spoke 4. Convex and discrete shapes

It teaches one to get much from a very weak hypothesis.

- When must many convex sets share a point? (Helly.) **Nothing**
- When must a convex body contain a lattice point? (Minkowski.) **Nothing**
- How many faces can a polytope have? **Nothing**
- Which shape encloses the most? **Nothing**
- When can one solid be cut up and made into another? **Nothing**
- How tightly can balls be packed? **Nothing**

### Spoke 5. Distance and nothing else

It teaches one to define geometric ideas by comparison, so that they survive without calculus.

- What can curvature mean without calculus? (Comparison triangles.) **Nothing**
- When are two spaces close to each other? (Gromov–Hausdorff distance.) **Nothing**
- When does a shape's own distance fix how it sits in space? (Rigidity of polyhedra.) **Nothing**

### The rim

Five theorems close the wheel. For a long time Archē could only quote them.

- *1 to 2.* On a compact Kähler manifold the complex cohomology splits into types: $H^k(X, \mathbb{C}) = \bigoplus_{p+q=k} H^{p,q}(X)$ (Hodge).
- *2 to 3.* Every closed complex analytic subset of complex projective space is cut out by polynomials (Chow).
- *3 to 4.* For $n$ generic Laurent polynomials in $n$ variables with given Newton polytopes, the number of common zeros in $(\mathbb{C}^*)^n$ is the mixed volume of the polytopes, normalised so that $n$ copies of $P$ give $n!\operatorname{vol}(P)$ (Bernstein–Kushnirenko).
- *4 to 5.* The boundary of a convex body in space, with the distance measured along it, has nonnegative curvature in the sense of comparison triangles (Alexandrov).
- *5 to 1.* A complete, simply connected Riemannian manifold satisfies the comparison inequality CAT(0) exactly when its sectional curvatures are at most $0$ (Cartan, Hadamard, Alexandrov).

## Turning it

**From spaces to groups.** Start from the group, as Klein proposed. Separate geometries become subgroups of one another: over the reals, Euclidean motions sit inside affine maps, and affine maps inside projective ones. The turn is real because curvature leads back to it. A complete, simply connected Riemannian manifold of constant curvature and dimension at least two is, after scaling, a sphere, a Euclidean space or a hyperbolic space (Killing–Hopf).

**From points to hyperplanes.** Projective geometry, polytopes and algebraic curves meet. The hyperplanes of a projective space form a projective space, and incidence is kept. For a polytope with the origin in its interior, the polar polytope has the same faces in the opposite order, and the polar of the polar is the first. Over an algebraically closed field of characteristic zero, every proper irreducible subvariety of projective space is the dual of its dual.

**By the sign of curvature.** One division into three returns in many places: triangle groups with $1/l + 1/m + 1/n$ greater than, equal to or less than $1$; surfaces; algebraic curves. Uniformisation shows why: every simply connected Riemann surface is the sphere, the plane or the disc. A compact one of genus $0$, $1$ or at least $2$ is covered by these in turn.

## Bridges

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| Which regular solids are there, and why no others? | group-theory | When, and why, does a number prove that a thing is there? | uses | Counting the poles of a finite group of rotations of space, orbit by orbit, leaves only the cyclic, dihedral, tetrahedral, octahedral and icosahedral groups. |
| When does a group already contain the space it acts on? | group-theory | What does a group look like through its action on the cosets of a subgroup? | is a case of | A transitive action is the action on the cosets of a point stabiliser; for a second countable Lie group acting smoothly on a manifold, the bijection is a diffeomorphism. |
| What if there is more than one parallel? | number-theory | Which numbers does a binary quadratic form represent? | dictionary | A positive definite form corresponds to a point of the upper half plane, up to scaling, and reducing the form moves the point into the fundamental domain of $SL_2(\mathbb{Z})$. |
| What do equations know about their solutions, and solutions about their equations? | ring-theory | When does a system of polynomial equations have a solution? | dual | Over an algebraically closed field $k$, affine algebraic sets and polynomial maps are dual to finitely generated reduced $k$-algebras. |
| What do equations know about their solutions, and solutions about their equations? | logic-and-set-theory | What can be defined once the language is fixed? | same theorem | Over an algebraically closed field, Chevalley's theorem that projections of constructible sets are constructible is quantifier elimination. |
| What is gained by treating every ring as a space of functions? | ring-theory | What shape do the prime ideals of a ring make? | dual | The category of affine schemes is dual to the category of commutative rings. |
| Why can the points of a cubic be added? | group-theory | The chord product on a conic | is a case of | A conic with the line at infinity is a reducible cubic, and the chord law of that cubic, restricted to the conic, is the library's product by parallel chords. |
| Which curves can be drawn by a formula? | fields-and-galois | Is every field between $k$ and $k(t)$ again a field of rational functions? | dual | Over an algebraically closed $k$, irreducible smooth projective curves with nonconstant maps are dual to finitely generated fields of transcendence degree one over $k$; Lüroth's theorem then says that a curve covered by the line is the line. |
| What space do all the lines form? | linear-algebra | What does elimination decide? | same proof | Matrices in reduced echelon form with given pivots make one Schubert cell, so the cells also count subspaces over $\mathbb{F}_q$. |
| When can one solid be cut up and made into another? | other-algebra | Tensor products | uses | Dehn's invariant, the sum of length $\otimes$ dihedral angle in $\mathbb{R} \otimes_{\mathbb{Z}} \mathbb{R}/\pi\mathbb{Z}$, separates a cube from a regular tetrahedron of equal volume. |
| Which shape encloses the most? | analysis | How much does control of the derivative say about the function? | same theorem | In $\mathbb{R}^n$, $n \geq 2$, the isoperimetric inequality is equivalent to the sharp bound of $\lVert f \rVert_{n/(n-1)}$ by $\lVert \nabla f \rVert_1$. |
| When does a continuous symmetry give a conserved quantity? | physics | What stays constant while everything moves? | same theorem | A function is constant along the flow of $H$ exactly when $H$ is constant along the flow of that function, since both say $\{f, H\} = 0$. |

**False friends.** Bézout's identity in ring theory and Bézout's theorem on curves share a name, and neither is the other in disguise. The symplectic forms on extraspecial $p$-groups are honest linear algebra, but the condition that makes symplectic *geometry*, that the form be closed, has no counterpart there.

## What is there now

Only 36 atoms carry the prefix `geo.`, all in one cluster on vanishing ideals, with two exercises. They prove the correspondence between ideals and sets of points over any field. The Nullstellensatz is stated without a proof atom.

Most of the geometry is filed with groups: plane isometries, finite subgroups of $O(2)$, projective spaces, hyperplane duality, the cross-ratio, flags and Bruhat cells, the chord product on conics, and the rotation groups of the solids. Ring theory has the prime spectrum with its basic open sets, and Hilbert's basis theorem. Field theory has constructible lengths and transcendence bases. Smooth manifolds are defined once, in category theory, with basic facts quoted.

No atom contains "curvature", "Kähler", "Helly", "elliptic curve", "Desargues", "wallpaper", "affine variety" or "differential form". Spokes 1, 2, 4 and 5 are empty.

My marks rest on the `geo.` statements, the identifiers of the matrix-group statements, word searches through all 23,451 atoms, and about twenty atoms opened. I did not check proofs.

## An order of growth

1. **Which regular solids are there, and why no others?** The groups are there, and the reading on counting orbits exists. Missing: every rotation of space has an axis; the equation for the poles; its solutions; uniqueness up to conjugacy; the definition of a regular solid and the bound $1/p + 1/q > 1/2$.
2. **What can be done to the plane without changing any distance?** Nearly complete already, and it teaches the hub's method. Missing: every isometry is a product of at most three reflections; the four kinds of motion besides the identity.
3. **What do equations know about their solutions, and solutions about their equations?** It opens spoke 3 beside the planned ring inquiry on points. Missing: a proof of the Nullstellensatz; the coordinate ring; irreducible components.
4. **When must a convex body contain a lattice point?** It opens spoke 4 with short proofs. Missing: convexity in $\mathbb{R}^n$; lattices and their volume; Minkowski's theorem; the two squares theorem, to be compared with the proof through Gaussian integers.
5. **What survives when only straight lines are kept?** The group side is deep. Missing: Desargues and Pappus; the invariance of the cross-ratio in use; the fundamental theorem of projective geometry; conics.
6. **What if there is more than one parallel?** Number theory, topology and group theory all wait for it. Missing: a model; its lines and isometries; the area of a triangle as $\pi$ minus its angles; the fundamental domain of $SL_2(\mathbb{Z})$.
7. **Why can the points of a cubic be added?** It starts from the conic, which exists. Missing: plane projective curves; intersection multiplicity; Bézout's theorem, at least for a line and a cubic; the theorem on cubics through eight points; associativity.
8. **How can someone inside a surface know that it is curved?** It opens spoke 1 and must wait for calculus in two variables. Missing: everything, from surfaces and the first fundamental form to Gauss's theorem.

## What I am unsure of

1. **Whether algebraic geometry fits on a spoke.** It is as large as the rest together and may need its own wheel.
2. **Whether symplectic and complex geometry belong together.** I joined them because they meet in Kähler geometry. Many symplectic geometers would sooner stand beside dynamics.
3. **How soon the curved spokes can start.** They need several-variable calculus, manifolds and forms, which belong to analysis and topology and are absent. Until then the wheel is a hub with two or three spokes.
