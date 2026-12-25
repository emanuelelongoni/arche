<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Algebras

A row of young trees that share a root: linear algebra with extra structure.

## Exactness and its failure

What a construction loses, and how to keep account of it.

<a id="exact"></a>

### What is lost when an exact sequence passes through a construction?

1. **What does an exact sequence say?** 6 atoms.
2. **What does chasing a diagram really prove?** 5 atoms.
3. **Which modules lose nothing?** 5 atoms.
   - *Needs, traced:* [Which abelian groups can always be divided?](groups.md#infinite-abelian)
4. **What does one long sequence compute in four subjects?** *(bridge)* 6 atoms.
   - Joins: [In how many ways can two modules be stuck together?](#extensions-modules) · [How can algebra count holes?](topology.md#homology) · [How does a map come apart into a base and a fibre?](topology.md#fibrations) · [What stops local choices from agreeing everywhere?](topology.md#sheaves)

<a id="extensions-modules"></a>

### In how many ways can two modules be stuck together?

1. **What does a pair of extensions add up to?** 3 atoms.
   - *Needs, traced:* [What does chasing a diagram really prove?](#exact) · [Are there enough objects that catch every map?](categories.md#factorise) · [What is needed to do linear algebra without vectors?](categories.md#factorise) · [Which projective modules are not free?](rings.md#k0)
2. **What do Tor and Ext continue?** 6 atoms.
   - *Needs, traced:* [What does chasing a diagram really prove?](#exact)
3. **What is common to extensions of modules and of groups?** *(bridge)* 5 atoms.
   - *Needs, traced:* [What does a section fail by?](groups.md#cocycle)
   - Joins: [What does a choice of representatives leave behind when it is not a homomorphism?](groups.md#cocycle)
   - *Missing, comparison:* The Baer sum of module extensions beside that of group extensions (grp.cohomology.baer-sum, which is held): one construction, with the place where commutativity of the kernel is used. The bridge's whole content.

<a id="resolutions"></a>

### How long must a resolution be?

1. **Why may one choose any resolution?** 4 atoms.
   - *Needs, traced:* [Which projective modules are not free?](rings.md#k0) · [What can one element generate?](rings.md#ring-actions)
2. **What does the length measure?** 3 atoms.
   - *Needs, traced:* [What do Tor and Ext continue?](#extensions-modules) · [When does the chain of relations among relations stop?](rings.md#syzygies)

<a id="complexes"></a>

### Why work with complexes when only their homology is wanted?

1. **What does a cone compare?** 8 atoms.
   - *Needs, traced:* [How do the cosets form a group?](groups.md#quotient-group)
2. **How is a total complex read by its rows?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](groups.md#homs) · [Which subgroups are kernels?](groups.md#homs) · [How do the cosets form a group?](groups.md#quotient-group)
3. **What remains of complexes when only their homology counts?** 4 atoms.
   - *Needs, traced:* [What do Tor and Ext continue?](#extensions-modules) · [Are there enough objects that catch every map?](categories.md#factorise) · [What is needed to do linear algebra without vectors?](categories.md#factorise) · [Which properties can be checked at each point?](rings.md#local)

<a id="spectral-sequences"></a>

### What can be computed one page at a time?

1. **What does a filtered complex converge to?** 6 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](groups.md#homs) · [Which subgroups are kernels?](groups.md#homs) · [How do the cosets form a group?](groups.md#quotient-group)
   - *Missing, statement:* The balance of Tor read from the two spectral sequences of a double complex (mod.spectral.double, which is held). First use, and a second proof of a theorem already held.

## Algebras drawn as pictures

Modules as diagrams of vector spaces.

<a id="gabriel"></a>

### When do finitely many pictures describe every module?

1. **What are the representations of a line?** 3 atoms.
   - *Needs, traced:* [Why has a boundary no boundary?](topology.md#homology)
2. **Which diagrams have a positive form?** 5 atoms.
3. **What do four lines in a plane know?** *(tangent)* 1 atoms.
4. **What does a cloud of points look like at every scale?** *(bridge)* 2 atoms.
   - *Needs, traced:* [What are the representations of a line?](#gabriel) · [Why has a boundary no boundary?](topology.md#homology)
5. **What does the first infinite list of pictures look like?** 1 atoms.

<a id="krull-schmidt"></a>

### Is the decomposition into indecomposable pieces unique?

1. **Why are local endomorphism rings enough?** 6 atoms.
   - *Needs, traced:* [What is needed to do linear algebra without vectors?](categories.md#factorise)

<a id="morita"></a>

### When do two different rings have the same modules?

1. **Why do matrices have the modules of their entries?** 7 atoms.

## The bracket

Lie algebras: linear algebra of infinitesimal symmetry.

<a id="bracket"></a>

### What does the bracket remember of a product?

1. **How does a group of matrices become a vector space?** 6 atoms.
   - *Needs, traced:* [How is a linear law of change solved?](linear.md#exponential) · [What do commuting operators share?](linear.md#several)
2. **Does the bracket determine the product?** 3 atoms.

<a id="lie-solvable"></a>

### When must a family of operators share an eigenvector?

1. **What do nilpotent operators share?** 3 atoms.
2. **How is semisimplicity tested?** 4 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](linear.md#canonical) · [What do nilpotent operators share?](#lie-solvable)

<a id="sl2"></a>

### Why does $\mathfrak{sl}_2$ control so much?

1. **What are its representations?** 5 atoms.
2. **Where does it appear without being invited?** 4 atoms.
   - *Needs, traced:* [What do the powers of a nilpotent matrix show?](linear.md#annihilate) · [What does averaging prove, and over what may one average?](groups.md#complete-reducibility) · [Why do the coefficients determine the function?](analysis.md#fourier-series) · [How is semisimplicity tested?](#lie-solvable) · [What does a determinant do to volume?](analysis.md#measure) · [What are its representations?](#sl2) · [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral)

<a id="lie-classification"></a>

### Why are there so few simple Lie algebras?

1. **What does a root system record?** 4 atoms.
2. **Which diagrams are possible?** 3 atoms.
   - *Needs, traced:* [What does a root system record?](#lie-classification)
3. **What do the solids have to do with it?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Which numbers can be degrees?](groups.md#characters) · [Which diagrams are possible?](#lie-classification)
   - Joins: [When do finitely many pictures describe every module?](#gabriel) · [Which groups can be the symmetries of a pattern or a solid?](groups.md#rotations)
4. **How does a Lie algebra become a set of roots, and come back?** 3 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](linear.md#canonical) · [What does a root system record?](#lie-classification) · [How is semisimplicity tested?](#lie-solvable) · [What do nilpotent operators share?](#lie-solvable) · [What are its representations?](#sl2)

<a id="weights"></a>

### What labels the representations of a simple Lie algebra?

1. **What happens for three by three matrices?** 4 atoms.
   - *Needs, traced:* [Does the bracket determine the product?](#bracket) · [How does a Lie algebra become a set of roots, and come back?](#lie-classification) · [How is semisimplicity tested?](#lie-solvable) · [What do nilpotent operators share?](#lie-solvable) · [Which mirrors can meet?](groups.md#reflections) · [What are its representations?](#sl2) · [Where does it appear without being invited?](#sl2) · [How many tableaux are there?](combinatorics.md#tableaux)

## Multiplications with symmetry

Clifford algebras, Hopf algebras and knots.

<a id="clifford"></a>

### What algebra does a quadratic form generate?

1. **How does a sign rule make rotations?** 4 atoms.
   - *Needs, traced:* [Where do coverings come from?](topology.md#coverings) · [How many mirrors does a symmetry need?](linear.md#form-symmetries) · [Which matrices turn a sphere, and why two for each turn?](groups.md#rotations)
2. **Why does the table repeat after eight steps?** 3 atoms.
   - *Needs, traced:* [What is a central simple algebra?](fields.md#brauer) · [How does a sign rule make rotations?](#clifford) · [What is the group algebra?](groups.md#complete-reducibility)
3. **How many fields of directions has a sphere?** 3 atoms.
   - *Needs, traced:* [Which are there over the real numbers?](fields.md#brauer) · [How does a sign rule make rotations?](#clifford) · [Why does the table repeat after eight steps?](#clifford)
4. **What is the square root of the Laplace operator?** *(bridge)* 1 atoms.

<a id="hopf-algebras"></a>

### What must an algebra have for its modules to have a tensor product?

1. **What is an antipode?** 4 atoms.
2. **What do integrals average?** 3 atoms.
   - *Needs, traced:* [Is every Hopf algebra a group in disguise?](#hopf-algebras) · [What is an antipode?](#hopf-algebras)
3. **Is every Hopf algebra a group in disguise?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What is an antipode?](#hopf-algebras)

<a id="yang-baxter"></a>

### How does a solution of the Yang–Baxter equation tie a knot?

1. **What is a braiding?** 4 atoms.
   - *Needs, traced:* [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)
2. **How does a knot get a polynomial?** *(bridge)* 6 atoms.
   - *Needs, traced:* [What does it mean for an object to have a dual?](categories.md#monoidal) · [What is a braiding?](#yang-baxter)
   - Joins: [What do strands know that permutations forget?](groups.md#braids) · [How does one prove that a knot cannot be undone?](topology.md#knots) · [Why may brackets be ignored?](categories.md#monoidal)

## Laws and structures

Algebra that does not say which algebra it is.

<a id="varieties"></a>

### Which classes of structures can be defined by equations?

1. **Why do the isomorphism theorems hold everywhere?** 7 atoms.
   - *Needs, traced:* [Which subgroups are kernels?](groups.md#homs) · [What does a map forget?](logic.md#maps) · [How do the cosets form a group?](groups.md#quotient-group)
   - *Missing, statement:* Birkhoff's theorem: varieties are the classes closed under homomorphic images, subalgebras and products. The inquiry has no theorem.
   - *Missing, statement:* Mal'cev's condition for permuting congruences. The atlas asks what commuting congruences mean; groups are the example held.
1. **Why do the isomorphism theorems hold everywhere?** 11 atoms.

<a id="lattices"></a>

### When is a lattice a lattice of sets?

1. **Which pictures are forbidden?** 6 atoms.
   - *Needs, traced:* [What are the parts and quotients of an order?](logic.md#order-laws) · [What does a set of elements generate?](groups.md#subgroups)
2. **Which lattices come from Boolean spaces?** 2 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
3. **Which lattices have a dimension?** *(tangent)* 8 atoms.
   - *Needs, traced:* [Which pictures are forbidden?](#lattices) · [What are the parts and quotients of an order?](logic.md#order-laws)
