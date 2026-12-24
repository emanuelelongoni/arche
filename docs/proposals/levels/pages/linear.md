<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Linear algebra

A wheel. The hub is one map between two spaces; each spoke changes what one may choose: both bases, one basis, a length, a sign, an order.

## Spaces and maps

What a basis allows one to say, and what it hides.

<a id="basis"></a>

### What does a choice of basis let one say, and what does it hide?

After: [What does a determinant measure?](#determinant)

1. **When does a family give every vector exactly one name?** 7 atoms.
2. **Why is there always a basis?** 7 atoms.
3. **What may a map do on a basis?** 6 atoms.
4. **What if the scalars cannot be divided?** 6 atoms.

<a id="dimension"></a>

### Why do all bases have the same size?

After: [What can be said when things are only compared?](logic.md#order-laws)

1. **How is one basis exchanged for another?** 5 atoms.
2. **What does equal dimension buy?** 5 atoms.
   - *Missing, proof:* Two bases of an infinite-dimensional space have the same cardinality, by counting finite supports. coordinates and s/47 cover the finite case.

<a id="dual"></a>

### What do the linear measurements of a space know about it?

After: [What does a choice of basis let one say, and what does it hide?](#basis)

1. **Which basis measures a basis?** 5 atoms.
2. **Why does only the second dual come for free?** 6 atoms.
3. **What does a subspace become among the measurements?** 3 atoms.
   - *Missing, statement:* Annihilators: $U \mapsto U^0$ reverses inclusion, $\dim U^0 = \dim V - \dim U$, $(U \cap W)^0 = U^0 + W^0$, $U^{00} = U$ in finite dimension. The reading's main theorem. The library has the kernel of the dual map only.
   - *Missing, refuted-claim:* Every infinite-dimensional space is isomorphic to its double dual by evaluation. The witness (cardinality of the dual) closes the reading.

## Elimination and rank

One procedure, and what stays the same while it runs.

<a id="elimination"></a>

### What does elimination decide?

After: [What does a group of matrices do to projective space?](groups.md#gl)

1. **How many solutions does a system of linear equations have?** **Exists:** `dev.lin.systems.how-many-solutions`. 4 atoms.
2. **What prevents a system from being solvable?** 3 atoms.
3. **Why does every road lead to the same reduced matrix?** 8 atoms.
4. **When is elimination a factorisation?** 6 atoms.

<a id="rank"></a>

### What is left of a map when both bases may be chosen?

After: [Why do all bases have the same size?](#dimension) · [What does elimination decide?](#elimination)

1. **Why is the row rank the column rank?** 4 atoms.
2. **How does rank behave under sums and products?** 3 atoms.
3. **How is rank seen without choosing?** 3 atoms.

<a id="determinant"></a>

### What does a determinant measure?

1. **Why is there only one alternating volume?** 9 atoms.
2. **How is a determinant computed cleverly?** 6 atoms.
3. **What if all the signs are plus?** *(tangent)* 3 atoms.

## One operator

What an operator keeps, and the few numbers that name it.

<a id="invariant"></a>

### Which lines and subspaces does an operator keep?

After: [What does a determinant measure?](#determinant)

1. **What does an eigenvalue depend on?** 7 atoms.
2. **When is there a basis of eigenvectors?** 4 atoms.
3. **Which triangles can be reached?** 3 atoms.

<a id="annihilate"></a>

### Which polynomial equations does an operator satisfy?

After: [Why do all bases have the same size?](#dimension)

1. **Why does an operator satisfy its own polynomial?** 5 atoms.
2. **What do the powers of a nilpotent matrix show?** 5 atoms.
3. **When does one vector carry the whole operator?** 6 atoms.

<a id="canonical"></a>

### When are two operators the same up to a change of basis?

After: [Which polynomial equations does an operator satisfy?](#annihilate) · [Which lines and subspaces does an operator keep?](#invariant) · [What can be said when things are only compared?](logic.md#order-laws) · [What does linear algebra become when division is not allowed?](rings.md#pid-modules)

Together with: [Which operators have perpendicular eigenvectors?](#spectral)

1. **How do the factors of a polynomial split a space?** 3 atoms.
2. **What are the chains of a nilpotent operator?** 9 atoms.
3. **Is there a normal form over every field?** 5 atoms.
4. **Which operators have square roots?** *(bridge)* 2 atoms.

<a id="several"></a>

### When can several operators be made simple at once?

After: [Which operators have perpendicular eigenvectors?](#spectral)

1. **What do commuting operators share?** 4 atoms.
2. **How large can a commuting family be?** *(tangent)* 1 atoms.
   - *Missing, statement:* Schur's bound: a commutative algebra of $n \times n$ matrices has dimension at most $\lfloor n^2/4 \rfloor + 1$. The tangent asks for this number.

<a id="exponential"></a>

### What does it mean to take the exponential of an operator?

After: [When are two operators the same up to a change of basis?](#canonical) · [When does repeating a step lead to a solution?](analysis.md#contraction)

1. **How is a linear law of change solved?** 4 atoms.
2. **What do the powers of a matrix do in the long run?** 3 atoms.
   - *Missing, statement:* The Jordan–Chevalley parts of an operator and of its exponential correspond. Joins the exponential to normal forms.

## Lengths and angles

What an inner product adds: a nearest point, an adjoint, a spectrum.

<a id="nearest"></a>

### What is the nearest point of a subspace?

After: [What does a determinant measure?](#determinant) · [Why do all bases have the same size?](#dimension)

Together with: [Which operators have perpendicular eigenvectors?](#spectral)

1. **How is the shadow of a vector computed?** 7 atoms.
2. **What does Gram and Schmidt's procedure give?** 4 atoms.
3. **Which solution is best when none exists?** 2 atoms.

<a id="spectral"></a>

### Which operators have perpendicular eigenvectors?

After: [What is the nearest point of a subspace?](#nearest) · [What can be said when things are only compared?](logic.md#order-laws) · [When are two operators the same up to a change of basis?](#canonical) · [What does it cost to choose?](logic.md#choice) · [Why do all bases have the same size?](#dimension)

1. **What is the adjoint of an operator?** 7 atoms.
2. **Why has a symmetric matrix an orthonormal basis of eigenvectors?** 8 atoms.
3. **What does an orthogonal map look like?** 4 atoms.
4. **What is the square root of a positive operator?** 3 atoms.

<a id="svd"></a>

### What does a linear map do to the unit sphere?

After: [What goes wrong in infinitely many dimensions?](analysis.md#banach) · [Why do all bases have the same size?](#dimension) · [Which operators have perpendicular eigenvectors?](#spectral)

1. **Which axes does a map prefer?** 4 atoms.
2. **How well can a matrix be compressed?** 10 atoms.

<a id="perturb"></a>

### How far can eigenvalues move when a matrix moves?

After: [What is the nearest point of a subspace?](#nearest) · [Which operators have perpendicular eigenvectors?](#spectral) · [What does a matrix with positive entries do in the long run?](#positive-matrices)

1. **How does an extremal principle find an eigenvalue?** 4 atoms.
2. **Which diagonals can a symmetric matrix have?** 3 atoms.
3. **Where must the eigenvalues lie?** 4 atoms.

## Forms

Pairings without length: squares, signs and symplectic pairs.

<a id="quadratic"></a>

### When are two quadratic forms the same?

After: [Why do all bases have the same size?](#dimension)

1. **How is a form made diagonal?** 3 atoms.
2. **What do the signs of a real form mean?** 2 atoms.
3. **What are the forms over a finite field?** 3 atoms.

<a id="witt"></a>

### What remains of a form when its trivial planes are removed?

After: [When are two quadratic forms the same?](#quadratic)

1. **When may a part be cancelled?** 4 atoms.
   - *Missing, definition:* The Witt ring of a field. What is left becomes a ring, and the inquiry on fields needs it.
   - *Missing, statement:* Witt decomposition in characteristic other than $2$: every nondegenerate quadratic form is a sum of hyperbolic planes and an anisotropic form, unique up to isometry. Cancellation is in the library; the decomposition itself is not stated.

<a id="symplectic"></a>

### How does an alternating form pair off the vectors?

After: [When are two operators the same up to a change of basis?](#canonical) · [When are two quadratic forms the same?](#quadratic)

1. **Why are there only even dimensions?** 2 atoms.
2. **What do symplectic matrices preserve?** *(bridge)* 2 atoms.

<a id="form-symmetries"></a>

### What are the symmetries of a form made of?

After: [When are two quadratic forms the same?](#quadratic) · [What remains of a form when its trivial planes are removed?](#witt)

1. **How many mirrors does a symmetry need?** 4 atoms.
2. **What algebra does a quadratic form generate?** *(bridge)* 5 atoms.
   - Joins: [What algebra does a quadratic form generate?](algebra.md#clifford) · [What survives when circles may become lines?](geometry.md#circles)

## Several factors

Tensors, exterior powers and the space of subspaces.

<a id="tensors"></a>

### What does a bilinear map become when it is made linear?

After: [What does a homomorphism forget, and what does it keep?](groups.md#homs)

1. **What is a tensor?** 6 atoms.
   - *Missing, statement:* A basis of $V \otimes W$ from bases of the factors, and $\operatorname{Hom}(V, W) \cong V^* \otimes W$ in finite dimension. tensor/1,2 span and separate; the basis is not stated.
   - *Missing, example:* A tensor that is not simple, shown by rank, and the rank of the matrix multiplication tensor of $2\times2$ matrices is at most $7$. Joins tensors to Strassen's algorithm.

<a id="grassmann"></a>

### How can a whole subspace be written as one vector?

After: [What does a determinant measure?](#determinant)

1. **What does a product of vectors remember?** 3 atoms.
2. **How many lines meet four lines?** *(bridge)* 1 atoms.
   - Joins: [What do equations know about their solutions, and solutions about their equations?](geometry.md#varieties-dict)

<a id="tensor-symmetry"></a>

### How do the symmetries of a space act on its tensors?

1. **What do permutations of the factors see?** *(bridge)* 2 atoms.
   - Joins: [What do the representations of the symmetric groups count?](groups.md#symmetric-reps) · [Why do pairs of standard tableaux count permutations?](combinatorics.md#tableaux)
   - *Missing, construction:* Schur functors in characteristic $0$: from a partition and a vector space to a vector space, with dimensions by semistandard tableaux. The bridge uses them without a name.

## Inequalities and positivity

Linear algebra over an ordered field.

<a id="inequalities"></a>

### When does a system of linear inequalities have a solution?

1. **What certifies that there is none?** 3 atoms.
2. **What is the best value of a linear function?** 4 atoms.
3. **How often is a best value certified by a wall?** *(bridge)* 7 atoms.
   - Joins: [When must many convex sets share a point?](geometry.md#helly) · [How much can flow through a network?](combinatorics.md#network) · [When can everyone be matched?](combinatorics.md#matching-c) · [What goes wrong in infinitely many dimensions?](analysis.md#banach) · [How do many people decide?](combinatorics.md#together-c)

<a id="positive-matrices"></a>

### What does a matrix with positive entries do in the long run?

After: [When are two operators the same up to a change of basis?](#canonical)

1. **Why is there one dominant direction?** 3 atoms.
2. **When does a chain settle?** 5 atoms.
3. **What becomes of this when plus is maximum?** *(tangent)* 2 atoms.
4. **What does a chain of chances know as a matrix?** *(bridge)* 7 atoms.
   - Joins: [What does it mean to take the exponential of an operator?](#exponential) · [When does a random walk forget where it began?](probability.md#chains) · [What do the eigenvalues of a graph know?](combinatorics.md#spectra)

<a id="numerics"></a>

### What does rounding do to an answer?

After: [How fast can one walk downhill?](analysis.md#optimise) · [What does a linear map do to the unit sphere?](#svd)

1. **How are errors enlarged?** 2 atoms.
2. **How can eigenvalues be found at all?** 1 atoms.
3. **How is a large system solved by walking downhill?** 3 atoms.
   - *Missing, statement:* The QR iteration converges to triangular form for a matrix with eigenvalues of distinct absolute value. The library has the power method only.
