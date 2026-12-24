<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Linear algebra

A wheel. The hub is one map between two spaces; each spoke changes what one may choose: both bases, one basis, a length, a sign, an order.

## Spaces and maps

What a basis allows one to say, and what it hides.

<a id="basis"></a>

### What does a choice of basis let one say, and what does it hide?

1. **When does a family give every vector exactly one name?** 7 atoms.
2. **Why is there always a basis?** 7 atoms.
3. **What may a map do on a basis?** 6 atoms.
4. **What if the scalars cannot be divided?** 6 atoms.

<a id="dimension"></a>

### Why do all bases have the same size?

1. **How is one basis exchanged for another?** 5 atoms.
2. **What does equal dimension buy?** 5 atoms.
   - *Needs, traced:* [How is one basis exchanged for another?](#dimension)
   - *Missing, proof:* Two bases of an infinite-dimensional space have the same cardinality, by counting finite supports. coordinates and s/47 cover the finite case.

<a id="dual"></a>

### What do the linear measurements of a space know about it?

1. **Which basis measures a basis?** 5 atoms.
   - *Needs, traced:* [What may a map do on a basis?](#basis)
2. **Why does only the second dual come for free?** 6 atoms.
   - *Needs, traced:* [Which basis measures a basis?](#dual)
3. **What does a subspace become among the measurements?** 3 atoms.
   - *Needs, traced:* [What if the scalars cannot be divided?](#basis)
   - *Missing, statement:* Annihilators: $U \mapsto U^0$ reverses inclusion, $\dim U^0 = \dim V - \dim U$, $(U \cap W)^0 = U^0 + W^0$, $U^{00} = U$ in finite dimension. The reading's main theorem. The library has the kernel of the dual map only.
   - *Missing, refuted-claim:* Every infinite-dimensional space is isomorphic to its double dual by evaluation. The witness (cardinality of the dual) closes the reading.

## Elimination and rank

One procedure, and what stays the same while it runs.

<a id="elimination"></a>

### What does elimination decide?

Whether a system of linear equations over a field has a solution, and what all solutions are. Row operations do not change the solutions. Used to clear one column after another, they end in reduced row echelon form, and that form is the same whichever way one goes. It shows the rank. The rank with and without the right side decides whether there is a solution, and the rank says how many there are if there is one.

*What belongs here.* A reading belongs if it changes a matrix over a field by row operations and concludes something about equations or about the matrix. What rank says about maps, without a matrix, belongs with rank.

1. **How many solutions does a system of linear equations have?** **Exists:** `dev.lin.systems.how-many-solutions`. 7 atoms.
   - *Answer:* None, or as many as the system with right side zero. Over a field with $q$ elements that is $q^{n-r}$, with $n$ unknowns and rank $r$. If a system over any field has two solutions, it has the whole line through them.
   - *Opening:* Take three equations in five unknowns over the field with two elements. Averaged over the eight possible right sides there are four solutions, whatever the coefficients are.
   - *Afterwards the reader can* bring a matrix into reduced row echelon form, and say why the solutions stay the same
   - *Afterwards the reader can* describe all solutions from the free columns of the reduced form
   - *Afterwards the reader can* count solutions over a finite field from the rank
   - *Afterwards the reader can* find the average number of solutions without solving anything
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): The solution sets are cosets of the solutions for zero.
2. **What prevents a system from being solvable?** **Exists:** `dev.lin.systems.obstruction.no-solution`. 1 atoms.
   - *Answer:* One thing only: a combination of the equations that says $0 = 1$. If no combination does, there is a solution. Elimination finds one or the other. In terms of rank, the right side, added as a last column, brings one more pivot exactly when the reduced system contains such a row.
   - *Opening:* The equations $x + y = 1$ and $x + y = 2$ contradict each other, and subtracting shows it. In a system of a hundred equations nobody sees the contradiction. Must there be one that can be shown?
   - *Afterwards the reader can* prove that a system has no solution by exhibiting one combination
   - *Afterwards the reader can* decide solvability by comparing the rank of the matrix with that of the matrix and right side together
   - *Afterwards the reader can* show that the rank of the matrix alone does not decide it
   - *Needs* [How many solutions does a system of linear equations have?](#elimination): The reduced form, and that it has the same solutions.
3. **Why does every road lead to the same reduced matrix?** **Exists:** `dev.lin.pivot.unique.same-form`. 5 atoms.
   - *Answer:* Because the matrix in reduced row echelon form can be described without the road. Its rows are determined by the space that the rows span, and row operations do not change that space. So for a given shape the reduced matrices classify all matrices up to row operations.
   - *Opening:* Two people reduce, over the rationals, the matrix with rows $(1,2)$ and $(3,4)$. After one step one of them has the rows $(1,2)$ and $(0,-2)$, the other $(0,\frac23)$ and $(3,4)$. Must they agree in the end?
   - *Afterwards the reader can* prove uniqueness from the row space
   - *Afterwards the reader can* decide whether two matrices can be turned into one another by row operations
   - *Afterwards the reader can* replace a sequence of operations by one invertible matrix
   - *Needs* [How many solutions does a system of linear equations have?](#elimination): Reduction to that form.
4. **When is elimination a factorisation?** **Exists:** `dev.lin.pivot.lu.factorisation`. 9 atoms.
   - *Answer:* When no rows need to be exchanged. Then the steps collect into a lower triangular matrix $L$ with ones on the diagonal, and $A = LU$. For an invertible matrix this happens exactly when all its leading principal minors are nonzero. Taking the pivots out of $U$ gives $LDU$, with ones on the diagonals of $L$ and $U$, and these factors are unique. If rows must be exchanged, a permutation $P$ collects the exchanges and $PA = LU$, but there may be several such $P$.
   - *Opening:* To solve $Av = b$ for a thousand different $b$ one need not eliminate a thousand times. The steps can be written down once, as a matrix.
   - *Afterwards the reader can* find the $LU$ factorisation of an invertible matrix, or say from a minor why there is none
   - *Afterwards the reader can* collect row exchanges in a permutation matrix, moving the earlier multipliers along
   - *Afterwards the reader can* tell when the factors are unique
   - *Afterwards the reader can* compute a determinant from the pivots and the number of exchanges
   - *Needs* [How many solutions does a system of linear equations have?](#elimination): The steps that are collected.
   - *Helped by* [Why does every road lead to the same reduced matrix?](#elimination): A sequence of operations is one invertible matrix.
   - *Missing, statement:* An invertible square matrix over a field has a factorisation $A = LU$, with ones on the diagonal of $L$, exactly when all its leading principal minors are nonzero. The library defines the factorisation, shows one matrix without it, and proves uniqueness. It has no test for existence.
   - *Missing, statement:* For every invertible square matrix $A$ over a field there is a permutation matrix $P$ with $PA = LU$. The permutation need not be unique. It says what elimination with exchanges gives. The rows $(1,0)$ and $(1,1)$ in either order show that $P$ is not unique.

<a id="rank"></a>

### What is left of a map when both bases may be chosen?

1. **Why is the row rank the column rank?** 4 atoms.
   - *Needs, traced:* [What does equal dimension buy?](#dimension)
2. **How does rank behave under sums and products?** 3 atoms.
   - *Needs, traced:* [How is one basis exchanged for another?](#dimension) · [What does equal dimension buy?](#dimension)
3. **How is rank seen without choosing?** 3 atoms.
   - *Needs, traced:* [Why is there only one alternating volume?](#determinant) · [How many solutions does a system of linear equations have?](#elimination) · [Why is the row rank the column rank?](#rank)

<a id="determinant"></a>

### What does a determinant measure?

1. **Why is there only one alternating volume?** 9 atoms.
2. **How is a determinant computed cleverly?** 6 atoms.
   - *Needs, traced:* [Why is there only one alternating volume?](#determinant)
3. **What if all the signs are plus?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does Shannon promise?](probability.md#noisy) · [How are two tilings joined?](combinatorics.md#tilings)

## One operator

What an operator keeps, and the few numbers that name it.

<a id="invariant"></a>

### Which lines and subspaces does an operator keep?

1. **What does an eigenvalue depend on?** 7 atoms.
2. **When is there a basis of eigenvectors?** 4 atoms.
   - *Needs, traced:* [Why is there only one alternating volume?](#determinant)
3. **Which triangles can be reached?** 3 atoms.
   - *Needs, traced:* [Why is there only one alternating volume?](#determinant)

<a id="annihilate"></a>

### Which polynomial equations does an operator satisfy?

1. **Why does an operator satisfy its own polynomial?** 5 atoms.
2. **What do the powers of a nilpotent matrix show?** 5 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](#annihilate) · [What does equal dimension buy?](#dimension)
3. **When does one vector carry the whole operator?** 6 atoms.

<a id="canonical"></a>

### When are two operators the same up to a change of basis?

1. **How do the factors of a polynomial split a space?** 3 atoms.
   - *Needs, traced:* [When is there a basis of eigenvectors?](#invariant) · [What do many coprime ideals give?](rings.md#split-ring)
2. **What are the chains of a nilpotent operator?** 9 atoms.
3. **Is there a normal form over every field?** 5 atoms.
   - *Needs, traced:* [Which matrices are equivalent over the integers?](rings.md#pid-modules)
4. **Which operators have square roots?** *(bridge)* 2 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](#canonical) · [Is there a normal form over every field?](#canonical)

<a id="several"></a>

### When can several operators be made simple at once?

1. **What do commuting operators share?** 4 atoms.
   - *Needs, traced:* [What is the adjoint of an operator?](#spectral) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral)
2. **How large can a commuting family be?** *(tangent)* 1 atoms.
   - *Missing, statement:* Schur's bound: a commutative algebra of $n \times n$ matrices has dimension at most $\lfloor n^2/4 \rfloor + 1$. The tangent asks for this number.

<a id="exponential"></a>

### What does it mean to take the exponential of an operator?

1. **How is a linear law of change solved?** 4 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](#canonical)
   - *Missing, statement:* The Jordan–Chevalley parts of an operator and of its exponential correspond. Joins the exponential to normal forms.
2. **What do the powers of a matrix do in the long run?** 3 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](#canonical) · [When does a law of change fix the future?](analysis.md#contraction) · [How is a linear law of change solved?](#exponential) · [When is there a basis of eigenvectors?](#invariant)

## Lengths and angles

What an inner product adds: a nearest point, an adjoint, a spectrum.

<a id="nearest"></a>

### What is the nearest point of a subspace?

1. **How is the shadow of a vector computed?** 7 atoms.
   - *Needs, traced:* [What is the adjoint of an operator?](#spectral)
2. **What does Gram and Schmidt's procedure give?** 4 atoms.
   - *Needs, traced:* [Why is there only one alternating volume?](#determinant) · [How is the shadow of a vector computed?](#nearest) · [What is the adjoint of an operator?](#spectral) · [What is the square root of a positive operator?](#spectral) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral)
3. **Which solution is best when none exists?** 2 atoms.
   - *Needs, traced:* [How is the shadow of a vector computed?](#nearest) · [Which axes does a map prefer?](#svd)

<a id="spectral"></a>

### Which operators have perpendicular eigenvectors?

1. **What is the adjoint of an operator?** 7 atoms.
2. **Why has a symmetric matrix an orthonormal basis of eigenvectors?** 8 atoms.
   - *Needs, traced:* [What is the adjoint of an operator?](#spectral)
3. **What does an orthogonal map look like?** 4 atoms.
   - *Needs, traced:* [What may a map do on a basis?](#basis) · [Why are characters orthogonal?](groups.md#characters) · [What does equal dimension buy?](#dimension) · [How many invertible matrices are there?](groups.md#gl) · [How is the shadow of a vector computed?](#nearest) · [Which finite groups turn a sphere?](groups.md#rotations) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral)
4. **What is the square root of a positive operator?** 3 atoms.
   - *Needs, traced:* [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral)

<a id="svd"></a>

### What does a linear map do to the unit sphere?

1. **Which axes does a map prefer?** 4 atoms.
   - *Needs, traced:* [How is the shadow of a vector computed?](#nearest) · [How does an extremal principle find an eigenvalue?](#perturb) · [What is the square root of a positive operator?](#spectral)
2. **How well can a matrix be compressed?** 10 atoms.

<a id="perturb"></a>

### How far can eigenvalues move when a matrix moves?

1. **How does an extremal principle find an eigenvalue?** 4 atoms.
   - *Needs, traced:* [How is one basis exchanged for another?](#dimension) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral)
2. **Which diagonals can a symmetric matrix have?** 3 atoms.
3. **Where must the eigenvalues lie?** 4 atoms.
   - *Needs, traced:* [Why is there only one alternating volume?](#determinant) · [When does a chain settle?](#positive-matrices)

## Forms

Pairings without length: squares, signs and symplectic pairs.

<a id="quadratic"></a>

### When are two quadratic forms the same?

1. **How is a form made diagonal?** 3 atoms.
   - *Needs, traced:* [What does equal dimension buy?](#dimension)
2. **What do the signs of a real form mean?** 2 atoms.
   - *Needs, traced:* [How is one basis exchanged for another?](#dimension) · [How is a form made diagonal?](#quadratic)
3. **What are the forms over a finite field?** 3 atoms.
   - *Needs, traced:* [How is a form made diagonal?](#quadratic)

<a id="witt"></a>

### What remains of a form when its trivial planes are removed?

1. **When may a part be cancelled?** 4 atoms.
   - *Needs, traced:* [How is a form made diagonal?](#quadratic)
   - *Missing, definition:* The Witt ring of a field. What is left becomes a ring, and the inquiry on fields needs it.
   - *Missing, statement:* Witt decomposition in characteristic other than $2$: every nondegenerate quadratic form is a sum of hyperbolic planes and an anisotropic form, unique up to isometry. Cancellation is in the library; the decomposition itself is not stated.

<a id="symplectic"></a>

### How does an alternating form pair off the vectors?

1. **Why are there only even dimensions?** 2 atoms.
   - *Needs, traced:* [How is a form made diagonal?](#quadratic)
2. **What do symplectic matrices preserve?** *(bridge)* 2 atoms.
   - *Needs, traced:* [What are the chains of a nilpotent operator?](#canonical) · [Why are there only even dimensions?](#symplectic)

<a id="form-symmetries"></a>

### What are the symmetries of a form made of?

1. **How many mirrors does a symmetry need?** 4 atoms.
   - *Needs, traced:* [What does equal dimension buy?](#dimension) · [How many invertible matrices are there?](groups.md#gl) · [How is a form made diagonal?](#quadratic) · [When may a part be cancelled?](#witt)
2. **In which algebra does a vector square to its own length?** *(bridge)* 5 atoms.
   - Joins: [What algebra does a quadratic form generate?](algebra.md#clifford) · [What survives when circles may become lines?](geometry.md#circles)

## Several factors

Tensors, exterior powers and the space of subspaces.

<a id="tensors"></a>

### What does a bilinear map become when it is made linear?

1. **What is a tensor?** 6 atoms.
   - *Needs, traced:* [How well can a matrix be compressed?](#svd)
   - *Missing, statement:* A basis of $V \otimes W$ from bases of the factors, and $\operatorname{Hom}(V, W) \cong V^* \otimes W$ in finite dimension. tensor/1,2 span and separate; the basis is not stated.
   - *Missing, example:* A tensor that is not simple, shown by rank, and the rank of the matrix multiplication tensor of $2\times2$ matrices is at most $7$. Joins tensors to Strassen's algorithm.

<a id="grassmann"></a>

### How can a whole subspace be written as one vector?

1. **What does a product of vectors remember?** 3 atoms.
   - *Needs, traced:* [Why is there only one alternating volume?](#determinant)
2. **How many lines meet four lines?** *(bridge)* 1 atoms.
   - *Needs, traced:* [What does a product of vectors remember?](#grassmann)
   - Joins: [What do equations know about their solutions, and solutions about their equations?](geometry.md#varieties-dict)

<a id="tensor-symmetry"></a>

### How do the symmetries of a space act on its tensors?

1. **What do permutations of the factors see?** *(bridge)* 2 atoms.
   - *Needs, traced:* [What is the group algebra?](groups.md#complete-reducibility) · [Which matrices generate everything?](rings.md#semisimple)
   - Joins: [What do the representations of the symmetric groups count?](groups.md#symmetric-reps) · [Why do pairs of standard tableaux count permutations?](combinatorics.md#tableaux)
   - *Missing, construction:* Schur functors in characteristic $0$: from a partition and a vector space to a vector space, with dimensions by semistandard tableaux. The bridge uses them without a name.

## Inequalities and positivity

Linear algebra over an ordered field.

<a id="inequalities"></a>

### When does a system of linear inequalities have a solution?

1. **What certifies that there is none?** 3 atoms.
   - *Needs, traced:* [What do few points decide?](geometry.md#helly)
2. **What is the best value of a linear function?** 4 atoms.
   - *Needs, traced:* [What certifies that there is none?](#inequalities) · [What does a determinant do to volume?](analysis.md#measure)
3. **How often is a best value certified by a wall?** *(bridge)* 7 atoms.
   - *Needs, traced:* [What certifies that there is none?](#inequalities)
   - Joins: [When must many convex sets share a point?](geometry.md#helly) · [How much can flow through a network?](combinatorics.md#network) · [When can everyone be matched?](combinatorics.md#matching-c) · [What goes wrong in infinitely many dimensions?](analysis.md#banach) · [How do many people decide?](combinatorics.md#together-c)

<a id="positive-matrices"></a>

### What does a matrix with positive entries do in the long run?

1. **Why is there one dominant direction?** 3 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](#canonical) · [What can a turning number prove?](topology.md#loops-first)
2. **When does a chain settle?** 5 atoms.
3. **What becomes of this when plus is maximum?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What prevents a matching?](combinatorics.md#matching-c)
4. **What does a chain of chances know as a matrix?** *(bridge)* 7 atoms.
   - Joins: [What does it mean to take the exponential of an operator?](#exponential) · [When does a random walk forget where it began?](probability.md#chains) · [What do the eigenvalues of a graph know?](combinatorics.md#spectra)

<a id="numerics"></a>

### What does rounding do to an answer?

1. **How are errors enlarged?** 2 atoms.
   - *Needs, traced:* [Which axes does a map prefer?](#svd)
2. **How can eigenvalues be found at all?** 1 atoms.
   - *Needs, traced:* [What do the powers of a matrix do in the long run?](#exponential)
   - *Missing, statement:* The unshifted QR iteration for an invertible complex matrix whose eigenvalues have distinct absolute values, under the usual condition on the leading minors of the inverse eigenvector matrix: the entries below the diagonal tend to $0$ and the diagonal tends to the eigenvalues, while the entries above it may keep changing phase. The library has the power method only.
3. **How is a large system solved by walking downhill?** 3 atoms.
   - *Needs, traced:* [What does the slope promise?](analysis.md#optimise) · [Where should one sample a function?](analysis.md#orthogonal-polys)
