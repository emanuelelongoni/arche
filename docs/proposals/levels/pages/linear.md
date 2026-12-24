<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Linear algebra

A wheel. The hub is one map between two spaces; each spoke changes what one may choose: both bases, one basis, a length, a sign, an order.

## Spaces and maps

What a basis allows one to say, and what it hides.

<a id="adding-scaling"></a>

### What can be added and scaled?

Columns of numbers, functions, sequences with a linear rule, the solutions of an equation with right side zero, a larger field seen from a smaller one. In all of them the same few laws hold, and what is proved from the laws holds for all at once. Subspaces are the nonempty subsets closed under both operations. If a linear equation has a solution, all solutions are that one shifted by the subspace that solves the equation for zero, and any subspace can be made zero by passing to a quotient. A basis is not needed for any of this.

*What belongs here.* A reading belongs if it uses only the laws of a vector space, subspaces and linear maps, and neither bases nor dimension. Where an argument divides by a scalar it says so, because there modules over a ring part company with vector spaces.

1. **What do columns, functions and sequences have in common?** 4 atoms.
   - *Answer:* One can add them and scale them, and a few laws say how the two operations behave. Many examples are sets of functions with values in a field, or nonempty parts of such sets that are closed under both operations. The laws are strong: some commutative groups cannot be scaled by any field.
   - *Opening:* In $1,1,2,3,5,\ldots$ and in $2,1,3,4,7,\ldots$ each term is the sum of the two before it. Add the lists place by place: $3,2,5,7,12,\ldots$, and it is still true. Triple a list, and it is still true. What else can be added and multiplied by numbers in this way, and what can be proved about all such things at once?
   - *Afterwards the reader can* check the laws for functions, sequences and columns by looking at one place at a time
   - *Afterwards the reader can* derive $0v=0$ and $(-1)v=-v$ from the laws, and point to the one step in $rv=0$ that divides by $r$
   - *Afterwards the reader can* decide with one condition whether a subset is a subspace
   - *Afterwards the reader can* see a larger field as a space over a smaller one, and say what is lost
   - *Leads to* [What can be reached from a few vectors?](#adding-scaling): A subspace is closed. One asks how to close a set that is not.
   - *Leads to* [What if the scalars cannot be divided?](#basis): The rule that a product is zero only if a factor is zero is the first to fail when scalars have no inverses.
   - *For the writer:* What the definition is for: without the law $1v=v$ one could let every scalar give zero. The problem x.lin.spaces.unit-law shows what the law excludes: a part of the space on which every scalar gives zero. The other problem is x.lin.spaces.positive-numbers, the positive numbers with multiplication as addition. Facts from elsewhere that the page may use: what a field is, with $\mathbb Q$, $\mathbb R$, $\mathbb C$ and the integers modulo a prime as examples; what a commutative group is; functions between sets. Say once that $0$ stands for the scalar and for the vector. The formula for the Fibonacci numbers modulo 11 takes up the opening: with $4$ and $8$ in the place of the golden ratio nobody has to know square roots. The claim about groups makes a second small puzzle, best put as a question before its answer: the hours $0,1,2,3$ on a clock that starts again after 4, and the pairs of bits, are both commutative groups with four elements, and only one of them can be scaled by a field. Picture: these two groups, each with an arrow from $v$ to $v+v$. On the clock $1\to2\to0$, among the pairs of bits every arrow ends at $0$.
2. **What can be reached from a few vectors?** 3 atoms.
   - *Answer:* All finite combinations of them, and this is the smallest subspace that contains them. Two subspaces reach together the sums $u+w$. Such a sum shows its two parts exactly if the subspaces share only zero. The union is in general smaller, and it is a subspace only if one of the two contains the other.
   - *Opening:* Mix three lamps, one that shines red and green, one green and blue, one blue and red. Can one get pure red? With amounts from the rational numbers, where one may also take away, one can. Now let each colour be only on or off, and let a second lamp of the same colour switch it off again. Then the third lamp only repeats what the first two do together, and pure red is out of reach.
   - *Afterwards the reader can* decide whether a vector is a combination of given ones, and see the answer change with the field
   - *Afterwards the reader can* prove a statement about a span from the fact that it is the smallest subspace
   - *Afterwards the reader can* tell when a sum of two subspaces is direct
   - *Afterwards the reader can* give three lines for which intersection does not distribute over sums
   - *Needs* [What do columns, functions and sequences have in common?](#adding-scaling): Subspaces, and the test for them.
   - *Leads to* [When does a family give every vector exactly one name?](#basis): One asks not only whether a vector is reached but in how many ways.
   - *Leads to* [What does a set of elements generate?](groups.md#subgroups): The subgroup generated by a set is the smallest one too, and the same three rules hold. No theorem carries one over to the other. Both are cases of a closure operator.
   - *For the writer:* The idea of a closure is met here: a set is contained in its closure, a larger set has a larger closure, and closing twice adds nothing. Name it, and say that other subjects have their own. The tempting argument for the refuted claim treats a vector of a sum as if it lay in one of the summands, as a point of a union does. Problem: x.lin.spaces.even-odd, where one divides by 2 and learns what happens if one may not. Picture: the plane $x+y+z=0$ and the three columns, for the field with two elements as the cube with four marked corners.
3. **What does one solution of a linear equation tell about all the others?** 4 atoms.
   - *Answer:* Together with the kernel, everything. Two solutions differ by a solution for the right side zero, so the solutions are one of them shifted by the kernel. If the right side is not zero, no solution is singled out, and the set is a copy of the kernel that has lost its zero. This uses only that the map respects sums.
   - *Opening:* Double and add one, again and again: $0,1,3,7,15,\ldots$ Start elsewhere: $5,11,23,47,\ldots$ The two lists differ by $5,10,20,40,\ldots$, which is only doubled. Any two lists with this rule differ in this way, so one list is enough to find all. Take the simplest, one that does not change: $-1,-1,-1,\ldots$ What was used about the rule?
   - *Afterwards the reader can* find all solutions from one of them and from the kernel, for columns as well as for sequences
   - *Afterwards the reader can* decide from the kernel whether a linear map is injective
   - *Afterwards the reader can* add and compose linear maps, and show that the inverse of one is linear
   - *Afterwards the reader can* say why respecting sums is not enough for linearity over the complex numbers, and is enough over the rational numbers
   - *Needs* [What do columns, functions and sequences have in common?](#adding-scaling): Spaces of sequences and functions, and subspaces.
   - *Helped by* [Why are the fibres of an orbit map cosets?](groups.md#fibres): The same pattern for groups, where one element that does something gives all others by a coset.
   - *Leads to* [How many solutions does a system of linear equations have?](#elimination): For finitely many equations in finitely many unknowns there is a procedure that finds the one solution and the kernel.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): A solution set is a space of points without an origin, and one asks what can be done with points alone.
   - *For the writer:* A torsor is met here for the first time in this subject. Say only this: the kernel moves the solutions, exactly one of its vectors carries any solution to any other, and a set moved by a group in this way is called a torsor. The definition grp.actions.torsor is in the tree of groups, uses words this reader does not have, and is linked, not shown. The example of the opening comes directly after the theorem on solutions. The refuted claim breaks at the scalar $i$, which is not a sum of ones. That over $\mathbb R$ there are maps that respect sums and are not linear needs a basis of $\mathbb R$ over $\mathbb Q$ and is left to the reading on the existence of bases. Problems: x.lin.maps.survey, and the reader may be asked for all rational solutions of $a_{n+1}=3a_n+n$ with a first guess of the form $pn+q$. Picture: the plane with the kernel as a line through zero and the solution sets as its parallels, one marked point on each.
4. **How can a whole subspace be made zero?** 4 atoms.
   - *Answer:* Count two vectors as one if they differ by a vector of the subspace. The classes can again be added and scaled, and this works for subspaces only. A linear map from the quotient is a linear map from the space that is zero on the subspace, and a map whose kernel has been made zero is injective: $V/\ker T$ is a copy of the image. A complement, if there is one, is a copy of the quotient too, but it has to be chosen. That there always is one is shown with bases.
   - *Opening:* Look from very far away along the diagonal of a cube from $(0,0,0)$ to $(1,1,1)$. The eight corners give seven points, a hexagon with its centre. Points that differ by a multiple of $(1,1,1)$ look the same, so a whole line has become one point, zero. Can one still add what one sees?
   - *Afterwards the reader can* calculate with cosets, and say why a result does not depend on the vectors chosen
   - *Afterwards the reader can* define a map on a quotient by giving one on the space, and identify a quotient by finding a map with the right kernel
   - *Afterwards the reader can* write any shifted subspace as the solutions of one linear equation
   - *Afterwards the reader can* explain with a shear why there is no preferred complement
   - *Needs* [What does one solution of a linear equation tell about all the others?](#adding-scaling): Kernel and image, and solution sets as shifted kernels.
   - *Needs* [What can be reached from a few vectors?](#adding-scaling): Sums and complements.
   - *Helped by* [When do blocks multiply?](groups.md#quotient-group): The same construction for groups, where the subgroup must be normal.
   - *Leads to* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): In a ring one makes an ideal zero in the same way, and a theorem says what the maps out of the result are.
   - *Leads to* [How is one basis exchanged for another?](#dimension): The quotient has a dimension, and it is the difference.
   - *Leads to* [What does a subspace become among the measurements?](#dual): The functionals on a quotient are the functionals that vanish on the subspace.
   - *For the writer:* A universal property is met here: to know the maps out of the quotient is to know the quotient. State it in words before the letters $\bar T$ and $\pi$. The refuted claim is tempting because every two complements are isomorphic. The break is that an isomorphism between two copies does not choose one of them. The technique tech.factor-through-the-quotient is written for groups. Say it here for spaces: to define a linear map out of $V/W$, define one on $V$ and check that it is zero on $W$. Problem: x.lin.spaces.quotient-twice, whose point is to find a map and not to compare cosets. Picture: the cube from the corner, and beside it the plane with parallels that become points of a line, with two different lines across them as complements.

<a id="basis"></a>

### What does a choice of basis let one say, and what does it hide?

1. **When does a family give every vector exactly one name?** 7 atoms.
2. **Why is there always a basis?** 7 atoms.
3. **What may a map do on a basis?** 6 atoms.
4. **What if the scalars cannot be divided?** 6 atoms.

<a id="dimension"></a>

### Why do all bases have the same size?

1. **How is one basis exchanged for another?** 5 atoms.
2. **What does equal dimension buy?** 6 atoms.
   - *Needs, traced:* [How is one basis exchanged for another?](#dimension)

<a id="dual"></a>

### What do the linear measurements of a space know about it?

1. **Which basis measures a basis?** 5 atoms.
   - *Needs, traced:* [What may a map do on a basis?](#basis)
2. **Why does only the second dual come for free?** 6 atoms.
   - *Needs, traced:* [Which basis measures a basis?](#dual)
3. **What does a subspace become among the measurements?** 5 atoms.
   - *Needs, traced:* [What if the scalars cannot be divided?](#basis) · [How is one basis exchanged for another?](#dimension)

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
2. **How large can a commuting family be?** *(tangent)* 2 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin) · [What does a subspace become among the measurements?](#dual) · [How is rank seen without choosing?](#rank) · [What do commuting operators share?](#several)

<a id="exponential"></a>

### What does it mean to take the exponential of an operator?

1. **How is a linear law of change solved?** 5 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](#canonical)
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

1. **When may a part be cancelled?** 6 atoms.
   - *Needs, traced:* [How is a form made diagonal?](#quadratic)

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

1. **What is a tensor?** 7 atoms.
   - *Needs, traced:* [How well can a matrix be compressed?](#svd)

<a id="grassmann"></a>

### How can a whole subspace be written as one vector?

1. **What does a product of vectors remember?** 3 atoms.
   - *Needs, traced:* [Why is there only one alternating volume?](#determinant)
2. **How many lines meet four lines?** *(bridge)* 1 atoms.
   - *Needs, traced:* [What does a product of vectors remember?](#grassmann)
   - Joins: [What do equations know about their solutions, and solutions about their equations?](geometry.md#varieties-dict)

<a id="tensor-symmetry"></a>

### How do the symmetries of a space act on its tensors?

1. **What do permutations of the factors see?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](groups.md#characters) · [What is the group algebra?](groups.md#complete-reducibility) · [When is there a basis of eigenvectors?](#invariant) · [Which matrices generate everything?](rings.md#semisimple) · [How are their characters computed?](groups.md#symmetric-reps) · [Where do the irreducible ones live?](groups.md#symmetric-reps) · [How many tableaux are there?](combinatorics.md#tableaux)
   - Joins: [What do the representations of the symmetric groups count?](groups.md#symmetric-reps) · [Why do pairs of standard tableaux count permutations?](combinatorics.md#tableaux)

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
2. **How can eigenvalues be found at all?** 2 atoms.
   - *Needs, traced:* [What do the powers of a matrix do in the long run?](#exponential) · [When is there a basis of eigenvectors?](#invariant) · [How is the shadow of a vector computed?](#nearest)
3. **How is a large system solved by walking downhill?** 3 atoms.
   - *Needs, traced:* [What does the slope promise?](analysis.md#optimise) · [Where should one sample a function?](analysis.md#orthogonal-polys)
