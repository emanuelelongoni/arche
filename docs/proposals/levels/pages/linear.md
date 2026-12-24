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
   - *Needs, traced:* [What does a determinant say where one cannot divide?](#determinant) · [How many solutions does a system of linear equations have?](#elimination) · [Why is the row rank the column rank?](#rank)

<a id="determinant"></a>

### What does a determinant measure?

By how much a linear map multiplies volume, with a sign. In a space of dimension $n$ a volume gives a number to every $n$ vectors, is linear in each and is zero when two agree. All volumes are multiples of one. So a map from the space to itself changes all of them by the same factor, whatever basis is used, and this factor is its determinant. Apart from the theorem on slides, nothing here divides, so it holds over every commutative ring. There one sees apart what a field confuses: a determinant that is not zero, one that kills nothing, and one that can be inverted.

*What belongs here.* A reading belongs if it treats the determinant as an alternating function or as a factor of volume, or computes it by these rules. Exterior powers, which hold the volumes of smaller lists of vectors, belong with grassmann. The measure of sets in real space belongs with measure, and the roots of $\det(t-A)$ with invariant.

1. **Why must an area have a sign?** 1 atoms.
   - *Answer:* Because areas over a common side are to be added. Then a side and its opposite must enclose areas that cancel. Two rules, that stretching a side stretches the area and that sliding a side along the other changes nothing, already force the area to be additive and fix it up to one factor. The next page does the same for $n$ vectors in $n$ dimensions.
   - *Opening:* On the unit side $(1,0)$ stand two unit squares, one with the side $(0,1)$ and one with the side $(0,-1)$. The sides add up to zero. If areas add up as the sides do, one of the squares has the area $-1$.
   - *Afterwards the reader can* turn a parallelogram into a rectangle by slides and read off its area, with the sign
   - *Afterwards the reader can* derive the formula $ad-bc$ from stretching and sliding
   - *Afterwards the reader can* explain why a volume is defined by the value zero for equal vectors and not by the change of sign
   - *Helped by* [How many solutions does a system of linear equations have?](#elimination): Slides and exchanges are the steps of elimination.
   - *Leads to* [What does a determinant do to volume?](analysis.md#measure): There the area of a set in the plane is defined by covering it with boxes, and the theorem that a linear map multiplies it by the size of the determinant joins the two meanings.
   - *For the writer:* The picture is a parallelogram that slides into a rectangle in two steps, beside two squares on either side of one line. The page stays with two vectors in a plane over a field and uses only coordinates in a basis. Problem: which functions obey sliding and, in place of stretching, $D(cv,w)=|c|D(v,w)=D(v,cw)$ in the real plane?
2. **Why are all volumes multiples of one?** 5 atoms.
   - *Answer:* Expand all vectors in a basis. Every term in which a basis vector is repeated is zero, and the others differ from each other by exchanges. So the value at one basis decides all values, and the sum over permutations is what remains of the expansion. Stretching and sliding are again enough to force all this over a field. A list of more than $n$ vectors leaves no term at all, and therefore two finite bases have the same size, over any commutative ring in which $1\ne0$.
   - *Opening:* Multiply out a volume of three vectors in space, each a combination of three basis vectors. There are 27 terms. Which of them can be different from zero?
   - *Afterwards the reader can* find the formula with the sum over permutations by expanding, instead of remembering it
   - *Afterwards the reader can* prove that two functions of matrices are equal by checking that both are volumes and agree at one basis
   - *Afterwards the reader can* split a determinant along a block of zeros, and read off the determinant of a triangular matrix
   - *Afterwards the reader can* prove without dividing that a surjective linear map cannot raise the number of basis vectors
   - *Needs* [Why must an area have a sign?](#determinant): Two vectors in a plane, where every step can be drawn.
   - *Needs* [What is the sign?](groups.md#cycles): Every permutation is a product of exchanges, and the parity of their number is always the same.
   - *Leads to* [What does a product know of its factors?](categories.md#uniqueness): Again something is described by a property that leaves one choice free, here a factor and there an isomorphism.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): A unit of volume is chosen as an origin is chosen. The quotient of two volumes needs no choice.
   - *For the writer:* The picture shows the 27 terms as cells of a cube, with the six that survive. That the sum over permutations is itself alternating is step 2 of the proof and must not be skipped, since otherwise there might be no volume except zero. The page meets a commutative ring and a module. Say first that a module is a vector space whose numbers come from a ring, that it need not have a basis, and that only modules with a finite basis occur here. Lane w6 defines both words. The theorem on shears compares two functions that obey the same rules, which spares all bookkeeping of signs. It uses that more than $k$ combinations of $k$ vectors are dependent (lane l1).
3. **What does a linear map do to every volume?** 3 atoms.
   - *Answer:* It multiplies all of them by one number, the determinant of the map. The number can be computed in any basis, because its description mentions none. Two maps in a row multiply their numbers. If the map is applied to one vector at a time and the results are added, the factor is the trace. A map between two different spaces of the same dimension has a determinant only after a unit of volume was chosen in each.
   - *Opening:* Multiplying by $3+\sqrt2$ is a linear map of the numbers $a+b\sqrt2$ with rational $a$ and $b$. In the basis $1,\sqrt2$ and in the basis $1,1+\sqrt2$ it has different matrices. Both have the determinant 7.
   - *Afterwards the reader can* find the determinant and the trace of a map that is given without a matrix
   - *Afterwards the reader can* prove that determinant and trace do not depend on the basis, without a formula for a change of basis
   - *Afterwards the reader can* prove that determinants are multiplied, by looking at volumes
   - *Needs* [Why are all volumes multiples of one?](#determinant): All volumes are multiples of one.
   - *Leads to* [How is a linear law of change solved?](#exponential): A theorem joins the two numbers. When a linear law moves space, the trace is the rate at which volume grows and the determinant is the factor reached.
   - *Leads to* [How many ideals have a given norm?](numbers.md#zeta-fields): The determinant of multiplication by a number is its norm, and its size counts remainders.
   - *Leads to* [What does a determinant do to volume?](analysis.md#measure): The factor for sets of real space is the absolute value.
   - *For the writer:* The picture shows one map acting on three different parallelograms, each with its area before and after. The rule for matrices is the rule for maps, read in one basis. Say this in a line and do not prove both at length.
4. **What does a determinant say where one cannot divide?** 5 atoms.
   - *Answer:* Put the right side of a system in the place of one column. The new determinant is the unknown of that column times the old one. No division is needed until the last step. So a square matrix over a commutative ring can be inverted exactly when its determinant can, and it sends some nonzero column to zero exactly when something that is not zero, multiplied with the determinant, gives zero. Over a field exactly one of the two happens. Over the integers it may be neither.
   - *Opening:* The matrix with the rows $(3,1)$ and $(1,2)$ has the determinant 5. Over the rational numbers it can be inverted. Over the integers it reaches one column in five. Modulo 5 it sends $(1,2)$ to zero, and modulo 7 it can be inverted again.
   - *Afterwards the reader can* solve a system by Cramer's rule and say over which rings the answer makes sense
   - *Afterwards the reader can* invert a matrix modulo $m$, or find a column that is sent to zero
   - *Afterwards the reader can* decide with a volume whether vectors form a basis, and whether two real bases have the same orientation
   - *Afterwards the reader can* prove that a surjective map of $R^n$ to itself is injective, and give an injective one that is not surjective
   - *Needs* [Why are all volumes multiples of one?](#determinant): Linearity in one column, zero for two equal columns, and blocks of zeros.
   - *Needs* [What does a linear map do to every volume?](#determinant): The determinant of a product.
   - *Helped by* [What can one do with points when none of them is zero?](geometry.md#affine): Points without an origin are met there. The volumes that are not zero at bases are another case.
   - *Leads to* [How does a matrix describe an abelian group?](groups.md#fg-abelian): If the determinant of an integer matrix is not zero, its size counts the classes of integer columns, where two columns are in one class when their difference is reached.
   - *Leads to* [Why does an operator satisfy its own polynomial?](#annihilate): The adjugate of $t-A$ proves that a matrix satisfies its own polynomial.
   - *For the writer:* The picture is the grid of integer points with the points that are reached. The proof of lin.volume.kernel is the longest of the inquiry. Do it first for size two, where the row $(a,b)$ gives the column $(-b,a)$. Commutativity is used throughout. Say so, and do not claim anything about other rings. The idea of a torsor is met here, and the page explains it: any two volumes that are not zero at bases differ by exactly one invertible factor, and none is preferred. Problem x.lin.volume.neighbours belongs here.
5. **How is a determinant computed cleverly?** 4 atoms.
   - *Answer:* Hardly ever from the sum over permutations, which has $n!$ terms. Over a field, slides and exchanges bring a matrix to triangular form, where the product of the diagonal is the answer. If both sides of a supposed formula are volumes, it is enough to compare them at one basis. If both are polynomials of the same degree and all factors of one divide the other, it is enough to compare one coefficient.
   - *Opening:* A matrix of size 20 has more than two million million million permutations. A computer that adds a thousand million terms in a second would need about 77 years. Elimination needs less than three thousand multiplications and divisions.
   - *Afterwards the reader can* compute a determinant by slides, and count the exchanges
   - *Afterwards the reader can* use the determinant of Vandermonde to prove that a polynomial of degree less than $n$ over a field is known by its values at $n$ different points
   - *Afterwards the reader can* pass from a determinant of size $m$ to one of size $n$ when a product is taken in the other order
   - *Needs* [Why are all volumes multiples of one?](#determinant): Slides, and blocks of zeros.
   - *Needs* [What does a linear map do to every volume?](#determinant): Products, and comparing two volumes at one basis.
   - *Needs* [What does a determinant say where one cannot divide?](#determinant): The adjugate matrix, for changing one column.
   - *Leads to* [What does electricity know about spanning trees?](combinatorics.md#spectra): The formula of Cauchy and Binet turns a determinant into a count of spanning trees.
   - *Leads to* [Which triangles can be reached?](#invariant): A block of zeros is an invariant subspace seen in a matrix.
   - *For the writer:* The picture shows an $m$ by $n$ matrix with one of its choices of $m$ columns marked. The formula of Cauchy and Binet for $m>n$ says that the determinant is zero, which is lin.volume.size once more. The proof of the determinant of Vandermonde by division needs unique factorisation of polynomials. The page takes the other proof and mentions this one. Interpolation is proved on the page: the matrix that sends coefficients to values is the matrix of Vandermonde.
6. **What if all the signs are plus?** *(tangent)* 2 atoms.
   - *Answer:* The sum is called the permanent. It counts the ways to pair two sets along allowed pairs, and it is still linear in each column but not zero for two equal columns. So it is not multiplied when matrices are, and slides can change it. For some patterns one can put factors such as $1$ and $i$ on the entries, so that a determinant counts all the same.
   - *Opening:* Three people and three tasks, and a list of who can do what. In how many ways can the tasks be given out? The answer is the formula for a determinant with every minus sign changed to plus.
   - *Afterwards the reader can* count perfect matchings of a small bipartite graph with a permanent
   - *Afterwards the reader can* say which step of the proofs about determinants fails when the signs are gone
   - *Needs* [Why are all volumes multiples of one?](#determinant): The sum over permutations.
   - *Helped by* [What does a linear map do to every volume?](#determinant): The rule for products, which fails here.
   - *Leads to* [What does electricity know about spanning trees?](combinatorics.md#spectra): Another count of parts of a graph, where the signs do help.
   - *For the writer:* The page explains domino tilings of a board coloured in two colours, and what a bipartite graph is. It tells that no fast way to compute permanents is known. It quotes this and proves nothing about it.

## One operator

What an operator keeps, and the few numbers that name it.

<a id="invariant"></a>

### Which lines and subspaces does an operator keep?

An operator is a linear map from a space to itself, so it can be repeated. A line that it keeps shows it at its simplest: there the operator is multiplication by a number, the eigenvalue. In finite dimension the eigenvalues are the roots of one polynomial, so how many there are depends on the field. A subspace that is kept cuts the operator into two smaller ones, and in the matrix it appears as a block of zeros. If enough lines are kept, the operator has a diagonal matrix. If the polynomial at least splits into factors of degree one, the matrix can be made triangular.

*What belongs here.* A reading belongs if it is about subspaces that one operator maps into themselves, and lines above all. Polynomials that vanish at the operator belong with annihilate, the forms that remain when there are too few eigenvectors with canonical, several operators at once with several, and perpendicular eigenvectors with spectral.

1. **Which lines does a map keep?** 2 atoms.
   - *Answer:* Those of the vectors that the map only multiplies by a number. To find them, look for the numbers first. In finite dimension a number is an eigenvalue exactly when subtracting it from the operator destroys invertibility, and the determinant turns this into a polynomial equation. Eigenvectors for different numbers are independent, so there are at most as many numbers as the dimension.
   - *Opening:* A map of the plane doubles the vector $(1,-2)$ and multiplies $(1,1)$ by 5. Where does it send $(1,0)$? And where does the map end after it is applied ten times? Both answers are quick once $(1,0)$ is written with the two given vectors.
   - *Afterwards the reader can* find the eigenvalues and eigenvectors of a small matrix, and use them to compute its powers
   - *Afterwards the reader can* pass between the four ways to say that a number is an eigenvalue, and say which of them need finite dimension
   - *Afterwards the reader can* prove that eigenvectors for different eigenvalues are independent
   - *Afterwards the reader can* explain why the eigenvalues of two maps cannot be added
   - *Needs* [What does a determinant say where one cannot divide?](#determinant): A matrix over a field is invertible exactly when its determinant is not zero.
   - *Needs* [What does a linear map do to every volume?](#determinant): The determinant of a product, and why it does not depend on the basis.
   - *Leads to* [What does a prime see of a group action?](groups.md#fixed-points): Only alike. There a group acts and points stay where they are. Here one map is repeated and a line stays, while its points may move along it.
   - *Leads to* [Why is there one dominant direction?](#positive-matrices): If all entries are positive, one of the lines attracts almost every vector.
   - *Leads to* [What do the powers of a matrix do in the long run?](#exponential): Along an eigenvector the powers of a matrix are the powers of a number.
   - *For the writer:* The picture shows the plane with the two lines of the example, a vector, its two parts along the lines, and the image of each part. The definition of the characteristic polynomial is shown up to the minimal polynomial, which waits for the fourth page. A line says what the trace is, what monic means, and that determinants of matrices with polynomials as entries follow the same rules, as the pages on volume prove for every commutative ring. The definition of an invariant subspace is shown here for lines only.
2. **What does an eigenvalue depend on?** 5 atoms.
   - *Answer:* Not on the basis, but on the field. A quarter turn of the plane keeps no real line and two complex ones. If every polynomial of degree at least 1 has a root in the field, every operator on a nonzero space of finite dimension has an eigenvalue. Over the real numbers such an operator keeps a line or a plane, and always a line if the dimension is odd. In infinite dimension there may be no line and no plane that is kept, whatever the field.
   - *Opening:* Turn the plane by a right angle. No line stays where it was. Now read the same matrix with complex numbers. The vector $(1,i)$ is sent to $i$ times itself.
   - *Afterwards the reader can* find the eigenvalues of one matrix over several fields
   - *Afterwards the reader can* prove without determinants that a complex operator in finite dimension has an eigenvalue
   - *Afterwards the reader can* find a real invariant plane from a complex eigenvector
   - *Afterwards the reader can* give an operator on a complex vector space that has no eigenvalue, and say where the proof breaks for it
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvalues are the roots of the characteristic polynomial.
   - *Helped by* [What does a circle know about its inside?](analysis.md#holomorphic): Why every complex polynomial has a root. Here this is used.
   - *Leads to* [Why are characters orthogonal?](groups.md#characters): Schur's lemma there rests on the one fact that a complex operator in finite dimension has an eigenvalue.
   - *Leads to* [Why does an operator satisfy its own polynomial?](#annihilate): The first relation among $v,Tv,T^2v,\ldots$ becomes a tool of its own.
   - *For the writer:* The page takes the proof that looks for the first relation, because it needs no determinant. The other proof is one line once the four ways to recognise an eigenvalue are known. The picture shows the quarter turn acting on real lines, none of which returns. The statement on $AB$ and $BA$ is here because it says that the two products have the same eigenvalues. The page must say why the two products need not be similar: $A$ and $B$ with $AB=0$ and $BA\ne0$.
3. **What does a kept subspace look like in the matrix?** 1 atoms.
   - *Answer:* Like a block of zeros. Begin a basis with a basis of the subspace. Then the first columns have zeros below, one diagonal block shows what the operator does inside the subspace, and the other shows what it does to the quotient. Determinants and characteristic polynomials are multiplied. But the operator is not known from its two parts, and a kept subspace need not have a second one beside it.
   - *Opening:* Slide a square sideways along its base, so that $(x,y)$ goes to $(x+y,y)$. The base line is kept. Is there a second line through the origin that is kept?
   - *Afterwards the reader can* find an invariant subspace from zeros in a matrix, and bring a matrix to block form
   - *Afterwards the reader can* compute the characteristic polynomial from the subspace and the quotient
   - *Afterwards the reader can* give an invariant subspace that has no invariant complement
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvalues, and the characteristic polynomial of an operator.
   - *Needs* [Why are all volumes multiples of one?](#determinant): The determinant of a matrix with a block of zeros.
   - *Leads to* [What is a complement?](groups.md#complements): The same question for groups, and only alike. There a normal subgroup may have no complement either.
   - *Leads to* [When does one vector carry the whole operator?](#annihilate): Subspaces that are kept are the submodules of a module over polynomials. The shear shows a module that is not a sum of smaller ones.
   - *For the writer:* The page recalls the quotient space and shows the second half of the definition of an invariant subspace, with the two smaller operators. It says that the shear and the identity have the same two parts. The dimension of the quotient is lin.dimension.quotient. The picture shows the matrix with its four blocks beside the subspace and the quotient drawn as a family of parallel lines. The idea of a quotient was met before and is used here: the operator acts on the parallel lines because it maps the subspace into itself. The example of differentiation contains spaces of infinite dimension, where there is no characteristic polynomial. Say so.
4. **When is there a basis of eigenvectors?** 3 atoms.
   - *Answer:* Each eigenvalue has a space of eigenvectors, and its dimension is at most the multiplicity of the root. There is a basis of eigenvectors exactly when the polynomial has all its roots in the field and every one of these dimensions is as large as possible. It is enough that some product of different factors of degree one vanishes at the operator. So over the complex numbers every operator of finite order has such a basis.
   - *Opening:* Transposing is a linear map on the square matrices of one size, and doing it twice changes nothing. Every real matrix is the sum of a symmetric one and one that changes its sign. So two eigenspaces fill the whole space. What happens to this argument in characteristic two?
   - *Afterwards the reader can* decide whether a matrix has a basis of eigenvectors over a given field
   - *Afterwards the reader can* find eigenspaces without a determinant when the operator satisfies a simple equation
   - *Afterwards the reader can* prove that the geometric multiplicity is never larger than the algebraic one
   - *Needs* [What does a kept subspace look like in the matrix?](#invariant): An invariant subspace gives a factor of the characteristic polynomial.
   - *Needs* [What does an eigenvalue depend on?](#invariant): The field decides which roots there are.
   - *Leads to* [What do characters count?](groups.md#characters): Every element of a finite group acts on complex vectors by an operator of finite order. So its trace is a sum of roots of unity.
   - *Leads to* [How do the factors of a polynomial split a space?](#canonical): What remains when the polynomial has a repeated factor.
   - *For the writer:* The picture shows the four parts of a two by two matrix sorted into the symmetric and the antisymmetric part. The minimal polynomial is explained here for the first time. A polynomial of an operator has the matrix that one gets by putting in the matrix of the operator, so the minimal polynomial does not depend on the basis. The page explains characteristic two, finite order and roots of unity in a line each. Both problems of the inquiry belong here, x.lin.invariant.transpose and x.lin.invariant.all-ones. The matrix of ones is where the characteristic of the field decides.
5. **Which triangles can be reached?** 3 atoms.
   - *Answer:* A triangular matrix says that the operator keeps a line, a plane that contains it, and so on up to the whole space. Such a chain exists exactly when the characteristic polynomial splits into factors of degree one. The diagonal then lists the eigenvalues, each as often as it is a root. So the trace is their sum and the determinant their product. Over the complex numbers every operator in finite dimension has such a chain.
   - *Opening:* A matrix with zeros below the diagonal shows its eigenvalues at once. Can every matrix be brought to this form by a change of basis? The quarter turn cannot, over the real numbers.
   - *Afterwards the reader can* read a chain of invariant subspaces from a triangular matrix, and find such a basis step by step
   - *Afterwards the reader can* find the sum of the $k$-th powers of the eigenvalues, each taken as often as it is a root, from a trace
   - *Afterwards the reader can* prove that a triangular matrix satisfies its own characteristic polynomial
   - *Needs* [What does a kept subspace look like in the matrix?](#invariant): The operator on the quotient, where the next step is made.
   - *Needs* [What does an eigenvalue depend on?](#invariant): An eigenvalue exists as soon as the polynomial has a root.
   - *Leads to* [Why does an operator satisfy its own polynomial?](#annihilate): The statement on triangular matrices contains a product of factors that is zero, and with it proves the theorem of Cayley and Hamilton over the complex numbers.
   - *Leads to* [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral): With lengths, the basis can be chosen orthonormal, and for a real symmetric matrix the triangle is then diagonal.
   - *For the writer:* The picture shows a point on a line on a plane, each mapped into itself. The page says what upper triangular means. Prove that a chain exists only if the polynomial splits: the diagonal entries are its roots, and they lie in the field. Problem: which matrices over the field with two elements can be made triangular?

<a id="annihilate"></a>

### Which polynomial equations does an operator satisfy?

An operator can be put into a polynomial, and in finite dimension some nonzero polynomial gives zero. All such polynomials are multiples of one, the minimal polynomial. Its roots are the eigenvalues, and its constant term decides whether there is an inverse. The characteristic polynomial is one of these multiples. If polynomials are read as scalars, the space with its operator becomes a module, and one vector may be enough to generate it.

*What belongs here.* A reading belongs if it draws conclusions from an equation $f(T)=0$, or finds one. Splitting the space by the factors of the polynomial, and normal forms, belong with canonical. Modules over other principal ideal domains belong with pid-modules. Power series of an operator belong with exponential.

1. **What does one equation tell about an operator?** 1 atoms.
   - *Answer:* Which numbers can be eigenvalues, and how to write the inverse. An equation means $f(T)=0$ with a nonzero polynomial $f$. If it holds, every eigenvalue is a root of $f$. If the constant term of $f$ is not zero, solving the equation for it gives the inverse as a polynomial in $T$. If $T$ has an equation, it has a smallest one, all others are multiples of it, and all of its roots in the field are eigenvalues. In finite dimension there is always an equation. In infinite dimension there may be none, even if each vector has one of its own.
   - *Opening:* An operator satisfies $T^2=T+1$. What is its inverse? What can its eigenvalues be? Nothing else about it is known, not even the space.
   - *Afterwards the reader can* find the inverse and all possible eigenvalues from an equation
   - *Afterwards the reader can* prove that a polynomial vanishes at an operator exactly when the minimal polynomial divides it
   - *Afterwards the reader can* describe all operators with $T^2=T$, in any dimension
   - *Afterwards the reader can* give an operator without an equation, and one for which each vector has an equation and the operator has none
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvalues and eigenvectors.
   - *Helped by* [When is there a basis of eigenvectors?](#invariant): The minimal polynomial is met there for a matrix.
   - *Leads to* [Is there a field where nothing is missing?](fields.md#adjoin): The same division by a smallest polynomial describes a number that satisfies an equation over a smaller field. A theorem joins the two, since multiplication by the number is an operator.
   - *Leads to* [Why does an operator satisfy its own polynomial?](#annihilate): An equation that can be written down without searching.
   - *For the writer:* The picture shows a projection of the plane onto a line along another line, with one vector and its two parts. The page says in a line that polynomials in one operator commute with each other, since everything rests on that. It recalls the trace, and has one paragraph on dividing polynomials: division with remainder, irreducible and coprime polynomials, and unique factorisation, beside the same facts on whole numbers. The minimal polynomial of a matrix is that of the operator $x\mapsto Ax$.
2. **Why does an operator satisfy its own polynomial?** 2 atoms.
   - *Answer:* Because $\chi_A(t)$ times the identity is a multiple of $tI-A$, if polynomials with matrices as coefficients are allowed. The other factor is the adjugate. Comparing coefficients and adding up makes everything cancel in pairs. This works over every commutative ring. Over a field it follows that the minimal polynomial has at most the degree $n$, and it has the same irreducible factors as the characteristic polynomial. One must not put the matrix for the variable inside the determinant.
   - *Opening:* For a two by two matrix, compute $A^2-(a+d)A+(ad-bc)I$. All four entries are zero, whatever the numbers were. The quick reason, that $\det(A\cdot I-A)=\det 0=0$, is wrong.
   - *Afterwards the reader can* use the characteristic polynomial to compute high powers and the inverse of a matrix
   - *Afterwards the reader can* say what is wrong with putting the matrix into the determinant, and give a function for which the same words prove something false
   - *Afterwards the reader can* find the minimal polynomial by testing the products of the factors of the characteristic polynomial
   - *Afterwards the reader can* bound the number of different powers of a matrix over a finite field
   - *Needs* [What does one equation tell about an operator?](#annihilate): The minimal polynomial and what it says.
   - *Needs* [What does a determinant say where one cannot divide?](#determinant): The adjugate, and determinants over a commutative ring.
   - *Leads to* [How do the factors of a polynomial split a space?](#canonical): Different irreducible factors cut the space into pieces.
   - *Leads to* [Why are the units modulo a prime cyclic?](groups.md#cyclic): The powers of an invertible matrix over a finite field form a cyclic group, and the problem of this page bounds its order.
   - *For the writer:* The picture shows the $n+1$ equations between coefficients, one below the other, with the terms that cancel joined by lines. The page mentions the proof over the complex numbers by triangular matrices, which was met with the triangles. Problem x.lin.annihilate.finite-field belongs here.
3. **What do the powers of a nilpotent matrix show?** 3 atoms.
   - *Answer:* Nilpotent means that some power is zero. Then the power $n$ is already zero, the characteristic polynomial is $t^n$, and zero is the only eigenvalue if the space is not zero. In characteristic zero the traces of the first $n$ powers are zero only for nilpotent matrices. The trace also shows that no two matrices of size at least 1 have $AB-BA=I$ in characteristic zero, while differentiation and multiplication by $x$ satisfy this equation in infinite dimension.
   - *Opening:* A matrix of size 2 has its hundredth power equal to zero. Must its square be zero? And what if its entries are remainders modulo 4?
   - *Afterwards the reader can* decide whether a matrix is nilpotent, by its characteristic polynomial or by traces
   - *Afterwards the reader can* give a matrix that is not nilpotent although all its powers have trace zero, over a field of characteristic $p$
   - *Afterwards the reader can* prove that the identity of size at least 1 is not a commutator of matrices in characteristic zero, and give two operators for which it is
   - *Needs* [Why does an operator satisfy its own polynomial?](#annihilate): The two polynomials have the same irreducible factors.
   - *Needs* [What does a kept subspace look like in the matrix?](#invariant): The trace is the sum over two parts of the space.
   - *Leads to* [What are the chains of a nilpotent operator?](#canonical): The ranks of the powers describe a nilpotent operator completely.
   - *Leads to* [What do the two central series count?](groups.md#nilpotent): Only alike. A nilpotent group also reaches the trivial group after finitely many steps, but the steps are quotients by centres and not powers of one map.
   - *For the writer:* The picture shows a strictly triangular matrix whose zeros grow by one diagonal with each power. The page says what the characteristic of a field is. In the witness on commutators it takes the matrices of size $p$ directly, without a quotient. Problem x.lin.charpoly.two-by-two answers the opening. That the traces of $AB$ and $BA$ agree was proved with the determinant.
4. **When does one vector carry the whole operator?** 4 atoms.
   - *Answer:* If the vector and its images span the space. In finite dimension such a vector exists exactly when the minimal and the characteristic polynomial agree. In any case some vector has the minimal polynomial of the operator as its own. The matrix in the basis $v,Tv,T^2v,\ldots$ is then the companion matrix, which consists of ones, zeros and the coefficients of the polynomial with a minus sign, and only polynomials in $T$ commute with $T$.
   - *Opening:* The sequence $0,1,5,19,65,\ldots$ obeys $x_{m+2}=5x_{m+1}-6x_m$. Move it one place to the left, and again. Every solution of the recurrence is a combination of the sequence and its first shift.
   - *Afterwards the reader can* find a vector that generates the space under an operator, or prove that there is none
   - *Afterwards the reader can* write the operator in that basis, and read its polynomial from the matrix
   - *Afterwards the reader can* solve a recurrence whose polynomial has different roots in the field
   - *Afterwards the reader can* describe everything that commutes with an operator that has such a vector
   - *Needs* [What does one equation tell about an operator?](#annihilate): The minimal polynomial.
   - *Needs* [Why does an operator satisfy its own polynomial?](#annihilate): The minimal polynomial divides the characteristic polynomial.
   - *Leads to* [Is there a normal form over every field?](#canonical): Every space of finite dimension with an operator is a direct sum of pieces that one vector carries.
   - *Leads to* [How is a linear law of change solved?](#exponential): A linear differential equation with constant coefficients is the same story, with differentiation in the place of the shift.
   - *Leads to* [How large can a commuting family be?](#several): How many operators can commute with each other.
   - *For the writer:* The page proves in a line that the matrix of $T$ in the basis $v,Tv,\ldots,T^{n-1}v$ is the companion matrix of $\mu_v$: the last image $T^nv$ is the combination that $\mu_v(T)v=0$ gives. The older entries write $x$ for the variable, and the page writes $t$ throughout. The picture shows a chain of arrows from $v$ to $Tv$ to $T^2v$, with a last arrow that returns to a combination. The proof that some vector has the whole minimal polynomial is the longest. Do it first for a polynomial with two different irreducible factors. The word cyclic is the one used for groups, and the next page says why.
5. **What if polynomials are the scalars?** 4 atoms.
   - *Answer:* Then a space with an operator is one object, a module over $K[t]$. The variable acts as the operator, and every operator gives such a module and every module such an operator. Kept subspaces are the submodules, the subspace generated by one vector is a quotient of $K[t]$, and similar matrices are isomorphic modules. So a question about matrices can be answered by a theorem about modules over a ring in which one can divide with remainder.
   - *Opening:* An abelian group is a module over the integers. Multiplying by 3 means adding three times. What is a module over $K[t]$? One must be able to multiply by numbers, and by $t$.
   - *Afterwards the reader can* pass from an operator to a module and back, and translate kept subspace, similar, and generated by one vector
   - *Afterwards the reader can* prove that a map is linear over the polynomials exactly when it respects the operators
   - *Afterwards the reader can* say which modules over $K[t]$ have finite dimension over $K$
   - *Needs* [When does one vector carry the whole operator?](#annihilate): The subspace that one vector generates.
   - *Needs* [What does a kept subspace look like in the matrix?](#invariant): Kept subspaces.
   - *Leads to* [One theorem, two uses: abelian groups and operators](rings.md#pid-modules): One theorem classifies the finitely generated modules over the integers and over $K[t]$. For the integers it gives the finite abelian groups, and here it gives normal forms of matrices.
   - *Leads to* [What are the subgroups of the integers?](groups.md#cyclic): A cyclic group is the integers with the multiples of one number identified. A cyclic subspace is the polynomials with the multiples of one polynomial identified. One theorem on modules with a single generator contains both.
   - *For the writer:* The picture is a table with two columns, one for abelian groups and one for operators: finite and of finite dimension, order of an element and minimal polynomial of a vector, exponent and minimal polynomial of the operator, order of the group and characteristic polynomial, cyclic group and cyclic subspace. The statement that operators and module structures are the same is a universal property of $K[t]$: a homomorphism of $K$-algebras out of it is given by the image of $t$, and this image can be chosen freely. A line says what a $K$-algebra is. The page explains the idea in this example. Lane w6 defines rings and modules. The page says in a line what an ideal is and what a quotient ring is, and that $\operatorname{ann}(v)$ consists of the multiples of $\mu_v$. It speaks of $K[t]$ only and leaves the generality of the statements, rings that need not commute, to the entries.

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
   - *Needs, traced:* [How do the factors of a polynomial split a space?](#canonical) · [When does a law of change fix the future?](analysis.md#contraction) · [How is a linear law of change solved?](#exponential) · [Which triangles can be reached?](#invariant)

## Lengths and angles

What an inner product adds: a nearest point, an adjoint, a spectrum.

<a id="nearest"></a>

### What is the nearest point of a subspace?

A form that gives a number for two vectors decides what perpendicular means, and in finite dimension it is described by a matrix. If only the zero vector has the product zero with itself, every subspace of finite dimension and its perpendicular space together make up the whole. If the product of every nonzero vector with itself is positive, there are lengths too, and the foot of the perpendicular is the one nearest point. It can be computed from an orthonormal basis, and it gives the best answer to a system that has none.

*What belongs here.* A reading belongs if it is about perpendicular vectors, lengths or nearest points in a vector space with a form. Operators and their adjoints belong with spectral. The classification of forms belongs with quadratic and symplectic, and nearest points in spaces of functions with hilbert.

1. **What does a form say without lengths?** 2 atoms.
   - *Answer:* Which vectors are perpendicular. On a space of finite dimension over any field, a bilinear form is given by a matrix, its values at pairs of basis vectors, and a change of basis multiplies this matrix on both sides. If nothing except zero is perpendicular to everything, a subspace and its perpendicular space have dimensions that add up to the whole. But the two may overlap, and a line may even be perpendicular to itself.
   - *Opening:* Multiply lists of zeros and ones entry by entry and add, with $1+1=0$. The list $(1,1)$ has the product zero with itself. What does perpendicular mean here, and what can still be proved?
   - *Afterwards the reader can* write a form as a matrix, and change the basis
   - *Afterwards the reader can* find the space perpendicular to a given one, and predict its dimension
   - *Afterwards the reader can* decide whether a subspace and its perpendicular space make up the whole
   - *Afterwards the reader can* give a nondegenerate form and a line that is its own perpendicular space
   - *Needs* [Why is the row rank the column rank?](#rank): A table has as many independent rows as columns.
   - *Helped by* [What does a subspace become among the measurements?](#dual): A nondegenerate form turns each vector into a linear map to the numbers, a measurement.
   - *Leads to* [How is a form made diagonal?](#quadratic): A symmetric form has a basis of vectors that are perpendicular to each other, if $1+1\ne0$.
   - *Leads to* [Why are there only even dimensions?](#symplectic): If every vector is perpendicular to itself and only zero is perpendicular to everything, there is a basis whose vectors come in pairs.
   - *Leads to* [What does a subspace become among the measurements?](#dual): The perpendicular space is the space of measurements that are zero on the subspace, carried back by the form. This is a theorem and an example of duality.
   - *For the writer:* The picture shows the hyperbola $xy=1$ with the two axes, each perpendicular to itself for its form. The idea of duality is met here: taking the perpendicular space reverses inclusions, and doing it twice gives the subspace back, if the form is nondegenerate and the dimension finite. The page explains the sign $\oplus$. Problem x.lin.nearest.self-perpendicular belongs here and leads to codes that correct errors.
2. **What does positivity add?** 3 atoms.
   - *Answer:* Lengths. If the product of every nonzero vector with itself is positive, its square root behaves like a length: it obeys the triangle inequality, because the product of two vectors is at most the product of their lengths. The lengths know the whole product. Over the complex numbers the product must be conjugated in one place, or it could not be positive. Not every notion of length comes from such a product.
   - *Opening:* The numbers $x$, $y$, $z$ satisfy $x^2+y^2+z^2=1$. How large can $x+2y+2z$ be? The answer is 3, and one line proves it once the sum is read as a product of two vectors.
   - *Afterwards the reader can* prove bounds for sums by reading them as inner products, and say when they are reached
   - *Afterwards the reader can* compute an inner product from lengths alone
   - *Afterwards the reader can* show with one parallelogram that a length does not come from an inner product
   - *Afterwards the reader can* bound the trace of a matrix by the sum of the squares of its entries
   - *Needs* [What does a form say without lengths?](#nearest): Symmetric bilinear forms.
   - *Leads to* [How is a product of sums bounded?](analysis.md#inequalities-ana): The inequality for lists of real numbers, with other proofs and with other exponents.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): The distance of two vectors obeys the triangle inequality, so an inner product space is a metric space. The theorem there also needs that there are no gaps, which holds in finite dimension.
   - *For the writer:* The picture shows a parallelogram with its two diagonals, once for the usual length and once for the larger coordinate. The page says which argument is linear, since authors differ. Part (c) of the problem on traces, x.lin.nearest.traces, belongs here, and part (b) waits for the next page.
3. **How is the shadow of a vector computed?** 1 atoms.
   - *Answer:* Add the parts along the vectors of an orthonormal basis of the subspace. What remains is perpendicular to the subspace, and by the theorem of Pythagoras every other point is farther away. This needs a basis of finite size for the subspace only, and the whole space may be as large as one likes. For a subspace of infinite dimension there may be no nearest point.
   - *Opening:* Light falls straight down on a table, and a stick has a shadow. The end of the shadow is the point of the table nearest to the end of the stick. How is it computed from the coordinates?
   - *Afterwards the reader can* compute the nearest point of a line, and of a subspace with a given orthonormal basis
   - *Afterwards the reader can* prove that a point is nearest by checking finitely many products, for example a symmetric matrix
   - *Afterwards the reader can* recognise an orthogonal projection $P$ by the equations $P^2=P$ and $\langle Pv,w\rangle=\langle v,Pw\rangle$
   - *Afterwards the reader can* give a subspace without a nearest point, and say which step of the proof fails
   - *Needs* [What does positivity add?](#nearest): Lengths and the theorem of Pythagoras.
   - *Needs* [What does one equation tell about an operator?](#annihilate): The equation $P^2=P$ describes the projections.
   - *Leads to* [Which operators are almost finite?](analysis.md#compact-operators): With a condition on the subspace and on the space the theorem holds in infinite dimension.
   - *Leads to* [What is a martingale?](probability.md#fair-games): The guess of a random number from partial knowledge with the least average square of the error is the nearest point in a space of random numbers.
   - *For the writer:* The picture is the triangle with the vector, its shadow and the difference, and a second point of the subspace with its longer distance. The page proves the converse of (c) in a line, since $\langle v-Pv,Pw\rangle=\langle Pv-P^2v,w\rangle=0$, and says that the next page finds an orthonormal basis for every subspace of finite dimension. The form that sees only $v_1-2v_2$ shows that without positivity for all nonzero vectors a nearest point may exist and not be unique.
4. **What does the procedure of Gram and Schmidt give?** 3 atoms.
   - *Answer:* An orthonormal basis, and with it all that was assumed so far. From each new vector subtract its shadow on the span of the earlier ones. If something is left, it is perpendicular to them, and divided by its length it is the next basis vector. The lengths of what is left multiply to a volume. So the determinant is at most the product of the lengths of its columns.
   - *Opening:* Which line $a+bx$ is nearest to the parabola $x^2$ between $-1$ and $1$, if the square of the difference is averaged? The answer is a horizontal line, and finding it is one step of a procedure that uses only inner products, subtraction and division, and a square root when lengths are made 1.
   - *Afterwards the reader can* make an orthonormal basis from a finite basis, or from one that is listed as a sequence, also in a space of polynomials
   - *Afterwards the reader can* extend an orthonormal list to an orthonormal basis
   - *Afterwards the reader can* find the best approximation of a polynomial by polynomials of smaller degree
   - *Afterwards the reader can* decide by one determinant of products whether vectors are independent
   - *Needs* [How is the shadow of a vector computed?](#nearest): What is subtracted in each step.
   - *Needs* [Why are all volumes multiples of one?](#determinant): Adding a multiple of one column to another does not change a determinant.
   - *Leads to* [Which axes does a map prefer?](#svd): The best orthonormal bases for a given map.
   - *Leads to* [How is a large system solved by walking downhill?](#numerics): The procedure written as a factorisation of matrices.
   - *For the writer:* The picture shows a slanted box in the plane and the rectangle of the same area that is left when the shadow is subtracted. The page proves the statement on products for independent vectors in one line: if a combination of them is perpendicular to all of them, it is perpendicular to itself. Conversely a relation between the vectors is a relation between the rows. The page explains the conjugate transpose $A^*$: transpose and conjugate every entry, so that $A^*A$ holds the products of the columns.
5. **Which solution is best when none exists?** 2 atoms.
   - *Answer:* The one whose image is nearest to the given right side. The images fill a subspace, so the nearest one is the foot of a perpendicular, and the condition to be perpendicular to all columns is again a system of linear equations, one that always has a solution. If there are several best solutions, one of them is shortest, and a single matrix finds it for every right side.
   - *Opening:* Three points are measured, and they do not lie on a line. Which line fits them best?
   - *Afterwards the reader can* fit a line, or any combination of given functions, to measured points
   - *Afterwards the reader can* write down and solve the normal equations, and say when the solution is unique
   - *Afterwards the reader can* recognise the matrix that gives the shortest best solution
   - *Needs* [How is the shadow of a vector computed?](#nearest): The foot of the perpendicular.
   - *Needs* [What does the procedure of Gram and Schmidt give?](#nearest): Every subspace of finite dimension has an orthonormal basis.
   - *Leads to* [Which axes does a map prefer?](#svd): The same matrix, read from the axes that the map prefers.
   - *For the writer:* The picture shows the three points with the best line and the three vertical errors, beside the same errors as one vector perpendicular to two columns. The page recalls $A^*$ and proves the one equation it uses, $\langle Ay,z\rangle=\langle y,A^*z\rangle$. The solution is unique exactly when the columns are independent, since two solutions differ by a vector of the kernel. The other proof about the pseudo-inverse needs the axes of the next inquiry but one, so the page takes the one by projections.

<a id="spectral"></a>

### Which operators have perpendicular eigenvectors?

1. **What is the adjoint of an operator?** 7 atoms.
   - *Needs, traced:* [What does the procedure of Gram and Schmidt give?](#nearest)
2. **Why has a symmetric matrix an orthonormal basis of eigenvectors?** 8 atoms.
   - *Needs, traced:* [What is the adjoint of an operator?](#spectral)
3. **What does an orthogonal map look like?** 4 atoms.
   - *Needs, traced:* [What may a map do on a basis?](#basis) · [Why are characters orthogonal?](groups.md#characters) · [What does equal dimension buy?](#dimension) · [How many invertible matrices are there?](groups.md#gl) · [What does the procedure of Gram and Schmidt give?](#nearest) · [Which finite groups turn a sphere?](groups.md#rotations) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral)
4. **What is the square root of a positive operator?** 3 atoms.
   - *Needs, traced:* [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral)

<a id="svd"></a>

### What does a linear map do to the unit sphere?

1. **Which axes does a map prefer?** 4 atoms.
   - *Needs, traced:* [What does the procedure of Gram and Schmidt give?](#nearest) · [How does an extremal principle find an eigenvalue?](#perturb) · [What is the square root of a positive operator?](#spectral)
2. **How well can a matrix be compressed?** 10 atoms.

<a id="perturb"></a>

### How far can eigenvalues move when a matrix moves?

1. **How does an extremal principle find an eigenvalue?** 4 atoms.
   - *Needs, traced:* [How is one basis exchanged for another?](#dimension) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](#spectral)
2. **Which diagonals can a symmetric matrix have?** 3 atoms.
3. **Where must the eigenvalues lie?** 4 atoms.
   - *Needs, traced:* [What does a determinant say where one cannot divide?](#determinant) · [When does a chain settle?](#positive-matrices)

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
   - *Needs, traced:* [Why are all volumes multiples of one?](#determinant)
2. **How many lines meet four lines?** *(bridge)* 1 atoms.
   - *Needs, traced:* [What does a product of vectors remember?](#grassmann)
   - Joins: [What do equations know about their solutions, and solutions about their equations?](geometry.md#varieties-dict)

<a id="tensor-symmetry"></a>

### How do the symmetries of a space act on its tensors?

1. **What do permutations of the factors see?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](groups.md#characters) · [What is the group algebra?](groups.md#complete-reducibility) · [Which triangles can be reached?](#invariant) · [Which matrices generate everything?](rings.md#semisimple) · [How are their characters computed?](groups.md#symmetric-reps) · [Where do the irreducible ones live?](groups.md#symmetric-reps) · [How many tableaux are there?](combinatorics.md#tableaux)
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
   - *Needs, traced:* [What do the powers of a matrix do in the long run?](#exponential) · [When is there a basis of eigenvectors?](#invariant) · [What does the procedure of Gram and Schmidt give?](#nearest)
3. **How is a large system solved by walking downhill?** 3 atoms.
   - *Needs, traced:* [What does the slope promise?](analysis.md#optimise) · [Where should one sample a function?](analysis.md#orthogonal-polys)
