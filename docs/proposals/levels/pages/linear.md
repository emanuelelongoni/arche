<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Linear algebra

A wheel. The hub is one map between two spaces; each spoke changes what one may choose: both bases, one basis, a length, a sign, an order.

## Spaces and maps

What a basis allows one to say, and what it hides.

<a id="adding-scaling"></a>

### What can be added and scaled?

Columns of numbers, functions, sequences with a linear rule, the solutions of an equation with right side zero, a larger field seen from a smaller one. In all of them the same few laws hold, and what is proved from the laws holds for all at once. Subspaces are the nonempty subsets closed under both operations. If a linear equation has a solution, all solutions are that one shifted by the subspace that solves the equation for zero, and any subspace can be made zero by passing to a quotient. A basis is not needed for any of this.

*What belongs here.* A reading belongs if it uses only the laws of a vector space, subspaces and linear maps, and neither bases nor dimension. Where an argument divides by a scalar it says so, because there modules over a ring part company with vector spaces.

1. **What do columns, functions and sequences have in common?** **Exists:** `dev.lin.spaces.laws.adding-and-scaling`. 4 atoms.
   - *Answer:* One can add them and scale them, and a few laws say how the two operations behave. Many examples are sets of functions with values in a field, or nonempty parts of such sets that are closed under both operations. The laws are strong: some commutative groups cannot be scaled by any field.
   - *Opening:* Write down two numbers and go on, each new number the sum of the two before it, until there are ten. Their sum is eleven times the seventh, and it is enough to look at two such lists to be sure. At the end one asks why eleven, and finds the answer among the remainders by 11. In $1,1,2,3,5,\ldots$ and in $2,1,3,4,7,\ldots$ each term is the sum of the two before it. Add the lists place by place: $3,2,5,7,12,\ldots$, and it is still true. Triple a list, and it is still true. What else can be added and multiplied by numbers in this way, and what can be proved about all such things at once?
   - *Afterwards the reader can* check the laws for functions, sequences and columns by looking at one place at a time
   - *Afterwards the reader can* derive $0v=0$ and $(-1)v=-v$ from the laws, and point to the one step in $rv=0$ that divides by $r$
   - *Afterwards the reader can* decide with one condition whether a subset is a subspace
   - *Afterwards the reader can* see a larger field as a space over a smaller one, and say what is lost
   - *Helped by* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The vectors form a commutative group under addition, and a group is seen here to say much about the fields that could scale it.
   - *Leads to* [What can be reached from a few vectors?](#adding-scaling): A subspace is closed. One asks how to close a set that is not.
   - *Leads to* [When does a module have a basis?](rings.md#ring-actions): Whole numbers can scale the hours of a clock with $6$ hours, and $2 \cdot 3 = 0$ there. Every hour becomes $0$ when multiplied by $6$. A member of a basis becomes $0$ only when multiplied by $0$. So this clock has no basis.
   - *For the writer:* What the definition is for: without the law $1v=v$ one could let every scalar give zero. The problem x.lin.spaces.unit-law shows what the law excludes: a part of the space on which every scalar gives zero. The other problem is x.lin.spaces.positive-numbers, the positive numbers with multiplication as addition. Facts from elsewhere that the page may use: what a field is, with $\mathbb Q$, $\mathbb R$, $\mathbb C$ and the integers modulo a prime as examples; what a commutative group is; functions between sets. Say once that $0$ stands for the scalar and for the vector. The formula for the Fibonacci numbers modulo 11 takes up the opening: with $4$ and $8$ in the place of the golden ratio nobody has to know square roots. The claim about groups makes a second small puzzle, best put as a question before its answer: the hours $0,1,2,3$ on a clock that starts again after 4, and the pairs of bits, are both commutative groups with four elements, and only one of them can be scaled by a field. Picture: these two groups, each with an arrow from $v$ to $v+v$. On the clock $1\to2\to0$, among the pairs of bits every arrow ends at $0$.
2. **What can be reached from a few vectors?** **Exists:** `dev.lin.spaces.span.what-is-reached`. 3 atoms.
   - *Answer:* All finite combinations of them, and this is the smallest subspace that contains them. Two subspaces reach together the sums $u+w$. Such a sum shows its two parts exactly if the subspaces share only zero. The union is in general smaller, and it is a subspace only if one of the two contains the other.
   - *Opening:* Mix three lamps, one that shines red and green, one green and blue, one blue and red. Can one get pure red? With amounts from the rational numbers, where one may also take away, one can. Now let each colour be only on or off, and let a second lamp of the same colour switch it off again. Then the third lamp only repeats what the first two do together, and pure red is out of reach.
   - *Afterwards the reader can* decide whether a vector is a combination of given ones, and see the answer change with the field
   - *Afterwards the reader can* prove a statement about a span from the fact that it is the smallest subspace
   - *Afterwards the reader can* tell when a sum of two subspaces is direct
   - *Afterwards the reader can* give three lines for which intersection does not distribute over sums
   - *Needs* [What do columns, functions and sequences have in common?](#adding-scaling): Subspaces, and the test for them.
   - *Leads to* [When does a family give every vector exactly one name?](#basis): One asks not only whether a vector is reached but in how many ways.
   - *Leads to* [What does a set of elements generate?](groups.md#subgroups): The subgroup generated by a set is the smallest one too, and the same three rules hold. Both are cases of a closure operator, and over a general field neither is a case of the other.
   - *For the writer:* The idea of a closure is met here: a set is contained in its closure, a larger set has a larger closure, and closing twice adds nothing. Name it, and say that other subjects have their own. The tempting argument for the refuted claim treats a vector of a sum as if it lay in one of the summands, as a point of a union does. Problem: x.lin.spaces.even-odd, where one divides by 2 and learns what happens if one may not. Picture: the plane $x+y+z=0$ and the three columns, for the field with two elements as the cube with four marked corners.
3. **What does one solution of a linear equation tell about all the others?** **Exists:** `dev.lin.spaces.solutions.one-and-all`. 4 atoms.
   - *Answer:* Together with the kernel, everything. Two solutions differ by a solution for the right side zero, so the solutions are one of them shifted by the kernel. If the right side is not zero, no solution is singled out, and the set is a copy of the kernel that has lost its zero. This uses only that the map respects sums.
   - *Opening:* Double and add one, again and again: $0,1,3,7,15,\ldots$ Start elsewhere: $5,11,23,47,\ldots$ The two lists differ by $5,10,20,40,\ldots$, which is only doubled. Any two lists with this rule differ in this way, so one list is enough to find all. Take the simplest, one that does not change: $-1,-1,-1,\ldots$ What was used about the rule?
   - *Afterwards the reader can* find all solutions from one of them and from the kernel, for columns as well as for sequences
   - *Afterwards the reader can* decide from the kernel whether a linear map is injective
   - *Afterwards the reader can* add and compose linear maps, and show that the inverse of one is linear
   - *Afterwards the reader can* say why respecting sums is not enough for linearity over the complex numbers, and is enough over the rational numbers
   - *Needs* [What do columns, functions and sequences have in common?](#adding-scaling): Spaces of sequences and functions, and subspaces.
   - *Helped by* [Why are the fibres of an orbit map cosets?](groups.md#fibres): Let a group act on a set, and let $h$ carry the point $x$ to $y$. All elements that do so are the products $hk$, where $k$ leaves $x$ alone. In the same way $v_0 + k$ with $T(k) = 0$ gives all solutions of $T(v) = T(v_0)$.
   - *Leads to* [How many solutions does a system of linear equations have?](#elimination): For finitely many equations in finitely many unknowns there is a procedure that finds the one solution and the kernel.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): If some vectors solve $T(v) = b$, then so does every combination of them whose coefficients add up to $1$. If $b \neq 0$, no other combination does. Such combinations are averages, and they make sense for points without an origin.
   - *For the writer:* A torsor is met here for the first time in this subject. Say only this: the kernel moves the solutions, exactly one of its vectors carries any solution to any other, and a set moved by a group in this way is called a torsor. The definition grp.actions.torsor is in the tree of groups, uses words this reader does not have, and is linked, not shown. The example of the opening comes directly after the theorem on solutions. The refuted claim breaks at the scalar $i$, which is not a sum of ones. That over $\mathbb R$ there are maps that respect sums and are not linear needs a basis of $\mathbb R$ over $\mathbb Q$ and is left to the reading on the existence of bases. Problems: x.lin.maps.survey, and the reader may be asked for all rational solutions of $a_{n+1}=3a_n+n$ with a first guess of the form $pn+q$. Picture: the plane with the kernel as a line through zero and the solution sets as its parallels, one marked point on each.
4. **How can a whole subspace be made zero?** **Exists:** `dev.lin.spaces.quotient.make-it-zero`. 4 atoms.
   - *Answer:* Count two vectors as one if they differ by a vector of the subspace. The classes can again be added and scaled, and this works for subspaces only. A linear map from the quotient is a linear map from the space that is zero on the subspace, and a map whose kernel has been made zero is injective: $V/\ker T$ is a copy of the image. A complement, if there is one, is a copy of the quotient too, but it has to be chosen. That there always is one is shown with bases.
   - *Opening:* Look from very far away along the diagonal of a cube from $(0,0,0)$ to $(1,1,1)$. The eight corners give seven points, a hexagon with its centre. Points that differ by a multiple of $(1,1,1)$ look the same, so a whole line has become one point, zero. Can one still add what one sees?
   - *Afterwards the reader can* calculate with cosets, and say why a result does not depend on the vectors chosen
   - *Afterwards the reader can* define a map on a quotient by giving one on the space, and identify a quotient by finding a map with the right kernel
   - *Afterwards the reader can* write any shifted subspace as the solutions of one linear equation
   - *Afterwards the reader can* explain with a shear why there is no preferred complement
   - *Needs* [What does one solution of a linear equation tell about all the others?](#adding-scaling): Kernel and image, and solution sets as shifted kernels.
   - *Needs* [What can be reached from a few vectors?](#adding-scaling): Sums and complements.
   - *Helped by* [When do blocks multiply?](groups.md#quotient-group): The same construction for groups, where the subgroup must be normal.
   - *Leads to* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): The linear maps out of $V/W$ are the linear maps out of $V$ that are zero on $W$. For an ideal $I$ of a ring $R$ the ring maps out of $R/I$ are the ring maps out of $R$ that send $I$ to zero.
   - *Leads to* [How much must two subspaces share?](#dimension): The quotient has a dimension, and it is the difference.
   - *Leads to* [What does a map become among the measurements?](#dual): The functionals on a quotient are the functionals that vanish on the subspace.
   - *For the writer:* A universal property is met here: to know the maps out of the quotient is to know the quotient. State it in words before the letters $\bar T$ and $\pi$. The refuted claim is tempting because every two complements are isomorphic. The break is that an isomorphism between two copies does not choose one of them. The technique tech.factor-through-the-quotient is written for groups. Say it here for spaces: to define a linear map out of $V/W$, define one on $V$ and check that it is zero on $W$. Problem: x.lin.spaces.quotient-twice, whose point is to find a map and not to compare cosets. Picture: the cube from the corner, and beside it the plane with parallels that become points of a line, with two different lines across them as complements.

<a id="basis"></a>

### What does a choice of basis let one say, and what does it hide?

A basis gives every vector one list of coordinates, only finitely many of them not zero. Finite bases of source and target give every linear map one matrix. A linear map may be given any values on it. Every space has a basis, though the proof does not always say how to find one. What a basis hides is that it was chosen. Another basis gives other coordinates and another matrix, and a statement about the space or the map must survive the change.

*What belongs here.* A reading belongs if it needs a basis or coordinates to say what it says. That all bases have the same number of vectors belongs with dimension, and what is true with other scalars belongs with modules.

1. **When does a family give every vector exactly one name?** **Exists:** `dev.lin.bases.basis.one-name`. 4 atoms.
   - *Answer:* When it spans, so that there is at least one name, and is independent, so that there is at most one. The name is the list of coefficients, and only finitely many of them are not zero. A family is dependent exactly if one of its vectors can be reached from the others. Taking coordinates is an isomorphism with a space of lists.
   - *Opening:* What is $0^2+1^2+2^2+\cdots+99^2$? For the numbers $\binom n2$ such a sum is easy: $\binom02+\binom12+\cdots+\binom{99}2=\binom{100}3$, as Pascal's triangle shows. Now $n^2=n+2\binom n2$. So the sum of the squares is $\binom{100}2+2\binom{100}3$. A square was given another name, and the work was done.
   - *Afterwards the reader can* decide whether a family is independent, spans, or is a basis, for columns, polynomials and sequences
   - *Afterwards the reader can* find the coordinates of a vector, and say what each of them means
   - *Afterwards the reader can* explain why the sequences $e_0,e_1,e_2,\ldots$ are not a basis of all sequences
   - *Afterwards the reader can* choose a basis that suits a question
   - *Needs* [What can be reached from a few vectors?](#adding-scaling): Spans, and why they are made of finite sums.
   - *Needs* [What does one solution of a linear equation tell about all the others?](#adding-scaling): Linear maps, and the kernel as the test for injectivity.
   - *Leads to* [When does a module have a basis?](rings.md#ring-actions): The definitions make sense with integers as scalars, but a dependent family need not contain a vector that is a combination of the others. In $2\cdot3-3\cdot2=0$ neither of the numbers 2 and 3 is an integer multiple of the other.
   - *Leads to* [Which measurements read off the coordinates?](#dual): Each coordinate is a linear map to the scalars, and one asks what these maps are among all such maps.
   - *For the writer:* What the definition is for: with a basis one can compute with numbers. Say early that a family may have infinitely many members and that each sum is finite. Settings are the word of the older atom for a list of coefficients with finitely many nonzero entries. The page may say "coefficients". Facts from elsewhere that the page may use: polynomials over a field and their degree, binomial coefficients, induction. The example on binomial polynomials answers the opening in general and explains it by differences. The page writes out that the differences $s(n+1)-s(n)$ add up to $s(100)-s(0)$, and gives the formulas for $\binom x2$ and $\binom x3$. Define dependent for families: not independent. Problem: x.lin.bases.geometric, the geometric sequences, which are independent for all ratios at once. It uses the shift of sequences, known from adding-scaling. Picture: the plane with two different lattices of coordinate lines, and one point with its two names.
2. **Why is there always a basis?** **Exists:** `dev.lin.bases.existence.always-a-basis`. 6 atoms.
   - *Answer:* Because an independent set that cannot be enlarged must span, and there always is one. With finitely many spanning vectors one goes through the list and keeps each vector that is new. For arbitrary spaces Zorn's lemma gives the set, without a way to find it. Every independent set can be completed to a basis, and every spanning set contains one.
   - *Opening:* The sequences $e_0=(1,0,0,\ldots)$, $e_1=(0,1,0,\ldots)$ and so on do not reach the sequence $1,1,1,\ldots$ by finite sums. Add this sequence to the list. Then $0,1,2,3,\ldots$ is still missing. Add it too, and go on. However many sequences one adds one after another, some are missing. Is there a list, perhaps an unimaginably long one, that reaches every sequence and wastes nothing?
   - *Afterwards the reader can* find a basis inside a finite list, and complete an independent list to a basis
   - *Afterwards the reader can* prove that maximal independent sets and minimal spanning sets are the same as bases
   - *Afterwards the reader can* use Zorn's lemma for independent sets, and say why the same argument fails for spanning sets
   - *Afterwards the reader can* point to the step in which a basis is only shown to exist and not found
   - *Needs* [When does a family give every vector exactly one name?](#basis): Independence, spans and bases.
   - *Leads to* [How is one basis exchanged for another?](#dimension): There are many bases, and one asks what two of them have in common.
   - *Leads to* [When does a module have a basis?](rings.md#ring-actions): In the proof that a basis exists a scalar is inverted only in the step that adds a vector. Over the integers it fails, and many modules have no basis.
   - *For the writer:* Bases of families and bases of sets are both used. Say once that a set is the family of its own members, and that a family may repeat a vector: $(v,v)$ is dependent, although the set $\{v\}$ is independent if $v\ne0$. Zorn's lemma is quoted: if every chain of an ordered set has an upper bound, there is a maximal member. State it for sets ordered by inclusion and do not prove it. The refuted claim breaks because a vector can be spanned by each set of a descending chain through ever new combinations, so that nothing is left in the intersection. A relation needs finitely many vectors at one time, and that is why the ascending chain works. That one sequence after another is never enough can be said without proof in the opening; the fact that the space of all sequences has no countable basis may be mentioned as an outlook. The proofs of the last two statements may be left to the reader. Problem: x.lin.bases.choose. Picture: a list of columns with a mark on each that is kept, read once from the left and once from the right.
3. **What may a linear map do on a basis?** **Exists:** `dev.lin.bases.maps.any-values`. 6 atoms.
   - *Answer:* Anything. The images of the basis vectors can be chosen freely, and they decide the map. This property singles out bases among all families: a family is independent exactly if every choice of numbers on it extends to a linear functional, and it spans exactly if no choice of values extends in two ways. The map is injective, surjective or an isomorphism exactly if the images are independent, span, or are a basis.
   - *Opening:* Is there a function $f\colon\mathbb R\to\mathbb R$ with $f(x+y)=f(x)+f(y)$ for all $x$ and $y$, with $f(1)=1$ and $f(\sqrt2)=0$? On $m+n\sqrt2$ with whole numbers $m$ and $n$ it must have the value $m$. Its graph cannot be drawn, and the proof that it exists gives no formula. It exists because the real numbers are a space over $\mathbb Q$, and spaces have bases.
   - *Afterwards the reader can* define a linear map by its values on a basis, also when the basis is infinite
   - *Afterwards the reader can* read off from the images of a basis whether a map is injective or surjective
   - *Afterwards the reader can* prove that there is a map $\mathbb R\to\mathbb R$ that respects sums and is not of the form $x\mapsto cx$
   - *Afterwards the reader can* recognise a basis by the maps out of the space
   - *Needs* [When does a family give every vector exactly one name?](#basis): Coordinates.
   - *Needs* [Why is there always a basis?](#basis): Completing an independent set to a basis.
   - *Helped by* [What does a product know of its factors?](categories.md#uniqueness): A product is known by the maps into it, and a space with a basis by the maps out of it.
   - *Leads to* [What may one choose freely?](groups.md#free): A free group has generators whose images in any other group may be chosen at will. Each choice extends to exactly one homomorphism, as values on a basis extend to exactly one linear map. With two or more such generators the group is not commutative.
   - *Leads to* [What does a matrix know about a map?](#basis): If the images are written in coordinates too, a map becomes a table of numbers.
   - *For the writer:* A universal property is met here again. A space with a basis is free on it: maps from the basis as a mere set are the same as linear maps from the space. The refuted claim breaks at the relation $v_1+v_2-v_3=0$, which the values must satisfy too. For an independent family complete it to a basis and choose the other values as $0$: this is the half of the answer that the statement on free choices leaves to the reader. The function of the opening is built from a basis of $\mathbb R$ over $\mathbb Q$. The page needs that $\sqrt2$ is irrational. That a continuous map with this property is a multiple of the identity is said in one line. The reader may be asked to define the shift, the derivative of polynomials and a rotation by the images of a basis. Picture: arrows from two basis vectors to any two places, and the grid that follows.
4. **What does a matrix know about a map?** **Exists:** `dev.lin.bases.matrix.two-tables`. 2 atoms.
   - *Answer:* Everything, once two bases are named. The columns are the images of the first basis in the coordinates of the second. The product of matrices is what it is because maps are composed. If the bases change, the matrix is multiplied by two invertible matrices. If source and target are the same space with one basis, it changes to $P^{-1}AP$.
   - *Opening:* Reflect the plane in the line through $(0,0)$ and $(1,2)$. Where does $(1,0)$ go? To $(-\frac35,\frac45)$, which nobody would guess. But $(1,2)$ stays where it is, and $(2,-1)$ changes its sign. In these two vectors the reflection has the numbers $1$ and $-1$ and nothing else. One map, and two very different tables.
   - *Afterwards the reader can* write the matrix of a map for two given bases, and read a map from a matrix
   - *Afterwards the reader can* explain the rule for the product of matrices
   - *Afterwards the reader can* change bases without confusing $P$ and $P^{-1}$
   - *Afterwards the reader can* tell a property of a map from a property of one of its matrices
   - *Needs* [What may a linear map do on a basis?](#basis): A linear map is given by the images of a basis.
   - *Helped by* [Why does every road lead to the same reduced matrix?](#elimination): Row operations multiply a matrix from the left by an invertible matrix.
   - *Leads to* [What is left when both bases are free?](#rank): With two bases to choose the matrix becomes as simple as one can wish, and one number is left.
   - *Leads to* [What does an eigenvalue depend on?](#invariant): With one basis for source and target much more is left, and one asks what it is.
   - *Leads to* [When does a module have a basis?](rings.md#ring-actions): A change of basis has a matrix with an inverse. Over the rational numbers $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ has one exactly if $ad - bc$ is not $0$. Over the integers $ad - bc$ must be $1$ or $-1$.
   - *For the writer:* The ordered bases of a space with a basis of $n$ vectors are a torsor under the invertible matrices: for two ordered bases $b$ and $b'$ there is exactly one invertible $P$ with $b'_j=\sum_ip_{ij}b_i$, and no basis is singled out. This follows from the statement on changing the bases. The atom grp.linear.ordered-bases-are-a-torsor says it with invertible maps, in the language of group actions, and is linked, not shown. The refuted claim is tempting because for this map two bases do give ones and zeros on the diagonal, and the inquiry on rank shows it for all maps. It breaks because a diagonal matrix of zeros and ones equals its square, while $T\circ T=0$ and $T\ne0$. As an example of a property of the map and not of one matrix, show that $A^2=0$ implies $(P^{-1}AP)^2=0$. Say that lin.pivot.product describes the rows of a product and that the columns go in the same way. Whether two bases can differ in size is answered in the next inquiry. Say which way $P$ goes with the sentence: the columns of $P$ are the new vectors in old coordinates. Problem: x.lin.bases.mirror. Picture: the reflection with both pairs of vectors, and the two matrices beside them.

<a id="dimension"></a>

### Why do all bases have the same size?

Because a finite independent list is never longer than a finite spanning one. One proves it by exchanging vectors one by one, or by solving equations with more unknowns than equations. For infinite bases another count is needed, of the finitely many vectors of one basis that each vector of the other uses. So a space has a size, its dimension, and over a given field two spaces are isomorphic exactly if their dimensions agree. In finite dimension counting replaces half of many proofs: a linear map between spaces of equal dimension that loses nothing reaches everything.

*What belongs here.* A reading belongs if it draws a conclusion from the number of vectors in a basis. What a rank says about one map belongs with rank.

1. **How is one basis exchanged for another?** **Exists:** `dev.lin.dimension.size.changing-places`. 4 atoms.
   - *Answer:* One vector at a time. If a vector is reached only with the help of another, the two can change places. So the vectors of a finite independent list can be put into a finite spanning list, each in the place of one of its members, and there are never more of them than places. Hence all finite bases have the same number of vectors, and by another argument, which is linked, the same holds for infinite bases.
   - *Opening:* In the space of the polynomials of degree at most $2$ with rational coefficients the three polynomials $1,x,x^2$ reach everything. Can you find four polynomials there of which none is a combination of the others? Try $1+x$, $x+x^2$, $1+x^2$ and a fourth of your own. If you fail a hundred times, is it you, or is it the space?
   - *Afterwards the reader can* exchange a vector of a basis, and see from its coordinates which places are possible
   - *Afterwards the reader can* prove in two ways that independent lists are not longer than spanning lists
   - *Afterwards the reader can* find the dimension of a space from any one basis
   - *Afterwards the reader can* for $n$ vectors in a space of finite dimension $n$, check only that they are independent, or only that they span
   - *Needs* [When does a family give every vector exactly one name?](#basis): Bases and coordinates.
   - *Needs* [Why is there always a basis?](#basis): Adding a vector to an independent set.
   - *Leads to* [How many elements does a basis have?](rings.md#ring-actions): Over a commutative ring with $1\ne0$ the number of basis vectors is still fixed, but the exchange fails and one needs another reason.
   - *Leads to* [How many solutions does a system of linear equations have?](#elimination): The second proof solves equations by removing unknowns, and this can be made into a procedure.
   - *Leads to* [Does a root of one equation help with another?](fields.md#adjoin): If a field $L$ contains a field $K$, it is a vector space over $K$, and its dimension is called the degree $[L:K]$. For fields $K\subseteq L\subseteq E$ with finite degrees $[E:K]=[E:L]\cdot[L:K]$.
   - *For the writer:* Dimension is defined after the theorem that makes the definition possible. The definition shown also defines the rank of a matrix, which is not needed here. The proof for infinite bases is linked and not shown. Each vector of one basis uses finitely many vectors of the other, and these finite sets together are the whole other basis, which bounds its size, in each direction. The two proofs of the main theorem should both be read, since they carry over to different places: the exchange to other kinds of closure, the equations to a procedure. The reader may be asked to exchange $(1,1,0)$ into the standard basis of $K^3$, and to say which vectors it can replace. Picture: a row of places, with vectors of one colour taking the places of another colour.
2. **What does equal dimension buy?** **Exists:** `dev.lin.dimension.equal.two-for-one`. 4 atoms.
   - *Answer:* An isomorphism, and in finite dimension a saving of work. Over a given field spaces with bases of the same size are isomorphic. The dimension of a space is shared between the kernel and the image of a linear map. So a linear map between spaces of the same finite dimension is injective exactly if it is surjective, and one proves that $Tx=b$ has a solution for every $b$ by proving that $Tx=0$ has only the solution $0$. In infinite dimension this is false.
   - *Opening:* Is there a polynomial of degree at most $4$ with rational coefficients and the values $3,1,4,1,5$ at $0,1,2,3,4$? Two such polynomials would have a difference with five roots and degree at most $4$, so there is at most one. The same holds for any five rational values. Five coefficients face five values, and it now follows that there is one, for these five values and for any others.
   - *Afterwards the reader can* decide whether two spaces of finite dimension over the same field are isomorphic by comparing two numbers
   - *Afterwards the reader can* for a linear map from a space of finite dimension, get the dimension of the kernel from that of the image, and the other way round
   - *Afterwards the reader can* show for a linear map $T$ between spaces of the same finite dimension that $Tx=0$ forces $x=0$, and conclude that $Tx=b$ has exactly one solution for every $b$
   - *Afterwards the reader can* say where this argument needs finite dimension
   - *Needs* [How is one basis exchanged for another?](#dimension): Dimension, and subspaces of full dimension.
   - *Needs* [What may a linear map do on a basis?](#basis): Isomorphisms carry bases to bases.
   - *Leads to* [Why does only the second dual come for free?](#dual): A space of finite dimension and the space of its linear functionals have the same dimension, so they are isomorphic. One asks whether there is an isomorphism that nobody has to choose.
   - *Leads to* [What does a small field see in a larger one?](fields.md#seen-from-below): If a space of finite dimension has a commutative product that is linear in each factor, with a one and without zero divisors, multiplication by a nonzero element is injective, hence surjective. So every nonzero element has an inverse.
   - *For the writer:* An isomorphism of spaces with equal dimension exists, but it depends on a choice of bases. Say this here. Later there will be an isomorphism that needs no choice. The case of infinite bases rests on lin.further.basis-size, whose proof is linked. The refuted claim breaks at the sentence that a subspace with a basis of the same size is everything. For an infinite basis the size does not change if one vector is left out. The same is known from finite and infinite sets: an injective map of a finite set to itself is surjective. The page uses that a nonzero polynomial has at most as many roots as its degree. Problem: x.lin.exchange.magic, the magic squares, where sending a square to two upper corners and the centre is an isomorphism. Picture: the shift, with every entry moved one place on and the first place empty.
3. **How much must two subspaces share?** **Exists:** `dev.lin.dimension.meeting.forced-to-share`. 4 atoms.
   - *Answer:* If the space $V$ has finite dimension, at least $\dim U+\dim W-\dim V$ dimensions, because $\dim(U+W)+\dim(U\cap W)=\dim U+\dim W$. A quotient has the dimension of the space minus that of the subspace, which is also the dimension of every complement. For three subspaces the formula one would guess is false, and the dimensions of the intersections do not decide that of the sum. The dimension of $V$ can even be read off from the subspaces alone, as the number of strict inclusions in the longest chain of them.
   - *Opening:* Two planes through the origin in ordinary space share at least a line. In a space of four dimensions two planes can meet in a single point. Two three-dimensional subspaces there must share at least a plane. How can one know this without seeing it?
   - *Afterwards the reader can* in a space of finite dimension, compute the dimension of an intersection, or bound it from below
   - *Afterwards the reader can* in a space of finite dimension, find the dimension of a quotient and of a complement
   - *Afterwards the reader can* show by three lines in a plane that inclusion and exclusion fail for subspaces
   - *Afterwards the reader can* define finite dimension without naming a vector
   - *Needs* [How is one basis exchanged for another?](#dimension): Dimension of subspaces, and completing a basis.
   - *Needs* [What does equal dimension buy?](#dimension): The count of kernel and image.
   - *Needs* [How can a whole subspace be made zero?](#adding-scaling): Quotients and complements.
   - *Leads to* [Do two complete dismantlings give the same pieces?](groups.md#jordan-holder): For groups one takes chains from $\{1\}$ to the whole group in which each subgroup is normal in the next and no further one can be inserted. Two such finite chains have equal length and, up to order and isomorphism, the same quotients.
   - *Leads to* [When do two flat pieces of a space meet?](geometry.md#affine): Without an origin two planes in space can miss each other, and the count needs one more case.
   - *For the writer:* The proof with pairs is the count of kernel and image for the map $(u,w)\mapsto u+w$, and it shows why the intersection appears. Introduce the space $U\times W$ of pairs with its operations. The comparison of three proofs speaks of groups and is linked, not shown. With $U\cap W=\{0\}$ and $U+W=V$ the formula gives the dimension of a complement. For the second half of the claim on three subspaces compare the three lines in the plane with the three axes in space: the intersections agree, and the sums have dimensions 2 and 3. The refuted claim is tempting because the formula for two looks like the count of a union. It breaks where one would replace $W\cap(U+V)$ by $(W\cap U)+(W\cap V)$, the law that was refuted in the inquiry on adding and scaling. Say that the chain of subspaces describes dimension without naming a vector, where the scalars enter only in saying what a subspace is, and that other subjects define dimension by chains because they have no bases. The proof of the statement on chains may be left to the reader. Problem: x.lin.dimension.planes. Picture: two planes in space with their line, and beside them the diagram of the four subspaces $U\cap W$, $U$, $W$, $U+W$ with the dimensions as heights.
4. **When does one-to-one already mean onto?** *(bridge)* **Exists:** `dev.lin.dimension.chains.the-trail`. 2 atoms.
   - *Answer:* When there is no room for an endless trail. Apply a one-to-one map $f$ again and again to a point $y$ that it misses. The points $y, f(y), f^2(y), \dots$ are all different. They are linearly independent if $f$ is linear, and at least some $\delta>0$ apart if $f$ keeps the distances of a compact space. So finite sets, spaces of finite dimension and compact spaces have one proof. More generally the images shrink for ever, and it is enough that some condition forbids this. If a map of a set to itself is onto but not one-to-one, the relations $f^n(u)=f^n(v)$ hold for more and more pairs. For homomorphisms of groups this says that the kernels grow for ever, and the condition is the opposite one.
   - *Opening:* Tell me the sum and the difference of two numbers, and I know the numbers. Is every pair the sum and the difference of two numbers? With fractions yes, with whole numbers no. There are infinitely many pairs of either kind, so counting does not explain it.
   - *Afterwards the reader can* follow a missed point and say in which sense the points of its trail are different
   - *Afterwards the reader can* find the family of subsets in which the images of a one-to-one map cannot shrink for ever
   - *Afterwards the reader can* say which chain condition goes with one-to-one and which with onto, with an example against the exchange
   - *Afterwards the reader can* state one theorem behind several proofs, with no more hypotheses than they used
   - *Needs* [What does equal dimension buy?](#dimension): The theorem on linear maps, which gets a second proof here.
   - *Helped by* [When can a map be undone?](logic.md#maps): One-to-one and onto for maps of sets.
   - *Helped by* [What can be said with distances alone?](analysis.md#nearness): Distances, for the maps of a compact space.
   - *Helped by* [What does a set of elements generate?](groups.md#subgroups): Subgroups, for the images and kernels of homomorphisms.
   - *Leads to* [What if $ab=1$, but $ba$ is not $1$?](rings.md#first-rings): If $f$ followed by $g$ changes nothing, $f$ is one-to-one. Where one-to-one means onto, $g$ followed by $f$ changes nothing either.
   - *Leads to* [Can a subgroup be conjugated into itself without filling itself?](groups.md#quotient-group): A conjugation can carry a subgroup into itself without filling it. A missed element then has an endless trail, so this happens only in infinite subgroups.
   - *Leads to* [How can counting in finite sets prove something about the complex numbers?](logic.md#compactness): For polynomial maps of complex space to itself one-to-one means onto too, and the proof goes through finite fields.
   - Joins: [What can be said with sets and maps alone?](logic.md#maps) · [What may go wrong when one adds and multiplies?](rings.md#first-rings) · [What does compactness let one do?](topology.md#compact)
   - *For the writer:* The two trails, forwards and backwards, are short proofs of our own and are certified with the page, as is the statement on compact spaces, which the library has as an exercise (x.top.compact.isometry). The point is that one proof serves with three meanings of "different". Say that the third needs one distance for the whole trail, and that continuity alone is not enough. The two chain conditions must not be exchanged: doubling on the whole numbers and on the fractions with powers of 2 below the line, modulo 1, shows it.

<a id="dual"></a>

### What do the linear measurements of a space know about it?

Enough to tell any two vectors apart, and any two subspaces. A measurement is a linear map to the scalars. A vector outside a subspace is found out by a measurement that is zero on the subspace. In finite dimension subspaces and their annihilators correspond to each other with inclusions reversed, and injective maps become surjective ones. No family of matchings of spaces with their duals fits all linear maps, but each vector is a measurement of measurements without any choice, and in finite dimension these are all of them.

*What belongs here.* A reading belongs if it learns something about vectors, subspaces or maps from linear functionals. Functionals that come from a length or an angle belong with inner products.

1. **Which measurements read off the coordinates?** **Exists:** `dev.lin.dual.basis.three-heights`. 1 atoms.
   - *Answer:* The dual vectors of the basis, one for each coordinate. If the basis is finite, they are a basis of the space of all linear functionals. Other bases of measurements are possible: on polynomials of degree less than $n$ the values at $n$ different points are one, so every linear measurement of such a polynomial is a weighted sum of samples. A dual vector depends on the other basis vectors too.
   - *Opening:* You want the area under a parabola between $0$ and $1$, and you may measure its height at three places. Take the heights at $0$, at $\frac12$ and at $1$, count the middle one four times, and divide the sum by $6$. This is the exact area for every parabola. Three heights fix the parabola, so they know the area somehow. But why is it always the same weighted sum?
   - *Afterwards the reader can* find the dual basis of a given basis, and expand a functional in it
   - *Afterwards the reader can* find weights for a rule that computes an integral from samples
   - *Afterwards the reader can* explain why, in dimension at least $2$, a single vector has no dual vector
   - *Needs* [What may a linear map do on a basis?](#basis): A linear map with prescribed values on a basis.
   - *Needs* [What does equal dimension buy?](#dimension): The polynomial with given values.
   - *Leads to* [Why does only the second dual come for free?](#dual): The matching of a basis with its dual basis depends on the basis. One asks whether anything can be matched without a choice.
   - *Leads to* [Can a function hide from all waves?](analysis.md#fourier-series): Each Fourier coefficient of a continuous periodic function is a linear measurement. All of them together determine the function, as the values of a dual basis determine a vector. But the function need not be a finite combination of the waves $e^{inx}$.
   - *For the writer:* What the definition is for: a functional is a question about a vector that has a number as its answer, and the questions can themselves be added and scaled. For an infinite basis the dual vectors are independent and do not span: the functional $s$ with the value $1$ at every basis vector is missing. Show this in two lines, since $s$ returns in two later readings. The cubic $x(x-\frac12)(x-1)$ is zero at all three samples and has the integral $0$, and this explains the bonus in degree $3$. The refuted claim breaks when the unit of length is doubled: the dual vector is then halved, and the two changes do not cancel. The integral of a polynomial is school mathematics. Problem: x.lin.dual.two-readings. Picture: two bases of the plane with the same first vector, and the lines on which the first dual vector is $0$, $1$ and $2$ for each of them.
2. **What does a subspace become among the measurements?** **Exists:** `dev.lin.dual.annihilator.equations-of-a-subspace`. 4 atoms.
   - *Answer:* The space of the measurements that vanish on it, its annihilator. Every subspace is recovered as the set of their common zeros. One functional other than zero cuts out a hyperplane and is known from it up to a factor. An equation $f(v)=0$ follows from finitely many equations $f_i(v)=0$ exactly if $f$ is a combination of the $f_i$. In finite dimension this gives a correspondence between subspaces of $V$ and of $V^*$ that turns inclusions round.
   - *Opening:* Which equations $ax+by+cz=0$ hold for both $(1,1,0)$ and $(0,1,1)$? Only $x-y+z=0$ and its multiples. So two vectors leave one equation. One vector leaves two, and three independent vectors leave none. The equations of a subspace are themselves a subspace, of another space, and when the first grows the second shrinks. Is anything lost on the way?
   - *Afterwards the reader can* pass from spanning vectors to equations and back
   - *Afterwards the reader can* show that a vector is not in a subspace by one functional
   - *Afterwards the reader can* decide whether an equation with right side zero follows from others of this kind
   - *Afterwards the reader can* translate a statement on sums of subspaces into one on intersections
   - *Needs* [Which measurements read off the coordinates?](#dual): The dual space and dual vectors.
   - *Needs* [Why is there always a basis?](#basis): Completing an independent set to a basis.
   - *Needs* [How much must two subspaces share?](#dimension): Dimensions of subspaces and quotients.
   - *Needs* [When can one map be computed from another?](#rank): A functional that is zero on the kernel of a map can be computed from the map.
   - *Leads to* [What is a point at infinity?](geometry.md#projective): There the points of a projective plane are the lines through zero of a space $V$ of dimension $3$. Its lines are the planes through zero. Annihilators turn these planes into the lines through zero of $V^*$, so points and lines change places.
   - *Leads to* [Do the subgroups find every field in between?](fields.md#galois): In a finite Galois extension the subgroups of its group and the fields between correspond one to one, and a larger subgroup belongs to a smaller field. Subspaces and their annihilators do the same in finite dimension. The proofs are different.
   - *For the writer:* Duality is met here by name: a statement about subspaces has a partner about annihilators, with sums and intersections exchanged and inclusions reversed. The refuted claim is true for a space of functionals of finite dimension. It breaks because a combination of the entries looks at finitely many places, and the sum of all entries looks at all of them, although it is a finite sum for each single sequence. The proof on combinations quotes lin.factor.same-loss from the first reading on rank. The last paragraph of lin.further.annihilators, on the double dual, belongs to the last reading and is left out here. The reader may be asked for the equations of the span of $(1,1,0)$ and $(0,1,1)$. Picture: subspaces of $V$ and of $V^*$ as two ladders side by side, one upside down.
3. **What does a map become among the measurements?** **Exists:** `dev.lin.dual.transpose.all-lamps-on`. 3 atoms.
   - *Answer:* A map in the other direction: first apply the map, then measure. Its kernel consists of the measurements that vanish on the image, and its image of those that vanish on the kernel. So injective and surjective change places, and the dual of a quotient is a subspace of the dual. In coordinates the matrix is transposed. Whether a system of equations has a solution can be tested among the measurements.
   - *Opening:* Lamps stand in a hall, each with a button. Pressing a button switches its own lamp and those of its neighbours. All lamps are off. Can one always reach the state in which all are on, whatever the arrangement of the lamps? Being neighbours is mutual. For three lamps in a row the middle button is enough. Try four in a row, and then a square of nine. It is always possible, and the proof never says which buttons to press.
   - *Afterwards the reader can* describe the kernel and the image of the dual map
   - *Afterwards the reader can* prove that a system can be solved by looking for an obstruction and finding none
   - *Afterwards the reader can* identify the functionals on a subspace and on a quotient
   - *Afterwards the reader can* transpose a matrix and say what was done to the map
   - *Needs* [What does a subspace become among the measurements?](#dual): Annihilators, and functionals that separate.
   - *Needs* [How can a whole subspace be made zero?](#adding-scaling): Maps out of a quotient.
   - *Helped by* [What prevents a system from being solvable?](#elimination): A system without solutions contains a combination of its equations that says $0=1$.
   - *Leads to* [Why is the row rank the column rank?](#rank): The matrix of the dual map is the transposed one, and the two maps have the same rank.
   - *Leads to* [What does a product know of its factors?](categories.md#uniqueness): The dual map goes the other way. So the two inclusions of $V$ and $W$ into $V\oplus W$ become two maps from $(V\oplus W)^*$ to $V^*$ and to $W^*$. With them $(V\oplus W)^*$ is a product of $V^*$ and $W^*$.
   - *For the writer:* The page derives that the matrix of the dual map in the dual bases is the transpose, in three lines: the coefficient of $b_j^*$ in $T^*(c_i^*)$ is $c_i^*(T(b_j))=a_{ij}$. The problem is x.lin.dual.lights. Say that the statement on combinations is the case of this one in which $T$ is the map of all readings. Its solution uses lin.systems.obstruction, which says that $Ax=b$ has a solution exactly if every row $y$ with $yA=0$ has $yb=0$. The page may state it as the case of a matrix of the statement on the kernel of the dual map together with the separation of a vector from a subspace. The field with two elements must be recalled there, with $1+1=0$. Picture: $V\to Y$ over $V^*\leftarrow Y^*$, with kernel and image in matching colours; and a small graph with lit and unlit lamps.
4. **Why does only the second dual come for free?** **Exists:** `dev.lin.dual.second.baskets-and-prices`. 5 atoms.
   - *Answer:* A vector can be evaluated by every functional, and this makes it a functional on functionals. No basis is chosen, and the rule fits every linear map. In finite dimension it is an isomorphism $V\to V^{**}$. The matchings of $V$ with $V^*$ come from bases, and no family of them fits even the zero map of a line. In infinite dimension evaluation is injective and not surjective.
   - *Opening:* A price list gives a number for every basket of goods. A basket also gives a number for every price list. So baskets measure price lists, and price lists measure baskets. Can one turn a basket into a price list? Copy the amounts: $2$ kilograms of flour become the price $2$ for a kilogram. Count in grams, and the same basket gives $2000$ for a gram.
   - *Afterwards the reader can* define the evaluation map and prove that it is linear, without a basis
   - *Afterwards the reader can* check that it fits a linear map, by testing with one functional
   - *Afterwards the reader can* show that no choice of matchings with the first dual fits all maps
   - *Afterwards the reader can* show that for an infinite basis some functional on $V^*$ is no evaluation
   - *Needs* [Which measurements read off the coordinates?](#dual): The dual basis, and its dependence on the basis.
   - *Needs* [What does a map become among the measurements?](#dual): The dual map.
   - *Leads to* [When are two categories the same?](categories.md#same-everywhere): For spaces of finite dimension evaluation is a natural isomorphism $V\to V^{**}$. So to take the dual twice is, up to natural isomorphism, to do nothing. Hence taking duals is an equivalence between these spaces with linear maps and the same spaces with all arrows reversed.
   - *Leads to* [Why does the double dual give the group back?](groups.md#duality-ab): For finite abelian groups the roots of unity take the place of the field, and again the second dual gives the group back by evaluation. The pattern is the same, and the theorem is another one.
   - *For the writer:* To fit a linear map $f$ means that both ways round a square agree. For the first dual $f^*$ goes backwards, so the only way round is $f^*\circ\varphi_W\circ f=\varphi_V$. Say this before the refuted claim. Say that a family of maps is called natural if it fits all linear maps, and leave the general definition to categories. The first refuted claim breaks at the zero map, or at any map that is not injective. The second breaks because there is a functional on $V^*$ with the value $0$ at all coordinate functionals and $1$ at the sum of the coordinates. Its witness uses Zorn's lemma. The part on countable sets may be left out. The reader may be asked to try the same with invertible maps only, and to test the map $x\mapsto2x$ on the real line. Picture: the square of $f$ and $f^{**}$ with the evaluations as its vertical sides.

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
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): Let $N$ be the set of solutions of $Ax=0$. If $Ax=b$ has a solution $u$, all its solutions together are the coset $u+N$. So the solution sets for all $b$ that are reached have the same size.
2. **What prevents a system from being solvable?** **Exists:** `dev.lin.systems.obstruction.no-solution`. 1 atoms.
   - *Answer:* One thing only: a combination of the equations that says $0 = 1$. If no combination does, there is a solution. Elimination finds one or the other. In terms of rank, the right side, added as a last column, brings one more pivot exactly when the reduced system contains such a row.
   - *Opening:* The equations $x + y = 1$ and $x + y = 2$ contradict each other, and subtracting shows it. In a system of a hundred equations nobody sees the contradiction. Must there be one that can be shown?
   - *Afterwards the reader can* prove that a system has no solution by exhibiting one combination
   - *Afterwards the reader can* decide solvability by comparing the rank of the matrix with that of the matrix and right side together
   - *Afterwards the reader can* show that the rank of the matrix alone does not decide it
   - *Needs* [How many solutions does a system of linear equations have?](#elimination): The reduced form, and that it has the same solutions.
   - *Leads to* [What do the zeros remember of an equation?](rings.md#nullstellensatz): For polynomial equations over an algebraically closed field the answer is the same. Finitely many of them have no common solution only if a combination says $0 = 1$, but now the factors are polynomials.
3. **Why does every road lead to the same reduced matrix?** **Exists:** `dev.lin.pivot.unique.same-form`. 5 atoms.
   - *Answer:* Because the matrix in reduced row echelon form can be described without the road. Its rows are determined by the space that the rows span, and row operations do not change that space. So for a given shape the reduced matrices classify all matrices up to row operations.
   - *Opening:* Two people reduce, over the rationals, the matrix with rows $(1,2)$ and $(3,4)$. After one step one of them has the rows $(1,2)$ and $(0,-2)$, the other $(0,\frac23)$ and $(3,4)$. Must they agree in the end?
   - *Afterwards the reader can* prove uniqueness from the row space
   - *Afterwards the reader can* decide whether two matrices can be turned into one another by row operations
   - *Afterwards the reader can* replace a sequence of operations by one invertible matrix
   - *Needs* [How many solutions does a system of linear equations have?](#elimination): Reduction to that form.
   - *Leads to* [When is a set of generators good enough?](rings.md#groebner): Polynomial equations in several unknowns have a reduced form too. After an order of the monomials is chosen, it depends only on the ideal that the equations generate.
4. **When is elimination a factorisation?** **Exists:** `dev.lin.pivot.lu.factorisation`. 9 atoms.
   - *Answer:* When no rows need to be exchanged. Then the steps collect into a lower triangular matrix $L$ with ones on the diagonal, and $A = LU$. For an invertible matrix this happens exactly when all its leading principal minors are nonzero. Taking the pivots out of $U$ gives $LDU$, with ones on the diagonals of $L$ and $U$, and these factors are unique. If rows must be exchanged, a permutation $P$ collects the exchanges and $PA = LU$, but there may be several such $P$.
   - *Opening:* To solve $Av = b$ for a thousand different $b$ one need not eliminate a thousand times. The steps can be written down once, as a matrix.
   - *Afterwards the reader can* find the $LU$ factorisation of an invertible matrix, or say from a minor why there is none
   - *Afterwards the reader can* collect row exchanges in a permutation matrix, moving the earlier multipliers along
   - *Afterwards the reader can* tell when the factors are unique
   - *Afterwards the reader can* compute a determinant from the pivots and the number of exchanges
   - *Needs* [How many solutions does a system of linear equations have?](#elimination): The steps that are collected.
   - *Helped by* [Why does every road lead to the same reduced matrix?](#elimination): A sequence of operations is one invertible matrix.
   - *Leads to* [How many ways can an element of $HK$ be written?](groups.md#fibres): That $L$ and $U$ are unique comes from two groups of matrices whose only common element is $I$. For any subgroups $H$ and $K$, an element $hk$ can be written in as many ways as $H \cap K$ has elements, by the same proof.

<a id="rank"></a>

### What is left of a map when both bases may be chosen?

If source and target are fixed and have finite dimension, one number, the dimension of the image. With suitable bases the map sends the first $r$ basis vectors of the source to the first $r$ of the target, and the others to zero. The same number $r$ counts independent columns, independent rows, and the products of a column and a row that one must add to get the matrix. It is the least dimension of a space through which the map can be led. Counting what a map kills in a subspace explains how it behaves for products.

*What belongs here.* A reading belongs if it concerns linear maps up to a change of both bases, or the rank of a matrix. Procedures for finding the rank belong with elimination.

1. **When can one map be computed from another?** **Exists:** `dev.lin.rank.factor.from-what-you-know`. 3 atoms.
   - *Answer:* $S$ can be computed from $T$, as $S=R\circ T$, exactly if $S$ forgets all that $T$ forgets, that is, $\ker T\subseteq\ker S$. It can be produced through $T$, as $S=T\circ R$, exactly if $T$ reaches all that $S$ reaches. With the identity for $S$ this says that an injective linear map can be undone afterwards, and that a surjective one can be prepared beforehand.
   - *Opening:* Someone tells you $x+y$ and $y+z$ for three unknown numbers. Can you compute $x-z$? And $x+y+z$? The first is the difference of the two. For the second, $(0,0,0)$ and $(1,-1,1)$ give the same two sums and different totals, so nobody can. Is there always either a formula or such a pair?
   - *Afterwards the reader can* decide from kernels whether one map determines another, and find the formula
   - *Afterwards the reader can* decide from images whether one map can be produced through another
   - *Afterwards the reader can* construct a map that undoes a given one on one side, and find all such maps
   - *Afterwards the reader can* explain why a one-sided inverse is an inverse if the dimensions are finite and equal
   - *Needs* [How can a whole subspace be made zero?](#adding-scaling): Kernels, images and complements.
   - *Needs* [What may a linear map do on a basis?](#basis): A linear map may be chosen on a basis.
   - *Leads to* [What does a subspace become among the measurements?](#dual): For functionals this says that an equation $f(v)=0$ follows from finitely many others of this form exactly if $f$ is a linear combination of their functionals.
   - *Leads to* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): A ring map factors through $R/I$ exactly if it sends $I$ to zero. For linear maps with $\ker T\subseteq\ker S$ one gets more: $S=QT$ with a linear $Q$ defined on the whole target of $T$, not only on its image, because the image has a complement.
   - *Leads to* [What if $ab=1$, but $ba$ is not $1$?](rings.md#first-rings): The linear maps of a space to itself form a ring, and the shift is an element with an inverse on one side only.
   - *For the writer:* The two statements are partners under duality: turn all arrows round, exchange kernel and image, and turn the inclusion round. Say so. For the second statement add that $R$ may be changed by any linear map into $\ker T$. In both proofs a choice is made, of a complement in one and of originals in the other, and over a field both choices can always be made. Over other rings they can fail. For the group of integers the surjective map to the two classes modulo $2$ has no homomorphism back that composes with it to the identity, because $1+1$ is $0$ there and only $0$ has this property in the integers. The example is the shift of sequences, where $S\circ T$ is the identity and $T\circ S$ is not. The reader may be asked for all $R$ with $R\circ T=\mathrm{id}$ for $T(x)=(x,2x)$. Picture: $V$, $Y$ and $Z$ as three discs, with the kernel of $T$ inside that of $S$.
2. **What is left when both bases are free?** **Exists:** `dev.lin.rank.normal.sixteen-matrices`. 3 atoms.
   - *Answer:* Between two fixed spaces of finite dimension only the rank. Begin with a basis of the image, take originals, and add a basis of the kernel. Complete the basis of the image to a basis of the target. In these bases the matrix has $r$ ones on the diagonal and zeros elsewhere. So two maps between these spaces are the same up to isomorphisms of source and target exactly if their ranks agree, and the $m$ by $n$ matrices fall into $\min(m,n)+1$ classes.
   - *Opening:* Over the field with two elements there are $16$ matrices with two rows and two columns. Allow row and column operations. Count two as the same if such operations lead from one to the other. How many are left? Guess before you read on. There are three: no one at all, one $1$ in the corner, and two on the diagonal. The three classes have $1$, $9$ and $6$ members.
   - *Afterwards the reader can* find bases that make a given map as simple as possible
   - *Afterwards the reader can* decide whether two matrices describe the same map in different bases
   - *Afterwards the reader can* give two square matrices of the same rank whose squares have different ranks
   - *Afterwards the reader can* over the field with two elements, count the two by two matrices of each rank and the invertible square matrices of any size
   - *Needs* [What does equal dimension buy?](#dimension): The count of kernel and image.
   - *Needs* [What does a matrix know about a map?](#basis): The matrix of a map, and how it changes.
   - *Needs* [Why does every road lead to the same reduced matrix?](#elimination): What remains if only row operations are allowed.
   - *Leads to* [How far does elimination get if it may not divide?](rings.md#pid-modules): With invertible changes of rows and columns a matrix over a field becomes a diagonal of ones and zeros. Over the integers it becomes a diagonal $a_1,a_2,\ldots$ in which each number divides the next, and these are determined up to sign.
   - *Leads to* [What does an eigenvalue depend on?](#invariant): With one basis for source and target the rank is only the beginning.
   - *Leads to* [When are two permutations conjugate?](groups.md#cycles): Two free bases leave only the rank, one basis for both sides leaves much more. For permutations the contrast is sharper. With separate names before and after, every permutation looks like the one that moves nothing. With the same names, the cycle lengths remain.
   - *For the writer:* This is a classification, and the page should say what that means: a list of all classes, and a way to find the class of a given map. Elimination allows a free basis only in the target, and then the whole reduced form remains. With both free the rank remains. The proof by operations continues where elimination stops and clears the rows with column operations. The statement for matrices is the statement for maps read in the standard bases, and the page says so. The proof by adapted bases that the comparison names is the proof shown for maps. Its remark on the integers can be left out. The numbers $1$, $9$, $6$ are found by hand: a matrix of rank $1$ is a nonzero column times a nonzero row, and there are $3\cdot3$ of them. Picture: the same map drawn twice, once with each basis vector sent to a combination and once with $r$ parallel arrows and the rest going to zero.
3. **Why is the row rank the column rank?** **Exists:** `dev.lin.rank.rows.thousand-rows`. 2 atoms.
   - *Answer:* Because both are the least number of products of a column and a row whose sum is the matrix, and this number treats rows and columns alike. A second reason uses functionals: the rows span the image of the dual map, and its rank is that of the map. Rows and columns live in different spaces, and the statement is a theorem.
   - *Opening:* Write a table with a thousand rows and a thousand columns and the number $(i+j)^2$ in row $i$ and column $j$. Then three columns are enough to combine all the others, because $(i+j)^2=i^2\cdot1+2i\cdot j+1\cdot j^2$. Three rows are enough as well. Here one sees why the numbers agree. Do they agree for a table without a formula?
   - *Afterwards the reader can* write a matrix of rank $r$ as a product through a space of dimension $r$
   - *Afterwards the reader can* bound the rank of a table by a formula for its entries
   - *Afterwards the reader can* prove the equality of the two ranks in two ways, and say what each proof explains
   - *Needs* [When can one map be computed from another?](#rank): Leading one map through another space.
   - *Needs* [What does a map become among the measurements?](#dual): The dual map and its kernel and image.
   - *Leads to* [How well can a matrix be compressed?](#svd): A table of measured numbers rarely has small rank, but it may be close to one that has.
   - *Leads to* [What does a recurrence know about its solutions?](combinatorics.md#series-memory): The table with the entries $(i+j)^2$ is made from one sequence, the squares. For a sequence $a_0,a_1,\ldots$ take the endless table with the entries $a_{i+j}$, where $i$ and $j$ start at $0$. It has finite rank exactly if the sequence satisfies, from its start, a linear recurrence with constant coefficients and without a constant term. If the sequence is not zero, the rank is then the least order of such a recurrence. For the squares, over the rational numbers, both are $3$.
   - *For the writer:* The comparison names four proofs. Two are shown. The proof by elimination is linked, and that by right angles needs an inner product with positive lengths, over the real numbers or, with conjugation, over the complex ones. The page can shorten the comparison to the first three. The example computes the rank from below with three columns, by hand. Say what a factorisation is for: a table of rank $r$ with $m$ rows and $n$ columns can be stored in $r(m+n)$ numbers, which saves space if $r$ is small. The reader may be asked for the rank of the table with the entries $2^{i+j}$. Picture: a large square written as a tall thin rectangle times a low wide one.
4. **How does rank behave under sums and products?** **Exists:** `dev.lin.rank.products.falling-ranks`. 3 atoms.
   - *Answer:* A product has at most the rank of each factor, and it loses at most what the middle space allows. A sum has at most the sum of the ranks. Frobenius's inequality compares what a factor costs in front of a smaller and of a larger image, and it says that the drops in the ranks of $A,A^2,A^3,\ldots$ never grow from one step to the next. The ranks of $AB$ and $BA$ can differ.
   - *Opening:* A square matrix $A$ has rank $3$, and its square has rank $2$. Can its cube be zero? $A$ takes its image, of dimension $3$, to the image of $A^2$, of dimension $2$. So it kills only one dimension there. In the smaller image of $A^2$ it kills at most one as well, and the cube has rank at least $1$.
   - *Afterwards the reader can* bound the rank of a product and of a sum from both sides
   - *Afterwards the reader can* rule out lists that cannot be the ranks of the powers of a matrix
   - *Afterwards the reader can* recognise a matrix with $A^2=A$ by two ranks
   - *Afterwards the reader can* give two matrices for which $AB$ and $BA$ have different ranks
   - *Needs* [What is left when both bases are free?](#rank): Rank as the dimension of the image.
   - *Needs* [How much must two subspaces share?](#dimension): The formula for two subspaces.
   - *Leads to* [What are the chains of a nilpotent operator?](#canonical): The drops in the ranks of the powers of a matrix with a power zero say how long its chains are.
   - *Leads to* [When does a distance come from a length?](analysis.md#nearness): Take real matrices with at least one row and one column. The distance $\operatorname{rank}(A - B)$ does not change if both matrices are shifted. Still it comes from no length of vectors, because for $A\ne0$ the length of $2A$ would be twice that of $A$, and the two have the same rank. There you see which two demands a distance must meet.
   - *For the writer:* The claim of the opening is settled by the problem x.lin.factor.falling-ranks. The other problem is x.lin.rank.idempotent. The refuted claim is tempting because $AB$ and $BA$ have the same sum of diagonal entries. It breaks because the image of one factor can lie in the kernel of the other in one order only. Picture: three spaces in a row with images that get narrower, and the part lost at each step shaded.
5. **How does the rank show without any choice?** *(tangent)* **Exists:** `dev.lin.rank.minors.root-in-the-answer`. 2 atoms.
   - *Answer:* In the determinants of the square parts of the matrix: the rank is the size of the largest square part whose determinant is not zero. Determinants are computed from the entries alone, so the rank does not change if one allows more scalars. If $Av=0$ has rational coefficients and a nonzero real solution, it has a nonzero rational one.
   - *Opening:* The equations $Av=0$ have rational coefficients, and someone has found a solution with $\sqrt2$ in it. Then there is one with fractions only, other than zero. The number $\sqrt2$ helped to find something that was there without it.
   - *Afterwards the reader can* find the rank of a small matrix from determinants
   - *Afterwards the reader can* carry a statement about solutions from a larger field to a smaller one
   - *Needs* [What does a linear map do to every volume?](#determinant): A square matrix is invertible exactly if its determinant is not zero.
   - *Needs* [Why is the row rank the column rank?](#rank): Choosing independent rows and independent columns.
   - *Leads to* [What does a small field see in a larger one?](fields.md#seen-from-below): To split a solution into $a+\sqrt2\,b$ with rational $a,b$ is to use $1,\sqrt2$ as a basis of $\mathbb Q(\sqrt2)$ over $\mathbb Q$. There every element of such a larger field also gives a linear map, the multiplication by it.
   - *For the writer:* This reading comes after the inquiry on determinants. The proof shown for the larger field uses elimination, which never leaves the smaller field. The argument with determinants is a second proof in one line. The set of matrices of rank at most $r$ is given by equations, all determinants of size $r+1$. Say this in one line, because it makes rank a matter of geometry. The reader may be asked for which numbers $t$ the matrix with rows $(1,t)$ and $(t,1)$ has rank $1$. Picture: a matrix with one square part marked in it.

<a id="determinant"></a>

### What does a determinant measure?

By how much a linear map multiplies volume, with a sign. In a space of dimension $n$ a volume gives a number to every $n$ vectors, is linear in each and is zero when two agree. All volumes are multiples of one. So a map from the space to itself changes all of them by the same factor, whatever basis is used, and this factor is its determinant. The rules for volumes and determinants need no division, so they hold over every commutative ring. The theorem on slides over a field, elimination, interpolation and the last step of Cramer's rule can divide. Over a ring one sees apart what a field confuses: a determinant that is not zero, one that kills nothing, and one that can be inverted.

*What belongs here.* A reading belongs if it treats the determinant as an alternating function or as a factor of volume, or computes it by these rules. Exterior powers, which hold the volumes of smaller lists of vectors, belong with grassmann. The measure of sets in real space belongs with measure, and the roots of $\det(t-A)$ with invariant.

1. **Why must an area have a sign?** **Exists:** `dev.lin.det.sign.two-squares`. 1 atoms.
   - *Answer:* Because areas over a common side are to be added. Then a side and its opposite must enclose areas that cancel. Two rules, that stretching a side stretches the area and that sliding a side along the other changes nothing, already force the area to be additive and fix it up to one factor. The next page does the same for $n$ vectors in $n$ dimensions.
   - *Opening:* On the unit side $(1,0)$ stand two unit squares, one with the side $(0,1)$ and one with the side $(0,-1)$. The sides add up to zero. Give the first square the area $1$. If areas add up as the sides do, the second has the area $-1$.
   - *Afterwards the reader can* turn a parallelogram into a rectangle by slides and read off its area, with the sign
   - *Afterwards the reader can* derive the formula $ad-bc$ from stretching and sliding
   - *Afterwards the reader can* explain why a volume is defined by the value zero for equal vectors and not by the change of sign
   - *Helped by* [How many solutions does a system of linear equations have?](#elimination): Slides and exchanges are the steps of elimination.
   - *Leads to* [What does a determinant do to volume?](analysis.md#measure): There the area of a set in the plane is defined by covering it with boxes, and the theorem that a linear map multiplies it by the size of the determinant joins the two meanings.
   - *For the writer:* The picture is a parallelogram that slides into a rectangle in two steps, beside two squares on either side of one line. The page stays with two vectors in a plane over a field and uses only coordinates in a basis. Problem: which functions obey sliding and, in place of stretching, $D(cv,w)=|c|D(v,w)=D(v,cw)$ in the real plane?
2. **Why are all volumes multiples of one?** **Exists:** `dev.lin.det.unique.twenty-seven-terms`. 5 atoms.
   - *Answer:* Expand all vectors in a basis. Every term in which a basis vector is repeated is zero, and the others differ from each other by exchanges. So the value at one basis decides all values, and the sum over permutations is what remains of the expansion. Stretching and sliding are again enough to force all this over a field. A list of more than $n$ vectors leaves no term at all, and therefore two finite bases have the same size, over any commutative ring in which $1\ne0$.
   - *Opening:* Multiply out a volume of three vectors in space, each a combination of three basis vectors. There are 27 terms. Which of them can be different from zero?
   - *Afterwards the reader can* find the formula with the sum over permutations by expanding, instead of remembering it
   - *Afterwards the reader can* prove that two functions of matrices are equal by checking that both are volumes and agree at one basis
   - *Afterwards the reader can* split a determinant along a block of zeros, and read off the determinant of a triangular matrix
   - *Afterwards the reader can* prove without dividing that a surjective linear map cannot raise the number of basis vectors
   - *Needs* [Why must an area have a sign?](#determinant): Two vectors in a plane, where every step can be drawn.
   - *Needs* [What is the sign of a permutation?](groups.md#cycles): Every permutation is a product of exchanges, and the parity of their number is always the same.
   - *Leads to* [What does a product know of its factors?](categories.md#uniqueness): The rules for a volume decide it up to a factor. The rule for a product $P$ of $X$ and $Y$ with its two projections decides it up to isomorphism, and between two such products exactly one isomorphism respects the projections.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): A unit of volume is chosen as an origin is chosen. From one unit of volume to another leads exactly one invertible factor, and to find it no choice is needed.
   - *For the writer:* The picture shows the 27 terms as cells of a cube, with the six that survive. That the sum over permutations is itself alternating is step 2 of the proof and must not be skipped, since otherwise there might be no volume except zero. The page meets a commutative ring and a module. Say first that a module is a vector space whose numbers come from a ring, that it need not have a basis, and that only modules with a finite basis occur here. Lane w6 defines both words. The theorem on shears compares two functions that obey the same rules, which spares all bookkeeping of signs. It uses that more than $k$ combinations of $k$ vectors are dependent (lane l1).
3. **What does a linear map do to every volume?** **Exists:** `dev.lin.det.maps.same-factor`. 3 atoms.
   - *Answer:* It multiplies all of them by one number, the determinant of the map. The number can be computed in any basis, because its description mentions none. Two maps in a row multiply their numbers. If the map is applied to one vector at a time and the results are added, the factor is the trace. Between two different spaces of the same dimension the number depends in general on the units of volume chosen in the two. Whether it is zero does not depend on them.
   - *Opening:* Multiplying by $3+\sqrt2$ is a linear map of the numbers $a+b\sqrt2$ with rational $a$ and $b$. In the basis $1,\sqrt2$ and in the basis $1,1+\sqrt2$ it has different matrices. Both have the determinant 7.
   - *Afterwards the reader can* find the determinant and the trace of a map that is given without a matrix
   - *Afterwards the reader can* prove that determinant and trace do not depend on the basis, without a formula for a change of basis
   - *Afterwards the reader can* prove that determinants are multiplied, by looking at volumes
   - *Needs* [Why are all volumes multiples of one?](#determinant): All volumes are multiples of one.
   - *Leads to* [How is a linear law of change solved?](#exponential): A theorem joins the two numbers. When the linear law $x'=Ax$ moves space, volume grows at each moment by the trace of $A$ times the volume reached. After the time $t$ the factor is the determinant of the movement, $e^{t\operatorname{tr}A}$.
   - *Leads to* [How many ideals have a given norm?](numbers.md#zeta-fields): Let $z=a+b\sqrt2\ne0$ with integers $a,b$. The size of the determinant of multiplication by $z$, $|a^2-2b^2|$, is the number of remainders modulo $z$. This is the norm of the ideal of all multiples of $z$, and there one counts ideals by their norm.
   - *Leads to* [What does a determinant do to volume?](analysis.md#measure): The factor for sets of real space is the absolute value of the determinant.
   - *For the writer:* The picture shows one map acting on three different parallelograms, each with its area before and after. The rule for matrices is the rule for maps, read in one basis. Say this in a line and do not prove both at length.
4. **What does a determinant say where one cannot divide?** **Exists:** `dev.lin.det.division.one-in-five`. 5 atoms.
   - *Answer:* Put the right side of a system in the place of one column. The new determinant is the unknown of that column times the old one. No division is needed until the last step. So a square matrix over a commutative ring can be inverted exactly when its determinant can, and it sends some nonzero column to zero exactly when something that is not zero, multiplied with the determinant, gives zero. Over a field exactly one of the two happens. Over the integers it may be neither.
   - *Opening:* The matrix with the rows $(3,1)$ and $(1,2)$ has the determinant 5. Over the rational numbers it can be inverted. Over the integers it reaches one column in five. Modulo 5 it sends $(1,2)$ to zero, and modulo 7 it can be inverted again.
   - *Afterwards the reader can* solve a system by Cramer's rule and say over which rings the answer makes sense
   - *Afterwards the reader can* invert a matrix modulo $m$, or find a column that is sent to zero
   - *Afterwards the reader can* decide with a volume whether vectors form a basis, and whether two real bases have the same orientation
   - *Afterwards the reader can* prove that a surjective linear map of $R^n$ to itself is injective, and give a ring with an injective one that is not surjective
   - *Needs* [Why are all volumes multiples of one?](#determinant): Linearity in one column, zero for two equal columns, and blocks of zeros.
   - *Needs* [What does a linear map do to every volume?](#determinant): The determinant of a product.
   - *Helped by* [What can one do with points when none of them is zero?](geometry.md#affine): Between two points without an origin there is exactly one shift. In the same way exactly one invertible factor leads from one volume to another, if both have invertible values at bases. In general neither the points nor these volumes have a preferred member.
   - *Leads to* [How does a matrix describe an abelian group?](groups.md#fg-abelian): Let $A$ be a square integer matrix with $\det A\ne0$. Put two integer columns into one class if their difference is $Ax$ for some integer column $x$. The classes form a finite abelian group with $|\det A|$ elements.
   - *Leads to* [Why does an operator satisfy its own polynomial?](#annihilate): The adjugate of $t-A$ proves that a matrix satisfies its own polynomial.
   - *For the writer:* The picture is the grid of integer points with the points that are reached. The proof of lin.volume.kernel is the longest of the inquiry. Do it first for size two, where the row $(a,b)$ gives the column $(-b,a)$. Commutativity is used throughout. Say so, and do not claim anything about other rings. The idea of a torsor is met here, and the page explains it: any two volumes with invertible values at bases differ by exactly one invertible factor, and in general none is preferred. If 1 is the only invertible number of the ring, there is only one such volume. Problem x.lin.volume.neighbours belongs here.
5. **How is a determinant computed cleverly?** **Exists:** `dev.lin.det.clever.seventy-seven-years`. 4 atoms.
   - *Answer:* Hardly ever from the sum over permutations, which has $n!$ terms. Over a field, slides and exchanges bring a matrix to triangular form, where one multiplies the diagonal entries and changes the sign once for each exchange. If both sides of a supposed formula are volumes, it is enough to compare them at one basis. If both are polynomials over the integers or over a field, neither is zero, their degrees agree and one divides the other, they differ by a constant factor. One coefficient that is not zero shows it.
   - *Opening:* A matrix of size 20 has more than two million million million permutations. A computer that adds a thousand million terms in a second would need about 77 years. Elimination needs less than three thousand multiplications and divisions.
   - *Afterwards the reader can* compute a determinant by slides, and count the exchanges
   - *Afterwards the reader can* use the determinant of Vandermonde to prove that a polynomial of degree less than $n$ over a field is known by its values at $n$ different points
   - *Afterwards the reader can* replace $\det(I_m+AB)$ by $\det(I_n+BA)$
   - *Needs* [Why are all volumes multiples of one?](#determinant): Slides, and blocks of zeros.
   - *Needs* [What does a linear map do to every volume?](#determinant): Products, and comparing two volumes at one basis.
   - *Needs* [What does a determinant say where one cannot divide?](#determinant): The adjugate matrix, for changing one column.
   - *Leads to* [What does electricity know about spanning trees?](combinatorics.md#spectra): Let $B$ have a column with $1$ and $-1$ for the ends of each edge of a finite graph, and leave out one row. By Cauchy and Binet $\det(BB^{\mathsf T})$ is a sum with $1$ for each spanning tree and $0$ for other sets of edges.
   - *Leads to* [Which triangles can be reached?](#invariant): If in a square matrix the whole block below the leading $k$ by $k$ block is zero, the first $k$ basis vectors span an invariant subspace.
   - *For the writer:* The picture shows an $m$ by $n$ matrix with one of its choices of $m$ columns marked. The formula of Cauchy and Binet for $m>n$ says that the determinant is zero, which is lin.volume.size once more. One proof of the determinant of Vandermonde by division uses unique factorisation of polynomials with integer coefficients. The page takes the proof that puts monic polynomials in place of the powers. Interpolation is proved on the page: the matrix that sends coefficients to values is the matrix of Vandermonde.
6. **What if all the signs are plus?** *(tangent)* **Exists:** `dev.lin.det.permanent.all-signs-plus`. 2 atoms.
   - *Answer:* The sum is called the permanent. It counts the ways to pair two sets along allowed pairs, and it is still linear in each column, but two equal columns need not make it zero. Over the integers the rule for products can fail, and a slide can change the permanent. For some patterns one can put factors such as $1$ and $i$ on the entries, so that the absolute value of a determinant counts all the same.
   - *Opening:* Three people and three tasks, and a list of who can do what. In how many ways can the tasks be given out? The answer is the formula for a determinant with every minus sign changed to plus.
   - *Afterwards the reader can* count perfect matchings of a small bipartite graph with a permanent
   - *Afterwards the reader can* say which step of the proofs about determinants fails when the signs are gone
   - *Needs* [Why are all volumes multiples of one?](#determinant): The sum over permutations.
   - *Helped by* [What does a linear map do to every volume?](#determinant): The rule for products, which fails here.
   - *Leads to* [What does electricity know about spanning trees?](combinatorics.md#spectra): A determinant counts spanning trees in polynomial time. For the exact number of perfect matchings in every graph no polynomial time method is known. Put the degrees of a finite graph on the diagonal and $-1$ for each edge, and leave out one row and the same column. The determinant is the number of spanning trees.
   - *Leads to* [How does one count what overlaps?](combinatorics.md#counting-means): Put $0$ on the diagonal of a table and $1$ everywhere else. Its permanent counts the ways to hand out $n$ hats so that nobody gets their own. Its determinant is $\pm(n-1)$. So that number of ways is odd exactly if $n$ is even.
   - *For the writer:* The page explains domino tilings of a board coloured in two colours, and what a bipartite graph is. It tells that no fast way is known to compute exactly the permanent of every matrix of zeros and ones over the integers. It quotes this and proves nothing about it.

## One operator

What an operator keeps, and the few numbers that name it.

<a id="invariant"></a>

### Which lines and subspaces does an operator keep?

An operator is a linear map from a space to itself, so it can be repeated. A line that it keeps shows it at its simplest: there the operator is multiplication by a number, the eigenvalue. In finite dimension the eigenvalues are the roots of one polynomial, so how many there are depends on the field. A subspace that is kept gives two operators, the restriction to it and the one on the quotient, and in the matrix it appears as a block of zeros. If the lines that are kept span the space, the operator has a diagonal matrix. If the polynomial at least splits into factors of degree one, the matrix can be made triangular.

*What belongs here.* A reading belongs if it is about subspaces that one operator maps into themselves, and lines above all. Polynomials that vanish at the operator belong with annihilate, the forms that remain when there are too few eigenvectors with canonical, several operators at once with several, and perpendicular eigenvectors with spectral.

1. **Which lines does a map keep?** **Exists:** `dev.lin.invariant.lines.ten-times`. 2 atoms.
   - *Answer:* Those of the vectors that the map only multiplies by a number. To find them, look for the numbers first. In finite dimension a number is an eigenvalue exactly when subtracting it from the operator destroys invertibility, and the determinant turns this into a polynomial equation. Eigenvectors for different numbers are independent, so there are at most as many numbers as the dimension.
   - *Opening:* A map of the plane doubles the vector $(1,-2)$ and multiplies $(1,1)$ by 5. Where does it send $(1,0)$? And where does the map end after it is applied ten times? Both answers are quick once $(1,0)$ is written with the two given vectors.
   - *Afterwards the reader can* find the eigenvalues and eigenvectors of a small matrix, and use them to compute its powers
   - *Afterwards the reader can* pass between the four ways to say that a number is an eigenvalue, and say which of them need finite dimension
   - *Afterwards the reader can* prove that eigenvectors for different eigenvalues are independent
   - *Afterwards the reader can* explain why the sum of an eigenvalue of one map and an eigenvalue of another need not be an eigenvalue of the sum of the maps
   - *Needs* [What does a determinant say where one cannot divide?](#determinant): A matrix over a field is invertible exactly when its determinant is not zero.
   - *Needs* [What does a linear map do to every volume?](#determinant): The determinant of a product, and why it does not depend on the basis.
   - *Leads to* [What does a prime see of a group action?](groups.md#fixed-points): Let $V\ne0$ be a finite space over the field with $p$ elements, and $T$ linear with $T^{p^k}=1$. By the congruence the number of fixed vectors is divisible by $p$. As $0$ is one, there is another: an eigenvector for the eigenvalue $1$.
   - *Leads to* [Why does the beginning not matter?](#positive-matrices): If all entries of a real square matrix are positive, the directions of $v,Av,A^2v,\dots$ tend to one line that is kept, for almost every vector $v$.
   - *Leads to* [What do the powers of a matrix do in the long run?](#exponential): Along an eigenvector the powers of a matrix are the powers of a number.
   - *For the writer:* The picture shows the plane with the two lines of the example, a vector, its two parts along the lines, and the image of each part. The definition of the characteristic polynomial is shown up to the minimal polynomial, which waits for the fourth page. A line says what the trace is, what monic means, and that determinants of matrices with polynomials as entries follow the same rules, as the pages on volume prove for every commutative ring. The definition of an invariant subspace is shown here for lines only.
2. **What does an eigenvalue depend on?** **Exists:** `dev.lin.invariant.field.quarter-turn`. 5 atoms.
   - *Answer:* Not on the basis, but on the field. A quarter turn of the plane keeps no real line and two complex ones. If every polynomial of degree at least 1 has a root in the field, every operator on a nonzero space of finite dimension has an eigenvalue. Over the real numbers such an operator keeps a line or a plane, and always a line if the dimension is odd. In infinite dimension there may be no line and no plane that is kept, whatever the field.
   - *Opening:* Turn the plane clockwise by a right angle. No line stays where it was. Now read the same matrix with complex numbers. The vector $(1,i)$ is sent to $i$ times itself.
   - *Afterwards the reader can* find the eigenvalues of one matrix over several fields
   - *Afterwards the reader can* prove without determinants that every operator on a nonzero complex space of finite dimension has an eigenvalue
   - *Afterwards the reader can* for a real matrix, find a real invariant plane from an eigenvector for an eigenvalue that is not real
   - *Afterwards the reader can* give an operator on a complex vector space that has no eigenvalue, and say where the proof breaks for it
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvalues are the roots of the characteristic polynomial.
   - *Helped by* [Where can such a function be largest?](analysis.md#holomorphic): Every operator on a complex space of finite dimension $n\ge1$ has an eigenvalue, because its characteristic polynomial has a complex root. That every nonconstant complex polynomial has a root is shown there.
   - *Leads to* [Why are characters orthogonal?](groups.md#characters): Let $T$ commute with an irreducible complex representation of a finite group. It has an eigenvalue $\lambda$. The group keeps the kernel of $T-\lambda$, so this is the whole space and $T=\lambda$. This lemma of Schur gives the orthogonality of the characters.
   - *Leads to* [Why does an operator satisfy its own polynomial?](#annihilate): The first relation among $v,Tv,T^2v,\ldots$ becomes a tool of its own.
   - *For the writer:* The page takes the proof that looks for the first relation, because it needs no determinant. The other proof is one line once the four ways to recognise an eigenvalue are known. The picture shows the quarter turn acting on real lines, none of which is kept by a single turn. The statement on $AB$ and $BA$ is here because it says for square matrices of the same size over a field that the two products have the same characteristic polynomial, hence the same eigenvalues. The page must say why the two products need not be similar: $A$ and $B$ with $AB=0$ and $BA\ne0$.
3. **What does a kept subspace look like in the matrix?** **Exists:** `dev.lin.invariant.blocks.deck-of-cards`. 1 atoms.
   - *Answer:* Like a block of zeros. Begin a basis with a basis of the subspace. Then the first columns have zeros below, one diagonal block shows what the operator does inside the subspace, and the other shows what it does to the quotient. Determinants and characteristic polynomials are multiplied. But the operator is not known from its two parts, and a kept subspace need not have a second one beside it.
   - *Opening:* Slide a square sideways along its base, so that $(x,y)$ goes to $(x+y,y)$. The base line is kept. Is there a second line through the origin that is kept?
   - *Afterwards the reader can* find an invariant subspace from zeros in a matrix, and bring a matrix to block form
   - *Afterwards the reader can* compute the characteristic polynomial from the subspace and the quotient
   - *Afterwards the reader can* give an invariant subspace that has no invariant complement
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvalues, and the characteristic polynomial of an operator.
   - *Needs* [Why are all volumes multiples of one?](#determinant): The determinant of a matrix with a block of zeros.
   - *Leads to* [What is a complement?](groups.md#complements): An invariant subspace need not have an invariant complement: the shear $(x,y)\mapsto(x+y,y)$ keeps only one line through $0$. Likewise a normal subgroup need not have a complement: in the cyclic group of order $4$ the subgroup of order $2$ has none.
   - *Leads to* [When does one vector carry the whole operator?](#annihilate): Subspaces that are kept are the submodules of a module over polynomials. The shear shows a module that is not a sum of smaller ones.
   - *Leads to* [When does the middle fall apart into the two ends?](algebra.md#sequences): A kept subspace always has a complement, but perhaps none that is kept too. There the same question is asked for clocks: can the classes be represented by elements whose sums stay among them? For eight hours, divided into even and odd, they cannot.
   - *For the writer:* The page recalls the quotient space and shows the second half of the definition of an invariant subspace, with the restriction and the operator on the quotient. It says that the shear and the identity have the same two parts. The dimension of the quotient is lin.dimension.quotient. The picture shows the matrix with its four blocks beside the subspace and the quotient drawn as a family of parallel lines. The idea of a quotient was met before and is used here: the operator acts on the parallel lines because it maps the subspace into itself. The example of differentiation contains spaces of infinite dimension, where there is no characteristic polynomial. Say so.
4. **When is there a basis of eigenvectors?** **Exists:** `dev.lin.invariant.diagonal.twice-is-nothing`. 3 atoms.
   - *Answer:* The eigenvectors for one eigenvalue form together with zero a subspace, its eigenspace, and the dimension of this is at most the multiplicity of the root. There is a basis of eigenvectors exactly when the polynomial has all its roots in the field and every one of these dimensions is as large as possible. It is enough that a product of factors $t-\lambda$ with different numbers $\lambda$ in the field vanishes at the operator. So over the complex numbers every operator of finite order has such a basis.
   - *Opening:* Transposing is a linear map on the square matrices of one size, at least two, and doing it twice changes nothing. Every real matrix is the sum of a symmetric one and one that changes its sign. So two eigenspaces fill the whole space. What happens to this argument in characteristic two?
   - *Afterwards the reader can* decide whether a matrix has a basis of eigenvectors over a given field
   - *Afterwards the reader can* find eigenspaces without a determinant when the operator satisfies a simple equation
   - *Afterwards the reader can* prove that the geometric multiplicity is never larger than the algebraic one
   - *Needs* [What does a kept subspace look like in the matrix?](#invariant): An invariant subspace gives a factor of the characteristic polynomial.
   - *Needs* [What does an eigenvalue depend on?](#invariant): The field decides which roots there are.
   - *Leads to* [What do characters count?](groups.md#characters): If a finite group $G$ acts linearly on $\mathbb C^d$, the trace $\chi(g)$ of each element is a sum of $d$ roots of unity. Such traces count: $xyx^{-1}y^{-1}=g$ has $|G|\sum_\chi\chi(g)/\chi(1)$ solutions $(x,y)$, summed over the irreducible characters.
   - *Leads to* [How do the factors of a polynomial split a space?](#canonical): What remains when the polynomial has a repeated factor.
   - *For the writer:* The picture shows the four parts of a two by two matrix sorted into the symmetric and the antisymmetric part. The minimal polynomial is explained here for the first time. A polynomial of an operator has the matrix that one gets by putting in the matrix of the operator, so the minimal polynomial does not depend on the basis. The page explains characteristic two, finite order and roots of unity in a line each. Both problems of the inquiry belong here, x.lin.invariant.transpose and x.lin.invariant.all-ones. The matrix of ones is where the characteristic of the field decides.
5. **Which triangles can be reached?** **Exists:** `dev.lin.invariant.flag.point-line-plane`. 3 atoms.
   - *Answer:* A triangular matrix of size $n$ says that the operator keeps each member of a chain of subspaces, with one of each dimension from $0$ to $n$, a line, a plane that contains it, and so on. Such a chain exists exactly when the characteristic polynomial splits into factors of degree one. The diagonal then lists the eigenvalues, each as often as it is a root. So the trace is their sum and the determinant their product. Over the complex numbers every operator in finite dimension has such a chain.
   - *Opening:* A matrix with zeros below the diagonal shows its eigenvalues at once. Can every matrix be brought to this form by a change of basis? The quarter turn cannot, over the real numbers.
   - *Afterwards the reader can* read a chain of invariant subspaces from a triangular matrix, and find such a basis step by step
   - *Afterwards the reader can* find the sum of the $k$-th powers of the eigenvalues, each taken as often as it is a root, from a trace
   - *Afterwards the reader can* prove that a triangular matrix satisfies its own characteristic polynomial
   - *Needs* [What does a kept subspace look like in the matrix?](#invariant): The operator on the quotient, where the next step is made.
   - *Needs* [What does an eigenvalue depend on?](#invariant): An eigenvalue exists as soon as the polynomial has a root.
   - *Leads to* [Why does an operator satisfy its own polynomial?](#annihilate): The statement on triangular matrices contains a product of factors that is zero, and with it proves the theorem of Cayley and Hamilton over the complex numbers.
   - *Leads to* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): With lengths, the basis can be chosen orthonormal, and for a real symmetric matrix the triangle is then diagonal.
   - *Leads to* [What do rings of beads know about prime numbers?](groups.md#fixed-points): The matrix $A$ with the rows $(0,0,1)$, $(1,0,1)$, $(0,1,0)$ consists of zeros and ones, so the trace of $A^k$ counts closed walks of $k$ steps between three points, each with a marked beginning. The diagonal is zero, so no walk stays at one point. For a prime $k$, turning the walks therefore sorts them into heaps of $k$, and $k$ divides the trace.
   - *For the writer:* The picture shows a point on a line on a plane, each mapped into itself. The page says what upper triangular means. Prove that a chain exists only if the polynomial splits: the diagonal entries are its roots, and they lie in the field. Problem: which matrices over the field with two elements can be made triangular?

<a id="annihilate"></a>

### Which polynomial equations does an operator satisfy?

An operator can be put into a polynomial, and in finite dimension some nonzero polynomial gives zero. All such polynomials are multiples of one, the minimal polynomial. Its roots are the eigenvalues, and its constant term decides whether there is an inverse. The characteristic polynomial is one of these multiples. If polynomials are read as scalars, the space with its operator becomes a module, and one vector may be enough to generate it.

*What belongs here.* A reading belongs if it draws conclusions from an equation $f(T)=0$, or finds one. Splitting the space by the factors of the polynomial, and normal forms, belong with canonical. Modules over other principal ideal domains belong with pid-modules. Power series of an operator belong with exponential.

1. **What does one equation tell about an operator?** **Exists:** `dev.lin.annihilate.equation.one-more-than-itself`. 1 atoms.
   - *Answer:* Which numbers can be eigenvalues, and how to write the inverse. An equation means $f(T)=0$ with a nonzero polynomial $f$. If it holds, every eigenvalue is a root of $f$. If the constant term of $f$ is not zero, solving the equation for it gives the inverse as a polynomial in $T$. If $T$ has an equation, it has a smallest one, all others are multiples of it, and all of its roots in the field are eigenvalues. In finite dimension there is always an equation. In infinite dimension there may be none, even if each vector has one of its own.
   - *Opening:* An operator satisfies $T^2=T+1$. What is its inverse? What can its eigenvalues be? Nothing else about it is known, not even the space.
   - *Afterwards the reader can* find the inverse and all possible eigenvalues from an equation
   - *Afterwards the reader can* prove that a polynomial vanishes at an operator exactly when the minimal polynomial divides it
   - *Afterwards the reader can* describe all operators with $T^2=T$, in any dimension
   - *Afterwards the reader can* give an operator without an equation, and one for which each vector has an equation and the operator has none
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvalues and eigenvectors.
   - *Helped by* [When is there a basis of eigenvectors?](#invariant): The minimal polynomial is met there for a matrix.
   - *Leads to* [Is there a field where nothing is missing?](fields.md#adjoin): The eigenvalues of $T$ in the field $K$ are the roots of its smallest equation in $K$, and there may be none. Every field lies in a larger one over which each polynomial of degree at least $1$ has a root.
   - *Leads to* [Why does an operator satisfy its own polynomial?](#annihilate): An equation that can be written down without searching.
   - *For the writer:* The picture shows a projection of the plane onto a line along another line, with one vector and its two parts. The page says in a line that polynomials in one operator commute with each other, since everything rests on that. It recalls the trace, and has one paragraph on dividing polynomials: division with remainder, irreducible and coprime polynomials, and unique factorisation, beside the same facts on whole numbers. The minimal polynomial of a matrix is that of the operator $x\mapsto Ax$.
2. **Why does an operator satisfy its own polynomial?** **Exists:** `dev.lin.annihilate.own.four-zeros`. 2 atoms.
   - *Answer:* Because $\chi_A(t)$ times the identity is a multiple of $tI-A$, if polynomials with matrices as coefficients are allowed. The other factor is the adjugate. Comparing coefficients and adding up makes everything cancel in pairs. This works over every commutative ring. Over a field it follows that the minimal polynomial has at most the degree $n$, and it has the same irreducible factors as the characteristic polynomial. One must not put the matrix for the variable inside the determinant.
   - *Opening:* For a two by two matrix, compute $A^2-(a+d)A+(ad-bc)I$. All four entries are zero, whatever the numbers were. The quick reason, that $\det(A\cdot I-A)=\det 0=0$, is wrong.
   - *Afterwards the reader can* use the characteristic polynomial to compute high powers and the inverse of a matrix
   - *Afterwards the reader can* say what is wrong with putting the matrix into the determinant, and give a function for which the same words prove something false
   - *Afterwards the reader can* find the minimal polynomial by testing the products of the factors of the characteristic polynomial
   - *Afterwards the reader can* bound the number of different powers of a matrix over a finite field
   - *Needs* [What does one equation tell about an operator?](#annihilate): The minimal polynomial and what it says.
   - *Needs* [What does a determinant say where one cannot divide?](#determinant): The adjugate, and determinants over a commutative ring.
   - *Leads to* [How do the factors of a polynomial split a space?](#canonical): Different irreducible factors cut the space into pieces.
   - *Leads to* [Why are the units modulo a prime cyclic?](groups.md#cyclic): An invertible $n$ by $n$ matrix over a field with $q$ elements has order at most $q^n - 1$. If $n = 1$ and $q$ is a prime, these matrices are the units modulo $q$, and some unit has exactly the order $q - 1$.
   - *For the writer:* The picture shows the $n+1$ equations between coefficients, one below the other, with the terms that cancel joined by lines. The page mentions the proof over the complex numbers by triangular matrices, which was met with the triangles. Problem x.lin.annihilate.finite-field belongs here.
3. **What do the powers of a nilpotent matrix show?** **Exists:** `dev.lin.annihilate.nilpotent.hundredth-power`. 3 atoms.
   - *Answer:* Nilpotent means that some power is zero. Then the power $n$ is already zero, the characteristic polynomial is $t^n$, and zero is the only eigenvalue if the space is not zero. In characteristic zero the traces of the first $n$ powers are zero only for nilpotent matrices. The trace also shows that no two matrices of size at least 1 have $AB-BA=I$ in characteristic zero, while differentiation and multiplication by $x$ satisfy this equation in infinite dimension.
   - *Opening:* A matrix of size 2 has its hundredth power equal to zero. Must its square be zero? And what if its entries are remainders modulo 4?
   - *Afterwards the reader can* decide whether a matrix is nilpotent, by its characteristic polynomial or by traces
   - *Afterwards the reader can* give a matrix that is not nilpotent although all its powers have trace zero, over a field of characteristic $p$
   - *Afterwards the reader can* prove that the identity of size at least 1 is not a commutator of matrices in characteristic zero, and give two operators for which it is
   - *Needs* [Why does an operator satisfy its own polynomial?](#annihilate): The two polynomials have the same irreducible factors.
   - *Needs* [What does a kept subspace look like in the matrix?](#invariant): The trace is the sum over two parts of the space.
   - *Leads to* [What are the chains of a nilpotent operator?](#canonical): The ranks of the powers describe a nilpotent operator completely.
   - *Leads to* [How many commutators can one nest before nothing is left?](groups.md#nilpotent): Only alike. A nilpotent group also reaches the trivial group after finitely many steps, but the steps are quotients by centres and not powers of one map.
   - *For the writer:* The picture shows a strictly triangular matrix whose zeros grow by one diagonal with each power. The page says what the characteristic of a field is. In the witness on commutators it takes the matrices of size $p$ directly, without a quotient. Problem x.lin.charpoly.two-by-two answers the opening. That the traces of $AB$ and $BA$ agree was proved with the determinant.
4. **When does one vector carry the whole operator?** **Exists:** `dev.lin.annihilate.cyclic.move-the-list`. 4 atoms.
   - *Answer:* If the vector and its images span the space. In finite dimension such a vector exists exactly when the minimal and the characteristic polynomial agree. In any case some vector has the minimal polynomial of the operator as its own. The matrix in the basis $v,Tv,T^2v,\ldots$ is then the companion matrix, which consists of ones, zeros and the coefficients of the polynomial with a minus sign, and only polynomials in $T$ commute with $T$.
   - *Opening:* The sequence $0,1,5,19,65,\ldots$ obeys $x_{m+2}=5x_{m+1}-6x_m$. Move it one place to the left, and again. Every solution of the recurrence is a combination of the sequence and its first shift.
   - *Afterwards the reader can* find a vector that generates the space under an operator, or prove that there is none
   - *Afterwards the reader can* write the operator in that basis, and read its polynomial from the matrix
   - *Afterwards the reader can* solve a recurrence whose polynomial has different roots in the field
   - *Afterwards the reader can* describe everything that commutes with an operator that has such a vector
   - *Needs* [What does one equation tell about an operator?](#annihilate): The minimal polynomial.
   - *Needs* [Why does an operator satisfy its own polynomial?](#annihilate): The minimal polynomial divides the characteristic polynomial.
   - *Leads to* [Is there a normal form when the eigenvalues are missing?](#canonical): Every space of finite dimension with an operator is a direct sum of pieces that one vector carries.
   - *Leads to* [How is a linear law of change solved?](#exponential): A linear differential equation with constant coefficients is the same story, with differentiation in the place of the shift.
   - *Leads to* [How large can a commuting family be?](#several): How many operators can commute with each other.
   - *For the writer:* The page proves in a line that the matrix of $T$ in the basis $v,Tv,\ldots,T^{n-1}v$ is the companion matrix of $\mu_v$: the last image $T^nv$ is the combination that $\mu_v(T)v=0$ gives. The older entries write $x$ for the variable, and the page writes $t$ throughout. The picture shows a chain of arrows from $v$ to $Tv$ to $T^2v$, with a last arrow that returns to a combination. The proof that some vector has the whole minimal polynomial is the longest. Do it first for a polynomial with two different irreducible factors. The word cyclic is the one used for groups, and the next page says why.
5. **What if polynomials are the scalars?** **Exists:** `dev.lin.annihilate.module.times-t`. 4 atoms.
   - *Answer:* Then a space with an operator is one object, a module over $K[t]$. The variable acts as the operator, and every operator gives such a module and every module such an operator. Kept subspaces are the submodules, the subspace generated by one vector is a quotient of $K[t]$, and similar matrices are isomorphic modules. So a question about matrices can be answered by a theorem about modules over a ring in which one can divide with remainder.
   - *Opening:* An abelian group is a module over the integers. Multiplying by 3 means adding three times. What is a module over $K[t]$? One must be able to multiply by numbers, and by $t$.
   - *Afterwards the reader can* pass from an operator to a module and back, and translate kept subspace, similar, and generated by one vector
   - *Afterwards the reader can* prove that a map is linear over the polynomials exactly when it respects the operators
   - *Afterwards the reader can* say which modules over $K[t]$ have finite dimension over $K$
   - *Needs* [When does one vector carry the whole operator?](#annihilate): The subspace that one vector generates.
   - *Needs* [What does a kept subspace look like in the matrix?](#invariant): Kept subspaces.
   - *Leads to* [When do two matrices describe the same operator?](rings.md#pid-modules): One theorem classifies the finitely generated modules over the integers and over $K[t]$. For the integers it gives the finite abelian groups, and here it gives normal forms of matrices.
   - *Leads to* [What are the subgroups of the integers?](groups.md#cyclic): A cyclic group is the integers with the multiples of one number identified. A cyclic subspace is the polynomials with the multiples of one polynomial identified. One theorem on modules with a single generator contains both.
   - *For the writer:* The picture is a table with two columns, one for abelian groups and one for operators: finite and of finite dimension, order of an element and minimal polynomial of a vector, exponent and minimal polynomial of the operator, order of the group and characteristic polynomial, cyclic group and cyclic subspace. The statement that operators and module structures are the same is a universal property of $K[t]$: a homomorphism of $K$-algebras out of it is given by the image of $t$, and this image can be chosen freely. A line says what a $K$-algebra is. The page explains the idea in this example. Lane w6 defines rings and modules. The page says in a line what an ideal is and what a quotient ring is, and that $\operatorname{ann}(v)$ consists of the multiples of $\mu_v$. It speaks of $K[t]$ only and leaves the generality of the statements, rings that need not commute, to the entries.

<a id="canonical"></a>

### When are two operators the same up to a change of basis?

In finite dimension, exactly when every polynomial in the one has the same rank as this polynomial in the other. The powers of the irreducible factors of the characteristic polynomial are enough. If the eigenvalues lie in the field, the ranks count the Jordan blocks. If not, they still count the pieces of a normal form that exists over every field. So no larger field can make two matrices similar that were not similar before.

*What belongs here.* A reading belongs if it cuts a space into pieces that one operator keeps, or compares two operators by such pieces. One equation of an operator belongs with annihilate. Several operators at once belong with several, and perpendicular pieces with spectral. The theorem on modules that covers operators and abelian groups together belongs with pid-modules.

1. **How do the factors of a polynomial split a space?** **Exists:** `dev.lin.canonical.primary.four-derivatives`. 3 atoms.
   - *Answer:* If the product of two polynomials without a common factor gives zero at an operator, the space is the direct sum of what the one factor kills and what the other one kills. The equation $af+bg=1$ is a recipe for the two parts of each vector. Going on in this way gives one piece for each irreducible factor of the minimal polynomial. If all these factors have degree one, the operator is a diagonalisable operator plus a nilpotent one that commutes with it, in exactly one way.
   - *Opening:* A function returns after four derivatives: $y^{(4)}=y$. Nothing else is known about it. Put $p=\frac12(y+y'')$ and $q=\frac12(y-y'')$. Then $y=p+q$, and $p''=p$ and $q''=-q$. Where does this recipe come from, and why does it work without solving anything?
   - *Afterwards the reader can* write a vector as a sum of parts that are killed by coprime polynomials
   - *Afterwards the reader can* find the piece of each irreducible factor of the minimal polynomial
   - *Afterwards the reader can* split an operator with all its eigenvalues in the field into a diagonalisable and a nilpotent part that commute, and compute its powers from them
   - *Afterwards the reader can* say why two equal factors do not split anything
   - *Needs* [What does one equation tell about an operator?](#annihilate): Polynomials in an operator, and the minimal polynomial.
   - *Needs* [When is there a basis of eigenvectors?](#invariant): The case of different factors of degree one.
   - *Needs* [What do the powers of a nilpotent matrix show?](#annihilate): Nilpotent operators.
   - *Helped by* [Which numbers can be reached from two?](numbers.md#division): For coprime integers $a$ and $b$ the equation $ax+by=1$ has a solution in integers.
   - *Helped by* [Which pairs of remainders occur?](rings.md#split-ring): The same equation takes a number apart into its remainders.
   - *Leads to* [What do many coprime ideals give?](rings.md#split-ring): The Chinese remainder theorem. The polynomials modulo the minimal polynomial are a ring that splits in this way. The projections onto the pieces are its primitive idempotents, and the sums of some of them are all its idempotents. It is one theorem, read once in the ring and once in the space on which the ring acts.
   - *Leads to* [How is a linear law of change solved?](#exponential): A homogeneous linear differential equation with constant coefficients asks for the kernel of a polynomial in the derivative, and here this kernel is cut into pieces.
   - *Leads to* [What are the chains of a nilpotent operator?](#canonical): What is left inside one piece after the eigenvalue is subtracted.
   - *For the writer:* The wrong turn is to cut $(t-1)^2$ as well. For $T=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ both factors $T-1$ kill the same line, and the plane is not the sum of the two kernels. The recipe fails because no combination of $t-1$ and $t-1$ is $1$. The picture shows a plane with two kept lines that are not perpendicular and one vector with its two parts, and beside it the shear, for which both lines have fallen together. The two parts must commute, or they are not the only ones: $\begin{pmatrix}1&0\\0&0\end{pmatrix}$ is also $\begin{pmatrix}1&-1\\0&0\end{pmatrix}+\begin{pmatrix}0&1\\0&0\end{pmatrix}$. The uniqueness in the last theorem uses that commuting diagonalisable operators share a basis, lin.operator.simultaneous. The page may avoid it: $D$ is a number on each $V_i$, and $D'$ commutes with $T$, so it maps $V_i$ into itself, and is diagonalisable there, so $D-D'$ is diagonalisable on $V_i$. Fact from elsewhere: coprime polynomials over a field have a combination that is $1$. Problem x.lin.operator.cube belongs here.
2. **What are the chains of a nilpotent operator?** **Exists:** `dev.lin.canonical.chains.impossible-ranks`. 2 atoms.
   - *Answer:* In finite dimension, lists in which the operator pushes each vector to the next one and the last one to zero. Together they form a basis. Such a basis need not be the only one, but the lengths of the chains are determined: the fall from the rank of one power to the rank of the next is the number of chains that are long enough. So these falls never become larger.
   - *Opening:* Somebody has a nilpotent matrix $N$ of size seven and reports that $N$ has rank $5$ and $N^2$ has rank $2$. Without seeing the matrix one can say that this is a mistake. Why?
   - *Afterwards the reader can* find a basis of chains for a nilpotent matrix
   - *Afterwards the reader can* read the lengths of the chains from the ranks of the powers, and the ranks from the lengths
   - *Afterwards the reader can* decide whether a list of ranks can occur
   - *Afterwards the reader can* explain why a longest chain has a kept complement and a shorter one need not have one
   - *Needs* [What do the powers of a nilpotent matrix show?](#annihilate): What nilpotent means, and that a power not later than the dimension is zero.
   - *Needs* [What does equal dimension buy?](#dimension): The dimensions of kernel and image add up.
   - *Helped by* [Which measurements read off the coordinates?](#dual): A linear function that is one at a given vector other than zero.
   - *Leads to* [Why is every finite abelian group a product of cyclic groups?](groups.md#fg-abelian): An abelian group whose order is a power of $p$ is a sum of cyclic groups. Multiplication by $p$ plays the part of the operator, and the proof by a longest chain carries over. The structure theorem over principal ideal domains contains both.
   - *Leads to* [What does a diagram show?](combinatorics.md#partitions): The lengths of the chains form a partition of the dimension, and the falls of the ranks form the partition with rows and columns exchanged.
   - *Leads to* [Which numbers decide whether two matrices are similar?](#canonical): The same count around each eigenvalue.
   - *For the writer:* The picture shows the chains as rows of dots, pushed to the right, with the last dot of each row falling off. The columns are the falls of the ranks. The wrong turn is to choose any basis of the kernel and to look for vectors that are sent to it. For $a\to b\to c\to0$ and $d\to0$ the kernel has the basis $c+d,d$, and neither vector is in the image. One must first choose what lies in the image. The proof through the image is shown in full. The proof by duality is told as the answer to a question: which vectors form the complement? The page after the next one uses it again. Partial derivatives in two variables are the example, with the surprise that the derivatives $\partial_x$ and $\partial_x+\partial_y$ have chains of the same lengths. Problem x.lin.operator.ranks belongs here, and its second part is the opening, so the page uses the first part or other numbers.
3. **Which numbers decide whether two matrices are similar?** **Exists:** `dev.lin.canonical.jordan.one-tiny-entry`. 3 atoms.
   - *Answer:* If all eigenvalues lie in the field, the ranks of the powers $(A-\lambda)^k$ for the eigenvalues $\lambda$. They count the Jordan blocks of each size, and two matrices with equal blocks are similar. The characteristic and the minimal polynomial are enough up to size three, and from size four on they are not.
   - *Opening:* The matrices $\begin{pmatrix}1&\varepsilon\\0&1\end{pmatrix}$ with $\varepsilon\ne0$ are all similar to each other, for $\varepsilon=1$ and for $\varepsilon=10^{-100}$. Only for $\varepsilon=0$ something else happens. What does not change while $\varepsilon$ becomes smaller, and what jumps?
   - *Afterwards the reader can* find the Jordan form of a matrix from ranks, without finding a basis
   - *Afterwards the reader can* decide whether two matrices with known eigenvalues are similar
   - *Afterwards the reader can* give two matrices with the same characteristic and the same minimal polynomial that are not similar
   - *Afterwards the reader can* say why the Jordan form cannot be read from rounded numbers
   - *Needs* [How do the factors of a polynomial split a space?](#canonical): One piece for each eigenvalue.
   - *Needs* [What are the chains of a nilpotent operator?](#canonical): Chains and their count.
   - *Needs* [Why does an operator satisfy its own polynomial?](#annihilate): The characteristic polynomial gives zero at the operator.
   - *Leads to* [When are two permutations conjugate?](groups.md#cycles): Two permutations are conjugate exactly if they have equally many cycles of each length. There too one asks which change of names leads from one to the other, and the answer is a list of lengths. The two theorems are only alike.
   - *Leads to* [Where must the eigenvalues lie?](#perturb): The eigenvalues of a slightly changed matrix stay near the old ones, although the blocks can change at once.
   - *Leads to* [What does the hyperbolic plane look like from inside?](geometry.md#hyperbolic): The real matrices of size two with trace $0$ and determinant $1$ form two sheets of a surface. If only matrices of determinant $1$ may change the basis, each sheet is one class. Such a matrix moves the upper half plane and fixes one point there, and this makes each sheet a copy of that plane.
   - *For the writer:* The picture shows the real matrices $\begin{pmatrix}x&y\\z&-x\end{pmatrix}$ as points of space, with the surfaces on which $x^2+yz$ is constant. For every value that is not zero the surface is one class of similar matrices. For the value $0$ it is a cone, and it consists of two classes: the tip, and all the rest. The shear $S$ itself has the trace two. But $S-1$ lies on the cone, and its class comes as near to the zero matrix as one likes. So the class of $S$ comes as near to the identity as one likes. The wrong turn is that the two polynomials decide, tested on sizes one, two and three, where it is true, and broken at size four by the blocks $2,2$ and $2,1,1$. The proof of the theorem on sizes up to three is given here for eigenvalues in the field, by the sizes of the blocks. The general case follows from the next page, and the page says so.
4. **Is there a normal form when the eigenvalues are missing?** **Exists:** `dev.lin.canonical.cyclic.six-of-168`. 2 atoms.
   - *Answer:* Yes. The images $v,Tv,T^2v,\dots$ of a vector that needs the whole minimal polynomial span a piece, and a linear function that sees only the end of its chain gives a complement that the operator keeps. So the space is a sum of cyclic pieces whose polynomials divide each other. There is only one such list, and it decides whether two matrices are similar.
   - *Opening:* There are $168$ invertible matrices of size three with entries $0$ and $1$, calculated modulo $2$. How many of them are really different, if a change of basis does not count? Six. One can name the six without looking at a single matrix.
   - *Afterwards the reader can* split off a cyclic piece with a complement that the operator keeps
   - *Afterwards the reader can* write down the list of polynomials and the block matrix of an operator
   - *Afterwards the reader can* list all classes of similar matrices of a small size over a finite field, and their sizes
   - *Afterwards the reader can* explain why the kernel of an irreducible factor may have no kept complement
   - *Needs* [What are the chains of a nilpotent operator?](#canonical): The proof by duality for a longest chain.
   - *Needs* [When does one vector carry the whole operator?](#annihilate): Cyclic vectors, companion matrices, and a vector that needs the whole minimal polynomial.
   - *Needs* [Which measurements read off the coordinates?](#dual): A linear function with prescribed values on a basis.
   - *Helped by* [What if polynomials are the scalars?](#annihilate): The space as a module over the polynomials.
   - *Leads to* [When do two matrices describe the same operator?](rings.md#pid-modules): The same theorem for all principal ideal domains. With whole numbers in place of polynomials it lists the finite abelian groups.
   - *Leads to* [How many invertible matrices are there?](groups.md#gl): The classes of similar invertible matrices are the conjugacy classes of the group of invertible matrices, and $1+21+42+56+24+24=168$ is its class equation.
   - *Leads to* [Can more numbers make two matrices similar?](#canonical): The ranks that make the list unique also compare two fields.
   - *For the writer:* The picture shows a chain $v,Tv,\ldots,T^{d-1}v$ and a linear function $\varphi$ that is $0$ at all its members but the last. The wrong turn is to treat an irreducible polynomial $p$ like an eigenvalue and to split off the kernel of $p(T)$. For the companion matrix of $(t^2+1)^2$ over the real numbers this plane is the only kept subspace except $\{0\}$ and the whole space, so it has no kept complement. The page proves parts (a) and (b) of the theorem and leaves (c) and (d) to the next page. That the list is unique rests on the rank count lin.canonical.rank-count, whose proof stands on the next page. This page gives the idea in the case of one irreducible polynomial, or shows by a count of ranks that the six matrices of the opening are really different. The proof through modules, mod.pid.rational-form.proof, is named in the margin.
5. **Can more numbers make two matrices similar?** **Exists:** `dev.lin.canonical.fields.a-real-one`. 4 atoms.
   - *Answer:* No. Two matrices are similar exactly if every polynomial has the same rank at both, and a rank does not change when the field becomes larger. For the same reason every matrix is similar to its transpose. If only whole numbers are allowed in the change of basis and in its inverse, the answer is different.
   - *Opening:* Two real matrices are connected by a complex change of basis $P=X+iY$. Is there a real one? Try $X$: it may fail to be invertible, and so may $Y$. But $\det(X+zY)$ is a polynomial in $z$ that is not zero at $z=i$. So it has only finitely many roots, and some real number $r$ gives an invertible matrix $X+rY$.
   - *Afterwards the reader can* test two matrices for similarity by finitely many ranks
   - *Afterwards the reader can* pass from a complex change of basis to a real one
   - *Afterwards the reader can* prove that a matrix is similar to its transpose
   - *Afterwards the reader can* give two integer matrices that are similar over the rational numbers and not over the integers
   - *Needs* [Is there a normal form when the eigenvalues are missing?](#canonical): Cyclic pieces whose polynomials divide each other.
   - *Needs* [Which numbers decide whether two matrices are similar?](#canonical): The count of blocks by ranks.
   - *Needs* [How does the rank show without any choice?](#rank): The rank is the same over a larger field.
   - *Helped by* [What does a form say without lengths?](#nearest): Symmetric bilinear forms.
   - *Leads to* [What becomes of a prime number?](numbers.md#ideals): The two integer matrices with square $-5$ belong to two classes of ideals in the numbers $a+b\sqrt{-5}$. A theorem of Latimer and MacDuffee, quoted, matches such classes of matrices with classes of ideals.
   - *Leads to* [How is a form made diagonal?](#quadratic): The invertible matrix $S$ with $SA=A^{\mathsf T}S$ can be chosen symmetric. So every operator on a space of finite dimension is self-adjoint for some nondegenerate symmetric bilinear form.
   - *For the writer:* The proof of the opening needs infinitely many numbers. The wrong turn is to use it over every field: with two elements in $K$ and four in $L$, the matrix $P$ with $1,\omega,\omega^2$ on the diagonal connects $I$ with $I$, and no member of its family over $K$ is invertible (problem x.lin.canonical.real-similar). The theorem stays true, and ranks prove it. The picture is a table of ranks of $p(A)^e$ that does not change when the field grows, and for the integers the two lattices of the points $v,Av$: one contains a pair with area $1$, the other does not. The integer example is computed with $x^2+5y^2$ and $2x^2+2xy+3y^2$. The page shows Frobenius's symmetric $S$ for one cyclic piece only.
6. **Which operators have square roots?** *(tangent)* **Exists:** `dev.lin.canonical.squares.a-few-zeros`. 2 atoms.
   - *Answer:* Over the complex numbers in finite dimension, every invertible one, and of the others exactly those for which no odd number occurs twice in a row among the falls of the ranks of $1,T,T^2,\ldots$. Squaring cuts a chain into two halves that are equal or differ by one, and the condition says that the halves can be put together again.
   - *Opening:* The matrix $\begin{pmatrix}0&1\\0&0\end{pmatrix}$ has no square root, not even with complex entries. Add a row and a column of zeros. The new matrix of size three has one. What did the zeros contribute?
   - *Afterwards the reader can* decide from ranks whether a complex matrix is a square
   - *Afterwards the reader can* find a square root of an invertible matrix with one Jordan block
   - *Afterwards the reader can* explain why a nilpotent operator that is not zero has no roots of high order
   - *Needs* [What are the chains of a nilpotent operator?](#canonical): Chains, and their count by ranks.
   - *Needs* [How do the factors of a polynomial split a space?](#canonical): The nilpotent and the invertible part of an operator.
   - *Needs* [Which numbers decide whether two matrices are similar?](#canonical): Jordan blocks.
   - *Helped by* [What is the square root of a positive operator?](#spectral): A square root that can be chosen in one preferred way.
   - *Leads to* [How is a linear law of change solved?](#exponential): An invertible complex matrix is even an exponential $e^L$, and then $e^{L/2}$ is a square root.
   - *For the writer:* The picture shows a chain of five dots and the steps of length two, which make a chain of three and a chain of two. The wrong turn is to use the series for $\sqrt{1+t}$ at the eigenvalue $0$ as well, where one would have to divide by the eigenvalue. The reading begins from the falls of the ranks: if $T=S^2$, the powers of $T$ are every second power of $S$, so each fall of $T$ is the sum of two neighbouring falls of $S$. The falls of $S$ never grow, and the rest is arithmetic. Cross and Lancaster gave a condition of this kind for complex matrices in 1974. Only the abstract was seen, so the page says no more than this. Problem x.lin.canonical.late-roots belongs here.

<a id="several"></a>

### When can several operators be made simple at once?

Operators that share a basis of eigenvectors commute. For diagonalisable operators on a space of finite dimension the converse holds, for any number of them. The reason is that an operator which commutes with $T$ keeps every eigenspace of $T$. If the operators are not diagonalisable, but their characteristic polynomials split into factors of degree one, commuting still gives a common triangle. How many independent matrices can commute with each other is a different question, and its answer grows like a quarter of $n^2$.

*What belongs here.* A reading belongs if it speaks of two or more operators on one space that commute. What commutes with one operator that has a cyclic vector belongs with annihilate, and operators that belong to the elements of a group and need not commute belong with complete-reducibility.

1. **What do commuting operators share?** **Exists:** `dev.lin.several.shared.four-numbers-of-yours`. 2 atoms.
   - *Answer:* In finite dimension commuting diagonalisable operators share a basis of eigenvectors. An operator that commutes with $T$ maps each eigenspace of $T$ into itself, so it can be studied there, where the dimension is smaller. If the operators are self-adjoint, the basis can be chosen orthonormal. A single eigenvector of one of them need not be an eigenvector of the others.
   - *Opening:* Think of any four real numbers $a,b,c,d$, and put them into a square of four rows, $(a,b,c,d)$, $(b,a,d,c)$, $(c,d,a,b)$, $(d,c,b,a)$. The eigenvectors of your matrix are $(1,1,1,1)$, $(1,-1,1,-1)$, $(1,1,-1,-1)$ and $(1,-1,-1,1)$. How can one know them before the numbers are said?
   - *Afterwards the reader can* find the eigenvectors of a matrix from operators that commute with it
   - *Afterwards the reader can* prove that commuting diagonalisable operators have a common basis of eigenvectors, in two ways
   - *Afterwards the reader can* say which hypothesis fails when there is no such basis
   - *Afterwards the reader can* replace several commuting operators by one, over an infinite field
   - *Needs* [When is there a basis of eigenvectors?](#invariant): Diagonalisable operators, their eigenspaces, and that the restriction of such an operator to a kept subspace is again diagonalisable.
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): Eigenspaces of a self-adjoint operator are perpendicular.
   - *Leads to* [How large can a commuting family be?](#several): If there is no basis of eigenvectors, commuting operators share less, and there can be more of them.
   - *Leads to* [Why are characters orthogonal?](groups.md#characters): If a finite abelian group acts by linear maps on a complex space of finite dimension, all its elements are diagonal in one basis. In the example the group consists of $1,P,Q,PQ$, and the four rows of signs are its characters.
   - *Leads to* [How much of each wave is in a function?](analysis.md#fourier-series): Turning the circle by any angle commutes with turning it by any other. The waves are the functions that every turn only multiplies by a number.
   - *For the writer:* Write the matrix as $a+bP+cQ+dPQ$, where $P$ exchanges the first two and the last two coordinates and $Q$ exchanges the two halves. The refuted hope is that every eigenvector of $P$ is one of $Q$: $(1,1,0,0)$ is not. It is right if the eigenspace is a line. The two proofs, by induction and by products of projections, get a map. The projections for the example are $\frac14(1\pm P)(1\pm Q)$, so a vector is split into four by averages with signs. Problem: over an infinite field one operator can stand for all. Over the field with two elements it cannot, already for the diagonal matrices of size three.
2. **How large can a commuting family be?** *(tangent)* **Exists:** `dev.lin.several.size.five-of-size-four`. 2 atoms.
   - *Answer:* At most $\lfloor n^2/4\rfloor+1$ independent matrices of size $n$ can commute with each other, over every field, and this number is reached. Diagonalisable matrices reach only $n$, and so do the polynomials in one matrix. The large families consist of the multiples of the identity and of blocks in a corner, whose products are all zero.
   - *Opening:* Find as many independent matrices of size four as you can, any two of which commute. The diagonal matrices give four. The powers of one matrix give at most four. Can there be five?
   - *Afterwards the reader can* write down a commuting family of the largest size
   - *Afterwards the reader can* prove that commuting operators have a common eigenvector when their polynomials split, and then a common triangle
   - *Afterwards the reader can* follow a proof by induction that removes a row and a column
   - *Afterwards the reader can* explain why a larger field does not change the count
   - *Needs* [What do commuting operators share?](#several): An operator that commutes with $T$ keeps the eigenspaces of $T$.
   - *Needs* [Which triangles can be reached?](#invariant): A chain of kept subspaces, and what a triangular matrix says.
   - *Needs* [When does one vector carry the whole operator?](#annihilate): What commutes with an operator that has a cyclic vector.
   - *Needs* [What does a subspace become among the measurements?](#dual): The dimensions of a subspace and of the functionals that vanish on it add up to the dimension of the space.
   - *Leads to* [How many commutators can one nest before nothing is left?](groups.md#nilpotent): Among groups of matrices the same corner blocks give large commutative subgroups, one step from the identity.
   - *Leads to* [When does a triangle appear?](combinatorics.md#turan): Only alike. A graph on $n$ points without a triangle has at most $\lfloor n^2/4\rfloor$ edges, and the largest one also joins two halves completely.
   - *For the writer:* The proof reduces to triangular matrices over a larger field. That the dimension does not change is lin.rank.extension-field, in the margin. Show the induction first with numbers: from $n-1$ to $n$ the bound grows by $\lfloor n/2\rfloor$. Rows from the one kernel and columns from the other must have the product zero, and a space of rows that kills a space of columns has at most the complementary dimension. The first surprise is $n=4$, for up to three the bound is $n$.

<a id="exponential"></a>

### What does it mean to take the exponential of an operator?

It means to follow the law $x'=Ax$ for one unit of time. The solution that starts at $x_0$ is $e^{tA}x_0$, and to see it one splits the space, over the complex numbers, into parts on which $A$ is a number $\lambda$ plus a nilpotent operator $N$. One takes the factor $e^{\lambda t}$ out. The series for $e^{tN}$ stops, and the motion is $e^{\lambda t}$ times a polynomial in $t$. This settles what happens in the long run: everything dies out exactly if all eigenvalues have negative real parts, although some disturbances may grow at first. And it raises the question back, which maps can be reached by following a law that never changes.

*What belongs here.* A reading belongs if it asks about a linear law with finitely many numbers, in steps or in continuous time. That the exponential series converges and solves the law, also for a bounded operator on a Banach space, is proved in *What is a space whose points are maps?* One number and its rate stand in *How does one read the future from a rule for the rate?*, what a law that is not linear does near a point in *What happens near a point that stays put?*, and operators that are not bounded in *When does an operator generate a motion?*

1. **How is a linear law of change solved?** **Exists:** `dev.ana.ode.exponential.ball-on-the-ice`. 3 atoms.
   - *Answer:* By splitting the space. If $(A-\lambda)^mv=0$, then $e^{tA}v=e^{\lambda t}\bigl(v+t(A-\lambda)v+\cdots+\frac{t^{m-1}}{(m-1)!}(A-\lambda)^{m-1}v\bigr)$, a finite sum, and over the complex numbers every vector is a sum of such $v$. So a linear law in finitely many numbers knows only three things: growing or dying, turning, and powers of $t$. One number is known without solving anything: for a real $A$ every volume is multiplied by $e^{t\operatorname{tr}A}$.
   - *Opening:* Three motions. The money in a bank that pays at every moment, a horse on a carousel, and a ball that rolls on ice. The first grows faster and faster, the second comes back, the third moves the same way in each second. One and the same formula, $e^{tA}x_0$, describes all three. Where is the $e$ in the ball on the ice?
   - *Afterwards the reader can* calculate $e^{tA}$ for a matrix $A$ of size two from $A$ and its eigenvalues, without a basis of eigenvectors
   - *Afterwards the reader can* solve $x'=Ax$ by splitting the starting vector into parts that a power of $A-\lambda$ kills
   - *Afterwards the reader can* say which functions of $t$ can occur in a solution, and which cannot
   - *Afterwards the reader can* find the factor by which volumes grow from the trace alone
   - *Needs* [What can one do in a space whose points are maps?](analysis.md#operators): The exponential series of a map converges, and $e^{tA}x_0$ is the only solution.
   - *Needs* [How do the factors of a polynomial split a space?](#canonical): Over the complex numbers the space is a sum of parts on which $A$ is a number plus a nilpotent operator.
   - *Needs* [What does a linear map do to every volume?](#determinant): The determinant is the factor for volumes, and the trace.
   - *Helped by* [Which triangles can be reached?](#invariant): A triangular matrix shows its eigenvalues on the diagonal.
   - *Helped by* [Why does an operator satisfy its own polynomial?](#annihilate): For size two, a matrix satisfies its characteristic polynomial.
   - *Leads to* [What does an equation with many derivatives ask?](#exponential): One number $x$ with $x''=ax+bx'$ and constant $a,b$ follows such a law, and there powers of $t$ appear by themselves.
   - *Leads to* [What can a turning number prove?](topology.md#loops-first): For a fixed $t$ the map $e^{tA}$ can be led back to the map that does nothing through invertible maps, by letting the time run back to $0$. So its determinant is positive if $A$ is real.
   - *Leads to* [What is the exponential of an unbounded operator?](analysis.md#evolution): Heat also follows a linear law, but its operator is not bounded, and the series is no longer available for every start.
   - *Leads to* [What does it forget last?](probability.md#chains): A random walk that may jump at any moment follows a linear law for its chances. The columns of the matrix have the sum zero, because no chance is lost.
   - *For the writer:* The ball is $x'=v$, $v'=0$, with $N^2=0$ and $e^{tN}=1+tN$. In the plane of place and velocity a square of starts is sheared, and its area stays. The wrong turn is to believe that only $e^{\lambda t}$ can occur, and to look for a basis of eigenvectors. It breaks for the ball. For size two give the two formulas: $e^{tA}=e^{\lambda t}(1+t(A-\lambda))$ for one eigenvalue, and $e^{tA}=e^{\lambda t}P+e^{\mu t}(1-P)$ with $P=\frac{A-\mu}{\lambda-\mu}$ for two. The convergence of the series is not done again, and ana.ode.false-sum is refuted there too, with the same two matrices; link the carousel. The second proof of the determinant formula, that $\det e^{tA}$ satisfies $d'=\operatorname{tr}(A)d$, is the one that explains. The picture shows the three laws as three fields of arrows. Part (c) of lin.further.exponential-parts, on Jordan blocks, may stay in the statement and is not needed on the page.
2. **What does an equation with many derivatives ask?** **Exists:** `dev.ana.ode.constant-coefficients.the-lost-solution`. 2 atoms.
   - *Answer:* Which functions a polynomial in the derivative turns into zero. If the polynomial has the root $\lambda$ exactly $m$ times, it kills $e^{\lambda t}$ times every polynomial of degree less than $m$, and over the complex numbers nothing is killed but sums of such functions. For sequences the shift takes the place of the derivative. A root $\lambda\ne0$ gives $\lambda^j$ times such polynomials in $j$, and a root $0$ that occurs $m$ times leaves only the first $m$ terms free. If something pushes from outside, one adds what has become of the beginning and what has become of all pushes since then.
   - *Opening:* A heavy door with a closer. If the closer is weak, the door swings through several times. If it is strong, the door creeps. Somewhere between them is a setting at which the slowest part of the motion dies out as fast as possible. At exactly this setting something odd happens to the mathematics: one of the two solutions is lost.
   - *Afterwards the reader can* write down all solutions of a linear equation with constant coefficients from the roots of a polynomial
   - *Afterwards the reader can* do the same for a recurrence, and find a formula for its terms
   - *Afterwards the reader can* explain why a double root brings a factor $t$, by letting two roots come together
   - *Afterwards the reader can* find the answer to a push from outside as an integral over the past
   - *Needs* [How is a linear law of change solved?](#exponential): The exponential solves the law, and powers of $t$ occur.
   - *Needs* [How do the factors of a polynomial split a space?](#canonical): The factors of a polynomial split the kernel.
   - *Helped by* [When does one vector carry the whole operator?](#annihilate): One equation for one sequence is one matrix with a cyclic vector.
   - *Leads to* [What can one read off a denominator?](combinatorics.md#generating): The same formula for the terms of a recurrence comes from splitting a fraction into partial fractions. In both, a fraction that still has a double pole after cancelling brings a factor that grows with the index.
   - *Leads to* [How long can a rule with a short memory go on before it repeats?](fields.md#finite-fields): Over a finite field the solutions of a recurrence repeat in the end, and from the beginning if the last coefficient is not zero. The question becomes after how many steps.
   - *Leads to* [How does a system answer a sudden push?](analysis.md#to-algebra): The function that is integrated against the push is the answer to one sudden push.
   - *For the writer:* The door is $y''+2cy'+y=0$. The roots are $-c\pm\sqrt{c^2-1}$. The slower of the two rates of dying out is $c$ for $c\le1$ and $c-\sqrt{c^2-1}<1$ for $c>1$, so for $c>0$ it is largest at $c=1$. This is what best means here. (If the door is let go at rest, then at $c=1$ it never quite closes in finite time, and with a weaker closer it swings through.) The key is one line: $(D-\lambda)(e^{\lambda t}u)=e^{\lambda t}u'$. The wrong turn is to count $n$ solutions $e^{\lambda t}$ for a polynomial of degree $n$. At a double root two of these functions become one. The space of solutions has still the dimension $n$, and the lost solution comes back as the limit of $\frac{e^{\mu t}-e^{\lambda t}}{\mu-\lambda}$. For pushes: $y''+y=\cos t$ has the solution $\frac t2\sin t$, because $D^2+1$ kills the push itself, so $(D^2+1)^2$ kills $y$, and each root occurs twice. This only says where to look. That it is a solution one sees by differentiating: the second derivative of $\frac t2\sin t$ is $\cos t-\frac t2\sin t$. That is what resonance is here. The picture shows the door for a weak, the best and a strong setting. The problem x.ana.ode.damped is the opening itself, so its solution is done on the page.
3. **What do the powers of a matrix do in the long run?** **Exists:** `dev.ana.ode.stability.worse-before-better`. 3 atoms.
   - *Answer:* They tend to zero exactly if every eigenvalue is smaller than one in absolute value, and $e^{tA}$ tends to zero exactly if every eigenvalue of $A$ has a negative real part. On the way there some disturbances may grow for a time. But for such an $A$ one can measure lengths with another positive quadratic form, which falls along every solution of $x'=Ax$ other than zero. With this ruler the statement survives in part: for a law $x'=f(x)$ with a continuous derivative, $f(0)=0$ and such an $A$ as the derivative at $0$, all solutions that begin near enough to $0$ tend to $0$.
   - *Opening:* Two faults in a machine. The second dies out by itself. The first dies out as well, but as long as the second is there, it feeds the first. Everything decays, one would say. Yet with $x'=-x+10y$ and $y'=-y$ a second fault of size one drives the first up to almost four. When may one say that a disturbance dies out, and how does one see it?
   - *Afterwards the reader can* decide from the eigenvalues whether all powers, or all solutions, tend to zero
   - *Afterwards the reader can* explain why a decay may begin with a growth, and give an example
   - *Afterwards the reader can* find a positive quadratic form that falls along every solution other than zero, for a matrix of size two whose eigenvalues have negative real parts
   - *Afterwards the reader can* carry the statement over to a law that is only nearly linear, for starts near enough to the point of rest
   - *Needs* [How is a linear law of change solved?](#exponential): Each part of a solution is $e^{\lambda t}$ times a polynomial.
   - *Needs* [How do the factors of a polynomial split a space?](#canonical): A complex matrix is a diagonalisable one plus a nilpotent one that commutes with it.
   - *Needs* [What does positivity add?](#nearest): A positive form measures lengths.
   - *Helped by* [When does a law of change fix the future?](analysis.md#contraction): A law with a continuous derivative has for each start exactly one solution, at least for a short time.
   - *Helped by* [What takes the place of the slope?](analysis.md#best-linear): The derivative is the linear part, and the error is small in comparison.
   - *Leads to* [How does a differential equation show at a resting point whether the motion dies out?](dynamics.md#fixed): There the theorem for laws comes from the theorem for steps, by looking once in each unit of time. Here it comes from a form that falls all the time.
   - *Leads to* [What can be reached and what can be seen?](analysis.md#control): What if one may push? Then one can often choose the eigenvalues.
   - *Leads to* [When does a random walk forget where it began?](probability.md#chains): If a state can be left for ever, remove its row and its column. The powers of the remaining matrix hold the chances to be at each place and not to have visited the removed state before.
   - *Leads to* [Can a poor guess repair itself?](computation.md#numerics): If each step multiplies the error by the same matrix, the errors tend to zero for every first guess exactly if the powers of this matrix tend to zero.
   - *For the writer:* From $(0,1)$ the solution of the opening is $(10te^{-t},e^{-t})$, and its first coordinate has the largest value $\frac{10}e\approx3.68$, at $t=1$. The form is $V=x^2+10xy+51y^2=(x+5y)^2+26y^2$, and along the solutions $V'=-2x^2-2y^2$. The library calls half of it $x^{\mathsf T}Px$ with $P=\int_0^\infty e^{tA^{\mathsf T}}e^{tA}dt$: the value at $x$ is the whole future of $|x|^2$, added up. So it must fall. This is the idea of the page. The wrong turn is to watch the ordinary length, or to read the decay from the diagonal of a matrix that is not triangular. The picture shows a solution that goes far outside a circle and never leaves an ellipse. (From $(0,1)$ the length falls for a moment before it rises.) fixed/what-law-says-at-rest quotes ana.ode.linearise and leaves its proof to this page. Do it, but for a law with $f(x)=Ax+r(x)$, and quote that a solution does not end as long as it stays in a closed ball that lies in the open domain of the law.
4. **Can every movement be stopped half way?** *(tangent)* **Exists:** `dev.ana.ode.logarithm.wheels-that-turn-back`. 1 atoms.
   - *Answer:* Over the complex numbers yes: every invertible matrix is an exponential, so there is a law that arrives there after one unit of time, and a place half way. In dimension one or more there are many such laws, because a full turn more does not show. Over the real numbers a positive determinant is necessary and not sufficient. If a linear law itself changes continuously and with a period, one looks at it once in each period. After a change of coordinates that has the same period, and that may need complex numbers, it is a constant law.
   - *Opening:* In films the wheels of a coach sometimes seem to turn backwards. Suppose that the film has $24$ pictures in a second. From one picture to the next a spoke has gone nearly to the place of its neighbour, and the eye takes the shortest way. Suppose somebody gives you a linear map, the change from one picture to the next. What can you say about the motion between them?
   - *Afterwards the reader can* find a logarithm of an invertible complex matrix of size two
   - *Afterwards the reader can* say which real matrices of size two are exponentials of real ones
   - *Afterwards the reader can* explain why a complex logarithm is never the only one
   - *Afterwards the reader can* reduce a linear law with a period to a law that does not change, over the complex numbers
   - *Needs* [How is a linear law of change solved?](#exponential): The exponential of a number plus a nilpotent operator.
   - *Needs* [How do the factors of a polynomial split a space?](#canonical): The splitting of a matrix.
   - *Helped by* [Which operators have square roots?](#canonical): If $e^L=M$, then $e^{L/2}$ is a square root of $M$.
   - *Leads to* [Which operators have square roots?](#canonical): A matrix that is not invertible has no logarithm, but it may still have a square root.
   - *Leads to* [What can be lifted?](topology.md#coverings): For numbers the exponential winds the plane round the plane without zero, endlessly often, and a logarithm is a choice of a sheet.
   - *Leads to* [How does a string sound?](analysis.md#heat-wave): A law with a period in space and not in time. The same theorem says which waves run through a crystal.
   - *For the writer:* The real matrix $\begin{pmatrix}-1&0\\0&-2\end{pmatrix}$ has the determinant $2$ and is no exponential of a real matrix, since a real matrix $R$ with $R^2=M$ would commute with $M$, so be diagonal, and $r^2=-1$ is impossible. But $\begin{pmatrix}-1&0\\0&-1\end{pmatrix}$ is one: half a turn. The logarithm of $1+N$ is the finite sum $N-\frac{N^2}2+\cdots$. The wrong turn is that $\det M>0$ is enough. In the part on periodic laws the existence of $X(t)$ is quoted, and the step is $X(t+T)=X(t)X(T)$. The logarithm of $X(T)$ may have to be complex, also for a real law: if $R$ is a rotation by the angle $\pi t$, then $X(t)=R\begin{pmatrix}1&0\\0&2^t\end{pmatrix}$ has the period matrix with $-1,-2$ on the diagonal. Real matrices can have only one real logarithm, for example the one with $1,2$ on the diagonal. The picture shows two spokes and the two ways between them. Check the number of pictures in a second and the history of the wheel before they are told as facts.

## Lengths and angles

What an inner product adds: a nearest point, an adjoint, a spectrum.

<a id="nearest"></a>

### What is the nearest point of a subspace?

A symmetric or alternating form, which gives a number for two vectors, decides what perpendicular means, and in finite dimension it is described by a matrix. If only the zero vector has the product zero with itself, every subspace of finite dimension and its perpendicular space together make up the whole. If the form is a symmetric one over the real numbers, or a Hermitian one over the complex numbers, and the product of every nonzero vector with itself is positive, there are lengths too, and the foot of the perpendicular on a subspace of finite dimension is its one nearest point. It can be computed from an orthonormal basis, and it gives the best answer to a system that has none.

*What belongs here.* A reading belongs if it is about perpendicular vectors, lengths or nearest points in a vector space with a form. Operators and their adjoints belong with spectral. The classification of forms belongs with quadratic and symplectic, and nearest points in spaces of functions with hilbert.

1. **What does a form say without lengths?** **Exists:** `dev.lin.nearest.form.perpendicular-to-itself`. 2 atoms.
   - *Answer:* Which vectors are perpendicular. On a space of finite dimension over any field, a bilinear form is given by a matrix, its values at pairs of basis vectors, and a change of basis multiplies this matrix on both sides. Let the form be symmetric or alternating, so that being perpendicular does not depend on the order. If nothing except zero is perpendicular to everything, a subspace and its perpendicular space have dimensions that add up to the whole. But the two may overlap, and a line may even be perpendicular to itself.
   - *Opening:* Multiply lists of zeros and ones entry by entry and add, with $1+1=0$. The list $(1,1)$ has the product zero with itself. What does perpendicular mean here, and what can still be proved?
   - *Afterwards the reader can* write a form as a matrix, and change the basis
   - *Afterwards the reader can* find the space perpendicular to a given one, and predict its dimension
   - *Afterwards the reader can* decide whether a subspace and its perpendicular space make up the whole
   - *Afterwards the reader can* give a nondegenerate form and a line that is its own perpendicular space
   - *Needs* [Why is the row rank the column rank?](#rank): A table has as many independent rows as columns.
   - *Helped by* [What does a subspace become among the measurements?](#dual): A nondegenerate form turns each vector into a linear map to the numbers, a measurement.
   - *Leads to* [How is a form made diagonal?](#quadratic): In finite dimension a symmetric form has a basis of vectors that are perpendicular to each other, if $1+1\ne0$.
   - *Leads to* [Why do alternating forms come in pairs?](#symplectic): Let the dimension be finite, let every vector be perpendicular to itself, and let only zero be perpendicular to everything. Then there is a basis made of ordered pairs. The two vectors of a pair have the product $1$, and vectors of different pairs have the product $0$.
   - *Leads to* [What does a subspace become among the measurements?](#dual): The perpendicular space is the space of measurements that are zero on the subspace, carried back by the form. This is a theorem and an example of duality.
   - *Leads to* [Why do two kinds of matrices give the same group of $168$ elements?](groups.md#no-simple-order): The seven columns in Hamming's code are all the nonzero vectors with three entries $0$ or $1$. Each of the $168$ invertible matrices of size three permutes them, and so permutes the seven places without changing the code. That group is studied there.
   - *Leads to* [How does one know that no whole number is missing?](numbers.md#whole-numbers): In a number field the trace of $xy$ is a symmetric form. A new basis changes its Gram determinant by $(\det P)^2$. There you see how this square factor can prove that a list of all whole numbers of the field is complete.
   - *For the writer:* The picture shows the hyperbola $xy=1$ with the two axes, each perpendicular to itself for its form. The idea of duality is met here: taking the perpendicular space reverses inclusions, and doing it twice gives the subspace back, if the form is symmetric or alternating and nondegenerate and the dimension finite. The page explains the sign $\oplus$. Problem x.lin.nearest.self-perpendicular belongs here and leads to codes that correct errors.
2. **What does positivity add?** **Exists:** `dev.lin.nearest.length.at-most-three`. 3 atoms.
   - *Answer:* Lengths. Take a symmetric form over the real numbers. If the product of every nonzero vector with itself is positive, its square root behaves like a length. It obeys the triangle inequality, because the absolute value of the product of two vectors is at most the product of their lengths. The lengths know the whole product. Over the complex numbers the product must be conjugated in one place, or it could not be positive, and exchanging the two vectors conjugates it. Not every notion of length comes from such a product.
   - *Opening:* Three real numbers $x$, $y$, $z$ satisfy $x^2+y^2+z^2=1$. How large can $x+2y+2z$ be? The answer is 3, and one line proves it once the sum is read as a product of two vectors.
   - *Afterwards the reader can* prove bounds for sums by reading them as inner products, and say when they are reached
   - *Afterwards the reader can* compute an inner product from lengths alone
   - *Afterwards the reader can* show with one parallelogram that a length does not come from an inner product
   - *Afterwards the reader can* for a real $n$ by $n$ matrix, bound the square of the trace by $n$ times the sum of the squares of its entries
   - *Needs* [What does a form say without lengths?](#nearest): Symmetric bilinear forms.
   - *Leads to* [How is a product of sums bounded?](analysis.md#inequalities-ana): For lists of real numbers the inequality of Cauchy and Schwarz bounds $\sum a_ib_i$ by $\sqrt{\sum a_i^2}\sqrt{\sum b_i^2}$. Hölder's inequality has exponents $p,q>1$ with $\frac1p+\frac1q=1$ in place of $2$ and $2$. For $p\ne2$ the length $\left(\sum|a_i|^p\right)^{1/p}$ does not come from an inner product, if the lists have at least two entries.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): The distance of two vectors obeys the triangle inequality, so an inner product space is a metric space. The theorem there also needs that there are no gaps, which holds in finite dimension.
   - *For the writer:* The picture shows a parallelogram with its two diagonals, once for the usual length and once for the larger of the absolute values of the two coordinates. The page says which argument is linear, since authors differ. Part (c) of the problem on traces, x.lin.nearest.traces, belongs here, and part (b) waits for the next page.
3. **How is the shadow of a vector computed?** **Exists:** `dev.lin.nearest.shadow.stick-and-table`. 1 atoms.
   - *Answer:* Add the parts along the vectors of an orthonormal basis of the subspace. What remains is perpendicular to the subspace, and by the theorem of Pythagoras every other point is farther away. This needs a basis of finite size for the subspace only, and the whole space may be as large as one likes. For a subspace of infinite dimension there may be no nearest point.
   - *Opening:* Light falls straight down on a table, and a stick has a shadow. The end of the shadow is the point of the table nearest to the end of the stick. How is it computed from the coordinates?
   - *Afterwards the reader can* compute the nearest point of a line, and of a subspace with a given orthonormal basis
   - *Afterwards the reader can* prove that a point is nearest by checking finitely many products, for example a symmetric matrix
   - *Afterwards the reader can* recognise an orthogonal projection $P$ by the equations $P^2=P$ and $\langle Pv,w\rangle=\langle v,Pw\rangle$
   - *Afterwards the reader can* give a subspace without a nearest point, and say which step of the proof fails
   - *Needs* [What does positivity add?](#nearest): Lengths and the theorem of Pythagoras.
   - *Needs* [What does one equation tell about an operator?](#annihilate): The equation $P^2=P$ describes the projections.
   - *Leads to* [Which operators are almost finite?](analysis.md#compact-operators): In a Hilbert space the formula $\sum\langle v,e_i\rangle e_i$ for the nearest point works for an infinite orthonormal family too. The sum converges to the point nearest to $v$ in the closure of the span of the $e_i$.
   - *Leads to* [Is every fair game a guess about its end?](probability.md#fair-games): Let the square of a random number have a finite average. Its guess from partial knowledge with the least average square of the error is the nearest point in a subspace, that of the random numbers which are determined by this knowledge and whose squares have a finite average.
   - *For the writer:* The picture is the triangle with the vector, its shadow and the difference, and a second point of the subspace with its longer distance. The page proves the converse of (c) in a line, since $\langle v-Pv,Pw\rangle=\langle Pv-P^2v,w\rangle=0$, and says that the next page finds an orthonormal basis for every subspace of finite dimension. The form that sees only $v_1-2v_2$ shows that without positivity for all nonzero vectors a nearest point may exist and not be unique.
4. **What does the procedure of Gram and Schmidt give?** **Exists:** `dev.lin.nearest.steps.parabola-and-lines`. 3 atoms.
   - *Answer:* An orthonormal basis, and with it all that was assumed so far. From each new vector subtract its shadow on the span of the earlier ones. If something is left, it is perpendicular to them, and divided by its length it is the next basis vector. For $n$ vectors with $n$ real entries, the lengths of what is left at the $n$ steps, before one divides and with $0$ where nothing is left, multiply to the volume of the box that the vectors span. This is the absolute value of the determinant with these columns, also as a formula for complex entries. So the absolute value of a determinant is at most the product of the lengths of its columns.
   - *Opening:* Which line $a+bx$ is nearest to the parabola $x^2$ between $-1$ and $1$, if the square of the difference is averaged? The answer is a horizontal line, and finding it is one step of a procedure that uses only inner products, subtraction and division, and a square root when lengths are made 1.
   - *Afterwards the reader can* make an orthonormal basis from a finite basis, or from one that is listed as a sequence, also in a space of polynomials
   - *Afterwards the reader can* in a space of finite dimension, extend an orthonormal list to an orthonormal basis
   - *Afterwards the reader can* find the best approximation of a polynomial by polynomials of smaller degree
   - *Afterwards the reader can* decide by one determinant of products whether vectors are independent
   - *Needs* [How is the shadow of a vector computed?](#nearest): What is subtracted in each step.
   - *Needs* [Why are all volumes multiples of one?](#determinant): Adding a multiple of one column to another does not change a determinant.
   - *Leads to* [Which axes does a map prefer?](#svd): The best orthonormal bases for a given map.
   - *Leads to* [Which steps never enlarge an error?](computation.md#numerics): The procedure written as a factorisation of matrices, and a way to it by rotations that protects the digits.
   - *For the writer:* The picture shows a slanted box in the plane and the rectangle of the same area that is left when the shadow is subtracted. The page proves the statement on products for independent vectors in one line: if a combination of them is perpendicular to all of them, it is perpendicular to itself. Conversely a relation between the vectors is a relation between the columns of the matrix of products. The page explains the conjugate transpose $A^*$: transpose and conjugate every entry, so that $A^*A$ holds the products of the columns.
5. **Which solution is best when none exists?** **Exists:** `dev.lin.nearest.best.three-points`. 2 atoms.
   - *Answer:* The one whose image is nearest to the given right side. The images fill a subspace, so the nearest one is the foot of a perpendicular, and the condition to be perpendicular to all columns is again a system of linear equations, one that always has a solution. If there are several best solutions, one of them is shortest, and a single matrix finds it for every right side.
   - *Opening:* Three points are measured, and they do not lie on a line. For which line is the sum of the squares of the vertical errors smallest?
   - *Afterwards the reader can* fit a line, or any combination of given functions, to measured points
   - *Afterwards the reader can* write down and solve the normal equations, and say when their solution is unique
   - *Afterwards the reader can* recognise the matrix that gives the shortest best solution
   - *Needs* [How is the shadow of a vector computed?](#nearest): The foot of the perpendicular.
   - *Needs* [What does the procedure of Gram and Schmidt give?](#nearest): Every subspace of finite dimension has an orthonormal basis.
   - *Leads to* [Which axes does a map prefer?](#svd): The same matrix, read from the axes that the map prefers.
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): The results of the three teams contradict each other because $3 + 2 + 1$ is not $0$. There you see that such sums around closed ways are the only obstacle, for any pattern of games, and how many of them one must test.
   - *For the writer:* The picture shows the three points with the best line and the three vertical errors, beside the same errors as one vector perpendicular to two columns. The page recalls $A^*$ and proves the one equation it uses, $\langle Ay,z\rangle=\langle y,A^*z\rangle$. The best image is always unique. The best list of coefficients is unique exactly when the columns are independent, since two best lists differ by a vector of the kernel. The shortest among the best lists is again always unique. The other proof about the pseudo-inverse needs the axes of the next inquiry but one, so the page takes the one by projections.

<a id="spectral"></a>

### Which operators have an orthonormal basis of eigenvectors?

In finite dimension over the complex numbers, exactly those that commute with their adjoint. Over the real numbers, exactly those that are equal to their adjoint. In an orthonormal basis these are the ones with a symmetric matrix. In an orthonormal basis of eigenvectors such an operator is a list of numbers. So any function that is defined at these numbers can be applied to the operator, for example the square root if none of them is negative. A real operator that keeps lengths has no such basis in general, but it splits the space into perpendicular lines and planes, and it turns each plane.

*What belongs here.* A reading belongs if it is about one operator on a space with an inner product and its adjoint. Maps between two spaces with different bases belong with svd, and estimates of eigenvalues with perturb. Spaces of infinite dimension belong with compact-operators.

1. **What is the adjoint of an operator?** **Exists:** `dev.lin.spectral.adjoint.tests-for-an-equation`. 3 atoms.
   - *Answer:* The operator that does in the second place of the inner product what the given one does in the first. It exists in finite dimension because there every linear map to the numbers is the product with one fixed vector. In an orthonormal basis its matrix is the transpose with conjugated entries. Its kernel is perpendicular to the image of the operator, and this tells which equations have a solution.
   - *Opening:* Three numbers $b_1,b_2,b_3$ are given. Are there $x$ and $y$ with $x-y=b_1$, $2y=b_2$ and $x+y=b_3$? Subtracting the first two equations from the third leaves $0=b_3-b_1-b_2$. The coefficients of this test form a vector. Which vectors are tests, and are there enough of them?
   - *Afterwards the reader can* find the vector that represents a linear map to the numbers
   - *Afterwards the reader can* compute an adjoint from a matrix, and also without a matrix
   - *Afterwards the reader can* decide whether an equation has a solution by testing against the kernel of the adjoint
   - *Afterwards the reader can* give an operator on a space of infinite dimension that has no adjoint
   - *Needs* [What does the procedure of Gram and Schmidt give?](#nearest): Orthonormal bases, and a space as the sum of a subspace and its perpendicular space.
   - *Leads to* [Why does only the second dual come for free?](#dual): The same map without an inner product, on the measurements instead of the vectors.
   - *Leads to* [What does any relation between two sets give?](categories.md#adjoint-order): To be perpendicular is a relation, and so passing from a subspace to its perpendicular space is an example of the theorem there. The equation of the adjoint operator is only alike.
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): In the last problem, numbers on edges are differences of heights exactly if they pass the test of every round trip. There one learns how many tests a connected graph needs: one for each edge outside a spanning tree.
   - *For the writer:* The picture shows a plane as the image of a map into space, with the line perpendicular to it that holds the tests. In the opening the system has three equations and two unknowns, so its matrix is not square. The page adds a column of zeros, or says that the same argument works for maps between two spaces. The second proof about linear maps to the numbers, lin.spectral.riesz.proof-by-the-kernel, looks at the line perpendicular to the kernel. The page mentions it in the margin, because in infinite dimension it still works for a linear map whose kernel has a nearest point to every vector. This is duality again: a vector is a measurement.
2. **Why has a real symmetric matrix an orthonormal basis of eigenvectors?** **Exists:** `dev.lin.spectral.symmetric.tilted-ellipse`. 3 atoms.
   - *Answer:* Because one eigenvector is enough to go on. If the operator is its own adjoint, it maps the vectors perpendicular to an eigenvector to such vectors, and these form a smaller space with the same property. A first eigenvector is found among the unit vectors, where the product of $Tv$ with $v$ is largest. The operator is then a sum of projections, each multiplied by an eigenvalue.
   - *Opening:* Draw all points with $5x^2+8xy+5y^2=9$. The curve is an ellipse, but it does not lie along the coordinate axes. Where are its axes, and why are they perpendicular?
   - *Afterwards the reader can* find the axes of a curve $ax^2+2bxy+cy^2=1$ and decide whether it is an ellipse, a hyperbola or neither
   - *Afterwards the reader can* prove that functions or vectors are perpendicular by finding a self-adjoint operator that has them as eigenvectors for different eigenvalues
   - *Afterwards the reader can* write a symmetric matrix as a combination of projections, and compute its powers from it
   - *Afterwards the reader can* give a complex symmetric matrix without a basis of eigenvectors
   - *Needs* [What is the adjoint of an operator?](#spectral): Self-adjoint operators.
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvectors and eigenvalues.
   - *Needs* [What does one equation tell about an operator?](#annihilate): A polynomial can be applied to an operator.
   - *Helped by* [When is there a basis of eigenvectors?](#invariant): What can prevent a basis of eigenvectors for an operator without an inner product.
   - *Leads to* [What do powers of the matrix count?](combinatorics.md#spectra): Put $1$ at $(x,y)$ if the vertices $x,y$ of a finite graph are neighbours, and $0$ otherwise. This real symmetric matrix has an orthonormal basis of eigenvectors with real eigenvalues $\lambda_i$. There are $\sum\lambda_i^k$ closed walks of length $k$.
   - *Leads to* [Can a function hide from all waves?](analysis.md#fourier-series): The functions $\sin kx$ with $k = 1, 2, 3, \dots$ are perpendicular on the interval from $0$ to $\pi$, as eigenvectors of $f\mapsto-f''$ for different eigenvalues. On the interval from $0$ to $2\pi$ the waves $e^{inx}$ for different whole numbers $n$ are perpendicular too, and their coefficients determine every continuous function with the period $2\pi$, also when infinitely many are not zero.
   - *Leads to* [Which operators are almost finite?](analysis.md#compact-operators): For a compact self-adjoint operator $T$ on a Hilbert space other than $\{0\}$ the size $|\langle Tv,v\rangle|$ still has a largest value on unit vectors, and it is reached at an eigenvector. So eigenvectors can be found one after the other, as in finite dimension.
   - *Leads to* [How does an extremal principle find an eigenvalue?](#perturb): The largest eigenvalue is a maximum. The others are a maximum of minima.
   - *For the writer:* The picture is the ellipse of the opening with its two axes. The first proof uses that a continuous function on a closed and bounded set has a largest value, and the page says that this is a theorem of analysis. The second proof uses that a complex polynomial has a root. The page compares them. The page proves the decomposition for real self-adjoint operators. The complex case has the same proof, and the page says that its first step is proved on the next page. It says that $T^2$, $T^3$ and so on are computed by taking powers of the numbers, and that this is the pattern for functions of an operator.
3. **Which complex operators have an orthonormal basis of eigenvectors?** **Exists:** `dev.lin.spectral.normal.row-and-column`. 6 atoms.
   - *Answer:* In finite dimension, those that commute with their adjoint. Every complex operator has an orthonormal basis in which its matrix is triangular. If the operator commutes with its adjoint, then each row of the matrix is as long as the column with the same number, and so nothing is left outside the diagonal. If several such operators commute, one orthonormal basis serves all of them.
   - *Opening:* A quarter turn of the plane has no eigenvector. Over the complex numbers $(1,i)$ and $(1,-i)$ are eigenvectors, and they are perpendicular. The matrix is not symmetric. What does it have instead?
   - *Afterwards the reader can* decide by comparing two products of matrices whether there is an orthonormal basis of eigenvectors
   - *Afterwards the reader can* make a matrix triangular by a change to an orthonormal basis
   - *Afterwards the reader can* find common eigenvectors of commuting normal operators
   - *Afterwards the reader can* bound the eigenvalues of a matrix by its entries, and say when the bound is reached
   - *Needs* [What is the adjoint of an operator?](#spectral): The adjoint and its matrix.
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): The case of a self-adjoint operator.
   - *Needs* [Which triangles can be reached?](#invariant): Triangular matrices and the subspaces that they keep.
   - *Leads to* [What are the orthogonality relations for?](groups.md#duality-ab): The matrices that commute with a cyclic shift are normal and commute with each other. Their common eigenvectors are the waves of the finite Fourier transform.
   - *Leads to* [How many characters has a finite abelian group?](groups.md#duality-ab): On the complex functions on a finite abelian group $G$ the shifts $f(x)\mapsto f(xa)$ are normal and commute. So there is a basis of $|G|$ common eigenvectors. Up to factors these are the characters of $G$, so there are $|G|$ of them.
   - *For the writer:* The picture shows a triangular matrix as a table, with the first column and the first row marked. For a normal operator both have the same length. Problem x.lin.spectral.squares belongs here. The word normal has nothing to do with normal subgroups, and the page says so.
4. **What does an orthogonal map look like?** **Exists:** `dev.lin.spectral.orthogonal.two-turns`. 3 atoms.
   - *Answer:* It is made of turns in planes that are perpendicular to each other, together with lines on which it does nothing or changes the sign. An operator that keeps all lengths keeps all inner products, and in finite dimension its adjoint is its inverse. In space, if its determinant is $1$, the points of at least one line stay where they are, so every rotation has an axis.
   - *Opening:* Turn a ball about one axis through its centre, and then about another. The result is a turn about a single axis. Why is there one, and how is it found?
   - *Afterwards the reader can* recognise an orthogonal matrix by its columns
   - *Afterwards the reader can* find the axis and the angle of a rotation of space from its matrix
   - *Afterwards the reader can* split an orthogonal operator into turns and changes of sign
   - *Afterwards the reader can* make orthogonal matrices with rational entries
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): The operator plus its inverse is self-adjoint.
   - *Needs* [What does positivity add?](#nearest): The lengths determine the inner product.
   - *Needs* [What does a linear map do to every volume?](#determinant): The sign of the determinant.
   - *Leads to* [Which finite groups turn a sphere?](groups.md#rotations): Which finite groups can the rotations of space form?
   - *Leads to* [Which maps keep distances?](geometry.md#plane-motions): A map of $\mathbb R^n$ to itself that keeps all distances is an orthogonal map followed by a translation. So the turns in planes and the fixed and reversed lines of an orthogonal map describe every motion of space, up to a shift.
   - *Leads to* [How many mirrors does a symmetry need?](#form-symmetries): In finite dimension every orthogonal map is a product of reflections. This also holds for every nondegenerate quadratic form over a field in which $2 \ne 0$.
   - *Leads to* [Why does a rotation of space have two quaternions?](groups.md#rotations): Each rotation of space comes from exactly two unitary $2\times2$ matrices with determinant $1$, namely $U$ and $-U$. If it turns by the angle $t$ about its axis, one of the two has the eigenvalues $e^{it/2}$ and $e^{-it/2}$.
   - *For the writer:* The picture shows a ball with two axes and the axis of the composite. The page explains $O(n)$, $SO(n)$ and the trace. The proof shown for the theorem of Euler uses a determinant. The page adds that the normal form gives the axis as well: in dimension three with determinant $1$ there is a line on which the operator is $1$. The orthogonal operators form a group, and the page names it. Maps that keep distances and are not assumed to be linear are treated in geo.plane.isometry, which the page links. Problem x.lin.spectral.cayley belongs here. Its case of dimension two gives all rational points of a circle but one.
5. **What is the square root of a positive operator?** **Exists:** `dev.lin.spectral.root.the-preferred-root`. 3 atoms.
   - *Answer:* The one positive operator whose square it is. Positive operators are those of the form $S^*S$. In a basis of eigenvectors they are lists of numbers that are at least zero, and one takes the root of each number. The root is a polynomial in the operator, and every positive root is equal to this polynomial. This is why there is only one.
   - *Opening:* The identity matrix of size two has infinitely many square roots, since every reflection is one. Among the numbers, $1$ has two roots, and one of them is preferred. Which root of a matrix is the preferred one?
   - *Afterwards the reader can* decide whether a self-adjoint operator is positive from its eigenvalues or from a factorisation
   - *Afterwards the reader can* compute the positive square root of a positive matrix
   - *Afterwards the reader can* say why a product of positive operators need not be positive, and when it is
   - *Afterwards the reader can* find the eigenvalues of a product of two self-adjoint operators, one of them positive and invertible
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): A self-adjoint operator is a sum of projections.
   - *Needs* [Which complex operators have an orthonormal basis of eigenvectors?](#spectral): Commuting self-adjoint operators share a basis.
   - *Leads to* [Which axes does a map prefer?](#svd): The root of $T^*T$ measures how much a map stretches, and every linear map $T$ between inner product spaces of finite dimension is this root, followed by a map from the image of the root onto the image of $T$ that keeps lengths. For a square matrix that map extends to an orthogonal or unitary map of the whole space.
   - *Leads to* [What do the signs of a real form mean?](#quadratic): The signs of the eigenvalues of a symmetric matrix belong to its quadratic form and do not depend on the basis.
   - *Leads to* [What does one gain by choosing a point in every coset?](groups.md#fibres): Every invertible real matrix is $QP$ with $Q$ orthogonal and $P$ positive, in one way only. So the invertible positive matrices pick one element from each coset of the orthogonal group. From size two on they are no subgroup: their products need not be positive.
   - *For the writer:* The picture shows the unit circle and its images under an invertible positive matrix and under its square root, both ellipses with the same axes. The second proof about the root, lin.spectral.square-root.proof-by-eigenspaces, is named in the margin. Problem x.lin.spectral.product belongs here. The page asks which of the functions $t\mapsto t^2$ and $t\mapsto\sqrt t$ keeps the order of operators. For the square the answer is no: $A=\begin{pmatrix}1&0\\0&0\end{pmatrix}$ and $B=\begin{pmatrix}2&1\\1&1\end{pmatrix}$ have a positive difference $B-A$, and $B^2-A^2=\begin{pmatrix}4&3\\3&2\end{pmatrix}$ has the determinant $-1$. The page writes positive for what other authors call positive semidefinite.
6. **What remains of all this when the dimension is infinite?** *(bridge)* **Exists:** `dev.lin.spectral.infinite.one-entry-for-each-number`. 3 atoms.
   - *Answer:* Everything for which a limit can take the place of a finite sum. If the space has no gaps, a closed subspace has a nearest point to every vector, and each continuous linear map to the numbers is the product with one vector. A self-adjoint operator need not have any eigenvector. If it is compact, that is, if it is almost of finite rank, it has perpendicular eigenvectors for its eigenvalues other than $0$, and what is perpendicular to all of them is its kernel.
   - *Opening:* The matrix with $1,\frac12,\frac13,\ldots$ on an endless diagonal has an eigenvector for each entry. Now take the functions on the interval from 0 to 1 whose square can be integrated, where two functions count as the same if they are equal almost everywhere, and multiply them by the variable $t$. This looks like a diagonal matrix with one entry for each $t$. Which function is an eigenvector?
   - *Afterwards the reader can* say which step of a proof in finite dimension uses the dimension, and what replaces it
   - *Afterwards the reader can* give a self-adjoint operator without an eigenvector
   - *Afterwards the reader can* recognise a compact operator among diagonal operators
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): The proof that looks for a largest value.
   - *Needs* [How is the shadow of a vector computed?](#nearest): A subspace without a nearest point.
   - *Leads to* [Which operators are almost finite?](analysis.md#compact-operators): If $k$ is square integrable on the unit square, $(Tf)(s)=\int_0^1k(s,t)f(t)\,dt$ is a compact operator on $L^2([0,1])$. If also $k(t,s)=\overline{k(s,t)}$, the spectral theorem for compact operators writes $T$ with perpendicular eigenfunctions.
   - *Leads to* [What does the spectral theorem say for all of them?](analysis.md#spectral-ana): Multiplication by $t$ on $L^2([0,1])$ is self-adjoint and has no eigenvector. Every self-adjoint operator on a complex Hilbert space is of this kind: a unitary map turns it into multiplication by the real variable $t$ on a sum of spaces $L^2(\mu_i)$.
   - Joins: [What is the nearest point of a subspace?](#nearest) · [Which operators on a Hilbert space have enough eigenvectors?](analysis.md#compact-operators) · [What goes wrong in infinitely many dimensions, and what holds?](analysis.md#banach)
   - *For the writer:* An outline for the bridge between linear algebra and analysis. A lane of analysis may change it. The picture shows two columns: on the left the steps of the proof in finite dimension, on the right what replaces each of them. A closed subspace replaces a subspace, a Cauchy sequence of vectors that come nearer and nearer replaces the finite formula for the nearest point, and compactness of the operator replaces compactness of the sphere. The page recalls complete spaces and functions with a square that can be integrated in the margin. It needs analysis that the inquiry itself does not need, so it stands at the end and nothing here depends on it.

<a id="svd"></a>

### What does a linear map do to the unit sphere?

It makes an ellipsoid of it, which may be flat. There are perpendicular directions whose images are perpendicular again, and the lengths of the half axes are numbers that depend only on the map. They say how much the map stretches, how far it is from maps of smaller rank, and which few numbers of a large table are worth keeping.

*What belongs here.* A reading belongs if it uses two orthonormal bases, one before the map and one after it. One basis for both sides belongs with spectral. The nearest point of a subspace belongs with nearest, the errors of a calculation with numerics, and the eigenvalues of a matrix that moves with perturb.

1. **Which axes does a map prefer?** **Exists:** `dev.lin.svd.axes.cross-on-rubber`. 3 atoms.
   - *Answer:* Some orthonormal basis goes to vectors that are perpendicular to each other. One finds it by looking for the vector of length one with the longest image, and then going on among the vectors perpendicular to it. For a matrix with $m$ rows and $n$ columns the first $p=\min(m,n)$ of these lengths, in falling order, are the singular values. They depend only on the map, and their squares are the $p$ largest eigenvalues of $A^*A$, counted with multiplicity. For a square matrix they need not be the absolute values of the eigenvalues of $A$. For a normal matrix they are.
   - *Opening:* Draw a cross of two perpendicular lines on a sheet of rubber, and pull the sheet by any invertible linear map. In general the angle changes. But one can turn the cross before pulling so that it is a right angle afterwards. Why is there always such a position?
   - *Afterwards the reader can* find the two orthonormal bases and the singular values of a small matrix
   - *Afterwards the reader can* say how much a map stretches at most, and on which vectors
   - *Afterwards the reader can* explain why eigenvalues do not show how much a matrix stretches
   - *Afterwards the reader can* decide when two matrices differ only by maps that keep all lengths
   - *Needs* [What does the procedure of Gram and Schmidt give?](#nearest): Orthonormal bases, and how to complete one.
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): A symmetric matrix has an orthonormal basis of eigenvectors, and the proof by a maximum.
   - *Needs* [What is the adjoint of an operator?](#spectral): The adjoint moves a map to the other side of an inner product.
   - *Leads to* [How many products does a tensor need?](#tensors): For two factors the decomposition writes a tensor as a sum of products, and in each factor the vectors of different terms are perpendicular. For three factors there is in general no such sum.
   - *Leads to* [Which operators are almost finite?](analysis.md#compact-operators): A compact operator between Hilbert spaces has such axes too, and its singular values tend to zero.
   - *Leads to* [What is an arbitrary action made of?](groups.md#coset-actions): Two matrices are related if one is the other multiplied on both sides by maps that keep lengths. This is an action of a group, and the list of singular values names its orbits.
   - *For the writer:* The picture shows a circle with a cross and its image, an ellipse with a cross. The opening is proved for the plane by turning the cross through a right angle: the inner product of the images changes its sign. This proof does not reach dimension three, and the longest image takes its place. The wrong turn is to read the stretching from the eigenvalues; the matrix with rows $1,100$ and $0,1$ has only the eigenvalue one. The spectral theorem is not needed for existence, only for the uniqueness and for calculating.
2. **How can turning and stretching be told apart?** **Exists:** `dev.lin.svd.polar.hidden-turn`. 1 atoms.
   - *Answer:* Every square matrix is $A=UP$, where $P$ stretches along perpendicular axes and $U$ keeps all lengths. The stretching $P$ is the positive root of $A^*A$, and there is no other. If $A$ is invertible, $U$ is determined too. For a real invertible $A$ it is the nearest to $A$ among all real matrices that keep lengths, if one adds the squares of the differences of the entries.
   - *Opening:* A shear moves every point of the plane along horizontal lines, and nobody would say that it turns. But the shear $(x,y)\mapsto(x+y,y)$ is a stretch along two perpendicular axes, followed by a turn through about $26.6$ degrees. How can one see the turn?
   - *Afterwards the reader can* calculate the two factors of a small invertible matrix
   - *Afterwards the reader can* find the map without stretching that is nearest to a given matrix
   - *Afterwards the reader can* say when the two factors commute
   - *Afterwards the reader can* move every invertible matrix through invertible matrices to one that keeps lengths
   - *Needs* [Which axes does a map prefer?](#svd): The two bases and the singular values.
   - *Needs* [What is the square root of a positive operator?](#spectral): A positive operator has exactly one positive root.
   - *Needs* [What does an orthogonal map look like?](#spectral): Maps that keep lengths.
   - *Leads to* [What can a turning number prove?](topology.md#loops-first): The factor $P$ can be drawn back to the identity through positive matrices. So a closed path of real matrices of size two with positive determinant can be moved to a closed path of rotations, and it has a turning number.
   - *Leads to* [Can what a group keeps always be split off?](groups.md#complete-reducibility): For a finite group of matrices $g$ the average of all $g^*g$ is positive, and its root $P$ makes every $PgP^{-1}$ keep lengths.
   - *For the writer:* For matrices of size one this is $z=re^{i\varphi}$, and the page begins from there. The factor $U$ can also be a reflection, and for a matrix without inverse there are several $U$. The wrong turn is to read the turn from the image of any one vector. It must be a vector that $P$ does not turn. In the picture a square goes to a rectangle first and is then turned. The proof that $U$ is nearest compares the images of $v_1,\ldots,v_n$ one by one.
3. **How well can a matrix be compressed?** **Exists:** `dev.lin.svd.compress.fifty-terms`. 1 atoms.
   - *Answer:* As well as its singular values fall. Among all matrices of rank at most $k$ the first $k$ terms of the decomposition come nearest in the operator norm, and the distance is the next singular value, or zero if there is none left. No cleverer choice of rows, columns or products does better, because for $k$ smaller than both sides of the table the kernel of a matrix of rank $k$ contains a vector other than zero from the span of $v_1,\ldots,v_{k+1}$.
   - *Opening:* A photograph of a thousand by a thousand points is a table of a million numbers. If the table is a sum of fifty products of a column and a row, a hundred thousand numbers are enough. The table of a photograph need not be such a sum. How near does one come?
   - *Afterwards the reader can* write a matrix as a sum of products of a column and a row, ordered by size
   - *Afterwards the reader can* give the distance of a matrix to the matrices of rank at most $k$, and prove that nothing is nearer
   - *Afterwards the reader can* say how near an invertible matrix is to one without inverse, and why the determinant does not show it
   - *Afterwards the reader can* recognise tables that compress well and tables that do not
   - *Needs* [Which axes does a map prefer?](#svd): The two bases, the singular values and the norm.
   - *Needs* [When can one map be computed from another?](#rank): Rank as the smallest dimension through which a map passes.
   - *Needs* [How much must two subspaces share?](#dimension): Two subspaces whose dimensions add up to more than the dimension of the space share a vector other than zero.
   - *Leads to* [Whose fault is a wrong answer?](computation.md#numerics): The distance to the nearest matrix without inverse, compared with the norm, says how much an equation with this matrix enlarges errors.
   - *Leads to* [What is $e$?](analysis.md#series): The table of the values $e^{xy}$ for many $x$ and $y$ between $0$ and $1$ is near to a table of small rank, because each term of the exponential series is a product of a function of $x$ and a function of $y$.
   - *Leads to* [Can a few products show a whole matrix?](#svd): How one finds an approximation without calculating the decomposition.
   - *For the writer:* The wrong turn is the determinant as a measure of the distance to the matrices without inverse. The triangular matrix of size $n\ge2$ with $1$ on the diagonal and $-1$ above it has the determinant one, and a change of one entry by $2^{2-n}$ takes its inverse away. The problem proves the statement for the sum of the squares of the entries, from the statement for the norm. The picture shows the singular values as falling bars, with the first $k$ marked.
4. **Can a few products show a whole matrix?** *(tangent)* **Exists:** `dev.lin.svd.random.black-box`. 2 atoms.
   - *Answer:* Not the matrix itself, as long as the vectors do not span the whole space, but its image. If a matrix has rank $k$, then its products with $k$ random vectors span its image with probability one. If it is only near to a matrix of rank $k$, where $k$ is at least one and at most the smaller side of the matrix, one takes $2k+1$ random vectors and projects onto the space that the products span. The sum of the squares of the errors is then on average at most twice the least sum for a matrix of rank at most $k$. But this space may have up to $2k+1$ dimensions. Here all entries are independent and have the standard normal distribution. Random vectors are chosen because each fixed list of vectors that does not span the whole space fails for some matrix other than zero.
   - *Opening:* A matrix with a million rows and a million columns is hidden in a box. You may give the box a vector, and it gives back the product. You are told that the rank is ten. How many questions do you need to know the image?
   - *Afterwards the reader can* find the image of a matrix of small rank from a few products
   - *Afterwards the reader can* bound the error of a projection by comparing it with one good combination
   - *Afterwards the reader can* say how every short list of questions that is fixed in advance can fail
   - *Afterwards the reader can* test a product of two large matrices without multiplying them
   - *Needs* [How well can a matrix be compressed?](#svd): The best approximation and its error.
   - *Needs* [How is the shadow of a vector computed?](#nearest): The nearest point of a subspace.
   - *Leads to* [What does a large random matrix look like?](probability.md#concentration): The bound for the error contains a right inverse of a random matrix with $k$ rows. If these rows are nearly dependent, every right inverse is large. How often this happens is a question about random matrices.
   - *Leads to* [How can chance show that a number is not prime?](computation.md#coins-help): A product of matrices can be tested with a random vector, with fewer multiplications than the usual way to calculate it.
   - *For the writer:* The theorem on the average, ana.sparse.matrix-mean, is quoted, and the page says so. It assumes independent entries with the standard normal distribution. Its proof uses that the law of such a vector does not change when the coordinates are turned. The wrong turn is to ask with the vectors of the standard basis.

<a id="perturb"></a>

### How far can eigenvalues move when a matrix moves?

1. **How does an extremal principle find an eigenvalue?** 4 atoms.
   - *Needs, traced:* [How much must two subspaces share?](#dimension) · [Which complex operators have an orthonormal basis of eigenvectors?](#spectral) · [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral)
2. **Which diagonals can a symmetric matrix have?** 3 atoms.
3. **Where must the eigenvalues lie?** 4 atoms.
   - *Needs, traced:* [What do prices prove about the cheapest plan?](analysis.md#cheapest-heap) · [What does a determinant say where one cannot divide?](#determinant)
For a real symmetric or complex Hermitian matrix, no further than the push. Number the eigenvalues from the largest to the smallest. If $B$ is added, the eigenvalue with each number changes by at least the smallest and at most the largest eigenvalue of $B$. The reason is that each eigenvalue is a largest value among smallest values, and in this description no eigenvector occurs. So one can estimate the eigenvalues of a part, of a sum, and of a matrix of which only the diagonal is known. For other matrices this fails: a change of $10^{-16}$ in one entry can move eigenvalues by $0.1$. But discs around the diagonal entries still say where all eigenvalues lie.

*What belongs here.* A reading belongs if it says something about the eigenvalues of a matrix without calculating them: from a part, from a neighbour, from the diagonal or from the size of the entries. The existence of perpendicular eigenvectors belongs with spectral, and methods that calculate eigenvalues belong with numerics.

1. **How does an extremal principle find an eigenvalue?** **Exists:** `dev.lin.perturb.extremal.one-cut-two-numbers`. 2 atoms.
   - *Answer:* The largest eigenvalue of a self-adjoint operator is the largest value of $\langle Tu,u\rangle$ on unit vectors. For the $k$-th one lets a subspace of dimension $k$ be chosen as well as possible, and takes the least value on it. The reason is a count of dimensions: every subspace of dimension $k$ meets the span of the last $n-k+1$ eigenvectors in more than zero. So if one row and the column with the same number are removed, each eigenvalue of the rest lies between two neighbours of the old list.
   - *Opening:* An ellipsoid has the half-axes $3$, $2$ and $1$. A plane through its centre cuts it in an ellipse. However one holds the knife, the longer half-axis of the cut is at least $2$, and the shorter one is at most $2$. Who has told the knife about the middle axis?
   - *Afterwards the reader can* find a lower bound for the $k$-th eigenvalue from one well chosen subspace of dimension $k$
   - *Afterwards the reader can* prove the principle with two subspaces that must meet
   - *Afterwards the reader can* say what the eigenvalues of a symmetric matrix can be when one row and one column have been removed
   - *Afterwards the reader can* decide which cuts of an ellipsoid are circles
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): A self-adjoint operator has an orthonormal basis of eigenvectors, and its largest eigenvalue is the largest value on unit vectors.
   - *Needs* [How much must two subspaces share?](#dimension): Two subspaces whose dimensions add up to more than the dimension of the space share a vector other than zero.
   - *Helped by* [What do the signs of a real form mean?](#quadratic): The same count of dimensions shows there that the number of plus signs does not depend on the way.
   - *Leads to* [How far can each eigenvalue move?](#perturb): The principle names no eigenvector. So one can compare two operators whose eigenvectors have nothing to do with each other.
   - *Leads to* [How well is a graph connected?](combinatorics.md#spectra): A graph gives a symmetric matrix. One subspace on which its form is large proves that several eigenvalues are large, without calculating them.
   - *Leads to* [How do coupled things oscillate?](physics.md#conserved): Equal masses joined by springs move in tones whose squared frequencies are the eigenvalues of a symmetric matrix. If one mass is held, a row and a column go, and the new tones lie between the old ones.
   - *For the writer:* Take the form $q(x,y,z)=\frac{x^2}9+\frac{y^2}4+z^2$. At distance $r$ from the centre in the direction of the unit vector $u$ the surface has $r^{-2}=q(u)$, so a long half-axis belongs to a small eigenvalue. Say this early, for otherwise largest and smallest are exchanged in the head. The page needs the principle also in the second form, a smallest value among largest ones, which is the first form for $-T$. The wrong turn: one hopes that the second eigenvalue is the largest value on vectors perpendicular to the first eigenvector. This is true, but one must know that eigenvector, and for a second operator it is another one. In the last problem all lists that lie between are shown to occur, for different eigenvalues.
2. **How far can each eigenvalue move?** **Exists:** `dev.lin.perturb.sum.no-further-than-the-push`. 1 atoms.
   - *Answer:* Let $A$ and $B$ be Hermitian matrices of the same size, and number the eigenvalues from the largest to the smallest. Then the $k$-th eigenvalue of $A+B$ differs from the $k$-th of $A$ by at least the smallest and at most the largest eigenvalue of $B$. So if no eigenvalue of $B$ is negative, none goes down. If all entries change by at most $\varepsilon$, no eigenvalue moves by more than $n\varepsilon$. Without the symmetry nothing like this holds.
   - *Opening:* One symmetric matrix has the eigenvalues $3$ and $1$, another one $1$ and $-1$. What are the eigenvalues of their sum? The question has no answer: $4$ and $0$ are possible, and so are $2$ and $2$. What is possible?
   - *Afterwards the reader can* bound the eigenvalues of a sum of two symmetric matrices from the two lists
   - *Afterwards the reader can* prove the bound from the extremal principle, and say where the symmetry is used
   - *Afterwards the reader can* give a small change of a matrix that is not symmetric and moves its eigenvalues far
   - *Afterwards the reader can* predict how eigenvalues move when $vv^*$ is added
   - *Needs* [How does an extremal principle find an eigenvalue?](#perturb): The $k$-th eigenvalue is a largest value among smallest ones.
   - *Needs* [What do the powers of a nilpotent matrix show?](#annihilate): The matrix with ones beside the diagonal, whose powers end in zero.
   - *Leads to* [Which diagonals can a symmetric matrix have?](#perturb): The sum of the $k$ largest eigenvalues is again a largest value. It bounds sums of diagonal entries.
   - *Leads to* [How are all eigenvalues found at once?](computation.md#numerics): A computer rounds at every step. For symmetric matrices this moves the eigenvalues only a little.
   - *Leads to* [How well can a matrix be compressed?](#svd): Singular values are square roots of eigenvalues of a symmetric matrix, and they too move no further than the change, measured in the operator norm.
   - *For the writer:* For size two everything can be calculated: turn $B$ by the angle $\varphi$ against $A$, and the eigenvalues of the sum in the opening are $2\pm2|\cos\varphi|$. The larger one runs through all numbers from $2$ to $4$. The proof has one line: on every subspace the smallest value rises by at most the largest eigenvalue of $B$. The more general inequality, with two numbers $i$ and $j$, needs three subspaces that meet, and it contains the first one again, so the page has a map of the two proofs. The wrong turn is to follow an eigenvector: when two eigenvalues come near to each other, the eigenvectors turn quickly, and one follows the number and not the vector. For the counterexample take sixteen basis vectors, each sent to the one before it, and join the ends by $10^{-16}$.
3. **Which diagonals can a symmetric matrix have?** **Exists:** `dev.lin.perturb.diagonal.six-corners`. 4 atoms.
   - *Answer:* Exactly those with the right sum in which, for each $k$, the $k$ largest entries together are at most the sum of the $k$ largest eigenvalues. That this is necessary comes from an extremal principle for sums. That it is enough comes from rotations in two coordinates: each lets two diagonal entries come nearer to each other, with the same sum. For size three the possible diagonals fill a hexagon with the six orders of the eigenvalues as corners, if these are different.
   - *Opening:* A real symmetric matrix has the eigenvalues $6$, $2$ and $1$. Can it have $3,3,3$ on its diagonal? And $5,3,1$? And $4\frac12,4\frac12,0$? All three have the right sum.
   - *Afterwards the reader can* decide whether a list is the diagonal of a symmetric matrix with given eigenvalues
   - *Afterwards the reader can* build such a matrix with rotations in two coordinates
   - *Afterwards the reader can* prove that the $k$ largest diagonal entries are together at most the sum of the $k$ largest eigenvalues
   - *Afterwards the reader can* compare sums of a convex function over the diagonal and over the eigenvalues
   - *Needs* [How does an extremal principle find an eigenvalue?](#perturb): An eigenvalue as an extreme value, and a value on a unit vector as an average of eigenvalues.
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): Orthonormal eigenvectors.
   - *Needs* [What lies between two points, and between many?](geometry.md#positive-weights): Averages with weights that are not negative, and the convex hull of points.
   - *Leads to* [Is a solid given by its corners or by its walls?](geometry.md#polytopes): The hexagon is a polytope whose corners are the orders of a list. For $n$ different eigenvalues it has $n!$ corners.
   - *Leads to* [How is uncertainty measured?](probability.md#entropy): Sharing more evenly raises the entropy, and the reason is the same inequality for a convex function.
   - *Leads to* [Where must the eigenvalues lie?](#perturb): Here one knows the eigenvalues and asks for the diagonal. The other way round one knows the entries and asks where the eigenvalues are.
   - *For the writer:* The matrix of the numbers $|u_{ij}|^2$ has rows and columns with the sum one. So the diagonal is an average of the eigenvalues, but not an arbitrary one. The wrong turn is that each entry only has to lie between the smallest and the largest eigenvalue. For size three, with the right sum, this is indeed enough. For size four it is not: the eigenvalues $6,3,2,1$ do not allow the diagonal $5,5,1,1$, because two entries together may be at most $9$. Work the route from $6,2,1$ over $5,3,1$ to $3,3,3$ in full. The picture is the hexagon in the plane of all lists with the sum nine.
4. **Where must the eigenvalues lie?** **Exists:** `dev.lin.perturb.discs.where-to-look`. 2 atoms.
   - *Answer:* Draw around each diagonal entry a disc in the complex plane whose radius is the sum of the sizes of the other entries in its row. Every eigenvalue lies in at least one of the discs. The reason is a look at the largest coordinate of an eigenvector. A disc need not contain an eigenvalue. For a real symmetric matrix, if some discs lie apart from the rest, they hold as many eigenvalues as there are discs, counted with multiplicity.
   - *Opening:* Is this matrix invertible? Its diagonal is $10,-7,6$, and all other entries are small. One sees the answer without a determinant: a vector that is sent to zero would have a largest coordinate, and in this row nothing can cancel it.
   - *Afterwards the reader can* draw the discs of a matrix and say what they prove and what they do not prove
   - *Afterwards the reader can* prove that a matrix with a dominant diagonal is invertible
   - *Afterwards the reader can* make the discs smaller by stretching the coordinates
   - *Afterwards the reader can* bound the roots of a polynomial with a matrix
   - *Needs* [Which lines does a map keep?](#invariant): An eigenvalue is a number for which $A-\lambda$ is not invertible.
   - *Needs* [How far can each eigenvalue move?](#perturb): The eigenvalues of a symmetric matrix move without a jump.
   - *Needs* [When does one vector carry the whole operator?](#annihilate): The companion matrix of a polynomial.
   - *Leads to* [Can a poor guess repair itself?](computation.md#numerics): If the diagonal dominates, one can solve the equations by repeating a simple step, and every start leads to the solution.
   - *Leads to* [When does a chain settle?](#positive-matrices): In the matrix of a chain each row has the sum one and no entry is negative. So all eigenvalues lie in the unit disc.
   - *Leads to* [What do the powers of a matrix do in the long run?](#exponential): The discs can show that all powers tend to zero without calculating an eigenvalue.
   - *For the writer:* The refuted hope is that each disc holds an eigenvalue. For the rows $(0,1)$ and $(4,0)$ the eigenvalues are $2$ and $-2$, and the disc of radius one around zero is empty. With coordinates stretched by $1$ and $2$ both radii become $2$, and the discs touch both eigenvalues. The counting statement is proved for real symmetric matrices only, with the eigenvalues of $D+t(A-D)$, which move without a jump by the reading before. For other matrices it is true too, but the page does not prove it, so it does not say it. Close with x.lin.positive.root-bound.
5. **Which values does a matrix take on unit vectors?** *(tangent)* **Exists:** `dev.lin.perturb.range.shadow-of-a-sphere`. 1 atoms.
   - *Answer:* For a complex matrix $A$ the numbers $\langle v,Av\rangle$ with unit vectors $v$ form a convex compact set that contains all eigenvalues. For size two it is the shadow of a sphere, an ellipse with its interior, or a segment, or a point. For a normal matrix it is the convex hull of the eigenvalues, and so it tells nothing new. For other matrices it can be larger.
   - *Opening:* The matrix with a single entry $2$ above the diagonal has only the eigenvalue zero. But on unit vectors its form takes every value in a whole disc. What is the shape of the set of values, for any matrix?
   - *Afterwards the reader can* find the set of values for a normal matrix from its eigenvalues
   - *Afterwards the reader can* explain why the set is convex, with the sphere whose points are the lines of the complex plane of dimension two
   - *Afterwards the reader can* read from the set that all eigenvalues have a negative real part
   - *Needs* [How does an extremal principle find an eigenvalue?](#perturb): Values on unit vectors as averages of eigenvalues, for self-adjoint operators.
   - *Needs* [Which complex operators have an orthonormal basis of eigenvectors?](#spectral): Normal operators.
   - *Needs* [What lies between two points, and between many?](geometry.md#positive-weights): Convex sets.
   - *Leads to* [What is entanglement?](physics.md#entangled): The lines of the complex plane of dimension two are the points of a sphere. The same sphere describes the states of a quantum system with two levels.
   - *Leads to* [What do the powers of a matrix do in the long run?](#exponential): If the set lies to the left of the imaginary axis, no solution of $x'=Ax$ ever grows, not even for a short time.
   - *For the writer:* Not needed on the spine. Over the real numbers the real symmetric part alone decides the values, so the page must work with complex vectors. The product is conjugate linear in the first place in the entry on this set, and in the second place elsewhere; choose one and say it.

## Forms

Pairings without length: squares, signs and symplectic pairs.

<a id="quadratic"></a>

### When are two quadratic forms the same?

If a change of coordinates carries one into the other. If two is not zero, every form on a space of finite dimension becomes a sum of squares with coefficients, but the coefficients depend on the way that one takes. What remains depends on the numbers. Over the real numbers it is how many coefficients are positive, negative and zero. Over a finite field with an odd number of elements, for a form that has no zero coefficient once it is diagonal, it is the dimension and whether the product of the coefficients is a square.

*What belongs here.* A reading belongs if it compares forms under all invertible changes of coordinates. If only changes that keep lengths are allowed, the question belongs to *Which operators have perpendicular eigenvectors?* What is left when parts are cancelled belongs to *What remains of a form when its trivial planes are removed?*, and forms over the rational numbers to *When does an equation of degree two have a rational solution?*

1. **How is a form made diagonal?** **Exists:** `dev.lin.forms.diagonal.table-of-squares`. 3 atoms.
   - *Answer:* Take one vector with a value that is not zero. The vectors perpendicular to it form a complement, and one goes on there. Such a vector exists as soon as the form is not zero, because the squares know all products: $4xy=(x+y)^2-(x-y)^2$. For this two must not be zero, and over the field with two elements the form $xy$ cannot be made diagonal in any way.
   - *Opening:* You want to multiply large numbers and have only a table of squares. Is this enough? It is: $47\cdot53=50^2-3^2=2500-9$. The squares know all products. There were printed tables for this. Antoine Voisin's table of 1817 gives the whole part of a quarter of each square. A multiplication takes two lookups and a subtraction, and the parts left out cancel, because the sum and the difference of two whole numbers are both even or both odd.
   - *Afterwards the reader can* find the symmetric product that belongs to a quadratic form, and say where one divides by two
   - *Afterwards the reader can* complete squares in several variables, also if no square is there to begin with
   - *Afterwards the reader can* find a basis of perpendicular vectors for a given form
   - *Afterwards the reader can* explain why the coefficients are not determined, and how the determinant changes
   - *Needs* [What does a form say without lengths?](#nearest): Bilinear forms, Gram matrices, and when a space is the sum of a subspace and its perpendicular space.
   - *Helped by* [What does the procedure of Gram and Schmidt give?](#nearest): For a positive definite form over the real numbers the same steps give an orthonormal basis, if one also divides each vector by its length.
   - *Leads to* [What do the signs of a real form mean?](#quadratic): Two people get different coefficients. What must agree?
   - *Leads to* [When does $z^2=ax^2+by^2$ have only the solution zero?](numbers.md#hasse): Over the rational numbers one asks whether a form with three variables takes the value zero at a vector other than zero. The first step there is to make it diagonal.
   - *Leads to* [How does one know that no whole number is missing?](numbers.md#whole-numbers): The trace of a product is a form of this kind, and its determinant is the discriminant. A new basis over the whole numbers has the determinant $1$ or $-1$, so there the number does not change at all.
   - *For the writer:* The wrong turn is that $xy+yz+zx$ cannot be begun, because no square is there. One makes a square, $x=u+v$, $y=u-v$. In words: if $q(e_1)=q(e_2)=0$ and $b(e_1,e_2)\ne0$, then $q(e_1+e_2)=2b(e_1,e_2)\ne0$. Over $\mathbb F_2$ show directly that $xy$ is no $ax^2+by^2$ in any coordinates: over this field $(x+y)^2=x^2+y^2$, so such a sum is additive, and $xy$ is not. Mind the sentence: what is refuted is that $xy$ comes from a symmetric product. The splitting $V=U\oplus U^\perp$ is known from the first reading of nearest, for finite dimension and for a form that is nondegenerate on $U$. Here $U$ is spanned by a vector $e$ with $q(e)\ne0$, so this holds. It can fail otherwise: for the form $xy$ the first axis is its own perpendicular space. The picture cuts a rectangle with the sides $53$ and $47$. A strip of $3$ by $47$ is taken from its end and laid along the longer side of the remaining $50$ by $47$. The square with the side $50$ is then full but for a corner of $3$ by $3$. Close with x.lin.forms.isotropic. The table of Voisin is described in Denis Roegel's collection, which the page links.
2. **What do the signs of a real form mean?** **Exists:** `dev.lin.forms.inertia.no-more-plus`. 2 atoms.
   - *Answer:* Each of them counts. The number of plus signs is the largest dimension of a subspace on which the form is positive away from zero, and this has nothing to do with coordinates. So two real forms on spaces of the same finite dimension are the same exactly if their signs agree in number. Whether all signs are plus can be read from the determinants of the corners. That they are not negative is not enough for a form that is nowhere negative.
   - *Opening:* Two people complete the squares in $x^2+6xy+y^2$. One gets $(x+3y)^2-8y^2$, the other $2(x+y)^2-(x-y)^2$. The coefficients are different, and both are right. Could a third person, with more skill, get two plus signs?
   - *Afterwards the reader can* count the signs of a form in the way that is easiest for it
   - *Afterwards the reader can* prove that the number of plus signs does not depend on the way, with two subspaces that meet only in zero
   - *Afterwards the reader can* decide with corner determinants whether a form is positive, and say what the test does not say about zero
   - *Afterwards the reader can* make a positive form and another one diagonal at the same time
   - *Needs* [How is a form made diagonal?](#quadratic): Every form is a sum of squares with coefficients.
   - *Needs* [How much must two subspaces share?](#dimension): Two subspaces whose dimensions add up to more than the dimension of the space share a vector other than zero.
   - *Helped by* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](#spectral): The signs are also those of the eigenvalues.
   - *Leads to* [What does the second derivative decide?](analysis.md#second-order): Let a function have continuous second derivatives, and let its first derivative vanish at a point. If the form of the second derivatives there has no zero coefficient once it is diagonal, its signs tell pits, peaks and passes apart.
   - *Leads to* [What does parallel transport measure?](physics.md#gauge): In the geometry of space and time the form has one sign that differs from the others, and no choice of coordinates can remove it.
   - *Leads to* [How do coupled things oscillate?](physics.md#conserved): For small oscillations about a stable rest the energy of motion is a positive definite form, and the energy of position is another one, which we also take to be positive definite. Making both diagonal at once finds the motions in which all parts swing in step.
   - *For the writer:* The proof is one picture: a cone in space, with a line inside it and a plane outside. The wrong turn is that the number of plus signs is the number of positive entries on the diagonal of the matrix. In $x^2+6xy+y^2$ both are positive. For the corners take the proof by splitting in full, $d_n=d_{n-1}q(w)$, and tell the proof by interlacing in two lines. The false claim: the matrix with the diagonal $0,-1$. The problem x.lin.forms.two-at-once is a tangent worth its place: with one positive form, the other one has perpendicular axes for it.
3. **What are the forms over a finite field?** **Exists:** `dev.lin.forms.finite.circle-on-a-clock`. 3 atoms.
   - *Answer:* If the number of elements is odd, there are only two in each dimension from one on, among those that have no zero coefficient once they are diagonal. From two variables on such a form takes every value other than zero, so one can split off a square again and again, until one coefficient is left. This matters only up to squares. And a conic $ax^2+by^2=c$ with $a,b,c$ different from zero has almost as many points as the field has elements, one more or one less.
   - *Opening:* How many points has a circle? Take the numbers from $0$ to $6$ and calculate as on a clock with seven hours. Then $x^2+y^2=1$ has exactly $8$ solutions. With thirteen hours there are $12$, with $11$ hours $12$ again. If the number of hours is an odd prime, it is always one more or one less than this number. Who has counted so evenly?
   - *Afterwards the reader can* show that a form in two variables that has no zero coefficient once it is diagonal takes every value other than zero over a finite field with an odd number of elements, by comparing the sizes of two sets
   - *Afterwards the reader can* bring a form over a finite field to its short list, and decide when two are the same
   - *Afterwards the reader can* count the points of a conic with the lines through one of its points
   - *Afterwards the reader can* say what is different for the real numbers
   - *Needs* [How is a form made diagonal?](#quadratic): Every form is a sum of squares with coefficients, and a determinant that is known up to squares.
   - *Needs* [Which pairs of remainders occur?](rings.md#split-ring): Calculating with remainders.
   - *Helped by* [What do the signs of a real form mean?](#quadratic): The same question over the real numbers.
   - *Leads to* [When does $z^2=ax^2+by^2$ have only the solution zero?](numbers.md#hasse): If an odd prime divides none of the coefficients of $ax^2+by^2+cz^2=0$, there is a solution modulo this prime that is not zero. Some partial derivative is not zero there, so it can be improved to a solution with infinitely many digits. For the prime $2$ this fails.
   - *Leads to* [How many points has a curve modulo $p$?](numbers.md#gauss-sums): For other curves the number of points is not so even, and one asks how far it is from the number of elements.
   - *Leads to* [How many points has a circle modulo an odd prime?](numbers.md#reciprocity): Counting the points of $x_1^2+\cdots+x_n^2=1$ in two ways gives the law for two odd primes.
   - *For the writer:* The circle: $-ab=-1$ is a square modulo $5$ and $13$ and not modulo $3$, $7$ and $11$. So the counts are $4,12$ and $4,8,12$. The wrong turn is that the lines through $P$ give one point each, so $s+1$ points: a line in a direction with $q(d)=0$ has no second point on the conic, and there are two such directions or none. The tangent has no second point either, and it stands for $P$ itself. The whole question needs an odd prime number of hours: with nine hours the circle has $12$ points. Whether a vector other than zero has the value zero is a separate question. The real circle shows the same lines. The second proof, with signs, is told in short. The picture shows the eight points of the circle modulo $7$. With coefficients: $x^2+y^2$ and $3x^2+3y^2$ are the same form modulo $7$, because $9$ is a square, although $3$ is no square there.

<a id="witt"></a>

### What remains of a form when its trivial planes are removed?

1. **When may a part be cancelled?** 6 atoms.
   - *Needs, traced:* [How is a form made diagonal?](#quadratic)

<a id="symplectic"></a>

### How does an alternating form pair off the vectors?

In an alternating form no vector sees itself, so none can be split off alone. But each vector that sees anything has a partner, and the two can be split off together. So the vectors that see something come in pairs, the rank is even, and there is only one form of each rank. The pairs are also the reason why the determinant of an alternating matrix is a square, and why a linear map that keeps such a form does more than keep the volume. The shadow of a ball on the plane of a pair does not get smaller.

*What belongs here.* A reading belongs if it is about alternating forms on vector spaces, their normal form, or the maps that keep them. Products of vectors as such belong with grassmann, symmetric forms with quadratic, matchings with matching-c, and flows in phase space with phase-space.

1. **Why do alternating forms come in pairs?** **Exists:** `dev.lin.skew.even.stakes`. 4 atoms.
   - *Answer:* Because $b(v,v)=0$, a vector $e$ cannot be split off alone. If $b(e,f)=1$ for some $f$, the plane of $e$ and $f$ can be split off. What is left has two dimensions less. In the end only vectors remain that see nothing. So every alternating matrix has an even rank, and an odd one has the determinant $0$. A subspace in which nobody sees anybody has at most half the dimension of a space without such a rest.
   - *Opening:* Rock beats scissors, scissors beat paper, paper beats rock, and the loser pays the winner. Change the three stakes as you like. There is always a way to mix the three moves such that no reply of the opponent wins or loses on average. With four moves this need not be so. What is it about the number three?
   - *Afterwards the reader can* bring an alternating matrix into its normal form
   - *Afterwards the reader can* say why the determinant is zero for odd size, also where one cannot divide by two
   - *Afterwards the reader can* find the largest subspaces on which a form vanishes
   - *Needs* [What does a form say without lengths?](#nearest): Forms, their matrices, and what it means that two vectors are perpendicular.
   - *Needs* [Why are all volumes multiples of one?](#determinant): The sum over permutations, and why the transpose has the same determinant.
   - *Needs* [How is a form made diagonal?](#quadratic): For symmetric forms one vector at a time is split off.
   - *Leads to* [Why is the determinant of a skew matrix a square?](#symplectic): For even size the terms of the determinant do not cancel. What do they add up to?
   - *Leads to* [What do groups have more than modules?](algebra.md#extensions-modules): The commutators in a central extension form an alternating map. If a finite group $G$ has a centre $Z$ of prime order and $G/Z$ is commutative, then the index of $Z$ is a square.
   - *For the writer:* The mixture has the weights of the opposite stakes, and with stakes of the usual signs they are all positive. For other signs the numbers may be negative, and then it is no mixture of moves. Say this. The wrong turn is to look for a vector with $b(v,v)\ne0$, as for symmetric forms. The first proof for odd size divides by two. Over the field with two elements one needs the second one, or letters.
2. **Why is the determinant of a skew matrix a square?** **Exists:** `dev.lin.skew.square.six-numbers`. 3 atoms.
   - *Answer:* Because the matrix is a sum of planes, and the highest power of this sum is a multiple of the volume. The factor is the Pfaffian, a sum over all ways to pair off the indices. Under a change of the basis it is multiplied by the determinant of the change, and the matrix is multiplied by this determinant twice. So the determinant of the matrix is the square of the Pfaffian. For four rows it is the expression that decides whether a sum of planes is a plane. For odd size the Pfaffians that one gets by leaving out one index solve the homogeneous system.
   - *Opening:* Write six whole numbers above the diagonal of a table with four rows, and below the diagonal the same numbers with the opposite sign. The determinant is a sum of products of four numbers. Calculate it. It is a square, every time.
   - *Afterwards the reader can* calculate a Pfaffian by pairings and by expansion
   - *Afterwards the reader can* use it to solve a homogeneous system of odd size
   - *Afterwards the reader can* explain by a change of the basis why the determinant is a square
   - *Needs* [Why do alternating forms come in pairs?](#symplectic): The normal form of an alternating matrix.
   - *Needs* [When is a sum of planes again a plane?](#grassmann): Sums of planes and their square.
   - *Needs* [What does a matrix do to areas?](#grassmann): What a map does to the top product.
   - *Leads to* [Can one learn that everybody can be paired without finding a single pair?](combinatorics.md#matching-c): Pairings are perfect matchings. With letters for the lines of a graph the determinant tells whether there is one.
   - *Leads to* [Can a ball be pressed into a thin tube?](#symplectic): A map that keeps the form keeps its highest power, so it keeps the volume with its sign.
   - *For the writer:* That the determinant of a matrix of whole numbers is a square of a rational number follows at once from the normal form. That the root is a polynomial in the entries is more, and here letters help. Say both. The proof that lays two pairings over each other belongs with matchings. Do not divide by $n!$ over a field where it is zero. Close with x.lin.skew.tournament.
3. **Can a ball be pressed into a thin tube?** *(bridge)* **Exists:** `dev.lin.skew.keep.thin-tube`. 4 atoms.
   - *Answer:* It depends on what must stay the same. If only the volume counts, yes. A symplectic matrix keeps the sum of the areas of the shadows on the planes of the pairs. It keeps the volume too, because the volume is made from this form. But it can press a ball into a tube only if the two thin directions are not partners. On the plane of a pair the shadow of the ball never gets smaller. And with $\lambda$ also $\frac1\lambda$ is an eigenvalue.
   - *Opening:* Clay can be rolled into a thread as thin as you like, and the volume stays the same. In mechanics the state of a body consists of places and momenta. Motion keeps the volume there too. Take a ball of states, that is, of uncertainty. Can one move it so that the place and the momentum in one direction both become almost certain?
   - *Afterwards the reader can* test whether a matrix is symplectic
   - *Afterwards the reader can* find out which tubes admit the ball
   - *Afterwards the reader can* find the partners among the eigenvalues
   - *Needs* [Why do alternating forms come in pairs?](#symplectic): Pairs of partners.
   - *Needs* [Why is the determinant of a skew matrix a square?](#symplectic): The highest power of the form is a volume.
   - *Needs* [What does a product of two vectors remember?](#grassmann): The area of a parallelogram in a space of any dimension.
   - *Needs* [What does an eigenvalue depend on?](#invariant): Eigenvalues and their multiplicities.
   - *Leads to* [Why has a symplectic space no local shape?](geometry.md#phase-space): Gromov proved the same for all smooth maps that keep the form in every point. This is much harder.
   - *For the writer:* The image is an ellipsoid, and its shadow on the plane of a pair is a filled ellipse with at least the area of the disc. In a linear map this follows from two rows of the matrix. Say clearly that the uncertainty principle of quantum mechanics is another statement, and only alike. The proof for the determinant should be the one with the power of the form. The one with the eigenvalues can be compared in a line. Close with x.lin.skew.tubes.

<a id="form-symmetries"></a>

### What are the symmetries of a form made of?

1. **How many mirrors does a symmetry need?** 4 atoms.
   - *Needs, traced:* [What does a determinant say where one cannot divide?](#determinant) · [What does equal dimension buy?](#dimension) · [How is a form made diagonal?](#quadratic) · [When may a part be cancelled?](#witt)
2. **In which algebra does a vector square to its own length?** *(bridge)* 5 atoms.
   - Joins: [What algebra does a quadratic form generate?](algebra.md#clifford) · [What survives when circles may become lines?](geometry.md#circles)

## Several factors

Tensors, exterior powers and the space of subspaces.

<a id="tensors"></a>

### What does a bilinear map become when it is made linear?

A linear map on a new space, the tensor product, whose elements are sums of products of vectors. Every bilinear map passes through this space in exactly one way, and this property determines the space. Over a field its dimension is the product of the two dimensions. Linear maps between spaces of finite dimension, bilinear forms, traces and spaces over a larger field can all be described by tensors.

*What belongs here.* A reading belongs if it is about the tensor product of two spaces, or of two modules, and about the maps on it. Alternating products belong with grassmann, and permutations of many factors with tensor-symmetry. Which exact sequences survive a tensor product belongs with modules-first.

1. **What is a tensor?** **Exists:** `dev.lin.tensors.universal.place-for-pairs`. 4 atoms.
   - *Answer:* An element of a space made for one purpose: every bilinear map on two spaces becomes a linear map on it, in exactly one way. The space is built from formal sums of pairs by setting equal what bilinearity requires to be equal. How it is built can then be forgotten, because any two spaces that serve the purpose are matched by exactly one isomorphism that sends the product of $u$ and $v$ in one to their product in the other.
   - *Opening:* The area of a rectangle is its length times its width. Double the length and the area doubles. Double both and it is four times as large. So the area is not a linear function of the pair. Is there a space in which the pair has a place and the area is linear?
   - *Afterwards the reader can* decide whether a map of two arguments is linear, bilinear or neither
   - *Afterwards the reader can* define a linear map on a tensor product by its values on products, and check that this is allowed
   - *Afterwards the reader can* prove that two spaces are isomorphic by comparing what they are for
   - *Needs* [What may a linear map do on a basis?](#basis): Linear maps can be given on a basis.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): Between two products of the same objects there is exactly one isomorphism that respects the projections. Between two tensor products of $U$ and $V$ there is exactly one that respects the places $u\otimes v$ of the pairs. Both proofs compare round trips with the identity.
   - *For the writer:* The picture shows a triangle of three maps: from the pairs to the tensors, from the tensors to a space, and the bilinear map as the way around. The idea of a universal property is met here in linear algebra. The construction comes right after the definition, before the statement that products span. The page says once that $1$ stands for the identity map. It says that the sign $\otimes$ and the word product do not mean that two tensors are multiplied.
2. **How many products does a tensor need?** **Exists:** `dev.lin.tensors.rank.tables-for-adding`. 2 atoms.
   - *Answer:* As many as the rank of its matrix. In bases of the two spaces a tensor is a table of numbers, and products of two vectors are the tables of rank at most one. If both spaces have dimension at least two, some tensors are not products. A shortest sum is recognised by independent vectors on both sides.
   - *Opening:* A table with two rows and two columns holds the numbers $3,6$ and $5,10$. It is enough to write down $3,5$ and $1,2$ and to multiply. For which tables is this possible, and what is to be done with the others?
   - *Afterwards the reader can* compute the dimension of a tensor product and find a basis
   - *Afterwards the reader can* decide whether a tensor is a product of two vectors
   - *Afterwards the reader can* write a tensor as a shortest sum of products
   - *Afterwards the reader can* count the products over a finite field
   - *Needs* [What is a tensor?](#tensors): The tensor product and maps on it.
   - *Needs* [Why is the row rank the column rank?](#rank): The rank is the least width of a factorisation.
   - *Leads to* [How well can a matrix be compressed?](#svd): Which sum of $k$ products is nearest to a given table?
   - *Leads to* [What is entanglement?](physics.md#entangled): Let the spaces $H_1$ and $H_2$ of two quantum systems have finite dimension. A state vector of both together is a tensor in $H_1\otimes H_2$. It is entangled if it is not one product $u\otimes v$, that is, if its rank is at least $2$. Schmidt's decomposition writes it as a sum of the least number of products, each with a positive weight, and the vectors on each side are orthonormal.
   - *Leads to* [What does an extension look like from inside itself?](fields.md#symmetric-extension): The rule $(a,b),(c,d)\mapsto(ac-bd,\,ad+bc)$ multiplies complex numbers. With real coefficients it needs three products. If complex coefficients are allowed, and $a,b,c,d$ may be any complex numbers, two are enough, $(a+ib)(c+id)$ and $(a-ib)(c-id)$. There one sees the reason. With complex coefficients the ring of complex numbers falls apart into two copies of itself, and in a pair one multiplies place by place.
   - *For the writer:* The picture shows a table as the product of a column and a row, and beside it a table as a sum of two such products. The page shows parts (a) of the theorem on bases. Parts (b) and (c) are read on the next page. In the example on tensors that are not products only the first half is needed here. The part on matrix multiplication is a view ahead and is read as a formula with seven products: for three factors no method is known that always finds the least number quickly. Problem x.lin.bilinear.products belongs here.
3. **How does a linear map become a tensor?** **Exists:** `dev.lin.tensors.maps.in-and-out`. 3 atoms.
   - *Answer:* A functional and a vector together give a map: measure with the functional, and multiply the vector by the result. In finite dimension every linear map is a sum of such maps, so the maps are the tensors of the dual space with the target. For a map from a space to itself, letting each functional act on its own vector gives the trace, without a basis. A map of two arguments can also take them one after the other.
   - *Opening:* Add the diagonal entries of a matrix. In another basis the entries usually change, and this sum never does. Why?
   - *Afterwards the reader can* write a linear map as a sum of functionals times vectors
   - *Afterwards the reader can* compute a trace without choosing a basis, and find with it the dimension of the image of a projection in characteristic zero
   - *Afterwards the reader can* pass between a bilinear form and a map to the dual space
   - *Afterwards the reader can* say which linear maps are tensors in infinite dimension
   - *Needs* [How many products does a tensor need?](#tensors): Bases of tensor products.
   - *Needs* [Which measurements read off the coordinates?](#dual): Functionals and coordinates.
   - *Leads to* [What does it mean to be free on something?](categories.md#free-forget): Linear maps $U\otimes V\to W$ correspond to linear maps $U\to\operatorname{Hom}(V,W)$. In the same way homomorphisms from the free group on a set $X$ to $G$ correspond to maps from $X$ to $G$. Both are adjunctions.
   - *Leads to* [Why are characters orthogonal?](groups.md#characters): To average over a finite group is a projection, and its trace is the dimension of its image. For linear maps between two irreducible complex representations this dimension is 0 or 1, and this says that the characters are orthogonal.
   - *Leads to* [What does a form say without lengths?](#nearest): A bilinear form is a map from a space to its dual, and it is nondegenerate in finite dimension if this map is an isomorphism.
   - *For the writer:* The picture shows a map as two boxes, a functional that takes a vector in and a vector that comes out, joined by a number. For the trace the output is led back to the input. The page says that in infinite dimension a map comes from a tensor, and has a trace in this sense, only if its image has finite dimension. The idea of duality is met again.
4. **What does a tensor product do to maps?** **Exists:** `dev.lin.tensors.side.roots-that-add`. 2 atoms.
   - *Answer:* Two maps act side by side, one on each factor. In finite dimension the ranks are multiplied, and for maps of a space to itself the traces are too. A product of an eigenvalue of $f$ and one of $g$ is an eigenvalue of $f\otimes g$, and their sum is one of $f\otimes1+1\otimes g$. If one factor is a larger field, a space becomes a space over that field. Each old basis $v_i$ gives a new basis $1\otimes v_i$, and in it a map has the same matrix as before.
   - *Opening:* The number $\sqrt2$ is a root of $t^2-2$, and $\sqrt3$ is a root of $t^2-3$. Find a polynomial with integer coefficients that has the root $\sqrt2+\sqrt3$, without guessing.
   - *Afterwards the reader can* write down the matrix of a tensor product of two maps, and compute its rank, trace and determinant
   - *Afterwards the reader can* find a polynomial with rational coefficients for a sum or a product of two algebraic numbers
   - *Afterwards the reader can* extend a real space and its operators to the complex numbers
   - *Afterwards the reader can* decide when a matrix equation $AX-XB=C$ has exactly one solution
   - *Needs* [How does a linear map become a tensor?](#tensors): Maps as tensors, and the trace.
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvectors and eigenvalues.
   - *Leads to* [How is a character table filled in?](groups.md#characters): If a finite group acts on $U$ and on $V$, it acts on $U\otimes V$, and there the traces are multiplied. These traces, as functions on the group, are characters. So the product of two rows of a character table is again a character.
   - *Leads to* [Does a root of one equation help with another?](fields.md#adjoin): From polynomials of degrees $m$ and $n$ for $\alpha$ and $\beta$, a matrix of size $mn$ gives one of degree $mn$ for $\alpha+\beta$. Degrees of fields explain the bound: the field generated by $\alpha$ and $\beta$ has degree at most $mn$.
   - *For the writer:* The picture shows the four by four matrix of the opening as a table of blocks. The page explains that $\otimes_K$ names the field over which the product is formed, and that a number stands for that multiple of the identity. It checks the polynomial of the opening by squaring twice. Problem x.lin.bilinear.equation belongs here.
5. **What changes over a ring?** **Exists:** `dev.lin.tensors.rings.cube-and-tetrahedron`. 2 atoms.
   - *Answer:* The construction and the universal property stay, and the bases go. Without a basis a tensor product of two groups can be zero although neither group is. If the ring is not commutative, the scalar crosses from the right of one factor to the left of the other. The rule for taking two arguments one after the other holds in this generality.
   - *Opening:* Find a map from pairs, a class modulo 2 and a class modulo 3, to some abelian group, that is additive in each argument. The map that is always zero is one. Is there another?
   - *Afterwards the reader can* compute the tensor product of two finite cyclic groups
   - *Afterwards the reader can* define maps on a tensor product of modules by balanced maps
   - *Afterwards the reader can* keep left and right apart over a ring that is not commutative
   - *Needs* [What is a tensor?](#tensors): The construction and its universal property over a field.
   - *Needs* [How does a linear map become a tensor?](#tensors): One argument after the other.
   - *Leads to* [What does a tensor product keep, and what does it destroy?](rings.md#modules-first): Over a field, $f\otimes1$ is injective if $f$ is. Over the integers this can fail. Doubling is injective on $\mathbb{Z}$, but after tensoring with $\mathbb{Z}/2$ it is the zero map on a group with two elements.
   - *For the writer:* The picture shows a scalar that crosses the sign $\otimes$ from right to left. The construction comes right after the definition of balanced maps. The page begins with abelian groups: such a group is a module over the integers by repeated addition, and a map that is additive in each argument is balanced over them. There no left and right is needed, and the example with 2 and 3 comes first. The general case follows with the same words. The letter $K$ is not used for a subgroup on the page, because it was the field before. The remarks on a printed book are left out. The page finds the product of any two finite cyclic groups directly, from the image of $1\otimes1$ and Bézout's identity. Problem x.mod.exact.cyclic-hom gives it again from an exact sequence. It is for later, after the inquiry on exact sequences and tensor products.

<a id="grassmann"></a>

### How can a whole subspace be written as one vector?

Multiply the vectors of a basis, with a product that is $0$ if a factor occurs twice and is linear in each factor. The product remembers the subspace and one number more, the volume. Its coordinates are the minors, and a linear map acts on these products by its own minors. Not every sum of products is a product. For planes in a space of dimension $4$ one equation between six numbers decides, so the lines in space are the points of a quadric. To meet a given line is one linear condition on them. So one can calculate with lines as with points, and count how many of them meet four given ones.

*What belongs here.* A reading belongs if it calculates with products of vectors, or writes subspaces by such products. The volume of $n$ vectors in dimension $n$ belongs with determinant, products without a sign belong with tensors, and forms that pair off the vectors belong with symplectic. Derivatives of alternating forms belong to analysis.

1. **What does a product of two vectors remember?** **Exists:** `dev.lin.wedge.two.three-shadows`. 4 atoms.
   - *Answer:* Exactly their plane and the area in it, with a sign. Two pairs of independent vectors have the same product if and only if slides lead from one to the other. In coordinates the product is the list of the areas of the shadows on all coordinate planes, and over the real numbers the squares of these areas add up to the square of the area. In three dimensions there are three coordinate planes and three axes, and only for this reason can one write the product as a vector.
   - *Opening:* Hold a sheet of paper in a room, and let light fall on it straight from above, then straight from the front, then straight from the side. The three shadows have the areas $2$, $3$ and $6$. How large is the sheet? Its shape was not mentioned, and it does not matter. And how many shadows would one need in a space with four directions?
   - *Afterwards the reader can* calculate a product of two vectors and read off the area and the plane
   - *Afterwards the reader can* decide whether two pairs of vectors span the same plane with the same area
   - *Afterwards the reader can* say what the cross product is and why it needs three dimensions
   - *Needs* [Why must an area have a sign?](#determinant): Areas can be added only if they have a sign, and slides do not change them.
   - *Needs* [What does a linear map do to every volume?](#determinant): Alternating maps in $n$ vectors, and why they are multiples of one.
   - *Needs* [What is a tensor?](#tensors): A space that is made such that bilinear maps become linear.
   - *Needs* [How is a determinant computed cleverly?](#determinant): The formula of Cauchy and Binet.
   - *Leads to* [What does a matrix do to areas?](#grassmann): The coordinates of a product are minors. What does a matrix do to all of them at once?
   - *Leads to* [How is the shadow of a vector computed?](#nearest): The number $|v|^2|w|^2-(v\cdot w)^2$ is not negative because it is the square of an area. This is the inequality of Cauchy and Schwarz with its error term.
   - *For the writer:* A flat piece may have any shape, since the shadow on a plane multiplies all areas in the plane of the sheet by the same factor. The first wrong turn is to write the product as a vector at once. It works in three dimensions and hides that a plane, not a direction, is meant. It breaks for a stretching, where the arrow $v\times w$ does not follow its plane. The proof that teaches most is that $x\wedge v\wedge w=0$ finds the plane again. Build the space of products from coordinates, and prove the universal property for two factors in full, for $k$ factors by the same words. Close with x.lin.wedge.faces.
2. **What does a matrix do to areas?** **Exists:** `dev.lin.wedge.maps.nine-minors`. 2 atoms.
   - *Answer:* It acts linearly on the products of $k$ vectors, by a matrix whose entries are its minors with $k$ rows. One map after the other gives the product of these matrices. On the products of $n$ vectors nothing is left but a number, the determinant. The trace on the products of $k$ vectors is, up to a sign, a coefficient of the characteristic polynomial, and the eigenvalues there are the products of $k$ eigenvalues.
   - *Opening:* A matrix with three rows has nine minors with two rows. Write them into a new matrix of the same size. Do this for two matrices $A$ and $B$, and multiply. One gets the matrix of the minors of $AB$. Why should that be so?
   - *Afterwards the reader can* write down the matrix on products and use it for a composition
   - *Afterwards the reader can* read the rank and the eigenvalues on products from those of the map
   - *Afterwards the reader can* find the coefficients of a characteristic polynomial from minors
   - *Needs* [What does a product of two vectors remember?](#grassmann): Products of vectors, their space and their coordinates.
   - *Needs* [What does an eigenvalue depend on?](#invariant): Eigenvalues, the characteristic polynomial and the trace.
   - *Needs* [How does the rank show without any choice?](#rank): The rank is the size of the largest minor that is not zero.
   - *Leads to* [When is a sum of planes again a plane?](#grassmann): Products span the space of products. Do they fill it?
   - *Leads to* [Which axes does a map prefer?](#svd): The largest factor for areas is the product of the two largest singular values.
   - *For the writer:* The picture shows a plane and its image, and that the area of every figure in this plane is multiplied by the same number. This number depends on the plane, in contrast to the determinant. The proof to dwell on is the one for $\det(1+tf)$, since each vector of the basis either stays or moves. It explains why sums of minors on the diagonal occur. Warn that the minors that are not on the diagonal do not enter the trace. Close with x.lin.wedge.compound.
3. **When is a sum of planes again a plane?** **Exists:** `dev.lin.wedge.sums.two-ropes`. 4 atoms.
   - *Answer:* In three dimensions always. In four dimensions $e_1\wedge e_2+e_3\wedge e_4$ is no product. One equation between the six coordinates decides, and two rows of the table of coordinates already give the plane. Every element is a sum of products of independent vectors, so half the dimension is always enough. The planes in $K^4$, which are the lines in space, are the points of a quadric.
   - *Opening:* Two ropes pull at a boat, at different points and in different directions. A force together with its moment is a product of two vectors in $\mathbb R^4$. Is there always one rope that has the same effect as two? That is the question whether a sum of two products is a product.
   - *Afterwards the reader can* test six numbers and find the plane that belongs to them
   - *Afterwards the reader can* shorten a sum of products
   - *Afterwards the reader can* say when two lines in space meet
   - *Needs* [What does a product of two vectors remember?](#grassmann): A product remembers its plane.
   - *Needs* [How much must two subspaces share?](#dimension): How two planes in four dimensions can lie.
   - *Leads to* [Why do alternating forms come in pairs?](#symplectic): To take one plane away at a time also brings every alternating form into its shortest shape.
   - *Leads to* [How many lines meet four lines?](#grassmann): Lines are points on a quadric, and to meet a line is a linear condition.
   - *For the writer:* Then count over the field with two elements. There are 35 planes and 63 elements that are not zero. The key step is to take away one plane so that nothing of two basis vectors is left. It is elimination for two rows and two columns at once. In (a) of the test nothing is divided by two, and over a field with $1+1=0$ the equation $\omega\wedge\omega=0$ says nothing. Close with x.lin.wedge.ten-ways.
4. **How many lines meet four lines?** *(bridge)* **Exists:** `dev.lin.wedge.four.edges-of-a-cube`. 2 atoms.
   - *Answer:* As many as a certain $2$ by $2$ matrix has lines that it keeps. If any two of the four lines are skew, two of them can be taken as the two axes of $K^2\oplus K^2$, the third one as the graph of the identity and the fourth one as the graph of a matrix $M$. The lines that meet all four belong to the eigenvectors of $M$. So there are two, one, none, or infinitely many over an infinite field. Over the complex numbers there is always one.
   - *Opening:* Take three edges of a cube of which no two meet and no two are parallel, and prolong them. How many lines meet all three? Now add a diagonal of the cube that meets none of them. How many lines meet all four?
   - *Afterwards the reader can* find the lines that meet three or four given lines
   - *Afterwards the reader can* turn a question on lines in space into one on eigenvectors
   - *Afterwards the reader can* tell from one number whether there are two real lines, one or none
   - *Needs* [When is a sum of planes again a plane?](#grassmann): Lines in space are planes in a space of dimension four, and when two of them meet.
   - *Needs* [Which lines does a map keep?](#invariant): Eigenvectors and the lines that a map keeps.
   - *Leads to* [How much of a matrix can be read off from lines?](groups.md#gl): The four lines have two numbers that no choice of coordinates changes, the trace and the determinant of $M$. For four points on a line there is one, the cross ratio.
   - *For the writer:* The lines that meet three lines form one family, and over the real numbers they fill a hyperboloid or a surface like it. Let the reader move a point along the first edge first. Then a line through this point meets the two others in exactly one way. The second proof uses the quadric and four linear conditions. It explains the number two without any coordinates, and says less about special positions. Compare the two. The number that decides is $(\operatorname{tr}M)^2-4\det M$, and up to a square factor it is the determinant of the pairings of the four lines. Close with x.lin.wedge.cube.

<a id="tensor-symmetry"></a>

### How do the symmetries of a space act on its tensors?

1. **What do permutations of the factors see?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](groups.md#characters) · [What does a group become if one may also add?](groups.md#complete-reducibility) · [Which triangles can be reached?](#invariant) · [Which matrices generate everything?](rings.md#semisimple) · [How are their characters computed?](groups.md#symmetric-reps) · [Where do the irreducible ones live?](groups.md#symmetric-reps) · [How many tableaux are there?](combinatorics.md#tableaux)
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
   - Joins: [When must many convex sets share a point?](geometry.md#helly) · [How much can flow through a network?](combinatorics.md#network) · [When can everyone be matched?](combinatorics.md#matching-c) · [What goes wrong in infinitely many dimensions, and what holds?](analysis.md#banach) · [How do many people decide?](combinatorics.md#together-c)
Exactly if one cannot derive a contradiction from it by adding. If finitely many linear inequalities over the real numbers have no common solution, one can multiply them by numbers that are not negative and add them, and what comes out is $0\le-1$. So both answers have a short proof: a solution, or a list of multipliers. The same theorem says when a value is the best one. The multipliers prove that nothing larger is possible.

*What belongs here.* A reading belongs if it is about finitely many linear inequalities over the real or the rational numbers and about the multipliers that prove something with them. Walls between general convex sets belong with positive-weights, and the corners and faces of what the inequalities cut out belong with polytopes.

1. **What certifies that there is none?** **Exists:** `dev.lin.inequalities.none.zero-below-minus-two`. 3 atoms.
   - *Answer:* Multipliers that are not negative. If one multiplies the inequalities $Ax\le b$ by them and adds, all unknowns disappear, and a negative number is left on the right. For a system without a solution there are always such multipliers. One finds them by getting rid of one unknown after the other. In the form with $Ax=b$ and $x\ge0$ the theorem says that a vector outside a cone can be separated from it by a plane.
   - *Opening:* Three conditions, $x+2y\le4$, $x\ge y+3$ and $y\ge1$. Any two of them can be satisfied together. All three cannot. How do you convince somebody who does not want to search?
   - *Afterwards the reader can* find multipliers that show that a system of linear inequalities has no solution
   - *Afterwards the reader can* get rid of one unknown, and read the multipliers from the calculation
   - *Afterwards the reader can* translate between inequalities and a vector outside a cone
   - *Afterwards the reader can* say what changes when only whole numbers are allowed
   - *Needs* [What prevents a system from being solvable?](#elimination): For equations a combination of the rows shows that there is no solution.
   - *Needs* [When does a wall fit between two sets?](geometry.md#positive-weights): A wall between a closed convex set and a point outside.
   - *Helped by* [What does a subspace become among the measurements?](#dual): A combination of the equations is a measurement that vanishes on all columns.
   - *Leads to* [What is the best value of a linear function?](#inequalities): That nothing better exists is a statement that some system has no solution. So it too has multipliers as a proof.
   - *Leads to* [What does volume force?](geometry.md#lattice-points): With whole numbers the theorem fails. There one needs other reasons, for example a volume.
   - *Leads to* [What does a proof of "and", "or" and "if" consist of?](logic.md#proof-objects): A derivation is an object that somebody else can check line by line. Here it is a list of numbers.
   - *For the writer:* Begin with equations, where any multipliers will do and the reason is known. The new thing is only that a multiplier for an inequality must not be negative. The elimination is shown on the opening, then once in general. The number of inequalities can grow very fast, so say that this is a proof and seldom a good method. The two proofs of the lemma of Farkas get a map. In the proof by separation the delicate step is that the cone is closed; show why a cone with infinitely many generators need not be. The refuted hope: over the whole numbers $2x\le1$, $-2x\le-1$ has no solution and no such proof. A betting example: either prices come from weights, or somebody can win without a risk.
2. **What is the best value of a linear function?** **Exists:** `dev.lin.inequalities.best.two-offers`. 1 atoms.
   - *Answer:* Every choice $y\ge0$ with $A^{\mathsf T}y\ge c$ proves an upper bound $b\cdot y$ for $c\cdot x$ on the set of the $x\ge0$ with $Ax\le b$. If this set is not empty and the values are bounded above, the best value is reached, the least bound is reached too, and they are equal. So a best solution comes with a proof that it is one. Then each multiplier that is not zero belongs to an inequality in which there is equality.
   - *Opening:* Somebody bakes $x$ trays of bread and $y$ trays of cake, with $x+y\le4$ and $x+3y\le6$, and earns $3x+5y$. They claim that $14$ is the best possible. One line proves it: twice the first condition plus the second.
   - *Afterwards the reader can* prove an upper bound for a linear function by adding conditions
   - *Afterwards the reader can* write down the other problem, and explain what its unknowns mean as prices
   - *Afterwards the reader can* find a best solution and its proof together, by looking where equality must hold
   - *Afterwards the reader can* say what can happen if there is no solution or no bound
   - *Needs* [What certifies that there is none?](#inequalities): Multipliers for a system without a solution.
   - *Helped by* [What does a map become among the measurements?](#dual): The other problem has the transposed matrix.
   - *Leads to* [What is a game worth?](#inequalities): If two sides choose secretly, each has a linear problem of its own, and these are the two problems of the theorem.
   - *Leads to* [Why is the largest flow the smallest cut?](combinatorics.md#network): The largest flow is a best value, and a cut is a proof that no more can flow.
   - *Leads to* [Is a solid given by its corners or by its walls?](geometry.md#polytopes): If the set of solutions is bounded and not empty, a best value is reached at a corner.
   - *For the writer:* The prices are the answer to what an hour of the oven is worth. Keep the letters of the entry. The proof reads the contradiction as a better solution, and the case in which the last multiplier is zero is the one that writers forget. Show that both problems can be without a solution. The claim on equality is short and must be stated with both directions. With whole numbers a gap can remain: $2x\le1$, $x\ge0$, largest $x$.
3. **What is a game worth?** *(tangent)* **Exists:** `dev.lin.inequalities.game.left-or-right`. 1 atoms.
   - *Answer:* In a game with finitely many choices on each side, in which one side wins what the other loses, there is a number $v$ such that the first side can secure at least $v$ on average and the second can prevent more. For this both must choose by chance, with the right weights. If both had to choose openly and without chance, there would in general be a gap between the two.
   - *Opening:* You hide a coin in one hand, and I guess. If it is in the left hand and I find it, I win $2$. If it is in the right hand and I find it, I win $1$. If I guess wrongly, I win nothing. What would you pay me to play, and how should you hide the coin?
   - *Afterwards the reader can* compute the value of a small game and the weights of both sides
   - *Afterwards the reader can* prove a value by giving one mixed choice for each side
   - *Afterwards the reader can* explain why the order of choosing matters without chance and does not matter with it
   - *Needs* [What is the best value of a linear function?](#inequalities): The best value and the best bound agree.
   - *Leads to* [What is a stable bargain?](combinatorics.md#together-c): If more than two sides play, they can join forces. Then one asks for a division of the gain that no group wants to leave, and again multipliers decide whether there is one.
   - *For the writer:* For the coin the hider takes the left hand with probability one third, and the value is two thirds. The proof by duality needs that all entries are positive, and adding one number to all entries changes nothing but the value.
4. **How often is a best value certified by a wall?** *(bridge)* 5 atoms.
   - *Answer:* Again and again, and with the same picture. What is possible forms a convex set. If something is not in it, a wall lies between, and the wall is a list of numbers that can be checked. For a flow it is a cut, for a matching a set with too few partners, for a division of a gain a timetable of groups that would gain more. In infinite dimension the wall needs one more condition on the sets.
   - *Opening:* Five people want five different jobs, and it cannot be done. The shortest explanation names three of them who together know only two jobs. For a pipe network the shortest explanation is a cut. Are these explanations of one kind?
   - *Afterwards the reader can* say in a given problem what the convex set, the point outside and the wall are
   - *Afterwards the reader can* read the condition for a matching or a flow from the theorem on multipliers
   - *Afterwards the reader can* explain what must be added when the numbers in the answer shall be whole
   - *Needs* [What certifies that there is none?](#inequalities): Multipliers as a reason for a no.
   - *Needs* [What is the best value of a linear function?](#inequalities): A best value and its proof.
   - *Needs* [Everybody has a list of candidates. When can all choose at once, each a different one?](combinatorics.md#matching-c): The condition for a matching.
   - *Needs* [Why is the largest flow the smallest cut?](combinatorics.md#network): Flows and cuts.
   - *Needs* [What is a stable bargain?](combinatorics.md#together-c): The core of a game with many players.
   - *Leads to* [Are there enough continuous linear measurements?](analysis.md#banach): In infinite dimension the same walls show that there are enough continuous linear functions.
   - Joins: [When must many convex sets share a point?](geometry.md#helly) · [How much can flow through a network?](combinatorics.md#network) · [When can everyone be matched?](combinatorics.md#matching-c) · [What goes wrong in infinitely many dimensions?](analysis.md#banach) · [How do many people decide?](combinatorics.md#together-c)
   - *For the writer:* Not to be written before the readings on matchings, flows and bargains. The multipliers for flows and matchings can be taken to be whole numbers, and this does not follow from the theorem on inequalities. It is a property of these matrices, and the page must say where it comes from.

<a id="positive-matrices"></a>

### What does a matrix with positive entries do in the long run?

It turns every positive vector towards one direction, and in the end it multiplies by one number in each step. The reason is that averages with positive weights bring numbers closer together. Zeros in the matrix can spoil this only if some coordinates never hear of others, or if they hear of them only at fixed times. The number can be enclosed between two bounds after each step, with no equation to solve. It decides how fast a population grows, whether an economy can feed itself, and, for sums in place of products, the pace of a timetable.

*What belongs here.* A reading belongs if it is about real matrices without negative entries and uses the order of the numbers. The random walker, his meetings and his times of return belong to chains. The calculation of eigenvalues of general matrices belongs to numerics, and the fixed-point theorem behind another proof of existence to loops-first.

1. **Why does the beginning not matter?** **Exists:** `dev.lin.positive.direction.any-fraction`. 3 atoms.
   - *Answer:* Compare two positive vectors by the least and the greatest ratio of their coordinates. A matrix with positive entries makes new ratios which are averages of the old ones, each with a weight that is not too small. So the gap between the least and the greatest ratio shrinks by a fixed factor in each step. The directions of all positive vectors come together, and their common limit is kept by the matrix. This is the only positive eigenvector up to a factor, and its eigenvalue is greater than the absolute value of every other one.
   - *Opening:* Write down any fraction with a positive numerator and a positive denominator, $\frac{17}3$ for example. Make a new one: the new numerator is the old one plus twice the denominator, and the new denominator is the sum of the two. Go on like this. After eight steps you have $1.41421\ldots$, and so has your neighbour, who began with $\frac1{100}$. Where does the number come from, and where has the beginning gone?
   - *Afterwards the reader can* find the growth and the direction of a positive matrix by repetition, with a bound for the error after each step
   - *Afterwards the reader can* prove that there is only one positive direction that a positive matrix keeps
   - *Afterwards the reader can* explain why no other eigenvalue is as large in absolute value
   - *Needs* [What does an eigenvalue depend on?](#invariant): Eigenvalues and eigenvectors.
   - *Needs* [What lies between two points, and between many?](geometry.md#positive-weights): An average with positive weights lies between the least and the greatest value.
   - *Leads to* [How many zeros can growth bear?](#positive-matrices): All entries were positive. How many zeros does the theorem bear?
   - *Leads to* [How can one enclose the growth without calculating it?](#positive-matrices): The least and the greatest ratio enclose the number. Does this work for every vector, without repetition?
   - *Leads to* [What can a turning number prove?](topology.md#loops-first): For three coordinates the direction is a fixed point of a map of a triangle. That proof gives existence and no speed.
   - *Leads to* [How are all eigenvalues found at once?](computation.md#numerics): The same repetition for matrices with negative entries, where a poor start can hide the largest eigenvalue.
   - *For the writer:* Begin with the fraction and with the matrix $\begin{pmatrix}1&2\\1&1\end{pmatrix}$. The wrong turn: the start must leave some trace, as it does for a sum. It leaves one in the length, and none in the direction. The proof that teaches most is the first step by oscillation: ratios are averaged. Show the interval between the least and the greatest ratio on a line, step after step. Say that the fraction squared tends to two because the kept direction has $x+2y=\rho x$ and $x+y=\rho y$. Then the largest modulus, by the rescaling to rows with the sum one.
2. **How many zeros can growth bear?** **Exists:** `dev.lin.positive.zeros.three-year-beetles`. 3 atoms.
   - *Answer:* Draw an arrow from $j$ to $i$ whenever $a_{ij}\ne0$. If every place can be reached from every other, there is still one positive direction and one number for it. But other eigenvalues can have the same absolute value, and then the vector may go round for ever. This happens exactly if the lengths of all round trips have a common divisor greater than one. If they have none, some power of the matrix has only positive entries, and everything is as before.
   - *Opening:* A beetle lives for at most three years. Half of the beetles survive the first year, a third of these the second, and each one that reaches the third year leaves six young ones and dies. Begin with $600$ young beetles. After three years there are again $600$ young ones and no others, and so on for ever. Begin with $600$, $300$ and $100$ of the three ages, and nothing ever changes. Why does this population remember its beginning?
   - *Afterwards the reader can* read from the arrows whether there is one positive direction, and whether the start is forgotten
   - *Afterwards the reader can* find the period of a matrix from two round trips
   - *Afterwards the reader can* decide after how many steps all entries must be positive
   - *Needs* [Why does the beginning not matter?](#positive-matrices): The theorem for positive entries.
   - *Needs* [Which numbers can be reached from two?](numbers.md#division): The numbers that one reaches with steps of two lengths have the greatest common divisor as their measure.
   - *Leads to* [How can links decide which page comes first?](#positive-matrices): A net of links has many places without a way back. One can add a small number to every entry.
   - *Leads to* [When does a random walk forget where it began?](probability.md#chains): For a random walk the period is what two walkers have who never meet.
   - *Leads to* [How can one tell whether two graphs have the same endless walks?](dynamics.md#symbols): The entries of the powers count ways. So the number of the theorem says how fast the number of ways grows.
   - *For the writer:* The beetles are from a paper by Bernardelli of 1941. The wrong turn: if every place can be reached, then after many steps every place is reached from every other at the same time. The beetles break it. Existence without all positive entries follows by a trick worth showing: $(I+A)^{n-1}$ is positive and commutes with $A$. Close with the bound of Wielandt and the matrix that needs all of it.
3. **How can one enclose the growth without calculating it?** **Exists:** `dev.lin.positive.bounds.ten-numbers`. 3 atoms.
   - *Answer:* Take any positive vector and look at the ratios of its coordinates after one step and before. The number of growth lies between the least and the greatest of them. The best vector makes both equal. So a guess is a proof, from both sides. The row sums are the bounds for the vector of ones, and the positive row that the matrix keeps says what each coordinate is worth for the future.
   - *Opening:* A savings club has a table with ten rows and ten columns of positive numbers, and each year the ten accounts are multiplied by it. Its treasurer says that in the long run the money grows by less than $5$ percent a year, and as a proof they write down ten numbers, nothing else. You check it in a minute with a pencil. How can ten numbers prove something about all years to come?
   - *Afterwards the reader can* bound the growth from both sides with one vector
   - *Afterwards the reader can* say how the growth changes when an entry grows
   - *Afterwards the reader can* use the left eigenvector to compare what two starts leave behind
   - *Needs* [Why does the beginning not matter?](#positive-matrices): The number and the direction.
   - *Helped by* [What certifies that there is none?](#inequalities): A bound with a certificate that anybody can check.
   - *Leads to* [When can an economy feed itself?](#positive-matrices): The case in which the number must be less than one.
   - *Leads to* [Where must the eigenvalues lie?](#perturb): For general matrices, circles take the place of the two bounds.
   - *For the writer:* The certificate: ten positive numbers $x$ with $Ax\le1.05x$. The wrong turn is that the largest entry decides the growth, or the largest row sum. Show two tables with the same row sums in another order. The proof is one line with the left eigenvector: $\rho\,ux=uAx$. The limit $\rho^{-k}A^k\to vu$ with $uv=1$ says that the past is remembered by one number, $ux$.
4. **When can an economy feed itself?** **Exists:** `dev.lin.positive.economy.steel-for-steel`. 4 atoms.
   - *Answer:* If making one unit of each good uses up amounts of the others, a demand $d$ needs a production $x$ with $x=Ax+d$. This is possible for every demand without negative production exactly if the growth number of $A$ is less than one, and exactly if one single plan exists that leaves something of every good. Then $x=d+Ad+A^2d+\cdots$: the demand, what is needed for it, what is needed for that, and so on.
   - *Opening:* For a tonne of steel one needs $0.3$ tonnes of coal, and for the machines steel again. For a tonne of coal one needs steel for the mine. Everything needs everything. Someone wants to buy one more car. How much more steel must be made, if one counts the steel for the coal for the steel? And can it happen that the chain never ends?
   - *Afterwards the reader can* decide from one plan whether every demand can be met
   - *Afterwards the reader can* calculate the whole need by a series and by a system of equations, and explain why they agree
   - *Afterwards the reader can* say why no negative number can appear in the answer
   - *Needs* [How can one enclose the growth without calculating it?](#positive-matrices): One vector as a certificate.
   - *Needs* [When does repeating a step lead to a solution?](analysis.md#contraction): The series of the powers.
   - *Leads to* [What is the best value of a linear function?](#inequalities): If a good can be made in several ways, one looks for the best plan.
   - *Leads to* [Where does the walker arrive first?](probability.md#chains): The same series counts how often a walker is at each place before he leaves.
   - *For the writer:* Name Leontief. Keep the units clear: the entries depend on them, and the growth number does not, since a change of units is a diagonal change of basis. The wrong turn: a column sum above one means that the good eats more than it gives. It depends on the units. Prices are the row version: $p=pA+w$.
5. **How can links decide which page comes first?** **Exists:** `dev.lin.positive.links.thousand-pages`. 2 atoms.
   - *Answer:* A page is important if important pages point to it. This sentence is an equation for an eigenvector. It can have many solutions, or keep going round. If each reader leaves the links now and then and opens any page, all entries become positive. Then there is one solution, and each step of the repetition brings two guesses closer by the chance of staying with the links.
   - *Opening:* Counting links is a bad way to rank pages, since anyone can make a thousand pages that point to their own. One wants to count a link the more, the more important the page is from which it comes. But this is what one wants to find out. How can one begin?
   - *Afterwards the reader can* write down the equation and solve it for a small net
   - *Afterwards the reader can* bound the number of steps for a wanted accuracy, whatever the size of the net
   - *Afterwards the reader can* find out what a group of pages can gain by linking to each other
   - *Needs* [How many zeros can growth bear?](#positive-matrices): What goes wrong without positive entries.
   - *Leads to* [Where is the walker in the long run?](probability.md#chains): The same numbers as shares of time of a walker, and as waiting times.
   - *For the writer:* The contraction has a two-line proof in the sum of absolute values: the common part of the two guesses cancels. The number of steps does not depend on the number of pages. The wrong turn: one must solve a system with a billion unknowns. Say what is known about the present ranking of search engines only with a source.
6. **What is the pace of a timetable?** *(tangent)* **Exists:** `dev.lin.positive.pace.four-minutes`. 2 atoms.
   - *Answer:* Trains wait for each other. The next departure is the greatest of several sums, so plus takes the place of times and the maximum that of plus. The theorem survives: if every station depends on every other, there is one pace, and it is the largest mean time of a round trip. No average over all trips counts, only the slowest round.
   - *Opening:* Two stations have one circle line each, with rounds of $2$ and $3$ minutes, and there is a line between them, with $5$ minutes one way and $3$ minutes back. One train is on each of the four ways, and at each departure all trains wait for each other so that one can change. How often can a train leave? There are four numbers and one answer, $4$ minutes. Which of the four trips would you shorten?
   - *Afterwards the reader can* find the pace of a small timetable and the trips that decide it
   - *Afterwards the reader can* carry a calculation from plus and times to maximum and plus and back
   - *Afterwards the reader can* say what remains of the theorem and what is lost
   - *Needs* [How many zeros can growth bear?](#positive-matrices): Every place can be reached from every other.
   - *Leads to* [How can one enclose the growth without calculating it?](#positive-matrices): The two bounds hold here as well, with differences in place of ratios.
   - *For the writer:* The atom has the minimum. Say once that signs change it to the maximum. The round trips have the means 2, 3 and (5+3)/2 = 4, so the pace is 4, and only the ways between the stations are worth shortening, down to a mean of 3. The bridge is $h^{-1}\ln\rho(e^{hA})$ for large $h$.
