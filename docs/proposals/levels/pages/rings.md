<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Rings

A tree whose trunk divides where commutativity is given up. A ring is known through its ideals first, then through its modules.

## First words

Rings, modules, polynomials and prime ideals, from their definitions.

<a id="ring-actions"></a>

### What is a ring, seen through what it acts on?

A ring is a collection of additive maps that is closed under sums, negatives and composition and contains the identity. A module is an abelian group on which a ring acts by such maps. Vector spaces, abelian groups and operators on a space are modules over three kinds of rings. Many arguments about vectors survive, since they only add, multiply by scalars and compare. What is lost is division. An element may be killed by a scalar that is not zero, a module may have no basis, and over some rings one module has bases of different sizes.

*What belongs here.* A reading belongs if it asks what a ring does to modules, or what modules say about the ring, for a ring that need not even commute unless this is said. Vector spaces have their own inquiries in linear algebra. Modules over principal ideal domains, tensor products and simple modules come later in this tree.

1. **What does it mean that a ring acts?** **Exists:** `dev.mod.first.action.what-a-ring-does`. 7 atoms.
   - *Answer:* The additive maps of an abelian group to itself can be added and composed, and they form a ring. A module is a ring homomorphism into such a ring. The integers act on every abelian group in exactly one way. Other rings may act in one way, in several, or in none. Every ring acts on itself without loss, so every ring is a ring of additive maps.
   - *Opening:* On the points of the plane with integer coordinates, "turn by a quarter" and "double" are two things one can do. They can be added, "turn and add the double", and done one after the other. Doing the quarter turn twice is the same as multiplying by $-1$. So among the maps there is a square root of $-1$, and nobody had to invent it.
   - *Afterwards the reader can* translate an action of a ring into a ring homomorphism, and back
   - *Afterwards the reader can* decide whether a given abelian group can be a module over $\mathbb Z/n$, $\mathbb Q$ or $\mathbb Z[i]$, and in how many ways
   - *Afterwards the reader can* say why the side on which the scalars stand matters if the ring does not commute
   - *Afterwards the reader can* find a ring among the additive maps of its own additive group
   - *Helped by* [What do adding, shuffling and turning have in common?](groups.md#group-laws): Groups come from maps that can be undone. Here the maps can also be added, and need not be undone.
   - *Helped by* [What does Cayley's embedding look like among all permutations?](groups.md#coset-actions): Cayley's embedding of a group is the same argument with one operation.
   - *Leads to* [When does one vector carry the whole operator?](linear.md#annihilate): A vector space with one operator is a module over the polynomials. This is a theorem, [[mod.operator.structure]], and it is the action of a ring again.
   - *Leads to* [What does Cayley's embedding look like among all permutations?](groups.md#coset-actions): The permutations of a group that commute with all left translations are the right translations. The additive maps of a ring that commute with all multiplications from the left are the multiplications from the right. In both cases the image of the identity decides.
   - *Leads to* [When does a module have a basis?](#ring-actions): What survives of linear algebra when the scalars are only a ring.
   - *For the writer:* Begin with the maps and let the laws of a ring be read off them, then give the definition. The two distributive laws are the point where a beginner must slow down. $f(g+h)=fg+fh$ needs that $f$ is additive, and $(f+g)h=fh+gh$ does not. The picture is the lattice of integer points with a square, turned and doubled, and the sum of the two images. The problem on the Gaussian integers (x.mod.first.quarter-turn) closes the page. The example mod.first.eg-plane speaks of bases in passing, so show here only its actions and submodules, and give the rest when bases are defined. The law $1a=a$ is part of the definition. Say that without it every ring could act by $ra=0$.
2. **What can one element generate?** **Exists:** `dev.mod.first.cyclic.one-element`. 6 atoms.
   - *Answer:* All its multiples, and nothing else. This module is the ring divided by the left ideal of the scalars that kill the element. So the modules with one generator are the quotients of the ring by left ideals. Over a commutative ring the module determines the ideal. In general a different generator may have a different one.
   - *Opening:* In $\mathbb Z/12$ start at $8$ and keep adding it. The numbers $8,4,0$ come, and then they repeat. The multiples of $8$ look like $\mathbb Z/3$, and the scalar that shows this is $3$, the first positive integer that kills $8$.
   - *Afterwards the reader can* find the submodule that given elements generate, and test whether a subset is a submodule
   - *Afterwards the reader can* compute the annihilator of an element and describe the module it generates as a quotient of the ring
   - *Afterwards the reader can* recognise left ideals as submodules and two-sided ideals as what one may divide a ring by
   - *Afterwards the reader can* regard a module that an ideal kills as a module over the quotient ring
   - *Needs* [What does it mean that a ring acts?](#ring-actions): The definitions of rings, modules, submodules and linear maps.
   - *Helped by* [What does dividing out the kernel leave?](groups.md#homs): The multiples $rx$ correspond to the cosets of the annihilator of $x$, because it is the kernel of the map $r \mapsto rx$. In the same way the values of a group homomorphism correspond to the cosets of its kernel.
   - *Helped by* [Is every transitive action an action on cosets?](groups.md#coset-actions): If a group carries a point $x$ to every other point, the points correspond to the cosets of the stabiliser of $x$, the subgroup that leaves $x$ in place. So the multiples $rx$ correspond to the cosets of the annihilator of $x$.
   - *Leads to* [Is every transitive action an action on cosets?](groups.md#coset-actions): Let the integer $k$ move each element $a$ of an abelian group to $a + kx$. The orbit of $0$ consists of the multiples of $x$, and the stabiliser of $0$ is the annihilator of $x$. So here both theorems speak of the same cosets.
   - *Leads to* [What else becomes zero?](#kill): The quotient of a ring by an ideal as a way to impose an equation.
   - *Leads to* [When does one vector carry the whole operator?](linear.md#annihilate): There one vector generates the whole space under an operator. By [[lin.cyclic.quotient]] the space is then a quotient of the polynomials.
   - *For the writer:* Two ideas are met here for the first time in this tree, and should be named. A quotient divides out exactly what a map cannot see. The linear maps out of $R$ are the elements of the module, which is a first universal property, and the element $1$ is what makes it work. ring.quotient.ring is shown as a statement only, because its proof is on the page kill/what-else-becomes-zero. The proof of mod.first.quotient-ring uses that a ring map which kills $I$ descends to $R/I$ (ring.forced.descent). Say this in one line. Cosets $m+N$ need a sentence of their own for a reader who has not met quotient groups. The picture is the clock with twelve hours and the triangle of the multiples of $8$. In the false claim show the two columns of a matrix in two colours.
3. **When does a module have a basis?** **Exists:** `dev.mod.free.basis.exactly-one-way`. 6 atoms.
   - *Answer:* When its elements have names, each as one finite combination of basis elements with one list of coefficients. Then a linear map may be prescribed freely on the basis, and matrices describe maps. Every module is a free module modulo relations. A module without a basis is therefore known by generators and relations, and a map may be prescribed on generators as long as the relations hold. If all modules over a commutative ring with $1\ne0$ have a basis, then the ring is a field.
   - *Opening:* The integers have the basis $1$. The set $\{2\}$ is independent, and nothing can be added to it, but it generates only the even numbers. The set $\{2,3\}$ generates everything, and nothing can be left out, but $3\cdot2-2\cdot3=0$. Neither is a basis, and in a vector space neither could happen.
   - *Afterwards the reader can* decide whether a family in a module is independent, generates, or is a basis
   - *Afterwards the reader can* define linear maps by the images of a basis, and by the images of generators after a test on the relations
   - *Afterwards the reader can* give a module by generators and relations, and recognise it
   - *Afterwards the reader can* find in an argument about vectors the step that divides by a scalar, and an example where the conclusion fails without it
   - *Needs* [What can one element generate?](#ring-actions): Generated submodules, quotients, and the way a linear map factors through its kernel.
   - *Helped by* [When does a family give every vector exactly one name?](linear.md#basis): Over a field one can divide a relation by a coefficient that is not $0$, so a dependent family has a member that can be spared. Over the integers this fails: $2$ and $3$ are dependent, but neither is a multiple of the other.
   - *Helped by* [What does a product know of its factors?](categories.md#uniqueness): Products are made for maps into them, and direct sums for maps out of them.
   - *Leads to* [Which matrices are equivalent over the integers?](#pid-modules): Over the integers the relations of a finitely generated module form a matrix, and simplifying the matrix finds the module.
   - *Leads to* [What may one choose freely?](groups.md#free): The letters of a free group can be sent to any elements of any group by exactly one homomorphism, as a basis can be sent anywhere by one linear map. If all products are made to commute, the letters become a basis over $\mathbb{Z}$.
   - *Leads to* [Which projective modules are not free?](#k0): Direct summands of free modules that have no basis.
   - *For the writer:* A free module has a universal property too, like the product and the direct sum. Say that a basis is a choice, and that a presentation is what remains when no choice is good enough. The problem x.mod.first.free-ideal closes the page. Submodules of free modules over $\mathbb Z$ and similar rings are mentioned in one witness only as an outlook. The proof that every vector space has a basis is quoted from lin.coords.between, which uses Zorn's lemma. The proof of mod.free.matrix may be left to the reader, with a word on the transposed order of factors if the ring does not commute. The picture is the plane lattice with the sublattice of an independent set that is no basis.
4. **How many elements does a basis have?** **Exists:** `dev.mod.free.rank.how-many`. 4 atoms.
   - *Answer:* Over a commutative ring in which $0\ne1$ always the same number, if there is a finite basis. One proof passes to a field, where dimension is known. The other stays in the ring and uses that a surjective linear map of $R^n$ to itself is injective. For rings that do not commute the statement can fail. The linear maps of a space with a basis $e_0,e_1,e_2,\dots$ form a ring that has, as a module over itself, a basis with $n$ elements for every $n\ge1$.
   - *Opening:* A hotel with the rooms $0,1,2,\dots$ can take in the guests of two full hotels of the same kind. The first group moves to the even rooms, the second to the odd ones. Turn this into linear maps, and one gets a ring $R$ for which $R$ and $R^2$ are isomorphic modules.
   - *Afterwards the reader can* prove in two ways that the rank is well defined
   - *Afterwards the reader can* name the two places where commutativity is used
   - *Afterwards the reader can* pass from a ring to a field by a maximal ideal and say what is kept
   - *Afterwards the reader can* build a ring with $R\cong R^2$ and check a basis of two elements
   - *Needs* [When does a module have a basis?](#ring-actions): Bases, and matrices as maps.
   - *Needs* [What can one element generate?](#ring-actions): A module that an ideal kills is a module over the quotient.
   - *Needs* [How is one basis exchanged for another?](linear.md#dimension): In a vector space with a basis of $n$ elements, fewer than $n$ elements never generate everything, by exchanging one vector at a time. A homomorphism from a commutative ring to a field carries this over to modules with a basis.
   - *Helped by* [Which primes touch a given set of primes?](#spectrum): Prime and maximal ideals of a commutative ring.
   - *Leads to* [What does one isometry generate?](analysis.md#operator-algebras): In the ring of the hotel $ps = 1$, but $sp \ne 1$. An isometry $S$ of a Hilbert space satisfies $S^*S = 1$, and if it does not reach everything, then $SS^* \ne 1$. An example moves every guest to the next room.
   - *Leads to* [Why do matrices have the modules of their entries?](algebra.md#morita): Modules over $R$ can be translated into modules over the $n \times n$ matrices with entries in $R$, and nothing is lost. But bases are not kept: $R^n$, with a basis of $n$ elements, becomes the matrix ring itself, with a basis of one element.
   - *Leads to* [What measures the failure to be free?](#k0): Counting modules when there is no basis to count.
   - *For the writer:* The field $R/P$ shows one aspect of the ring at a time. Passing to such fields returns as the passage from local to global, and the page can say so. The two theorems on maximal ideals and the theorem on surjective maps are shown as statements, with links to their proofs. The first proof uses Zorn's lemma for a general ring, and the second does not. Say what the lemma does, namely choose a largest member of a family of ideals. The picture is a row of basis vectors, coloured by even and odd, folded onto itself twice.

<a id="polynomial-choices"></a>

### What is a polynomial?

A polynomial is an expression in an element of which nothing is known except that it commutes with the coefficients. So one may put any such element of any ring that receives the coefficients in its place, and every identity between polynomials then becomes an identity there. A polynomial is more than the function it defines. On a finite field all functions come from polynomials, and infinitely many polynomials give each of them. If one replaces the powers of $X$ by other things that can be multiplied, the same construction gives polynomials in several variables, Laurent polynomials and group rings.

*What belongs here.* A reading belongs if it asks what polynomials are, what can be put into them, or what remains when the exponents are changed. How polynomials factor belongs with factorisation, and how one makes a ring in which a polynomial has a root belongs with imposed equations.

1. **What can be put in place of X?** **Exists:** `dev.ring.free.universal.what-goes-for-x`. 2 atoms.
   - *Answer:* Any element that commutes with the coefficients, in any ring that receives them. This is all there is to say about $X$, and it describes the ring of polynomials up to one isomorphism. That such a ring exists is seen by letting $X$ be the shift of a sequence by one place.
   - *Opening:* Divide $X^{10}$ by $X^2-X-1$. The remainder is $55X+34$, two neighbours in the sequence of Fibonacci. This one division computes the tenth power of the golden ratio, of the matrix $\begin{pmatrix}1&1\\1&0\end{pmatrix}$ and of $4$ modulo $11$.
   - *Afterwards the reader can* define a ring homomorphism out of a polynomial ring and prove that there is no other with the given values
   - *Afterwards the reader can* carry an identity between polynomials to numbers, matrices, residues and operators
   - *Afterwards the reader can* say which property makes substitution fail for matrices with matrix coefficients
   - *Afterwards the reader can* prove from a universal property alone that two rings are isomorphic
   - *Needs* [What does it mean that a ring acts?](#ring-actions): Rings, their homomorphisms, and the ring of additive maps of a group.
   - *Helped by* [When does a module have a basis?](#ring-actions): The images of a basis are free to choose, and so is the image of $X$ among the elements that commute with the coefficients.
   - *Leads to* [How does one adjoin a root?](#kill): Impose the equation $X^2=X+1$ on the polynomials, and the powers of $X$ are computed as here.
   - *Leads to* [Why does an operator satisfy its own polynomial?](linear.md#annihilate): A linear map of a vector space to itself is put in place of $X$. This makes the vector space a module over the polynomials.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): Over a field the substitutions for $X$ that can be undone are $X \mapsto aX + b$ with $a \ne 0$. They form a group isomorphic to that of the bijective affine maps $x \mapsto ax + b$ of the line.
   - *Leads to* [What is an end of a category?](categories.md#uniqueness): The same argument, there and back and then uniqueness, for all universal properties at once.
   - *For the writer:* Name the universal property, and say that it was met before for free modules. The written page kill/polynomial-ring treats the commutative case for its own purpose, so here the weight lies on the existence of the ring and on the commuting. Definition ring.poly.degree also introduces the degree of $0$, which is needed only on the next page. The opening divides with remainder by a monic polynomial, as at school. The picture is a row of boxes that a shift moves one place to the right. The problem x.ring.free.substitutions closes the page. It uses that degrees add over a field (ring.poly.product-degree), which is shown on the next page, so give it in one line.
2. **Do its values determine a polynomial?** **Exists:** `dev.ring.free.values.do-values-decide`. 5 atoms.
   - *Answer:* Over a field with infinitely many elements they do, since a nonzero polynomial has at most as many roots as its degree. Over a finite field with $q$ elements the values determine a polynomial only up to multiples of $X^q-X$, and every function is given by a polynomial. No other commutative ring with $1\ne0$ has this last property.
   - *Opening:* On the numbers $0,1,2$ modulo $3$ there are $27$ functions. Each of them, however arbitrary, has a formula $aX^2+bX+c$. Modulo $4$ even the function that is $1$ at $0$ and $0$ elsewhere has no polynomial formula.
   - *Afterwards the reader can* find the polynomial with given values, and all others with the same values
   - *Afterwards the reader can* prove that a finite field is the only commutative ring with $1\ne0$ on which every function is a polynomial function
   - *Afterwards the reader can* find polynomials that vanish on a given finite ring
   - *Afterwards the reader can* tell integer values from integer coefficients
   - *Needs* [What can be put in place of X?](#polynomial-choices): Substitution as a ring homomorphism.
   - *Needs* [What can one element generate?](#ring-actions): The quotient of a ring by an ideal.
   - *Helped by* [Why are the units modulo a prime cyclic?](groups.md#cyclic): There the number of roots decides the structure of the units modulo a prime.
   - *Leads to* [How does one check a factorisation in many variables without multiplying out?](#polynomials): Several variables, and points that suffice.
   - *Leads to* [What do points say about polynomials?](#nullstellensatz): The same question for all ideals, over a field in which every nonconstant polynomial has a root.
   - *Leads to* [Why is a finite division ring commutative?](fields.md#finite-fields): That a polynomial has at most as many roots as its degree needs a commutative product. In the quaternions $X^2 + 1$ has infinitely many roots. But a finite ring with $1 \ne 0$ in which every element except $0$ has an inverse is always commutative.
   - *For the writer:* The proof that a nonzero element divides $1$ is one line, and the reader should find it: write $p(a)=p(0)+a\cdot(\ldots)$. The product of all $X-a$ over a finite field is the picture, for $q=5$ as five points on a circle and the value $0$ at each. Do not draw a real curve, since the real product of $X-0,\dots,X-4$ agrees with $X^5-X$ only modulo $5$. In ring.interpolation.lagrange the points are called nodes, and uniqueness is part (c) of ring.free.roots. Quote division with remainder (ring.poly.division) and the order of an element in a finite group. The problem x.ring.free.integer-values closes the page. Its polynomials $\binom Xk$ count subsets, so it leads to combinatorics.
3. **What can take the place of the exponents?** **Exists:** `dev.ring.free.monoid.instead-of-exponents`. 2 atoms.
   - *Answer:* Any monoid, a set with an associative product and a neutral element. Its elements become the monomials, and a map out of the ring is a map of the coefficients together with a map of the monoid, and the values of the one have to commute with those of the other. If the coefficients form a field and the exponents can be ordered so that multiplication respects the order, the highest terms cannot cancel and there are no zero divisors. In a group ring every element $g\ne1$ of finite order gives zero divisors.
   - *Opening:* Among the additive maps of the plane take the identity $1$ and the reflection $g$ in a line through the origin. Multiply $1-g$ by $1+g$. As $g^2=1$, the product is $0$, though neither factor is. With $X$ in place of $g$ this cannot happen.
   - *Afterwards the reader can* compute in the ring of a monoid and define maps out of it
   - *Afterwards the reader can* recognise polynomials in several variables, Laurent polynomials and group rings as one construction
   - *Afterwards the reader can* prove by highest terms that a ring has no zero divisors, and say which orders are allowed
   - *Afterwards the reader can* translate a linear action of a group into a ring homomorphism from its group ring
   - *Needs* [What can be put in place of X?](#polynomial-choices): The universal property for the powers of one element.
   - *Helped by* [How little must one assume to have a group?](groups.md#group-laws): The exponents need only form a monoid, with an associative product and a neutral element. If each element also has an inverse, the monoid is a group. For a finite monoid it is enough that one can cancel on the left.
   - *Leads to* [When does a group algebra fall apart?](#semisimple): The ring of a finite group over a field, and when it is a product of matrix rings.
   - *Leads to* [What may one choose freely?](groups.md#free): The letters in the ring of words with integer coefficients may be sent to any elements of any ring, by exactly one homomorphism. In a free group the words also contain inverses, and the letters may be sent to any elements of any group.
   - *Leads to* [What does it mean to be free on something?](categories.md#free-forget): Sets of letters, monoids and rings. The words in some letters are the free monoid, as [[cat.adjunction.eg-words]] explains, and the ring of a monoid is free in the same sense.
   - *For the writer:* The picture is the exponents of a polynomial in two variables as points of the quarter plane, with the highest one marked in the order of a dictionary. Multiplying two polynomials adds the points of one to those of the other. Terms may cancel, but the highest one survives. Show the example of the five monoids before the theorem on highest terms. Whether the group ring over a field of a group without elements of finite order can have zero divisors is an old question of Kaplansky. Look up its present state before it is mentioned.

<a id="ideal-points"></a>

### Which ideals behave like points?

The prime ideals. An element of a commutative ring has a value at a prime ideal $P$, its class in the smallest field that contains $R/P$, the field of fractions, and $P$ consists of the elements with the value $0$. For functions on a finite set with values in a field, and for continuous real functions on a closed bounded interval, the maximal ideals are exactly the points of the space. Making elements invertible removes the points at which they are zero, and if everything outside $P$ is made invertible, one sees the ring near $P$.

*What belongs here.* A reading belongs if it treats elements of a commutative ring as functions and prime ideals as places. The topology on the prime ideals, and the points of a system of equations, come later in this tree. Ideals as equations belong with imposed equations, and prime elements with factorisation.

1. **What is the value of a ring element at a point?** **Exists:** `dev.ring.points.first.what-is-a-value`. 7 atoms.
   - *Answer:* Its image in a field, which may be a different field at each point. The elements that a homomorphism from a commutative ring to a field sends to zero form a prime ideal, and every prime ideal arises in this way. If the map is surjective, the ideal is maximal. Different maps with the same kernel give the same information, as the evaluations of real polynomials at a complex number and at its conjugate show.
   - *Opening:* Let the number $60$ be a function whose value at the prime $p$ is $60$ modulo $p$. It is zero at $2$, $3$ and $5$ and nowhere else. Two integers whose values agree at infinitely many primes are equal, just as two polynomials over a field are equal if they agree at infinitely many elements.
   - *Afterwards the reader can* decide whether an ideal is prime or maximal by looking at the quotient, and by finding a map to a field
   - *Afterwards the reader can* compute the kernel of an evaluation and recognise when two evaluations have the same kernel
   - *Afterwards the reader can* explain why prime ideals, and not only maximal ones, are taken as points
   - *Needs* [What can one element generate?](#ring-actions): Ideals, quotient rings and kernels.
   - *Needs* [What can be put in place of X?](#polynomial-choices): Evaluation as a homomorphism.
   - *Helped by* [Do its values determine a polynomial?](#polynomial-choices): Values of polynomials, and linear factors.
   - *Leads to* [What can one still do when only remainders are kept?](numbers.md#division): The value of an integer at a prime is its remainder. There one calculates with the remainders alone and solves equations in them.
   - *Leads to* [Why are maximal ideals points?](#nullstellensatz): For polynomials over the complex numbers the maximal ideals are the points of the space, by a theorem.
   - *Leads to* [What is a prime, and what is only irreducible?](#unique-factorisation): The prime elements are the generators of those nonzero prime ideals that have a single generator.
   - *Leads to* [Which primes stay prime?](#gaussian): The ring of all $a+bi$ with integers $a$ and $b$, and its maps to fields in which a given prime number is $0$.
   - *For the writer:* The fraction field is met here as the field to which a domain belongs, and it is constructed two readings later in greater generality, so show its two statements and their use only, and say that $\frac ab=\frac cd$ means $ad=bc$. Say in one line that every ideal of $\mathbb Z$ consists of the multiples of one number, so that the picture shows all prime ideals. The picture is the line of primes with the graph of $60$ above it, zero over $2$, $3$ and $5$, with one more point for the ideal $\{0\}$ whose field is $\mathbb Q$. The problem x.ring.points.real-polynomials closes the page. Its picture is the complex plane folded along the real axis.
2. **Can a space be found again in its ring of functions?** **Exists:** `dev.ring.points.functions.a-space-from-its-ring`. 4 atoms.
   - *Answer:* In two cases its points are exactly the maximal ideals, for all functions from a finite set to a field, and for the continuous real functions on a closed bounded interval. In the first case an ideal is the set of functions that vanish on some set of points. In the second an ideal without a common zero contains a sum of squares that is positive everywhere, and compactness makes the sum finite. For all functions from an infinite set to a field there are maximal ideals that are not points.
   - *Opening:* Someone has the ring of continuous real functions on a closed bounded interval, only its elements, sums and products, and not the interval. Can they find the points again? They can, and an algebraic word, maximal, is all they need.
   - *Afterwards the reader can* find all ideals of the ring of functions from a finite set to a field
   - *Afterwards the reader can* use compactness to pass from no common zero to an equation $\sum g_if_i=1$
   - *Afterwards the reader can* find an ideal without a common zero when finiteness or compactness is missing
   - *Needs* [What is the value of a ring element at a point?](#ideal-points): Maximal ideals as kernels of maps onto fields.
   - *Needs* [When are there enough opens to tell points apart?](topology.md#opens): Compact sets. From a cover by open sets finitely many suffice.
   - *Helped by* [What inside a ring shows that it is a product?](#split-ring): The functions that are $1$ at one point and $0$ elsewhere.
   - *Leads to* [When does an algebra come from functions?](analysis.md#operator-algebras): Gelfand's theorem begins with a commutative complex algebra with $1$, complete in a norm, and a conjugation with $\lVert a^*a\rVert=\lVert a\rVert^2$. It is the ring of all continuous complex functions on a compact space, whose points are found as its maximal ideals.
   - *Leads to* [How does an ultraproduct prove it again?](logic.md#compactness): In the ring of all sequences in a field, the maximal ideals that belong to no point correspond to the ultrafilters which are not given by one element.
   - *Leads to* [Which primes touch a given set of primes?](#spectrum): The same idea for every commutative ring.
   - *For the writer:* Name the duality between spaces and rings of functions. Compactness is the statement of ana.line.heine-borel, that finitely many of the open sets that cover the interval suffice. A continuous map between spaces gives a ring homomorphism in the other direction, and this can be said in one sentence. Compactness is the passage from local to global, so say what is local here, one function for each point, and what is global, one equation. The existence of a maximal ideal above a given ideal is quoted (ring.maximal.above, by Zorn's lemma). The picture is three graphs over an interval without a common zero and the positive sum of their squares.
3. **What may stand in a denominator?** **Exists:** `dev.ring.points.fractions.in-a-denominator`. 6 atoms.
   - *Answer:* Any set of elements that contains $1$ and all products of its members. The ring of fractions is the most general commutative ring over the given one in which these elements become invertible, and whatever they kill becomes zero. If $0$ is among them, everything becomes zero. With one denominator $s$ and its powers, the same ring arises from the polynomials by the equation $sX=1$.
   - *Opening:* What is one half modulo $6$? If $2$ has an inverse, then $3=\frac12\cdot2\cdot3=0$. So the question has an answer, but in the numbers modulo $3$. There one half is $2$.
   - *Afterwards the reader can* define a homomorphism out of a ring of fractions
   - *Afterwards the reader can* recognise a ring of fractions by three conditions
   - *Afterwards the reader can* explain the additional factor in the definition of equal fractions by an example
   - *Afterwards the reader can* describe all rings between the integers and the rational numbers
   - *Needs* [What can be put in place of X?](#polynomial-choices): A universal property for polynomials, used for the equation $sX=1$.
   - *Needs* [What can one element generate?](#ring-actions): Quotient rings.
   - *Helped by* [Which maps leave a quotient, and which ideals does it have?](#kill): Another ring described by the maps out of it.
   - *Helped by* [What is the value of a ring element at a point?](#ideal-points): Domains and their fields of fractions.
   - *Leads to* [When is there a common multiple for every two denominators?](#ore): Fractions in rings that do not commute, where even the sum of two fractions needs a condition.
   - *Leads to* [When does a functor have an adjoint?](categories.md#free-forget): Every homomorphism from $R$ to a commutative ring in which the elements of $S$ get inverses passes through $S^{-1}R$ in exactly one way. A functor has a left adjoint exactly if every object has such an arrow, through which all others pass in one way.
   - *Leads to* [How does one adjoin a root?](#kill): The equation $sX=1$ is one of many that one can impose.
   - *For the writer:* Name the universal property, known from free modules and polynomials. The older statements call the set of denominators $M$ and the new ones $S$, so use $S$ throughout. The picture is $\mathbb Z/6$ as functions on two points, one of which disappears when $2$ becomes invertible. The problem x.ring.points.between closes the page. The construction of the rational numbers from the integers is the case that everybody knows, and the page can begin its text with it.
4. **What is left if one looks only near a prime ideal?** **Exists:** `dev.ring.points.near.around-a-prime`. 3 atoms.
   - *Answer:* A ring with one maximal ideal, whose prime ideals are the prime ideals inside the chosen one. Its quotient by the maximal ideal is the field in which the elements take their values. An element is zero if it is zero near every maximal ideal $P$, that is, if some element outside $P$ kills it. But a statement with an "or", such as "$a=0$ or $b=0$ whenever $ab=0$", may hold near every point and fail for the ring, since the choice may change from point to point.
   - *Opening:* Which fractions have a value modulo $5$? All those whose denominator in lowest terms is not divisible by $5$. The value of $\frac12$ is $3$, since $2\cdot3=6$. They form a ring in which $5$ is the only prime number that is left, and $2$, $3$ and $7$ have become invertible.
   - *Afterwards the reader can* find the prime ideals of a ring of fractions
   - *Afterwards the reader can* show that a given ring of fractions has one maximal ideal, and compute its residue field
   - *Afterwards the reader can* prove that an element is zero by looking at each maximal ideal
   - *Afterwards the reader can* decide whether a property can be checked locally, or find a counterexample
   - *Needs* [What may stand in a denominator?](#ideal-points): Rings of fractions and maps out of them.
   - *Needs* [What is the value of a ring element at a point?](#ideal-points): Prime ideals and the fields that belong to them.
   - *Helped by* [Can a space be found again in its ring of functions?](#ideal-points): Functions that do not vanish at a point.
   - *Leads to* [What may be checked near each point?](#local): The method carried to modules and exact sequences.
   - *Leads to* [Which rings have this property?](#dedekind): Rings in which each prime ideal other than $\{0\}$ looks like the prime $5$ among the integers.
   - *For the writer:* Name the passage from local to global, now for all prime ideals at once. In ring.comm.local-zero read the case $M=R$ of part (a) first. Step 1 of the proof is all it needs, and the other steps can be left to a fold. The picture is a magnifying glass over one point of the line of primes. The other primes leave the field of view, and the point of the ideal $\{0\}$ stays, because it is contained in $(5)$.

## Making, splitting, factoring

The trunk: rings one can compute in.

<a id="first-rings"></a>

### What may go wrong when one adds and multiplies?

Multiplying by an element $a$ is an additive map of the ring to itself. That $a$ can be cancelled says that this map is injective, and that one can divide by $a$ says that it is onto. Nothing in the laws of a ring gives either. In a finite ring the two come to the same thing, and even a few zero divisors keep the ring small. In an infinite ring they can come apart: $2$ can be cancelled among the integers, and one cannot divide by it. An element can even have an inverse on one side only, and over a field this happens in essentially one way. The element $1$ is watched in the same manner: how often it must be added to itself to give $0$ says much about the whole addition, and a part of the ring may have a one of its own.

*What belongs here.* A reading belongs if it asks what a single element of a ring does when one multiplies or adds with it: whether it can be cancelled, undone, or used up. That a ring falls into pieces belongs with products, primes and factors belong with factorisation, and what all ideals together say belongs with spectra and radicals.

1. **How many numbers have the square one?** **Exists:** `dev.ring.cancel.square-roots.more-than-two`. 5 atoms.
   - *Answer:* In an integral domain only $1$ and $-1$, because there everything except $0$ can be cancelled. In other rings there may be four or infinitely many. The step that fails is always the same, a product that is zero although neither factor is. If $2$ can be inverted, each solution $x$ gives the element $e=\frac12(1+x)$ with $e^2=e$, and each such $e$ comes from one solution.
   - *Opening:* On a clock with eight hours $1$, $3$, $5$ and $7$ all have the square $1$, since $9$, $25$ and $49$ leave the remainder $1$. Among the $2\times2$ matrices there is one for every real $t$, with the rows $(t,\,1-t^2)$ and $(1,\,-t)$. At school there were two.
   - *Afterwards the reader can* find all square roots of one modulo a small number, and say when a list of two is complete
   - *Afterwards the reader can* decide for an element of $\mathbb Z/n$, of a product or of a ring of functions whether it can be cancelled, inverted, both or neither
   - *Afterwards the reader can* name the step in the solution of an equation that needs a domain
   - *Afterwards the reader can* turn a square root of one into an idempotent and back, and say what the inverse of two is needed for
   - *Needs* [What does it mean that a ring acts?](#ring-actions): What a ring is, that it need not commute, and that each element acts on the ring by multiplication.
   - *Helped by* [Do its values determine a polynomial?](#polynomial-choices): A polynomial over a field, other than $0$, has at most as many roots as its degree. Here one sees which law of a field this uses.
   - *Helped by* [When can a map be undone?](logic.md#maps): Injective and surjective maps, and which of them can be undone.
   - *Leads to* [What does a map to two colours detect?](topology.md#connected): The equation $f^2=1$, asked for the continuous real functions on a space with at least one point, has exactly two solutions if and only if the space is connected. This is a theorem, proved in the problem on pieces of a space.
   - *Leads to* [What inside a ring shows that it is a product?](#split-ring): An element with $e^2=e$ that commutes with everything cuts the ring into two factors, by [[ring.split.product]]. So in a commutative ring in which $2$ has an inverse, square roots of one are ways to cut the ring in two.
   - *Leads to* [What does a finite ring know by counting?](#first-rings): Among the continuous functions some can be cancelled and not inverted. Can this happen among finitely many elements?
   - *For the writer:* Zero is not called a zero divisor in this inquiry. Say it once, here. The wrong turn is the school solution $(x-1)(x+1)=0$, "so one factor is zero". Let the reader write it, test it with $x=3$ modulo $8$, where $2\cdot4=0$, and find the word "so". Then say cancelling with maps: $x\mapsto ax$ is injective exactly if $a$ kills only $0$. The table to build has the columns "can be cancelled" and "can be inverted": $2$ in $\mathbb Z$ (yes, no), $3$ modulo $8$ (yes, yes), $2$ modulo $8$ (no, no). In a commutative ring the fourth line, inverted and not cancelled, stays empty. It returns on the page about one-sided inverses. The proof that teaches most is the one for continuous functions: a single zero only prevents inverting, an interval of zeros also prevents cancelling. The picture shows two bumps over disjoint intervals, whose product is zero, beside the function $x-m$ that crosses zero once. For the hard direction one needs only that a continuous function which is not zero at a point is not zero nearby. The problem x.ring.cancel.connected closes the page, for readers who know what an open set is. Matrices satisfy the same factorisation $(x-1)(x+1)=0$, so say what lets them have more solutions: again two factors that are not zero. The formula $e=\frac12(1+x)$ comes last, for functions first, where $e$ is $1$ where $x$ is $1$ and $0$ where $x$ is $-1$.
2. **Can a part of a ring have a one of its own?** *(tangent)* **Exists:** `dev.ring.cancel.corner.six-is-one`. 4 atoms.
   - *Answer:* Yes. The elements that can serve as a one for some part are exactly those with $e^2=e$, and the largest part that $e$ serves is $eRe$. In a domain only $0$ and $1$ are left. A part may also have no one at all, and one can be added from outside.
   - *Opening:* Multiply an even number by $6$ and look at the last digit: $6\cdot2=12$, $6\cdot4=24$, $6\cdot8=48$. The last digit does not change. So among the even remainders modulo ten $6$ does what $1$ does among all numbers. Among the even remainders modulo eight no number does this.
   - *Afterwards the reader can* test whether a subset is a subring, with the same one or with another
   - *Afterwards the reader can* find the one of the multiples of $d$ modulo $n$, or show that there is none
   - *Afterwards the reader can* recognise $eRe$ among matrices and among functions
   - *Afterwards the reader can* add a one to a system that has none
   - *Needs* [How many numbers have the square one?](#first-rings): Elements with $e^2=e$, and why none but $1$ can be cancelled.
   - *Helped by* [What can one still do when only remainders are kept?](numbers.md#division): There is a $k$ with $dk\equiv1$ modulo $c$ exactly if $d$ and $c$ have no common divisor greater than $1$. This is proved there, and it decides whether the multiples of $d$ on the clock with $dc$ hours have a one of their own.
   - *Leads to* [What inside a ring shows that it is a product?](#split-ring): If $e$ commutes with everything, then $eRe=Re$ is not only a part but a factor of the ring, by [[ring.split.product]].
   - *Leads to* [Where do the points go that run away?](topology.md#compact): The convergent sequences are those with limit $0$ and all multiples of $1,1,1,\dots$ added to them. They are the continuous functions on the natural numbers with one point added, to which $n$ converges. There one learns which spaces become compact by adding one point.
   - *Leads to* [When does a group algebra fall apart?](#semisimple): In the ring of a finite group over a field whose characteristic does not divide the order of the group, idempotents cut out the pieces. Over the complex numbers they are found with characters.
   - *For the writer:* It starts from the first page, from the elements with $e^2=e$, and the spine does not need it. But who has read it will recognise $1-ba$ on the page about one-sided inverses. The wrong turn is "$e\cdot e=e=e\cdot1$, cancel $e$, so $e=1$". The reader has learnt on the first page to stop at the word cancel: $6\cdot5=0$ modulo ten. The proof that teaches most shows that the sequences with limit zero have no one: test the candidate on the sequence that is $1$ at one place and $0$ elsewhere, for every place, and it is forced to be $1,1,1,\dots$. The picture is a ladder of the sequences $1$, then $1,1$, then $1,1,1$, continued by zeros. Each is a one for more sequences, and none is a one for all. Matrices with equal columns (ring.equal-columns.right-identities) make a good problem: a system with infinitely many ones on the right and none on the left. The problem x.ring.cancel.adjoin-one closes the page.
3. **What does a finite ring know by counting?** **Exists:** `dev.ring.cancel.few-divisors.nine-at-most`. 5 atoms.
   - *Answer:* That whatever can be cancelled can be inverted, on both sides, even if the ring does not commute. So each element other than $0$ is a unit or a zero divisor. Zero divisors, in turn, cannot be few in a large ring: if there are exactly $n\ge1$ of them on one side, the ring is finite and has at most $(n+1)^2$ elements.
   - *Opening:* Someone tells you only this about a ring: exactly two of its elements are zero divisors, where $0$ itself is not counted. Then it has at most nine elements. Nobody said that the ring was finite.
   - *Afterwards the reader can* prove that an element of a finite ring which can be cancelled on one side is a unit
   - *Afterwards the reader can* bound the size of a ring by its zero divisors, and find rings that reach the bound, such as $\mathbb Z/9$
   - *Afterwards the reader can* list the units and the zero divisors of $\mathbb Z/n$ and say when it is a field
   - *Afterwards the reader can* say what finiteness is used for, and what replaces it for matrices over a field
   - *Needs* [How many numbers have the square one?](#first-rings): Zero divisors, units, and the map $x\mapsto ax$ that is injective when $a$ can be cancelled.
   - *Helped by* [Which subgroups are kernels?](groups.md#homs): The map $y\mapsto ya$ respects sums. So each of its nonempty fibres is a copy of its kernel, the set of all $y$ with $ya=0$, and has the same size. There this is shown for every homomorphism of groups.
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): The elements $k$ of a ring with $ka=0$ form a subgroup for the addition, and all $y$ with one and the same product $ya$ form a coset of it. All cosets have the same size, and so every value $ya$ is taken equally often.
   - *Leads to* [What does equal dimension buy?](linear.md#dimension): For a linear map from a space of finite dimension to itself, injective and surjective are again the same, now by counting a basis. So in a ring that is a space of finite dimension over a field and whose multiplication is linear in each factor, each element other than $0$ is a unit or a zero divisor on both sides. The proof is the same, with [[lin.dimension.injective-iff-surjective]] in place of the count.
   - *Leads to* [Why is a finite division ring commutative?](fields.md#finite-fields): Counting knows more than this page shows. If every element other than $0$ of a finite ring with $1\ne0$ has an inverse, then the ring commutes, by [[ring.witt.wedderburn]].
   - *Leads to* [What if $ab=1$, but $ba$ is not $1$?](#first-rings): Without finiteness $ab=1$ need not give $ba=1$.
   - *For the writer:* Begin with the bound, which needs only that $R$ is a ring, and pass to finite rings after it. The integers show that at least one zero divisor is needed. The wrong turn is to look for a counterexample to the bound: take a large ring and add one small accident, as in $\mathbb Z\times\mathbb Z/2$, where $(0,1)(2,0)=(0,0)$. It fails at once, because $(0,1)$ also kills $(4,0)$, $(6,0)$ and so on. Let the reader discover that this failure is the proof: from $ab=0$ follows $(ya)b=0$ for every $y$. Then count. The elements $y$ with $ya=0$ are few, and the products $ya$ are few, and the ring is as large as the product of the two numbers. The proof uses left zero divisors only, and the order of the factors matters, so do not write it for commutative rings and add "similarly". The picture is $\mathbb Z/9$ in three columns over $0$, $3$ and $6$, for the map $x\mapsto3x$: kernel and image are the same three numbers, and the bound is reached. The proof that $\mathbb Z/n$ is a field exactly for primes uses that $\gcd(a,n)=1$ gives $ax+ny=1$. The problem x.ring.cancel.four-elements belongs to the next page.
4. **What if $ab=1$, but $ba$ is not $1$?** **Exists:** `dev.ring.cancel.one-shift.the-lost-constant`. 4 atoms.
   - *Answer:* Then $a$ has infinitely many right inverses, and $e=1-ba$ measures what is lost: the right inverses are the elements $b+ex$. Over a field all such pairs look alike: $a$ and $b$ generate a ring in which one calculates as with the two shifts of a sequence, whatever they were. So it cannot happen among square matrices over a field. In a finite ring it cannot happen either, since there is no room for infinitely many right inverses.
   - *Opening:* Take $3x^2+5$. Integrate from $0$, and then differentiate: nothing has happened. Differentiate first and then integrate from $0$, and the $5$ is gone. Differentiation $D$ and integration from $0$, call it $J$, are elements of the ring of linear maps on the polynomials. There $DJ=1$, and $JD\ne1$. The constant of integration is hidden in the ring element $1-JD$.
   - *Afterwards the reader can* calculate with words in $a$ and $b$ when $ab=1$
   - *Afterwards the reader can* describe all right inverses of an element from one of them, and see that there are infinitely many if there are two
   - *Afterwards the reader can* prove that $ab=1$ gives $ba=1$ in finite rings and for square matrices over a field
   - *Afterwards the reader can* read a coefficient off a combination of the $b^ia^j$ by multiplying with $ea^i$ on the left and $b^je$ on the right, beginning with the least $j$
   - *Needs* [How many numbers have the square one?](#first-rings): Cancelling and zero divisors, now with a left and a right side.
   - *Needs* [What does it mean that a ring acts?](#ring-actions): The linear maps of a space form a ring, and in a product the right factor acts first.
   - *Needs* [When does a family give every vector exactly one name?](linear.md#basis): If $ab=1$ and $ba\ne1$ in an algebra over a field, the products $b^ia^j$ with $i,j\ge0$ are linearly independent. So each sum of multiples of them has only one list of coefficients, and these can be read off.
   - *Needs* [How is one basis exchanged for another?](linear.md#dimension): In a space of finite dimension only finitely many vectors can be independent.
   - *Helped by* [What does a finite ring know by counting?](#first-rings): There the two sides cannot come apart, and one sees what finiteness did.
   - *Helped by* [When can a map be undone?](logic.md#maps): For maps of sets, having a one-sided inverse means to be injective or to be onto, apart from one case with an empty set.
   - *Helped by* [What may a linear map do on a basis?](linear.md#basis): If $ab=1$ and $ba\ne1$ in an algebra over a field, the products $b^ia^j$ are a basis of the algebra that $a$ and $b$ generate. So for another such pair $a',b'$ there is exactly one linear map with $b^ia^j\mapsto b'^ia'^j$.
   - *Helped by* [Why are area and slope inverse to each other?](analysis.md#riemann-integral): Why integrating and then differentiating gives the function back.
   - *Leads to* [What does one isometry generate?](analysis.md#operator-algebras): Let $b$ be a linear map of a complex Hilbert space that keeps all lengths and is not onto, and $a$ its adjoint. Then $ab=1$ and $ba\ne1$. By [[ana.cstar.coburn]] the algebras that such pairs generate, closed under limits, are all isomorphic.
   - *Leads to* [When can one map be computed from another?](linear.md#rank): A linear map that is onto has a right inverse, and one that is injective has a left inverse. In finite dimension the two kinds of map differ in the shape of their matrices, and for square matrices they are the same.
   - *Leads to* [What does finite generation give?](#noetherian): In a ring in which every increasing chain of right ideals stops, $ab=1$ gives $ba=1$. This is the last part of the problem that closes the page. Right ideals are meant here. For two-sided ideals, of which that page speaks, it is false.
   - *For the writer:* Begin with a calculation: $(ba)(ba)=b(ab)a=ba$, "so $ba=1$". The reader has learnt to stop at the word cancel, so this takes two lines. Then let them find what stands in the way, $e=1-ba$, and collect what one knows of it: $e\ne0$, $e^2=e$, $ae=0$, $eb=0$. With $ab=1$ this does all the work of the page. The wrong turn on purpose comes at the count. Since $ae=0$, $b+e$ is a second right inverse, "and so are $b+2e$, $b+3e$ and so on, infinitely many". All are right inverses, but over the field with two elements $b+2e=b$. The new ones must be made with powers of $a$: $b+ea^n$. Write products of maps with the right factor first, as before, and say so again, since $ab$ and $ba$ are the subject. The finished pages treat additive maps, and $D$ and $J$ are additive, so the first half can stay with these. An algebra over a field $K$ is a ring that is also a vector space over $K$ such that scalars may be moved through a product; define it in two lines before the theorem. The picture is a ladder: $b$ climbs one rung, $a$ descends one, and on the lowest rung $a$ falls off to $0$. With the rungs $x^k/k!$ these are literally $J$ and $D$, and written as infinite matrices they are the two in ring.units.superdiagonal, which takes one sentence. To show "not among square matrices" first, quickly: $e,ea,ea^2,\dots$ are independent, for if $N$ is the greatest exponent in a vanishing sum, multiplying by $b^N$ on the right leaves $c_Ne$. For the theorem show the reading of coefficients on $x=2+3ba+7b^2a$. Here $exe=2e$, $eaxbe=(2+3)e$ and $ea^2xbe=7e$. The second one is polluted by a term with a lower $j$, and this is why the proof begins with the least $j$. Parts (b) and (c) of the theorem go into a fold. The number of right inverses comes in three cases, none, one, or infinitely many, and the reader should guess before they are told. For calculus all right inverses of $D$ are $f\mapsto\int_0^xf+\ell(f)$ with a linear map $\ell$ to the numbers. The problem x.ring.cancel.matrix-units closes the page. Define a right ideal in its last part, or leave this part to readers who know ideals.
5. **When does $1+a+a^2+\cdots$ have a meaning?** **Exists:** `dev.ring.cancel.paths.a-sum-that-stops`. 3 atoms.
   - *Answer:* When it stops, because some power of $a$ is zero, or when $a$ is a power series without constant term, so that each coefficient of the sum is a finite sum. In both cases the sum is the inverse of $1-a$. If $a$ describes the arrows of a network without closed paths, then the sum counts all paths.
   - *Opening:* Four points, with arrows from $1$ to $2$ and $3$, from $2$ to $3$ and $4$, and from $3$ to $4$. There are three ways from $1$ to $4$. Write a $4\times4$ table with a $1$ for each arrow, call it $A$, and find the inverse of the matrix $1-A$. In its upper right corner stands $3$. How does a matrix know how to count paths?
   - *Afterwards the reader can* invert $1-a$ when a power of $a$ is zero, also in a ring that does not commute
   - *Afterwards the reader can* count the paths in a network without closed paths by inverting a matrix
   - *Afterwards the reader can* decide which power series have an inverse, and find its coefficients one after another
   - *Afterwards the reader can* turn a recursion into a quotient of polynomials
   - *Needs* [What does it mean that a ring acts?](#ring-actions): Matrices over a ring and their products.
   - *Helped by* [What if $ab=1$, but $ba$ is not $1$?](#first-rings): An inverse on one side may fail on the other. Here both sides are checked.
   - *Helped by* [What happens to objects when their series are multiplied?](combinatorics.md#series-memory): The inverse of $1-x-x^2$ has the coefficients $1,1,2,3,5,8,\dots$ There these numbers count the rows of coins of $1$ and $2$ cents that are worth $n$ cents, and the powers in $1+g+g^2+\cdots$ with $g=x+x^2$ belong to the numbers of coins.
   - *Helped by* [When can one get from every point to every other?](combinatorics.md#graph-means): A walk with $n$ steps among $n$ points repeats a point. In a graph one cuts out the piece between the two visits to shorten the walk. Along arrows without round trips there is no such piece, so every walk has fewer than $n$ steps.
   - *Leads to* [What is a recursion as a function?](combinatorics.md#generating): A recursion with constant coefficients says that a series times a polynomial with the constant term $1$ is a polynomial. Dividing solves it, as for the ways to climb a staircase.
   - *Leads to* [What can one do in a space whose points are maps?](analysis.md#operators): In a complete normed space $1+a+a^2+\cdots$ converges to the inverse of $1-a$ if the bounded linear map $a$ has a norm less than $1$. There the series $1+a+\tfrac{a^2}2+\tfrac{a^3}6+\cdots$ is studied, which converges for every bounded $a$.
   - *Leads to* [What happens if the digits go on to the left?](numbers.md#approximations): Modulo $2^k$ a power of $2$ is zero, so $1+2+4+\cdots+2^{k-1}$ is the inverse of $1-2$, that is, $-1$. In the $2$-adic numbers the endless sum is $-1$.
   - *Leads to* [What does $1-ab$ know about $1-ba$?](#first-rings): What if the sum has no meaning at all?
   - *For the writer:* The order is: the sum that stops, tried on $1+2+4+8+16=31=-1$ modulo $32$; the network; then series. The wrong turn is to conclude that $1-a$ has no inverse when the powers of $a$ do not end. Modulo $5$ no power of $2$ is zero, and $1-2$ has an inverse all the same. The method finds inverses and does not find that there is none. Among the polynomials over a field $1-x$ has no inverse, since degrees add, and among the power series it has one: enlarging the ring gave the sum a meaning. The proof that teaches most is the one on paths, where a long walk would have to come back. The picture is the network with its three paths, beside $A$, $A^2$, $A^3$ with the entries that count them by length. The problem x.ring.cancel.stairs closes the page and joins matrix and series.
6. **What does $1-ab$ know about $1-ba$?** **Exists:** `dev.ring.cancel.rectangular.a-hundred-rows`. 2 atoms.
   - *Answer:* Whether it has an inverse, and what the inverse is. If $u$ is the inverse of $1-ab$, then $1+bua$ is the inverse of $1-ba$. One finds this formula with a series that need not mean anything, and proves it in two lines by multiplying out. The factors need not even lie in one ring: a column times a row is a large matrix, and the row times the column is a number.
   - *Opening:* A matrix with a hundred rows and columns has $2$ on the diagonal and $1$ everywhere else. Its inverse is the identity matrix with $\frac1{101}$ subtracted from every entry. One can check this in a line. But how does one find it, and where does the $101$ come from?
   - *Afterwards the reader can* find the inverse of one plus a column times a row
   - *Afterwards the reader can* guess a formula with a series that has no meaning, and prove it without the series
   - *Afterwards the reader can* show that $ab$ and $ba$ have the same eigenvalues other than $0$, for linear maps $a:V\to W$ and $b:W\to V$
   - *Afterwards the reader can* show with differentiation and integration that $0$ is an exception
   - *Needs* [When does $1+a+a^2+\cdots$ have a meaning?](#first-rings): The inverse of $1-a$ as a sum.
   - *Needs* [What if $ab=1$, but $ba$ is not $1$?](#first-rings): The products $ab$ and $ba$ can differ, and $ab$ may be a unit when $ba$ is not.
   - *Helped by* [Which lines does a map keep?](linear.md#invariant): Let $a$ and $b$ be linear maps of a space to itself, and $abx=\lambda x$ with $\lambda\ne0$ and $x\ne0$. Then $bx\ne0$ and $ba(bx)=\lambda\,bx$. So $b$ carries eigenvectors of $ab$ to eigenvectors of $ba$, with the same eigenvalue.
   - *Leads to* [What does an eigenvalue depend on?](linear.md#invariant): For square matrices $AB$ and $BA$ even have the same characteristic polynomial, by [[lin.charpoly.ab-ba]]. The argument here gives only the eigenvalues other than $0$, but it needs no determinant, so it holds also for matrices of different sizes and in infinite dimension.
   - *Leads to* [What is the Jacobson radical?](#radical): In a ring that does not commute the elements that lie in every maximal left ideal are the same as for right ideals. The exchange of $1-ab$ and $1-ba$ is the step of the proof that crosses from one side to the other.
   - *For the writer:* The matrix of the opening is $1+J$, where $J$ has all entries $1$. The wrong turn is to believe the series $1-J+J^2-J^3+\cdots$. Since $J^2=100J$, its partial sums swing without end. Regroup it all the same. $J$ is a column times a row, and in the other order the product is the number $100$. So the series is $1$ minus the column times $1-100+100^2-\cdots$ times the row, and the bracket "is" $\frac1{101}$. As a statement on sums this is wrong. As a formula it is right, and two lines prove it. Keep this sentence visible: guess with the series, prove by multiplying out. The statement ring.cancel.rectangular is the same computation with matrices whose sizes match. Prove one of the two in full and let the reader see that nothing changes. At the end ask whether the same exchange works for $ab$ and $ba$ themselves. It does not, and the refuted claim shows where the $1$ was used. The picture is a tall thin and a wide flat rectangle, multiplied in both orders: a large square and a small one. The statement ring.noncomm.unit-one-minus is borrowed from the inquiry on radicals. The problem x.ring.cancel.same-kernels closes the page. It explains the eigenvalues by maps that go there and back.
7. **What does the number one know about addition?** **Exists:** `dev.ring.cancel.divisible.the-half-turn`. 5 atoms.
   - *Answer:* A good deal. If $1$ added to itself $c$ times gives $0$, then so does every element, since $c\,r=(c1)r$. The least such $c\ge1$, or $0$ if there is none, is the characteristic. In a domain it is $0$ or a prime. The same rule shows that some additions belong to no ring with a one, and if the number $n$ of elements is not divisible by the square of a prime, it leaves no choice: the ring is $\mathbb Z/n$.
   - *Opening:* Two angles can be added: a third of a turn and three quarters of a turn make a twelfth, since full turns do not count. Nobody ever multiplies two angles. Has nobody thought of it, or is it impossible? Two lines show that no multiplication with a one can follow the usual rules, and one culprit is the half turn.
   - *Afterwards the reader can* find the characteristic of a ring, also of a product, and say what it says about each element
   - *Afterwards the reader can* prove that some groups are not the addition of any ring with a one
   - *Afterwards the reader can* show that a ring with $6$, $10$ or $30$ elements is a ring of residues, and find the four rings with $4$ elements
   - *Afterwards the reader can* explain why a finite field has a prime characteristic
   - *Needs* [What does it mean that a ring acts?](#ring-actions): The integers act on every abelian group, and the distributive laws.
   - *Needs* [How many numbers have the square one?](#first-rings): Integral domains, for the characteristic of a domain.
   - *Helped by* [When do the powers of an element come back?](groups.md#order-of-element): The characteristic is the order of the element $1$ for the addition, if this order is finite.
   - *Helped by* [What does a finite ring know by counting?](#first-rings): The bound by zero divisors is used in the last part of the problem on rings with four elements.
   - *Leads to* [Which questions about all groups does one group answer?](categories.md#best-solution): A ring homomorphism from the integers has no choice, it sends $k$ to $k1$. A group homomorphism from the integers may send $1$ to any element $g$, and then $k$ goes to $g^k$. So there the integers answer the question "give me an element".
   - *Leads to* [What does a small field see in a larger one?](fields.md#seen-from-below): A finite field contains the $p$ multiples of $1$ and is a vector space over them. So the number of its elements is a power of $p$, by [[ring.multiple.field-size]].
   - *Leads to* [When is the power of a sum the sum of the powers?](#first-rings): In characteristic $3$ a formula is right that costs a mark at school.
   - *For the writer:* Begin with the angles, measured as parts of a turn: $\frac13+\frac34=\frac{13}{12}$, which is $\frac1{12}$. Suppose there were a multiplication with a one. The one is an angle, so it can be halved, $1=u+u$. Let $t$ be the half turn. Then $t=t\cdot1=t(u+u)=tu+tu=(t+t)u=0u=0$. Which demand can be dropped? Without a one, the product that is always zero satisfies all other laws. This is the wrong turn to take on purpose: "one could at least define some product". Say rings have a one here. The half turn is not the only culprit: any angle other than $0$ that comes back to $0$ does it, because every angle can be divided by any number. From here ask the question of the page, how often $1$ must be added to itself to give $0$. For the one of a ring on the angles there is no good answer. The proof that teaches most is the one for squarefree $n$: each prime factor of $n$ is the order of some element (Cauchy's theorem for abelian groups, quoted), and whatever multiple of the one is zero has to kill this element too. The picture is the circle of angles with the half turn marked, and beside it the additive group of pairs of bits, which carries three rings. The problem x.ring.cancel.four-elements closes the page. Its answer to (b) counts $\mathbb Z/4$ and three rings on the pairs of bits, one of which is a field. Lagrange's theorem is quoted in the form that $n$ times any element of a group with $n$ elements is zero.
8. **When is the power of a sum the sum of the powers?** **Exists:** `dev.ring.cancel.power-additive.a-lost-mark`. 4 atoms.
   - *Answer:* Fix the characteristic $m\ge2$ and an exponent $n\ge2$. The formula $(a+b)^n=a^n+b^n$ holds for all elements of all commutative rings of this characteristic exactly when $m$ is a prime and $n$ is a power of it. In characteristic $0$ it never holds for $n\ge2$. In a single ring it may hold by accident.
   - *Opening:* Everybody has once written $(a+b)^3=a^3+b^3$ and lost a mark. On a clock with three hours it is right. On a clock with six hours it is right too, although $6$ is not a prime: $1+4=5$, and $5^3=125$ leaves $5$, just as $1+64=65$ does. Try other numbers.
   - *Afterwards the reader can* prove that taking $p$-th powers respects sums in every commutative ring of prime characteristic $p$
   - *Afterwards the reader can* derive Fermat's little theorem from it
   - *Afterwards the reader can* tell a law from an accident by putting a letter in place of a number
   - *Afterwards the reader can* find the greatest common divisor of the inner numbers in the rows of Pascal's triangle, from the second on
   - *Needs* [What does the number one know about addition?](#first-rings): The characteristic, and the multiples of $1$.
   - *Needs* [Do its values determine a polynomial?](#polynomial-choices): A polynomial is more than the function it defines, and two polynomials are equal if their coefficients are.
   - *Helped by* [In how many ways can one choose?](combinatorics.md#counting-means): The binomial coefficients as numbers of subsets.
   - *Leads to* [How is a large prime found and certified?](computation.md#share-secret): By [[nt.computation.aks-identity]] a number $n\ge2$ is a prime exactly if $(X+1)^n=X^n+1$ holds for polynomials with coefficients modulo $n$. A test for large primes begins with this sentence, and has to avoid calculating all the coefficients.
   - *Leads to* [What do the orbits of Frobenius count?](fields.md#finite-fields): In a finite field of characteristic $p$ taking $p$-th powers respects sums and products and can be undone. So it is a symmetry of the field, and it leaves exactly the $p$ multiples of $1$ alone.
   - *Leads to* [When can two roots of an irreducible polynomial coincide?](fields.md#places-for-a-field): In an infinite field of characteristic $p$ taking $p$-th powers respects sums too, but it need not be onto. The elements that it misses make the difference between perfect fields and others.
   - *For the writer:* Two guesses to make and to break. "It holds when $n$ is the characteristic": modulo $4$, $(1+1)^4=0$ and $1+1=2$. "It needs a prime": modulo $6$ the exponent $3$ works. The second is an accident, since every number has the same remainder modulo $6$ as its cube. That is so modulo $3$ too, and the reader may take it for the reason there. The field with four elements separates the two for the exponent $2$: there $1+1=0$ and squares respect sums, though squaring moves elements. The page turns when a letter takes the place of the number: $(X+1)^3=X^3+3X^2+3X+1$, and $3$ is not zero modulo $6$. The proof of the theorem has three uses of coefficients. Show the first two in the text, and the last one, that $p^2$ never divides the whole row, in a fold. The picture is Pascal's triangle with the numbers marked that are not divisible by $3$: the rows $3$ and $9$ are empty except for their ends. Close with x.ring.cancel.binomial-gcd and x.ring.cancel.fermat. Its last part shows where commuting is used.

<a id="kill"></a>

### When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?

The quotient by the ideal that the equation generates. More becomes zero than was asked, sometimes everything. A map out of the quotient is a map out of the old ring that respects the equation. With a polynomial ring in front, the same step creates a solution where there was none.

*What belongs here.* A reading belongs if it sets elements of a ring equal to zero, or uses what maps out of the result are. Quotients that come apart as products are the next inquiry. Fields made by adjoining roots are studied for themselves elsewhere.

1. **What else becomes zero?** **Exists:** `dev.ring.quotient.kill.what-else-is-zero`. 6 atoms.
   - *Answer:* All sums of $r x s$, where $x$ was set to zero and $r$ and $s$ are arbitrary. They form the ideal generated by the $x$, and it is the smallest set of zeros for which multiplication still makes sense.
   - *Opening:* Set $6$ and $10$ equal to zero in the integers. Then $2 \cdot 6 - 10 = 2$ is zero too, and only two numbers are left.
   - *Afterwards the reader can* find the ideal generated by given elements, and recognise when it is everything
   - *Afterwards the reader can* compute in a quotient ring
   - *Afterwards the reader can* compare ideals by sums and intersections
   - *Helped by* [How do the cosets form a group?](groups.md#quotient-group): With addition alone, the quotient ring $R/I$ is the quotient group of $R$ by $I$. Every subgroup of $R$ is normal there, because addition commutes. Only the product of two cosets needs that $I$ takes in products with all of $R$.
2. **Which maps leave a quotient, and which ideals does it have?** **Exists:** `dev.ring.quotient.kill.maps-out`. 7 atoms.
   - *Answer:* A ring map out of $R/I$ is a ring map out of $R$ that sends $I$ to zero, and there is one for each such map. Its image is $R$ modulo the whole kernel. The ideals of $R/I$ are those of $R$ that contain $I$, each divided by $I$: one goes back by inverse images, and nothing is lost because the projection is onto.
   - *Opening:* Is there a ring map from $\mathbb{Z}/4$ to $\mathbb{Z}/6$? It would have to send $1$ to $1$, and so $4$ to $4$, while $4$ is already zero on the left.
   - *Afterwards the reader can* define maps out of a quotient by testing generators of the ideal
   - *Afterwards the reader can* identify a quotient ring through a surjective map with the right kernel
   - *Afterwards the reader can* move ideals along a ring map, in the direction that is always allowed and in the one that needs a condition
   - *Needs* [What else becomes zero?](#kill): A map that kills the generators kills the ideal.
   - *Helped by* [What does dividing out the kernel leave?](groups.md#homs): A ring map that sends an ideal to $0$ passes through the quotient in exactly one way. So does a group homomorphism that sends a normal subgroup to the neutral element. If the whole kernel is divided out, what remains is injective in both cases.
   - *Leads to* [Which pairs of remainders occur?](#split-ring): Two quotients at once.
3. **What is a polynomial ring for?** **Exists:** `dev.ring.quotient.kill.polynomial-ring`. 5 atoms.
   - *Answer:* For making a free choice. If $R$ and $S$ are commutative, a map from $R[X]$ to $S$ is a map from $R$ to $S$ together with any element of $S$ for $X$ to go to. So a polynomial is an instruction that can be carried out in every commutative ring above $R$, and it is more than the function which it defines on $R$ itself. If $S$ is not commutative, the element must commute with the images of the coefficients.
   - *Opening:* Over the field with two elements $X^2 + X$ vanishes everywhere. It is not the zero polynomial, and in the field with four elements it shows it.
   - *Afterwards the reader can* define a ring map out of a polynomial ring by changing the coefficients and then evaluating, and show that there is no other with these values
   - *Afterwards the reader can* give two different polynomials that define the same function on a finite ring
   - *Afterwards the reader can* describe the subring generated by a set
   - *Needs* [Which maps leave a quotient, and which ideals does it have?](#kill): What it means to be described by the maps out of a ring.
   - *Leads to* [How does one check a factorisation in many variables without multiplying out?](#polynomials): Over an infinite integral domain equal functions do come from equal polynomials. The proof counts roots.
4. **How does one adjoin a root?** **Exists:** `dev.ring.quotient.kill.adjoin-root`. 7 atoms.
   - *Answer:* Take $F[X]$ and set $f$ equal to zero. The class of $X$ is then a root of $f$. If $f$ is irreducible, the result is a field, in which every element is a polynomial in that root of degree less than that of $f$. If $f$ is reducible and not constant, take one of its irreducible factors instead.
   - *Opening:* No real number has square $-1$. How can one be made, by someone who has never heard of complex numbers?
   - *Afterwards the reader can* compute in $F[X]/(f)$, and invert elements when $f$ is irreducible
   - *Afterwards the reader can* build a field in which a given polynomial of positive degree has a root
   - *Afterwards the reader can* show that two roots of the same irreducible polynomial generate isomorphic fields, by an isomorphism that fixes $F$
   - *Needs* [What is a polynomial ring for?](#kill): The new element is chosen freely first.
   - *Needs* [Which maps leave a quotient, and which ideals does it have?](#kill): If $f$ is irreducible and $a$ is a root of $f$, evaluation at $a$ passes through the quotient and maps it isomorphically onto $F(a)$.
5. **What can a ring map do to units and identities?** *(tangent)* **Exists:** `dev.ring.quotient.kill.units`. 4 atoms.
   - *Answer:* It sends units to units and $1$ to $1$, so a map out of a field is injective unless it goes to the zero ring. It may fail to be onto and still leave no freedom: a ring map out of $\mathbb{Q}$ is determined by what it does to $\mathbb{Z}$.
   - *Opening:* The integers are a small part of the rationals. Yet two ring maps from $\mathbb{Q}$ that agree on the integers agree everywhere.
   - *Afterwards the reader can* use units to show that an ideal is the whole ring
   - *Afterwards the reader can* tell a map that can be cancelled from one that is onto
   - *Needs* [What else becomes zero?](#kill): An ideal that contains a unit is everything.
   - *Leads to* [What does a small field see in a larger one?](fields.md#seen-from-below): A field that is mapped to a ring other than zero therefore stands unchanged inside it, and if the ring is commutative, it becomes a vector space over the field with a product that respects the scalars.

<a id="split-ring"></a>

### When does a ring come apart as a product, and how can one tell from inside?

When it has a central element $e$ with $e^2 = e$ besides $0$ and $1$. From outside the same is seen as two proper ideals that together fill the ring and meet only in zero. If two ideals fill the ring but meet in more, it is the quotient by their intersection that comes apart, and then remainders for one can be prescribed independently of remainders for the other. A finite commutative ring comes apart until each piece is local.

*What belongs here.* A reading belongs if it writes a ring as a product, or solves several congruences at once. Products that respect only addition, and splittings of modules, belong with modules.

1. **Which pairs of remainders occur?** **Exists:** `dev.ring.crt.pair.which-remainders-occur`. 5 atoms.
   - *Answer:* The pair $(r+I, s+J)$ occurs exactly when $r - s$ lies in $I + J$. Two elements give the same pair exactly when they differ by an element of $I \cap J$. So if $I + J$ is the whole ring, all pairs occur, and $R/(I \cap J)$ is the product of $R/I$ and $R/J$.
   - *Opening:* Is there a number that leaves $2$ when divided by four and $3$ when divided by six? The first says that it is even, the second that it is odd.
   - *Afterwards the reader can* decide whether two congruences can be solved together, and find all solutions
   - *Afterwards the reader can* prove the theorem on remainders for two ideals of any ring
   - *Afterwards the reader can* find the solution from an identity $1 = i + j$
   - *Needs* [Which maps leave a quotient, and which ideals does it have?](#kill): The kernel of the pair of maps is the intersection.
   - *Helped by* [When is a product of cyclic groups cyclic?](groups.md#direct): If $m$ and $n$ are coprime, a remainder modulo $mn$ is the same as a pair of remainders modulo $m$ and $n$. For addition alone this says that the product of cyclic groups of orders $m$ and $n$ is cyclic, generated by $(1, 1)$.
2. **What inside a ring shows that it is a product?** **Exists:** `dev.ring.splitting.idempotent.one-element`. 6 atoms.
   - *Answer:* One central element $e$ with $e^2 = e$, other than $0$ and $1$. Then $r = re + r(1-e)$ splits every element, and $R$ is the product of the rings $Re$ and $R(1-e)$. If $e$ is not central, the same formula still splits $R$ as a left module, and $r = er + (1-e)r$ splits it as a right module, but these maps do not respect the multiplication of the ring.
   - *Opening:* Among the remainders modulo six, $3 \cdot 3 = 3$, $4 \cdot 4 = 4$, $3 + 4 = 1$ and $3 \cdot 4 = 0$. What happens to the ring when everything in it is multiplied by $3$, and what when it is multiplied by $4$?
   - *Afterwards the reader can* find the nontrivial central idempotents of a small ring, and the product they give
   - *Afterwards the reader can* explain what is lost when $e$ is not central
   - *Afterwards the reader can* pass between ideals that split a ring and idempotents
   - *Helped by* [Which pairs of remainders occur?](#split-ring): The pairs $(1,0)$ and $(0,1)$ are remainders that occur.
   - *Helped by* [How does one recognise a direct product from inside?](groups.md#direct): A product of groups is recognised by two subgroups. Here one element is enough.
3. **What do many coprime ideals give?** **Exists:** `dev.ring.crt.family.many-ideals`. 8 atoms.
   - *Answer:* For finitely many ideals, a product of as many rings: if any two of the ideals fill the ring together, then $R/\bigcap_i I_i \cong \prod_i R/I_i$. That all of them together fill the ring is not enough. For commutative rings the intersection of the ideals is then their product. With infinitely many ideals the map can miss nearly everything, as it does for all primes in the integers.
   - *Opening:* The numbers $6$, $10$ and $15$ have no common factor. Still one cannot prescribe remainders for all three at will, since the first two both decide whether a number is even.
   - *Afterwards the reader can* solve several congruences with pairwise coprime moduli by a formula
   - *Afterwards the reader can* prove the theorem for a finite family of ideals, by one combination or by induction
   - *Afterwards the reader can* show with examples that pairwise coprimality cannot be weakened
   - *Needs* [Which pairs of remainders occur?](#split-ring): The case of two ideals.
4. **What does a finite commutative ring fall into?** **Exists:** `dev.ring.splitting.finite.local-pieces`. 6 atoms.
   - *Answer:* Into local rings, in one way only. Split it by an idempotent other than $0$ and $1$ as long as there is one. A finite commutative ring that is not zero and has no such idempotent is local: each of its elements is a unit or nilpotent. The number of pieces is the number of maximal ideals. The zero ring has none, and is the empty product.
   - *Opening:* Modulo twelve the numbers equal to their own square are $0$, $1$, $4$ and $9$. Into how many pieces does the ring fall, and how can four such numbers tell?
   - *Afterwards the reader can* find the local pieces of a finite commutative ring by listing idempotents
   - *Afterwards the reader can* prove that the decomposition is unique, as a set of ideals
   - *Afterwards the reader can* say where finiteness is used, and what replaces it
   - *Needs* [What inside a ring shows that it is a product?](#split-ring): One step of the splitting.
   - *Helped by* [What do many coprime ideals give?](#split-ring): The pieces found from the maximal ideals.
   - *Leads to* [Which group is the direct product of its Sylow subgroups?](groups.md#sylow): A finite abelian group is the product of its Sylow subgroups. For the remainders on division by $n \ge 2$ these are also the local pieces of the ring.
5. **How many theorems is the theorem on remainders?** *(bridge)* **Exists:** `dev.ring.interpolation.crt.three-theorems`. 3 atoms.
   - *Answer:* At least three. For integers it solves congruences. For polynomials in one variable it is interpolation. For the polynomials in one operator $T$ on a space of finite dimension, take a polynomial $c\,p_1^{e_1} \cdots p_r^{e_r}$ that kills $T$, with $c \ne 0$ and different monic irreducible $p_i$. The space splits into the kernels of $p_i(T)^{e_i}$. If the factors are linear, these are the generalised eigenspaces.
   - *Opening:* Find a number that leaves $2$ modulo $5$ and $3$ modulo $7$. Find a polynomial with the value $2$ at one point and $3$ at another. The two solutions are the same line of algebra.
   - *Afterwards the reader can* recognise the theorem in a problem that mentions no ring
   - *Afterwards the reader can* derive interpolation from it
   - *Afterwards the reader can* derive the primary decomposition of an operator, also when it has no eigenvalue, like the quarter turn of the real plane
   - *Needs* [What do many coprime ideals give?](#split-ring): The general theorem.
   - *Needs* [What inside a ring shows that it is a product?](#split-ring): The projections onto the kernels are idempotents.
   - *Needs* [What is a polynomial ring for?](#kill): Evaluation at a point, and at an operator, is a ring map.
   - *Needs* [Do two polynomials share a root, if nobody can find the roots?](#polynomials): Two polynomials without a common factor have a combination equal to one.
   - *Helped by* [What does an eigenvalue depend on?](linear.md#invariant): The quarter turn of the real plane has no eigenvalue, because $x^2 + 1$ has no real root. The splitting of a space along an operator still holds for it, and gives the whole plane as one piece. Over the complex numbers there are two lines.
   - *Leads to* [What is an adele?](numbers.md#adeles): For the places of a number field there is an analogue, strong approximation: one place is left out, finitely many local conditions are met, and the number is integral at the other finite places. It needs an argument of its own.
   - Joins: [How does one tell whether a polynomial factors?](#polynomials) · [When are two operators the same up to a change of basis?](linear.md#canonical)

<a id="unique-factorisation"></a>

### When is there only one way to factor, and what is missing when there are several?

In a ring without zero divisors factorisation is unique exactly if splitting always stops and every element that cannot be split is prime. One generator for every ideal is enough for both. Among the functions made of $\cos t$ and $\sin t$ splitting stops, but $\sin2t$ has three factorisations, and one can see what is missing. A function other than $0$ has an even number of zeros on the circle, counted with multiplicity, so there is none whose only zero there is one simple zero. If one takes ideals for these missing factors, factorisation is unique again. And if one cuts the circle at one point, it becomes unique for the functions themselves.

*What belongs here.* A reading belongs if it asks why the factors of an element are determined, or what takes the place of a factor that does not exist. That polynomials inherit unique factorisation belongs with polynomials, the sums of two squares with the Gaussian integers, and the count of the classes of ideals with the ideals of number fields.

1. **When are two factorisations the same?** **Exists:** `dev.ring.factors.associates.forgetting-units`. 3 atoms.
   - *Answer:* When they differ only by the order and by units, the elements that divide $1$. In a domain two elements that divide each other differ by a unit. They have the same multiples, so one may forget the elements and compare the ideals $(a)$. Then $a$ divides $b$ exactly if $(b)$ lies in $(a)$.
   - *Opening:* $7=(3+\sqrt2)(3-\sqrt2)$, and also $7=(5+3\sqrt2)(5-3\sqrt2)$. Does $7$ have two factorisations among the numbers $a+b\sqrt2$?
   - *Afterwards the reader can* decide whether two factorisations differ only by units
   - *Afterwards the reader can* translate between divisibility of elements and inclusion of ideals
   - *Afterwards the reader can* say where it is used that a nonzero element can be cancelled
   - *Needs* [How many numbers have the square one?](#first-rings): Units, zero divisors, and what it means to cancel.
   - *Needs* [What can one element generate?](#ring-actions): Ideals, and the ideal of all multiples of one element.
   - *Helped by* [Why can a number not be factored in two ways?](numbers.md#division): The integers have one factorisation. There the units are only $1$ and $-1$, so one hardly notices them.
   - *Leads to* [What is a prime, and what is only irreducible?](#unique-factorisation): Once units are out of the way, can two factorisations still be different?
   - *For the writer:* The wrong turn is "if $a$ and $b$ divide each other, they differ by a unit", said of any commutative ring. The proof cancels a nonzero element, and the reader should look for a ring in which this fails. Two functions on an interval that vanish on its middle third do it, with a multiplier that changes sign there. Draw them. For the opening, show with $|a^2-2b^2|$ that $3\pm\sqrt2$ cannot be split.
2. **What is a prime, and what is only irreducible?** **Exists:** `dev.ring.circle.degree.three-ways`. 3 atoms.
   - *Answer:* Both words are used for elements that are neither $0$ nor units. An irreducible element cannot be split. A prime cannot divide a product without dividing a factor. In a domain every prime is irreducible, but $\sin t$ cannot be split and is not prime. One sees it from $\sin2t$, which has three factorisations with six different factors.
   - *Opening:* $\sin2t=2\sin t\cos t$. It is also $(\cos t+\sin t-1)(\cos t+\sin t+1)$, and it is $(1+\cos t-\sin t)(1-\cos t+\sin t)$. Is one of them the true one, and do the others only hide it?
   - *Afterwards the reader can* prove by a degree that an element cannot be split
   - *Afterwards the reader can* show that an element is not prime by a product that it divides
   - *Afterwards the reader can* recognise a prime element by its ideal
   - *Afterwards the reader can* say which property of the primes one uses when one factors a whole number
   - *Needs* [When are two factorisations the same?](#unique-factorisation): Factorisations are compared up to units.
   - *Needs* [What is the value of a ring element at a point?](#ideal-points): What a prime ideal is.
   - *Helped by* [Do its values determine a polynomial?](#polynomial-choices): A polynomial other than $0$ has only finitely many zeros. So a function made of $\cos t$ and $\sin t$ determines its coefficients.
   - *Leads to* [What is the value of a ring element at a point?](#ideal-points): Prime elements are the generators of those nonzero prime ideals that have a single generator.
   - *Leads to* [When does a greatest common divisor exist?](#unique-factorisation): Each of the six factors vanishes at two of four points. There the points become the factors.
   - *Leads to* [How many points fix a conic?](geometry.md#conics): The conics through $(\pm1, 0)$ and $(0, \pm1)$ are $a(x^2 + y^2 - 1) + bxy = 0$. One is the circle, and three are pairs of lines, which give the three factorisations of $\sin 2t$. Any fifth point fixes the conic.
   - *For the writer:* Say at once which functions are allowed, those that one can write with real numbers, $\cos t$, $\sin t$, addition and multiplication. The wrong turn is "it cannot be split, so it occurs in every factorisation". Test it on $\sin t$ and the second product, at $t=0$ and $t=\pi$. The proof that teaches most is the one on degrees, since three lines give everything. The picture is a square in the circle with its two diagonals and its two pairs of sides.
3. **Why does one generator for every ideal make factorisation unique?** **Exists:** `dev.ring.factors.pid-unique.two-halves`. 5 atoms.
   - *Answer:* In a domain two things are needed, and one generator gives both. Splitting stops, because in a growing chain of ideals the generator of the union already lies in one member. And an irreducible $p$ that does not divide $a$ gives $1=px+ay$. If $p$ divides $ab$, multiply this by $b$ to see that $p$ divides $b$.
   - *Opening:* Allow complex numbers as coefficients and put $u=e^{it}$. Then all three factorisations of $\sin2t$ go on, and they end in the same four factors $u-1$, $u+1$, $u-i$, $u+i$, up to units, where $u$ itself is a unit. What do the complex functions have that the real ones have not?
   - *Afterwards the reader can* prove both halves, and say what each of them uses
   - *Afterwards the reader can* derive unique factorisation in a ring by finding one generator for each ideal
   - *Afterwards the reader can* tell in a given ring which half fails
   - *Needs* [What is a prime, and what is only irreducible?](#unique-factorisation): Prime and irreducible elements, and the three factorisations of $\sin2t$.
   - *Needs* [What may stand in a denominator?](#ideal-points): Rings of fractions, for the complex functions.
   - *Helped by* [Why can a number not be factored in two ways?](numbers.md#division): The proof for the integers, which this one repeats with ideals.
   - *Helped by* [Do its values determine a polynomial?](#polynomial-choices): A zero of a polynomial can be split off as a factor. That a complex polynomial has a zero is quoted.
   - *Leads to* [What does finite generation give?](#noetherian): Growing chains of ideals stop exactly if every ideal has finitely many generators. Here one generator is enough to see the reason.
   - *Leads to* [Must one be able to divide in order to have one generator?](#unique-factorisation): How does one get a single generator, and is there more than one way?
   - *Leads to* [When does a greatest common divisor exist?](#unique-factorisation): Back to the real functions, where something is missing.
   - *For the writer:* The wrong turn is "split until nothing can be split, that is all". The real functions of the last page do stop, and it does not help. So write the two halves as two columns, what exists and what is unique, and let the reader put each argument in its column. The picture is the staircase $(60)\subset(12)\subset(4)\subset(2)$. For the complex functions show in three lines that a polynomial of least degree generates an ideal of $\mathbb C[X]$. The general form comes on the page about division with remainder. The page can prove uniqueness by ring.factors.matching, which is shorter than the last step of ring.factors.pid-unique.proof.
4. **When does a greatest common divisor exist?** **Exists:** `dev.ring.circle.gcd.odd-number`. 3 atoms.
   - *Answer:* Always, if factorisation is unique: take each prime with the smaller exponent. Two functions made of $\cos t$ and $\sin t$, neither of them $0$, have one exactly if the number of their common zeros on the circle is even or all these zeros are at one point. Common zeros are counted with the smaller multiplicity. The reason is that a function other than $0$ has an even number of zeros on the circle.
   - *Opening:* $\sin t$ divides both $\sin t\cos t$ and $\sin t\,(\cos t+\sin t-1)$. What is left, $\cos t$ and $\cos t+\sin t-1$, has only constant common divisors. So $\sin t$ should be the greatest common divisor. But $\cos t+\sin t-1$ also divides both, and it does not divide $\sin t$.
   - *Afterwards the reader can* find a greatest common divisor from exponents, and show that two elements have none
   - *Afterwards the reader can* read off from its complex zeros whether a function is divisible by another
   - *Afterwards the reader can* explain why a function made of $\cos t$ and $\sin t$ cannot change its sign exactly once around the circle
   - *Afterwards the reader can* distinguish a greatest common divisor from an element of the form $ax+by$
   - *Needs* [What is a prime, and what is only irreducible?](#unique-factorisation): The functions made of $\cos t$ and $\sin t$, and their degree.
   - *Needs* [Why does one generator for every ideal make factorisation unique?](#unique-factorisation): Complex functions are products of a constant, a power of $u$ and factors $u-a$.
   - *Helped by* [Which numbers can be reached from two?](numbers.md#division): Greatest common divisors of whole numbers, and how to write them as combinations.
   - *Leads to* [What stands in the place of a missing divisor?](#unique-factorisation): Three common zeros, and no function has exactly these. What stands for the missing divisor?
   - *Leads to* [When is a vector bundle a module?](#k0): A section of the Möbius strip is a function that has the opposite value after one turn, so if its zeros are simple, their number is odd. The functions here have an even number. That the two belong together is said there for continuous functions, by the theorem of Swan [[top.bundles.swan]].
   - *For the writer:* The opening is the wrong turn, to collect common factors until none is left. There are three dead ends, $\sin t$, $\cos t+\sin t-1$ and $1+\cos t-\sin t$. First finish it by degrees alone: a common multiple of all three that divides both functions would have degree $2$ and be proportional to both. Then ask for the reason and go to complex zeros. The new device is $h^*$, the function with the conjugate values on the circle: a function is real there exactly if $h^*=h$. Say this before any formula. Its first use is that zeros which do not lie on the circle come in pairs $a$, $1/\bar a$, as for $2-\cos t$ with $2\pm\sqrt3$. The picture is the circle with beads, and double zeros are double beads. The part of ring.circle.gcd that speaks of $xf+yg$ is proved on the next page, except for the example. The problem x.ring.circle.common-divisors closes the page.
5. **What stands in the place of a missing divisor?** **Exists:** `dev.ring.circle.ideals.three-points`. 3 atoms.
   - *Answer:* The ideal of all combinations $xf+yg$. It consists of the functions that have all common zeros of $f$ and $g$, the complex ones included, with at least the smaller multiplicity. All ideals other than $0$ are of this kind, so an ideal is a collection of points, and multiplying ideals collects the points. In this way ideals factor uniquely. One function generates an ideal exactly if the number of its points on the circle is even.
   - *Opening:* No function has $0$, $\frac\pi2$ and $\pi$ as its only zeros on the circle, each once. But all functions that vanish at these three points are easy to write down, with only two of them as a beginning. Is that as good as a divisor?
   - *Afterwards the reader can* describe an ideal of this ring by points, and multiply and add ideals in this way
   - *Afterwards the reader can* decide whether an ideal has one generator, and give two otherwise
   - *Afterwards the reader can* explain why the product of two ideals without a single generator has one
   - *Needs* [When does a greatest common divisor exist?](#unique-factorisation): A function is known by its complex zeros, and those on the circle are even in number.
   - *Needs* [Why does one generator for every ideal make factorisation unique?](#unique-factorisation): Every ideal of complex functions has one generator.
   - *Needs* [What is the value of a ring element at a point?](#ideal-points): Prime ideals.
   - *Needs* [What do many coprime ideals give?](#split-ring): The product of two ideals.
   - *Helped by* [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers): The same way out for the number $21$. There an ideal is a grid inside a grid and not a set of points of a curve.
   - *Leads to* [Which properties of a ring let ideals factor where numbers do not?](numbers.md#ideals): Which rings have unique factorisation for ideals.
   - *Leads to* [If the factors can differ, is at least their number the same?](#unique-factorisation): The number of factors does not change here. Is this always so?
   - *Leads to* [Can unique factorisation be repaired by admitting denominators?](#unique-factorisation): Can one do without ideals?
   - *For the writer:* The proof goes up to the complex functions and comes back, and this is what to explain slowly. Up: from $I$ make $I+iI$. Nothing is lost, since a real function in it lies in $I$. Above, every ideal is a list of points. The list comes from below exactly if $h\mapsto h^*$ leaves it alone. The wrong turn is to forget the zeros that do not lie on the circle: for $f=g=2-\cos t$ there are no common zeros on the circle, and the ideal is not the whole ring. Announce on this page that ideals of numbers, which one cannot draw as points, will be treated in the same way. The proof of ring.circle.primes stands behind a fold. The problem x.ring.circle.two-generators closes the page.
6. **Must one be able to divide in order to have one generator?** **Exists:** `dev.ring.euclid.nineteen-principal.double-the-quotient`. 6 atoms.
   - *Answer:* No. With division a smallest nonzero element of an ideal generates it. But the proof needs less: if $a\ne0$ does not divide $b$, some $ax+by$ is not zero and smaller than $a$. An integral domain has this weaker property, for some notion of size with the values $0,1,2,\dots$, exactly if each ideal has one generator. The ring made of $1$ and $\theta=\frac12(1+\sqrt{-19})$ has it, although no size with such values makes division work there.
   - *Opening:* Divide $\theta=\frac12(1+\sqrt{-19})$ by $2$, among the numbers $a+b\theta$ with whole $a$ and $b$. Every remainder has an absolute value greater than $2$, so with the absolute value as size there is no division. But if one may also multiply $\theta$, one gets down to $1$ at once: $(1-\theta)\theta-2\cdot2=1$.
   - *Afterwards the reader can* turn a division with remainder into a generator for each ideal
   - *Afterwards the reader can* show that one notion of size fails, and that all sizes with whole values fail
   - *Afterwards the reader can* use a smaller combination where there is no smaller remainder
   - *Needs* [Why does one generator for every ideal make factorisation unique?](#unique-factorisation): One generator for each ideal gives unique factorisation. Here the number of prime factors is used as a size.
   - *Needs* [Which numbers deserve to be called whole?](numbers.md#whole-numbers): Why the half in $\theta$ is allowed.
   - *Helped by* [Which numbers can be reached from two?](numbers.md#division): Division with remainder for the integers, and what one reaches with it.
   - *Leads to* [Can unique factorisation be repaired by admitting denominators?](#unique-factorisation): For $\sqrt{-5}$ the same discs and the same doubling work, but there the factor $2$ cannot be removed.
   - *Leads to* [How many classes of ideals are there?](numbers.md#ideals): The numbers $n^2+n+5$ are prime for $n=0,1,2,3$, and by [[nt.ideals.rabinowitsch]] this is equivalent to one generator for each ideal of the ring of $\theta$.
   - *Leads to* [Which rings with a square root of a negative number allow division?](#gaussian): The discs around the grid points cover the plane for some rings of this kind and leave gaps for others.
   - *For the writer:* The wrong turn is "the size was badly chosen, take another". It is refuted by looking only at units: a smallest nonunit $z\ne0$ would leave no remainders but $0$, $1$ and $-1$. Let the reader divide $2$ and $\theta$ by such a $z$. The picture is the grid of the numbers $a+b\theta$ with the discs of radius $1$ around them. They leave gaps, and $\frac\theta2$ lies in one of them. The proof that every ideal has one generator belongs to this picture: where the disc fails, double the quotient, and it falls into a disc. The factor $2$ can be removed, because modulo $2$ this ring is a field. The older proof by cases stays a link. The problem x.ring.euclid.forty-three closes the page.
7. **Can unique factorisation be repaired by admitting denominators?** **Exists:** `dev.ring.circle.cut.one-point-removed`. 2 atoms.
   - *Answer:* In the two rings of this page, yes, and one denominator is enough. In other rings it need not be. For the functions on the circle it may be any function other than $0$ that vanishes somewhere on the circle. The point where it vanishes no longer counts, and so it can be added to any odd number of points to make the number even. Among the numbers $a+b\sqrt{-5}$ division by $2$ does the same.
   - *Opening:* Among the numbers $a+b\sqrt{-5}$ we have $21=3\cdot7=(1+2\sqrt{-5})(1-2\sqrt{-5})$. Now allow division by $2$, and nothing else. Both sides fall apart into the same four primes, $1\pm\sqrt{-5}$ and $3\pm\sqrt{-5}$, up to units.
   - *Afterwards the reader can* choose an element whose inverse repairs factorisation, and give a reason
   - *Afterwards the reader can* show that another denominator repairs nothing
   - *Afterwards the reader can* read the parametrisation of the circle by the lines through one of its points as a statement on rings
   - *Needs* [What stands in the place of a missing divisor?](#unique-factorisation): Ideals as points, and two ideals without a single generator whose product has one.
   - *Needs* [Must one be able to divide in order to have one generator?](#unique-factorisation): A smallest element of an ideal, and the doubled quotient.
   - *Needs* [What may stand in a denominator?](#ideal-points): Rings of fractions, and what becomes of $\mathbb Z/6$ if $2$ is made a unit.
   - *Needs* [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers): Why the four factors of $21$ cannot be split, and the ideals that stand behind them.
   - *Leads to* [Which triples are Pythagorean?](numbers.md#diophantine): The same projection from a point of the circle finds all points with rational coordinates.
   - *Leads to* [What may be checked near each point?](#local): What one sees after inverting much.
   - *Leads to* [Why is factorisation unique on the sphere and not on the circle?](#unique-factorisation): What if one inverts a prime element?
   - *For the writer:* The two examples are one. Let $Q$ be the ideal of $2$ and $1+\sqrt{-5}$. Its square is generated by $2$, and $1\pm\sqrt{-5}$, $3\pm\sqrt{-5}$ generate the products of $Q$ with the four prime ideals over $3$ and $7$. They are chords from $Q$. If $2$ is a unit, $Q$ is the whole ring, and each chord generates the ideal of its other end. The wrong turn is "every point of the circle is bad, so one has to remove them all". Remove one and look at the chords from it. This is the idea of the proof. The rest is that an odd number of points and the removed one are even. Say early what is not meant: if everything is inverted, nothing is left to factor. And say that one denominator is not enough in every ring. Among the holomorphic functions on the plane no function other than $0$ is, since other functions keep infinitely many zeros. The converse in ring.circle.cut, that a denominator without zeros on the circle does not help, is quoted here and proved on the page about the sphere. In the problem x.ring.circle.which-denominators, which closes the page, the reader finds one case without it. The picture is the circle projected from its highest point to a line, beside the grid of the numbers $a+b\sqrt{-5}$ with discs of radius $1$ around the grid points and discs of radius $\frac12$ around the half points.
8. **If the factors can differ, is at least their number the same?** *(tangent)* **Exists:** `dev.ring.factors.carlitz.black-beads`. 2 atoms.
   - *Answer:* For functions on the circle yes, since the number of factors is the degree. Where ideals factor uniquely, it depends on the classes of ideals and on which of them contain prime ideals. With at most two classes the number of factors is always the same. If there are more, and each class contains a prime ideal, it is not.
   - *Opening:* Among the numbers $a+b\sqrt{-14}$ we have $81=3\cdot3\cdot3\cdot3$ and $81=(5+2\sqrt{-14})(5-2\sqrt{-14})$. No factor can be split. Four factors here, two there.
   - *Afterwards the reader can* count the factorisations of a function on the circle by joining its zeros in pairs
   - *Afterwards the reader can* translate a question on factors into one on sums in a group
   - *Afterwards the reader can* construct an element with factorisations of different length from prime ideals in a class of order three and in its inverse
   - *Needs* [What stands in the place of a missing divisor?](#unique-factorisation): Ideals as products of points, and when an ideal has one generator.
   - *Needs* [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers): Ideals of numbers, and the norm as a tool to show that a number cannot be split.
   - *Helped by* [When do the powers of an element come back?](groups.md#order-of-element): Multiples of an element of a group that return to $0$.
   - *Leads to* [How many classes of ideals are there?](numbers.md#ideals): The number of classes is finite for the integers of a number field, and it can be computed.
   - *Leads to* [Which rings have this property?](#dedekind): The rings in which ideals factor uniquely. The page uses them as a hypothesis.
   - *For the writer:* The wrong turn is "the norm fixes the number of factors". It only bounds it: $3^8$ is $9\cdot9\cdot9\cdot9$ and also $81\cdot81$. The picture is a string of beads. White beads, the principal prime ideals, stand alone, and black ones must be joined in pairs. With three colours, groups of two and of three are possible. That each class contains a prime ideal is a deep theorem for number fields, and the page says that it is assumed. The problems x.ring.circle.one-way and x.ring.factors.three-classes belong here.
9. **Is it enough to look at the prime ideals?** *(tangent)* **Exists:** `dev.ring.gcd.prime-criterion.worst-exception`. 3 atoms.
   - *Answer:* For two questions of this inquiry it is. If every prime ideal of a domain has one generator, every ideal has. And factorisation is unique exactly if every prime ideal other than $0$ contains a prime element. In both cases a counterexample can be made as large as possible, and then it is a prime ideal.
   - *Opening:* To see that every ideal of a domain has one generator, one would have to look at all ideals. But suppose that you have looked only at the prime ideals. Can there still be an exception somewhere?
   - *Afterwards the reader can* prove a statement on all ideals by looking at a maximal counterexample
   - *Afterwards the reader can* prove that factorisation is unique by finding prime elements in prime ideals
   - *Afterwards the reader can* say where a maximal counterexample comes from, and that this uses the axiom of choice
   - *Needs* [Why does one generator for every ideal make factorisation unique?](#unique-factorisation): Unique factorisation, and why prime factors can be matched.
   - *Needs* [What is the value of a ring element at a point?](#ideal-points): Prime ideals.
   - *Needs* [What makes sure that a proper subgroup lies in a maximal one?](groups.md#subgroups): Zorn's lemma, there for subgroups. Here it gives a maximal counterexample.
   - *Leads to* [Which primes touch a given set of primes?](#spectrum): What else the prime ideals know about a ring.
   - *Leads to* [What does finite generation give?](#noetherian): For ideals with finitely many generators the same argument works.
   - *For the writer:* The wrong turn is to look for a counterexample among small ideals. Let the reader enlarge one instead. The proof that teaches most is ring.spec.separation: if $a$ and $b$ lie outside, both larger ideals hit the forbidden set, and so does the product. Write the two proofs side by side and mark the lines that agree.
10. **Why is factorisation unique on the sphere and not on the circle?** *(tangent)* **Exists:** `dev.ring.circle.sphere.one-minus-height`. 2 atoms.
   - *Answer:* With real coefficients the question on both is whether $1$ minus the height is prime. For the sphere it is. If splitting always stops, inverting a prime element cannot repair a failure. So one may invert it, and what remains is a ring of polynomials in two letters with one denominator. With complex coefficients circle and sphere exchange their roles.
   - *Opening:* Take polynomial functions with real coefficients. On the circle $x\cdot x=(1-y)(1+y)$, and these are two factorisations. On the sphere $x^2+y^2=(1-z)(1+z)$. Are these two as well?
   - *Afterwards the reader can* use an inverted prime element to prove that factorisation is unique
   - *Afterwards the reader can* explain why more numbers as coefficients can help or harm
   - *Needs* [Can unique factorisation be repaired by admitting denominators?](#unique-factorisation): The projection from a point of the circle, and what a denominator can repair.
   - *Needs* [Is it enough to look at the prime ideals?](#unique-factorisation): Factorisation is unique exactly if every nonzero prime ideal contains a prime element. With this, unique factorisation is shown here to be kept when one admits denominators.
   - *Needs* [Why does unique factorisation survive one more variable?](#polynomials): Polynomials in several letters factor uniquely.
   - *Leads to* [How is a twist measured?](topology.md#bundles): On the circle there is the Möbius strip, and on the sphere every real line bundle is trivial, while there are complex ones that are not. This fits the table, but it is a likeness and not a proof.
   - *For the writer:* The wrong turn is "more coefficients can only help", as they did for the circle. Say in one sentence that $x$ and $y$ on the circle are $\cos t$ and $\sin t$. The table with circle and sphere, real and complex, refutes it. Leave it empty at the beginning. The proof that teaches most is the one that brings divisibility back from the fractions. It also settles what the page on denominators left open. That splitting stops on the sphere needs a paragraph. Degrees add there because $x^2+y^2+z^2$ is prime among the polynomials.
11. **Which domains have elements that never finish factoring?** *(tangent)* 2 atoms.
   - *Answer:* For example the ring in which with $\sin t$ also $\sin\frac t2$, $\sin\frac t4$ and so on are admitted. There nothing is irreducible, and still any two elements have a greatest common divisor. Among the functions that are holomorphic on the plane and neither $0$ nor units, exactly those with infinitely many zeros have no factorisation. Where there is one, it is unique.
   - *Opening:* $\sin t=2\sin\frac t2\cos\frac t2=4\sin\frac t4\cos\frac t4\cos\frac t2$, and so on without end.
   - *Afterwards the reader can* tell apart the failure of existence and the failure of uniqueness
   - *Afterwards the reader can* decide by its zeros whether a function on the plane is a finite product
   - *Afterwards the reader can* give an ideal that needs infinitely many generators
   - *Needs* [What stands in the place of a missing divisor?](#unique-factorisation): An ideal has one generator if it has an even number of points on the circle.
   - *Needs* [How much of such a function decides all of it?](analysis.md#holomorphic): A function on the plane can be divided by $z-a$ if it vanishes at $a$. This is used for the ring of holomorphic functions.
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): Passing to the half angle winds the circle twice around itself. Each point then has two points above it, and this is why every number of zeros becomes even.
   - *For the writer:* Say which functions are allowed now, and that the first ring did not contain $\sin\frac t2$. The wrong turn is "then this ring is worse than the first one". Count zeros: three common zeros become six when the angle is halved, so a greatest common divisor that was missing appears. The picture is the circle wound twice over itself.

<a id="polynomials"></a>

### How does one tell whether a polynomial factors?

One rarely has to find the factors. A factor is a choice of roots that belong together, and it leaves traces in every place where the polynomial can be looked at. One can look at it modulo a prime, by the powers of a prime in its coefficients, by its values at whole numbers, or beside a second polynomial. Remainders modulo primes are not enough for all polynomials, since $X^4+1$ factors modulo every prime and does not factor over the rational numbers. The values at whole numbers always decide in the end, but by a long search. Over a finite field linear algebra counts the factors exactly, and over any field one can say when $X^n-a$ factors.

*What belongs here.* A reading belongs if it asks what can be known about the factors of a polynomial from its coefficients. How to make a field with a root belongs with quotients and field extensions, where real roots lie belongs with real roots, and the symmetries of the roots belong with Galois theory.

1. **Which roots belong together?** **Exists:** `dev.ring.factoring.quartic.which-pairs`. 3 atoms.
   - *Answer:* Over the complex numbers a polynomial is a constant times a product of lines, one for each root, and a root may be repeated. A factor with rational coefficients is a choice of some of these lines whose product has rational coefficients. For $X^4+c$ one can compare coefficients. Over every field only two cases allow a factorisation.
   - *Opening:* $X^4+4$ has no real root, and yet it is $(X^2-2X+2)(X^2+2X+2)$. Does $X^4+1$ split over the rational numbers, too?
   - *Afterwards the reader can* decide over a given field whether $X^4+c$ factors, and give a factorisation
   - *Afterwards the reader can* say why a missing root proves irreducibility in degree two and three and not in degree four
   - *Afterwards the reader can* read a factorisation as a grouping of the roots
   - *Needs* [How does one adjoin a root?](#kill): Larger fields, and that a root splits off a line.
   - *Needs* [What is a prime, and what is only irreducible?](#unique-factorisation): Irreducible means that it cannot be split into two nonunits. A function on the circle was split there by pairing its zeros.
   - *Leads to* [Can fractions help to factor an integer polynomial?](#polynomials): The factors of $X^4+4$ have whole coefficients. Was that luck?
   - *Leads to* [What do all eighth roots of unity look like at once?](fields.md#galois): The field generated by the roots of $X^4 + 1$ has four automorphisms. They form a group with three subgroups of two elements. Each of these moves the four roots in two pairs, and so one gets the three pairings.
   - *For the writer:* The wrong turn is "no root, so no factor". Let the reader draw the roots of $X^4+4$ and of $X^4+1$, two squares, and join them in pairs in three ways. For $X^4+1$ the pairings need $\sqrt2$, $\sqrt{-2}$ and $\sqrt{-1}$. For $X^4+4$ one of them needs nothing. That these are the only cases is the proof to write out. Say that a complex polynomial is a product of lines and that this is used, not proved. End with the question which coefficients one admits.
2. **Can fractions help to factor an integer polynomial?** **Exists:** `dev.ring.content.descend.hidden-six`. 5 atoms.
   - *Answer:* No. If a polynomial with whole coefficients is a product of two with rational coefficients, one can move a rational number from one factor to the other, and then both have whole coefficients. The reason is Gauss's lemma. It holds over every ring with unique factorisation, and if elements can be split into irreducible ones at all, it holds only there.
   - *Opening:* Choose a rational polynomial whose product with $\frac X2+\frac13$ has whole coefficients. Whatever you chose, its own coefficients are whole numbers and all are divisible by $6$. How can one know that? And what does it say about factors?
   - *Afterwards the reader can* turn a rational factorisation into one with whole coefficients
   - *Afterwards the reader can* show that a rational root of an integer polynomial with leading coefficient $1$ is a whole number
   - *Afterwards the reader can* find two primitive polynomials with a product that is not primitive, starting from an irreducible element that is not prime
   - *Needs* [What is a prime, and what is only irreducible?](#unique-factorisation): An irreducible element need not be prime.
   - *Needs* [Which maps leave a quotient, and which ideals does it have?](#kill): Coefficients can be reduced modulo a prime element.
   - *Helped by* [When does a greatest common divisor exist?](#unique-factorisation): The content is a greatest common divisor.
   - *Leads to* [Why does unique factorisation survive one more variable?](#polynomials): With Gauss's lemma one can see all primes among the polynomials.
   - *Leads to* [What is an integral element?](#integral): Which numbers are roots of integer polynomials with leading coefficient $1$?
   - *For the writer:* The wrong turn is "clear the denominators and divide them out again". One gets $Nf=gh$, and a prime factor of $N$ might divide the product and neither factor. Among the numbers $a+b\sqrt{-5}$ this happens, with the numbers that break unique factorisation there. The proof looks at the coefficients modulo $p$. They form a ring without zero divisors, so a product is $0$ only if a factor is. Define the words content and primitive on this page.
3. **Why does unique factorisation survive one more variable?** **Exists:** `dev.ring.content.inheritance.two-kinds`. 5 atoms.
   - *Answer:* Because there are only two kinds of primes. A prime element of $R$ stays prime in $R[X]$ by Gauss's lemma. A primitive polynomial of positive degree that does not factor over the field of fractions is prime, because over a field there is division with remainder. So the field does the work, and Gauss's lemma brings the result back.
   - *Opening:* $2$ and $X$ have no common factor among the polynomials with whole coefficients. But $2f+Xg=1$ is impossible, since the constant term on the left is even. So the usual proof of unique factorisation fails. Does the theorem?
   - *Afterwards the reader can* factor a polynomial completely over the integers and over the rational numbers, and say what differs
   - *Afterwards the reader can* show that polynomials in several letters over a field factor in one way
   - *Afterwards the reader can* say where the proof uses the field of fractions
   - *Needs* [Can fractions help to factor an integer polynomial?](#polynomials): Gauss's lemma, and that a primitive factor leaves a quotient with coefficients in the ring.
   - *Needs* [How does one adjoin a root?](#kill): Over a field, polynomials have division with remainder.
   - *Needs* [Why does one generator for every ideal make factorisation unique?](#unique-factorisation): One generator for every ideal gives unique factorisation, so polynomials over a field factor in one way.
   - *Helped by* [When does a greatest common divisor exist?](#unique-factorisation): Two elements can be without a common factor although no combination of them is $1$.
   - *Leads to* [Which primes touch a given set of primes?](#spectrum): What do all prime ideals of $\mathbb Z[X]$ look like together?
   - *Leads to* [How does one count a meeting point?](geometry.md#bezout): A curve falls into pieces when its equation factors, and the pieces are determined because the factorisation is unique.
   - *For the writer:* The wrong turn is to repeat the proof for the integers with "divide by the leading coefficient", which stops at $X$ divided by $2$. Working over the rational numbers instead loses the primes $2$ and $3$ in $6X^2+30X+36=2\cdot3\,(X+2)(X+3)$. Use this polynomial throughout. Draw the primes as vertical lines and the primitive irreducible polynomials as horizontal curves.
4. **Can the values at a few whole numbers decide?** **Exists:** `dev.ring.factoring.prime-digits.read-the-digits`. 3 atoms.
   - *Answer:* Yes. The value of a factor divides the value of the polynomial, and few values determine a factor, so a finite search decides. Often much less is enough. More than $2n$ prime values prove that a polynomial of degree $n$ is irreducible, and one prime value does it if all roots are far away from the place.
   - *Opening:* Take any prime number with at least two digits, say $2027$, and read the digits as coefficients, $2X^3+2X+7$. It does not factor over the integers, whichever prime you took.
   - *Afterwards the reader can* prove that $X^2+X+41$ is irreducible from five values
   - *Afterwards the reader can* carry out the finite search for a polynomial of degree four
   - *Afterwards the reader can* say why a prime value alone proves nothing, and why the digits of a prime do
   - *Needs* [Do its values determine a polynomial?](#polynomial-choices): A polynomial of degree at most $d$ is determined by $d+1$ values.
   - *Needs* [Can fractions help to factor an integer polynomial?](#polynomials): It is enough to look for factors with whole coefficients.
   - *Needs* [Which roots belong together?](#polynomials): A factor is a constant times a product of lines, for some of the complex roots.
   - *Leads to* [Do the primes that end in 7 ever stop?](numbers.md#primes-first): Which polynomials have infinitely many prime values? For some of the form $aX+b$ there is a short proof. For $X^2+1$ nobody knows.
   - *Leads to* [What do the remainders of a polynomial say about its factors?](#polynomials): The search is long. Is there a faster way for most polynomials?
   - *For the writer:* The wrong turn is "a prime value cannot come from a product". $(X-1)(X-5)$ has the values $5,-3,-3,5$ at $0,2,4,6$. A factor may be $\pm1$ just there, and the question becomes how often this can happen. The picture is the complex plane with the left half, a disc of radius less than $4$ and the number $10$ far outside. The page does base $10$ only, where every root that is not in the left half has $|\alpha|<4$. The finite search comes last, for $X^4-X^2+1$. Its values at $-1,0,1$ are all $1$, so up to the sign there are only four candidates. Any whole numbers may be used. Say that the search always ends and is hopeless for large degrees. The problem x.ring.factoring.values belongs here.
5. **What do the remainders of a polynomial say about its factors?** **Exists:** `dev.ring.factoring.degree-patterns.two-witnesses`. 2 atoms.
   - *Answer:* If a prime does not divide the leading coefficient, every factor leaves a factor of the same degree modulo the prime. So each prime allows some degrees and forbids others, and several primes together can forbid all. But a prime never proves that a factor exists, and for $X^4+1$ all primes together forbid nothing that matters.
   - *Opening:* Modulo $2$ the polynomial $X^4+X^3+X+2$ is $X$ times an irreducible cubic. Modulo $3$ it is a product of two irreducible quadratics. It factors both times, and just for this reason it does not factor over the rational numbers. How?
   - *Afterwards the reader can* prove irreducibility from the factorisations modulo two primes
   - *Afterwards the reader can* say what goes wrong if the prime divides the leading coefficient
   - *Afterwards the reader can* show that $X^4+1$ and $X^4-X^2+1$ factor modulo every prime
   - *Needs* [Can fractions help to factor an integer polynomial?](#polynomials): A rational factor can be taken with whole coefficients.
   - *Needs* [Which roots belong together?](#polynomials): The three pairings of the roots of $X^4+1$, and that it does not factor over the rational numbers.
   - *Needs* [How does one adjoin a root?](#kill): The remainders modulo an irreducible polynomial form a field.
   - *Needs* [When is the power of a sum the sum of the powers?](#first-rings): In characteristic $p$ the $p$th power of a sum is the sum of the $p$th powers.
   - *Needs* [Do its values determine a polynomial?](#polynomial-choices): A polynomial over a field has at most as many roots as its degree.
   - *Needs* [Why does one generator for every ideal make factorisation unique?](#unique-factorisation): Polynomials over a field factor in one way.
   - *Leads to* [What if a prime divides almost all coefficients?](#polynomials): And if the prime divides nearly all coefficients?
   - *Leads to* [What does the group of an equation know about its factors modulo a prime?](numbers.md#frobenius): If the leading coefficient is $1$ and no factor is repeated modulo the prime, the degrees are the lengths of the cycles of a permutation of the roots.
   - *Leads to* [Can one count the factors modulo a prime before finding any?](#polynomials): How does one find the factors modulo a prime?
   - *For the writer:* The wrong turn is "with enough primes every polynomial can be settled". Draw a row for each prime with the degrees $0$ to $4$ and fill the allowed ones. The columns that are filled in every row remain. For $X^4+1$ the column $2$ stays filled for ever. The polynomial of the opening is irreducible modulo $11$, so one prime would do. For $X^4+8X+12$ no prime does it alone, by a theorem on its group, and the primes $5$ and $17$ do it together. Show with $(2X+1)(X+1)$ modulo $2$ what happens if the prime divides the leading coefficient. The proof that teaches most has one reason for all odd primes: every odd square is one more than a multiple of $8$. The first page then gives that one of $-1$, $2$, $-2$ is always a square. The problem x.ring.factoring.twelve belongs here.
6. **What if a prime divides almost all coefficients?** **Exists:** `dev.ring.factoring.one-edge.a-tilted-line`. 4 atoms.
   - *Answer:* Then the remainder modulo the prime says little, but the powers of the prime in the coefficients still speak. Draw them as heights over the places $0,\dots,n$. Let the constant term not be $0$. If no height lies below the line from the first to the last, and the line meets no whole point between its ends, the polynomial does not factor over the rational numbers.
   - *Opening:* $X^4+4$ factors, but $X^3+4$, $X^5+4$ and $X^7+4$ do not. The prime $2$ knows it, although modulo $2$ all of them are only powers of $X$. What does it know?
   - *Afterwards the reader can* find a prime for which the drawing proves that a polynomial does not factor
   - *Afterwards the reader can* write down irreducible polynomials of every degree
   - *Afterwards the reader can* prove that the polynomial $X^n-Y^m$ is irreducible over a field exactly if $m$ and $n$ are coprime
   - *Needs* [Can fractions help to factor an integer polynomial?](#polynomials): Gauss's lemma for one prime, which this page tilts.
   - *Needs* [What do the remainders of a polynomial say about its factors?](#polynomials): What a prime says if it does not divide the leading coefficient.
   - *Needs* [When is the power of a sum the sum of the powers?](#first-rings): A prime $p$ divides the binomial coefficients between the first and the last in its row.
   - *Leads to* [When does a power minus a number factor?](#polynomials): For which $n$ and $a$ does $X^n-a$ factor?
   - *Leads to* [Where are the zeros?](numbers.md#padic-analysis): The slopes are the sizes of the roots, for a size that counts the powers of a prime.
   - *For the writer:* The wrong turn is "a whole point on the line means a factor". $X^6-4$ and $X^6+4$ have the same drawing, and only the first factors. A whole point only leaves room. $X^6+4$ is irreducible, since the drawing leaves only two cubics, and a real cubic has a root. Prove Eisenstein's criterion for whole numbers first, by reduction, where $gh=aX^n$ forces both constant terms to be divisible by $p$. It says nothing about $X^3+4$. Then let the reader draw the heights and push a line up from below until it touches. Draw also the two factors of $X^4+4$. Each takes half of the line. Write the table of the products $b_ic_j$, first for a flat line, and then tilt it. Call the exponent of $p$ a height and speak of $\mathbb Q$. The general field stays behind a link, and only the exponent of $Y$ is used once more. The sum $1+X+\dots+X^{p-1}$ comes last, as a drawing that says nothing until one moves it. The problem x.ring.factoring.exponential belongs here.
7. **When does a power minus a number factor?** *(tangent)* **Exists:** `dev.ring.factoring.capelli.minus-four`. 1 atoms.
   - *Answer:* For two reasons that one can see, and for no other. Either $a$ is a $q$th power for a prime $q$ that divides $n$, or $4$ divides $n$ and $a$ is $-4$ times a fourth power. This holds over every field.
   - *Opening:* Among the polynomials $X+4$, $X^2+4$, $X^3+4$ and so on, exactly each fourth one factors over the rational numbers. The identity that splits $X^4+4$ splits them all.
   - *Afterwards the reader can* decide for which $n$ the polynomials $X^n-64$ and $X^n+64$ factor
   - *Afterwards the reader can* say where the number $-4$ comes from
   - *Afterwards the reader can* prove for an odd prime $q$ that a root of $X^q-a$ is no $q$th power in the field that it generates, if $a$ is none in the given field
   - *Needs* [Which roots belong together?](#polynomials): The identity for the fourth power.
   - *Needs* [How does one adjoin a root?](#kill): The field that a root generates, with its basis.
   - *Needs* [How is one basis exchanged for another?](linear.md#dimension): Bases of vector spaces.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The determinant of a product is the product of the determinants.
   - *Helped by* [What if a prime divides almost all coefficients?](#polynomials): Many cases follow from the drawing alone.
   - *Leads to* [Which extensions are made of $n$th roots?](fields.md#kummer): Which fields come from adjoining an $n$th root?
   - *Leads to* [How do degrees multiply?](fields.md#adjoin): The table of the products of powers at the end of the proof is a general rule about degrees.
   - *For the writer:* The exponent $4$ is settled by the first page, and so is the wrong turn "check that $a$ is not a power". So begin with $X^9-2$ and take the root in two steps, $\beta^3=2$ and then $\alpha^3=\beta$. The new wrong turn is "if $a$ is no power, its root is none in the larger field". But $2i=(1+i)^2$, with $a=-4$. If the square root $\beta$ of $a$ is a square $(x+y\beta)^2$, then $a=-4x^4$, and so $-4$ is found and not guessed. For odd primes the determinant of the multiplication by $\beta$ decides. Say early that the theorem has to be proved for all fields at once, because the proof changes the field. This is the hardest page of the inquiry. The problem x.ring.factoring.sixty-four belongs here, and also the question why $\sqrt[3]4$ is a square in the field that it generates.
8. **Do two polynomials share a root, if nobody can find the roots?** **Exists:** `dev.ring.roots.resultant.nobody-finds-them`. 6 atoms.
   - *Answer:* Division with remainder tells. It finds the greatest common divisor with the given coefficients, and this does not change in any larger field. For two polynomials with whole coefficients one number, the resultant, says modulo which primes they meet, apart from the primes that divide a leading coefficient.
   - *Opening:* Let $r$ be the real number with $r^3=r+1$, about $1.3247$. Then also $r^5=r^4+1$. The equation $X^3=X+1$ has two more roots, which are not real. They satisfy the second equation too, and nobody has to test it.
   - *Afterwards the reader can* find a common factor without finding a root
   - *Afterwards the reader can* show that all roots of an irreducible polynomial satisfy the same equations over the given field
   - *Afterwards the reader can* find all primes $p$ for which two given polynomials with leading coefficient $1$ have a common root in some field that contains $\mathbb F_p$
   - *Needs* [How does one adjoin a root?](#kill): Division with remainder, two polynomials without a common factor have a combination equal to $1$, and every polynomial of positive degree has a root in some larger field.
   - *Needs* [What does a determinant say where one cannot divide?](linear.md#determinant): A matrix times its adjugate is the determinant times the unit matrix.
   - *Helped by* [What do the remainders of a polynomial say about its factors?](#polynomials): Reducing coefficients modulo a prime.
   - *Leads to* [How does one count a meeting point?](geometry.md#bezout): With polynomials in $Y$ as coefficients the resultant finds the points where two curves meet.
   - *Leads to* [What does the derivative detect?](fields.md#separable): What do a polynomial and its derivative have in common?
   - *For the writer:* The wrong turn is "in a larger field the two may get a new common factor". They get new factors, but the equation $uf+vg=1$ stays true wherever one goes. Over the integers there may be another number in the place of $1$. For $X^2+1$ and $X^3-X-1$ it is $5$, and modulo $5$ both have the root $2$. Say why a second method is needed at all: repeated division answers for one field at a time, and the determinant for all primes at once. Show the matrix of $(u,v)\mapsto uf+vg$ once with whole numbers and once modulo $5$, where its rank drops.
9. **Can one see that a factor occurs twice without finding it?** **Exists:** `dev.ring.multiple.remove.nobody-looked`. 6 atoms.
   - *Answer:* Yes. Compare the polynomial with its derivative. A factor that occurs twice divides both. In characteristic $0$ the quotient by the greatest common divisor contains each irreducible factor once. Over a finite field some factors can disappear. Divide the common divisor by the factors that were found, as often as possible. What is left is a $p$th power, and one can take the root.
   - *Opening:* For $X^5-X^4-3X^3+X^2+3X+1$ repeated division with remainder, begun with the polynomial and its derivative, finds $X^2-X-1$. So the golden ratio is a double root, and nobody has looked for a root. For whole numbers no fast way to find a square factor is known.
   - *Afterwards the reader can* make a polynomial free of repeated factors over the rational numbers and over a finite field
   - *Afterwards the reader can* find for which rational $q$ the polynomial $X^3-3X+q$ has a double root
   - *Afterwards the reader can* give a field and an irreducible polynomial over it that has a double root in a larger field
   - *Needs* [Do two polynomials share a root, if nobody can find the roots?](#polynomials): A common divisor can be found without roots, and does not change in larger fields.
   - *Needs* [When is the power of a sum the sum of the powers?](#first-rings): In characteristic $p$ the $p$th power of a sum is the sum of the $p$th powers.
   - *Leads to* [What does the derivative detect?](fields.md#separable): What happens over fields in which not every element is a $p$th power?
   - *Leads to* [Why is Fermat's equation easy for polynomials?](#real-roots): Counting what $f$ and $f'$ have in common proves Fermat's theorem for polynomials.
   - *Leads to* [Can one count the factors modulo a prime before finding any?](#polynomials): Without repeated factors one can count the factors.
   - *For the writer:* The wrong turn is "only constants have the derivative $0$, so dividing by the common divisor always works". For $X^2+1$ over $\mathbb F_2$ the common divisor is everything, and what remains is $1$. The place where it fails is the factor $m$ in $m(X-a)^{m-1}$. The derivative is defined by its rule here, without limits. The picture is a real graph that touches the axis. State the characteristic in each sentence of this page.
10. **Can X itself be a product?** *(tangent)* **Exists:** `dev.ring.factoring.x-itself.two-sheets`. 4 atoms.
   - *Answer:* Over a ring without zero divisors it cannot, since degrees add. Over a commutative ring that is not $0$, $X$ is irreducible exactly if the ring does not split into two rings, and prime exactly if there are no zero divisors.
   - *Opening:* Modulo $6$ we have $(3X+4)(4X+3)=X$, and neither factor is a unit. The simplest polynomial there is comes apart.
   - *Afterwards the reader can* factor $X$ over $\mathbb Z/n$ if $n$ has two different prime factors
   - *Afterwards the reader can* find in a factorisation of $X$ an element that is its own square
   - *Afterwards the reader can* say which facts about degrees need a ring without zero divisors
   - *Needs* [What inside a ring shows that it is a product?](#split-ring): An element that is its own square splits the ring.
   - *Needs* [Can fractions help to factor an integer polynomial?](#polynomials): Factorisations over a domain, for contrast.
   - *Leads to* [What does a finite commutative ring fall into?](#split-ring): Into how many pieces does a finite ring fall?
   - *For the writer:* The wrong turn is "one plus one is not one, so compare degrees". It fails at the product of the leading coefficients, $3\cdot4=0$. The second wrong turn is "then all is well if the ring does not split". Modulo $4$ one has $X^2=(X+2)^2$, so factorisation is not unique there. Draw two sheets, modulo $2$ and modulo $3$. On each sheet one of the factors is $X$ and the other is $1$.
11. **Can one count the factors modulo a prime before finding any?** **Exists:** `dev.ring.factoring.count.five-equations`. 3 atoms.
   - *Answer:* Yes, if no factor is repeated. The remainders modulo $f$ form a vector space, and those with $a^p=a$ form a subspace whose dimension is the number of irreducible factors. An element of it that is not constant splits $f$. For $X^n-1$ one only has to count the orbits of a multiplication.
   - *Opening:* Neither $X^5+X^2+1$ nor $X^5+X+1$ has a root modulo $2$. One of them is irreducible and the other is a product. Five linear equations with five unknowns tell which, and for degree $50$ there are only fifty.
   - *Afterwards the reader can* decide by the derivative and by the rank of a matrix whether a polynomial over $\mathbb F_p$ is irreducible
   - *Afterwards the reader can* split a polynomial with an element that satisfies $a^p=a$
   - *Afterwards the reader can* find the number and the degrees of the irreducible factors of $X^n-1$ over $\mathbb F_p$
   - *Needs* [Can one see that a factor occurs twice without finding it?](#polynomials): How to get rid of repeated factors, and how the derivative shows that there are none.
   - *Needs* [What do many coprime ideals give?](#split-ring): Coprime factors make the ring of remainders a product.
   - *Needs* [What does equal dimension buy?](linear.md#dimension): The dimension of the solutions of linear equations.
   - *Needs* [How does one adjoin a root?](#kill): The remainders modulo an irreducible polynomial form a field.
   - *Needs* [When is the power of a sum the sum of the powers?](#first-rings): In characteristic $p$ the $p$th power of a sum is the sum of the $p$th powers.
   - *Needs* [Do its values determine a polynomial?](#polynomial-choices): The equation $a^p=a$ has at most $p$ solutions in a field.
   - *Helped by* [What do the remainders of a polynomial say about its factors?](#polynomials): Factorisations modulo several primes are what one needs there.
   - *Leads to* [What do the orbits of Frobenius count?](fields.md#finite-fields): What else do the orbits of the $q$th power count?
   - *Leads to* [When does a factorisation lift?](#completion): From a factorisation into coprime factors modulo $p$ one gets one modulo every power of $p$. This is how factors over the integers are found in practice.
   - *Leads to* [How does a code correct an error?](groups.md#dimension-subgroups): Modulo $2$, the multiples of $X^3+X+1$ among the remainders modulo $X^7-1$ form a code that corrects one error.
   - *For the writer:* The wrong turn is "$a^p=a$ holds for all $a$, by Fermat". It holds for the remainders modulo $p$. In a larger field the equation still has only $p$ solutions, and this is what counts. Write the page for $\mathbb F_p$ and leave larger finite fields to the atom. Say that for degree five one trial division would do, and that trials grow fast with the degree. Draw the ring as boxes of different sizes with the same small line in each. Work through both polynomials of the opening, and look at the derivative first, since $X^2$ modulo $2$ would be counted as one factor. For $X^7-1$ modulo $2$ let the reader follow $1,2,4$ and $3,6,5$ with a finger before the theorem is stated. The problem x.ring.factoring.one-piece belongs here, and it ends at an open question.
12. **How does one check a factorisation in many variables without multiplying out?** *(tangent)* **Exists:** `dev.ring.poly.grid.put-in-numbers`. 3 atoms.
   - *Answer:* One puts in random numbers. Over a field a polynomial of total degree $d$ that is not $0$ has at most $d|S|^{n-1}$ zeros in a grid $S^n$. So an error stays hidden with probability at most $d/|S|$. If $S$ is infinite and a polynomial vanishes on all of $S^n$, it is $0$.
   - *Opening:* Somebody claims that $F=GH$, for polynomials in three variables with rational coefficients, given by long formulas full of brackets. $F$ and $GH$ have total degree at most $100$. Choose three independent random whole numbers from $1$ to $10000$ and calculate once. If the claim is false, this shows it with probability at least $0.99$.
   - *Afterwards the reader can* bound the probability that a false identity passes a random test
   - *Afterwards the reader can* prove an identity between polynomials from its values on an infinite grid
   - *Afterwards the reader can* say why infinitely many zeros are not enough in two variables
   - *Needs* [Do its values determine a polynomial?](#polynomial-choices): In one variable a polynomial has at most as many roots as its degree.
   - *Helped by* [Can the values at a few whole numbers decide?](#polynomials): Values that decide, in one variable.
   - *Leads to* [How can one test with chance?](computation.md#coins-help): Is chance necessary here? For polynomials given by formulas nobody knows a fast method without it.
   - *For the writer:* The wrong turn is "infinitely many zeros are enough, as in one variable". $XY$ vanishes on two lines. What is needed is a grid. Over $\mathbb F_p$ even all points are not enough, as $X^p-X$ shows. The proof goes one variable at a time and is short. End with a use inside mathematics: $\det(AB)=\det A\det B$ holds over every commutative ring if it holds for matrices of whole numbers, because it is one identity between polynomials with whole coefficients.

<a id="gaussian"></a>

### What becomes of the prime numbers among the Gaussian integers?

Modulo $p$ the Gaussian integers are a field, two copies of a field, or a ring with an element other than $0$ whose square is $0$. The number of solutions of $a^2=-1$ modulo $p$ decides which, for it is none, two or one. A prime number that is $3$ modulo $4$ stays prime and gives the plane no new direction. The number $2$ gives an eighth of a turn. Every prime number that is $1$ modulo $4$ gives an angle of its own, and no combination of such angles with whole coefficients, not all $0$, is a rational part of a turn. The factors and the angles rest on division with remainder. Among the rings with a square root of a negative number that are met here, only five have it.

*What belongs here.* A reading belongs if it asks what the prime numbers, the remainders or the division become when a square root of a negative number is admitted, and answers with numbers and not with ideals or class groups. The table of the primes and the number 1105 are on the page about whole numbers in larger fields. How many ways there are to write a number as a sum of two squares belongs with sums of squares, and how ideals factor belongs with ideals.

1. **Which primes stay prime?** 7 atoms.
   - *Answer:* Those that leave the remainder $3$ modulo $4$. Admit $i$ and calculate modulo $p$. If no ordinary number has the square $-1$, one can divide by everything except $0$, and $p$ is prime. If there is such a number $a$, then $p$ divides the product of $a+i$ and $a-i$ and neither factor, so $p$ is not prime. To get a factor of $p$ from this one needs more. Here it is one generator for the ideal of $p$ and $a+i$, and division with remainder finds it.
   - *Opening:* Calculate with $a+bi$ modulo $3$. There are nine numbers, and one can divide by each except $0$. Modulo $5$ there are twenty-five, and $(2+i)(2-i)=0$. Modulo $2$ there are four, and $(1+i)^2=0$. Three small primes, and three kinds of arithmetic. Only modulo $3$ can a product of two numbers other than $0$ never be $0$, and this is what it means that $3$ stays prime. Which kind does $7$ give?
   - *Afterwards the reader can* decide what kind of ring $\mathbb Z[i]/(p)$ is and count its units
   - *Afterwards the reader can* write a prime number that is $1$ modulo $4$ as a sum of two squares, by one power of a nonsquare and Euclid's algorithm
   - *Afterwards the reader can* say which half of the argument fails for $\sqrt{-5}$
   - *Needs* [What is the value of a ring element at a point?](#ideal-points): Calculating modulo an ideal, and prime ideals.
   - *Needs* [Which pairs of remainders occur?](#split-ring): A ring can be a product of two others.
   - *Needs* [What is a prime, and what is only irreducible?](#unique-factorisation): Prime and irreducible are two different words.
   - *Needs* [Must one be able to divide in order to have one generator?](#unique-factorisation): Division with remainder gives one generator for every ideal.
   - *Needs* [When does a power return to 1?](numbers.md#division): When a power is $1$ modulo $p$.
   - *Needs* [Do its values determine a polynomial?](#polynomial-choices): A polynomial of degree $d$ has at most $d$ roots in a field.
   - *Helped by* [Why are the units modulo a prime cyclic?](groups.md#cyclic): The units of a finite field have one generator. Only the closing problem uses it.
   - *Helped by* [What becomes of a prime number when i is admitted?](numbers.md#whole-numbers): The same table by another way, with the nearest grid point. This page can be read without it.
   - *Helped by* [How does one adjoin a root?](#kill): The ring $\mathbb Z[i]/(p)$ is the ring of polynomials with coefficients modulo $p$, taken modulo $X^2+1$. A margin note.
   - *Leads to* [What does the $p$-th power do to a Gaussian integer?](#gaussian): Modulo $7$ the number $i$ is no ordinary number. What do ordinary calculations know about it?
   - *Leads to* [What is left if a Gaussian integer is set to zero?](#gaussian): Modulo $5$ the number $i$ is not an ordinary number. And modulo $2+i$?
   - *Leads to* [Which prime numbers have the form $x^2+2y^2$?](#gaussian): The same step from a root to a factor works for other square roots.
   - *Leads to* [Why is there one field for every prime power?](fields.md#finite-fields): Fields with $9$ and $49$ elements have appeared. Is there one with $25$?
   - *Leads to* [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers): Among the numbers $a+b\sqrt{-5}$ the number $3$ is not prime, and no number has the norm $3$. What are its factors?
   - *For the writer:* The wrong turn is "$5$ is not prime any more, so it has a factor". The first half needs only a product. In general one knows that $p$ divides $(a+i)(a-i)$ and neither factor. Among the numbers $a+b\sqrt{-5}$ the number $3$ divides $(1+\sqrt{-5})(1-\sqrt{-5})=6$ and neither factor, and yet $3$ cannot be split, because $a^2+5b^2=3$ has no solution. So the page has two halves, a calculation with remainders and a generator, and it should say where the second begins. Order: the three small tables of products, the three worlds with proof, the root of $-1$ as a recipe, the generator, the number 1009, $\sqrt{-5}$. Prove in three lines, with a picture, that the nearest grid point gives division with remainder, since no need contains it. The recipe is that some $c$ has $c^{(p-1)/2}\equiv-1$, because not all $p-1$ numbers can be roots of $X^{(p-1)/2}-1$, and then $a=c^{(p-1)/4}$. For $p=1009$ take $c=11$, which gives $a=469$, and Euclid's algorithm ends after three divisions with $28^2+15^2$. The atom on roots and generators speaks of all rings of numbers $x+y\theta$. Write the page for $i$ and $\sqrt{-5}$, and leave the general case to the page on primes of the form $x^2+2y^2$. Close with x.ring.gauss.cyclic-units. Do not repeat the page about whole numbers in larger fields. A reader who knows its table gets a second reason for it here.
2. **What does the $p$-th power do to a Gaussian integer?** 3 atoms.
   - *Answer:* Modulo an odd prime number $p$ it does nothing if $p$ is $1$ modulo $4$, and it reflects $x+yi$ to $x-yi$ if $p$ is $3$ modulo $4$. So a reflection of the plane is, modulo $7$, a power. And one power of $1+i$, calculated in two ways, tells for which $p$ the number $2$ is a square.
   - *Opening:* $(2+i)^7=-278-29i$. Modulo $7$ this is $2-i$. Try another number, for example $(1+3i)^7$. Do you always get the mirror image? Modulo $5$ the fifth power gives the number itself. How can a power know what is above and what is below?
   - *Afterwards the reader can* calculate a large power of a Gaussian integer modulo $p$ in one line
   - *Afterwards the reader can* decide whether $2$ is a square modulo $p$, with proof
   - *Afterwards the reader can* count the solutions of $x^2+y^2=c$ modulo a prime number that is $3$ modulo $4$
   - *Needs* [Which primes stay prime?](#gaussian): The three kinds of arithmetic modulo $p$, and Euler's criterion for squares.
   - *Needs* [When is the power of a sum the sum of the powers?](#first-rings): Modulo $p$ the $p$-th power of a sum is the sum of the $p$-th powers.
   - *Needs* [When does a power return to 1?](numbers.md#division): An ordinary number is its own $p$-th power modulo $p$.
   - *Leads to* [How does one see the law of quadratic reciprocity?](numbers.md#reciprocity): The question for $2$ is answered. And for $3$, for $5$?
   - *Leads to* [What is the Frobenius element of a prime?](numbers.md#frobenius): The $p$-th power picks one of the two symmetries of the numbers $a+bi$. Other fields have more symmetries.
   - *Leads to* [Why are the fibres of an orbit map cosets?](groups.md#fibres): Every circle $x^2+y^2=c$ with $c\ne0$ modulo $7$ has eight points. The norm takes all six values, and a map of groups takes each of its values equally often.
   - *For the writer:* The wrong turn is "by Fermat $z^p$ is $z$". The proof that adds $1$ again and again goes from $1$ to $2$ to $3$ and never reaches $i$. What one knows is $(x+yi)^p\equiv x+y\,i^p$, so everything depends on $i^p$. The second half is the best part of the page. The square of $1+i$ is $2i$, so $(1+i)^p$ contains $2^{(p-1)/2}$, and the first half says what $(1+i)^p$ is. Do $p=7$ and $p=5$ with numbers before the general case. The factor $1+i$ may be cancelled because $(1+i)(1-i)=2$ is invertible modulo the odd number $p$. Recall Euler's criterion from the first page in one sentence. The picture is the forty-nine points modulo $7$ with arrows from $z$ to $z^7$, which is a reflection, and beside it the twenty-five points modulo $5$, all at rest. The closing problem is x.ring.gauss.count-by-power. Its solution uses that a polynomial of degree $d$ has at most $d$ roots in a field.
3. **What is left if a Gaussian integer is set to zero?** 3 atoms.
   - *Answer:* As many classes as the norm says, so $a^2+b^2$ classes if $a+bi$ is not $0$. If $a$ and $b$ have no common factor greater than $1$, then $i$ becomes an ordinary number and one gets the remainders modulo $a^2+b^2$. If they have one, $i$ stays a number of its own. The classes can be seen as a tiling of the grid.
   - *Opening:* Let $2+i$ be $0$. Then $i=-2$, so $-1=i^2=4$, so $5=0$. Every Gaussian integer is now one of $0,1,2,3,4$. Write $x-2y$ modulo $5$ into the square $(x,y)$ of a chessboard without edge. Now every cross of five squares contains each number once. What happens if one sets $5$ to $0$ instead, or $2+2i$?
   - *Afterwards the reader can* find the ordinary number that $i$ becomes modulo $a+bi$, or show that there is none
   - *Afterwards the reader can* count the classes modulo $a+bi$ without listing them
   - *Afterwards the reader can* tile the grid with diamonds of a given radius
   - *Needs* [Which primes stay prime?](#gaussian): Calculating with Gaussian integers modulo $5$.
   - *Needs* [Which maps leave a quotient, and which ideals does it have?](#kill): A ring map that sends $a+bi$ to $0$ is a map from the residue ring.
   - *Needs* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): The classes modulo $a+bi$ are translates of its multiples, and the numbers of classes multiply when one passes from a subgroup to a smaller one.
   - *Leads to* [Which rings with a square root of a negative number allow division?](#gaussian): Counting classes will show that some rings have no division at all.
   - *Leads to* [How much area does a lattice polygon have?](geometry.md#incidence): The square on $0$ and $a+bi$ has the area $a^2+b^2$. Is an area always a number of points?
   - *For the writer:* The wrong turn is "what is left are the remainders modulo the norm". The numbers $5$ and $3+4i$ both have the norm $25$. Setting $3+4i$ to zero leaves the remainders modulo $25$, with $i=18$. Setting $5$ to zero leaves twenty-five classes too, but adding $1$ five times gives $0$. The attempt breaks where one solves $a+bi=0$ for $i$, because $b$ must have an inverse. The count is the best proof here. It is not clear how to list the classes modulo $z$, but those modulo the ordinary number $z\bar z$ are easy to list. The numbers of classes multiply, and $z$ and $\bar z$ leave equally many. Write the count for all rings of numbers $x+y\theta$ at once, as in the atom, because the next page needs it for $\sqrt{-n}$. No earlier page has them, so say in three lines what $\theta$, $\bar\theta$ and the norm are. The picture is the plane tiled by crosses with one cross coloured and the tilted square on $0$ and $2+i$ drawn over it. The proof for the tiles needs one estimate with three cases, and the reader should do $r=1$ by hand first. Say why the five numbers stay different, which the map $x-2y$ shows. Close with the tile of thirteen points and $3+2i$, as a thing to do by hand.
4. **Which rings with a square root of a negative number allow division?** *(tangent)* 5 atoms.
   - *Answer:* Take the numbers $x+y\sqrt{-n}$, and for $n$ that is $3$ modulo $4$ also the finer grid with the middles of the rectangles. Exactly five of these rings allow division, with $n=1,2$ for the first kind and $n=3,7,11$ for the second. In these the open discs of radius $1$ around the grid points cover the plane. In all others not only the usual size fails, but every size with the values $0,1,2,\dots$
   - *Opening:* Among the numbers $a+b\sqrt{-3}$ one has $2\cdot2=(1+\sqrt{-3})(1-\sqrt{-3})$, two different factorisations of $4$. Draw a disc of radius $1$ without its edge around each of these numbers. The discs cover the plane except the middle of each rectangle. Put a point exactly there. What happens to the two factorisations?
   - *Afterwards the reader can* find the point of the plane that is farthest from a given grid
   - *Afterwards the reader can* prove for a given ring that no size with the values $0,1,2,\dots$ makes division possible
   - *Afterwards the reader can* decide when the middles of the rectangles may be added to a ring
   - *Needs* [What is left if a Gaussian integer is set to zero?](#gaussian): The number of classes modulo $z$ is the norm of $z$, for all rings of this kind.
   - *Needs* [Must one be able to divide in order to have one generator?](#unique-factorisation): Euclidean norms, and that an element of least size among those that are neither $0$ nor units leaves very few classes.
   - *Needs* [Why does one generator for every ideal make factorisation unique?](#unique-factorisation): Division gives unique factorisation.
   - *Leads to* [Which prime numbers have the form $x^2+2y^2$?](#gaussian): What is division good for in the five rings?
   - *Leads to* [How many classes of ideals are there?](numbers.md#ideals): Four of these rings have no division and still one generator for every ideal, those with the middles added for $n=19$, $43$, $67$ and $163$.
   - *Leads to* [How do factors decide an equation?](numbers.md#diophantine): Division for $\sqrt{-2}$ finds all solutions of $y^2+2=x^3$.
   - *For the writer:* Why discs? The quotient $\frac ba$ lies in the disc around $q$ exactly if $b-qa$ is smaller than $a$. In the opening the new point $w=\frac{1+\sqrt{-3}}2$ is a unit, since its sixth power is $1$, and $1+\sqrt{-3}=2w$. So the two factorisations have become one. The wrong turn is "so one always fills the holes". For $\sqrt{-5}$ the middle of the rectangle is $\frac{1+\sqrt{-5}}2$, and its square $-1+\frac12\sqrt{-5}$ is neither an old point nor a new one, so the new set is not closed under multiplication. For $\sqrt{-15}$ it is closed, and the finer grid still has holes. Draw the five grids with their discs, and these two. Write $\sqrt{-n}$ throughout, though the atoms use other letters. For the farthest point of the finer grid draw the triangle $0,1,w$ and its circle first, and then give the proof with the two rows. For the proof that no size works, count. A nonunit of least size, not $0$, would leave at most three classes, those of $0$, $1$ and $-1$. So its norm would be at most $3$, and there is no such element. This is the place to say what a size is. If sizes could be arbitrarily small positive numbers, there would be no least one. The ring of $\sqrt{-3}$ escapes this argument, since modulo $\sqrt{-3}$ there are three classes, and there the two factorisations of $4$ help. Admit that the discs and the count are two arguments whose lists happen to agree. The page on generators without division treats the finer grid for $n=19$. Mention it in one line. Say clearly that for roots of positive numbers the norm is no distance in this plane. Close with x.ring.quadratic.fill-the-middles.
5. **Which prime numbers have the form $x^2+2y^2$?** *(tangent)* 2 atoms.
   - *Answer:* Those for which $-2$ is a square modulo $p$. Apart from $2$ these are the prime numbers that leave the remainder $1$ or $3$ modulo $8$. The reason is the one for $x^2+y^2$. A root modulo $p$ gives an ideal, division gives this ideal one generator, and the generator has the norm $p$. So there are five such theorems, one for each ring with division. Without one generator the argument stops, and for $x^2+5y^2$ the answer is indeed another.
   - *Opening:* The prime numbers $2$, $3$, $11$, $17$, $19$ have the form $x^2+2y^2$, for example $19=1^2+2\cdot3^2$. The numbers $5$, $7$, $13$ have not. What do they have in common? And what about $1009$?
   - *Afterwards the reader can* decide for a given prime number whether it has one of the forms $x^2+y^2$, $x^2+2y^2$, $x^2+xy+y^2$, $x^2+xy+2y^2$, $x^2+xy+3y^2$
   - *Afterwards the reader can* find $x$ and $y$ from a root modulo $p$ with Euclid's algorithm
   - *Afterwards the reader can* say what is missing for $x^2+5y^2$
   - *Needs* [Which primes stay prime?](#gaussian): The step from a root to a factor, for $i$.
   - *Needs* [Which rings with a square root of a negative number allow division?](#gaussian): The five rings with division.
   - *Needs* [What does the $p$-th power do to a Gaussian integer?](#gaussian): For which $p$ the number $2$ is a square. With the answer for $-1$ this gives the rule modulo $8$ for $-2$.
   - *Helped by* [How does one see the law of quadratic reciprocity?](numbers.md#reciprocity): That $-7$ is a square modulo $p$ is a condition on the remainder of $p$ modulo $7$.
   - *Leads to* [What are the first cases?](numbers.md#binary-forms): The same rule for $x^2+2y^2$ by the older method, which makes a form smaller step by step.
   - *Leads to* [How do forms and ideals correspond?](numbers.md#binary-forms): Ideals that have no single generator belong to other forms.
   - *Leads to* [How does one see the law of quadratic reciprocity?](numbers.md#reciprocity): For which $p$ is $-7$ a square? One would like to read it off a remainder.
   - *For the writer:* Begin with the list and let the reader guess a rule modulo $8$. The wrong turn is that a root modulo $p$ is always enough. Modulo $3$ the number $1$ is a root of $X^2+5$, and $3$ is not $x^2+5y^2$. Go through the proof for $i$ again and see that only one place used more than two coordinates and conjugation, namely the generator. Do $1009$ with $\sqrt{-2}$ by hand. Here $-2$ is a square, and Euclid's algorithm gives $1009=19^2+2\cdot18^2$. The prime number $2$ and the forms with $xy$ need a word each, since for odd $p$ one completes the square. Close with x.ring.quadratic.seven. Its parts (a) and (b) use only this page. Part (c) uses the law of reciprocity and is for readers who know it.
6. **If one turns again and again by the angle of $a+bi$, does one ever look in the first direction again?** **Exists:** `dev.ring.gauss.directions.never-again`. 3 atoms.
   - *Answer:* Only if $a+bi$ lies on an axis or on a diagonal. Every prime number that is $1$ modulo $4$ brings an angle of its own. No combination of such angles with whole coefficients is a rational part of a turn, unless all coefficients are $0$. Together with an eighth of a turn these angles give every direction of a grid point, each in one way only.
   - *Opening:* Go one step forward and one to the left, as seen from where you look, and then look in the direction in which you went. Do this again and again. After eight times you look as at the beginning. Now go two steps forward and one to the left. How many times does it take, if it ever happens?
   - *Afterwards the reader can* write the direction of a grid point as an eighth of a turn and one exponent for each prime number
   - *Afterwards the reader can* decide whether a formula for $\frac\pi4$ with arctangents of fractions can exist, and prove by adding exponents which multiples of $\frac\pi4$ are possible
   - *Afterwards the reader can* prove that the angle of $a+bi$ is not a rational part of a turn
   - *Afterwards the reader can* multiply two right triangles with whole sides, and say when the product is no triangle
   - *Needs* [What becomes of a prime number when i is admitted?](numbers.md#whole-numbers): The list of the Gaussian primes, and that every Gaussian integer is a product of them in one way.
   - *Needs* [When do the powers of an element come back?](groups.md#order-of-element): The order of an element, and elements whose powers never come back.
   - *Helped by* [Which numbers deserve to be called whole?](numbers.md#whole-numbers): Rational cosines of rational parts of a turn. This settles one angle, and says nothing about two angles together.
   - *Leads to* [Can one walk to infinity on the Gaussian primes with steps of bounded length?](#gaussian): The directions of the primes are known one by one. How do the primes lie in the plane?
   - *Leads to* [Which triples are Pythagorean?](numbers.md#diophantine): The rational points of the circle were multiplied here. Can one also draw them, with lines through one point?
   - *Leads to* [In how many ways?](numbers.md#sums-squares): If at least two of the exponents at prime numbers are not $0$, changing the sign of one of them gives another way to write the same number as a sum of two squares.
   - *For the writer:* This is the heart of the inquiry. After $n$ times one looks in the direction of $(2+i)^n$, because angles add when complex numbers are multiplied. Recall this in the margin with a picture. The wrong turn is to calculate. The angle of $2+i$ is $26.565\ldots$ degrees, and after $27$ times one is less than $3$ degrees from the first direction. No decimal expansion can show that a multiple is never a full turn. So ask for an exact condition, that no power is a positive real number, and list the powers. Modulo $5$ they are $2+i$, $3+4i$, $2+i$, $3+4i$ and so on, because $(2+i)^2=4(2+i)-5$. So the imaginary part is never $0$. This settles one angle. Then ask about two. The angles of $2+i$ and $3+i$ do not close, and their sum is an eighth of a turn, since $3+i=(1+i)(2-i)$ contains the mirror image of the same prime. For $2+i$ and $3+2i$ one could still look modulo $5$, sending $i$ once to $2$ and once to $3$. Factors treat all primes at once. If a product is real, it equals its mirror image, and a prime on the left must stand on the right. Factors are needed anyway for the other half of the theorem, that every direction has such an expression. That a single angle closes only on an axis or a diagonal also follows from the rational cosines on the page about whole numbers, applied to the doubled angle. The page should say so and say what is new. Choose $2+i$, $3+2i$, $4+i$ for the first primes and say what another choice changes. The words free abelian group may stand in the margin. The picture has two halves, the eight rays of the powers of $1+i$ and forty rays of the powers of $2+i$, no two equal. Under it stands a table with one line each for $3$, $2$ and $5$, saying nothing, an eighth of a turn, and an angle for ever. Then the rational points of the circle in one paragraph without the full proof, as the directions with even exponents. Fix which leg is real. The triangle $3,4,5$ taken twice gives $-7+24i$, so $7,24,25$. Close with x.ring.gauss.arctangents. Exponents decide whether a sum is a multiple of $\frac\pi4$, and an estimate decides which multiple. Machin's formula is a problem on the page about whole numbers in larger fields, and here it is one line.
7. **Can one walk to infinity on the Gaussian primes with steps of bounded length?** *(tangent)* 4 atoms.
   - *Answer:* Starting at $1+i$, not with steps up to $\sqrt2$, up to $2$ or up to $\sqrt8$. A computer finds the whole island on which one stands. For steps of any bounded length and any starting point the question was open for more than sixty years. A proof dated September 2026 says that one cannot, and its theorem has been checked in the proof assistant Lean. This page proves much less. There are discs of every size without Gaussian primes, and it shows why this alone does not stop a walker.
   - *Opening:* Start at $1+i$ and step from one Gaussian prime to the next, never farther than $\sqrt2$. Up to turns and reflections the farthest point that you can reach is $11+4i$. With steps up to $2$ it is $42+17i$, with steps up to $\sqrt8$ it is $84+41i$. Does it always end? This was a famous open question.
   - *Afterwards the reader can* decide quickly whether a grid point is a Gaussian prime
   - *Afterwards the reader can* build a disc of given radius without Gaussian primes
   - *Afterwards the reader can* say why a hole stops a walker on a line and not in the plane
   - *Needs* [Which primes stay prime?](#gaussian): Which prime numbers stay prime. These are the primes on the axes, up to a unit.
   - *Needs* [What becomes of a prime number when i is admitted?](numbers.md#whole-numbers): The list of all Gaussian primes.
   - *Needs* [What do many coprime ideals give?](#split-ring): Several congruences can be solved together.
   - *Helped by* [How far is it to the next prime?](numbers.md#primes-first): On the number line there are gaps of every length.
   - *Leads to* [When does water get through?](probability.md#thresholds): If the stones were laid by chance, how dense would they have to be for a path to infinity?
   - *For the writer:* The wrong turn is "there are holes of every size, so every walk ends". On the number line this is right, since a gap separates what lies left of it from what lies right of it. In the plane one walks around a hole. A ring of water around the starting point would be needed, for every starting point, and the theorem on holes gives no ring. The reader tries the method on three neighbouring points $w$, $w+1$, $w+i$ with the primes $1+i$, $2+i$ and $3$. The solution $w=-3-i$ is no good, since $w+1$ and $w+i$ are themselves prime. One must go farther out, and $w=8i$ works. This shows what the condition on $|w|$ in the proof is for. The picture shows all Gaussian primes with norm up to $1000$ and the island for steps up to $\sqrt2$ in colour. The farthest points of the three islands were computed for this design and agree with the table of Tsuchimura. The question is usually credited to Basil Gordon, 1962. For the island of the origin computers found that it is finite for steps up to $\sqrt{26}$ (Gethner, Wagon and Wick 1998) and up to $6$ (Tsuchimura 2004). The proof is a paper dated 26 September 2026 (OpenAI, Bounded-Step Walks on Gaussian Primes), which MathWorld lists among proofs made by machines. It says more, that for each length of steps the sizes of all islands have a common bound. In December 2026 we found reports of independent checks of the Lean proof, and no publication in a refereed journal. When the page is written, look up what has become of it, and claim no more than the sources do. A walk means that no prime is visited twice. That there are infinitely many Gaussian primes $x+i$ is another open question, and one line on it is enough.

## Rings as spaces

An ideal as a place and a ring as the functions there.

<a id="spectrum"></a>

### What shape do the prime ideals of a ring make?

They make a space in which one point can touch another. A prime ideal touches a set of prime ideals if every ring element that is zero on the set is zero there. After this one definition properties of the ring can be read in the space, and the other way round. An element that is zero at every point is nilpotent. The space is in two pieces exactly if the ring is a product of two rings that are not zero. Finitely many elements without a common zero have a combination equal to $1$, and with it one can glue fractions. A map of rings gives a map of spaces in the other direction. For the polynomials with whole coefficients the space looks like a surface over the line of prime numbers.

*What belongs here.* A reading belongs if it asks what the prime ideals of one commutative ring look like together, or what this shape says about the ring. What one point is belongs with ideals as points, what happens near one point belongs with local rings, and spaces glued from several rings belong with schemes. Sheaves have an inquiry of their own, and here is only the one step that they rest on.

1. **Which primes touch a given set of primes?** **Exists:** `dev.ring.spec.touching.what-odd-primes-know`. 6 atoms.
   - *Answer:* The prime ideal $P$ touches a set $A$ if every ring element that is zero at all points of $A$ is zero at $P$. This obeys the four rules of closure, so the prime ideals form a space. The rule on the union of two sets holds because a prime ideal contains a product only if it contains a factor. Among the integers every prime touches the point $\{0\}$, and all points touch every infinite set of primes.
   - *Opening:* A whole number is divisible by $3$, $5$, $7$, $11$ and so on, by every odd prime number. Must it be even? Yes, because it is $0$. So all odd primes together know something about $2$. Finitely many of them do not, since $3\cdot5\cdot7$ is odd. When does a set of primes know something about another prime?
   - *Afterwards the reader can* find the closure of a set of primes in $\mathbb Z$ and in $\mathbb Z/n$
   - *Afterwards the reader can* say which points are closed, and which points touch a given point
   - *Afterwards the reader can* decide whether given elements have a common zero, and prove the answer with an equation
   - *Afterwards the reader can* explain where the closure rules use that the ideals are prime
   - *Needs* [What is the value of a ring element at a point?](#ideal-points): Prime ideals as points, and values of ring elements at them.
   - *Needs* [Which points does a set touch?](topology.md#without-distance): The word touching, and the four rules for closure.
   - *Helped by* [What is a topology on a finite set?](topology.md#without-distance): For finite spaces it is enough to know which point touches which.
   - *Leads to* [Can a function be zero at every point and not be zero?](#spectrum): Which elements are zero at every point?
   - *Leads to* [What do maps to two points say?](topology.md#opens): The fractions with denominators not divisible by $5$ have a space with two points, of which one is open.
   - *For the writer:* Say touches and is zero at, and use the letters $V$ and $D$ only at the end. The wrong turn is to let every ideal other than the whole ring be a point, $(6)$ as well as $(2)$ and $(3)$. Then an integer that is zero at $(2)$ and at $(3)$ is zero at $(6)$, so $(6)$ touches the two together. But it touches neither alone, since neither $2$ nor $3$ is zero at $(6)$. The rule on unions fails. For a prime ideal it holds, and the reader proves this in one line with the product of two elements. Do not say that the rule forces the ideals to be prime. With $(4)$ as an additional point of the integers it still holds, and the closing problem x.ring.spec.extra-point asks for which additional points it does. The theorem that the four rules give a topology is used and not proved. At the end prove that elements without a common zero have a combination equal to $1$. The pages on pieces and on gluing begin there. Give $D(f)\cap D(g)=D(fg)$ as a small task. Draw the line of primes with $\{0\}$ as a pale stripe over the whole line, and beside it the two points of the ring near $5$ with one arrow. Say in one line that the preorder of this space is inclusion, read backwards.
2. **Can a function be zero at every point and not be zero?** **Exists:** `dev.ring.spec.radical.zero-everywhere`. 7 atoms.
   - *Answer:* Yes, and exactly the nilpotent elements other than $0$ can. So the points see a ring only up to its nilpotent elements, and a statement of this kind can be proved at one point at a time, in domains, where it is easy. In this way one finds all polynomials that have an inverse without calculating the inverse.
   - *Opening:* Modulo $4$ the polynomial $1+2X$ is its own inverse, since $(1+2X)^2=1+4X+4X^2=1$. Over a field no polynomial of positive degree has an inverse. The number $2$ is zero at the only point of $\mathbb Z/4$ and is not $0$, and its square is $0$. Must a power of an element be $0$ if the element is zero at every point?
   - *Afterwards the reader can* find the nilpotent elements of $\mathbb Z/n$
   - *Afterwards the reader can* decide whether a polynomial over a commutative ring has an inverse
   - *Afterwards the reader can* prove that an element is nilpotent by looking at one prime ideal at a time
   - *Needs* [Which primes touch a given set of primes?](#spectrum): The prime ideals as points, and which elements are zero at them.
   - *Needs* [When does $1+a+a^2+\cdots$ have a meaning?](#first-rings): If a power of $a$ is $0$, then $1-a$ has an inverse. The rule for a unit plus a nilpotent element follows in a line.
   - *Needs* [What may stand in a denominator?](#ideal-points): Multiplicative sets, which contain $1$ and all products of their members.
   - *Leads to* [When does the space of primes fall into two pieces?](#spectrum): In $\mathbb Z/72$ the number $6$ is zero at both points. What do the two points say about the ring?
   - *Leads to* [Which algebras cannot be taken apart any further?](algebra.md#structures): A commutative ring whose only nilpotent element is $0$ sits inside a product of domains, one for each point.
   - *Leads to* [What does an eigenvalue depend on?](linear.md#invariant): For a complex matrix $T$ the points of the ring of complex polynomials in $T$ are the eigenvalues, and $f(T)$ is nilpotent exactly if $f$ is zero at all of them.
   - *For the writer:* The wrong turn is to look for a maximal ideal without the given element $a$. Among the fractions with denominators not divisible by $5$ no power of $5$ is $0$, and the only maximal ideal contains $5$. The point that one wants is $\{0\}$. So do not take an ideal that is as large as possible, but one that is as large as possible among those that avoid all powers of $a$. That it is prime uses only this maximality and that the powers are closed under products. The existence of such an ideal rests on Zorn's lemma, which is quoted. The units of the polynomial ring show what points are for. Let the reader try degree one by hand first, then degree two, where the direct proof becomes unpleasant. The picture is $\mathbb Z/72$ as two dots with a blur, thicker at $2$ than at $3$, and the number $6$ as a graph at height zero that is not the zero line. Before the units say that over a domain degrees add, so that only constants have an inverse. The link with eigenvalues is a theorem. The ring of polynomials in $T$ is $\mathbb C[X]$ modulo the minimal polynomial, whose roots are the eigenvalues, and a margin note says so. Close with x.ring.nilradical.ideal, which asks for a proof with powers. Then let the page add the proof with points, in one line.
3. **When does the space of primes fall into two pieces?** **Exists:** `dev.ring.spec.pieces.two-islands`. 5 atoms.
   - *Answer:* Exactly when the ring is a product of two rings, neither of them zero. A set of primes that is open and closed is the set where one idempotent is not zero, and there is only one such idempotent for each set. To find it, take a function with the right values. It is an idempotent up to a nilpotent element, and half of a binomial expansion repairs it.
   - *Opening:* The space of $\mathbb Z/72$ has two points, $2$ and $3$, and neither touches the other. So there ought to be a function that is $1$ on one and $0$ on the other. A function with only the values $0$ and $1$ ought to be equal to its square. The number $3$ has the value $1$ at $2$ and $0$ at $3$. But $3\cdot3=9$. And $9\cdot9=81=9$. Is this luck?
   - *Afterwards the reader can* find all idempotents of $\mathbb Z/n$ and the set of points that belongs to each
   - *Afterwards the reader can* repair an element whose values are $0$ and $1$ to an idempotent
   - *Afterwards the reader can* show that the space of a domain, or of a ring with exactly one maximal ideal, is in one piece
   - *Needs* [Can a function be zero at every point and not be zero?](#spectrum): An element that is zero at every point is nilpotent.
   - *Needs* [Which primes touch a given set of primes?](#spectrum): Closed sets without a common point belong to ideals whose sum is the whole ring.
   - *Needs* [What inside a ring shows that it is a product?](#split-ring): An idempotent makes a ring a product.
   - *Helped by* [What does a map to two colours detect?](topology.md#connected): A space is in one piece exactly if every continuous map to two colours is constant.
   - *Leads to* [Can an element be put together from fractions?](#spectrum): The sum of the two halves is $1$. What else can a sum equal to $1$ do?
   - *Leads to* [Which lattices come from Boolean spaces?](algebra.md#lattices): In a ring in which every element is an idempotent, every set $D(a)$ is open and closed.
   - *Leads to* [What does $ab=0$ say about the shape?](#spectrum): If only $ab=0$ is known, does the space still fall into two pieces?
   - *For the writer:* The wrong turn is that an element with the values $0$ and $1$ is an idempotent. In $\mathbb Z/72$ the element $3(1-3)=-6$ is zero at both points and is not $0$. The previous page saves the proof, since $-6$ is nilpotent. Expand $1=(3-2)^5$ and cut the six terms in the middle. One half is $243-810+1080=513=9$, the other is $-720+240-32=-512=64$, and $9+64=73=1$. Let the reader find the exponent $5$ from $(-6)^3=0$. The reader will say that one only has to square. Show $\mathbb Z[X]/((X^2-X)^2)$, where no power of $X$ with a positive exponent is an idempotent and $3X^2-2X^3$ is. Part (c) of the theorem on the space of primes gives that the idempotent is unique, and its short proof is told. The other two parts of this atom belong to the next pages. The picture has two islands with the idempotent as a step, and under it $\mathbb Z/72$ with $0,1,9,64$. Close with x.ring.spec.idempotents-modulo.
4. **Can an element be put together from fractions?** **Exists:** `dev.ring.spec.glue.three-ways`. 4 atoms.
   - *Answer:* Yes, if finitely many fractions are given on parts that cover the space, and any two of them agree where both are defined. The parts cover the space exactly if a combination of the denominators is $1$. Then a combination of their powers is $1$ too, and once the fractions are rewritten with these powers, it puts the numerators together. Such a sum is always finite. This is why finitely many of the open sets that cover the whole space are enough.
   - *Opening:* One number is written in three ways, as $\frac a{36}$, as $\frac b{100}$ and as $\frac c{225}$, with whole $a$, $b$, $c$. No two of these are enough to make it whole, as $\frac14$, $\frac19$ and $\frac1{25}$ show. With all three it is $b+c-9a$. Where does this formula come from, and does it need that the three are one number in advance?
   - *Afterwards the reader can* decide with an equation whether the sets $D(f_1),\dots,D(f_m)$ cover the space
   - *Afterwards the reader can* glue fractions with an equation between powers of their denominators, also in a ring that is no domain
   - *Afterwards the reader can* show by an example that values at infinitely many points cannot always be prescribed
   - *Needs* [Which primes touch a given set of primes?](#spectrum): The sets $D(f)$, and the equation that says that they cover the space.
   - *Needs* [What may stand in a denominator?](#ideal-points): Fractions with the powers of $f$ as denominators, and the test for equality with an extra factor.
   - *Helped by* [Which pairs of remainders occur?](#split-ring): If $I+J$ is the whole ring, any two remainders come from one element. This is a gluing with an empty overlap.
   - *Helped by* [Can a space be found again in its ring of functions?](#ideal-points): For an interval, finitely many open sets suffice by a theorem about the line. Here it is because a sum is finite.
   - *Leads to* [Which properties can be checked near each point?](topology.md#sheaves): What was glued here for one ring can be asked for functions on any space.
   - *Leads to* [What does a map of rings do to the points?](#spectrum): Fractions keep some of the points, and a quotient keeps others. What does any other map do?
   - *For the writer:* The sum is $225+100-9\cdot36=1$. The first wrong turn is to prescribe values at the points. No integer $n$ is $1$ at every odd prime number and $0$ at $2$. By the first page $n-1$ would be $0$, and $1$ is odd. The set $\{2\}$ is not open, and every open set around $2$ contains almost all odd prime numbers. So an element has to be given on open sets, by fractions that agree on the overlaps. Over the integers the fractions are one number from the start, and there is little to glue. So go to a ring with zero divisors soon. In $\mathbb Z/6$ take the fractions $\frac12$ on $D(2)$ and $\frac03$ on $D(3)$. The sum $1=3-2$ gives $-1$, which is wrong at the point $2$. The fractions agree only after a factor. When this factor is put into the numerators, the denominators become powers, and $1=4-3$ gives $2$, which is right. This is the second wrong turn, and it shows why the powers need a combination of their own. It exists, because $f^K$ and $f$ are zero at the same points. Then give the general proof once, in full. In a domain, with all $f_i\ne0$, it takes two lines. Of ring.primary.spectrum-topology only part (a) belongs here, and it follows from ring.spec.cover. In a margin note say that for smooth functions a partition of unity plays the part of the sum, and that this is a likeness and not a theorem. The picture is the line of primes covered by three sets, each with two holes and no hole common to all. Close with x.ring.spec.glue-remainders. The finished page on what happens around a prime has a problem with the same idea. A rational number is whole if it has for each prime number $p$ a denominator that $p$ does not divide. Refer to it.
5. **What does a map of rings do to the points?** 4 atoms.
   - *Answer:* It pulls them back, so it goes in the other direction, and it is continuous. Setting elements to zero picks out a closed part. Allowing denominators keeps the points at which these are not zero. With both together one finds the points over a given point. For the Gaussian integers there is one over $2$, one over $3$ and two over $5$.
   - *Opening:* Make $12$ zero, and of all prime numbers only $2$ and $3$ are left. Make $12$ invertible, and exactly $2$ and $3$ are gone. Every point of $\mathbb Z$, also $\{0\}$, is in exactly one of the two rings $\mathbb Z/12$ and $\mathbb Z[\frac1{12}]$. So is $\mathbb Z$ the same as this pair of rings?
   - *Afterwards the reader can* find the ring whose points are the points over a given one, and count them in simple cases
   - *Afterwards the reader can* tell closed parts of a space of primes from parts given by denominators
   - *Afterwards the reader can* decide from the kernel whether the image of the points comes near every point
   - *Needs* [When does the space of primes fall into two pieces?](#spectrum): The space of a product of two rings that are not zero is in two pieces, and which prime ideals such a product has.
   - *Needs* [What is left if one looks only near a prime ideal?](#ideal-points): The prime ideals of a ring of fractions.
   - *Needs* [Which maps leave a quotient, and which ideals does it have?](#kill): The ideals of a quotient.
   - *Needs* [Which primes stay prime?](#gaussian): The Gaussian integers modulo $2$, $3$ and $5$.
   - *Helped by* [When are two spaces the same?](topology.md#without-distance): A continuous bijection need not be a homeomorphism.
   - *Leads to* [What does the space of the polynomials with whole coefficients look like?](#spectrum): What do the points over all prime numbers look like together?
   - *Leads to* [Which primes lie over a given one?](#integral): Is there always a point over a given one, and how many can there be?
   - *Leads to* [What is an affine scheme?](geometry.md#schemes): A space of primes together with its fractions. Then a map of rings and a map of such spaces in the other direction are the same thing, if the map of spaces respects at which points a function is zero.
   - *For the writer:* The wrong turn is to put the two pieces together. The map from $\mathbb Z$ to $\mathbb Z/12\times\mathbb Z[\frac1{12}]$ gives a bijection of the points, and it is continuous. But the space of a product is in two pieces, and that of $\mathbb Z$ is in one. What was lost is that $2$ and $3$ touch $\{0\}$. A smaller wrong turn is to push ideals forward. The multiples of $5$ in $\mathbb Z[i]$ are not a prime ideal. That inverse images of prime ideals are prime is x.ring.spec.preimage, which the reader does in a line. Say in a line what a homeomorphism is. Do the fibre for $\mathbb Z\to\mathbb Z[i]$ at once. Over $2$ the ring has a nilpotent element, over $3$ it is a field with nine elements, over $5$ it falls into two pieces. So the last pages are used together here. The general proof only says that a prime over $P$ must contain $P$ and miss the rest, and these are the two constructions of the opening. The picture is a curve over the line of primes, with a fold over $2$, one thick point over $3$ and two points over $5$. The point $\{0\}$ of the rational numbers has an image that every point touches. Close with x.ring.spec.points-over, where the reader also meets a smaller bijection that tears a space apart.
6. **What does $ab=0$ say about the shape?** *(tangent)* 4 atoms.
   - *Answer:* That every point is a zero of $a$ or of $b$, so two closed sets fill the space. They may meet, and then they do not split the ring. In the ring of the opening nothing else splits it either. The largest closed pieces that cannot be divided in this way belong to the minimal prime ideals. If $0$ is the only nilpotent element and $1\ne0$, then these pieces show which elements $a$ have a partner $b\ne0$ with $ab=0$. They are the elements that are zero on a whole such piece.
   - *Opening:* Take the pairs of integers $(a,b)$ with $a\equiv b$ modulo $5$, and add and multiply entry by entry. Then $(5,0)\cdot(0,5)=(0,0)$. So does the ring split into two? The pair $(1,0)$ is not in it.
   - *Afterwards the reader can* find the prime ideals and the minimal prime ideals of a ring like $\mathbb Z[X]/(X^2-5X)$
   - *Afterwards the reader can* find the elements that a nonzero element kills from the minimal prime ideals, if only $0$ is nilpotent
   - *Afterwards the reader can* tell a space of two pieces from one with two parts that meet
   - *Needs* [When does the space of primes fall into two pieces?](#spectrum): Two disjoint closed sets that fill the space give a product.
   - *Needs* [What does a map of rings do to the points?](#spectrum): The points of a quotient form a closed set.
   - *Needs* [Can a function be zero at every point and not be zero?](#spectrum): An ideal that is as large as possible among those that avoid a multiplicative set is prime.
   - *Helped by* [What does the space of the polynomials with whole coefficients look like?](#spectrum): The space of the opening is made of two curves that meet over $5$, a first example of what that page draws.
   - *Leads to* [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian): In $\mathbb Z[X]/(X^2,5X)$ $5X=0$ and $X\ne0$, but $5$ is not zero on the only piece. A finer decomposition sees the hidden point.
   - *For the writer:* The wrong turn is that $ab=0$ cuts the space in two, so that there is an idempotent. It breaks at the point where both are zero. Here $(5,0)+(0,5)=(5,5)$ is not a unit. Then the theorem on minimal prime ideals. That there are any uses the intersection of a chain of prime ideals and Zorn's lemma, which is quoted. The numbers $2$ and $3$ with $(2)\cap(3)=(6)$ show why a chain is needed. The proof is the one of the page on nilpotent elements with a larger set to avoid. If no element outside $P$ killed a power of $a$, there would be a prime ideal inside $P$ without $a$, and $P$ would not be minimal. The condition on nilpotent elements is needed for the converse, as $\mathbb Z[X]/(X^2,5X)$ shows. There the elements with a nonzero partner, together with $0$, are the ideal $(5,X)$, and this is ring.nilradical.divisors. One line is enough. A closed set that is not empty and not a union of two smaller closed sets has exactly one point that everything in it touches. This is part (b) of ring.primary.spectrum-topology, and a line says that it holds because $\bigcap A$ is prime. Such sets are called irreducible. The picture has two lines of primes that cross at $5$. Close with x.ring.spec.two-lines, which is the ring of the opening. So leave its zero divisors and its form $\mathbb Z[X]/(X^2-5X)$ to the problem.
7. **What does the space of the polynomials with whole coefficients look like?** 3 atoms.
   - *Answer:* Like a surface over the line of prime numbers. Over each prime number $p$ lies the line of the polynomials modulo $p$, and each polynomial of positive degree that is irreducible in $\mathbb Z[X]$ is a curve. It crosses all but finitely many of these lines, and all of them if its leading coefficient is $1$. Two different curves have finitely many points in common. One finds them by calculating with integers, since $X^2+1$ and $X-7$ meet over the prime divisors of $7^2+1$.
   - *Opening:* Call the set of the points at which a polynomial is zero its curve. The polynomials $X^2+1$ and $X-7$ have no common root. But $7^2+1=50$. So modulo $2$ and modulo $5$ the number $7$ is a root of $X^2+1$, and the two curves do meet, in one point over $2$ and in one over $5$. How should one draw this?
   - *Afterwards the reader can* find the points at which two given curves meet, by looking for an integer other than $0$ in the ideal of the two polynomials, and the field that belongs to each
   - *Afterwards the reader can* name the four kinds of points and say which points are closed
   - *Afterwards the reader can* say why a point can have a field with more than $p$ elements
   - *Needs* [What does a map of rings do to the points?](#spectrum): The points over a prime number are the points of a quotient, and those over $\{0\}$ belong to a ring of fractions.
   - *Needs* [Can fractions help to factor an integer polynomial?](#polynomials): Factors with rational coefficients give factors with whole coefficients.
   - *Needs* [Must one be able to divide in order to have one generator?](#unique-factorisation): Where one can divide with remainder, every ideal has one generator.
   - *Needs* [How does one adjoin a root?](#kill): Division with remainder for polynomials over a field, and the field that an irreducible polynomial gives.
   - *Helped by* [Do two polynomials share a root, if nobody can find the roots?](#polynomials): The resultant is an integer that decides over which prime numbers two polynomials can meet.
   - *Leads to* [When does a factorisation lift?](#completion): The lines $X-2$, $X-7$, $X-57$, $X-182$ meet the curve $X^2+1$ at one and the same point over $5$, each more closely than the one before. What do they approach?
   - *Leads to* [What does $\operatorname{Spec} \mathbb{Z}$ know about primes and curves?](geometry.md#schemes): The line of primes behaves like a curve, and this surface like a surface over it.
   - *Leads to* [What does one equation do?](#dimension-ring): The chain $(0)\subset(X)\subset(2,X)$ takes one more equation at each step. What does one equation do to a space of primes?
   - *For the writer:* Begin with the curves $X$, $X-5$, $X-7$ and $X^2+1$ over $2$, $3$, $5$ and $7$, and let the reader mark where they meet. All meeting points so far are pairs of $p$ and a remainder. The wrong turn is that this is always so. The polynomials $X^2+1$ and $X^2-6$ differ by $7$, so they ought to meet over $7$. No remainder modulo $7$ is a root. The missing point is $(7,X^2+1)$, with a field of $49$ elements. It is a pair of conjugate roots seen as one point, as with real polynomials and $\pm i$. Then the list of the points, which the example proves. It is the main theorem of the page. Prove it fibre by fibre, so that the earlier page on maps does the work. Over $\{0\}$ the points are those of $\mathbb Q[X]$. Clearing denominators gives a generator with whole coefficients that have no common divisor, and Gauss's lemma, in the form of ring.content.descend, shows that it generates the ideal over $\mathbb Z$ too. A curve is not closed off at one point, and it can miss a line. The polynomial $2X+1$ is $1$ modulo $2$. For two curves look for an integer $m\ne0$ in the ideal, and test the prime divisors of $m$. They are only candidates. The polynomials $2X+1$ and $2X+3$ have the combination $2$ and never meet. The picture is the centre of the page, with a vertical line over each of $2$, $3$, $5$, $7$ and $13$, the four curves and all points at which two of them meet. Three curves pass through the point over $2$ with $X=1$. The curves $X-5$ and $X^2+1$ also meet over $13$. Points with larger fields are thick dots above the remainders. The caption says that $(p)$ is the whole line, the point of a curve is the whole curve, $(0)$ is the whole sheet, and that the order of the remainders means nothing. Say once that $50$ contains $5$ twice, that the point is still one, and that the exponent measures how closely the curves meet there. For the last lead calculate $2^2+1=5$, $7^2+1=2\cdot5^2$, $57^2+1=2\cdot5^3\cdot13$ and $182^2+1=5^4\cdot53$. That a prime ideal stays prime when a variable is added needs one line. Close with x.ring.spec.meeting, and do not say in the text when two lines $X-a$ and $X-b$ meet.

<a id="local"></a>

### What does a single point know about its surroundings?

A module over a commutative ring can be looked at in four ways, at a point, near a point, on a neighbourhood of a point, and everywhere. That given elements are equal, that a given submodule lies in another, or that a given map is injective or surjective holds everywhere as soon as it holds near each point. For a finitely generated module a calculation at one point, in a vector space, tells how many generators are enough near the point and even on a neighbourhood. But the point does not know how the pieces are put together. A strip that is twisted once looks near every point like one that is not.

*What belongs here.* A reading belongs if it compares what a module, a matrix or a ring is at one prime ideal with what it is around this point or altogether. The points themselves and their topology belong with the space of primes. Modules that are free near every point are met here for the first time, no more. What measures the failure to be free belongs with $K_0$, and ideals of Dedekind domains have an inquiry of their own.

1. **What may be checked near each point?** 4 atoms.
   - *Answer:* Equalities, inclusions and exactness between things that are already given. That an element is zero, that a map is injective or surjective, that a sequence is exact and that a fraction lies in the ring can all be checked near each maximal ideal. That two modules are isomorphic, or that a module is finitely generated, need not follow from what holds near each point. There the pieces need not come from one map, or from finitely many elements.
   - *Opening:* Take all fractions whose denominator in lowest terms is not divisible by the square of a prime number, like $\frac56$, but not $\frac14$. Sums stay of this kind. Near the prime number $5$ one may divide by every number that $5$ does not divide. Then $\frac15$ alone generates all of them. For example $\frac56$ is $\frac{25}6$ times $\frac15$. The same is true near every prime number $p$, with $\frac1p$. So near every prime number this group looks like the integers. Is it the group of integers in disguise? And if not, which properties may one check near each point?
   - *Afterwards the reader can* decide for a property of modules or rings whether it can be checked near each point, with a proof or a counterexample
   - *Afterwards the reader can* calculate the localisations of a group like $\mathbb Z/12$ or of a group of fractions
   - *Afterwards the reader can* prove an inclusion of ideals or submodules one maximal ideal at a time
   - *Needs* [What is left if one looks only near a prime ideal?](#ideal-points): The local ring at a prime ideal, and why an element of the ring is zero if it is zero near every maximal ideal.
   - *Needs* [What can one element generate?](#ring-actions): Modules, submodules and quotients.
   - *Helped by* [What may stand in a denominator?](#ideal-points): The same rule for the equality of fractions, now with elements of a module as numerators.
   - *Leads to* [When do generators at one point generate?](#local): One generator near every point was not enough here, since infinitely many denominators were needed. What if the module is finitely generated?
   - *Leads to* [Where is surjectivity lost?](topology.md#sheaves): For modules a map that is onto near every point is onto. For sheaves this fails for the functions on the whole space.
   - *Leads to* [What is an integral element?](#integral): Whether a domain contains all its integral fractions can be decided near each maximal ideal.
   - *For the writer:* The wrong turn is that $M$ and $N$ are isomorphic if $M_P\cong N_P$ for all $P$. Let the reader try to prove it like the known theorem on zero elements, by collecting the denominators that do the work. But no map from $M$ to $N$ is given that induces all these isomorphisms. The group of the opening is the counterexample, and for a given map the proof runs. It also has to be said that the word or is not checked in this way. In $\mathbb Z/6$ the statement that $2$ is zero or $3$ is zero holds near both points and is false. Say in a line what exact means, namely that the image of one map is the kernel of the next. The proof that teaches most is that of ring.comm.fractions-exact, three lines in which a factor that spoils an equation is moved into the denominator. An earlier page proved part (a) of ring.comm.local-zero for elements of the ring. The same proof works for an element of a module, and with the exactness of fractions parts (b) and (c) follow. In ring.near.intersection prove (a), with the fact that every proper ideal lies in a maximal ideal, and leave (b) to the reader who knows integral elements. The refuted claim comes near the end, as a second property that fails. In the ring of all sequences of zeros and ones each local ring has two elements, and yet an ideal needs infinitely many generators. The last page of the inquiry uses it again. The picture is the line of primes with a short copy of the integers near $p$ over each $p$, each with its own generator $\frac1p$. No single element meets all of them. Close with x.ring.near.true-or-false.
2. **When do generators at one point generate?** 5 atoms.
   - *Answer:* When the module is finitely generated and the ring has only one maximal ideal $\mathfrak m$. Then elements generate the module as soon as their classes span the vector space $M/\mathfrak mM$. So the least number of generators is a dimension. If the module is not finitely generated, this vector space can be $0$ although the module is not.
   - *Opening:* Fill a table with $100$ rows and $100$ columns with whole numbers, odd on the diagonal and even everywhere else, as you like. Read it as $100$ equations with $100$ unknowns and with any whole numbers on the right. There is always exactly one solution, and all its denominators are odd. Nobody has looked at the numbers. Why can one be sure? It is enough to know the columns at one point, the prime number $2$, where they are a basis.
   - *Afterwards the reader can* find the least number of generators of a module over a ring with one maximal ideal
   - *Afterwards the reader can* show that a module is not finitely generated
   - *Afterwards the reader can* decide with a calculation in a field whether a map between finitely generated modules is surjective, over a ring with one maximal ideal
   - *Needs* [What may be checked near each point?](#local): Modules of fractions.
   - *Needs* [What is left if one looks only near a prime ideal?](#ideal-points): The ring $R_P$ has exactly one maximal ideal.
   - *Needs* [What can one element generate?](#ring-actions): The quotient $M/IM$ is a module over $R/I$. For a maximal ideal it is a vector space.
   - *Needs* [What does a determinant say where one cannot divide?](linear.md#determinant): A matrix over a ring can be inverted exactly if its determinant is a unit.
   - *Needs* [Can a function be zero at every point and not be zero?](#spectrum): Prime and maximal ideals as places where a function can be zero.
   - *Helped by* [When does a family give every vector exactly one name?](linear.md#basis): In a vector space a system from which nothing can be left out is a basis.
   - *Leads to* [What can a calculation modulo $2$ say about real numbers?](#local): The table was calculated modulo $2$, and the solution is one in rational numbers. How far does what is seen at a point reach?
   - *Leads to* [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first): For smooth functions the class of $f-f(0)$ in $\mathfrak m/\mathfrak m^2$ is the derivative at $0$ times the class of $x$. So this quotient is what a function keeps of its slope.
   - *Leads to* [What does finite generation give?](#noetherian): The step that goes wrong without finitely many generators is a reason to study rings in which every submodule of a finitely generated module is finitely generated too.
   - *For the writer:* Modulo $2$ the table of the opening is the identity matrix, so its determinant is odd and a unit among the fractions with odd denominators. Do this first, with determinants, and say that it settles the case of a square matrix only. Then ask what remains true if there are more columns than needed, where a square part has to be chosen first, and for a module without a basis, where there is no matrix at hand. The wrong turn is that something is $0$ if it is $0$ modulo $\mathfrak m$. For $M=\mathfrak mM$ among the fractions with odd denominators one writes $x=2y$, $y=2z$ and never comes to an end. For the group $\mathbb Q$ there is no end, since $\mathbb Q=2\mathbb Q$. With finitely many generators the last one is a combination of all, itself included, and can be solved for, because $1-a$ is a unit for $a\in\mathfrak m$. This is the proof by fewest generators. State the lemma for an ideal inside all maximal ideals, and use it for one maximal ideal. The germs come last, after a line that says what a germ is. The square root shows why the continuous functions that vanish at $0$ have no finite set of generators. The integral shows that $x$ generates the smooth ones. It uses differentiation under the integral, which is named as a fact, and this part may be folded. The picture is a bundle of sticks with its shadow, and a basis of the shadow is lifted. Close with x.ring.near.counting-generators.
3. **What can a calculation modulo $2$ say about real numbers?** 2 atoms.
   - *Answer:* If elements span a finitely generated module at one point, then they generate it on a whole neighbourhood, and there is a function whose zeros are all that has to be avoided. So around a point one never needs more generators than at the point, and the rank of a matrix there is never smaller. A calculation modulo one prime number therefore tells something about the rational and the real numbers. A determinant that is odd is not zero there either.
   - *Opening:* A matrix with a hundred rows and a hundred columns of whole numbers has the rank $40$ modulo $2$, the rank $42$ modulo $3$ and the rank $39$ modulo $5$. What is its rank over the real numbers? Nobody has shown us the matrix. But every number below $42$ is excluded. Is $50$ possible? And what if one went on and calculated the rank modulo all prime numbers?
   - *Afterwards the reader can* find for given elements of $R^m$ and a given prime ideal a function outside whose zeros they generate
   - *Afterwards the reader can* find all prime numbers at which the rank of an integer matrix drops
   - *Afterwards the reader can* prove a statement about rational or real numbers with a calculation modulo one prime number
   - *Needs* [When do generators at one point generate?](#local): Generators over a local ring are found modulo its maximal ideal.
   - *Needs* [How does the rank show without any choice?](linear.md#rank): The rank as the size of the largest square part whose determinant is not zero.
   - *Needs* [Which primes touch a given set of primes?](#spectrum): The sets $D(f)$, and that every prime of the integers touches $\{0\}$.
   - *Helped by* [What does a determinant say where one cannot divide?](linear.md#determinant): Determinants of matrices with entries in a ring.
   - *Leads to* [If one generator is enough near every point, is one enough?](#local): Suppose that one generator is enough near every point. Is one enough for all points together?
   - *Leads to* [What does $\operatorname{Spec} \mathbb{Z}$ know about primes and curves?](geometry.md#schemes): A rank drops at finitely many prime numbers, those that divide all minors of the largest size that are not zero. In the same way finitely many prime numbers ramify in a number field, those that divide its discriminant.
   - *For the writer:* Begin with the vectors $(3,1)$ and $(1,2)$. They are independent modulo $2$, so the determinant $5$ is odd, so they are independent over $\mathbb Q$ and modulo every prime number except $5$. What holds at $2$ holds at $\{0\}$. What holds at $\{0\}$ holds at all but finitely many prime numbers, and the determinant says at which it fails. For matrices of every shape the reader proves this alone, since a minor that is not zero at a point is not zero around it. That answers the opening. The rank over the real numbers is the largest of the ranks modulo prime numbers, and it occurs modulo all but finitely many. $50$ is possible. It is worth a line that the real numbers do not enter, since a determinant of integers is the same integer there. A drill is to find the prime numbers at which $(2,0)$, $(0,3)$ and $(1,1)$ fail to generate $\mathbb Z^2$. The minors are $6$, $2$ and $-3$, and there are none. Then come modules without a matrix, and two words are fixed. Near $P$ means in the ring of fractions $R_P$, and on a neighbourhood means after inverting one $f\notin P$. The wrong turn is that a module that is $0$ near $P$ is $0$ on a neighbourhood. Each element is killed by some $s\notin P$, but another element may need another one. For the direct sum of all $\mathbb Z/p$ and the point $\{0\}$ no single integer does. With finitely many generators one multiplies the finitely many $s$. The proof of ring.near.spread is this step, applied to $M$ modulo the given elements, after Nakayama's lemma has led from the point $P$ to the ring $R_P$. Join the two theorems by the line that for $M=R^m/\operatorname{im}A$ the dimension at $P$ is $m$ minus the rank of $A$ at $P$. So generators can only become more at special points because the rank can only become smaller there. The matrices of continuous functions are a case of the theorem on ranks, with the points of the space as prime ideals, and the page on rank has it already. The picture is the line of primes with a bar over each point for the number of generators of $\mathbb Z^2/\langle(3,1),(1,2)\rangle$, $1$ at $5$ and $0$ elsewhere. The margin has a second way for maximal ideals, the determinant trick. For these two vectors it promises a multiple of $5$ of the form $1-a$ with $a\in P$. At the prime $2$ this can be $5=1-(-4)$. At the prime $3$ it can be $-5=1-6$, but also $10=1-(-9)$, which avoids more than necessary. Close with x.ring.near.stones. Its thirteen weights were met on the page about rank, where they were halved again and again. Now one look modulo $2$ is enough, and the reader compares the two proofs. The seven stones show what the groups of equal size are for.
4. **If one generator is enough near every point, is one enough?** 3 atoms.
   - *Answer:* No. The pieces can be put together with a twist. A matrix with two rows, trace $1$ and determinant $0$ describes the simplest case, for the numbers $a+b\sqrt{-5}$ as well as for the functions on a circle. If the ring has unique factorisation, this twist cannot occur.
   - *Opening:* Take all sums of multiples of $2$ and of $1+\sqrt{-5}$, with multipliers $a+b\sqrt{-5}$. Where one may divide by $2$, the number $2$ alone generates them. Where one may divide by $3$, the number $1+\sqrt{-5}$ does, since $2=\frac13(1+\sqrt{-5})(1-\sqrt{-5})$. And no point is left out, because $3-2=1$. So one generator is enough near every point, and altogether there are only two. The group of fractions on the first page needed infinitely many. Can one replace these two by one?
   - *Afterwards the reader can* find for an ideal with two generators the pieces on which one is enough
   - *Afterwards the reader can* make examples of such ideals from the equations $a+d=1$ and $ad=bc$
   - *Afterwards the reader can* show with a norm or with a change of sign that one generator is not enough
   - *Needs* [What can a calculation modulo $2$ say about real numbers?](#local): What generates at a point generates on a neighbourhood.
   - *Needs* [When does a greatest common divisor exist?](#unique-factorisation): Greatest common divisors in a ring with unique factorisation, and why a function made of sine and cosine cannot change its sign exactly once around the circle.
   - *Needs* [What is a prime, and what is only irreducible?](#unique-factorisation): The functions made of sine and cosine form a domain.
   - *Helped by* [Can an element be put together from fractions?](#spectrum): Elements that agree on the overlaps can be glued. Generators that differ by a unit cannot always.
   - *Helped by* [What do ordinary integers know about a larger number?](numbers.md#whole-numbers): The norm $u^2+5v^2$ of $u+v\sqrt{-5}$, and why it respects products.
   - *Helped by* [What stands in the place of a missing divisor?](#unique-factorisation): An ideal of functions on the circle that stands for a zero no single function has alone.
   - *Leads to* [How many generators does an ideal need if one is enough near every point?](#local): Two generators were enough in both examples. Is this an accident?
   - *Leads to* [What does a clutching map glue?](topology.md#bundles): The lines at half the angle form the Möbius strip over the circle, and one twist more gives the untwisted strip again. For complex lines over the sphere every integer gives another bundle.
   - *For the writer:* The wrong turn is to glue the two generators to one. On the overlap of the two pieces they differ by the factor $\frac12(1+\sqrt{-5})$, which is a unit there. Gluing needs generators that agree, and this factor would have to be divided between units of the two pieces. That $I$ has no single generator is shown with the norm. The norm of a generator divides $4$ and $6$, so it is $1$ or $2$. It is not $2$, since $u^2+5v^2=2$ has no solution. It is not $1$, since in $I$ the numbers $u$ and $v$ are both even or both odd, and so $I$ is not everything. Then comes the matrix that contains both examples. Multiply its square out, for two rows it is short. From ring.projective.eg-minus-five take only the matrix, whose first row $-2$, $1-\sqrt{-5}$ generates $I$ as well, and leave classes of ideals aside. Say also that this matrix does not become diagonal over the ring, in any basis. The diagonal would have the entries $1$ and $0$, and the image would have a basis of one element, so $I$ would have one generator. The last page of the inquiry needs this. The proof on the circle is the one that teaches most. The reader knows from an earlier page that a function cannot change its sign exactly once on a walk around the circle. New is that a generator of $(1+\cos t,\sin t)$ would have to do so. Last the theorem on unique factorisation, a proof of a few lines. If $a'$ and $b'$ have no common factor and $b'$ divides $a'd$, then $b'$ divides $d$, as the exponents show. So $2\cdot3=(1+\sqrt{-5})(1-\sqrt{-5})$ and $(1+x)(1-x)=y^2$ are the twist, seen by someone who factors. The picture has the Möbius strip over the circle, and beside it the two pieces $D(2)$ and $D(3)$ with the gluing factor written on the overlap. Close with x.ring.near.untwist. That all ideals of the ring on the circle are known is ring.circle.ideals, which the text names and does not use.
5. **How many generators does an ideal need if one is enough near every point?** *(tangent)* 3 atoms.
   - *Answer:* At most two, if the ideal is finitely generated and has an element that lies in only finitely many maximal ideals. Every such element may be taken as the first one. If a ring has only finitely many maximal ideals, then for a finitely generated module as many generators as are enough at each of them are enough altogether. After division by the first generator one is in this case.
   - *Opening:* In the ring of the numbers $a+b\sqrt{-5}$ with whole $a$ and $b$ the ideal $(2,1+\sqrt{-5})$ needs two generators. A game is played with it. You name any element of the ideal except $0$, and I name one more, so that yours and mine together generate the ideal. For $1000$ I say $1+\sqrt{-5}$. For $6$ this does not do, because $6$ is a multiple of $1+\sqrt{-5}$. Do I always have an answer?
   - *Afterwards the reader can* find a second generator for a given element of an ideal like $(2,1+\sqrt{-5})$
   - *Afterwards the reader can* construct generators from prescribed values at finitely many maximal ideals
   - *Needs* [If one generator is enough near every point, is one enough?](#local): Ideals that have one generator near every point and not altogether.
   - *Needs* [When do generators at one point generate?](#local): Nakayama's lemma for an ideal inside all maximal ideals.
   - *Needs* [What do many coprime ideals give?](#split-ring): Values at finitely many maximal ideals can be prescribed.
   - *Needs* [What may be checked near each point?](#local): Quotients can be formed before or after passing to fractions.
   - *Leads to* [What do modules over such a ring look like?](#dedekind): There each ideal other than $0$ satisfies the condition, for each of its elements other than $0$.
   - *Leads to* [What measures the failure to be free?](#k0): How many ideals of this kind are there, if one does not distinguish those that differ by a factor?
   - *For the writer:* The wrong turn is to complete $6$ with the element that comes to mind. But $6$ is a multiple of $1+\sqrt{-5}$, so the two generate too little. The second element has to generate $I$ modulo $6$ at each maximal ideal that contains $6$. Only finitely many contain a given number other than $0$, because modulo this number the ring is finite. There are three, $(2,1+\sqrt{-5})$, $(3,1+\sqrt{-5})$ and $(3,1-\sqrt{-5})$, and at the second $1+\sqrt{-5}$ fails. What is right at one of them has to be combined with what is right at the others, and for this one has elements that are $1$ at one point and $0$ at the others. The picture shows the points at which $6$ is zero as three pins. At each pin stands the line $I/PI$, and the element must meet it outside $0$. For Dedekind domains the theorem is ring.valuations.two-generators, proved there by factoring ideals. Close with x.ring.near.complete-the-pair, where the reader wins the game against $6$ and then against every even integer other than $0$. The page itself does not give the answer for $6$.
6. **What can a matrix with $E^2=E$ look like?** 4 atoms.
   - *Answer:* Around every point it is diagonal with ones and zeros, in a suitable basis. So its rank is constant on a neighbourhood of each point, and one determinant shows where the rank has which value. If the rank does change, the ring is a product. Over the whole ring the matrix need not become diagonal. The modules that are isomorphic to such images are called the finitely generated projective modules, and they are exactly the modules that have a finite basis on each of finitely many pieces that cover everything.
   - *Opening:* On a clock with six hours the matrix $(3)$ with one entry is equal to its square, since $3\cdot3=9=3$. Is its rank $0$ or $1$? Modulo $2$ it is $1$, and modulo $3$ it is $0$. If a diagonal matrix $E$ has $r$ entries $1$ and the others $0$, then $\det(1+(T-1)E)=T^r$. Here one gets $1+(T-1)3=4+3T$, which is $T$ modulo $2$ and $1$ modulo $3$. So one formula knows both ranks. The two examples of the page on twisted ideals came from such matrices too. What do they all have in common?
   - *Afterwards the reader can* make a matrix with $E^2=E$ diagonal on a neighbourhood of a given point
   - *Afterwards the reader can* find the ranks of such a matrix over $\mathbb Z/n$ from one determinant
   - *Afterwards the reader can* show by a jump of the rank that a module which is free near every point is not free on finitely many pieces
   - *Needs* [What can a calculation modulo $2$ say about real numbers?](#local): A determinant that is not zero at a point is not zero on a neighbourhood.
   - *Needs* [If one generator is enough near every point, is one enough?](#local): Two such matrices that are not diagonal over the whole ring.
   - *Needs* [What may be checked near each point?](#local): Kernels, images and quotients can be formed before or after passing to fractions, and the ring of sequences of zeros and ones.
   - *Needs* [What does a determinant say where one cannot divide?](linear.md#determinant): A matrix whose determinant is a unit can be inverted.
   - *Needs* [When does the middle fall apart into the two ends?](algebra.md#sequences): A surjection with a way back splits off a direct summand, and one onto a module with a basis always has a way back.
   - *Needs* [What inside a ring shows that it is a product?](#split-ring): An element with $e^2=e$ divides the ring into a product.
   - *Needs* [Can an element be put together from fractions?](#spectrum): If pieces cover everything, then finitely many of them do, and a combination of their denominators, or of powers of these, is $1$.
   - *Needs* [When does a module have a basis?](#ring-actions): A linear map may be prescribed on generators if it respects the relations.
   - *Helped by* [What does a map to two colours detect?](topology.md#connected): If the space of primes is in one piece, the rank is the same at every point, like any function that is constant near each point of such a space.
   - *Leads to* [Which projective modules are not free?](#k0): How far are these modules from having a basis?
   - *Leads to* [When is a vector bundle a module?](#k0): For the ring of continuous functions on a compact Hausdorff space, these modules are the same as the vector bundles.
   - *Leads to* [What is an affine scheme?](geometry.md#schemes): The pieces $D(f)$ with the rings $R_f$ make the primes of a ring into a space with functions.
   - *For the writer:* First say that $v=Ev+(v-Ev)$. A vector in both images is fixed by $E$ and sent to $0$ by it, so it is $0$. So over every ring the space $R^n$ is the direct sum of the image of $E$ and the image of $1-E$. Over a field both have bases, and $E$ is diagonal. Over a ring the image need not have a basis, as the matrix with $\sqrt{-5}$ showed. What about a neighbourhood of a point? The wrong turn is in the proof. Take the matrix with the rows $-2$, $1-\sqrt{-5}$ and $-1-\sqrt{-5}$, $3$ at the point $(2,1+\sqrt{-5})$. There it is diagonal with $0$ and $1$. Lift the two basis vectors to the ring as $(0,1)$ and $(1,0)$. They are a basis, but $E(0,1)=(1-\sqrt{-5},3)$ is not $(0,1)$. The equations held only at the point. The repair is one stroke. Replace $v$ by $Ev$ for the vectors of the image and by $v-Ev$ for those of the kernel. At $P$ nothing changes, and now the equations hold everywhere. Here one gets $(1-\sqrt{-5},3)$ and $(3,1+\sqrt{-5})$ with the determinant $-3$, so $E$ is diagonal wherever one may divide by $3$. A drill does the same where one may divide by $2$. The determinant $\det(1+(T-1)E)$ is the surprise of the page. Let the reader multiply two of the matrices $1+(T-1)E$ and $1+(S-1)E$ first. That determinants respect products over every commutative ring is quoted. A finitely generated projective module is, on this page, one that is isomorphic to the image of such a matrix, which is the same as a direct summand of some $R^n$. The other descriptions in mod.exact.projective are named in one sentence with a link and are not used. That such modules have a basis over a ring with one maximal ideal is one sentence after the first theorem. In ring.near.projective prove that these modules are free on finitely many pieces. The other direction is long and may be folded, with a sentence on its new step, in which a map given on one piece is multiplied by a power of $f$ until it is defined everywhere. The refuted claim brings back the sequences of zeros and ones from the first page. Let the reader guess first, and then see the rank jump at points as near to $P$ as one likes, as the remark at the end of the witness says. Near each point and on finitely many pieces are different things, and this is the whole inquiry once more. The picture has the prime numbers $2$, $3$ and $5$ of $\mathbb Z/30$ with bars of the heights $0$, $1$ and $2$ for the rank. Close with x.ring.near.rank-modulo-thirty.

<a id="noetherian"></a>

### What can be proved about a ring whose ideals cannot climb for ever?

1. **What does finite generation give?** 8 atoms.
   - *Needs, traced:* [What are the parts and quotients of an order?](logic.md#order-laws)
2. **Why does one more variable do no harm?** 5 atoms.
   - *Needs, traced:* [How do chain conditions pass between rings?](#noetherian)
3. **What if ideals cannot descend either?** 10 atoms.
   - *Needs, traced:* [What do the maximal ideals of an Artinian ring decide?](#noetherian)
4. **What replaces prime factorisation for an ideal that is not a product of primes?** 4 atoms.
   - *Needs, traced:* [What may be checked near each point?](#local) · [What does finite generation give?](#noetherian)
5. **How do chain conditions pass between rings?** *(tangent)* 9 atoms.
   - *Needs, traced:* [What does finite generation give?](#noetherian)
6. **What do the maximal ideals of an Artinian ring decide?** 9 atoms.

<a id="integral"></a>

### What happens to the primes when the ring is enlarged?

1. **What is an integral element?** 3 atoms.
   - *Needs, traced:* [What can a calculation modulo $2$ say about real numbers?](#local)
2. **Which primes lie over a given one?** 4 atoms.
   - *Needs, traced:* [What do modules over such a ring look like?](#dedekind) · [Which rings have this property?](#dedekind) · [What is an integral element?](#integral) · [What can a calculation modulo $2$ say about real numbers?](#local) · [What may be checked near each point?](#local) · [What are the modules over a principal ideal domain?](#pid-modules) · [When is one element enough to generate an extension?](fields.md#separable) · [What do many coprime ideals give?](#split-ring) · [What does an extension look like from inside itself?](fields.md#symmetric-extension)

<a id="nullstellensatz"></a>

### When does a system of polynomial equations have a solution?

1. **What do points say about polynomials?** 6 atoms.
2. **Why are maximal ideals points?** 5 atoms.
   - *Needs, traced:* [What is an integral element?](#integral)
3. **How do equations and points mirror each other?** 3 atoms.
   - *Needs, traced:* [What do points say about polynomials?](#nullstellensatz) · [Why are maximal ideals points?](#nullstellensatz)

<a id="dimension-ring"></a>

### How many equations does it take to cut a space down to a point?

1. **What does one equation do?** 5 atoms.
   - *Needs, traced:* [Which primes lie over a given one?](#integral) · [What may be checked near each point?](#local) · [Why are maximal ideals points?](#nullstellensatz)
2. **What does the growth of a graded ring measure?** 2 atoms.
   - *Needs, traced:* [How does one count what overlaps?](combinatorics.md#counting-means) · [What does one equation do?](#dimension-ring) · [What is division by several polynomials?](#groebner) · [What does finite generation give?](#noetherian) · [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian) · [Why does one more variable do no harm?](#noetherian)
3. **How can algebra tell that a point is smooth?** 4 atoms.
   - *Needs, traced:* [What does Kähler's differential measure?](#dimension-ring) · [What does one equation do?](#dimension-ring) · [When do generators at one point generate?](#local) · [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian) · [Why are maximal ideals points?](#nullstellensatz) · [When is one element enough to generate an extension?](fields.md#separable)
4. **What does Kähler's differential measure?** 7 atoms.
   - *Needs, traced:* [When can two roots of an irreducible polynomial coincide?](fields.md#places-for-a-field) · [When is one element enough to generate an extension?](fields.md#separable)

<a id="completion"></a>

### What can be solved in power series that could not be solved before?

1. **What is a completion?** 6 atoms.
   - *Needs, traced:* [What does finite generation give?](#noetherian)
2. **When does a factorisation lift?** 5 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](numbers.md#approximations)
3. **What does a power series look like near a zero?** 4 atoms.
   - *Needs, traced:* [What is a completion?](#completion) · [When does $1+a+a^2+\cdots$ have a meaning?](#first-rings) · [What does a circle know about its inside?](analysis.md#holomorphic) · [Can fractions help to factor an integer polynomial?](#polynomials) · [Why does unique factorisation survive one more variable?](#polynomials) · [How does an integral count zeros?](analysis.md#residues) · [What happens near a hole?](analysis.md#residues)
4. **Are fractional exponents enough?** *(tangent)* 2 atoms.
   - *Needs, traced:* [When does a factorisation lift?](#completion)
5. **What does a complete ring contain?** *(tangent)* 2 atoms.
   - *Needs, traced:* [When does a factorisation lift?](#completion) · [What does the derivative detect?](fields.md#separable)

<a id="depth"></a>

### How long can independent equations continue?

1. **What is a regular sequence?** 4 atoms.
   - *Needs, traced:* [What does one equation do?](#dimension-ring) · [What do Tor and Ext continue?](algebra.md#extensions-modules) · [When do generators at one point generate?](#local) · [What does finite generation give?](#noetherian) · [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian)
2. **What does a resolution say about the ring?** 5 atoms.
   - *Needs, traced:* [What is a regular sequence?](#depth) · [How can algebra tell that a point is smooth?](#dimension-ring) · [What do Tor and Ext continue?](algebra.md#extensions-modules) · [When do generators at one point generate?](#local) · [When does the chain of relations among relations stop?](#syzygies)
3. **When does a ring have a duality with itself?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice) · [What is a completion?](#completion) · [What does chasing a diagram really prove?](algebra.md#exact) · [What do maps and tensor products keep of an exact sequence?](algebra.md#exact) · [Which modules lose nothing?](algebra.md#exact) · [When do generators at one point generate?](#local) · [What does finite generation give?](#noetherian) · [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian)

## Ideals as numbers

Where elements fail to factor, ideals succeed.

<a id="dedekind"></a>

### When is every ideal a product of primes?

1. **Which rings have this property?** 4 atoms.
   - *Needs, traced:* [What is a completion?](#completion) · [What is left if one looks only near a prime ideal?](#ideal-points) · [What is an integral element?](#integral) · [What can a calculation modulo $2$ say about real numbers?](#local) · [What may be checked near each point?](#local)
2. **What do modules over such a ring look like?** 2 atoms.
   - *Needs, traced:* [Which rings have this property?](#dedekind)
3. **How do primes split in a larger ring?** 3 atoms.
   - *Needs, traced:* [What do modules over such a ring look like?](#dedekind) · [Which rings have this property?](#dedekind) · [Which primes lie over a given one?](#integral) · [What are the modules over a principal ideal domain?](#pid-modules) · [When is one element enough to generate an extension?](fields.md#separable) · [What do many coprime ideals give?](#split-ring) · [What does an extension look like from inside itself?](fields.md#symmetric-extension) · [What does a prime split into if there is no number to divide it?](numbers.md#whole-numbers)

<a id="valuations"></a>

### What can be seen of a field through its valuations?

1. **When is divisibility a total order?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
2. **How are values of a polynomial bounded?** 2 atoms.
   - *Needs, traced:* [What is a tropical curve?](geometry.md#tropical)

<a id="k0"></a>

### When is a projective module free, and what does $K_0$ see of the difference?

1. **Which projective modules are not free?** 3 atoms.
   - *Needs, traced:* [Which rings have this property?](#dedekind) · [What do maps and tensor products keep of an exact sequence?](algebra.md#exact) · [When does the middle fall apart into the two ends?](algebra.md#sequences)
2. **When is a vector bundle a module?** 2 atoms.
   - *Needs, traced:* [What does a clutching map glue?](topology.md#bundles) · [Where do all bundles come from?](topology.md#bundles) · [What does an invertible derivative give?](analysis.md#implicit) · [Which projective modules are not free?](#k0)
3. **What measures the failure to be free?** 4 atoms.
   - *Needs, traced:* [Which rings have this property?](#dedekind) · [Which projective modules are not free?](#k0) · [What are the modules over a principal ideal domain?](#pid-modules)

## Ideals by machine

Existence theorems turned into procedures.

<a id="groebner"></a>

### How can a machine decide whether a polynomial lies in an ideal?

1. **What is division by several polynomials?** 4 atoms.
2. **When is a set of generators good enough?** 3 atoms.
   - *Needs, traced:* [What is division by several polynomials?](#groebner)
3. **How are unknowns eliminated?** 3 atoms.
   - *Needs, traced:* [Can fractions help to factor an integer polynomial?](#polynomials)

<a id="syzygies"></a>

### What relations hold among the relations?

1. **When does the chain of relations among relations stop?** 5 atoms.
   - *Needs, traced:* [What do Tor and Ext continue?](algebra.md#extensions-modules)

<a id="invariants"></a>

### When do finitely many invariants suffice?

1. **Which polynomials survive every permutation?** 6 atoms.
2. **Why are there finitely many generators?** 3 atoms.
   - *Needs, traced:* [Why does one more variable do no harm?](#noetherian)
3. **How are invariants counted?** 2 atoms.
   - *Needs, traced:* [How is a character table filled in?](groups.md#characters) · [What does one equation do?](#dimension-ring) · [When is there a basis of eigenvectors?](linear.md#invariant) · [Why are there finitely many generators?](#invariants)
4. **What are the invariants of the solids and of matrices?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What can be made of a single permutation if one may rename the points?](groups.md#alternating) · [Which polynomials survive every permutation?](#invariants) · [Can one watch less of an icosahedron and still see a group?](groups.md#larger-specimens)

<a id="real-roots"></a>

### How are the real roots of a polynomial counted?

1. **What do signs of coefficients show?** 4 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin)
2. **Where do the roots of the derivative lie?** 1 atoms.
3. **Why is Fermat's equation easy for polynomials?** *(tangent)* 2 atoms.

## What a ring acts on

Modules, first over good rings and then over all.

<a id="modules-first"></a>

### What do the modules of a ring say about it, and how do they pass to another ring?

All modules together know their ring completely. A rule that is given on every module and respects all linear maps is multiplication by one ring element. Often a single module is enough. A module can also be handed to another ring, by keeping its generators and relations and taking the new ring as scalars. This is a tensor product, and tensor products may lose submodules. Every construction on modules that keeps cokernels, direct sums and sums of maps is a tensor product, though not always with a ring. So it is known from its value at the ring together with the way the ring acts there.

*What belongs here.* A reading belongs if it asks what modules say about their ring, or how a module passes from one ring to another. Which modules lose nothing in exact sequences belongs with the next inquiry on exactness, where flat, projective and injective modules are defined. Equivalences between the modules of two rings belong with Morita's theorem, and what is lost further to the left belongs with Tor.

1. **Which rules work on all modules at once?** 3 atoms.
   - *Answer:* Only the multiplications by one element of the ring, the same for all modules. If the rule is asked for fewer modules, there may be more rules. For the finite abelian groups a rule is a system of remainders, one modulo each $n$, that fit together. Some of them, such as the one of the opening, come from no integer.
   - *Opening:* Multiply by $0!+1!+2!+3!+\cdots$ on a clock. With $12$ hours this makes sense, since $4!$, $5!$ and all later ones are $0$ there. It is multiplication by $10$. With $7$ hours it is multiplication by $6$, and with $5$ hours by $4$. So the endless sum acts on every clock, and even on every finite abelian group, and it agrees with every homomorphism, so $f(t(x))=t(f(x))$ if $t$ is the endless sum. Which integer is it?
   - *Afterwards the reader can* refute a recipe with one well-chosen linear map, and prove for another one that it agrees with all linear maps
   - *Afterwards the reader can* find the ring element behind a rule from its value at $1$
   - *Afterwards the reader can* describe a rule on a class of modules by residues, and decide whether it comes from one ring element
   - *Needs* [What can one element generate?](#ring-actions): Linear maps out of the ring are elements of the module, and maps out of $R/I$ are elements that $I$ kills.
   - *Helped by* [What is a rule that works for all groups alike?](categories.md#same-everywhere): The same question for all groups, where the rules are the powers. The page recalls the answer for abelian groups in two lines.
   - *Leads to* [What happens if the digits go on to the left?](numbers.md#approximations): Ask only the finite abelian groups whose order is a power of $p$. By the theorem of this page the rules are the systems of remainders modulo $p,p^2,p^3,\dots$ that fit together, and these are the $p$-adic integers.
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): Taking $e^T$ is a rule for all operators $T$ on complex spaces of finite dimension. By the same theorem $e^T$ is a polynomial in $T$ on each space, although no single polynomial serves for all of them.
   - *For the writer:* Say first what a rule is. It gives a map $t_M:M\to M$ for each module, with no condition except $f(t_M(m))=t_N(f(m))$ for all linear $f$. The opening is answered by none, and the reader may find the reason, since modulo $m!$ the sum of the first $m$ factorials is much smaller than $m!$. The wrong turn is that with fewer groups the theorem should hold all the more. Let the reader run the old proof on the opening. It asks $\mathbb Z$ what becomes of $1$, and $\mathbb Z$ is not finite, so nobody may be asked. Fewer modules also mean fewer conditions. Teach the one line $t(m)=t(\varphi(1))=\varphi(t(1))$, and let the reader notice that $t$ was never assumed to be additive in the second theorem and that the first does not use it either. From ring.morita.centre take part (a) only, in words. Multiplication by $r$ is a rule, but it is itself linear on every module only if $r$ commutes with the whole ring. The picture shows clocks with $2$, $6$, $24$, $120$ hours and so on, each with an arrow to the one before and with one hand, all in agreement. Beside them stands the number line with the points $0$, $4$, $10$, $34$ that serve the first clocks. They run away to the right, and no point serves all. Close with x.mod.scalars.halving. Its last part has the recipe that looks like a rule and is none.
2. **What becomes of a module when another ring is to act?** 1 atoms.
   - *Answer:* It keeps its generators and relations, and the coefficients are taken from the new ring. For a homomorphism $R\to S$ this module is $S\otimes_RM$. Every linear map from $M$ to a module over $S$ comes, by $m\mapsto1\otimes m$, from exactly one $S$-linear map. Dividing by $IM$ and forming fractions are two cases. New elements may appear and old ones may become $0$.
   - *Opening:* On a clock with $3$ hours no quarter turn can act, for a quarter turn done twice is $-1$, and $-1$ is not a square modulo $3$. So make room for it, and write $a+bi$ with $a$ and $b$ modulo $3$. That makes $9$ elements, and they even form a field. On a clock with $5$ hours nothing is missing, since multiplication by $2$ is a quarter turn already. What does the same recipe do there?
   - *Afterwards the reader can* compute what becomes of a module over another ring from generators and relations
   - *Afterwards the reader can* prescribe a linear map on the new module by its values on the old one
   - *Afterwards the reader can* decide in examples whether elements are added, stay or become $0$
   - *Needs* [When does a module have a basis?](#ring-actions): Generators and relations, and maps that are prescribed on them.
   - *Needs* [What can one element generate?](#ring-actions): The quotient $M/IM$ as a module over $R/I$.
   - *Needs* [What changes over a ring?](linear.md#tensors): The tensor product over a ring that need not commute, by balanced maps.
   - *Helped by* [What does a tensor product do to maps?](linear.md#tensors): More numbers for a vector space, where a basis stays a basis.
   - *Helped by* [What may be checked near each point?](#local): Modules of fractions.
   - *Leads to* [What is adjoint to restriction?](groups.md#induction): If the rings are the group algebras of a subgroup and of the group, the extended module is the induced representation, and part (a) of the theorem is Frobenius reciprocity for it.
   - *Leads to* [What does a form of an object look like?](fields.md#descent): Which objects over the larger field come from below, and from how many?
   - *Leads to* [What else becomes zero?](#kill): Imposing an equation on a ring and on its modules is the case $S=R/I$.
   - *For the writer:* The wrong turn is that $\mathbb Z/5$ stays as it is, since $i$ acts on it already. But the recipe does not add what is missing. It adds freely and gives $25$ elements. They are two copies of $\mathbb Z/5$, and $i$ acts as $2$ on one and as $3$ on the other. The step that breaks is $i\otimes m=1\otimes2m$. Only integers may cross the sign, and $i$ is none. Show then $\mathbb Q\otimes\mathbb Q\cong\mathbb Q$, where nothing is added, because in the module $\mathbb Q$ one can divide already, and in one way only. In $\mathbb Q\otimes\mathbb Z\cong\mathbb Q$ much is added, and in $\mathbb Q\otimes\mathbb Z/2=0$ all is lost. For the examples the rings commute. The sides matter only in the theorem, and one line says so. The proof that teaches most is Step 3 of the theorem, two maps in opposite directions, written down from generators and relations. Say that the universal property is met here once more, now with a change of ring. The picture shows the clock with three hours and its copy turned by a right angle, which span a grid of nine points closed up like a torus, and beside it the grid of $25$ points with the lines on which $i$ acts as $2$ and as $3$. Close with x.mod.scalars.two-names, where one relation counts over all fields except those of characteristic $2$. Its part (b) has an element that disappears, and so it leads to the next page.
3. **What does a tensor product keep, and what does it destroy?** 3 atoms.
   - *Answer:* It keeps surjections, cokernels and direct sums, and so it can be calculated from generators and relations. It may destroy injectivity. If one calculates modulo $r$, then what is lost from a submodule $A$ of $B$ is measured by the elements of $B/A$ that $r$ kills, where two of them count as one if their difference comes from an element of $B$ that $r$ kills.
   - *Opening:* Different integers have different six-folds. On a clock with $8$ hours this is no longer true. The six-folds of $0,1,2,\dots,7$ are $0,6,4,2,0,6,4,2$, so $4$ is lost, its six-fold is $0$. With $5$ hours nothing is lost but $0$ itself, and with $9$ hours $3$ and $6$ are lost. Passing from the integers to the clock is a tensor product, and it has made an injective map one that is not. Can one see in the integers, before any clock is chosen, what will be lost?
   - *Afterwards the reader can* decide which elements of a submodule are lost modulo $n$, and count them
   - *Afterwards the reader can* see from the quotient that nothing is lost, and otherwise find out whether an element of the quotient is to blame
   - *Afterwards the reader can* explain why the same signs $a\otimes m$ can mean $0$ in one tensor product and not in another
   - *Needs* [What becomes of a module when another ring is to act?](#modules-first): $R/r\otimes M$ is $M/rM$, and a module over another ring is given by the old generators and relations.
   - *Needs* [What changes over a ring?](linear.md#tensors): Balanced maps, by which one proves that a tensor is not $0$.
   - *Needs* [What does it mean that an arrow kills exactly what arrives?](algebra.md#sequences): Exact sequences and cokernels.
   - *Leads to* [Which modules lose nothing?](algebra.md#exact): For which factors is nothing ever lost?
   - *Leads to* [What do Tor and Ext continue?](algebra.md#extensions-modules): The suspects, that is the elements of $B/A$ that $r$ kills, form a module of their own. For the integers and $r=n$ it is Tor of $\mathbb Z/n$ and $B/A$. What is lost is this module modulo the part that comes from $B$.
   - *Leads to* [Why has a boundary no boundary?](topology.md#homology): A projective plane can be made of $6$ points, $15$ edges and $10$ triangles. With integers no combination of triangles except $0$ has the boundary $0$. Modulo $2$ the sum of all ten has, since each edge lies in two triangles. The theorem of this page explains it. The boundary map is injective, and the element to blame is a loop that is no boundary although its double is one.
   - *For the writer:* The wrong turn is that $M\otimes A$ lies in $M\otimes B$ if $A$ lies in $B$, since the tensors are written the same way. The witness of mod.scalars.false-inclusion has the place where it breaks. In $\mathbb Z/2\otimes2\mathbb Z$ the tensor $1\otimes2$ is not $0$, and in $\mathbb Z/2\otimes\mathbb Z$ it is, because there the $2$ may cross and leave $1$ behind. A larger module allows more crossings. Keep the factor on the left on the whole page. Prove what is kept by elements, part (b) of mod.scalars.right-exact, calculate $\mathbb Z/6\otimes\mathbb Z/4$ from $\mathbb Z\to\mathbb Z\to\mathbb Z/4\to0$, and take the other parts in a few lines. The theorem mod.exact.tensor is the commutative case and has a second proof by maps, which the text names. For $R/r$ as factor say in a line that $R/r\otimes A\cong A/rA$ and $R/r\otimes B\cong B/rB$ fit the maps. The proof that teaches most is the one of mod.scalars.lost. Give the two parts fixed names. In the opening the lost element is $4$, and the culprit is $3$ in $\mathbb Z/6$, with $6\cdot4=24=8\cdot3$. A lost element is $rb$ with $b$ outside $A$, so the culprit sits in the quotient, where nobody looked. It is guilty only if no element of $b+A$ is killed by $r$. For other factors than $R/r$ the page says that the question goes on. The picture shows the integers wound around a clock with eight hours, and below it $A\subseteq B$ with a point $b$ outside $A$ whose $r$-fold lies in $A$. The word flat is not used. Close with x.mod.scalars.blame, where a quotient with elements of finite order can be innocent.
4. **How much of a construction is known from one value?** 1 atoms.
   - *Answer:* All of it, if the construction respects sums of maps, cokernels and direct sums. Then it is the tensor product with its value at the ring, on which the ring acts from the right through its own multiplications. For the integers the group alone is enough. If cokernels are not kept, the value at the ring may say almost nothing. If only infinite direct sums are not kept, it still decides the modules with finitely many generators and relations.
   - *Opening:* Someone has a construction that makes an abelian group from every abelian group and a homomorphism from every homomorphism. It respects composites and sums of maps, cokernels and all direct sums, also infinite ones. They tell you one value. The group of integers goes to $\mathbb Z/6$. Then you can say that $\mathbb Z/4$ goes to a group of two elements, $\mathbb Z/35$ to $0$ and $\mathbb Q$ to $0$. How can you know?
   - *Afterwards the reader can* test a construction for the two conditions, and refute them with one exact sequence or one direct sum
   - *Afterwards the reader can* find the module with which a given construction is a tensor product
   - *Afterwards the reader can* compute the values of such a construction from a presentation
   - *Needs* [What does a tensor product keep, and what does it destroy?](#modules-first): A tensor product keeps cokernels and direct sums.
   - *Needs* [When does a module have a basis?](#ring-actions): Every module is a quotient of a free module.
   - *Helped by* [What must a construction do to maps?](categories.md#same-everywhere): Constructions that act on maps are functors. The page writes the conditions out.
   - *Helped by* [Which rules work on all modules at once?](#modules-first): There a family of maps is known from its value at the ring.
   - *Leads to* [Why do matrices have the modules of their entries?](algebra.md#morita): An equivalence between the modules of two rings satisfies the conditions. So it is a tensor product, and one only has to ask with which modules.
   - *Leads to* [What are presheaves for?](categories.md#yoneda-density): A functor on presheaves that keeps colimits is known from its values at the representable ones. The two proofs are alike, by gluing from the simplest objects. For modules there is addition besides, and one object with its maps to itself is enough.
   - *For the writer:* This is a theorem of Eilenberg and Watts. The wrong turn is to compute every construction in this way. For the elements that $2$ kills the value at $\mathbb Z$ is $0$, so all values should be $0$, but $\mathbb Z/2$ keeps both its elements. The step on relations breaks, because $\mathbb Z\to\mathbb Z/2$ is onto and the map between the killed elements is not. The other near miss is all sequences in $M$. Here cokernels are kept, and infinite direct sums are not, since the sequence $e_1,e_2,\dots$ of the basis elements lies in no finite part of the sum. So the formula fails at $\mathbb Q$, where the sequence $1,\frac12,\frac13,\dots$ has no common denominator. The proof has three steps and the reader has made each of them before, the ring, sums of copies, relations. The picture draws them as $R$, $R^{(I)}$ and $M$ in one row, with the construction applied in the row below, and only the first place in the lower row is filled in. Say with $K[t]$ why the action at the ring is needed. If $t$ acts on $K$ as $0$ or as $1$, the two constructions have the same group at the ring and differ at $K[t]/(t)$. Say in one line that if a second ring acts on all values and all maps respect this, everything is linear over it. Close with x.mod.scalars.recognise.
5. **Can one module know its whole ring?** 2 atoms.
   - *Answer:* Say that a module knows its ring if every additive map that commutes with all its linear maps is multiplication by exactly one element of the ring. It is enough that values of linear maps from the module to the ring add up to $1$. For an operator $T$ on a space of finite dimension the ring consists of the polynomials in $T$, and the condition always holds. So what commutes with everything that commutes with $T$ is a polynomial in $T$. The rational numbers do not know the integers.
   - *Opening:* A space with an operator $T$ is a module over the polynomials in $T$, and its linear maps are the matrices that commute with $T$. Take $T=\begin{pmatrix}1&1&0\\0&1&0\\0&0&1\end{pmatrix}$ with entries modulo $3$. Many matrices commute with it, $243$ of $19683$, and most of them are not polynomials in $T$. Someone tells you only these $243$ and not $T$. Which matrices commute with all of them, and could you find out in this way which ring was acting?
   - *Afterwards the reader can* find all matrices that commute with a small matrix, and all that commute with these
   - *Afterwards the reader can* find linear maps from a module to its ring whose values add up to $1$, or show that there are none
   - *Afterwards the reader can* decide in examples whether an abelian group knows the integers
   - *Needs* [Which rules work on all modules at once?](#modules-first): The proof is repeated with one module that has to do the work of all.
   - *Needs* [When does one vector carry the whole operator?](linear.md#annihilate): Some vector has the minimal polynomial of the operator as its own, and an operator can commute with $T$ without being a polynomial in $T$.
   - *Needs* [What if polynomials are the scalars?](linear.md#annihilate): A space with an operator is a module over the polynomials, and the operators that commute with it are the linear maps.
   - *Needs* [What can one element generate?](#ring-actions): A module that $\mu(T)$ kills is a module over the polynomials modulo $\mu$.
   - *Needs* [Why is there always a basis?](linear.md#basis): Independent vectors can be completed to a basis, so a functional may be prescribed on them.
   - *Helped by* [How much must two subspaces share?](linear.md#dimension): Each linear condition lowers the dimension by at most one.
   - *Leads to* [Why do matrices have the modules of their entries?](algebra.md#morita): Modules whose linear maps reach $1$ in this sense are half of what is needed to replace a ring by another one without changing its modules.
   - *Leads to* [Which matrices generate everything?](#semisimple): For an algebra of operators under which a space of finite dimension is a sum of simple modules, commuting twice gives back the algebra as well. The maps to the algebra exist there too, because every submodule of a sum of simple modules has a complement.
   - *Leads to* [What do commutants see?](analysis.md#operator-algebras): For an algebra of operators on a Hilbert space that contains $1$ and all adjoints, commuting twice gives the algebra together with its limits, in the sense of convergence at each vector. The theorem is not a case of this one.
   - *For the writer:* Do the matrix by hand first. The five free entries come from one comparison, and then three of the matrices are enough to leave only $a+bE_{12}$, the polynomials in $T$. A drill is the diagonal matrix with $1,1,2$. Then ask what was used. The old proof sends $1$ from the ring to every place, and the ring is not there. What can play the part of $1$ is a vector $v$ with a linear map $u$ to the ring and $u(v)=1$, since then $x\mapsto u(x)m$ carries $v$ to $m$. For the matrix take $v=e_2$, let $\varphi$ read off the first coordinate, and $C$ is the span of $e_3$. The example on columns shows why a sum may be needed, and that $t$ must now be assumed to be additive. The wrong turn is that it should be enough if no scalar but $0$ kills the module. Halving on $\mathbb Q$ refutes it, and the proof stops at its first line, because every additive map $\mathbb Q\to\mathbb Z$ is $0$. Do not turn this into a test. The fractions with squarefree denominators do not reach $1$ either, and they know the integers. The picture has three clouds. The polynomials in $T$ lie inside the matrices that commute with $T$, and commuting once more leads back exactly to the polynomials. For the triangular matrices it leads back to a larger cloud. Close with x.mod.scalars.who-knows. In its first part the group knows $\mathbb Z/n$ and not $\mathbb Z$, and its last part returns to the systems of remainders of the first page, now without a condition.

<a id="pid-modules"></a>

### What does linear algebra become when division is not allowed?

1. **Which matrices are equivalent over the integers?** 3 atoms.
   - *Needs, traced:* [Which abelian groups can always be divided?](groups.md#infinite-abelian) · [What are the modules over a principal ideal domain?](#pid-modules)
2. **What are the modules over a principal ideal domain?** 3 atoms.
3. **One theorem, two uses: abelian groups and operators** *(bridge)* 5 atoms.
   - *Needs, traced:* [Which matrices are equivalent over the integers?](#pid-modules)
   - Joins: [When are two operators the same up to a change of basis?](linear.md#canonical) · [Which polynomial equations does an operator satisfy?](linear.md#annihilate)

## Rings that do not commute

A ring through its simple modules.

<a id="semisimple"></a>

### When does every module fall into simple ones?

1. **What does Schur's lemma say of a ring?** 4 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
2. **Which matrices generate everything?** 6 atoms.
3. **When does a group algebra fall apart?** 2 atoms.
   - *Needs, traced:* [What is an antipode?](algebra.md#hopf-algebras) · [What do integrals average?](algebra.md#hopf-algebras) · [What does Schur's lemma say of a ring?](#semisimple)

<a id="radical"></a>

### What is left of a ring when its simple modules see nothing?

1. **What is the Jacobson radical?** 4 atoms.
   - *Needs, traced:* [Can a space be found again in its ring of functions?](#ideal-points) · [What does Schur's lemma say of a ring?](#semisimple) · [Can a function be zero at every point and not be zero?](#spectrum)
2. **When does a law on powers force commutativity?** *(tangent)* 1 atoms.

<a id="weyl"></a>

### What ring do multiplication by $x$ and differentiation generate?

1. **Why can position and momentum not be matrices?** *(bridge)* 6 atoms.
   - Joins: [What can a measurement find?](physics.md#measurement) · [Which polynomial equations does an operator satisfy?](linear.md#annihilate)

<a id="ore"></a>

### When can fractions be formed without commutativity?

1. **When is there a common multiple for every two denominators?** 4 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice) · [What does a group become if one may also add?](groups.md#complete-reducibility) · [What does Schur's lemma say of a ring?](#semisimple)
