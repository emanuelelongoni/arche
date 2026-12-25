<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Fields

A tree from ruler and compass to groups of infinite extensions, with division algebras as its last branch.

## Small fields in large ones

Where the subject begins. A larger field is a space over a smaller one, and it is known by its places in a still larger one.

<a id="seen-from-below"></a>

### What is a larger field, seen from a smaller one?

A vector space whose vectors can also be multiplied. If its dimension is finite, linear algebra answers questions about numbers: a ring without zero divisors is already a field, every element satisfies an equation, and degrees multiply. An element outside such a finite extension may satisfy no equation at all, and then it behaves like a variable. The elements that do satisfy one form a field of their own. An element of the larger field that is a root of a polynomial over that field already lies in it.

*What belongs here.* A reading belongs if it looks at the larger field from the smaller one, by dimension or by equations over the small field. Maps from one extension to another, and symmetries, are the next inquiries. What can be reached with ruler and compass, and the systematic use of the degree, belong to the inquiry on adjoining a root.

1. **What does a small field see in a larger one?** **Exists:** `dev.fld.extensions.finite-domain.room-to-divide`. 3 atoms.
   - *Answer:* A vector space, and for each element a linear map, the multiplication by it. If a ring that contains the small field has no zero divisors and only finitely many coordinates, this is enough to divide: a multiplication that loses nothing reaches everything. The space alone does not tell $\mathbb Q(\sqrt2)$ from $\mathbb Q(\sqrt3)$, the multiplications do. With two coordinates the larger field comes from one square root, at least when $1+1\ne0$.
   - *Opening:* Is $\frac1{1+\sqrt2+\sqrt3}$ of the form $w+x\sqrt2+y\sqrt3+z\sqrt6$ with rational $w,x,y,z$? One can be certain that it is before knowing a single one of the four numbers.
   - *Afterwards the reader can* find a basis and the degree of a field reached in two steps
   - *Afterwards the reader can* invert an element by solving linear equations over the small field, and say beforehand why they have a solution
   - *Afterwards the reader can* decide when two square roots generate the same field
   - *Afterwards the reader can* say why $K[X]$ and $K\times K$ are not fields although each satisfies one of the two hypotheses
   - *Afterwards the reader can* say why the field with four elements is not made by a square root
   - *Needs* [When does a family give every vector exactly one name?](linear.md#basis): What a basis is.
   - *Needs* [How is one basis exchanged for another?](linear.md#dimension): All bases have the same size.
   - *Helped by* [What else becomes zero?](rings.md#kill): In a commutative ring, setting $a$ equal to zero makes everything zero exactly if some multiple of $a$ is $1$. So a commutative ring with $1 \ne 0$ is a field exactly if this happens for every $a \ne 0$.
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): The ring $K \times K$ has zero divisors, since $(1,0)(0,1) = (0,0)$. One meets it in polynomials: if $a \ne b$ in $K$, the values at $a$ and at $b$ identify $K[X]/((X-a)(X-b))$ with $K \times K$.
   - *Leads to* [What can one new element satisfy?](#seen-from-below): The second proof for inverses uses one equation. Which elements have one?
   - *Leads to* [What does equal dimension buy?](linear.md#dimension): Let a commutative ring contain a field $K$ and have finite dimension over it. Multiplication by $a$ is a linear map of the ring to itself. If it is injective, it is surjective, so it reaches $1$, and $a$ has an inverse.
   - *For the writer:* The picture is multiplication by $1+i$ on the plane $\mathbb C$ over $\mathbb R$: the grid is turned and stretched, nothing is folded together, and so every point is reached. Order the page so that the product of two bases comes before the four numbers. The facts from elsewhere are the notion of a basis, that all bases have the same size, that in a space of dimension 2 two independent vectors are a basis, and that an injective linear map of a finite-dimensional space to itself is surjective. Basis and dimension are defined in the inquiries *basis* and *dimension*, which the page links. The field with four elements is given by its two tables. That it is a quotient of a polynomial ring is explained in the next reading. The word characteristic is new to a beginner. Say "$1+1\ne0$", and give the name afterwards. The problem on cube roots in a denominator (x.fld.extensions.denominator) belongs at the end.
2. **What can one new element satisfy?** **Exists:** `dev.fld.extensions.one-element.one-equation-or-none`. 4 atoms.
   - *Answer:* Either no polynomial equation over the small field, and then it generates a copy of the rational functions. Or exactly one irreducible monic equation, of which all others are multiples. Then the polynomials in the element already form a field, and the number of coordinates is the degree of that equation.
   - *Opening:* Of a number $a$ you know only that $a^3=2$. Which equations for $a$ with rational coefficients are true? You need not ask whether $a$ is the real root or one of the two others: the answer is the same, and one equation decides them all.
   - *Afterwards the reader can* decide whether a given polynomial is the minimal polynomial of an element, in four ways
   - *Afterwards the reader can* compute in $K(a)$ with the powers of $a$ below the degree
   - *Afterwards the reader can* say how the minimal polynomial changes when the base becomes larger
   - *Afterwards the reader can* explain why two roots of one irreducible polynomial cannot be told apart over the small field, though they may generate different fields
   - *Needs* [What does a small field see in a larger one?](#seen-from-below): The degree, and why finite dimension gives inverses.
   - *Needs* [What is a polynomial ring for?](rings.md#kill): Let $R$ be a commutative ring inside a commutative ring $S$. Putting an element $s$ of $S$ in the place of $X$ is a ring map from $R[X]$ to $S$, and every $s$ is allowed.
   - *Needs* [How does one adjoin a root?](rings.md#kill): If $f$ is irreducible over $K$, then $K[X]/(f)$ is a field in which $f$ has a root. If a larger field of $K$ already contains a root $a$ of $f$, then the ring $K[a]$ in it is a copy of this quotient.
   - *Helped by* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): Let $a$ lie in a field that contains $K$. Then $f \mapsto f(a)$ is a ring map from $K[X]$ whose kernel consists of the polynomials that vanish at $a$. So the ring $K[a]$ of its values is $K[X]$ modulo this kernel.
   - *Leads to* [Why is there no preferred square root of minus one?](#places-for-a-field): Two roots of one irreducible polynomial give two embeddings of one field.
   - *Leads to* [What is algebraic independence?](#transcendence): The same alternative for several elements at once.
   - *Leads to* [When does one vector carry the whole operator?](linear.md#annihilate): In finite dimension the polynomials $f$ with $f(T)v = 0$ are the multiples of one, like those that vanish at an algebraic number. If its degree is $n$, then $v, Tv, \ldots, T^{n-1}v$ are independent. But here the polynomial may be reducible.
   - *For the writer:* The minimal polynomial is defined inside the first statement (the older definition is fld.choices.generator). The picture is a table for $a^3=2$: the rows $1,a,a^2$, and below them $a^3=2$, $a^4=2a$, which fall back on the first rows. Division with remainder does this for every polynomial. For a transcendental element the table never folds back. The statement calls a polynomial irreducible: for polynomials over a field say that it is not constant and not a product of two polynomials of smaller degree. Give (a) and (b) of the first statement as two results on the page, the algebraic case first. The kernel of a ring map, the theorem that its classes are the image, and the fact that every ideal of $K[X]$ has one generator (ring.ideals.polynomial-pid) are used from elsewhere and must be named, with division with remainder. The existence of transcendental numbers is only mentioned: set.size.algebraic proves it. The problem on odd degree (x.fld.extensions.square) belongs here.
3. **Why does the sum of two roots satisfy an equation too?** **Exists:** `dev.fld.extensions.algebraic-elements.sum-of-two-roots`. 4 atoms.
   - *Answer:* Because both roots live in one extension of finite degree, and there every element has an equation: its powers have no room to be independent. The equation can be written down as well. Multiplication by the sum is a matrix over the small field, and its characteristic polynomial does it. So the algebraic elements form a field, and an element of the larger field that satisfies an equation with algebraic coefficients is algebraic itself.
   - *Opening:* $\sqrt2$ is a root of $X^2-2$ and $\sqrt[3]3$ of $X^3-3$. Of which polynomial with rational coefficients is $\sqrt2+\sqrt[3]3$ a root? It is not clear that there is one. The smallest has degree 6.
   - *Afterwards the reader can* prove that an element is algebraic without finding its equation
   - *Afterwards the reader can* find an equation for a sum or a product by a matrix
   - *Afterwards the reader can* bound a degree from above by a product and from below by divisibility
   - *Afterwards the reader can* give an algebraic extension that is not finite, and say what goes wrong in the attempt to prove that there is none
   - *Needs* [What can one new element satisfy?](#seen-from-below): Algebraic means that the element generates an extension of finite degree.
   - *Needs* [What does a small field see in a larger one?](#seen-from-below): Degrees multiply in a tower.
   - *Leads to* [Does a root of one equation help with another?](#adjoin): The degree used as an obstruction.
   - *Leads to* [Which lengths are out of reach?](#constructible): The first famous use. A length that ruler and compass reach has a power of 2 as its degree.
   - *Leads to* [Why does an operator satisfy its own polynomial?](linear.md#annihilate): Let a field have finite dimension over a smaller field $K$. Multiplication by an element $c$ is a linear map, and it satisfies its characteristic polynomial. Applied to $1$, this says that $c$ is a root of this polynomial over $K$.
   - *For the writer:* The passage from the finite degree to an infinite extension is where a closure is met: inside a fixed larger field, the elements that are algebraic over the algebraic elements are algebraic, so taking them twice gives nothing new. Name the idea of a closure operator here. Lane w2 defines the word. The picture is the grid of the products $a^ib^j$ with an arrow for multiplication by $a$ to the right and one for $b$ upwards, and with the last column and the last row folded back by the two equations. For $\sqrt2$ and $\sqrt[3]3$ it has six points. The second proof and the matrix need determinants, the adjugate matrix and eigenvalues. The page recalls each in one sentence, and a reader without determinants can leave this part out. Eisenstein's criterion is stated in the refuted claim. Trace and norm are the trace and the determinant of the matrix $M_a$. Lane w8 defines them, and this page should not. The problems are x.fld.extensions.coprime and x.fld.extensions.sum-and-product.

<a id="places-for-a-field"></a>

### How does a field fit into a larger one?

By sending roots to roots. A finite extension $L$ of $K$ has at most as many embeddings over $K$ into a field $\Omega$ as its degree. Two things can go wrong. A root may be missing in $\Omega$, or two roots may coincide. If in every larger field all embeddings have the same image, the extension is normal. If the full number of embeddings occurs somewhere, it is separable. Two splitting fields of one polynomial are isomorphic, but in general there is more than one isomorphism, and then one has to choose.

*What belongs here.* A reading belongs if it asks which embeddings an extension has, how many, and where their images lie. The automorphisms as a group that acts, and Galois extensions, are the next inquiry.

1. **Why is there no preferred square root of minus one?** **Exists:** `dev.fld.embeddings.splitting-unique.no-preferred-root`. 4 atoms.
   - *Answer:* Because the field generated by one root of an irreducible polynomial can be embedded with that root going to any other root, and nothing said over the small field distinguishes them. So the field generated by all roots of a polynomial is determined up to isomorphism, but in general there are several isomorphisms. The isomorphisms between two copies are a torsor under the automorphisms of one copy.
   - *Opening:* You build the complex numbers from the real ones and a letter $x$ with $x^2=-1$. A friend builds them from the real ones and a letter $y$ with $y^2+y+1=0$. You both have the same field. You ask which of your friend's numbers is your $x$. There are two right answers, and no reason to prefer one of them.
   - *Afterwards the reader can* find all embeddings of a field generated by one element, by finding roots
   - *Afterwards the reader can* extend an embedding step by step, and say when it gets stuck
   - *Afterwards the reader can* explain what is unique about a splitting field and what is not
   - *Afterwards the reader can* bound the degree of a splitting field by a factorial
   - *Needs* [What can one new element satisfy?](#seen-from-below): The minimal polynomial says which equations an element satisfies, and every element of the field is a polynomial in it.
   - *Needs* [How does one adjoin a root?](rings.md#kill): How a field with a root is made.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): The isomorphisms between two objects of any kind are a torsor under the automorphisms of one of them, if there is one at all. This is a theorem, and it is the same theorem for sets, spaces and fields.
   - *Leads to* [When does a field have only one place in every larger one?](#places-for-a-field): Which extensions have only one image in every larger field?
   - *For the writer:* The picture is two copies of the plane of complex numbers, each with its two square roots of $-1$ marked, and two pairs of arrows between them. This is a first meeting with a torsor inside field theory: say that a group acts so that any two points differ by exactly one group element, give the two isomorphisms as the set of two points, and name the word then. Use only this: the set is not empty, and exactly one group element takes any point to any other. Say here in one sentence what $\operatorname{Aut}(L/K)$ is. Define the splitting field of one polynomial as the field generated by its roots, in a field where it splits. That it is the smallest such field is one more line. The bound by a factorial is a last section, an extra beside the question. Group is prior knowledge. The refuted claim comes after the second statement and shows the extension getting stuck. The first problem (x.fld.embeddings.isomorphic) belongs after the statement on one root.
2. **When does a field have only one place in every larger one?** **Exists:** `dev.fld.embeddings.normal.all-or-none`. 3 atoms.
   - *Answer:* When it contains, with one root of an irreducible polynomial, all of its roots. For finite extensions this is the same as to be generated by all roots of one polynomial. Such an extension is called normal. Every finite extension lies in a smallest normal one, generated by all its possible images.
   - *Opening:* The real field $\mathbb Q(\sqrt[3]2)$ has two companions among the complex numbers that look exactly like it when one calculates over $\mathbb Q$. The field $\mathbb Q(\sqrt2)$ has none. What makes the difference?
   - *Afterwards the reader can* decide in three ways whether a finite extension is normal
   - *Afterwards the reader can* find the normal closure of an extension and its degree
   - *Afterwards the reader can* carry automorphisms from a middle field up to a normal extension
   - *Afterwards the reader can* say which steps of a tower are normal if the whole is, and why two normal steps are not enough
   - *Needs* [Why is there no preferred square root of minus one?](#places-for-a-field): Embeddings extend where polynomials split.
   - *Leads to* [Which subgroups are kernels?](groups.md#homs): A subgroup is normal if all conjugations preserve it. In a finite Galois extension $L/K$ a middle field is normal over $K$ exactly if all automorphisms of $L$ over $K$ preserve it, and exactly if the subgroup that fixes it is normal.
   - *Leads to* [In how many ways does a field embed?](#places-for-a-field): The images may agree, but are there as many embeddings as the degree?
   - *For the writer:* The refuted claim fld.galois.false-tower says the same for Galois extensions, a word that comes later, so it is not shown here. Say once that a place is an image and an embedding is a map: $\mathbb Q(\sqrt2)$ has two embeddings into $\mathbb C$ and one place there. Put the example $\mathbb Q(\sqrt[3]2,\omega)$ before the statement on the fields between. The picture is the complex plane with the three cube roots of 2 at the corners of a triangle: one corner lies on the real line and generates a real field, and the two others generate two more fields. From the atom fld.galois.group only the notation $\operatorname{Aut}(L/K)$ for the group of the automorphisms that fix each element of $K$ is used here. Say it in a sentence. The rest of that atom belongs to the next inquiry. The problems are x.fld.embeddings.fourth-root, which contains the counterexample for two normal steps, and x.fld.embeddings.normal-lattice.
3. **In how many ways does a field embed?** **Exists:** `dev.fld.embeddings.count.consistent-choices`. 1 atoms.
   - *Answer:* In at most as many ways as its degree. In a large enough field the full number occurs exactly if the minimal polynomials of the elements have no multiple roots, and it is enough to check this for generators. For extensions of the rational numbers it is always so. In characteristic $p$ there is an extension of degree $p$ with a single embedding.
   - *Opening:* $\mathbb Q(\sqrt2,\sqrt3)$ has degree 4. It can be mapped into the complex numbers in four ways: one may change the sign of each root, or not. Is the number of ways always the degree?
   - *Afterwards the reader can* count the embeddings of an extension generated by several elements
   - *Afterwards the reader can* decide whether an extension is separable from its generators
   - *Afterwards the reader can* recognise a generator by its images, when the full number of embeddings exists
   - *Needs* [Why is there no preferred square root of minus one?](#places-for-a-field): An embedding of one more element is the choice of a root.
   - *Needs* [What does a small field see in a larger one?](#seen-from-below): Degrees multiply.
   - *Leads to* [When can two roots of an irreducible polynomial coincide?](#places-for-a-field): Over which fields can this happen at all?
   - *Leads to* [When is one element enough to generate an extension?](#separable): A generator is an element that all embeddings send to different places. Over an infinite field one finds one among the combinations of any generators.
   - *For the writer:* The picture is a tree that grows from the one embedding of $K$: at each step an embedding branches into as many as there are roots, and the leaves are the embeddings of $L$. For $\mathbb Q(\sqrt2,\sqrt3)$ it has four leaves, for the $p$th root of $t$ a single line. Give $p=5$ in words before the letter: in a field where $1+1+1+1+1=0$ a number has at most one fifth root, because $(x-y)^5=x^5-y^5$. The part on extensions of $\mathbb Q$ uses that every nonconstant polynomial over $\mathbb C$ is a product of factors of degree 1, a fact from analysis that is named, and that irreducible polynomials over $\mathbb Q$ have no multiple roots, which the next reading proves. The problem is x.fld.embeddings.generator.
4. **When can two roots of an irreducible polynomial coincide?** **Exists:** `dev.fld.embeddings.perfect.roots-coincide`. 3 atoms.
   - *Answer:* Only in characteristic $p$, and only if some element of the base field has no $p$th root there. In all other fields, which are called perfect, every algebraic extension is separable. Where it can happen, the elements for which it does not happen form a field, and separable steps compose.
   - *Opening:* A graph touches the axis where the function and its derivative vanish together. The derivative of a polynomial can be written down over any field, without limits. For an irreducible polynomial it can share a root only by being zero altogether.
   - *Afterwards the reader can* test a polynomial for multiple roots with its derivative
   - *Afterwards the reader can* decide which fields are perfect, and give one that is not
   - *Afterwards the reader can* show that sums and products of separable elements are separable without computing their equations
   - *Needs* [In how many ways does a field embed?](#places-for-a-field): Separable means that the full number of embeddings occurs.
   - *Needs* [Why does the sum of two roots satisfy an equation too?](#seen-from-below): The same two facts for algebraic elements.
   - *Leads to* [What can move when there is only one embedding?](#separable): What one can do where the embeddings do not see the extension.
   - *Leads to* [Why does the sum of two roots satisfy an equation too?](#seen-from-below): Separable elements form a field for the same kind of reason as algebraic ones. Both times one finite extension that contains the two elements is enough.
   - *For the writer:* Characteristic is a word from rings: the smallest number of ones with the sum 0, and 0 if there is none. The test with the derivative is shown with its proof in lines: by the product rule a multiple root of $f$ is a root of $f'$. If $f$ is irreducible and $f'\ne0$, then $f$ cannot divide $f'$, whose degree is smaller, so the two have no common root. If $f'=0$, every root is multiple. The picture is a parabola that touches the axis, beside $X^p-t=(X-b)^p$. The problem is x.fld.embeddings.perfect-up. Its second part uses that every field lies in an algebraically closed one, a fact from elsewhere that must be named.

<a id="symmetric-extension"></a>

### What makes an extension symmetric?

For an extension of finite degree: that it has as many automorphisms as its degree. The automorphisms permute the roots of polynomials over the small field, and they act freely on the embeddings into a large field. For some extensions this action reaches every embedding, and there are as many of them as the degree. These are the Galois extensions. The embeddings are then a torsor, and if the extension is used as its own new base, it falls apart into equal copies, one for each automorphism.

*What belongs here.* A reading belongs if a group of automorphisms acts in it, on roots, on embeddings or on a tensor product. Which fields lie between the two, and how they match the subgroups, is the inquiry on the correspondence. Finding the group of a given equation is the inquiry on the group of an equation.

1. **Which permutations of the roots are symmetries?** **Exists:** `dev.fld.symmetry.relations.which-permutations`. 2 atoms.
   - *Answer:* Those that keep every equation between the roots true, as long as its coefficients lie in the small field. Each root of an irreducible factor can be sent to every other root of this factor, and never to a root of another factor. But where one root goes may decide where the others go.
   - *Opening:* Write down the four complex roots of $X^4=2$: $c$, $ic$, $-c$, $-ic$. Four things can be permuted in 24 ways. The roots $c$ and $-c$ add up to zero, and so do $ic$ and $-ic$. How many of the 24 permutations keep these two pairs together?
   - *Afterwards the reader can* find the orbits of the automorphisms on the roots by factoring the polynomial
   - *Afterwards the reader can* find an equation that forbids a given permutation
   - *Afterwards the reader can* say what the group of $X^4-2$ does to the square of its roots
   - *Needs* [When does a field have only one place in every larger one?](#places-for-a-field): A splitting field contains all roots, and embeddings of a middle field extend to automorphisms.
   - *Needs* [In how many ways does a field embed?](#places-for-a-field): The number of automorphisms of the examples.
   - *Leads to* [How do you count orbits when the stabilisers differ?](groups.md#orbit-counting): The automorphisms of a splitting field permute the roots of the polynomial, and the orbits belong to its different irreducible factors. So the mean number of roots that an automorphism leaves in place is the number of these factors.
   - *Leads to* [What does the cubic show?](#group-of-equation): The same question for three roots, with a test for the group.
   - *Leads to* [When are there as many symmetries as the degree?](#symmetric-extension): The square has as many symmetries as the degree of its field. When does this happen?
   - *For the writer:* The picture is the square of the four roots in the complex plane with its two diagonals, and the quarter turn and one reflection drawn on it. Say that automorphism over $K$ means that every element of $K$ stays fixed. The word faithful is avoided in the statement: only the identity fixes every root. Polynomials in several variables appear only as expressions in the roots. The problem is x.fld.symmetry.three-pairs.
2. **When are there as many symmetries as the degree?** **Exists:** `dev.fld.symmetry.torsor.as-many-as-the-degree`. 1 atoms.
   - *Answer:* When nothing is missing and nothing coincides, that is, when the extension is normal and separable. Then there are as many embeddings into a large field as the degree, any two of them differ by exactly one automorphism, and only the elements of the small field stay fixed under all automorphisms. The last property is the definition of a Galois extension, and for finite extensions the others are equivalent to it.
   - *Opening:* $\mathbb Q(\sqrt[3]2)$ and $\mathbb Q(2\cos40^\circ)$ both have degree 3 over the rational numbers. The first has no symmetry except the trivial one. The second has three. What does the second one have that the first has not?
   - *Afterwards the reader can* say in four ways when a finite extension is Galois, and use the one that fits
   - *Afterwards the reader can* find the number of automorphisms and of embeddings of a given extension
   - *Needs* [When does a field have only one place in every larger one?](#places-for-a-field): Normal means that all embeddings have the same image.
   - *Needs* [In how many ways does a field embed?](#places-for-a-field): Separable means that the full number of embeddings occurs.
   - *Needs* [Why is there no preferred square root of minus one?](#places-for-a-field): A torsor, met there with two isomorphisms.
   - *Leads to* [What does a group of automorphisms fix?](#galois): Start from a group of automorphisms instead of from a small field.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): Let $L/K$ be a finite normal extension. From each embedding of $L$ over $K$ into a large enough field to each there leads exactly one automorphism of $L$ over $K$. Choose one embedding as origin, and each embedding has a name in the group.
   - *Leads to* [What do coverings, field extensions and actions have in common?](topology.md#coverings): The symmetries of a connected covering act freely on the points over a base point, and the covering is called normal if they act transitively. The automorphisms of a finite extension $L/K$ act freely on its embeddings, and transitively exactly if $L/K$ is normal.
   - *For the writer:* The picture is a row of dots for the embeddings, with an arrow for each automorphism: for $\mathbb Q(\sqrt[3]2)$ three dots and no arrow between different ones, for $\mathbb Q(\sqrt2,\sqrt3)$ four dots that are all joined. The number $2\cos40^\circ$ is a root of $X^3-3X+1$ (fld.galois.eg-cubics); with a root $a$ also $a^2-2$ is one. For the page only this is needed, not the discriminant used in that atom. Define Galois by the fixed field, as the definition does, and give the rest as the theorem. Number the parts of the statement as separate results. From the torsor atom only "exactly one group element" is used.
3. **What does an extension look like from inside itself?** **Exists:** `dev.fld.symmetry.tensor.one-coordinate-each`. 2 atoms.
   - *Answer:* Extend the scalars from the small field to a larger one. The equation of a generator stays the same, but it may now have factors, and the field falls apart as the equation does. If a Galois extension is used as its own new base, it falls apart completely: there is one coordinate for each automorphism.
   - *Opening:* Take two copies of $\mathbb Q(\sqrt2)$ and multiply numbers of one with numbers of the other. A rational factor may be moved from one side to the other, and nothing else may. Now there are two square roots of 2, one from each copy, and nobody has said that they are the same. Then $(s-s')(s+s')=0$, and neither factor is zero.
   - *Afterwards the reader can* find the factors of a tensor product of two fields by factoring a polynomial
   - *Afterwards the reader can* give a tensor product of fields that is a field, one that is a product, and one with an element whose square is zero
   - *Afterwards the reader can* explain what it means that an extension becomes a product after a change of base
   - *Needs* [When are there as many symmetries as the degree?](#symmetric-extension): Galois means as many automorphisms as the degree.
   - *Needs* [What can one new element satisfy?](#seen-from-below): A field with one generator is a quotient of the polynomial ring.
   - *Needs* [What do many coprime ideals give?](rings.md#split-ring): Over a larger field $E$ the minimal polynomial $m$ of $a$ may split into factors, any two of them coprime. Then $E[X]/(m)$ is the product of the rings that belong to the factors, and so $E\otimes_K K(a)$ falls apart in the same way.
   - *Needs* [What is a tensor?](linear.md#tensors): For two extensions $E$ and $L$ of a field $K$, tensors in $E\otimes_K L$ can also be multiplied, by $(x\otimes y)(x'\otimes y')=xx'\otimes yy'$. That this is well defined follows from the property of bilinear maps, and products of basis elements are a basis.
   - *Leads to* [What does a form of an object look like?](#descent): Going back from the larger base to the smaller one.
   - *Leads to* [Which rings are finite sets with a symmetry?](#descent): All rings that fall apart in this way over a Galois extension are described by finite sets on which the group acts.
   - *Leads to* [What inside a ring shows that it is a product?](rings.md#split-ring): In $\mathbb{Q}(\sqrt2)\otimes_{\mathbb{Q}}\mathbb{Q}(\sqrt2)$ the element $e=\tfrac12+\tfrac14\,\sqrt2\otimes\sqrt2$ satisfies $e^2=e$ and is neither $0$ nor $1$. So this ring is a product of two rings, and each of them is a copy of $\mathbb{Q}(\sqrt2)$.
   - *For the writer:* This is the reading in which an extension is a torsor in the sense of geometry: $L\otimes_KL\cong\prod_GL$ is the statement that pairs of points are the same as pairs of a point and a group element, written for rings of functions. Say it at the end, beside the bijection $G\times X\to X\times X$. The picture is this pair of squares: a square array of points with the graphs of the group elements as its diagonals. The three examples are the Galois, the not normal and the inseparable case, in this order. The refuted claim is the opening. The tensor product is met here over a field only: a space with a basis of the pairs of basis elements. Say how pairs multiply. Begin with the refuted claim, then $\mathbb C\otimes\mathbb C$, then the two statements. A family $(c_g)$ is a function on the group, which is what "rings of functions" means here. A reader may stop after the examples; the last part is for those who know torsors. That a tensor product exists (lin.tensor.quotient) and has the basis of pairs (lin.multilinear.tensor-basis) is quoted, and $u\otimes v$ is introduced there. The independence of automorphisms is stated for automorphisms only.
4. **What remains of the symmetry when the base grows?** **Exists:** `dev.fld.symmetry.larger-base.what-is-left`. 3 atoms.
   - *Answer:* The automorphisms that fix what the new base already contains. A Galois extension stays Galois over every larger base, and its group becomes this subgroup. Two Galois extensions together have as symmetries the pairs that agree on the common part.
   - *Opening:* The four roots of $X^4-2$ form a square, and all eight symmetries of the square come from automorphisms over the rational numbers. Now allow all real numbers as coefficients. Only two symmetries are left. Which ones, and what do the real numbers contain that forbids the other six?
   - *Afterwards the reader can* find the group over a larger base from the intersection
   - *Afterwards the reader can* find the group of two Galois extensions together
   - *Afterwards the reader can* explain why the number of automorphisms of a finite extension divides its degree
   - *Afterwards the reader can* say where the argument uses that the extension is Galois, and give an example without this
   - *Needs* [When are there as many symmetries as the degree?](#symmetric-extension): The equivalent ways to say Galois.
   - *Leads to* [What does the diamond of subgroups say?](groups.md#homs): Let $G$ be the group of a finite Galois extension of $K$ that contains $L$ and $E$, with $L/K$ Galois. If $N$ fixes $L$ and $U$ fixes $E$, then $U/(U\cap N)\cong UN/N$ says $\operatorname{Aut}(LE/E)\cong\operatorname{Aut}(L/(L\cap E))$.
   - *Leads to* [What does a radical step look like in the group?](#radicals): Before one takes roots one adjoins roots of unity. This theorem says what that does to the group.
   - *For the writer:* The picture is the parallelogram of the fields $L$, $E$, $LE$ and $L\cap E$, with equal marks on the two opposite sides that have the same group. The theorem of Artin is quoted, with its proof in the inquiry on the correspondence. The group of two extensions together is a second section with its own question: which pairs of symmetries fit together? Say that $LE$ consists of the quotients of sums of products of elements of $L$ and $E$. The problem x.fld.symmetry.how-many belongs here, because its first part uses the theorem of Artin, and x.fld.symmetry.equal-degrees continues the last remark of the refuted claim.

## Adjoining numbers

Degrees, roots and what a drawing can reach.

<a id="adjoin"></a>

### What does it cost to give a polynomial a root?

A price is a degree. All roots of one polynomial of degree $n$ together cost at most $n!$, and less if the roots satisfy more equations than those which say that they are the roots. All roots of all real polynomials cost $2$, because one square root of $-1$ is enough. Over the rational numbers no finite price buys everything, but one round is enough: an algebraic extension with one root of each nonconstant rational polynomial already contains every root of every polynomial over itself.

*What belongs here.* A reading belongs if it asks what one purchase of a root gives besides this root: for another polynomial, for the other roots, for all polynomials. How one root is made is known from the inquiry on imposed equations. Which numbers ruler and compass reach, when one element generates everything, and the group of an equation are inquiries of their own.

1. **Does a root of one equation help with another?** 1 atoms.
   - *Answer:* Not if the degrees of the two irreducible polynomials have no common divisor except $1$. Then each stays irreducible when a root of the other is adjoined. If there is help, it is mutual in one precise sense: each polynomial falls into the same number of pieces over the field of the other, and the degrees of matching pieces have the ratio of the two degrees.
   - *Opening:* The polynomial $X^6+108$ does not factor over the rational numbers. Now allow one more number, $c$ with $c^3=2$. At once it is a product of three quadratic polynomials, $$(X^2+3c^2)(X^2+3cX+3c^2)(X^2-3cX+3c^2) .$$ Multiply out and use $27c^6=108$. Who would have looked for this? Try the opposite question. Give the rational numbers one root of $X^6+108$, any one. How many cube roots of $2$ does the new field contain?
   - *Afterwards the reader can* prove without calculation that a polynomial stays irreducible over a larger field
   - *Afterwards the reader can* list the degrees into which a polynomial can fall when a root of another one is adjoined
   - *Afterwards the reader can* replace a difficult factorisation by an easy one with the roles exchanged
   - *Needs* [What can one new element satisfy?](#seen-from-below): The minimal polynomial, and the field of a root as a quotient of the polynomials.
   - *Needs* [Why does the sum of two roots satisfy an equation too?](#seen-from-below): The degree of an element divides the degree of the extension.
   - *Needs* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): A quotient by several equations may be formed one equation after the other, and the ideals of a quotient are those of the ring that contain what was made zero.
   - *Needs* [What is the value of a ring element at a point?](rings.md#ideal-points): Maximal ideals and the fields that belong to them.
   - *Helped by* [What does an extension look like from inside itself?](#symmetric-extension): The same ring appears there as a tensor product of two fields.
   - *Helped by* [What do many coprime ideals give?](rings.md#split-ring): Different irreducible factors give different pieces of a ring.
   - *Leads to* [What do all the roots cost together?](#adjoin): One root of $X^6+108$ brings all roots of $X^3-2$. What do all roots of one polynomial cost together?
   - *Leads to* [In how many ways can an element of a double coset be written?](groups.md#index): If the roots are separable, take the group of the field that all roots of $f$ and $g$ generate. The pieces of $f$ over $K(b)$ and those of $g$ over $K(a)$ are both the double cosets of two subgroups. The correspondence of Galois carries this across as a theorem, and the exponents, which are all $1$ then, are not seen by it.
   - *For the writer:* The wrong turn is to read mutual as "if $c$ comes from $a$, then $a$ comes from $c$". It breaks at the degrees, $6$ inside $3$. What agrees is the number of pieces, $1+1+1$ and $2+2+2$. A second one is that a common divisor greater than $1$ of the degrees already means help. $X^2-2$ and $X^2-3$ refute it. A clever reader answers the opening in three lines. The first factor suggests $a^2=-3c^2$, so $a^4=9c^4=18c$. So for any root $a$ put $c=\frac{a^4}{18}$. Then $c^3=\frac{a^{12}}{5832}=2$ and $c^2=\frac{a^8}{324}=-\frac{a^2}3$, and $\frac ac$ is a square root of $-3$. Let this happen, and then ask for a rule that needs no such luck. For any two irreducible polynomials, what does the one factorisation say about the other? The proof that teaches most is the first three steps of the reciprocity: one ring, read twice, in which nobody says how the two roots are related. Do it for the opening, then in general. The exponents can be folded away, since they are $1$ in characteristic $0$. That the sextic does not factor is part of the example. The picture is a table with six rows for the roots of the sextic and three columns for those of the cubic. Two cells have the same colour if the two pairs satisfy the same rational equations. There are three colours, each once in every row and twice in every column. Close with x.fld.adjoin.easy-side, whose first part is the best use of the theorem.
2. **What do all the roots cost together?** 3 atoms.
   - *Answer:* In a ring the calculation $n(n-1)\cdots1=n!$ is right for every polynomial. It stops being right when one insists on a field, because then equations between the roots may hold that nobody asked for. A splitting field is what is left when a largest possible set of such equations has been accepted. All these sets differ only in the numbering of the roots. So the splitting field is unique up to isomorphism. If the roots are different, its degree says how many numberings obey the same equations.
   - *Opening:* Let $x=1.68250\ldots$ be the largest root of $X^5+X^4-4X^3-3X^2+3X+1$. Square it and subtract $2$. You get $0.83083$. Do it again: $-1.30972$, then $-0.28463$, then $-1.91899$, and then $1.68250$ once more. These are all five roots. Buy one, and you own the others. The field of one root has degree $5$, and it is the field of all. For $X^5-2$ one root costs $5$ as well, but the field of all roots has degree $20=5\cdot4$. So the second root multiplies the price by $4$, and then three are free. What decides about the discount?
   - *Afterwards the reader can* find the degree of a splitting field in simple cases, and give an equation that explains a discount
   - *Afterwards the reader can* describe the ring of all roots of a polynomial by a basis
   - *Afterwards the reader can* prove that two splitting fields are isomorphic, without extending maps step by step
   - *Needs* [Does a root of one equation help with another?](#adjoin): A root of one polynomial can bring several roots of another.
   - *Needs* [Why is there no preferred square root of minus one?](#places-for-a-field): Splitting fields exist and are unique up to isomorphism, shown there by adjoining roots one after the other and extending maps. In general there is more than one isomorphism.
   - *Needs* [In how many ways does a field embed?](#places-for-a-field): An extension has at most as many embeddings as its degree.
   - *Needs* [Which permutations of the roots are symmetries?](#symmetric-extension): The equations between the roots are all that keeps a renumbering from being a symmetry.
   - *Needs* [What does a small field see in a larger one?](#seen-from-below): Products of two bases are a basis, and a ring without zero divisors that has finite dimension over a field is a field.
   - *Needs* [How does one adjoin a root?](rings.md#kill): Division with remainder by a monic polynomial works over every commutative ring.
   - *Needs* [What do many coprime ideals give?](rings.md#split-ring): The quotient by an intersection of finitely many different maximal ideals is a product of fields.
   - *Needs* [What does an extension look like from inside itself?](#symmetric-extension): The tensor product of two fields is a ring that contains both.
   - *Helped by* [What does a product know of its factors?](categories.md#uniqueness): An object is determined by the maps into it and, with all arrows reversed, by the maps out of it.
   - *Leads to* [What does the cubic show?](#group-of-equation): If the roots are different, the permutations that keep one maximal ideal of the ring of all roots are the group of the equation. This follows from the theorem here.
   - *Leads to* [Which polynomials survive every permutation?](rings.md#invariants): Take letters for the coefficients. Then the ring of all roots is the ring of polynomials in the roots, and the theorem says that the $n!$ products are a basis of it over the polynomials in the coefficients. This is a case of the theorem itself.
   - *Leads to* [Why does one square root pay for all real equations?](#adjoin): Roots exist somewhere, before one knows where. This is used to find those of real polynomials.
   - *For the writer:* The wrong turn is the calculation $n$, then $n-1$, and so on. It breaks as soon as what is left after a division is no longer irreducible. For the quintic of the opening this happens at the second root, and for $X^5-2$ at the third. The repair is the surprise of the page. Do not insist on a field, and the calculation is right. The reader knows that a splitting field exists and is unique. Say so, and announce a proof of both in which no map is extended. The ring has dimension $n!$ and is not $0$, so it has a maximal ideal, and the quotient is a splitting field. Do $n=2$ and $n=3$ with letters before the general ring. The induction needs a ring as its base, even if one starts with a field. Name the reason for the two prices early: if $x_1,\dots,x_5$ are the roots of $X^5-2$ in the order of the regular pentagon, then $x_1x_3=x_2^2$, $x_2x_4=x_3^2$ and $x_3x_5=x_4^2$. So the first two roots fix the others, and $5\cdot4$ numberings obey. The proof that teaches most is that of uniqueness. Two candidates lie in one field, and there a polynomial has one list of roots. Contrast this with $X^2-1=(X-1)(X+1)=(X-3)(X+3)$ modulo $8$ (ring.splitting.false-lists). The counting in part (c) may be a last section with a folded proof. It uses that an extension has at most as many automorphisms as its degree, and gives a second proof, without a tower, that a splitting field of a polynomial with different roots has as many automorphisms as its degree. It needs different roots: for $X^3$ all six numberings obey the same equations, and the degree is $1$. The picture is six dots for the numberings of three roots. For $X^3-2$ they form one island and for $X^3-3X+1$ two islands of three. The price $20$ of $X^5-2$ is part (a) of the closing problem x.fld.adjoin.prices. The remark that the five roots are $2\cos\frac{2\pi k}{11}$, and that the rule doubles the angle, comes after the reader has wondered.
3. **Why does one square root pay for all real equations?** 2 atoms.
   - *Answer:* Real polynomials of odd degree have a real root, and complex numbers have complex square roots. Besides this only the usual rules of calculation in characteristic $0$ are needed. If the degree is even, one asks for the sum and the product of two roots first. They satisfy real equations whose degree contains the factor $2$ one time less. So after finitely many steps the degree is odd. The roots may be used in the calculation before one knows where they are.
   - *Opening:* The polynomial $X^4+X+1$ has no real root. Suppose that it has four roots somewhere, and nobody tells you where. Six pairs can be formed from them, and the sum $y$ of any pair satisfies the equation $y^6-4y^2-1=0$, of degree six. This equation does have a real solution, about $1.4543$. So two roots that nobody has ever seen could have a real sum that you know. Is this enough to catch them?
   - *Afterwards the reader can* factor a real polynomial of degree four into real quadratic ones
   - *Afterwards the reader can* say which two facts about real and complex numbers the theorem needs, and why they fail for the rational numbers
   - *Afterwards the reader can* use roots in a proof before one knows where they lie
   - *Needs* [What do all the roots cost together?](#adjoin): Every polynomial has all its roots in some extension.
   - *Needs* [When are there as many symmetries as the degree?](#symmetric-extension): In a splitting field in characteristic $0$ an element that no automorphism moves lies in the small field.
   - *Needs* [Why is no value skipped?](analysis.md#continuity): A real polynomial of odd degree changes its sign, so it has a real root.
   - *Helped by* [Which expressions survive when the roots are permuted?](#group-of-equation): That a symmetric expression in the roots has its value in the small field can also be shown by a calculation with letters.
   - *Leads to* [Which lines does a map keep?](linear.md#invariant): Every operator on a complex vector space of finite dimension greater than $0$ has an eigenvector. This is the theorem of this page, applied to the characteristic polynomial.
   - *Leads to* [What is special about the real numbers among all fields?](#ordered): The same proof works in every ordered field in which positive elements have square roots and polynomials of odd degree have roots. A second proof there lets the group of the equation do the work of the sums.
   - *Leads to* [Is there a field where nothing is missing?](#adjoin): Over the rational numbers no finite price is enough. Is there a field at all in which nothing is missing?
   - *For the writer:* In the opening the real sum is enough. For two roots with the sum $y$ and the products $u$ and $v$ of the two pairs, $u+v=y^2$ and $y(u-v)=1$, so $u$ and $v$ are real. The wrong turn is to believe that this always works. The two roots solve $X^2-sX+p=0$, but $p$ need not be real or complex so far. The numbers $1+i$ and $-1-i$ are roots of $X^4+4$ with the real sum $0$ and the product $-2i$. The repair is to ask for $x_j+x_k+t\,x_jx_k$ with many integers $t$. There are finitely many pairs, so one pair serves two values of $t$, and then sum and product are both complex. Do degree $4$ first, with the example, then the descent from $2^mu$ to $2^{m-1}u(d-1)$. The proof that teaches most is this descent. The picture is a staircase with the degrees $4$, $6$, $15$, which contain the factor $2$ twice, once and not at all. In the opening the third step is hidden: the equation of degree six is one of degree three for $y^2$, because the pairs come in halves with opposite sums. Say that this is special to degree four, where one can shift the roots so that their sum is $0$, and that the general proof does not use it. Beside it stand the four roots of the opening in the plane, with the midpoints of the six pairs, two of which lie on the real line away from $0$. Tell in two lines that Gauss objected in 1799 to proofs which calculated with roots whose existence nobody had shown, and that the page before answers him. The last section is the contrast with the rational numbers, fld.adjoin.never-finite. Close with x.fld.adjoin.real-factors.
4. **Is there a field where nothing is missing?** 3 atoms.
   - *Answer:* Every field $K$ lies in one, and to make it one round is enough. If an algebraic extension contains one root of each nonconstant polynomial over $K$, then all polynomials over the extension fall into factors of degree $1$. Any two such fields are isomorphic over $K$, but in general no isomorphism is preferred.
   - *Opening:* Give the rational numbers a root of every nonconstant rational polynomial, one root for each, all at once. Now there are new numbers and with them new equations, such as $X^2=\sqrt2$ or $X^5-\sqrt2X+\sqrt[3]3=0$. Must one start again, and then again? For the first equation look at $(X^2-\sqrt2)(X^2+\sqrt2)=X^4-2$. Of this rational polynomial you own one root, perhaps one of the wrong factor. But you also own an $i$ with $i^2=-1$, and $i$ times a wrong root is a right one. Was this luck, or does it happen for the second equation too?
   - *Afterwards the reader can* decide whether an algebraic extension is an algebraic closure by looking at polynomials over the small field only
   - *Afterwards the reader can* find a rational polynomial of which a given polynomial with algebraic coefficients is a factor
   - *Afterwards the reader can* say where a choice is used in the construction, and avoid it for a countable field
   - *Needs* [Does a root of one equation help with another?](#adjoin): A root of $X^6+108$ brings all cube roots of $2$.
   - *Needs* [What do all the roots cost together?](#adjoin): Splitting fields, and two fields inside a quotient of their tensor product.
   - *Needs* [Why does the sum of two roots satisfy an equation too?](#seen-from-below): What is algebraic over algebraic elements is algebraic.
   - *Needs* [Why is there no preferred square root of minus one?](#places-for-a-field): Embeddings extend to a splitting field.
   - *Needs* [Can a space be found again in its ring of functions?](rings.md#ideal-points): Every proper ideal lies in a maximal one.
   - *Needs* [How much must two subspaces share?](linear.md#dimension): Subspaces, and what they have in common. The proof covers a space with subspaces.
   - *Needs* [Why are the units modulo a prime cyclic?](groups.md#cyclic): The nonzero elements of a finite field are the powers of one of them. Only the case of finite fields uses it.
   - *Helped by* [Why does one square root pay for all real equations?](#adjoin): The complex numbers are a first field in which nothing is missing.
   - *Leads to* [What is compactness, and what does it build?](logic.md#compactness): That finitely many of the equations can be satisfied, and so all of them at once, is the pattern of the compactness theorem of logic. The theorem gives a field that contains $K$ and a root of each nonconstant polynomial over $K$. It need not be algebraically closed. But by the theorem of this page the elements in it that are algebraic over $K$ form an algebraic closure.
   - *Leads to* [What do all algebraically closed fields have in common?](#transcendence): An algebraic closure is unique. What can differ between two algebraically closed fields that are not closures of the same field?
   - *Leads to* [Why is a topology needed?](#infinite-galois): The automorphisms of such a field over the small one are infinitely many in general. What is left of the finite theory?
   - *For the writer:* The wrong turn is a good observation with a false conclusion. The field $\mathbb Q(\sqrt[3]2)$ has one root of $X^3-2$ and not the others, so one root each seems too little. It breaks at the word each: the root of $X^6+108$ is among the gifts too. For $X^4-2$ take $c$ with $c^4=2$ and $\theta=c+i$. This number generates the whole splitting field $L=\mathbb Q(c,i)$, so a root of its minimal polynomial in $E$ brings a copy of $L$ into $E$. What if no such $\theta$ is at hand? In characteristic $p$ there may be none. The proof does without. Every element of $L$ is sent into $E$ by some embedding, and there are finitely many embeddings $\sigma_i$. So the subspaces of the elements that $\sigma_i$ sends into $E$ fill $L$, and they are finitely many. If $K$ is infinite, one of them is $L$. For a finite $K$ one element generates $L$, and this case may be folded. This is the proof that teaches most, and lin.dimension.union is shown for it. The picture is a plane over an infinite field, which finitely many lines through $0$ cannot cover. So if finitely many subspaces cover it, one of them is the whole plane. A second wrong turn is to take the union of all algebraic extensions. They do not lie in one set, nor in one field. The ring with one letter for each polynomial is the repair. That a proper ideal lies in a maximal one is quoted. The uniqueness repeats the proof of the page on all roots, with all polynomials in the place of one. Say this. Close with x.fld.adjoin.towards-closure. The names Gilmer and Isaacs belong to the theorem on one root each, but no source has been checked, so leave them out or check them.

<a id="constructible"></a>

### What can be drawn with a ruler and a compass?

1. **What does each stroke of the pencil solve?** 9 atoms.
2. **Which lengths are out of reach?** 7 atoms.
   - *Needs, traced:* [Why does the sum of two roots satisfy an equation too?](#seen-from-below)
3. **Which polygons can be drawn?** 3 atoms.
   - *Needs, traced:* [What does each stroke of the pencil solve?](#constructible) · [Which lengths are out of reach?](#constructible) · [When does a power return to 1?](numbers.md#division) · [Why is nothing lost in either direction?](#galois) · [Which fields are made of roots of unity?](#kummer) · [How many subgroups of each order are there?](groups.md#p-groups)
4. **What can one tool do alone?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What does each stroke of the pencil solve?](#constructible)

<a id="separable"></a>

### What does a field know that its embeddings do not see?

Every finite extension of characteristic $p$ has two layers. The embeddings see the lower one, which is separable, completely. Above it an embedding goes on in only one way, however large the degree is. What moves there is not a point to another point. It is a point by an infinitely small amount, and this is a derivation. The derivations see only the top step of the hidden layer, and below it one starts again with a smaller field. The dimension of the space of derivations over the large field is also the number of generators that the extension needs, as soon as it is not $0$. In characteristic $0$ there is no hidden layer, and one element always generates a finite extension.

*What belongs here.* A reading belongs if it asks how far embeddings describe a finite extension, and what describes the rest. When an irreducible polynomial can have a multiple root at all is known from the inquiry on places for a field. Extensions that are not algebraic, and derivations of them, belong to the inquiry on free parameters.

1. **How often can a root of an irreducible polynomial be repeated?** 3 atoms.
   - *Answer:* All its roots are repeated equally often. In characteristic $0$ this is once, and in characteristic $p$ it is a power of $p$, which one reads off from the exponents of the polynomial. So the derivative says whether a root is repeated, and not how often.
   - *Opening:* Let $t$ be a variable. The polynomial $X^6-t$ is irreducible over the rational functions in $t$, whether their coefficients are rational numbers or remainders modulo a prime number. How many different roots has it in a large field? With rational coefficients six, and modulo $5$ also six. Modulo $2$ there are three and modulo $3$ there are two. Is there any irreducible polynomial of degree $6$, over any field, with exactly five different roots?
   - *Afterwards the reader can* find the number of different roots of an irreducible polynomial and their common multiplicity from its exponents
   - *Afterwards the reader can* say which numbers of different roots are possible for a given degree and characteristic
   - *Afterwards the reader can* decide whether a multiplication becomes diagonal over a larger field
   - *Needs* [When can two roots of an irreducible polynomial coincide?](#places-for-a-field): The derivative test, and that an irreducible polynomial with derivative $0$ is a polynomial in $X^p$.
   - *Needs* [Which permutations of the roots are symmetries?](#symmetric-extension): Each root of an irreducible polynomial can be carried to every other one.
   - *Needs* [Can fractions help to factor an integer polynomial?](rings.md#polynomials): The lemma of Gauss. With it a polynomial of degree $1$ in $t$ is irreducible if its coefficients have no common factor.
   - *Needs* [Why does the sum of two roots satisfy an equation too?](#seen-from-below): The matrix of the multiplication by an element. Only the last section uses it.
   - *Needs* [When is there a basis of eigenvectors?](linear.md#invariant): When a matrix is diagonal in some basis. Only the last section uses it.
   - *Helped by* [How do you count orbits when the stabilisers differ?](groups.md#orbit-counting): There a quantity that is constant on each orbit is summed. Here the multiplicity of a root is such a quantity.
   - *Leads to* [Can one separate the part of an extension that the embeddings do not see?](#separable): The number of different roots of one equation counts the embeddings of the field of one root. What happens for a whole extension?
   - *Leads to* [What does one equation tell about an operator?](linear.md#annihilate): The matrix with the rows $(0,t)$ and $(1,0)$ has an irreducible characteristic polynomial, and yet in characteristic $2$ it is diagonal over no larger field. A theorem connects the two subjects here, since the matrix and the element satisfy the same equations.
   - *For the writer:* The wrong turn is that $f'=0$ makes each root repeated $p$ times. It breaks after one step, for $X^9-t$ in characteristic $3$: after $X^3$ has been replaced by a new letter one has to ask again. The proof that teaches most is the one by symmetry, two lines without any calculation. The exponent comes from the shorter proof with formulas. The answer to the opening is that $6$, $3$ and $2$ are all there is for degree $6$. The number of roots divides $6$, and the quotient is a power of a prime number or $1$. Recall the word separable, for a polynomial without multiple roots, before the theorem on the largest exponent. The picture is six dots on a circle that run together in pairs or in triples. Say that it shows a number and not places in a plane. The section on matrices is a second look at the end and may be folded. Close with x.fld.layers.degree-twelve.
2. **When is one element enough to generate an extension?** 2 atoms.
   - *Answer:* For a finite extension, exactly if there are only finitely many fields in between. For a finite separable extension this is always so. If the small field is infinite as well, then the elements that fail lie in finitely many smaller subspaces, so nearly every element generates.
   - *Opening:* Choose three digits $b,c,d$ and write down the one number $b\sqrt2+c\sqrt3+d\sqrt6$. From this number alone all three square roots can be recovered, by adding, multiplying and dividing with rational numbers. This works for $972$ of the $1000$ choices. The $28$ that fail are easy to guess, if one starts with $5\sqrt2$. But why does every other choice work?
   - *Afterwards the reader can* find a generator of a separable extension and prove that it is one by counting its images
   - *Afterwards the reader can* show that an extension has no single generator
   - *Afterwards the reader can* recover the generators from a combination of them
   - *Needs* [In how many ways does a field embed?](#places-for-a-field): The number of embeddings, and that an embedding of $K(a)$ is determined by the image of $a$.
   - *Needs* [Is there a field where nothing is missing?](#adjoin): A vector space over an infinite field is not a union of finitely many proper subspaces.
   - *Needs* [What can one new element satisfy?](#seen-from-below): The minimal polynomial over a larger base divides the one over the smaller base.
   - *Needs* [Why are the units modulo a prime cyclic?](groups.md#cyclic): The nonzero elements of a finite field are the powers of one of them. Only the case of finite fields uses it.
   - *Helped by* [How often can a root of an irreducible polynomial be repeated?](#separable): The word separable for polynomials.
   - *Leads to* [What do many coprime ideals give?](rings.md#split-ring): Let $\Omega$ be a field in which all $n$ places of a finite separable extension $L$ lie. The element $\gamma$ generates $L$ over $K$ exactly if its $n$ coordinates in the product $L\otimes_K\Omega\cong\Omega^n$ are different. By the theorem on several coprime factors this means that its powers span the product over $\Omega$.
   - *Leads to* [When does one vector carry the whole operator?](linear.md#annihilate): That $\gamma$ generates $L$ means that the powers of the multiplication by $\gamma$ carry the vector $1$ everywhere. It is the same statement in other words.
   - *Leads to* [Why is nothing lost in either direction?](#galois): There are finitely many fields in between. Can one list them?
   - *Leads to* [Can one separate the part of an extension that the embeddings do not see?](#separable): If a finite extension needs more than one generator, it is not separable. What is in it that the embeddings do not see?
   - *For the writer:* The wrong turn is to take the sum of the generators. Two cube roots of $2$ add up to an element of degree $3$, and their difference works. A second one is that a clever combination always works. In $\mathbb F_p(x,y)$ over $\mathbb F_p(x^p,y^p)$ every element has a degree of at most $p$, and the extension has degree $p^2$. Show the proof by places first. It uses only what the reader has and says which elements fail. The proof by exceptions calculates and is needed later, because only one of the two generators has to be separable there. The proof that teaches most is the first half of the theorem on finitely many fields. A field in between is remembered by the coefficients of one factor. The proof of fld.galois.primitive by intermediate fields uses the correspondence, which comes later, so leave it out. The picture is the space of the triples $(b,c,d)$ with its three axes as the bad choices. The answer to the opening is that two images can agree only on such an axis. End with a sentence on characteristic $p$, since the opening has none: only what the embeddings do not see can make one element too few. Close with x.fld.layers.bounded.
3. **Can one separate the part of an extension that the embeddings do not see?** 2 atoms.
   - *Answer:* Yes, if it is put on top. The separable elements form a field, the embeddings of this field are as many as its degree, and each goes on to the whole extension in exactly one way. The hidden part need not have elements of its own above the small field. It has them if the extension is normal.
   - *Opening:* Calculate modulo $2$. A root $a$ of $X^6-t$ generates a field of degree $6$, and it has only three embeddings into a large field. The culprit is easy to find. It is $a^3$, a new square root of $t$: the other square root would be $-a^3$, and this is the same. Now take two variables $s$ and $t$ and a root $a$ of $X^4+sX^2+t$. The field has degree $4$ and only two embeddings. Again something hides, and again it should be a new square root of an element of the small field. Find it.
   - *Afterwards the reader can* find the separable layer and the number of embeddings for an extension with one generator
   - *Afterwards the reader can* decide in examples whether the hidden part can be put below
   - *Afterwards the reader can* find the lower hidden layer of a normal extension from its automorphisms, and the degree of the separable one
   - *Needs* [How often can a root of an irreducible polynomial be repeated?](#separable): A root to a suitable power $p^k$ is a root of a separable polynomial.
   - *Needs* [When can two roots of an irreducible polynomial coincide?](#places-for-a-field): The separable elements form a field.
   - *Needs* [In how many ways does a field embed?](#places-for-a-field): A separable extension has as many embeddings as its degree.
   - *Needs* [When does a field have only one place in every larger one?](#places-for-a-field): Normal extensions.
   - *Needs* [Which permutations of the roots are symmetries?](#symmetric-extension): In a normal extension automorphisms carry a root to every other root. This is used only for normal extensions.
   - *Needs* [What remains of the symmetry when the base grows?](#symmetric-extension): A finite group of automorphisms fixes a field whose degree below is the order of the group. This is used only for normal extensions, and it is quoted there.
   - *Helped by* [How does one show that a normal subgroup has no complement?](groups.md#complements): A group with a normal subgroup that has no complement is a similar disappointment. The two are only alike.
   - *Leads to* [What does an extension look like from inside itself?](#symmetric-extension): Let $\Omega$ be a normal extension of $K$ that contains $L$. Then $L\otimes_K\Omega$ is a product of $[S:K]$ rings, each with one maximal ideal and of dimension $[L:S]$. The theorem on tensor products, applied to a generator of $S$, gives $[S:K]$ factors $\Omega$. In $L\otimes_S\Omega$ every element has an iterated $p$th power in $\Omega$, so the elements that are not nilpotent are invertible. The first layer is the number of factors, and the second makes the nilpotent elements in each.
   - *Leads to* [What can move when there is only one embedding?](#separable): Above the separable layer no embedding has a choice. Can anything move?
   - *For the writer:* The wrong turn is the symmetry between the layers. As the separable elements form a field, so do the elements that every embedding sends to the same point, and one expects the rest to be separable over it. For $X^6-t$ this is right, in characteristic $2$ and in characteristic $3$. It breaks at the second example of the opening: there is no new square root of an element of the small field at all. Let the reader look for one before saying so. The proof that teaches most is the witness: square the quadratic equation, and use that there is only one minimal polynomial. The atoms call an extension purely inseparable if every element has only one root of its minimal polynomial, and the page describes the same elements by a power $a^{q}$ in the small field. Give the reason in two lines. If $f=g(X^q)$ with $g$ separable has one root, then so has $g$, so $\deg g=1$. For one generator say what $S$ is: with $f=g(X^q)$ it is $K(a^q)$. This is in the remarks of the proof on two layers. Below, the letter $S$ is a field, and on an earlier page it was the set of the embeddings. A footnote is enough. The picture is two towers side by side. On the left $K$, $S$, $L$, with branches from $K$ to $S$ and single lines from there to $L$. On the right $K$, $P$, $L$ with a question mark at $P$, which in the example is $K$. Do $X^6-t$ before the general theorem. The theorem on normal extensions is a last section with a short proof. It implies that the normal closure of the second example has hidden elements above $K$, and a line finds them: the sum of the two roots is a square root of $s$, and their product is one of $t$. The sixth root in characteristic $3$ (x.fld.layers.sixth-root) is a worked example. Close with x.fld.layers.two-sextics.
4. **What can move when there is only one embedding?** 3 atoms.
   - *Answer:* Infinitely small amounts can move. Suppose that all $p$th powers of a field lie in the smaller field, and that the degree is finite. Then no embedding moves any element to another place, in however large a field. But with $\varepsilon^2=0$ the map $a\mapsto a+D(a)\varepsilon$ respects sums and products exactly if $D$ is additive and satisfies the product rule. Such a map is called a derivation. The derivations that are $0$ on the small field form a space over the large field, and under this assumption they together send nothing else to $0$. So every element outside the small field can move. In general, a finite extension of characteristic $p$ is separable exactly if there are none over the small field except $0$.
   - *Opening:* Calculate modulo $3$ with a variable $x$, and keep only the cube $x^3$ fixed. Where else could $x$ go? Nowhere: from $y^3=x^3$ follows $(y-x)^3=y^3-x^3=0$, so $y=x$. Now allow one more number $\varepsilon$, not $0$, with $\varepsilon^2=0$. Then $(x+\varepsilon)^3=x^3+3x^2\varepsilon=x^3$. So $x$ can move after all, by an amount whose square is $0$. If $x$ moves to $x+\varepsilon$, where does $\frac1{1+x}$ go?
   - *Afterwards the reader can* find all derivations of an extension with one generator
   - *Afterwards the reader can* find the coordinates of an element by differentiating
   - *Afterwards the reader can* decide with derivations whether a finite extension is separable
   - *Needs* [Can one separate the part of an extension that the embeddings do not see?](#separable): Some iterated $p$th power of every element is separable.
   - *Needs* [What can one new element satisfy?](#seen-from-below): The field of one element as a quotient of the polynomials, and the powers of the element as a basis.
   - *Needs* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): A map from a quotient is a map that vanishes on what was made zero.
   - *Helped by* [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first): The product rule for functions, from which the word derivation comes.
   - *Leads to* [How many elements does one need to generate a finite extension?](#separable): The dimension of the space of derivations counts something else as well.
   - *Leads to* [What do derivations see?](#transcendence): For fields with free parameters the same product rule is used. The theorem there treats separable, inseparable and free elements together.
   - *Leads to* [What is a scheme known by?](geometry.md#schemes): A map over $K$ from a $K$-algebra to the numbers $a+b\varepsilon$ with $a,b\in K$ and $\varepsilon^2=0$ is a point with coordinates in $K$ together with a tangent vector there. The calculation is the one of this page.
   - *For the writer:* The wrong turn is that the inclusion is the only map over $K$, so there is nothing to work with. The opening proves it. The last step needs a target in which a cube is $0$ only for $0$. Among the numbers $a+b\varepsilon$ this fails. The answer to the opening is $\frac1{1+x}-\frac1{(1+x)^2}\varepsilon$, and the reader meets the derivative there without a limit. Then comes the Taylor formula, which finds the coordinates of a function over the cubes. For $\sqrt[3]2$ in characteristic $0$ it is the other way round: a larger field offers it two other places, and $(\sqrt[3]2+u\varepsilon)^3=2$ forces $u=0$. Say this before the general theorem. Say also what the derivations miss. For $K=\mathbb F_p(t)$ and $a^{p^2}=t$ every derivation of $K(a)$ over $K$ is $0$ at $a^p$, though $a^p$ is hidden from the embeddings too. The proof that teaches most is the third step for derivations, first for one generator. The only condition on $D(x)$ is that the derivative of $X^p-x^p$, taken at $x$, times $D(x)$ is $0$, and this condition is empty. What made separability fail is what lets the derivations live. The picture has arrows between different dots on the left, for the embeddings of a separable extension. On the right there is one dot with a small arrow that has a direction and no end. Close with x.fld.layers.derivations-of-one-root.
5. **How many elements does one need to generate a finite extension?** *(tangent)* 2 atoms.
   - *Answer:* As many as the space of derivations has dimensions over the large field, and at least one if the extension is not trivial. Separable elements cost nothing in addition. So one $p$th root and a hundred square roots of elements of the small field can be replaced by one element, if $p$ is not $2$, but two independent $p$th roots cannot.
   - *Opening:* Calculate modulo $3$, with a variable $t$. Adjoin $i$ with $i^2=-1$ and $b$ with $b^3=t$. The degree is $6$. Now take only the sum $\gamma=b+i$ and cube it: $\gamma^3=t+i^3=t-i$. So $i=t-\gamma^3$, and $b=\gamma-i$. One element was enough. Can two cube roots, of two independent variables, be packed into one element in the same way? And how many elements does one need for the cube roots of three independent variables and ten square roots of elements of the small field?
   - *Afterwards the reader can* find the least number of generators of a given finite extension
   - *Afterwards the reader can* build an extension that needs exactly $m$ generators
   - *Needs* [What can move when there is only one embedding?](#separable): The space of derivations, and that a separable extension has none except $0$.
   - *Needs* [When is one element enough to generate an extension?](#separable): Two generators can be merged into one if one of them is separable and the small field is infinite.
   - *Needs* [Can one separate the part of an extension that the embeddings do not see?](#separable): The separable layer.
   - *Leads to* [What is independence without vectors?](combinatorics.md#matroids): Call elements independent if none lies in the field generated by the others over a field that contains all $p$th powers. The theorem on exchange is what makes this, on every finite set of elements, an independence in the sense of matroids.
   - *Leads to* [What is algebraic independence?](#transcendence): Free parameters satisfy an exchange property of the same form, with the word algebraic in the place of generated.
   - *For the writer:* For two cube roots the reader finds a one-line reason: every element has its cube in the small field, so its degree is at most $3$, and the extension has degree $9$. Then the mixed case needs more. One wrong turn is to spend one generator on each layer. In the opening this gives two, and one is enough. Another is to count those of the given generators that are not separable. For $K(b,b+i)$ this gives two, and again one is enough. What counts is independence over the field $KL^p$. The proof that teaches most is that $n$ elements are enough, because it brings the three pages before it together. The picture is a square of nine points for the products $b^jc^k$ of two cube roots, with the separable part as a shadow behind it. A line of three points is what one element can reach. Close with x.fld.layers.exactly-m.
6. **Which spaces of derivations come from a field in between, and why does the answer resemble that of Galois?** *(bridge)* 3 atoms.
   - *Answer:* Let the $p$th powers of $L$ lie in $K$, and let $[L:K]$ be finite. The derivations of $L$ over $K$ form a space over the large field $L$. A subspace over $L$ comes from a field in between exactly if it contains with $D$ and $E$ also $DE-ED$ and the $p$-fold composition $D^p$. A group of automorphisms and such a space of derivations both generate a ring of additive maps of the large field, together with the multiplications. Every such ring of finite dimension $r$ consists of all maps that are linear over one subfield, and the large field has degree $r$ over it.
   - *Opening:* Calculate modulo $2$ with two variables $x$ and $y$. A derivation is known if one knows where it sends $x$ and $y$. Let $E$ send $x$ to $1$ and $y$ to $x^2$. Then it sends $y+x^3$ to $x^2+3x^2=0$, and all elements that it sends to $0$ form a field of degree $2$ over the field of the squares. Let $D$ send $x$ to $1$ and $y$ to $x$. It looks just as harmless, but it sends no more elements to $0$ than all derivations together do. Before you search for the reason, find out what $D$ does if you apply it twice.
   - *Afterwards the reader can* test whether a line of derivations in two variables and characteristic $2$ belongs to a field in between, and find the field
   - *Afterwards the reader can* derive Artin's theorem on fixed fields from the theorem on rings of maps
   - *Needs* [What can move when there is only one embedding?](#separable): Derivations over a field that contains all $p$th powers, and what they leave in place.
   - *Needs* [Why is nothing lost in either direction?](#galois): The correspondence for groups, with which this one is compared.
   - *Needs* [What does a group of automorphisms fix?](#galois): Different automorphisms are linearly independent.
   - *Needs* [Why is the row rank the column rank?](linear.md#rank): The theorem for finite matrices. Here the table has $r$ rows and one column for each element of $L$. If the rows are independent, the columns span $L^r$, because a proper subspace satisfies a linear equation that is not trivial. So $r$ of them form an invertible matrix.
   - *Helped by* [What happens if one asks for everything that fits, and then asks back?](algebra.md#two-orders): Two lists that are read in opposite directions.
   - *Leads to* [Why is nothing lost in either direction?](#galois): The theorem on rings of maps gives the degree in both correspondences, for groups and for derivations. What remains special in each case is to recognise which rings occur.
   - *Leads to* [How does a vector field move points?](topology.md#manifolds): The condition on $DE-ED$ also decides when a family of directions in space is tangent to surfaces. The two theorems are only alike, and the condition on $D^p$ has no counterpart there.
   - Joins: [How do the fields in between match the subgroups?](#galois)
   - *For the writer:* Write this page after the inquiry on the correspondence. The wrong turn is that every subspace over $L$ comes from a field, as every subgroup does in the theorem of Galois. It breaks at $D=\partial_x+x\,\partial_y$. We have $D^2=\partial_y$, so what $D$ sends to $0$ both partial derivatives send to $0$, and the line of $D$ and the whole plane leave the same elements in place. In characteristic $2$ the condition on $DE-ED$ follows from the other one, by $(D+E)^2-D^2-E^2=DE+ED$, and on a line it is automatic. For larger $p$ it follows too, for spaces over $L$. One compares the coefficients of $t$ in $(t\,bD+E)^p$ for $b\in L$. No atom holds this yet, so say only that neither the example nor the problem shows the condition at work alone, and that the proof uses it to sort products. Do the theorem on rings of maps in full, the theorem of Artin in six lines, and one line of derivations in full. For a line $LD$ with $D^p\in LD$ the ring is spanned by $1,D,\dots,D^{p-1}$. The general proof, where products have to be sorted, may be folded. The proof that teaches most is the second step of the theorem on rings of maps: with a dual basis, every value of a basis element is a constant. It needs half a page. The proof of Jacobson's theorem here avoids the long calculation with a Taylor formula (fld.inseparable.jacobson.proof), which can be named. The picture has two columns, one for the automorphisms and one for the derivations. In each the maps are joined to the multiplications in a ring, and one arrow leads from the rings to the fields below. Close with x.fld.layers.lines.

## Fields and groups

Reversal: small group, large field.

<a id="galois"></a>

### How do the fields in between match the subgroups?

1. **What does a group of automorphisms fix?** 7 atoms.
2. **Why is nothing lost in either direction?** 7 atoms.
   - *Needs, traced:* [What do all eighth roots of unity look like at once?](#galois)
3. **What do all eighth roots of unity look like at once?** 6 atoms.
4. **What is common to all such reversals?** *(bridge)* 11 atoms.
   - *Needs, traced:* [What does any relation between two sets give?](categories.md#adjoint-order) · [When is there a smallest closed set around every set?](algebra.md#two-orders)
   - Joins: [What does an adjunction look like when there is at most one arrow each way?](categories.md#adjoint-order) · [What do its maps to the circle know about an abelian group?](groups.md#duality-ab)

<a id="group-of-equation"></a>

### What does the group of an equation do to its roots?

1. **What does the cubic show?** 9 atoms.
2. **How can the group be found without finding the roots?** 3 atoms.
   - *Needs, traced:* [Which few permutations give all of them?](groups.md#cycles) · [Why do all the cosets of a subgroup have the same size?](groups.md#fibres) · [What is the Frobenius element of a prime?](numbers.md#frobenius) · [Why is nothing lost in either direction?](#galois) · [Why are they all conjugate?](groups.md#sylow) · [When are there as many symmetries as the degree?](#symmetric-extension)
3. **Which expressions survive when the roots are permuted?** 3 atoms.
   - *Needs, traced:* [What does the action on cosets forget?](groups.md#coset-actions) · [Which polynomials survive every permutation?](rings.md#invariants) · [Do two polynomials share a root, if nobody can find the roots?](rings.md#polynomials) · [What does a small field see in a larger one?](#seen-from-below) · [What remains of the symmetry when the base grows?](#symmetric-extension) · [What is algebraic independence?](#transcendence)

<a id="radicals"></a>

### Which equations can be solved by radicals?

1. **What does a radical step look like in the group?** 5 atoms.
   - *Needs, traced:* [Why is nothing lost in either direction?](#galois) · [Which subgroups are kernels?](groups.md#homs) · [What does an extension look like from inside itself?](#symmetric-extension)
2. **Why does the fifth degree fail?** 3 atoms.
   - *Needs, traced:* [What can be made of a single permutation if one may rename the points?](groups.md#alternating) · [Why is no value skipped?](analysis.md#continuity) · [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first) · [Why is nothing lost in either direction?](#galois) · [What if a prime divides almost all coefficients?](rings.md#polynomials) · [How small must a primitive group be?](groups.md#primitive) · [What does a radical step look like in the group?](#radicals) · [Which groups are built from abelian layers?](groups.md#solvable) · [When are there as many symmetries as the degree?](#symmetric-extension)
3. **Why must cubic equations with real roots pass through complex numbers?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What does the cubic show?](#group-of-equation) · [When are there as many symmetries as the degree?](#symmetric-extension)
4. **Which equations of prime degree can be solved?** *(tangent)* 2 atoms.
   - *Needs, traced:* [How does turning a word round prove Cauchy's theorem?](groups.md#fixed-points) · [Why is nothing lost in either direction?](#galois) · [How can the group be found without finding the roots?](#group-of-equation) · [What becomes of a conjugacy class that lies in a normal subgroup?](groups.md#orbit-counting) · [Why does the fifth degree fail?](#radicals) · [Which groups are built from abelian layers?](groups.md#solvable)
5. **What do the roots do when the coefficients go round a loop?** 4 atoms.
   - *Needs, traced:* [What can be lifted?](topology.md#coverings) · [What does an invertible derivative give?](analysis.md#implicit) · [Can one see that a factor occurs twice without finding it?](rings.md#polynomials) · [Why does the fifth degree fail?](#radicals)

<a id="kummer"></a>

### What does a field that contains the roots of unity know about its $n$th roots?

1. **Which extensions are made of $n$th roots?** 5 atoms.
   - *Needs, traced:* [What is a profinite group?](#infinite-galois) · [Why is a topology needed?](#infinite-galois) · [What can be said about an element of norm one?](#kummer) · [What does an extension look like from inside itself?](#symmetric-extension)
2. **What can be said about an element of norm one?** 3 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](groups.md#homs) · [Why is a topology needed?](#infinite-galois) · [What does an extension look like from inside itself?](#symmetric-extension)
3. **Which fields are made of roots of unity?** 6 atoms.
   - *Needs, traced:* [Can fractions help to factor an integer polynomial?](rings.md#polynomials)

<a id="inverse-galois"></a>

### Which finite groups are Galois groups over $\mathbb{Q}$?

1. **Which groups come easily?** 7 atoms.
   - *Needs, traced:* [Why is nothing lost in either direction?](#galois) · [What does counting branch points give?](geometry.md#riemann-surfaces) · [When is one element enough to generate an extension?](#separable) · [When are there as many symmetries as the degree?](#symmetric-extension)

## Finite fields and infinite extensions

Where one automorphism generates everything, and what continuity adds.

<a id="finite-fields"></a>

### Which finite fields are there, and how do they sit inside one another?

1. **Why is there one field for every prime power?** 7 atoms.
   - *Needs, traced:* [Does a root of one equation help with another?](#adjoin) · [What does the number one know about addition?](rings.md#first-rings) · [What does a finite ring know by counting?](rings.md#first-rings) · [Why does the order of an element divide the order of a finite group?](groups.md#order-of-element)
2. **Which contains which?** 5 atoms.
   - *Needs, traced:* [Why is there one field for every prime power?](#finite-fields)
3. **What do the orbits of Frobenius count?** 3 atoms.
   - *Needs, traced:* [What does Möbius undo?](numbers.md#arithmetic-functions) · [Why does unique factorisation survive one more variable?](rings.md#polynomials) · [When are there as many symmetries as the degree?](#symmetric-extension)
4. **Why is a finite division ring commutative?** *(bridge)* 6 atoms.

<a id="infinite-galois"></a>

### What does an infinite extension know that its finite parts do not?

1. **Why is a topology needed?** 6 atoms.
   - *Needs, traced:* [What are all automorphisms of the algebraic closure of a finite field?](#infinite-galois)
2. **What are all automorphisms of the algebraic closure of a finite field?** 15 atoms.
   - *Needs, traced:* [Which contains which?](#finite-fields)
3. **What is a profinite group?** 2 atoms.
   - *Needs, traced:* [What does it cost that every product of compact spaces is compact?](topology.md#compact) · [How many characters has a finite abelian group?](groups.md#duality-ab)
4. **Which fields are almost algebraically closed?** *(tangent)* 2 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [How does turning a word round prove Cauchy's theorem?](groups.md#fixed-points) · [Why is nothing lost in either direction?](#galois) · [Which polynomials survive every permutation?](rings.md#invariants) · [How many subgroups of each order are there?](groups.md#p-groups) · [What does a radical step look like in the group?](#radicals) · [When are there as many symmetries as the degree?](#symmetric-extension)

## Fields with extra structure

Free parameters, orders, valuations.

<a id="transcendence"></a>

### How many free parameters does a field have?

1. **What is algebraic independence?** 7 atoms.
2. **What do all algebraically closed fields have in common?** 4 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [What is compactness, and what does it build?](logic.md#compactness) · [Are two copies of an infinite set more than one?](logic.md#sizes) · [How are two injections turned into a bijection?](logic.md#sizes) · [What is always larger?](logic.md#sizes) · [What is algebraic independence?](#transcendence) · [Why does a consistent theory have a model?](logic.md#truth)
3. **Is every field between $k$ and $k(t)$ again a field of rational functions?** 2 atoms.
   - *Needs, traced:* [Can fractions help to factor an integer polynomial?](rings.md#polynomials) · [What does a small field see in a larger one?](#seen-from-below)
4. **What do derivations see?** 2 atoms.
   - *Needs, traced:* [What do all the roots cost together?](#adjoin) · [In how many ways does a field embed?](#places-for-a-field) · [What does a small field see in a larger one?](#seen-from-below) · [What is algebraic independence?](#transcendence)
5. **Which integrals have no formula?** *(tangent)* 3 atoms.
   - *Needs, traced:* [When are there as many symmetries as the degree?](#symmetric-extension)

<a id="ordered"></a>

### When can a field be ordered?

1. **What prevents an order?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
2. **What is special about the real numbers among all fields?** 3 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [Which polynomials survive every permutation?](rings.md#invariants) · [What is missing between the fractions, and how is it added?](logic.md#numbers) · [What prevents an order?](#ordered) · [Which statements about real numbers can be decided?](logic.md#real-algebra) · [When is one element enough to generate an extension?](#separable)
3. **When is a function that is never negative a sum of squares?** 3 atoms.
   - *Needs, traced:* [Why does one square root pay for all real equations?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [What can be defined with addition, multiplication and order?](logic.md#definable) · [What prevents an order?](#ordered) · [What is special about the real numbers among all fields?](#ordered)

## Division algebras

Objects that become matrices over a larger field.

<a id="brauer"></a>

### Which division rings have a given centre?

1. **What is a central simple algebra?** 6 atoms.
2. **How do they form a group?** 5 atoms.
   - *Needs, traced:* [How is one built from a cyclic extension?](#brauer) · [What is a central simple algebra?](#brauer)
3. **How is one built from a cyclic extension?** 3 atoms.
   - *Needs, traced:* [What is a central simple algebra?](#brauer)
4. **Which are there over the real numbers?** 2 atoms.

<a id="descent"></a>

### Which objects become the same over a larger field?

1. **What does a form of an object look like?** 4 atoms.
   - *Needs, traced:* [How is one built from a cyclic extension?](#brauer) · [How does one recognise a category of algebras?](categories.md#monads) · [What does an extension look like from inside itself?](#symmetric-extension) · [What remains of the symmetry when the base grows?](#symmetric-extension) · [How many products does a tensor need?](linear.md#tensors)
2. **Which rings are finite sets with a symmetry?** *(bridge)* 5 atoms.
   - *Needs, traced:* [How many products does a tensor need?](linear.md#tensors)
   - Joins: [When does a ring come apart as a product, and how can one tell from inside?](rings.md#split-ring) · [What makes an extension symmetric?](#symmetric-extension)
