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
   - *Leads to* [How do degrees multiply?](#adjoin): The degree used as an obstruction.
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
   - *Leads to* [What replaces symmetry when there are no automorphisms?](#separable): What one can do where the embeddings do not see the extension.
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

1. **How do degrees multiply?** 7 atoms.
   - *Needs, traced:* [When does a family give every vector exactly one name?](linear.md#basis)
2. **What does one algebraic number generate?** 5 atoms.
   - *Needs, traced:* [Do its values determine a polynomial?](rings.md#polynomial-choices) · [Can X itself be a product?](rings.md#polynomials) · [How many elements does a basis have?](rings.md#ring-actions)
3. **When are two ways of adding the roots the same?** 10 atoms.
   - *Needs, traced:* [What does one algebraic number generate?](#adjoin) · [Do its values determine a polynomial?](rings.md#polynomial-choices)
4. **Is there a field where nothing is missing?** 5 atoms.
   - *Needs, traced:* [What does one algebraic number generate?](#adjoin) · [When are two ways of adding the roots the same?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [Do its values determine a polynomial?](rings.md#polynomial-choices) · [Do two polynomials share a root, if nobody can find the roots?](rings.md#polynomials) · [Can X itself be a product?](rings.md#polynomials) · [Why does one generator for every ideal make factorisation unique?](rings.md#unique-factorisation)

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

### How can an irreducible polynomial have a repeated root?

1. **What does the derivative detect?** 7 atoms.
   - *Needs, traced:* [What does the number one know about addition?](rings.md#first-rings) · [When is the power of a sum the sum of the powers?](rings.md#first-rings) · [Can one see that a factor occurs twice without finding it?](rings.md#polynomials) · [Can X itself be a product?](rings.md#polynomials)
2. **When is one element enough to generate an extension?** 2 atoms.
3. **What replaces symmetry when there are no automorphisms?** *(tangent)* 6 atoms.
   - *Needs, traced:* [What does Kähler's differential measure?](rings.md#dimension-ring) · [What can one new element satisfy?](#seen-from-below) · [What does the derivative detect?](#separable) · [When is one element enough to generate an extension?](#separable) · [When are there as many symmetries as the degree?](#symmetric-extension)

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
   - *Needs, traced:* [What can be lifted?](topology.md#coverings) · [When does an equation make one unknown a function of the others?](analysis.md#implicit) · [Can one see that a factor occurs twice without finding it?](rings.md#polynomials) · [Why does the fifth degree fail?](#radicals)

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
   - *Needs, traced:* [How do degrees multiply?](#adjoin) · [What does the number one know about addition?](rings.md#first-rings) · [What does a finite ring know by counting?](rings.md#first-rings) · [Why does the order of an element divide the order of a finite group?](groups.md#order-of-element)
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
   - *Needs, traced:* [When are two ways of adding the roots the same?](#adjoin) · [In how many ways does a field embed?](#places-for-a-field) · [What does a small field see in a larger one?](#seen-from-below) · [What is algebraic independence?](#transcendence)
5. **Which integrals have no formula?** *(tangent)* 3 atoms.
   - *Needs, traced:* [When are there as many symmetries as the degree?](#symmetric-extension)

<a id="ordered"></a>

### When can a field be ordered?

1. **What prevents an order?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
2. **What is special about the real numbers among all fields?** 3 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [Which polynomials survive every permutation?](rings.md#invariants) · [What is missing between the fractions, and how is it added?](logic.md#numbers) · [What prevents an order?](#ordered) · [Which statements about real numbers can be decided?](logic.md#real-algebra) · [When is one element enough to generate an extension?](#separable)
3. **When is a function that is never negative a sum of squares?** 3 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [What can be defined with addition, multiplication and order?](logic.md#definable) · [What prevents an order?](#ordered) · [What is special about the real numbers among all fields?](#ordered)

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
