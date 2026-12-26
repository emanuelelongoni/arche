<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Algebras

A row of young trees that share a root: linear algebra with extra structure.

## First words

Operations, laws, closures and exact sequences, from the beginning.

<a id="structures"></a>

### What have groups, rings and lattices in common?

Each is a set with named operations. This alone fixes what a part, a map, a quotient and a product are, and it is enough to prove the isomorphism theorems once for all. What it does not give is the kernel as a single class. With a group among the operations one class is enough. In general one divides by a relation, and in a lattice the class of the least element may leave the others open.

*What belongs here.* A reading belongs if it treats an algebra through its operations alone, whatever laws they satisfy. What it means to satisfy a law is the next inquiry. Statements that need the neutral element of a group belong to the quotients of groups and rings.

1. **What does one have to name before one can speak of a part?** **Exists:** `dev.alg.structures.homomorphisms.which-keys`. 2 atoms.
   - *Answer:* The operations. A signature lists them with their numbers of places. A part must be closed under them and a map must respect them, and then maps can be composed and undone, and carry parts to parts in both directions. The same set with other operations named has other parts.
   - *Opening:* Is $\mathbb N$ a part of $\mathbb Z$? If one may only add, yes. As soon as one may also take negatives, no. The set $\mathbb Z$ has not changed.
   - *Afterwards the reader can* write down a signature for a given structure, and say why a field has none that suits it
   - *Afterwards the reader can* decide whether a subset is a subalgebra and whether a map is a homomorphism
   - *Afterwards the reader can* prove that a bijective homomorphism can be undone, and show where the same argument breaks for ordered sets
   - *Afterwards the reader can* show that two homomorphisms are equal by comparing them on a few elements
   - *Helped by* [How does one recognise a subgroup?](groups.md#subgroups): Which subsets are parts depends on the operations that are named. If these are the product, the inverse and the identity of a group, the parts are exactly the subgroups. The empty set is none, because the identity has a name.
   - *Helped by* [How little must one assume to have a group?](groups.md#group-laws): In a finite group a non-empty subset that is closed under products is a subgroup, so it is enough to name the product. In an infinite group it may not be. The positive integers are closed under addition and contain neither $0$ nor negatives.
   - *Leads to* [What must maps do before one can reason with nothing else?](categories.md#through-maps): There the maps are given and nothing is said of elements. Composition is all that is kept.
   - *Leads to* [Can a world be made out of words?](logic.md#truth): Relations are named beside the operations, and sentences are built from both.
   - *For the writer:* Show only the part "Algebras" of the definition, with $0\in\mathbb Z$ as the example of an operation with no place. Of the order and the lattice show the definition alone: the page needs them for its examples. Terms come in the next inquiry and congruences in the next reading. The page may use from elsewhere: sets, maps, injective, surjective, bijective, image and inverse image, the product of a family of sets (lane w1; the library has them as grp.order.cartesian-product and grp.order.family), and the axioms of a group and a ring. A subalgebra may be empty if no element is named. Say it, since it surprises. Picture: $\mathbb Z$ as a row of points, with the arrows of $+$ and of $-$. The points to the right of $0$ are closed under one kind of arrow and not under the other. The refuted claim is about orders: the tempting argument applies the inverse map to the output of an operation, and a comparison has no output.
2. **Which equivalence relations let the classes calculate?** **Exists:** `dev.alg.structures.quotient.what-one-may-forget`. 3 atoms.
   - *Answer:* The congruences: related inputs must give related outputs, and it is enough to change one input at a time. In a group, a ring or a module the class of the neutral element is a subset that tells the whole relation, and all classes have its size. In a lattice two different congruences can agree in the class of the least element.
   - *Opening:* Put the twelve hours of a clock into heaps so that the heaps can still be added. Four heaps of three will do. Will the morning and the afternoon do as well?
   - *Afterwards the reader can* test whether an equivalence relation is a congruence, one place at a time
   - *Afterwards the reader can* pass between congruences and normal subgroups, two-sided ideals or submodules
   - *Afterwards the reader can* find all congruences of a small lattice or of a set with one operation
   - *Afterwards the reader can* say which feature of groups makes all classes equally large
   - *Needs* [What does one have to name before one can speak of a part?](#structures): Operations and homomorphisms, since a quotient is a homomorphism that is onto.
   - *Helped by* [When do blocks multiply?](groups.md#quotient-group): The case of one operation, with the normal subgroup as the block of $e$.
   - *Helped by* [What else becomes zero?](rings.md#kill): The case of a ring, where an ideal is the class of $0$.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): With a group among the operations all classes of a congruence are equally large. The same is true of the left cosets $gH$ of any subgroup $H$, because multiplication by $g$ carries $H$ onto $gH$ and can be undone.
   - *Leads to* [What topology does a construction deserve?](topology.md#gluing-spaces): Points are set equal in a space. Any equivalence relation is allowed there, and it is the open sets that must be chosen.
   - *For the writer:* Show here the part "Congruences" of alg.universal.variety up to the kernel, and nothing of what it says on images and normal subgroups: this is proved here and in the next reading. Begin with the clock, before the theorem. Problems: x.alg.structures.cycle (one step round a circle; the congruences are the divisors) and x.alg.structures.diamond (chains and $M_3$). The page may use from elsewhere: equivalence relations, their classes and the map to the classes (lane w1; grp.order.equivalence-relation, grp.order.equivalence-and-partition). Name the idea of a quotient here: a map is determined, up to renaming its values, by which inputs it does not tell apart. Picture: the chain $0<1<2$ with a loop round $1,2$, and beside it $\mathbb Z/12$ on a circle with the classes modulo $4$ in four colours. In the refuted claim the tempting argument moves a class back to $0$ by an operation that can be undone, and a lattice has none. The lattice is given by its two operations, and grp.order.lattice shows that these are the same as an order.
3. **Why need the isomorphism theorems be proved only once?** **Exists:** `dev.alg.structures.first.once-for-all`. 3 atoms.
   - *Answer:* Because they never use a law. A homomorphism is constant on the classes of its kernel, so it passes to them, and what is left is its image. The other two theorems are this one, applied to the projection restricted to a subalgebra and to the projection to a coarser quotient.
   - *Opening:* Multiply the hours of a clock by three. The twelve hours take only four values, and each value is taken three times. How much of this is about the clock, and how much would be true of any map that respects operations?
   - *Afterwards the reader can* define a homomorphism on a quotient, and say when this is allowed
   - *Afterwards the reader can* identify a quotient by finding a surjective homomorphism with the right kernel
   - *Afterwards the reader can* derive the theorems on $HN/N$ and on $(G/N)/(M/N)$ from the general ones
   - *Afterwards the reader can* list the congruences of a quotient from those of the algebra
   - *Needs* [Which equivalence relations let the classes calculate?](#structures): Congruences, and the algebra of their classes.
   - *Helped by* [What does dividing out the kernel leave?](groups.md#homs): The same theorem with the kernel as a subgroup.
   - *Leads to* [Why do the isomorphism theorems hold everywhere?](#varieties): What is special about groups after all. Any two of their congruences can be exchanged, and one expression with three places says so.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): A thing described by the maps out of it. Here it is a quotient. There it is a product, and the maps lead into it.
   - *For the writer:* Follow the clock beside each of the three theorems. A relation is treated as the set of its pairs from here on, so that one congruence can be contained in another. Say it. Name the universal property when it is met: a map out of $A/\alpha$ is a map out of $A$ that does not separate what $\alpha$ relates. Picture: the factorisation of $f$ through $A/\ker f$ as heaps of points over their values, drawn twice, once for a homomorphism of groups with heaps of one size and once for a map of chains with heaps of different sizes. The second theorem is seen in the same drawing: which heaps does the subset $B$ touch?
4. **When do two quotients of a thing make up the whole?** **Exists:** `dev.alg.structures.two-factors.three-corners`. 2 atoms.
   - *Answer:* When the two congruences share no pair except the trivial ones, and one step of the first followed by one step of the second leads from any element to any other. It is not enough that many steps do. Then each pair of classes meets in exactly one element.
   - *Opening:* Twelve is four times three and also six times two. The remainders by four and three tell you a number up to twelve. The remainders by six and two do not, although there are twelve pairs for twelve numbers.
   - *Afterwards the reader can* map an algebra into a product by giving the components
   - *Afterwards the reader can* decide whether two given congruences split an algebra, and which half fails if they do not
   - *Afterwards the reader can* find an element with two prescribed classes, or show that there is none
   - *Afterwards the reader can* explain why three elements cannot be split by two congruences, even if together they connect everything
   - *Needs* [Which equivalence relations let the classes calculate?](#structures): Congruences and their classes.
   - *Helped by* [Why need the isomorphism theorems be proved only once?](#structures): The homomorphism theorem says when the map to one quotient factors through another.
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): The case of rings, where two ideals must add up to everything.
   - *Leads to* [How does one recognise a direct product from inside?](groups.md#direct): The case of groups, where two normal subgroups take the place of the congruences.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): The property that decides what maps into a product are, taken as a definition.
   - *For the writer:* Begin with the residues modulo $12$, before the theorem. Say that $\alpha\circ\beta$ means first $\alpha$ and then $\beta$, unlike the composite of maps, and that a projection now goes to a factor. Picture: a rectangle of points, whose rows are the classes of one congruence and whose columns are those of the other. The elements of $A$ sit in some of the cells: at most one in each cell, or none empty, or both. For the refuted claim draw the chain of three points in a square of four cells. The tempting argument goes from $a$ to $c$ in a zigzag and forgets that surjectivity asks for one corner. The condition holds for groups as soon as the weaker one does, because their congruences permute.
5. **Which algebras cannot be taken apart any further?** **Exists:** `dev.alg.structures.distributive.eight-cases`. 3 atoms.
   - *Answer:* Those with a least identification: whatever one glues, one particular pair is glued too. Every algebra is made of such pieces, sitting inside their product with each component filled. For distributive lattices the only piece is the chain with two elements, and that is why one may calculate in them as with sets.
   - *Opening:* The hours of a six-hour clock are known from their remainders modulo $3$ and modulo $2$. Is there a pair of smaller clocks that does the same for a four-hour clock?
   - *Afterwards the reader can* represent an algebra inside a product by congruences that meet in equality
   - *Afterwards the reader can* decide whether an algebra is subdirectly irreducible by looking for a least congruence
   - *Afterwards the reader can* find the irreducible ones among finite abelian groups and among vector spaces
   - *Afterwards the reader can* test an equation for distributive lattices by a table of zeros and ones
   - *Needs* [Why need the isomorphism theorems be proved only once?](#structures): The congruences of a quotient are those above the one divided out.
   - *Needs* [When do two quotients of a thing make up the whole?](#structures): Maps into a product, and what makes them injective.
   - *Leads to* [Which pictures are forbidden?](#lattices): Which lattices are distributive can be seen in a picture.
   - *Leads to* [Which lattices come from Boolean spaces?](#lattices): For Boolean algebras the set can be made into a space, and the algebra is found again in it.
   - *Leads to* [Can a function be zero at every point and not be zero?](rings.md#spectrum): A commutative ring whose only nilpotent element is 0 sits in a product of domains, one for each prime ideal.
   - *For the writer:* Say what has changed since the last reading: a place in the product may now stay empty, so the chain of three points can be taken apart after all. Name absorption where the proof uses it. Problem: x.alg.structures.irreducible-groups. The page may use from elsewhere Zorn's lemma (grp.order.zorn; one line on what it says and why unions of chains must be checked), the distributive law and its dual (grp.order.distributive-lattice), and the structure of finite abelian groups for the problem. Picture: a distributive lattice drawn inside a cube, for instance the chain $0<1<2$ as three corners of a square. The heart of the page is the proof with $x\wedge a$ and $x\vee a$: say beforehand that both maps forget something and that together they forget nothing.

<a id="laws"></a>

### What does it mean to satisfy a law?

A law is a pair of written terms, and an algebra satisfies it if both have the same value for all insertions. Laws survive in parts, images and products. Among the algebras with given laws there is a freest one on each set, in which nothing is equal unless the laws force it. And what the laws force can always be derived from them by replacing equals by equals.

*What belongs here.* A reading belongs if it is about written terms and their values. What the operations alone give, without any law, is in the inquiry before. Which classes can be described by laws is Birkhoff's theorem and has its own inquiry.

1. **What does a formula need besides its symbols?** **Exists:** `dev.alg.laws.unique-reading.open-places`. 2 atoms.
   - *Answer:* Only the number of places of each symbol, if symbols are written before their arguments. Counting the places that are still open shows where each argument ends, so a term can be read in only one way and has one value. The values of all terms at some elements are exactly what these elements generate.
   - *Opening:* Someone types "plus, 2, times, 3, 4" into a calculator, without brackets, and gets $14$. Someone else types "times, plus, 2, 3, 4" and gets $20$. How does the machine know?
   - *Afterwards the reader can* write a term in prefix form and cut a given word into its arguments by counting
   - *Afterwards the reader can* evaluate a term in an algebra by working up its tree
   - *Afterwards the reader can* define a function on terms by recursion, and say why this is allowed
   - *Afterwards the reader can* describe the subalgebra generated by given elements from outside and from inside
   - *Needs* [What does one have to name before one can speak of a part?](#structures): Signatures, algebras, homomorphisms and subalgebras.
   - *Helped by* [What does a set of elements generate?](groups.md#subgroups): The elements that a set generates are the values of all terms at elements of the set. In a group these are the products of its elements and their inverses.
   - *For the writer:* Show the part "Terms and identities" of the definition, up to the evaluation, and the two readings of $2+3\cdot4$ before the proof. That there is at most one homomorphism with given values at the variables follows from alg.structures.homomorphisms (d). Picture: the two trees for $2+3\cdot4$, with values rising from the leaves, and below them the two words with a small staircase of the weights. The first cut in the word is where the staircase first comes one step down. The page may use from elsewhere: words over an alphabet, induction on the length, and that a countable union of countable sets is countable.
2. **Which statements pass from an algebra to its parts, images and products?** **Exists:** `dev.alg.laws.preserved.none-and-some`. 1 atoms.
   - *Answer:* Every identity does. In a subalgebra it speaks of fewer elements, in an image the values can be lifted, and in a product everything happens in each component. A rule with a hypothesis, such as cancellation, can be lost in an image, because the hypothesis need not lift.
   - *Opening:* From $x+z=y+z$ one may conclude $x=y$ in the natural numbers. Now distinguish only "none" and "some", so that some and some is some. The equations $x+y=y+x$ and $x+0=x$ still hold. Does the rule hold too?
   - *Afterwards the reader can* decide whether an identity holds in an algebra, and give an insertion where it fails
   - *Afterwards the reader can* prove that identities survive the three constructions
   - *Afterwards the reader can* show that a class is not described by identities by leading out of it with a product or an image
   - *Afterwards the reader can* explain why fields and finite lattices cannot be described by equations
   - *Needs* [What does a formula need besides its symbols?](#laws): Terms and their values.
   - *Needs* [When do two quotients of a thing make up the whole?](#structures): Products and their projections.
   - *Leads to* [Why do the isomorphism theorems hold everywhere?](#varieties): Birkhoff's theorem says that nothing else survives all three. A class closed under them is described by identities.
   - *Leads to* [Why does a consistent theory have a model?](logic.md#truth): Laws always have a model, for in the algebra with one element every law holds. With "not" one can write sentences that contradict each other. Then one must ask when there is a model, and the answer is: whenever no contradiction can be derived.
   - *Leads to* [What is left if one looks only near a prime ideal?](rings.md#ideal-points): A product loses statements with an "or", because each component may choose differently. A ring looked at near each of its points loses them for the same reason. Near each of its two points $\mathbb{Z}/6$ is a field, but $2 \cdot 3 = 0$ in it.
   - *Leads to* [Can a world be made out of words?](logic.md#truth): Laws always have a model, for in the algebra with one element every law holds. With "not" one can write sentences that contradict each other. Then one must ask when there is a model, and the answer is: whenever no contradiction can be derived.
   - *For the writer:* Show from the definition the words identity, holds and variety. Problem: x.alg.laws.which-classes, which goes through seven familiar classes. The page may use the axioms of a field, a lattice (grp.order.lattice) and a monoid. Picture: the natural numbers folded onto two points, "none" and "some". The tempting argument lifts values, as for identities, and overlooks that two equal values may lift to different ones.
3. **What is the freest algebra with given laws?** **Exists:** `dev.alg.laws.free-unique.nothing-equal-without-reason`. 3 atoms.
   - *Answer:* The one in which two terms are equal only if the laws make them equal in every algebra. Its generators can be sent anywhere, and everything else follows. This determines it, however it is built: as words, as polynomials, as finite sets, or as terms modulo laws.
   - *Opening:* Write down all nonempty words in the letters $a$ and $b$. Then agree that the order does not matter. Then agree that repetitions do not matter. What is left at each stage?
   - *Afterwards the reader can* check whether a given algebra is free on given elements in a given class
   - *Afterwards the reader can* write down the free monoid, commutative monoid, abelian group and semilattice on a set
   - *Afterwards the reader can* prove that two free algebras on one set are isomorphic, by going there and back
   - *Afterwards the reader can* test an identity by looking at one algebra, the free one
   - *Needs* [Which statements pass from an algebra to its parts, images and products?](#laws): Laws hold in subalgebras and products, which puts the free algebra into its class.
   - *Needs* [Why need the isomorphism theorems be proved only once?](#structures): Terms are divided by a congruence.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): A product is described by the maps into it, as a free algebra is by the maps out of it. So any two products of the same factors agree by exactly one isomorphism that respects the projections, and brackets do not matter.
   - *For the writer:* Begin with words, multiplicities and sets, before the general construction. The page may use from elsewhere that a product of several factors in a monoid needs no brackets. Picture: the words in $a,b$ of length at most $3$, first as a tree, then folded onto the points of a grid, then folded onto the three points $\{a\}$, $\{b\}$, $\{a,b\}$. Say that a class without the needed closure may have no free algebra, as for fields.
4. **Can one see how many generators a free algebra has?** *(tangent)* **Exists:** `dev.alg.laws.rank.one-equals-two`. 1 atoms.
   - *Answer:* Yes, if one member of the class is finite and has at least two elements: count the homomorphisms into it. Without such a member it can happen that the free algebras on one and on two elements are the same.
   - *Opening:* Take the free group on two letters and the free group on three. Both are infinite, and each can be found inside the other. How do you prove that they are different?
   - *Afterwards the reader can* recover the number of free generators by counting maps into a finite algebra
   - *Afterwards the reader can* explain why the count fails when all members of the class with at least two elements are infinite
   - *Afterwards the reader can* code pairs by single elements and write down the laws that this obeys
   - *Needs* [What is the freest algebra with given laws?](#laws): Free algebras and their homomorphisms.
   - *For the writer:* Answer the opening first: there are $4$ and $8$ homomorphisms to $\mathbb Z/2$. Only finite sets are needed for it. The case of infinite sets may be left to the end of the page; it uses that an infinite set $Y$ has as many elements as $Y\times Y$. That a free group on three letters sits inside one on two is only told here. Picture for the refuted claim: a bijection from pairs of natural numbers to natural numbers, drawn as a path through the grid.
5. **How does one show that an equation does not follow?** **Exists:** `dev.alg.laws.derivation.rock-scissors-paper`. 1 atoms.
   - *Answer:* By one algebra in which the given equations hold and this one fails. Such an algebra always exists if the equation cannot be derived: the terms modulo derivable equality are one. So derivation and counterexample cover all cases, although nothing says in advance which one to look for.
   - *Opening:* Rock beats scissors, scissors beat paper, paper beats rock. Let the product of two moves be the winner. The product is commutative and $xx=x$. Must it be associative?
   - *Afterwards the reader can* derive an equation from others by a chain of replacements, and name the inserted terms
   - *Afterwards the reader can* refute a proposed consequence by a small algebra
   - *Afterwards the reader can* explain why the terms modulo derivable equality satisfy exactly what can be derived
   - *Afterwards the reader can* keep apart that an equation is derivable and that it holds
   - *Needs* [What does a formula need besides its symbols?](#laws): Terms, and substitution as a homomorphism.
   - *Needs* [Which equivalence relations let the classes calculate?](#structures): Derivable equality is a congruence, tested in one place at a time.
   - *Leads to* [Why does a consistent theory have a model?](logic.md#truth): The same theorem for sentences with "and", "not" and "for all". There, too, a model is made from the written expressions.
   - *Leads to* [What does a subspace become among the measurements?](linear.md#dual): Linear equations $f(v) = 0$ have the same theorem. One follows from finitely many others exactly if it is a combination of them, and otherwise some vector satisfies the others and not this one. Here a finite calculation always decides between derivation and counterexample.
   - *Leads to* [Can a world be made out of words?](logic.md#truth): The same theorem for sentences with "and", "not" and "for all". There, too, a model is made from the written expressions.
   - *For the writer:* Problem: x.alg.laws.follows. Its first part is the opening, and the page gives the answer with the two products of rock, scissors and paper. Show the example before the theorem. Picture: a chain of trees in which at each step one marked branch is exchanged for another. The page may use the laws of a lattice for the example.
6. **Which operations can be composed from given ones?** *(tangent)* **Exists:** `dev.alg.laws.boolean-operations.box-of-gates`. 2 atoms.
   - *Answer:* Those that are values of terms. With $n$ places they form the free algebra on $n$ elements of the laws of this one algebra. For zero and one a single operation gives everything, and minimum with maximum gives exactly the maps that respect the order and are not constant.
   - *Opening:* A box of parts holds only "and" gates and "or" gates, as many as you like. Can you build a "not"?
   - *Afterwards the reader can* write a given map on zero and one as a term in one operation
   - *Afterwards the reader can* show that an operation cannot be composed from given ones by finding something that all composites respect
   - *Afterwards the reader can* bound the size of a finitely generated algebra that has the laws of a finite one
   - *Needs* [What is the freest algebra with given laws?](#laws): The free algebra of a class, here of one algebra.
   - *Leads to* [Is there always a reason why an operation cannot be built?](#two-orders): Operations and what they respect answer each other. On a finite set each side can be found from the other.
   - *Leads to* [What do maps to two points say?](topology.md#opens): Give the two states of a lamp a topology in which only $\lbrace 1 \rbrace$, besides the empty set and the whole, is open. Then the machines built from "and" and "or" are the continuous maps from switch positions to lamp states, except the two constant ones.
   - *For the writer:* Begin with gates and leave the general theorem to the second half. The homomorphism theorem (alg.structures.first) is used in the proof. Picture: a circuit for "exclusive or" from the one operation $x\mid y$, and the cube $\{0,1\}^3$ with a map that respects the order, its ones coloured.

<a id="two-orders"></a>

### When do two orders answer each other?

When a comparison on one side can always be exchanged for a comparison on the other. Going over and back is then a closure, and the closed elements of both sides correspond. Between sets of subsets such pairs always come from a table that says what fits what: numbers and multiples, points and equations, laws and models, operations and relations. The connection is free. To know the closed elements takes work.

*What belongs here.* A reading belongs if it asks what orders, closures and pairs of maps between orders do for algebra. Subgroup lattices and Galois groups have inquiries of their own, and maps between categories take the same idea further.

1. **When does every set have a best bound?** **Exists:** `dev.grp.order.complete-lattice.wall-of-lamps`. 1 atoms.
   - *Answer:* In a complete lattice. It is enough that every subset has a greatest lower bound, the empty subset included: the least upper bound is then the greatest lower bound of all upper bounds.
   - *Opening:* A nonempty set of positive integers has common divisors, and among them one that all others divide. Has the set of all squares $1,4,9,16,\ldots$ a least common multiple among the positive integers? And what if $0$ is allowed?
   - *Afterwards the reader can* find suprema and infima in a given order, or show that one is missing
   - *Afterwards the reader can* say what the supremum and the infimum of the empty set are
   - *Afterwards the reader can* show that an order is a complete lattice by looking at infima alone
   - *Afterwards the reader can* give a lattice that is not complete
   - *Needs* [What does one have to name before one can speak of a part?](#structures): Orders and lattices are defined there.
   - *Helped by* [What does the pattern of subgroups remember of the group?](groups.md#subgroups): The subgroups of a group, as an order in which all bounds exist.
   - *For the writer:* Draw the divisors of $12$ as in the inquiry on algebras of every kind, and the bounds of a pair in it. No positive integer is a multiple of all squares, and $0$ is one, so the squares have a least common multiple in the natural numbers and none among the positive integers. The empty set deserves a minute: every element is a lower bound of it.
2. **When is there a smallest closed set around every set?** **Exists:** `dev.grp.order.closure-operator.rubber-band`. 2 atoms.
   - *Answer:* When intersections of closed sets are closed, and the whole set is closed. Then the intersection of all closed sets around a set is the smallest one, and closing is an operation that makes sets larger, respects inclusion, and does nothing the second time. Each of the two, the family and the operation, gives back the other.
   - *Opening:* Around finitely many points in the plane one can stretch a rubber band. What it encloses lies in every convex set that contains the points. Is there also a disc around a square that lies in every other disc around it?
   - *Afterwards the reader can* decide whether a family of subsets has a closure operator
   - *Afterwards the reader can* pass from the family to the operator and back
   - *Afterwards the reader can* describe joins of closed sets, and say why unions are in general not closed
   - *Needs* [When does every set have a best bound?](#two-orders): Infima and complete lattices.
   - *Helped by* [What does a set of elements generate?](groups.md#subgroups): Generated subgroups, as the closure of a set of elements.
   - *For the writer:* Problem: x.alg.closure.which, first only the question whether a closure exists. From the statement on closure operators show the parts on sets, and of the example only its first two points here. The group in the witness has the elements $e,a,b,ab$ with $a^2=b^2=e$ and $ab=ba$. Picture: three points, the segments between them and the triangle, for the closure "convex hull".
3. **Which closures come from operations?** **Exists:** `dev.grp.order.algebraic-closure-operator.who-is-responsible`. 4 atoms.
   - *Answer:* Those in which every new element is there because of finitely many old ones. All generating by operations is of this kind, and every closure of this kind can be made by operations on the same set. Congruences are an example: they are the subalgebras of an algebra of pairs.
   - *Opening:* In a group each element of the subgroup generated by $S$ is a product of finitely many elements of $S$ and inverses of such. The number $0$ is a limit of the numbers $\frac1n$. Does it come from finitely many of them?
   - *Afterwards the reader can* test whether a closure operator is algebraic
   - *Afterwards the reader can* build operations whose subalgebras are the closed sets of a given algebraic closure
   - *Afterwards the reader can* find the congruence generated by a few pairs with chains of single steps
   - *Afterwards the reader can* find the join of two congruences
   - *Needs* [When is there a smallest closed set around every set?](#two-orders): Closure operators and their closed sets.
   - *Needs* [What does a formula need besides its symbols?](#laws): The values of terms fill the generated subalgebra.
   - *Needs* [Which equivalence relations let the classes calculate?](#structures): Congruences, tested in one place at a time.
   - *Leads to* [Which pictures are forbidden?](#lattices): The lattice of congruences of a group is modular. Its pictures are special.
   - *Leads to* [What is a topology on a finite set?](topology.md#without-distance): When is the closure in a topological space algebraic? If finitely many points are responsible, one of them is, for the closure of a finite union is the union of the closures. Then arrows between points describe the whole topology, as for finite spaces.
   - *For the writer:* Problem: x.alg.closure.which, now with the question on finitely many elements. Of the statement on stages show the definition of a rule and the last claim. Begin with the limit of the numbers $\frac1n$, which the problem settles. The example on joins gives an operation for one closure and a chain for two congruences: show both before the general proofs. Picture: pairs as cells of a square; the diagonal is reflexivity, the mirror image is symmetry, and transitivity completes three corners to a rectangle.
4. **What happens if one asks for everything that fits, and then asks back?** **Exists:** `dev.alg.closure.from-relation.who-speaks-what`. 2 atoms.
   - *Answer:* One gets a closure. Asking a third time brings nothing new, and the closed sets on both sides correspond, with the larger on one side answering the smaller on the other. Each such pair of maps between sets of subsets comes from a table of what fits what.
   - *Opening:* Which numbers are divisible by $4$ and by $6$? The multiples of $12$. Which numbers divide all of these? Now $1$, $2$, $3$ and $12$ have joined $4$ and $6$. Ask once more: does the answer change?
   - *Afterwards the reader can* write down the two maps of a relation and work out both composites in small cases
   - *Afterwards the reader can* prove that the third step gives nothing new
   - *Afterwards the reader can* recognise a closure operator as going over and back
   - *Afterwards the reader can* find the relation behind a given pair of maps
   - *Needs* [When is there a smallest closed set around every set?](#two-orders): Closure operators.
   - *Leads to* [What does any relation between two sets give?](categories.md#adjoint-order): The two maps of a table turn inclusion round. If one also turns round the order on one of the two sides, both maps respect the order, and they become the simplest example of what category theory calls a pair of adjoint functors.
   - *For the writer:* Picture: a table with rows and columns and marks where row and column fit. A closed pair is a full rectangle that cannot be enlarged, after moving rows and columns together. Say that $\lambda\rho$ means first $\rho$. Work through divisors first, then perpendicular lines, then the bounds of fractions.
5. **When can a map be undone as well as possible?** *(tangent)* **Exists:** `dev.alg.closure.adjoint-exists.how-many-coffees`. 1 atoms.
   - *Answer:* If every set has a supremum where the map starts, exactly if the map turns suprema into suprema. The best answer to "which $x$ has $f(x)$ at most $y$?" is then the supremum of all that fit, and this one fits as well.
   - *Opening:* Three euros buy one coffee. How many coffees can you buy for $y$ euros? The map from coffees to prices cannot be inverted, but the question has a best answer for each $y$.
   - *Afterwards the reader can* find the upper adjoint of a map between orders, or show that there is none
   - *Afterwards the reader can* prove that lower adjoints preserve suprema
   - *Afterwards the reader can* recognise rounding down, inverse images and implications as best answers
   - *Needs* [When does every set have a best bound?](#two-orders): Suprema of arbitrary sets.
   - *Needs* [What happens if one asks for everything that fits, and then asks back?](#two-orders): The order-preserving form of a Galois connection.
   - *Leads to* [What changes if "every" and "some" change places?](logic.md#sentences): Let $h$ take $(x, y)$ to $y$, and let $A$ be a set of pairs. The image of $A$ asks whether some $x$ works for $y$. The largest $C$ with $h^{-1}(C) \subseteq A$ asks whether every $x$ works. So "some" and "every" are best answers.
   - *For the writer:* Begin with the coffees. The supremum of the empty set has to be preserved too, and an extra charge for each order destroys this. The example with $\sqrt2$ shows why every set must have a supremum on the side where the map starts.
6. **Which laws hold in all models of given laws, and which models have all laws of given ones?** **Exists:** `dev.alg.closure.models-laws.two-lists`. 1 atoms.
   - *Answer:* On the side of laws those that can be derived, and on the side of models the images of subalgebras of products. So sets of laws closed under derivation and varieties are the same information, read in opposite directions.
   - *Opening:* Two people compare laws. One lists $xy=yx$ and $x^4=1$ for the rotations of a square. The other claims to know one more law that these two do not imply. Can that be? And which other groups have the same laws?
   - *Afterwards the reader can* describe the two closures for laws and algebras
   - *Afterwards the reader can* explain which theorem is needed on each side
   - *Afterwards the reader can* find the variety that one small algebra generates, in easy cases
   - *Needs* [What happens if one asks for everything that fits, and then asks back?](#two-orders): The pair of maps that a relation gives.
   - *Needs* [How does one show that an equation does not follow?](#laws): Derivable identities are those that hold in all models.
   - *Needs* [What is the freest algebra with given laws?](#laws): The free algebra lies in a product of members of the class.
   - *Leads to* [Why do the isomorphism theorems hold everywhere?](#varieties): Birkhoff's theorem and what laws say about congruences.
   - *Leads to* [Why does a consistent theory have a model?](logic.md#truth): With sentences in the place of equations the side of the laws stays as it is: what holds in all models of some sentences is what can be derived from them. The reason is that sentences without a contradiction have a model.
   - *Leads to* [Do its values determine a polynomial?](rings.md#polynomial-choices): Remainders modulo a prime $p$, with sums and products, have a short list too. All laws in one letter follow from those of commutative rings, $px = 0$ and $x^p = x$. For a polynomial is zero everywhere only if it is a multiple of $X^p - X$.
   - *Leads to* [Can a world be made out of words?](logic.md#truth): With sentences in the place of equations the side of the laws stays as it is: what holds in all models of some sentences is what can be derived from them. The reason is that sentences without a contradiction have a model.
   - *For the writer:* The example answers the opening, in additive notation. Show it first. Say that classes of algebras do not form a set and that only the first formula of a Galois connection is used.
7. **Is there always a reason why an operation cannot be built?** *(tangent)* **Exists:** `dev.alg.closure.pol-inv.a-reason-for-every-no`. 1 atoms.
   - *Answer:* On a finite set, yes: a relation that all available operations respect and the wanted one does not. Its members are the tables of values of all operations that can be built. On infinite sets relations with finitely many places see too little.
   - *Opening:* With "and" and "or" alone one cannot build "not", since raising an input never lowers the output. Whenever a gate cannot be built, is there such a reason?
   - *Afterwards the reader can* check whether an operation preserves a relation
   - *Afterwards the reader can* prove that an operation cannot be composed from given ones
   - *Afterwards the reader can* explain how the table of values of an operation is one row of a relation
   - *Afterwards the reader can* say what goes wrong on an infinite set
   - *Needs* [What happens if one asks for everything that fits, and then asks back?](#two-orders): The two maps of a relation, here of "preserves".
   - *Needs* [Which operations can be composed from given ones?](#laws): Clones and term operations.
   - *Leads to* [How many coordinates may an open set restrict?](topology.md#gluing-spaces): On an infinite set a relation with $k$ places sees a map only at $k$ points. An open set of the product topology restricts finitely many coordinates. So the maps that no relation can tell from the given ones are their limits in this topology.
   - *For the writer:* Problem: x.alg.closure.gates. Work out the relation of the tables for "and" and "or" with two inputs: four rows of length four. "Relation" now means a set of rows of a fixed length. Picture: the members of a relation as rows of a table, an operation applied to each column, and the new row underneath. The result is due to Geiger and to Bodnarčuk, Kalužnin, Kotov and Romov.

<a id="sequences"></a>

### What does an exact sequence say?

At each place that what arrives is exactly what the next arrow kills. With zeros at the ends this says injective, surjective, isomorphic. A short exact sequence is a submodule with its quotient, and a long one is made of short ones. The two ends of a short sequence do not determine the middle, and where a sequence fails to be exact, homology is what is left over.

*What belongs here.* A reading belongs if it needs modules, submodules, quotients and direct sums, and at the end the dimension of a vector space. What happens to an exact sequence under Hom and tensor products is the next inquiry, and resolutions come after it.

1. **What does it mean that an arrow kills exactly what arrives?** **Exists:** `dev.mod.sequences.ends.twice-on-four-hours`. 1 atoms.
   - *Answer:* That the image of one map is the kernel of the next. At a zero on the left it says that the map is injective, at a zero on the right that it is surjective. Every map stands in the middle of an exact sequence whose ends are its kernel and its cokernel: the elements it kills, and the target modulo what it reaches.
   - *Opening:* Double the numbers $0,1,2,3$ modulo $4$. You get $0,2,0,2$. Which numbers does a second doubling kill? Exactly those that the first one gave. Now try it modulo $8$.
   - *Afterwards the reader can* test a sequence for exactness at one place
   - *Afterwards the reader can* translate between zeros at the ends and injective, surjective, bijective
   - *Afterwards the reader can* write the kernel and the cokernel of a given map into an exact sequence
   - *Afterwards the reader can* use exactness to define a map out of or into a module
   - *Needs* [What does it mean that a ring acts?](rings.md#ring-actions): Modules, submodules and linear maps.
   - *Helped by* [What does dividing out the kernel leave?](groups.md#homs): Image and kernel of one homomorphism.
   - *For the writer:* The page may use from elsewhere: module, submodule, linear map, quotient module (mod.kernel.quotient) and that a map passes to the quotient by its kernel (mod.kernel.image). A reader who knows only abelian groups takes $R=\mathbb Z$. Of the definition show exactness and the cokernel; the commuting diagram is for a later reading. Picture: ovals side by side, in each the kernel shaded, the image of the oval before landing exactly on the shaded part.
2. **How much do the two ends of a short sequence tell about the middle?** **Exists:** `dev.mod.sequences.short.lock-and-counter`. 2 atoms.
   - *Answer:* Its size, if the ends are finite. A short exact sequence is a submodule with its quotient in other names. But the ends do not tell how the pieces are put together: a clock with four hours and a pair of switches both contain two elements with two classes, and they are different groups.
   - *Opening:* A group with four elements contains one with two, and dividing by it leaves two classes. Which group was it?
   - *Afterwards the reader can* recognise a submodule and its quotient behind a short exact sequence
   - *Afterwards the reader can* compute the size and generators of the middle module
   - *Afterwards the reader can* give two different modules with the same ends
   - *Afterwards the reader can* cut a long exact sequence into short ones, and join short ones
   - *Afterwards the reader can* find a missing size in a finite exact sequence
   - *Needs* [What does it mean that an arrow kills exactly what arrives?](#sequences): Exactness at the ends and in the middle.
   - *Helped by* [When do blocks multiply?](groups.md#quotient-group): The classes of a subgroup as elements of a group.
   - *Leads to* [What does a pair of extensions add up to?](#extensions-modules): All modules with given ends are sorted there, and they can even be added.
   - *Leads to* [What does a kept subspace look like in the matrix?](linear.md#invariant): A pushed deck of cards behaves like the counter. The push changes nothing on the lowest line, and nothing on the set of parallel lines. Yet something moves. A corner entry of its matrix holds what the ends hide, as the carry does.
   - *For the writer:* Show the cut of one sequence with four terms before the general statement. Problem: x.mod.sequences.missing. Picture: the four elements of the middle group as two heaps over the two elements of the quotient, once with the carry drawn as an arrow. Say that carrying in ordinary addition is this phenomenon.
3. **When does the middle fall apart into the two ends?** **Exists:** `dev.mod.sequences.sections.two-small-clocks`. 3 atoms.
   - *Answer:* When there is a way back: a linear map from the quotient that picks one element in each class. For a cyclic group of order $mn$ and its subgroup of order $m$ this happens exactly if $m$ and $n$ have no common factor. Over a quotient with a basis there is always a way back, and any two ways differ by a map into the submodule.
   - *Opening:* Twelve hours can be told by the remainders modulo $4$ and modulo $3$. Can eight hours be told by a remainder modulo $4$ and one modulo $2$?
   - *Afterwards the reader can* find a section or show that there is none by looking at orders
   - *Afterwards the reader can* describe all sections from one
   - *Afterwards the reader can* split a sequence whose quotient has a basis
   - *Afterwards the reader can* pass between a section, a retraction and a direct sum
   - *Needs* [How much do the two ends of a short sequence tell about the middle?](#sequences): Short exact sequences.
   - *Needs* [What does it mean that an arrow kills exactly what arrives?](#sequences): Maps into the middle that die on the right come from the left.
   - *Needs* [When does a module have a basis?](rings.md#ring-actions): A linear map can be prescribed on a basis.
   - *Helped by* [When do two quotients of a thing make up the whole?](#structures): There an algebra is a product of two quotients. Here the second quotient is made from a section.
   - *Leads to* [Which modules lose nothing?](#exact): The modules over which every sequence splits are the projective ones.
   - *For the writer:* The example answers the opening and comes first. Name the three forms: a section goes back from the quotient, a retraction goes back to the submodule, and $A\oplus C$ consists of the pairs. Problem: x.mod.sequences.split. The page may use that a linear map can be prescribed on a basis (mod.free.extension). Picture: the plane over a line, and lines through the origin that meet each fibre once. All of them are sections, and the difference of two is a shear.
4. **How does one follow an element through a diagram?** **Exists:** `dev.mod.sequences.short-five.not-yet-right`. 1 atoms.
   - *Answer:* One arrow at a time. A commuting square lets one go round the other way, exactness says that an element with image zero comes from before, and at the end an element that is not yet right is corrected by one from the left. In this way one proves that a map between two short sequences that is an isomorphism at both ends is one in the middle.
   - *Opening:* A map sends one module to another, a submodule to a submodule, and so classes to classes. On the submodules it is an isomorphism, and on the classes as well. Can it still send a nonzero element to zero?
   - *Afterwards the reader can* read a commuting diagram and name the two ways round each square
   - *Afterwards the reader can* carry out a chase for injectivity and for surjectivity
   - *Afterwards the reader can* say at each step which hypothesis is used
   - *Afterwards the reader can* explain why the middle map must be given and does not follow from the outer ones
   - *Needs* [What does it mean that an arrow kills exactly what arrives?](#sequences): Injective and surjective as exactness.
   - *Needs* [How much do the two ends of a short sequence tell about the middle?](#sequences): The two sequences with equal ends and different middles.
   - *Leads to* [What does chasing a diagram really prove?](#exact): Longer rows, the five lemma and the snake.
   - *Leads to* [What does a kept subspace look like in the matrix?](linear.md#invariant): A linear map that keeps a subspace $U$ acts on $U$ and on the quotient $V/U$. It is the middle map, and these two are the outer ones. So, without determinants, a matrix with a block of zeros is invertible if both diagonal blocks are.
   - *For the writer:* Show here the last part of the definition, on commuting diagrams. Begin with multiplication by $-1$ and by $3$ from the example. To chase means to move an element along the arrows. Draw the diagram three times and mark the element at each stop. The correction step in the proof of surjectivity is the heart: "not yet right, but wrong only by something from the left".
5. **What is left over if a sequence is not exact?** **Exists:** `dev.mod.sequences.graph.nine-junctions`. 1 atoms.
   - *Answer:* If two arrows in a row give zero, the kernel contains the image, and their quotient is the homology. It is zero exactly where the sequence is exact. For a network of points and edges the two homology spaces count the pieces and the independent loops.
   - *Opening:* A network of wires has nine junctions and twelve wires, in one piece. How many currents can you choose freely if nothing may pile up at a junction?
   - *Afterwards the reader can* compute the homology of a small complex
   - *Afterwards the reader can* write down the boundary map of a graph and find its kernel
   - *Afterwards the reader can* count independent loops by the number of edges, vertices and pieces
   - *Afterwards the reader can* explain why the walk round a square is a sum of walks round two triangles
   - *Needs* [What does it mean that an arrow kills exactly what arrives?](#sequences): Exactness as an equality of image and kernel.
   - *Needs* [What does equal dimension buy?](linear.md#dimension): For a linear map on a space of finite dimension the dimensions of kernel and image add up to the dimension of this space. From this one counts how many currents in a network can be chosen freely.
   - *Leads to* [What does a cone compare?](#complexes): Maps between complexes, and when two complexes have the same homology.
   - *For the writer:* The answer to the opening is $12-9+1=4$, and the example ends with it. Show the triangle before the general statement. The page may use from elsewhere: vector space, basis and dimension, and that the dimensions of kernel and image add up. Picture: a grid of three by three points with its four small squares, each with an arrow going round. The formula for $H_0$ is met again in every homology theory.

## Exactness and its failure

What a construction loses, and how to keep account of it.

<a id="exact"></a>

### What is lost when an exact sequence passes through a construction?

1. **What do maps and tensor products keep of an exact sequence?** 6 atoms.
2. **What does chasing a diagram really prove?** 5 atoms.
3. **Which modules lose nothing?** 5 atoms.
   - *Needs, traced:* [Which abelian groups can always be divided?](groups.md#infinite-abelian)
4. **What does one long sequence compute in four subjects?** *(bridge)* 6 atoms.
   - Joins: [In how many ways can two modules be stuck together?](#extensions-modules) · [How can algebra count holes?](topology.md#homology) · [How does a map come apart into a base and a fibre?](topology.md#fibrations) · [What stops local choices from agreeing everywhere?](topology.md#sheaves)

<a id="extensions-modules"></a>

### In how many ways can two modules be stuck together?

1. **What does a pair of extensions add up to?** 3 atoms.
   - *Needs, traced:* [What does chasing a diagram really prove?](#exact) · [May one choose an element that is not there?](categories.md#factorise) · [Into which objects can every arrow be continued from a part to the whole?](categories.md#factorise) · [What is needed to do linear algebra without vectors?](categories.md#factorise) · [What can a matrix with $E^2=E$ look like?](rings.md#local)
2. **What do Tor and Ext continue?** 12 atoms.
   - *Needs, traced:* [What does chasing a diagram really prove?](#exact)
3. **What is common to extensions of modules and of groups?** *(bridge)* 5 atoms.
   - *Needs, traced:* [Which tables of errors come from a group?](groups.md#cocycle)
   - Joins: [What does a choice of representatives leave behind when it is not a homomorphism?](groups.md#cocycle)
   - *Missing, comparison:* The Baer sum of module extensions beside that of group extensions (grp.cohomology.baer-sum, which is held): one construction, with the place where commutativity of the kernel is used. The bridge's whole content.

<a id="resolutions"></a>

### How long must a resolution be?

1. **Why may one choose any resolution?** 4 atoms.
   - *Needs, traced:* [What can a matrix with $E^2=E$ look like?](rings.md#local) · [What can one element generate?](rings.md#ring-actions)
2. **What does the length measure?** 3 atoms.
   - *Needs, traced:* [What do Tor and Ext continue?](#extensions-modules) · [When does the chain of relations among relations stop?](rings.md#syzygies)

<a id="complexes"></a>

### Why work with complexes when only their homology is wanted?

1. **What does a cone compare?** 8 atoms.
   - *Needs, traced:* [How do the cosets form a group?](groups.md#quotient-group)
2. **How is a total complex read by its rows?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](groups.md#homs) · [Which subgroups are kernels?](groups.md#homs) · [How do the cosets form a group?](groups.md#quotient-group)
3. **What remains of complexes when only their homology counts?** 4 atoms.
   - *Needs, traced:* [What do Tor and Ext continue?](#extensions-modules) · [May one choose an element that is not there?](categories.md#factorise) · [Into which objects can every arrow be continued from a part to the whole?](categories.md#factorise) · [What may be checked near each point?](rings.md#local)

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
   - *Needs, traced:* [May one choose an element that is not there?](categories.md#factorise) · [What is needed to do linear algebra without vectors?](categories.md#factorise)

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
   - *Needs, traced:* [What do the powers of a nilpotent matrix show?](linear.md#annihilate) · [How does one take the mean over infinitely many elements?](groups.md#compact-groups) · [What are the pure waves on a group?](groups.md#compact-groups) · [Can a function hide from all waves?](analysis.md#fourier-series) · [How is semisimplicity tested?](#lie-solvable) · [What does a determinant do to volume?](analysis.md#measure) · [What are its representations?](#sl2) · [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral)

<a id="lie-classification"></a>

### Why are there so few simple Lie algebras?

1. **What does a root system record?** 4 atoms.
2. **Which diagrams are possible?** 3 atoms.
   - *Needs, traced:* [What does a root system record?](#lie-classification)
3. **What do the solids have to do with it?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Which numbers can be degrees?](groups.md#characters) · [Which diagrams are possible?](#lie-classification)
   - Joins: [When do finitely many pictures describe every module?](#gabriel) · [Which groups can turn a sphere or a pattern into itself?](groups.md#rotations)
4. **How does a Lie algebra become a set of roots, and come back?** 3 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](linear.md#canonical) · [What does a root system record?](#lie-classification) · [How is semisimplicity tested?](#lie-solvable) · [What do nilpotent operators share?](#lie-solvable) · [Why has a connected solvable group a fixed point?](groups.md#polynomial-groups) · [What are its representations?](#sl2)

<a id="weights"></a>

### What labels the representations of a simple Lie algebra?

1. **What happens for three by three matrices?** 4 atoms.
   - *Needs, traced:* [Does the bracket determine the product?](#bracket) · [How does a Lie algebra become a set of roots, and come back?](#lie-classification) · [How is semisimplicity tested?](#lie-solvable) · [What do nilpotent operators share?](#lie-solvable) · [Why has a connected solvable group a fixed point?](groups.md#polynomial-groups) · [What does one room between the mirrors know of all the others?](groups.md#reflections) · [Which mirrors can meet if whole numbers must stay whole?](groups.md#reflections) · [What are its representations?](#sl2) · [Where does it appear without being invited?](#sl2) · [How many tableaux are there?](combinatorics.md#tableaux)

## Multiplications with symmetry

Clifford algebras, Hopf algebras and knots.

<a id="clifford"></a>

### What algebra does a quadratic form generate?

1. **How does a sign rule make rotations?** 4 atoms.
   - *Needs, traced:* [Where do coverings come from?](topology.md#coverings) · [How many mirrors does a symmetry need?](linear.md#form-symmetries) · [Why does a rotation of space have two quaternions?](groups.md#rotations)
2. **Why does the table repeat after eight steps?** 3 atoms.
   - *Needs, traced:* [What is a central simple algebra?](fields.md#brauer) · [How does a sign rule make rotations?](#clifford) · [What does a group become if one may also add?](groups.md#complete-reducibility)
3. **How many fields of directions has a sphere?** 3 atoms.
   - *Needs, traced:* [How does a sign rule make rotations?](#clifford) · [Why does the table repeat after eight steps?](#clifford) · [Why does a rotation of space have two quaternions?](groups.md#rotations)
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

1. **Why do the isomorphism theorems hold everywhere?** 11 atoms.
   - *Needs, traced:* [What does a map forget?](logic.md#maps)

<a id="lattices"></a>

### When is a lattice a lattice of sets?

1. **Which pictures are forbidden?** 6 atoms.
   - *Needs, traced:* [What does a set of elements generate?](groups.md#subgroups)
2. **Which lattices come from Boolean spaces?** 2 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
3. **Is a proof with "and", "or" and "not" a calculation in an algebra?** *(bridge)* 7 atoms.
   - Joins: [What does it mean to satisfy a law?](#laws) · [Why does everything that is true in every structure have a proof?](logic.md#truth)
   - *Missing, statement:* The Lindenbaum–Tarski algebra: the propositional formulas up to provable equivalence form the free Boolean algebra on the variables, and a formula is provable exactly if it equals 1 there. The bridge is on this theorem. Completeness then says that the algebra with two elements satisfies no law that is not derivable.
4. **Which lattices have a dimension?** *(tangent)* 8 atoms.
   - *Needs, traced:* [Which pictures are forbidden?](#lattices)

## Algebras that move

What happens when the multiplication itself may change, and when the symmetries are infinite in number.

<a id="deform-product"></a>

### In how many directions can a multiplication be deformed?

1. **What must the first step of a deformation satisfy?** 1 atoms.
   - *Needs, traced:* [Which groups have a given cyclic quotient and a given abelian kernel?](groups.md#cocycle) · [What does a short sequence of modules give?](groups.md#higher-cohomology) · [What does a subgroup know about the cohomology of the group?](groups.md#higher-cohomology)
   - *Missing, statement:* The deformations of the first order of an associative algebra, up to equivalence, are the second Hochschild cohomology group. The same pattern as extensions of groups, one subject further.

<a id="loops-of-symmetry"></a>

### What happens to a Lie algebra when its elements may turn in a circle?

1. **Why does a term appear that commutes with everything?** 1 atoms.
   - *Needs, traced:* [How is semisimplicity tested?](#lie-solvable)
   - *Missing, statement:* The loop algebra of a simple complex Lie algebra has, up to equivalence and scale, one nontrivial central extension by a line. The beginning of affine Lie algebras.
