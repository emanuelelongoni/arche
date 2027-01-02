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
   - *Needs* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The first example of a list of operations is a group with its product, inverse and neutral element, and the page does not say what a group is.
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
   - *Leads to* [If three corners always force the fourth, must one formula compute it?](#varieties): What is special about groups after all. Any two of their congruences can be exchanged, and one expression with three places says so.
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
   - *Leads to* [What is a point if there are no smallest pieces?](#lattices): For Boolean algebras the set can be made into a space, and the algebra is found again in it.
   - *Leads to* [Can a function be zero at every point and not be zero?](rings.md#spectrum): A commutative ring whose only nilpotent element is 0 sits in a product of domains, one for each prime ideal.
   - *For the writer:* Say what has changed since the last reading: a place in the product may now stay empty, so the chain of three points can be taken apart after all. Name absorption where the proof uses it. Problem: x.alg.structures.irreducible-groups. The page may use from elsewhere Zorn's lemma (grp.order.zorn; one line on what it says and why unions of chains must be checked), the distributive law and its dual (grp.order.distributive-lattice), and the structure of finite abelian groups for the problem. Picture: a distributive lattice drawn inside a cube, for instance the chain $0<1<2$ as three corners of a square. The heart of the page is the proof with $x\wedge a$ and $x\vee a$: say beforehand that both maps forget something and that together they forget nothing.

<a id="laws"></a>

### What does it mean to satisfy a law?

A law is a pair of written terms, and an algebra satisfies it if both have the same value for all insertions. Laws survive in parts, images and products. Among the algebras with given laws there is a freest one on each set, in which nothing is equal unless the laws force it. And what the laws force can always be derived from them by replacing equals by equals.

*What belongs here.* A reading belongs if it is about written terms and their values. What the operations alone give, without any law, is in the inquiry before. Which classes can be described by laws is Birkhoff's theorem and has its own inquiry.

1. **What does a formula need besides its symbols?** **Exists:** `dev.alg.laws.unique-reading.open-places`. 2 atoms.
   - *Answer:* Only the number of places of each symbol, if symbols are written before their arguments. Counting the places that are still open shows where each argument ends, so a term can be read in only one way. In a given algebra it then has one value for each insertion of elements for the variables. The values of all terms at some elements are exactly what these elements generate.
   - *Opening:* Someone types "plus, 2, times, 3, 4" into a calculator, without brackets, and gets $14$. Someone else types "times, plus, 2, 3, 4" and gets $20$. How does the machine know?
   - *Afterwards the reader can* write a term in prefix form and cut a given word into its arguments by counting
   - *Afterwards the reader can* evaluate a term in an algebra by working up its tree
   - *Afterwards the reader can* define a function on terms by recursion, and say why this is allowed
   - *Afterwards the reader can* describe the subalgebra generated by given elements from outside and from inside
   - *Needs* [What does one have to name before one can speak of a part?](#structures): Signatures, algebras, homomorphisms and subalgebras.
   - *Helped by* [What does a set of elements generate?](groups.md#subgroups): The elements that a set generates are the values of all terms at elements of the set. In a group these are the products of its elements and their inverses.
   - *For the writer:* Show the part "Terms and identities" of the definition, up to the evaluation, and the two readings of $2+3\cdot4$ before the proof. That there is at most one homomorphism with given values at the variables follows from alg.structures.homomorphisms (d). Picture: the two trees for $2+3\cdot4$, with values rising from the leaves, and below them the two words with a small staircase of the weights. If the first symbol has $n>0$ places, the staircase stands at $n-1$ after it. The first argument ends where it first reaches $n-2$, the second where it first reaches $n-3$, and so on down to $-1$. The page may use from elsewhere: words over an alphabet, induction on the length, and that a countable union of countable sets is countable.
2. **Which statements pass from an algebra to its parts, images and products?** **Exists:** `dev.alg.laws.preserved.none-and-some`. 1 atoms.
   - *Answer:* Every identity does. In a subalgebra it speaks of fewer elements, in an image the values can be lifted, and in a product everything happens in each component. A rule with a hypothesis, such as cancellation, can be lost in an image, because the hypothesis need not lift.
   - *Opening:* From $x+z=y+z$ one may conclude $x=y$ in the natural numbers. Now distinguish only "none" and "some", so that some and some is some. The equations $x+y=y+x$ and $x+0=x$ still hold. Does the rule hold too?
   - *Afterwards the reader can* decide whether an identity holds in an algebra, and give an insertion where it fails
   - *Afterwards the reader can* prove that identities survive the three constructions
   - *Afterwards the reader can* show that a class is not described by identities by leading out of it with a product or an image
   - *Afterwards the reader can* explain why fields and finite lattices cannot be described by equations
   - *Needs* [What does a formula need besides its symbols?](#laws): Terms and their values.
   - *Needs* [When do two quotients of a thing make up the whole?](#structures): Products and their projections.
   - *Leads to* [Can one always find equations if one may name more operations?](#varieties): Birkhoff's theorem says that a class of algebras of one kind is described by identities if it contains with its members all subalgebras, all images under homomorphisms and all products, the product of no factors included.
   - *Leads to* [Can a world be made out of words?](logic.md#truth): Laws always have a model, for in the algebra with one element every law holds. With "not" one can write sentences that contradict each other. Then one must ask when there is a model, and the answer is: whenever no contradiction can be derived.
   - *Leads to* [What is left if one looks only near a prime ideal?](rings.md#ideal-points): A statement with an "or" may hold in each factor and fail in the product, because each component may choose differently. In the same way it may hold in a ring near each point and fail in the ring. Near each of its two points $\mathbb{Z}/6$ is a field, and there $2$ or $3$ is zero. In $\mathbb Z/6$ itself $2 \cdot 3 = 0$ and neither is zero.
   - *For the writer:* Show from the definition the words identity, holds and variety. Problem: x.alg.laws.which-classes, which goes through seven familiar classes. The page may use the axioms of a field, a lattice (grp.order.lattice) and a monoid. Picture: the natural numbers folded onto two points, "none" and "some". The tempting argument lifts values, as for identities, and overlooks that two equal values may lift to different ones.
3. **What is the freest algebra with given laws?** **Exists:** `dev.alg.laws.free-unique.nothing-equal-without-reason`. 3 atoms.
   - *Answer:* The one in which two terms are equal only if the laws make them equal in every algebra. Its generators can be sent anywhere, and everything else follows. This determines it, however it is built: as words, as polynomials, as finite sets, or as terms modulo laws.
   - *Opening:* Write down all nonempty words in the letters $a$ and $b$. Then agree that the order does not matter. Then agree that repetitions do not matter. What is left at each stage?
   - *Afterwards the reader can* check whether a given algebra is free on given elements in a given class
   - *Afterwards the reader can* write down the free monoid, commutative monoid, abelian group and semilattice on a set
   - *Afterwards the reader can* prove that two free algebras on one set are isomorphic, by going there and back
   - *Afterwards the reader can* test an identity by looking at one algebra, the free one on the variables of the identity, with these variables inserted
   - *Needs* [Which statements pass from an algebra to its parts, images and products?](#laws): Laws hold in subalgebras and products, which puts the free algebra into its class.
   - *Needs* [Why need the isomorphism theorems be proved only once?](#structures): Terms are divided by a congruence.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): A product is described by the maps into it, as a free algebra is by the maps out of it. So any two products of the same factors agree by exactly one isomorphism that respects the projections, and brackets do not matter.
   - *For the writer:* Begin with words, multiplicities and sets, before the general construction. The nonempty words are the free semigroup, and the next two stages the free commutative semigroup and the free semilattice. For monoids add the empty word, which has multiplicity $0$ for every letter. If one keeps it at the last stage, the empty set is a fourth point. The page may use from elsewhere that a product of several factors in a monoid needs no brackets. Picture: the words in $a,b$ of length at most $3$, first as a tree, then folded onto the points of a grid, then folded onto the three points $\{a\}$, $\{b\}$, $\{a,b\}$. Say that a class without the needed closure may have no free algebra, as for fields.
4. **Can one see how many generators a free algebra has?** *(tangent)* **Exists:** `dev.alg.laws.rank.one-equals-two`. 1 atoms.
   - *Answer:* Yes, if one member of the class is finite and has at least two elements. For finitely many generators count the homomorphisms into it. For infinitely many compare two sets of free generators: each generator of one is made from finitely many of the other. Without such a member it can happen that the free algebras on one and on two elements are the same.
   - *Opening:* Take the free group on two letters and the free group on three. Both are infinite, and each can be found inside the other. How do you prove that they are different?
   - *Afterwards the reader can* recover a finite number of free generators by counting maps into a finite algebra with at least two elements
   - *Afterwards the reader can* explain why the count of maps is not available when all members of the class with at least two elements are infinite
   - *Afterwards the reader can* code pairs by single elements and write down the laws that this obeys
   - *Needs* [What is the freest algebra with given laws?](#laws): Free algebras and their homomorphisms.
   - *For the writer:* Answer the opening first: there are $4$ and $8$ homomorphisms to $\mathbb Z/2$. Only finite sets are needed for it. The case of infinite sets may be left to the end of the page. There counting maps is not enough. No free generator can be left out, since two maps into an algebra with at least two elements may differ at this one only. So the finite sets of generators of $Y$ that occur in the generators of $X$ cover $Y$, and the other way round. The count uses that an infinite set $Y$ has as many elements as $Y\times Y$. That a free group on three letters sits inside one on two is only told here. Picture for the refuted claim: a bijection from pairs of natural numbers to natural numbers, drawn as a path through the grid.
5. **How does one show that an equation does not follow?** **Exists:** `dev.alg.laws.derivation.rock-scissors-paper`. 1 atoms.
   - *Answer:* By one algebra in which the given equations hold and this one fails. Such an algebra always exists if the equation cannot be derived: the terms modulo derivable equality are one. So derivation and counterexample cover all cases, although nothing says in advance which one to look for.
   - *Opening:* Rock beats scissors, scissors beat paper, paper beats rock. Let the product of two moves be the winner. The product is commutative and $xx=x$. Must it be associative?
   - *Afterwards the reader can* derive an equation from others by a chain of replacements, and name the inserted terms
   - *Afterwards the reader can* refute a proposed consequence by a small algebra
   - *Afterwards the reader can* explain why the terms modulo derivable equality satisfy exactly what can be derived
   - *Afterwards the reader can* keep apart that an equation is derivable and that it holds
   - *Needs* [What does a formula need besides its symbols?](#laws): Terms, and substitution as a homomorphism.
   - *Needs* [Which equivalence relations let the classes calculate?](#structures): Derivable equality is a congruence, tested in one place at a time.
   - *Leads to* [Can a world be made out of words?](logic.md#truth): The same theorem for sentences with "and", "not" and "for all". There, too, a model is made from the written expressions.
   - *Leads to* [What does a subspace become among the measurements?](linear.md#dual): Linear equations $f(v) = 0$ have the same theorem. One follows from finitely many others exactly if it is a combination of them, and otherwise some vector satisfies the others and not this one. If the equations are given by finite rows of numbers, from a field in which one can calculate and compare, elimination decides between derivation and counterexample.
   - *For the writer:* Problem: x.alg.laws.follows. Its first part is the opening, and the page gives the answer with the two products of rock, scissors and paper. Show the example before the theorem. Picture: a chain of trees in which at each step one marked branch is exchanged for another. The page may use the laws of a lattice for the example.
6. **Which operations can be composed from given ones?** *(tangent)* **Exists:** `dev.alg.laws.boolean-operations.box-of-gates`. 2 atoms.
   - *Answer:* Those that are values of terms. With $n$ places they form the free algebra on $n$ elements in the class of all algebras that satisfy the laws of the given one. For zero and one a single operation gives every map with $n\ge1$ places, and minimum with maximum gives exactly those that respect the order and are not constant.
   - *Opening:* A box of parts holds only "and" gates and "or" gates, as many as you like. Can you build a "not"?
   - *Afterwards the reader can* write a given map on zero and one as a term in one operation
   - *Afterwards the reader can* show that an operation cannot be composed from given ones by finding something that all composites respect
   - *Afterwards the reader can* bound the size of a finitely generated algebra that has the laws of a finite one
   - *Needs* [What is the freest algebra with given laws?](#laws): The free algebra of a class, here of all algebras that satisfy the identities of one.
   - *Leads to* [Is there always a reason why an operation cannot be built?](#two-orders): Operations and what they respect answer each other. On a finite set the operations that respect everything the gates respect are exactly those that can be composed from the gates, the projections included.
   - *Leads to* [What do maps to two points say?](topology.md#opens): Give the two states of a lamp a topology in which only $\lbrace 1 \rbrace$, besides the empty set and the whole, is open. Give the positions of $n\ge1$ switches the topology of the product of $n$ such spaces. Then the machines built from "and" and "or" are the continuous maps from switch positions to lamp states, except the two constant ones.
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
   - *Afterwards the reader can* find the congruence generated by a few pairs with chains of single steps, where a step replaces one member of a pair by the other, in either direction, at one place inside a term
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
   - *Opening:* Two people compare laws. One lists $xy=yx$ and $x^4=1$ for the rotations of a square. The other claims to know one more law that these two do not imply. Can that be? And which other groups satisfy all the laws of the rotations?
   - *Afterwards the reader can* describe the two closures for laws and algebras
   - *Afterwards the reader can* explain which theorem is needed on each side
   - *Afterwards the reader can* find the variety that one small algebra generates, in easy cases
   - *Needs* [What happens if one asks for everything that fits, and then asks back?](#two-orders): The pair of maps that a relation gives.
   - *Needs* [How does one show that an equation does not follow?](#laws): Derivable identities are those that hold in all models.
   - *Needs* [What is the freest algebra with given laws?](#laws): The free algebra lies in a product of members of the class.
   - *Leads to* [Can one always find equations if one may name more operations?](#varieties): What one can do with Birkhoff's theorem. It shows that some classes will never have equations, whatever one names.
   - *Leads to* [Can a world be made out of words?](logic.md#truth): With sentences in the place of equations the side of the laws stays as it is: what holds in all models of some sentences is what can be derived from them. The reason is that sentences without a contradiction have a model.
   - *Leads to* [Do its values determine a polynomial?](rings.md#polynomial-choices): Remainders modulo a prime $p$, with sums and products, have a short list too. All laws in one letter follow from those of commutative rings, $px = 0$ and $x^p = x$. For a polynomial is zero everywhere only if it is a multiple of $X^p - X$.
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
   - *Leads to* [How many coordinates may an open set restrict?](topology.md#gluing-spaces): On an infinite set a relation with $k$ places sees a map only at $k$ points. Give the set the discrete topology. A basic open set around an operation, in the product topology, prescribes its values at finitely many inputs. Take all operations with $n \ge 1$ places that respect every such relation that the given operations respect. They are the closure, in this topology, of the operations with $n$ places that can be built from the given ones.
   - *For the writer:* Problem: x.alg.closure.gates. Work out the relation of the tables for "and" and "or" with two inputs: four rows of length four. "Relation" now means a set of rows of a fixed length. Picture: the members of a relation as rows of a table, an operation applied to each column, and the new row underneath. The result is due to Geiger and to Bodnarčuk, Kalužnin, Kotov and Romov.

<a id="sequences"></a>

### What does an exact sequence say?

At each place that what arrives is exactly what the next arrow kills. With zeros at the ends this says injective, surjective, isomorphic. A short exact sequence is a submodule with its quotient, and a long one is made of short ones. The two ends of a short sequence do not determine the middle, and if consecutive maps compose to zero but the sequence is not exact, homology is what is left over at each place.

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
   - *Leads to* [Can one add two ways of sticking modules together?](#extensions-modules): All ways to put one given module on top of another are sorted there, and these ways can even be added.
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
   - *Leads to* [From which modules can every map be lifted?](#exact): A module $P$ is projective exactly if every short exact sequence that ends in $P \to 0$ splits.
   - *For the writer:* The example answers the opening and comes first. Name the three forms: a section goes back from the quotient, a retraction goes back to the submodule, and $A\oplus C$ consists of the pairs. Problem: x.mod.sequences.split. The page may use that a linear map can be prescribed on a basis (mod.free.extension). Picture: the plane over a line, and lines through the origin that meet each fibre once. All of them are sections, and the difference $d$ of two of them is a map from the line into the kernel. The shear that adds $d(x)$ to each point over $x$ carries the first line to the second.
4. **How does one follow an element through a diagram?** **Exists:** `dev.mod.sequences.short-five.not-yet-right`. 1 atoms.
   - *Answer:* One arrow at a time. A commuting square lets one go round the other way, exactness says that an element with image zero comes from before, and at the end an element that is not yet right is corrected by one from the left. In this way one proves that a map between two short sequences that is an isomorphism at both ends is one in the middle.
   - *Opening:* A map sends one module to another, a submodule to a submodule, and so classes to classes. On the submodules it is an isomorphism, and on the classes as well. Can it still send a nonzero element to zero?
   - *Afterwards the reader can* read a commuting diagram and name the two ways round each square
   - *Afterwards the reader can* carry out a chase for injectivity and for surjectivity
   - *Afterwards the reader can* say at each step which hypothesis is used
   - *Afterwards the reader can* explain why the middle map must be given and does not follow from the outer ones
   - *Needs* [What does it mean that an arrow kills exactly what arrives?](#sequences): Injective and surjective as exactness.
   - *Needs* [How much do the two ends of a short sequence tell about the middle?](#sequences): The two sequences with equal ends and different middles.
   - *Leads to* [Where does what is lost go?](#exact): Longer rows, the five lemma and the snake.
   - *Leads to* [What does a kept subspace look like in the matrix?](linear.md#invariant): A linear map that keeps a subspace $U$ acts on $U$ and on the quotient $V/U$. It is the middle map, and these two are the outer ones. So, without determinants, a block triangular matrix is invertible if both diagonal blocks are.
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

Take all linear maps from a module $M$, or all linear maps to $M$, or tensor with $M$. Each of these keeps one end of a short exact sequence and may lose the other. What is lost can be computed. One lifts an element, applies the map and sees by how much the lift fails, and the failures give the next terms of a longer sequence. For some modules $M$ nothing is ever lost. From a projective module every map can be lifted, to an injective one every map can be extended, and in a flat one the solutions of linear equations with the right side $0$ all come from the ring. Which modules these are depends on the ring.

*What belongs here.* A reading belongs if it follows a sequence that is exact through one construction, and says what is lost or why nothing is. What exactness means belongs with exact sequences. How many extensions there are and what continues the lost end in all degrees belong with extensions of modules, and projective modules without a basis over rings that do not fall apart belong with $K_0$.

1. **Which equations have more solutions after dividing out than before?** 2 atoms.
   - *Answer:* The linear maps from a module $M$ with generators and relations into $A$ are the solutions in $A$ of the equations that the relations write down. If $A$ is a submodule of $B$, its solutions are the solutions in $B$ that lie in $A$. But a solution in the quotient $B/A$ need not come from a solution in $B$. For maps into a fixed module it is the other way round. A map from $B/A$ is a map from $B$ that vanishes on $A$, and a map from $A$ need not extend to $B$.
   - *Opening:* Solve $4x=0$. Among the whole numbers there is one solution, and among the fractions there is one. Now count fractions modulo $1$, as on a clock where one hour is the whole circle. There are four solutions, $0,\frac14,\frac12$ and $\frac34$. This clock is the quotient $\mathbb Q/\mathbb Z$, and both $\mathbb Q$ and $\mathbb Z$ have only the solution $0$. Where do the three others come from?
   - *Afterwards the reader can* read the linear maps from a module as the solutions of equations, and count them for cyclic groups
   - *Afterwards the reader can* say which end of a short exact sequence survives, for maps from $M$ and for maps to $M$
   - *Afterwards the reader can* find a solution in a quotient that does not come from above, and a map that does not extend
   - *Needs* [When does a module have a basis?](rings.md#ring-actions): A linear map may be prescribed on generators if it respects the relations.
   - *Needs* [What does it mean that an arrow kills exactly what arrives?](#sequences): Exact sequences.
   - *Helped by* [When may an argument pass from the quotient to the group?](groups.md#quotient-group): Two lifts of the same element differ by an element of the kernel.
   - *Leads to* [Where does what is lost go?](#exact): The lift of $\frac14$ fails by $4\cdot\frac14=1$. What does this whole number know?
   - *Leads to* [What does a section fail by?](groups.md#cocycle): There a representative is chosen in each class of a group. The choice fails to be a homomorphism by elements of the subgroup.
   - *For the writer:* The wrong turn is to choose a fraction over the solution and to say that it solves the equation above. The word solves is wrong. The number $\frac14$ lies over the solution, and $4\cdot\frac14=1$ is not $0$. One only knows that the result is a whole number. Keep this $1$, since the next page begins with it. The proof that teaches most is Step 1 of mod.exact.hom.proof. A map that becomes zero on the right has its values in the kernel, and the kernel is $A$. Of mod.exact.false-exact show the half on linear maps. The half on tensor products was seen with modules. Then ask whether it is enough that a construction keeps injective and surjective maps. The doubles in mod.lost.false-ends-enough.witness keep both, and a hole appears in the middle. The picture shows the solutions of $4x=0$ three times, as one point on the line of whole numbers, one point on the line of fractions and four points on the circle, with arrows to the next. No arrow ends in the three new points. Close with x.mod.lost.fixed-points. In its last part conjugation takes the place of the equation. The number $-1$ is a square, but not of a number that conjugation fixes.
2. **Where does what is lost go?** 3 atoms.
   - *Answer:* Into the cokernel at the other end. Lift the element, apply the vertical map, and go back to the left. The result is known up to what the left vertical map reaches. This gives a map from the last kernel to the first cokernel that nobody had written down, and with it three kernels and three cokernels stand in one exact sequence.
   - *Opening:* Take the four solutions of $4x=0$ on the clock of the fractions modulo $1$ again, that is $0,\frac14,\frac12,\frac34$. Lift each to a fraction and multiply by $4$. You get $0,1,2,3$. These are the four remainders modulo $4$. If you lift $\frac14$ to $\frac54$ instead, you get $5$, which is the same remainder. So what the lifts miss seems to be a remainder, and each remainder modulo $4$ occurs once. Now divide the whole numbers by $6$ and solve $4x=0$ in $\mathbb Z/6$. Which remainders modulo $4$ do you get this time?
   - *Afterwards the reader can* compute the connecting map for a given diagram, and say why the choices do not matter
   - *Afterwards the reader can* find the number of elements of $A/nA$ from a basis modulo torsion and the elements that $n$ kills
   - *Afterwards the reader can* carry out a chase and name the hypothesis at each step
   - *Afterwards the reader can* replace a chase through five columns by cutting the rows at the images and using the snake lemma once
   - *Needs* [Which equations have more solutions after dividing out than before?](#exact): Solutions in a quotient that do not come from above.
   - *Needs* [How does one follow an element through a diagram?](#sequences): How an element is moved through a diagram.
   - *Needs* [What is left over if a sequence is not exact?](#sequences): Kernels, images and what lies between them.
   - *Needs* [How much do the two ends of a short sequence tell about the middle?](#sequences): In a finite exact sequence of finite groups the sizes cancel in turn.
   - *Needs* [When does the middle fall apart into the two ends?](#sequences): Over a quotient with a basis a sequence splits.
   - *Needs* [Does a subspace still have a basis?](rings.md#pid-modules): A finitely generated abelian group without torsion has a basis.
   - *Helped by* [May one choose an element that is not there?](categories.md#factorise): The same lemma in any abelian category, where there are no elements to choose.
   - *Leads to* [What do a loop in a network, a full turn and a missing logarithm have in common?](#exact): Connecting maps find loops, turns and a missing logarithm, each from its own diagram.
   - *Leads to* [Why do finitely many points generate all?](numbers.md#elliptic-curves): For a group $E(\mathbb Q)$ with finitely many generators, and four points that $2$ kills, the count says that $E(\mathbb Q)/2E(\mathbb Q)$ has $4\cdot2^r$ elements. In this way one finds bounds for the rank $r$.
   - *Leads to* [What does the index count?](analysis.md#compact-operators): For operators with finite kernel and cokernel dimensions are subtracted, where here numbers of elements are divided.
   - *For the writer:* The wrong turn is to say that $c\mapsto a'$ is a map from $\ker\gamma$ to $A'$. The two lifts of $\frac14$ give $1$ and $5$. It breaks at the words choose $b$. The repair is the theorem. Two lifts differ by an element of $A$, so the results differ by its image under $\alpha$, and the class in the cokernel stays. A chase may choose freely as long as it says where the choices die. The proof that teaches most is Step 1 of mod.exact.snake.proof. Show Steps 1, 3 and 4 in full, leave 2 and 5 to the reader with the diagram drawn, and give one line to 6. Then use all six terms in mod.lost.index-count. The count says that $|A/nA|$ and $|A[n]|$ have the fixed quotient $n^r$. In the opening with $\mathbb Z/6$ the connecting map goes to $\mathbb Z/4$ and has the values $0$ and $2$ only. By exactness its values are what the next map kills. This map is the multiplication by $6$ on $\mathbb Z/4$. For the fractions the next group was $0$, so every class was a value. The five lemma comes last, by cutting the rows into short ones. The comparison says which hypothesis serves which half. The picture shows the diagram once, with the kernels above and the cokernels below, and the path of $\frac14$ as one bent line through the fraction $\frac14$, the number $1$ and its class. The path of the lift $\frac54$ in a second colour ends at the same class. Close with x.mod.lost.snake.
3. **From which modules can every map be lifted?** 2 atoms.
   - *Answer:* From the modules with a basis, because there a map may be prescribed freely, from their direct summands, and from no others. These are the projective modules. It is the same to say that every short exact sequence that ends in the module splits. Whether an abelian group is projective depends on the ring that acts on it. The group with two elements is not projective over $\mathbb Z$ or $\mathbb Z/4$, and it is over $\mathbb Z/10$.
   - *Opening:* On the first page a map from a group with four elements could not be lifted. With two elements it is the same. The map $\mathbb Z/4\to\mathbb Z/2$ is surjective, and one would like to choose over $1$ an element whose double is $0$. The elements over $1$ are $1$ and $3$, and neither will do. Now let the residues modulo $10$ act by multiplication, and take the group with the two elements $0$ and $5$. Let $M\to\{0,5\}$ be a surjective map of modules over $\mathbb Z/10$, and let $y$ be an element over $5$ whose double is not $0$. Can you make from $y$ another element over $5$ whose double is $0$? You need one multiplication.
   - *Afterwards the reader can* lift a map from a module without a basis
   - *Afterwards the reader can* decide which cyclic modules over $\mathbb Z/n$ are projective
   - *Afterwards the reader can* pass between lifting, splitting and being a summand of a free module
   - *Afterwards the reader can* say for which $n$ every sequence of $\mathbb Z/n$-modules splits
   - *Needs* [Which equations have more solutions after dividing out than before?](#exact): What a sequence keeps for the maps from $M$.
   - *Needs* [When does the middle fall apart into the two ends?](#sequences): Sequences that split, and when a cyclic group comes apart.
   - *Needs* [When does a module have a basis?](rings.md#ring-actions): A map may be prescribed on a basis.
   - *Helped by* [What can a matrix with $E^2=E$ look like?](rings.md#local): The finitely generated projective modules as the images of matrices with $E^2=E$.
   - *Leads to* [Can what a group keeps always be split off?](groups.md#complete-reducibility): Let $G$ be a finite group whose order is not $0$ in the field $K$. By averaging every subspace that $G$ keeps has a complement that $G$ keeps. So every module over the group algebra $K[G]$ is projective, as every module over $\mathbb Z/n$ is if no square of a prime number divides $n$. The averaging works in every dimension, once a basis of the subspace has been extended.
   - *Leads to* [Where do equations without a contradiction always have a solution?](#exact): Now turn all arrows round. Into which modules can every map be extended?
   - *Leads to* [When do all solutions come from the ring?](#exact): Projective modules lose nothing in tensor products either. Which others have this property?
   - *Leads to* [Which projective modules are not free?](rings.md#k0): Over some rings there are projective modules that are not free although the ring does not fall apart.
   - *For the writer:* The multiplication is by $5$, since $5\cdot5=5$ and $2\cdot5y=0$. The wrong turn is to lift the value of the generator and to stop there. This is allowed on a basis and not on generators, as the relation $2\cdot1=0$ shows. The proof that teaches most is Step 4 of mod.exact.projective.proof. One lifts the values on a basis of the larger free module and restricts to the summand. The trick of Step 3, the free module on all elements of $P$, is worth a sentence, since it needs no knowledge of $P$. Then ask which groups $\mathbb Z/m$ are projective over $\mathbb Z/n$. The answer is the condition of coprime orders that the reader knows from the splitting of clocks. The second part of the theorem, for $n$ that no square of a prime number divides, can be folded after its first case $n=6$. The claim mod.exact.false-split protects the word splits. It is not enough that the modules fit. The picture shows $\mathbb Z/10$ as a table with two columns and five rows, with one row for each residue modulo $5$. The numbers $0$ and $5$ form the row of $0$. Beside it is $\mathbb Z/4$, where the group with two elements sits at the bottom and has no place beside it. Close with x.mod.lost.idempotent.
4. **When do all solutions come from the ring?** 3 atoms.
   - *Answer:* When the module is flat. A module $M$ over a commutative ring $R$ is flat if tensoring with it keeps every injective map injective. This holds exactly if every solution in $M$ of finitely many linear equations with the right side $0$ and coefficients in $R$ is a combination of solutions in $R$, with coefficients in $M$. Over a principal ideal domain flat means that no element other than $0$ is killed by a scalar other than $0$. In general this is not enough.
   - *Opening:* In whole numbers the solutions of $4x=6y$ are the multiples of $(3,2)$. In real numbers they are the real multiples of $(3,2)$. Modulo $12$ there is one more kind. The pair $(0,6)$ is a solution, since $4\cdot0=0$ and $6\cdot6=36$ is $0$ as well, and no multiple of $(3,2)$ modulo $12$ is equal to it. Now take any equations with integer coefficients and the right side $0$, as many as you like, but finitely many. Is every real solution a sum of real multiples of integer solutions? And what do the real numbers have that the numbers modulo $12$ do not have?
   - *Afterwards the reader can* find a solution in a module that does not come from the ring, or show that there is none
   - *Afterwards the reader can* decide whether a sum of tensors is $0$, and write down the reason
   - *Afterwards the reader can* decide whether a module over a principal ideal domain is flat
   - *Afterwards the reader can* replace real solutions of equations with integer coefficients by integer ones
   - *Needs* [What does a tensor product keep, and what does it destroy?](rings.md#modules-first): What a tensor product keeps, and that it may lose injectivity.
   - *Needs* [Which equations have more solutions after dividing out than before?](#exact): Solutions in a module, in a submodule and in a quotient.
   - *Needs* [Does a subspace still have a basis?](rings.md#pid-modules): Over a principal ideal domain a finitely generated module without torsion has a basis.
   - *Needs* [From which modules can every map be lifted?](#exact): A projective module is a direct summand of a free one, and the group with two elements is projective over $\mathbb Z/6$.
   - *Leads to* [Why does the clock with $8$ hours lose as much under sixfold as the clock with $6$ hours under eightfold?](#extensions-modules): What a tensor product can lose is measured by a module of its own. How is it computed?
   - *Leads to* [Where do equations without a contradiction always have a solution?](#exact): So far the right sides were $0$. If they are not, when is there a solution at all?
   - *For the writer:* Say first what the page has to do with tensor products. A solution in $M$ is an element of $M^n$ that a matrix sends to $0$. The page shows that it comes from a tensor in $S\otimes M$, where $S$ is the kernel of the matrix in $R^n$, as soon as nothing is lost. The wrong turn is that in a module without torsion all solutions come from the ring. Over a principal ideal domain this is true. In the ideal $(x,y)$ of $K[x,y]$ the equation $y\cdot a=x\cdot b$ has the solution $(x,y)$. In the ring it comes from $(x,y)\cdot1$, and $1$ is not in the ideal. The proof that teaches most is Step 1 of mod.lost.flat-equations.proof. The solutions in $R$ are the kernel of a matrix, and tensoring this kernel with $M$ gives all solutions in $M$ exactly if nothing is lost. For the way back one must know when a sum of tensors is $0$. The lemma mod.lost.vanish says that there is always a finite reason, and that the reason may use elements of the larger module. This is the point where a submodule and the whole module may disagree. Show it in the example $2\otimes1=0$ in $\mathbb Z\otimes\mathbb Z/2$. The further element is $1$ in the left factor, with the right factor $0$. The coefficients are $1$ and $-2$, since $1\cdot2-2\cdot1=0$ and $-2\cdot1=0$ in $\mathbb Z/2$. In $2\mathbb Z\otimes\mathbb Z/2$ this element is missing. Step 3 of the proof on equations may be folded. Say that flat and projective are not the same. The fractions are flat over $\mathbb Z$ and are not projective. The picture shows the twelve by twelve grid of pairs modulo $12$ with the multiples of $(3,2)$ joined and the solutions of $4x=6y$ marked, among them those outside. Close with x.mod.lost.rational, where a positive real solution gives a positive one in whole numbers.
5. **Where do equations without a contradiction always have a solution?** 5 atoms.
   - *Answer:* In an injective module, one that receives an extension of every map from a submodule to the whole module. There even infinitely many equations with infinitely many unknowns have a solution, if no combination of them reads $0=e$ with $e\ne0$. Conversely this property makes a module injective, and it is enough to test systems with a single unknown. Over a principal ideal domain the injective modules are those in which one can divide by every scalar except $0$. The whole numbers are not injective, and the fractions modulo $1$ are.
   - *Opening:* Look for whole numbers with $y_0=1+2y_1$, $y_1=2y_2$, $y_2=1+2y_3$, $y_3=2y_4$, and so on for ever. The first hundred equations are easy. Put $0$ for the last unknown and compute backwards. In the same way every finite number of them can be solved. Can all of them be solved at once? Compute $y_0$ for one, two, three and more equations, with $0$ for the last unknown. You get $1,1,5,5,21,21$, and it does not settle.
   - *Afterwards the reader can* test by ideals whether a module is injective
   - *Afterwards the reader can* decide whether a system with infinitely many unknowns can have a contradiction
   - *Afterwards the reader can* find a map to $\mathbb Q/\mathbb Z$ that does not vanish at a given element
   - *Afterwards the reader can* split off a cyclic subgroup of order $n$ from an abelian group that $n$ kills
   - *Needs* [Which equations have more solutions after dividing out than before?](#exact): Maps as solutions of equations, and maps that do not extend.
   - *Needs* [When does a module have a basis?](rings.md#ring-actions): A map may be prescribed on generators, also infinitely many, if it respects the relations.
   - *Needs* [When does the middle fall apart into the two ends?](#sequences): A map onto a submodule that fixes it splits it off.
   - *Helped by* [In how many forms does choice appear?](logic.md#choice): Zorn's lemma, which is used once and quoted.
   - *Helped by* [How many constants does a linear system of differential equations leave free?](rings.md#pid-modules): Sequences and smooth functions are divisible over the polynomials.
   - *Helped by* [What prevents a system from having a solution in whole numbers?](rings.md#pid-modules): Finitely many equations in whole numbers, where all moduli together decide.
   - *Helped by* [Why is every finite abelian group a product of cyclic groups?](groups.md#fg-abelian): A map from a subgroup extended by one element.
   - *Helped by* [Into which objects can every arrow be continued from a part to the whole?](categories.md#factorise): The same notion in any abelian category.
   - *Leads to* [What does a subspace become among the measurements?](linear.md#dual): Over a field every vector outside a subspace is seen by a linear functional that vanishes on the subspace. Here every element outside a subgroup is seen by a map to $\mathbb Q/\mathbb Z$ that vanishes on the subgroup. Both follow from the extension of maps.
   - *Leads to* [Which abelian groups can always be divided?](groups.md#infinite-abelian): Which abelian groups can be divided?
   - *For the writer:* This page is the mirror image of the one on lifting. There the maps start in the module, and here they arrive in it. A module is injective exactly if the maps to it lose nothing. The wrong turn is that the endless system can be solved because every finite part can. For whole numbers it breaks, since $4^k$ divides $3y_0+1$ for every $k$. Among the fractions $-\frac13$ and $-\frac23$ in turn are a solution, and any other $y_0$ would do as well, because one may divide by $2$ at each step. Say what a contradiction is. The coefficients of a combination are scalars, so $2y=1$ is without contradiction over $\mathbb Z$. On the page on whole numbers fractions were allowed as coefficients. First read a system as a map. Its rows generate a submodule of a free module, and the right sides are a map on it. The step that teaches most is the second one of mod.exact.baer.proof. To extend a map to one more element $x$ one must respect all multiples $rx$ that are already there, and the scalars $r$ of these multiples form an ideal. Say why infinitely many steps succeed here. Each step keeps the map that it extends, so the union is a map. In the endless system the solutions of the finite parts do not extend one another. Zorn's lemma is only the last stroke. Then one unknown is enough, by a proof of three lines, and mod.lost.divisible-injective is two lines, since an ideal has one generator. A second trap is that injective always means divisible. The ring $\mathbb Z/4$ is injective over itself, and there $1$ is not divisible by $2$. The equation $2y=1$ has a contradiction there, since its double reads $0=2$. Every ring $\mathbb Z/n$ is injective over itself. So the endless system can be solved modulo every number, all equations at once. Of mod.lost.dual-test prove part (a) and fold part (b). That a cyclic subgroup of order $n$ splits off is known for finite groups. New is that the group may be infinite. The word character is not needed. The picture shows a staircase of unknowns, each one computed from the next, with no last step, and beside it one step of Baer with the ideal of the scalars $r$ for which $rx$ is already below. Close with x.mod.lost.extend.
6. **What do a loop in a network, a full turn and a missing logarithm have in common?** *(bridge)* 3 atoms.
   - *Answer:* Each is found by the connecting map of one diagram. Something is given on the whole and is replaced by something on each of two pieces. A loop is cut into two parts, and an angle or a logarithm is chosen on each piece. The failure is seen on the common part, as the ends of the cut loop or as the difference of the two choices. It is determined up to a change of the choices, and it is $0$ exactly if they can be made without a failure.
   - *Opening:* Take two networks in the shape of a star, each with a centre and three wires. Neither has a loop. Join them at the three tips. Now there are loops. How many of them are independent? Two, one fewer than the points where the networks meet. No wire was added. Now take two trees, as large as you like, that share seven points and no wire. How many independent loops are there, and where did they come from?
   - *Afterwards the reader can* count the loops of a network from two parts and what they have in common
   - *Afterwards the reader can* compute the number of turns of a direction from two lifts
   - *Afterwards the reader can* set up the two rows of a snake for a new problem that has two pieces
   - *Afterwards the reader can* say in which of several similar sequences the snake lemma is the reason, and in which it is not
   - *Needs* [Where does what is lost go?](#exact): The connecting map and the six terms.
   - *Needs* [What is left over if a sequence is not exact?](#sequences): Loops and pieces of a network as kernel and cokernel, and independent loops.
   - *Needs* [How much do the two ends of a short sequence tell about the middle?](#sequences): A long exact sequence is cut into short ones.
   - *Helped by* [Where is surjectivity lost?](topology.md#sheaves): Choices of a direction in degrees around a lamp, on three pieces that do not agree.
   - *Leads to* [Can one count the holes of a whole from two halves?](topology.md#homology): Surfaces and higher holes from two halves.
   - *Leads to* [Where is surjectivity lost?](topology.md#sheaves): More than two pieces, and the rule that the disagreements must satisfy.
   - *Leads to* [What does the long sequence compute?](topology.md#fibrations): A path in the base is lifted, and its end may lie elsewhere in the fibre.
   - *Leads to* [Why does the clock with $8$ hours lose as much under sixfold as the clock with $6$ hours under eightfold?](#extensions-modules): How is the sequence continued if a construction loses one end?
   - Joins: [How can algebra count holes?](topology.md#homology) · [What stops local choices from agreeing everywhere?](topology.md#sheaves)
   - *For the writer:* The wrong turn is that a loop in the union is a loop in one part plus a loop in the other. There are none in either star. It breaks when one cuts the loop at the tips. The part in the first star is no longer closed. Its boundary lies in the common part, and this boundary is the value of the connecting map. The proof that teaches most is the one of mod.lost.compass. There is one diagram, every group in it can be seen, and every cokernel can be computed. Do the network first, because there only finite sums occur. Then the needle. A compass is carried once round a circle, and its direction is a continuous function to the circle $\mathbb R/\mathbb Z$. On each half of the way the angle can be followed. At the first common point the two angles agree by choice, and at the second they differ by the number of turns. That a path in the circle lifts to the line is quoted, with a link. The logarithm is left to the last problem, which quotes that a holomorphic function without zeros has one on a slit plane. Readers without complex analysis stop after its first part. The theorem on long sequences comes at the end, as the snake lemma, used in each degree first for the two rows and then for the step between them. For the network there are only two degrees, and one use is enough. Be careful with the word same. For homology the snake lemma is the proof. For sheaves it is the proof if there are two pieces and lifts exist on both. For more pieces one compares the lifts directly. For fibrations the recipe is alike. A path lifts, and its end may be another element of the fibre. The needle is a true case of this, for the line over the circle. The count of loops uses that dimensions in an exact sequence cancel in turn. Prove this in a line by cutting the sequence into short ones, and link mod.exact.euler. The picture shows the same bent line three times below each other, for the loop, for the needle and for the function $z$. Close with x.mod.lost.pieces.

<a id="extensions-modules"></a>

### In how many ways can two modules be stuck together?

To put a module $C$ on top of a module $A$, lift the generators of $C$ and write down what their relations have become. They become elements of $A$, and only the choice of the lifts may change them. So the ways are the maps from the relations to $A$, up to those that extend to the generators. They can be added, and side by side is their zero. The same group says what stops a map from being lifted, so it continues the sequence of the linear maps where it broke off. For the tensor product a second construction continues the sequence on the other side. For groups there are more ways. If the kernel is central and the quotient commutative, the commutators of lifts show which ways are new.

*What belongs here.* A reading belongs if it finds, adds or compares the ways in which one module sits on top of another, or continues a sequence by what such ways or common multiples measure. What a sequence keeps belongs with exact sequences. Why any resolution will do and how long it must be belong with resolutions, and extensions of groups that act on the kernel belong with cocycles.

1. **What do you get if you add to the integers a new number $x$ with $6x=2$?** **Exists:** `dev.mod.glue.one-rule.sixfold-is-two`. 3 atoms.
   - *Answer:* Not a third, but a group in which $3x-1$ is an element of order $2$. In general an extension of $C$ by $A$ is known from what the relations of $C$ become in $A$. For $C=\mathbb Z/m$ this is a single rule $mx=a$ with $a\in A$. Two rules give the same way exactly if their right sides differ by an $m$-fold, because $x$ may be replaced by $x+b$ with $b\in A$.
   - *Opening:* Take the whole numbers and a new element $x$, and ask only for $6x=2$. Is $x$ one third? Put $t=3x-1$. Then $2t=0$, but nothing says that $t=0$. So there is an element of order $2$. Now ask for $6x=8$ instead. This is nothing new, since $x+1$ does it if $6x=2$. How many rules $6x=a$ are really different? How many different groups do they give?
   - *Afterwards the reader can* find the group that arises from the integers by a rule $mx=a$
   - *Afterwards the reader can* decide whether two rules are the same way, and whether they give the same group
   - *Afterwards the reader can* list the extensions of one finite cyclic group by another, and count those of a finite abelian group by a finite one
   - *Needs* [From which modules can every map be lifted?](#exact): From a projective module every map can be lifted, and a module with a basis is projective.
   - *Needs* [When does the middle fall apart into the two ends?](#sequences): Sequences that split, and when a cyclic group comes apart.
   - *Needs* [Does a subspace still have a basis?](rings.md#pid-modules): Submodules of $R^n$ have a basis over a principal ideal domain.
   - *Needs* [Which equations have more solutions after dividing out than before?](#exact): What a sequence keeps for the maps to $A$.
   - *Helped by* [What does a section fail by?](groups.md#cocycle): The same search for a good choice, for groups.
   - *Leads to* [Can one add two ways of sticking modules together?](#extensions-modules): The rules $6x=2$ and $6y=3$ can be added. Can the groups?
   - *Leads to* [When can the corner of a block matrix be cleared?](#extensions-modules): Over the polynomials in one variable the relation that has to be lifted is $tx=Bx$, and the rules are the corners of block matrices.
   - *For the writer:* There are six rules and four groups. Say first when two extensions count as the same, since the opening leaves this open. The first wrong turn is to divide $6x=2$ by $2$. In a module one may not divide in general, and $t$ is exactly the element that dividing would kill. The second is that $6x=1$ and $6x=5$ are the same way because both give $\mathbb Z$. An equivalence fixes the old numbers and sends $x$ to $y+k$, and $6(y+k)=5+6k$ is never $1$. The proof that teaches most is the one of mod.exact.extensions. Go through it first with $P=\mathbb Z$ and one relation, where it reads as follows. Lift the generator, look at what $m$ times it has become, and change the lift. Then say it again for any $P$. Say that with a projective module instead of a free one nothing changes. In mod.glue.as-many the step to dwell on is that there are as many independent relations as generators. The picture shows the plane of the integer points $(a,k)$ with the six vectors $(a,-6)$ for $a=0,\dots,5$. The integer points on the segment from $(0,0)$ to such a vector stand for the elements of finite order, and both ends stand for $0$. Close with x.mod.glue.rules.
2. **Can one add two ways of sticking modules together?** **Exists:** `dev.mod.glue.sum.where-did-they-go`. 3 atoms.
   - *Answer:* Yes. Take the pairs of elements that lie over the same element of $C$, and let an element of $A$ count the same in the first place and in the second. The rules are then added, and the ways form a commutative group. Its zero is the way that splits. The opposite of an extension has the same middle module and the same projection, but $a$ stands where $-a$ stood. For $r\ge1$ the sum of $r$ copies of $E$ is what one gets from the multiplication by $r$ on $A$, and also from the multiplication by $r$ on $C$.
   - *Opening:* Add to the whole numbers an $x$ with $6x=2$, and in a second copy a $y$ with $6y=3$. In the first group $3x-1$ has the order $2$, and in the second $2y-1$ has the order $3$. Now let $z$ be the pair of $x$ and $y$, let whole numbers count the same in both places, and keep only what $z$ and the whole numbers generate. Then $6z=5$. In this group no element except $0$ has a finite order. Where have the elements of order $2$ and $3$ gone?
   - *Afterwards the reader can* add two extensions by hand, and find the opposite and the order of a class
   - *Afterwards the reader can* change the bottom or the top of an extension along a map, and say when the result splits
   - *Afterwards the reader can* show that over a commutative ring every extension splits if the two modules have coprime annihilators
   - *Needs* [What do you get if you add to the integers a new number $x$ with $6x=2$?](#extensions-modules): An extension is a rule, up to a change of the lifts.
   - *Helped by* [How does one add two extensions?](groups.md#cocycle): The same construction for groups with an action.
   - *Helped by* [How much do the two ends of a short sequence tell about the middle?](#sequences): Two different middle groups for the same ends.
   - *Leads to* [What stops a map from being lifted?](#extensions-modules): The extension $Ek$ splits exactly if $k$ can be lifted. So an extension is what stands in the way.
   - *Leads to* [Why do coprime orders always split?](groups.md#cocycle): For groups the order of a finite quotient kills every class, if the kernel is abelian. The kernel need not lie in the centre there.
   - *For the writer:* The element $3x-1$ lies over $3$. A partner would be some $3y+k$, and twice the pair gives $3+2k$, which is not $0$. The wrong turn is that the sum is known from the two groups. The rules $6x=1$ and $6x=5$ both give $\mathbb Z$. But $1+1=2$ gives $\mathbb Z\oplus\mathbb Z/2$, and $1+5$ gives $\mathbb Z\oplus\mathbb Z/6$. It breaks at the words the group. What is added are the maps as well. Let the reader begin with the direct sum of the two extensions. It has two copies of $A$ and two of $C$, and the two repairs are forced. The proof that teaches most is Step 3 of mod.glue.move.proof. A section of the pairs is a lift, and a retraction is an extended map. Then coprime orders take one line, because $1=i+j$ and both summands kill the class. The picture is for $A=\mathbb Z$ and shows two staircases over the same floor plan. Over each element of $C$ there is one step on every floor, and in the sum the heights are added, up to whole floors. Close with x.mod.glue.sum.
3. **What stops a map from being lifted?** **Exists:** `dev.mod.glue.six.spiral-staircase`. 2 atoms.
   - *Answer:* An extension, and these failures can be added. Let $A$ be a submodule of $B$ and let $f$ be a map from $M$ to $B/A$. The pairs of an element of $B$ and an element of $M$ over the same element of $B/A$ form an extension of $M$ by $A$, and it splits exactly if $f$ can be lifted to $B$. So the sequence of the maps from $M$ goes on with the extensions of $M$ by $A$, by $B$ and by $B/A$. If every element of the abelian group $M$ has a finite order, the ways to put $M$ on top of $\mathbb Z$ correspond to the homomorphisms $M\to\mathbb Q/\mathbb Z$.
   - *Opening:* Send $k$ modulo $4$ to $\frac k4$ of a full turn. As a map to the turns modulo $1$ this respects sums, and you know that no map to the fractions that respects sums lies over it. So build what one would need. Over each $k$ put a point at every height $\frac k4+n$ with a whole number $n$. This is a spiral staircase with four steps to a floor. What do you get if $k$ goes to $\frac k2$ of a turn? And if every $k$ goes to $0$?
   - *Afterwards the reader can* decide by an extension whether a map lifts
   - *Afterwards the reader can* continue a sequence of maps from $M$ by three terms and compute them for finite groups
   - *Afterwards the reader can* find the middle group that belongs to a homomorphism from a finite abelian group into $\mathbb Q/\mathbb Z$
   - *Needs* [Can one add two ways of sticking modules together?](#extensions-modules): The extension of the pairs over a map.
   - *Needs* [Where does what is lost go?](#exact): The snake lemma, and how one computes its connecting map.
   - *Needs* [Where do equations without a contradiction always have a solution?](#exact): Every map from a subgroup to $\mathbb Q$ can be extended.
   - *Needs* [Which equations have more solutions after dividing out than before?](#exact): What a sequence keeps for the maps from $M$, and the clock of the fractions modulo $1$.
   - *Needs* [Does a subspace still have a basis?](rings.md#pid-modules): A finitely generated abelian group without torsion has a basis.
   - *Leads to* [If it is given how the lower two of three layers are stuck together, and how the upper two are, can all three be built?](#extensions-modules): If the relations of $M$ form a projective module, the last map is surjective. What happens if they do not?
   - *Leads to* [How many characters has a finite abelian group?](groups.md#duality-ab): A finite abelian group has as many characters as elements. Their values are roots of unity, and these are the turns in $\mathbb Q/\mathbb Z$. So there are as many ways to put it on top of $\mathbb Z$.
   - *Leads to* [What can be lifted?](topology.md#coverings): The staircase is the part of the line over four points of the circle. A path can always be lifted there, and a closed one may end on another floor.
   - *For the writer:* Four steps up are one floor, so the staircase is the rule $4x=1$ of the first page. For half turns there are two staircases, one inside the other. The point $(\frac12,1)$ generates one of them, $(0,2)$ has order $2$, and the group is $\mathbb Z\oplus\mathbb Z/2$. For the zero map there is a flat ring on each floor. That the extension splits exactly if the map lifts was shown with the sum, so recall it in two lines. The wrong turn is that the story ends if there is no lift. It breaks when one asks which maps fail in the same way. Two maps give the same extension exactly if their difference can be lifted. So the failures form a group, and the sequence goes on in it. For $\mathbb Z$ in $\mathbb Q$, and an $M$ in which all elements have finite order, different maps give different extensions. Show the other case with the reduction $\mathbb Z/4\to\mathbb Z/2$, which lifts along itself and gives the same extension as $0$. Fix the module $P$ once and for all. The proof that teaches most is Step 1 of mod.glue.six.proof. The snake, which so far computed with numbers, is applied to two rows of maps. Its kernels are the maps from $M$ and its cokernels are the extensions of $M$. Do Step 2 slowly, since it says that the connecting map is the construction by pairs. The last two maps change the bottom of an extension. Read exactness at $\operatorname{Ext}(M,A)$ in these words. The extensions that split when $A$ is enlarged to $B$ are those that come from a map to $B/A$. For the integers prove part (b) of mod.glue.characters before part (c). The elements of finite order stand at the height $0$. With coverings one compares the construction, not the theorem. This page speaks of modules only. The picture shows the three buildings of the opening side by side. Close with x.mod.glue.staircase.
4. **Why does the clock with $8$ hours lose as much under sixfold as the clock with $6$ hours under eightfold?** **Exists:** `dev.mod.glue.common.twenty-four`. 2 atoms.
   - *Answer:* Because behind both losses stand the same numbers, the common multiples of $6$ and $8$ that are not multiples of $48$. Let $M$ and $N$ be modules over a commutative ring, and write $N$ as a projective module $Q$ modulo $L$. What $M\otimes L$ loses in $M\otimes Q$ consists of the common elements of two submodules, up to products, and $M$ and $N$ play the same part in it. This module is called $\operatorname{Tor}_1(M,N)$. It continues the sequence of the tensor products to the left, and $M$ is flat exactly if it is $0$ for every $N$.
   - *Opening:* Multiply by $6$ on the clock with $8$ hours. You get $0,6,4,2,0,6,4,2$, so the hour $4$ is sent to $0$ and is lost. Multiply by $8$ on the clock with $6$ hours. You get $0,2,4,0,2,4$, so the hour $3$ is sent to $0$. If one counts the hour $0$, two hours go to $0$ on each clock, and $2$ is the greatest common divisor of $6$ and $8$. But is there a reason that does not count, a way from the lost hour of one clock to the lost hour of the other? Compute $6\cdot4$ and $8\cdot3$.
   - *Afterwards the reader can* find what a clock loses from common multiples
   - *Afterwards the reader can* compute $\operatorname{Tor}_1$ for two finitely generated abelian groups and for the quotients of a ring by two ideals
   - *Afterwards the reader can* continue a sequence of tensor products by three terms to the left
   - *Afterwards the reader can* use that a quotient is flat to show that nothing is lost
   - *Needs* [What does a tensor product keep, and what does it destroy?](rings.md#modules-first): What a tensor product loses, for a sequence taken modulo $r$.
   - *Needs* [When do all solutions come from the ring?](#exact): Flat modules.
   - *Needs* [From which modules can every map be lifted?](#exact): Projective modules, and every module is a quotient of one.
   - *Needs* [Where does what is lost go?](#exact): The snake lemma.
   - *Helped by* [What stops a map from being lifted?](#extensions-modules): The same use of the snake for maps instead of tensor products.
   - *Leads to* [If it is given how the lower two of three layers are stuck together, and how the upper two are, can all three be built?](#extensions-modules): What stands further to the left?
   - *Leads to* [Can one count the holes of a whole from two halves?](topology.md#homology): Long sequences for spaces. They too are made by connecting maps.
   - *For the writer:* Both products are $24$, the only common multiple between $0$ and $48$. The wrong turn is that what is lost under sixfold belongs to the $8$ alone, or to the map. The reader arrives from modules-first with a formula for one scalar $r$, in which the two sides look different. It breaks when the same $24$ is found twice. A second trap is to read Tor as what $M$ and $N$ have in common. For $M=N=\mathbb Z$ it is $0$. The proof that teaches most is Step 2 of mod.glue.common.proof. Both tensor products are quotients of submodules of one module, and the kernel can be read off. The symmetry is then seen and not computed. For any submodule $A$ of any $B$ what $M\otimes A$ loses is $\operatorname{Tor}_1(M,B/A)$ modulo what comes from $\operatorname{Tor}_1(M,B)$. The latter is $0$ if $B$ is flat. For sums of cyclic groups add one line, that the kernel in part (a) respects finite direct sums. Use the kernel in part (a) as the definition on this page, and say that the usual definition by a resolution comes with the towers. In mod.glue.six-left.proof only name the rows and let the reader apply the snake. The picture shows the numbers from $0$ to $48$ wound eight times round a clock with $6$ hours and six times round a clock with $8$ hours. Between the two ends only $24$ stands at the top of both. Close with x.mod.glue.overlap. The first half of x.mod.homological.torsion explains the name, since $\operatorname{Tor}_1(\mathbb Q/\mathbb Z,A)$ is isomorphic to the group of the elements of finite order in $A$. Its second half waits for the page about towers.
5. **If it is given how the lower two of three layers are stuck together, and how the upper two are, can all three be built?** **Exists:** `dev.mod.glue.towers.three-layers`. 2 atoms.
   - *Answer:* Not always. If the lower two layers and the upper two are given, a tower with all three exists exactly if one element of a second group is $0$. This group is $\operatorname{Ext}^2$, and one finds it from the relations between the relations. For finitely generated modules over a principal ideal domain every such tower exists. Over $\mathbb Z/4$ there are three layers with given joints that cannot be built, and there the list of the groups $\operatorname{Ext}^n$ need not end.
   - *Opening:* Take three layers with two elements each. Stick the lower two together to a clock with $4$ hours, and the upper two as well. What stands there is a clock with $8$ hours. Now build under the rule that $4$ times anything is $0$. The lower two layers obey it, and so do the upper two. Can you build a module with three layers under this rule, in which each two neighbours are stuck together as before?
   - *Afterwards the reader can* decide in small cases whether a tower exists
   - *Afterwards the reader can* compute $\operatorname{Ext}^n$ and $\operatorname{Tor}_n$ from a resolution that repeats itself
   - *Afterwards the reader can* continue the sequences of maps and of tensor products to all degrees
   - *Needs* [What stops a map from being lifted?](#extensions-modules): The sequence of six terms, and when its last map is surjective.
   - *Needs* [Can one add two ways of sticking modules together?](#extensions-modules): The change of the bottom of an extension.
   - *Needs* [What do a loop in a network, a full turn and a missing logarithm have in common?](#exact): The long exact sequence that belongs to a short one of complexes.
   - *Needs* [Does a subspace still have a basis?](rings.md#pid-modules): Over a principal ideal domain the relations have a basis.
   - *Helped by* [Why does the clock with $8$ hours lose as much under sixfold as the clock with $6$ hours under eightfold?](#extensions-modules): The first group on the side of the tensor product.
   - *Leads to* [Why may one choose any resolution?](#resolutions): The groups were computed from one resolution. Why does another one give the same?
   - *Leads to* [What does the length measure?](#resolutions): For which rings is there always a last group?
   - *Leads to* [What are the chains of a nilpotent operator?](linear.md#canonical): Over $K[t]$ there are chains of every length. If $t^2=0$ is required, a chain of length three cannot be built, although each two neighbours fit.
   - *For the writer:* The answer to the last question is no. An element over the top has a double that lies over the middle, and the double of this one is not $0$. So its fourfold is not $0$. The wrong turn is to extend twice. The upper extension has the kernel $B$, and one needs an extension with the kernel $X$ that becomes the given one when $A$ is divided out. The second trap is that it is a question of size. The sum of three groups with two elements obeys the rule, but its neighbours are stuck together in another way, side by side. The proof that teaches most is Step 1 of mod.glue.towers.proof. The towers are the extensions by $X$, and dividing by $A$ is a change of the bottom. So the question is whether a class has a preimage, and an exact sequence answers it. Of mod.homological.long.proof show only the second place, where one resolution is enough and the long sequence of complexes is applied. Fold the rest. Then compute over $\mathbb Z/4$, where the relations between the relations are the same again. Say in one line that $\operatorname{Tor}_n$ is symmetric in all degrees. The picture shows three blocks with two overlapping brackets, and below it the three groups with the tower as the missing preimage. Close with x.mod.glue.three-layers.
6. **When can the corner of a block matrix be cleared?** **Exists:** `dev.mod.glue.corner.find-the-shear`. 2 atoms.
   - *Answer:* The matrices with the blocks $A$, $X$, $0$ and $B$ are the extensions of one operator by another. A shear changes $X$ by some $AY-YB$, and what then remains of $X$ is its class. The corner can be cleared exactly if $\operatorname{tr}(ZX)=0$ for all $Z$ with $ZA=BZ$. If the matrix is similar to the one with $X=0$ in any way at all, then a shear does it.
   - *Opening:* A space with an operator is a module, and one such module on top of another is a matrix with a block of zeros. Take the matrix with the rows $(0,1,s)$, $(0,0,t)$ and $(0,0,0)$. The two blocks have the sizes $2$ and $1$, and the corner is the column of $s$ and $t$. If $t=0$, one can add a multiple of the second basis vector to the third, and $s$ disappears. Such a change is a shear. If $t=1$, no change of basis removes the corner. The square of the matrix is not $0$, and with an empty corner it would be. Now somebody proves by a huge calculation that a matrix with $200$ rows is similar to the one in which its corner is replaced by zeros. The change of basis they found mixes everything. Must there also be a shear that does it?
   - *Afterwards the reader can* solve $AY-YB=X$, or find a matrix $Z$ that forbids a solution
   - *Afterwards the reader can* find the dimension of the space of the classes of corners for small blocks
   - *Afterwards the reader can* decide whether a system of linear differential equations with constant coefficients and a block of zeros can be separated by a constant shear, and separate it if it can
   - *Afterwards the reader can* say why counting proves that a sequence splits, and where this fails
   - *Needs* [What do you get if you add to the integers a new number $x$ with $6x=2$?](#extensions-modules): An extension is a rule, up to a change of the lifts.
   - *Needs* [Can one add two ways of sticking modules together?](#extensions-modules): The sum of two extensions.
   - *Needs* [What does a kept subspace look like in the matrix?](linear.md#invariant): An invariant subspace seen as a block of zeros.
   - *Needs* [What if polynomials are the scalars?](linear.md#annihilate): A space with an operator as a module over the polynomials.
   - *Needs* [Which equations have more solutions after dividing out than before?](#exact): The maps from $C$ into the three modules of a sequence.
   - *Helped by* [What does a subspace become among the measurements?](linear.md#dual): A subspace is known from the functionals that vanish on it.
   - *Leads to* [Can more numbers make two matrices similar?](linear.md#canonical): Two matrices that become similar over a larger field were similar before. This too is shown by a count and not by a formula for the change of basis.
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): If $x'=Ax+Xy$, $y'=By$ and $AY-YB=-X$, then $u=x-Yy$ satisfies $u'=Au$. So the two parts can be solved one by one.
   - *For the writer:* The answer to the opening is yes. The wrong turn is to look for the shear inside the given change of basis. It breaks because the isomorphism need not respect the two maps. The proof that teaches most is Step 1 of mod.glue.fits.proof. Nobody finds the shear. One counts the maps from $C$ to the middle module until the lift of the identity must be there. Then ask what was used. Without finiteness the claim is false, and the witness of mod.exact.false-split is an infinite sum in which there is always room for one more. For finitely generated modules over noetherian commutative rings the claim holds by a theorem of Miyata. This is quoted, not proved. Of mod.glue.corner.proof show Steps 2 and 5, and leave the others to the reader. Say that the space of the classes has the same dimension as the space of the $Y$ with $AY=YB$, while the test uses the $Z$ with $ZA=BZ$. The picture shows the plane of the corners $(s,t)$ of the opening. The shears move a point along the horizontal line through it, so the classes are these lines. Close with x.mod.glue.corner. It quotes from x.lin.bilinear.equation that every corner can be cleared if $A$ and $B$ are complex and have no common eigenvalue.
7. **What do groups have more than modules?** *(bridge)* **Exists:** `dev.mod.glue.among-groups.commutative-sum`. 3 atoms.
   - *Answer:* Let $Q$ and $A$ be abelian groups. Every extension of $Q$ by $A$ as modules over $\mathbb Z$ is one of groups, and the two recipes for the sum give the same result. The central extensions of groups that are missing among the modules are seen by the commutators of lifts. If $Q$ is a sum of cyclic groups, every bilinear map $\beta:Q\times Q\to A$ with $\beta(x,x)=0$ for all $x$ occurs. These maps are called alternating. So for finite $Q$ and $A$ the number of classes of central extensions is the number for modules times the number of alternating maps.
   - *Opening:* The dihedral group and the quaternion group with $8$ elements both have a centre with two elements, and the quotient is the group of four elements in which every square is the neutral element. Add them as extensions of this quotient by the centre. The sum is commutative. Add the quaternion group to itself, and you get the group in which every element except the neutral one has order $2$. How can two groups that are not commutative have a commutative sum?
   - *Afterwards the reader can* decide from a table of errors whether the middle group is commutative
   - *Afterwards the reader can* count the central extensions of a finite abelian group by a finite abelian group
   - *Afterwards the reader can* write down a table of errors with given commutators
   - *Afterwards the reader can* say where the sum of extensions uses that the kernel is commutative
   - *Needs* [Can one add two ways of sticking modules together?](#extensions-modules): The sum of extensions of modules.
   - *Needs* [What do you get if you add to the integers a new number $x$ with $6x=2$?](#extensions-modules): There are as many classes as maps, for finite groups.
   - *Needs* [How does one add two extensions?](groups.md#cocycle): The sum of extensions of groups.
   - *Needs* [Which tables of errors come from a group?](groups.md#cocycle): Tables of errors and the groups that they build.
   - *Needs* [Which groups cover a given group centrally?](groups.md#cocycle): The commutators of lifts in a central extension, and the eight extensions of the four-group by a group of two elements.
   - *Needs* [Why is every finite abelian group a product of cyclic groups?](groups.md#fg-abelian): A finite abelian group is a sum of cyclic groups.
   - *Leads to* [What if the normal subgroup is not abelian?](groups.md#cocycle): If the kernel is not commutative, errors cannot be averaged. For coprime orders there is still a complement.
   - Joins: [What does a choice of representatives leave behind when it is not a homomorphism?](groups.md#cocycle)
   - *For the writer:* The commutators are added too, and in a group with two elements $1+1=0$. In the reading on the sum for groups the same two groups gave the quaternion group. There the subgroup was cyclic with four elements, and the quotient acted on it. Say this at once, or the reader will find a contradiction. The wrong turn is that an extension with a symmetric table of errors is the zero. The extension $\mathbb Z/4$ of $\mathbb Z/2$ by $\mathbb Z/2$ has a symmetric table and does not split. The proof that teaches most is Step 3 of mod.glue.among-groups.proof. One would like to take half of the alternating map, but one may not divide by $2$ if $A$ has two elements. Instead one puts the summands in an order and keeps the part below the diagonal. Recall that the commutator of two lifts depends only on the elements below them and is bilinear, and prove it in a margin. Then read the table of the eight classes again, as four commutative ones and two alternating maps. The comparison of the two sums comes last. It says in which step a commutative kernel is needed. The picture shows the eight classes as the corners of a cube, with the four commutative ones on one face. Adding the class of the quaternion group exchanges this face with the opposite one. Close with x.mod.glue.groups.

<a id="resolutions"></a>

### How long must a resolution be?

1. **Why may one choose any resolution?** 4 atoms.
   - *Needs, traced:* [What can a matrix with $E^2=E$ look like?](rings.md#local) · [What can one element generate?](rings.md#ring-actions)
2. **What does the length measure?** 3 atoms.
   - *Needs, traced:* [If it is given how the lower two of three layers are stuck together, and how the upper two are, can all three be built?](#extensions-modules) · [When does the chain of relations among relations stop?](rings.md#syzygies)

<a id="complexes"></a>

### Why work with complexes when only their homology is wanted?

1. **What does a cone compare?** 8 atoms.
   - *Needs, traced:* [How do the cosets form a group?](groups.md#quotient-group)
2. **How is a total complex read by its rows?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](groups.md#homs) · [Which subgroups are kernels?](groups.md#homs) · [How do the cosets form a group?](groups.md#quotient-group)
3. **What remains of complexes when only their homology counts?** 4 atoms.
   - *Needs, traced:* [If it is given how the lower two of three layers are stuck together, and how the upper two are, can all three be built?](#extensions-modules) · [May one choose an element that is not there?](categories.md#factorise) · [Into which objects can every arrow be continued from a part to the whole?](categories.md#factorise) · [Can one count the holes of a whole from two halves?](topology.md#homology) · [What may be checked near each point?](rings.md#local)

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
   - *Needs, traced:* [What may a linear map do on a basis?](linear.md#basis) · [How much must two subspaces share?](linear.md#dimension)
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
   - *Needs, traced:* [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness) · [What can one do in a space whose points are maps?](analysis.md#operators) · [What changes when the objects have names?](combinatorics.md#series-memory)

<a id="lie-solvable"></a>

### When must a family of operators share an eigenvector?

1. **What do nilpotent operators share?** 3 atoms.
2. **How is semisimplicity tested?** 4 atoms.
   - *Needs, traced:* [How do the factors of a polynomial split a space?](linear.md#canonical) · [What do nilpotent operators share?](#lie-solvable)

<a id="sl2"></a>

### Why does $\mathfrak{sl}_2$ control so much?

1. **What are its representations?** 5 atoms.
2. **Where does it appear without being invited?** 4 atoms.
   - *Needs, traced:* [What do the powers of a nilpotent matrix show?](linear.md#annihilate) · [How does a bent map move volume?](analysis.md#averages) · [How does one take the mean over infinitely many elements?](groups.md#compact-groups) · [What are the pure waves on a group?](groups.md#compact-groups) · [Can a function hide from all waves?](analysis.md#fourier-series) · [How is semisimplicity tested?](#lie-solvable) · [What does a determinant do to volume?](analysis.md#measure) · [What are its representations?](#sl2) · [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral)

<a id="lie-classification"></a>

### Why are there so few simple Lie algebras?

1. **What does a root system record?** 4 atoms.
2. **Which diagrams are possible?** 3 atoms.
   - *Needs, traced:* [What does a root system record?](#lie-classification)
3. **What do the solids have to do with it?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Which numbers can be degrees?](groups.md#characters) · [Why does the count not depend on the cutting?](topology.md#euler) · [Which diagrams are possible?](#lie-classification)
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
   - *Needs, traced:* [What is an antipode?](#hopf-algebras) · [What is a tensor?](linear.md#tensors)

<a id="yang-baxter"></a>

### How does a solution of the Yang–Baxter equation tie a knot?

1. **What is a braiding?** 4 atoms.
   - *Needs, traced:* [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)
2. **How does a knot get a polynomial?** *(bridge)* 6 atoms.
   - *Needs, traced:* [When are two curves linked?](topology.md#degree) · [What does it mean for an object to have a dual?](categories.md#monoidal) · [What is a braiding?](#yang-baxter)
   - Joins: [What do strands know that permutations forget?](groups.md#braids) · [How does one prove that a knot cannot be undone?](topology.md#knots) · [Why may brackets be ignored?](categories.md#monoidal)

## Laws and structures

Algebra that does not say which algebra it is.

<a id="varieties"></a>

### What does a class of algebras lose and gain when it is described by equations?

Birkhoff's theorem says which classes of algebras can be described by equations. They are those that contain with their members all parts, all images and all products. So a class that breaks one of these cannot be described, and for products no additional name for an operation can help. A class that can be described has free algebras, and the question whether an equation holds in all its members becomes a question about one free algebra. In this way one short expression says that three corners force the fourth, and another one says that it is enough to look at two places at a time. Classes of finite algebras may need endless lists of equations that hold from some point on.

*What belongs here.* A reading belongs if it draws a consequence for a whole class from the fact that equations describe it, or shows that they cannot. What an equation is, how one derives another and the proof of Birkhoff's theorem belong with laws and with the two orders. The isomorphism theorems for all algebras belong with structures, and which lattices are distributive belongs with lattices.

1. **Can one always find equations if one may name more operations?** **Exists:** `dev.alg.corners.names.zero-inverse`. 2 atoms.
   - *Answer:* Sometimes. An equation cannot say that something exists, but it can speak of what has a name. If every element has exactly one square root, a symbol for it and two equations describe the class. But no name helps against sizes. A class described by equations contains with two algebras also their product, so its finite sizes can be multiplied. The sizes of the finite fields cannot.
   - *Opening:* There is a field with $2$ elements and one with $3$, and there is none with $6$. People have tried to describe the fields by equations. The trouble seems to be that $0$ has no inverse, so put $0^{-1}=0$ and write $x\cdot x^{-1}\cdot x=x$. This holds in every field. Will one more clever operation and a few more equations do it? Why is there no field with $6$ elements, and what does this have to do with the question?
   - *Afterwards the reader can* lead out of a class by a part, an image or a product
   - *Afterwards the reader can* turn the sentence that there is exactly one solution into a symbol and equations
   - *Afterwards the reader can* show by sizes that no choice of symbols will do
   - *Needs* [Which statements pass from an algebra to its parts, images and products?](#laws): Laws hold in parts, images and products.
   - *Needs* [Which laws hold in all models of given laws, and which models have all laws of given ones?](#two-orders): Birkhoff's theorem, by which nothing else is needed.
   - *Helped by* [What does one have to name before one can speak of a part?](#structures): What counts as a part depends on the named operations.
   - *Leads to* [If three corners always force the fourth, must one formula compute it?](#varieties): So far equations described a class. What can one expression do for all of its members?
   - *Leads to* [Which laws describe the finite things of a kind?](#varieties): The groups whose order is a power of $2$ are closed under parts, images and the product of two, but not under infinite products. What takes the place of equations there?
   - *Leads to* [When is there no best solution?](categories.md#best-solution): Every group has a largest quotient in a class of groups that contains all parts and products of its members. Images are not needed for this.
   - *For the writer:* That the fields are no class described by equations is known from the reading on what a law survives. New is that no further name helps. The wrong turn is the one of the opening. All these equations hold in $\mathbb F_2\times\mathbb F_3$ as well, where $(1,0)\cdot(0,1)=0$. A name helps where the axioms say that something exists. The axiom on inverses says that $x=0$ or $x$ has an inverse, and in a product each component may choose for itself. Recall Birkhoff's theorem in words and do not prove it again. The step that teaches most is that the second equation, $r(xx)=x$, already gives that the root is the only one. Then look once more at $\mathbb Z$ inside $\mathbb Q$. With the name for the half it is no longer a part, and $\mathbb Q/\mathbb Z$ is no longer an image. Two lines on why $6$ is no size of a field are on the page. The picture shows the set $\mathbb Q$ twice with a different box of tools. With the first box $\mathbb Z$ is closed, and with the second it is not. Close with x.alg.corners.names.
2. **Which laws describe the finite things of a kind?** *(bridge)* **Exists:** `dev.alg.corners.lists.in-the-long-run`. 2 atoms.
   - *Answer:* Often the laws that hold for all of them do not describe them, but an endless list does, of which each satisfies all laws from some point on. Take a class of finite algebras with finitely many operations that is not empty and that contains all parts and images of its members and the products of any two. Then there is a sequence of equations such that a finite algebra belongs to the class exactly if it satisfies all but finitely many of them. For monoids such classes say something about languages, since every language that an automaton can read has a smallest finite monoid.
   - *Opening:* Which laws in one letter hold in all groups whose order is a power of $2$? Only $x^0=e$, because $x^k=e$ fails for $k\ge1$ in a cyclic group with $2^n>k$ elements. So laws in one letter cannot tell these groups from the group with three elements. Now read the list $x^2=e$, $x^4=e$, $x^8=e$, and so on. What does a group with $2^n$ elements do with this list? And what does the group with three elements do? In the same way one can describe what some machines with a finite memory can recognise.
   - *Afterwards the reader can* write an endless list for a class of finite groups or monoids
   - *Afterwards the reader can* show that a class of finite algebras has no list by leading out of it with a product of two
   - *Afterwards the reader can* find the smallest monoid of a simple language and test it with a list
   - *Needs* [Which laws hold in all models of given laws, and which models have all laws of given ones?](#two-orders): Birkhoff's theorem.
   - *Needs* [What is the freest algebra with given laws?](#laws): Free algebras, and that they lie in a product.
   - *Needs* [Which operations can be composed from given ones?](#laws): The free algebra of a finite algebra on finitely many letters is finite.
   - *Needs* [What does a word do to all states at once?](computation.md#finite-memory): The monoid of a language.
   - *Leads to* [Which languages can be described by a pattern?](computation.md#finite-memory): Patterns with "or", "followed by" and repetition describe all regular languages. If one allows "not" and forbids repetition, one gets by a theorem of Schützenberger exactly the regular languages whose monoid satisfies $x^{n+1}=x^n$ from some $n$ on. That page does not treat this.
   - *Leads to* [What do the orders of elements say about a finite group?](groups.md#nilpotent): The finite nilpotent groups. Their list consists of the laws of groups, repeated again and again, and of the laws that longer and longer commutators are $e$.
   - Joins: [What can be recognised with a finite memory?](computation.md#finite-memory)
   - *For the writer:* A group with $2^n$ elements breaks at most finitely many of the laws in the list. The group with three elements breaks every one. The wrong turn is to repeat Birkhoff's proof. There every algebra is an image of a free one, and the free one lies in a product. Here this product has infinitely many factors, and the class has only finite members. The repair is the proof that teaches most. Take only $n$ letters and only the first $n$ members, and write down the table of the free algebra that arises, which is finite. Then a finite algebra that satisfies this list and has at most $n$ elements is an image of it. Say why the group laws are repeated in the lists. If each stood there only once, its failure would not count. The theorem of Schützenberger is quoted with its year, 1965, and not proved. What is worked out is the example of the words of even length, whose monoid is a group with two elements and breaks every one of these laws. The picture shows a staircase of classes, each with its own finite list, and one algebra that stands on all steps from some step on. Close with x.alg.corners.lists.
3. **If three corners always force the fourth, must one formula compute it?** **Exists:** `dev.alg.corners.fourth.missing-corner`. 3 atoms.
   - *Answer:* Yes, if the class is described by equations. Suppose that for every algebra $R$ of pairs in it three corners $(a,c)$, $(b,c)$ and $(b,d)$ in $R$ force the fourth one, $(a,d)$. Then there is one expression $p$ with $p(x,y,y)=x$ and $p(x,x,y)=y$ for all members. One finds it by asking the free algebra on two letters. For groups it is $xy^{-1}z$. It is the same to say that any two congruences can be exchanged. Then an algebra of pairs consists of blocks along a common quotient, if every element of both sides occurs in it.
   - *Opening:* Take the pairs $(m,n)$ of whole numbers with $m\le n$. If you add two of them, you get another one. The pairs $(0,0)$, $(0,1)$ and $(1,1)$ are three corners of a rectangle, and the fourth, $(1,0)$, is missing. Now take a set of pairs that is closed under subtraction too. Then the fourth corner is never missing, because $(a,c)-(b,c)+(b,d)=(a,d)$. So one formula fills all these corners. Think of any other kind of algebra that is described by equations. If in it three corners always force the fourth, must there be a formula that does it?
   - *Afterwards the reader can* compute the fourth corner with a given expression, also in a Latin square
   - *Afterwards the reader can* show with a single relation that a class has no such expression
   - *Afterwards the reader can* describe an algebra of pairs in which every element of both sides occurs by a common quotient
   - *Afterwards the reader can* find a term by asking the free algebra whether it must contain an element
   - *Needs* [When do two quotients of a thing make up the whole?](#structures): The fourth corner in a group, and the chain in which it stays empty.
   - *Needs* [Which equivalence relations let the classes calculate?](#structures): Congruences.
   - *Needs* [What is the freest algebra with given laws?](#laws): The free algebra on two letters. An equation between its letters holds everywhere in the class.
   - *Needs* [What does a formula need besides its symbols?](#laws): What a set of elements generates consists of the values of terms.
   - *Helped by* [Which subgroups does a product have besides the obvious ones?](groups.md#direct): Subgroups of a product of two groups.
   - *Leads to* [What did the proof use of groups?](groups.md#jordan-holder): For groups and modules congruences can be exchanged. There two complete dismantlings, if there are any, give the same pieces.
   - *Leads to* [What are the elements of a lattice if they are not sets?](#lattices): If any two congruences on an algebra can be exchanged, their lattice is modular.
   - *Leads to* [When is it enough to check two at a time?](#varieties): What does the opposite rule say, where the two equal entries win and not the third one?
   - *For the writer:* Say how this continues the page with the table of two congruences. There the corners were elements, and here they are the places that are taken. The main example are Latin squares with three operations, the product and the two divisions. They have no neutral element, and brackets may matter. The wrong turn is $(x/y)z$, which imitates $xy^{-1}z$. It satisfies the first equation and not the second, as the square $-x-y$ modulo $3$ shows. The other bracket, $x(y\backslash z)$, satisfies only the second. Repair it by putting $x/(y\backslash y)$ in the place of $x$. Do not speak of rectangles inside the table of a Latin square. There the three entries do not determine the fourth. The proof that teaches most is Step 3 of alg.corners.rectangles.proof. Put the three pairs $(x,x)$, $(x,y)$ and $(y,y)$ of letters into the relation and ask whether $(y,x)$ must be in it. If yes, then because a term says so, and this term is the formula. Keep the order of the three pairs, since the next page does the same with three places. Then ask where it was used that the class is described by equations. The finite Latin squares with the product alone also force the fourth corner, and they have no formula, but they are no such class. In a finite one a set of pairs that is closed under the product is closed under the divisions. In $\mathbb Z/n$ with the addition a formula would be $\alpha x+\beta y+\gamma z$ with $\alpha,\beta,\gamma\ge0$, the same for all $n$. Then $p(x,y,y)=x$ gives $\beta+\gamma=0$, so $p(x,x,y)$ does not depend on $y$. Show Step 1 first, read it backwards, and let the reader do Step 2 with a drawing. The equivalence with exchanged congruences is an older theorem. Show Steps 2 and 3 of alg.universal.malcev.proof, since the common quotient needs that $\alpha\circ\beta$ is a congruence, and leave out Step 1. For alg.corners.fibre-product let the reader see first that two rows with a common column are equal. The proof says the same with congruences. The picture shows the pairs of remainders of $0,\dots,11$ modulo $4$ and modulo $6$, not sorted. For part (a) of the last problem the reader may move rows and columns in it until two full blocks appear. Beside it stands the chain $0<1<2$ in a square of four places. Close with x.alg.corners.fourth.
4. **When is it enough to check two at a time?** **Exists:** `dev.alg.corners.vote.middle-one`. 3 atoms.
   - *Answer:* When there is a rule for a vote. If an expression $m$ returns the majority, that is $x$ whenever at least two of its three entries are $x$, then every algebra of finite rows, with entries from algebras of the class, is known from its pairs of places. In a class described by equations the converse holds too. Lattices have such an expression, and groups do not. The same vote gives finitely many intervals a common point if each two of them meet.
   - *Opening:* Three people are each free for one unbroken stretch of the day. Any two of them can meet. Then all three can meet at once. Now let Ada come on Monday and Tuesday, Ben on Tuesday and Wednesday, and Cleo on Monday and Wednesday. Any two of them can meet, and all three never. Is it the unbroken stretch that makes the difference? Here is a case without days. Of two lamps it is said that the first is off, that the second is off, and that exactly one is on. Again each two of the three can be true, and not all three. What do stretches have that these conditions do not have?
   - *Afterwards the reader can* find a common solution from three partial ones by a vote
   - *Afterwards the reader can* show by one relation that a class has no expression for the majority
   - *Afterwards the reader can* tell whether a set of rows of zeros and ones is given by conditions on two places
   - *Needs* [If three corners always force the fourth, must one formula compute it?](#varieties): How the free algebra answers with a term.
   - *Needs* [When does every set have a best bound?](#two-orders): The supremum of two elements, used for two congruences.
   - *Needs* [What does one have to name before one can speak of a part?](#structures): Lattices as algebras with two operations.
   - *Needs* [Which equivalence relations let the classes calculate?](#structures): Congruences.
   - *Helped by* [Is there always a reason why an operation cannot be built?](#two-orders): Which conditions are respected by an operation.
   - *Leads to* [What do few points decide?](geometry.md#helly): On a line pairs are enough for finitely many intervals, by the vote of this page. In the plane the three sides of a triangle meet in pairs only, and one must ask for three at a time. This has another proof.
   - *Leads to* [How near are easy and hard problems to each other?](computation.md#hard): If each place has only two values, conditions on two places are easy to solve together, and conditions on three places can be as hard as anything in NP.
   - *Leads to* [Can two different finite things obey exactly the same laws?](#varieties): With a majority the congruences form a distributive lattice. What does this say about algebras that cannot be taken apart?
   - *For the writer:* The wrong turn is that unbroken stretches are the reason. It is better to ask for a rule. Let $a$ be a time that suits the first two people, $b$ one for the last two and $c$ one for the first and the last. The middle one of $a,b,c$ suits everybody, since each person has two of the three. For the lamps no rule can do this. Each condition is closed under the vote of three of its own members, but here two members and any third state would have to give a member. The vote of $00$, $10$ and $01$ is $00$, which breaks the last condition. The proof that teaches most is Step 1 of alg.corners.pairs.proof, three candidates with one fault each. Set Step 2 beside the step with the free algebra of the last page. Write each time the entries at one place as a row. There the rows were $xxy$ and $xyy$ and the answer was $y$ and $x$. Here they are $xxy$, $xyx$ and $yxx$, and the answer is $x$ three times. Prove the statement on congruences last. Three lines with a chain are enough. In a margin say that solving congruences in whole numbers also works in pairs, although no expression in the ring $\mathbb Z$ gives a majority. The picture shows a cube with the four corners that satisfy $x+y+z=0$ modulo $2$. On three faces its shadow is the full square. Close with x.alg.corners.meetings.
5. **Can two different finite things obey exactly the same laws?** *(tangent)* **Exists:** `dev.alg.corners.laws.square-and-quaternions`. 1 atoms.
   - *Answer:* Yes. The group of the symmetries of a square and the quaternion group satisfy the same equations, and neither can be taken apart. If there is an expression for the majority, this cannot happen. Then two finite algebras that cannot be taken apart and have the same laws are isomorphic. More precisely, every such algebra with the laws of $A$ is an image of a part of $A$.
   - *Opening:* The symmetries of a square and the quaternions $\pm1,\pm i,\pm j,\pm k$ both form a group with eight elements. In the first one five elements have order $2$, and in the second only one. Find an equation, in as many letters as you like, that holds in one of the groups and not in the other.
   - *Afterwards the reader can* show that two groups have the same laws by building each from the other
   - *Afterwards the reader can* find the irreducible algebras that satisfy the laws of a small lattice
   - *Afterwards the reader can* conclude from a theorem that a law exists without writing it down
   - *Needs* [When is it enough to check two at a time?](#varieties): An expression for the majority makes the congruences distributive.
   - *Needs* [Which algebras cannot be taken apart any further?](#structures): Algebras that cannot be taken apart have a least congruence other than equality.
   - *Needs* [What is the freest algebra with given laws?](#laws): The free algebra lies in a product.
   - *Helped by* [What if a filter decides about every set?](topology.md#convergence): Filters that decide about every set.
   - *Leads to* [What does the table know about the group, and what has it lost?](groups.md#characters): The two groups with eight elements also have the same table of characters. This is only alike. The page here does not give it.
   - *Leads to* [Which pictures are forbidden?](#lattices): The pentagon and the diamond have different laws, in both directions. Which lattices contain neither of them?
   - *For the writer:* There is no such equation. Say so soon after the opening. Say also that groups have no expression for the majority, so the theorem does not speak of them. The wrong turn is that the four additional elements of order $2$ must show in some law. A law is a sentence about all values, and it cannot say how many of them solve an equation. Give the quaternions an element $t$ that commutes with everything and has the square $-1$. Then $it$ has order $2$, and with $j$ it generates the symmetries of the square. The same trick leads back. The proof that teaches most is the one of alg.corners.small-pieces. An algebra with the laws of $A$ is a quotient of an algebra of families in $A$. Ask which sets of places decide, that is, for which sets families that agree there become equal in the quotient. The distributive law, together with the fact that the quotient cannot be taken apart, says that of two sets whose union decides one decides already. Two decisive sets may still have no place in common, as in the diagonal of $A\times A$. So choose by Zorn's lemma a largest filter of decisive sets. Of a set and its complement it contains exactly one. Now the places can vote, and as $A$ is finite, the vote reads off one value. Introduce the filter in this way, without any theory. Then x.alg.corners.same-laws shows what the theorem gives for free. There are laws that tell the pentagon and the diamond apart, and nobody had to find them. The picture shows families as columns over the places, with a decisive set of places on which a column has a single value.

<a id="lattices"></a>

### When is a lattice a lattice of sets?

Exactly if $\wedge$ and $\vee$ distribute over each other, and two small pictures are all that can prevent it. The laws can also be read from counting. The formula for the size of a union of two sets has a counterpart in modular lattices with finite chains, and the one for three sets only in distributive ones. A lattice that is no lattice of sets is still a lattice of equivalence relations. If it is a lattice of sets, one can ask which sets they are. In the finite case the sets are the lower sets of a finite order, which is found again in the lattice. In an infinite Boolean algebra there may be no smallest pieces. There a point is a consistent way to answer all questions, and the points form a compact space. If the algebra consists of sentences, the points are the ways to make them true or false.

*What belongs here.* A reading belongs if it says what the elements of an abstract lattice can be, sets, sentences, subspaces or equivalence relations, or how one sees from the lattice that they cannot be such things. Suprema and infima in an order belong with the two orders, distributive lattices as products of small pieces with structures, and the lattice of the subgroups of one group with subgroups.

1. **Which pictures are forbidden?** 4 atoms.
   - *Answer:* Two, the pentagon and the diamond. A lattice is distributive exactly if none of them occurs in it with the meets and joins of the whole lattice. It is the same to say that $x\wedge z$ and $x\vee z$ together determine $x$, when $z$ is known. If only the pentagon is missing, the lattice is modular, as the lattice of the normal subgroups of a group is.
   - *Opening:* I think of a positive whole number. Its greatest common divisor with $12$ is $4$, and its least common multiple with $12$ is $24$. Then you know the number. Now I think of a line through $0$ in the plane. It has only $0$ in common with the horizontal axis, and the two together span the plane. You know hardly anything about it. What do numbers have that lines do not have? It is not only that numbers can be multiplied. With sets the same works. If you know a set $Z$, and also $X\cap Z$ and $X\cup Z$, you know $X$.
   - *Afterwards the reader can* decide from a diagram whether a small lattice is modular or distributive
   - *Afterwards the reader can* find the five elements of a forbidden picture from three elements that break a law
   - *Afterwards the reader can* tell a part of the order from a part of the lattice
   - *Needs* [What does one have to name before one can speak of a part?](#structures): Lattices as algebras with two operations, and what a part of one is.
   - *Needs* [What does the pattern of subgroups remember of the group?](groups.md#subgroups): Diagrams of the subgroups of a group.
   - *Helped by* [Which algebras cannot be taken apart any further?](#structures): Every distributive lattice is a lattice of sets. How one sees that a lattice is distributive is left open there.
   - *Leads to* [Which sets are they if the lattice is finite?](#lattices): A lattice without the two pictures is a lattice of sets. If it is finite, which sets are they?
   - *Leads to* [When can one count what a lattice is made of?](#lattices): What is a lattice good for that may have diamonds, but no pentagon?
   - *For the writer:* The number in the opening is $8$. The wrong turn is to look for the pentagon in the drawing. Among the divisors of $12$ the numbers $1<2<4<12$ and $3$ are ordered like it, and yet the six divisors of $12$ together form a distributive lattice. It breaks at the join, since the least common multiple of $2$ and $3$ is $6$ and not $12$. So the meets and joins of the picture must be those of the whole lattice. The proof that teaches most is the one of the pentagon criterion, since three elements that break the modular law produce the picture themselves. Show it completely. For the diamond show how $d$ and $u$ are found and that two of the three middle elements meet in $d$, and turn the lattice upside down for the joins. Then say where the modular law was used. In the pentagon $c,a,b$ break the distributive law, and there $d=a$ and $u=c$. So one gets no diamond, and one has to test the modular law first. Show of grp.order.modular-lattice only that normal subgroups satisfy the law. The picture shows the pentagon and the diamond, each with two elements in colour that $z$ cannot tell apart, and beside them the six divisors of $12$ with the false pentagon. Tell the reader how the inquiry goes on. Two pages ask what a lattice is good for that is no lattice of sets, and three ask which sets one gets if it is one. In a margin say that planar graphs also have two forbidden pictures. This is only alike, and no proof leads from one theorem to the other. Close with x.alg.points.pictures.
2. **When can one count what a lattice is made of?** 5 atoms.
   - *Answer:* In a modular lattice all finite maximal chains between two elements have the same length. If every element is reached from the least one by such a chain, the length $d$ satisfies $d(x)+d(y)=d(x\wedge y)+d(x\vee y)$. Conversely, if a map to the real numbers satisfies this equation and grows strictly, the lattice is modular. The formula for three elements that one knows from sets holds for such a map exactly if the lattice is distributive.
   - *Opening:* For two subspaces $\dim(U+V)=\dim U+\dim V-\dim(U\cap V)$, just as for the numbers of elements of two finite sets. For three sets one adds the three numbers, takes away those of the three intersections in pairs and adds the one of the common intersection. For three different lines through $0$ in a plane this gives $3$ instead of $2$, as you know. Now forget the vectors and keep only which subspace lies in which. Can one still see the dimension, and why the first formula holds and the second does not? And what if you do the same with the subgroups of a group?
   - *Afterwards the reader can* compare two maximal chains by moving steps across a square
   - *Afterwards the reader can* show with a pentagon that a lattice has no strict measure
   - *Afterwards the reader can* decide by one formula whether a lattice with a dimension is distributive
   - *Needs* [Which pictures are forbidden?](#lattices): The pentagon, modular and distributive lattices.
   - *Needs* [How much must two subspaces share?](linear.md#dimension): The dimension of a sum, and the failure for three subspaces.
   - *Helped by* [Do two complete dismantlings give the same pieces?](groups.md#jordan-holder): Two complete dismantlings of a group.
   - *Leads to* [What did the proof use of groups?](groups.md#jordan-holder): The normal subgroups of a group form a modular lattice. For a finite group two maximal chains of them have the same length, and there one also compares the pieces.
   - *Leads to* [What are the elements of a lattice if they are not sets?](#lattices): Subspaces are not only a lattice, they also sort the vectors. Can every lattice sort something?
   - *For the writer:* The wrong turn is to think that a lattice has a dimension as soon as all its maximal chains have the same length. For the subgroups of the group of the square all of them have three steps, and still the lattice contains a pentagon. There the length does not satisfy the formula for two. The proof that teaches most is Step 2 of alg.points.count.proof. Use the formula for two three times, and what is left over is the measure between the two sides of the distributive law. So the formula for three does not fail for some hidden reason. It fails by exactly the amount by which the law fails. For the three lines this is $1$. Before this show that two maximal chains have the same length, by moving steps across a square. The formula for two then follows by measuring both sides of a square. Quote the bound for all chains, statement 2 of grp.order.modular-chain-lengths. The picture shows a square of the lattice with a step that moves from one side to the opposite one, and below it the diamond of the plane with its three lines. Close with x.alg.points.count.
3. **What are the elements of a lattice if they are not sets?** 3 atoms.
   - *Answer:* Ways to sort. Every lattice is a lattice of equivalence relations on some set. The meet of two is to be related by both, and the join is to be linked by a chain in which the two take turns. Four steps are enough in each chain, if the set is well chosen. If three are always enough, whichever of the two relations begins, the lattice is modular. Since equivalence relations give groups of permutations, every lattice is a part of the lattice of the subgroups of some group.
   - *Opening:* There are three ways to divide four people into two pairs. No two people are together in two of these ways, and any two of the ways link all four by a chain. Put a way of sorting below another one if people who are together in the first are together in the second. Then these three, with "each alone" and "all together", form the diamond, which is no lattice of sets. Can you find the pentagon too, among all the ways to sort four people? The meet must always be "together in both", and the join "linked by a chain". And is there a lattice that cannot be found in this way, even with infinitely many people?
   - *Afterwards the reader can* represent a small lattice by equivalence relations
   - *Afterwards the reader can* count the steps that a chain needs and draw a conclusion about the lattice
   - *Afterwards the reader can* add new points to a set in order to repair one failure without causing another
   - *Needs* [Which pictures are forbidden?](#lattices): The pentagon, the diamond and the modular law.
   - *Needs* [Which equivalence relations let the classes calculate?](#structures): Equivalence relations and their classes.
   - *Needs* [When do two quotients of a thing make up the whole?](#structures): One relation after another, and that one step of each may not be enough.
   - *Needs* [Which few permutations give all of them?](groups.md#cycles): Exchanges along a path generate all permutations of its points.
   - *Helped by* [Which statements pass from an algebra to its parts, images and products?](#laws): Laws hold in parts. The closing problem uses this for one equation.
   - *Helped by* [What does the pattern of subgroups remember of the group?](groups.md#subgroups): The lattice of the subgroups of a group.
   - *Leads to* [Which sets are they if the lattice is finite?](#lattices): Back to the lattices that are lattices of sets. If such a lattice is finite, which sets are they?
   - *Leads to* [If three corners always force the fourth, must one formula compute it?](#varieties): If any two congruences can be exchanged, two steps are enough, and the lattice of the congruences is modular.
   - *Leads to* [What does the pattern of subgroups remember of the group?](groups.md#subgroups): Here a lattice is a part of the lattice of all subgroups. The question which lattices are the lattice of all subgroups of a group is another one, and not every finite lattice is.
   - *For the writer:* Show in three lines that the relation "linked by a chain" is the smallest equivalence relation that contains both. The pentagon with four people is in alg.points.eg-four-people. In it three steps are always enough if one may choose who begins, and it is not modular. So the words "whichever begins" are needed. The wrong turn is to take the elements of the lattice as people and to hope that they are enough. If there is no least element, add one first. For different elements $x$ and $y$ let $x\vee y$ say how far they are apart. This gives equivalence relations, and meets are right, but if $a$ and $b$ are not comparable, no chain leads from $0$ to $a\vee b$. So put in the people who are missing. The proof that teaches most is this step. Hang a path with the labels $a$, $b$, $a$, $b$ between $x$ and $y$. This loop has five labels, the four new ones and the old distance. Each must be at most the join of the others, or it would have to shrink. Here $a$ and $b$ occur twice, and the old distance is at most $a\vee b$. With two new people and the labels $a$, $b$, $a$ this can fail. In the pentagon take $0$ and $c$. The label $b$ would have to shrink to $b\wedge c=0$, and then $c\le a$. This is the theorem on three steps, seen from the other side. The distances to all the others are chosen as large as the triangle inequality allows. New gaps arise, and one repeats this for ever and takes the union. Show the drawing with $x$, $z_1$, $z_2$, $z_3$, $y$ and the labels $a$, $b$, $a$, $b$ first, and check the triangle inequality in the case of $z_1$ and $z_3$ together. Give the other cases to the reader, and also the task to write down all distances for the pair $0$, $c$ in the pentagon. The converse of alg.points.three-steps, that every modular lattice can be represented so that three steps are always enough, is a theorem of Jónsson from 1953 and is quoted. Say that the set built in this way is always infinite, also for a finite lattice. That a finite set is enough for a finite lattice is a much harder theorem of Pudlák and Tůma from 1980, which is quoted. Whether every finite lattice is the lattice of all congruences of a finite algebra is open as far as we know in December 2026. Close with x.alg.points.sorting.
4. **Which sets are they if the lattice is finite?** 2 atoms.
   - *Answer:* The lower sets of a finite order, that is, the sets that contain with each element all that is below it. The order is found again in the lattice. It consists of the elements other than the least one that are not the join of two smaller ones. So a finite distributive lattice is known by a smaller order, often a much smaller one, whose number of elements is the number of steps from the bottom to the top.
   - *Opening:* Take three switches, and gates for "and" and "or", which give a signal if both inputs have one, or if at least one has. There is no gate for "not", and every circuit uses at least one switch. Two circuits count as equal if they always give the same answer. One can build $18$ different ones. With four switches there are $166$. For nine switches the number was found only in 2023, and it has $42$ digits. Such numbers grow too fast for a list. Is there something small from which one can build the whole lattice of the circuits?
   - *Afterwards the reader can* read the irreducible elements off a diagram
   - *Afterwards the reader can* draw the lattice that belongs to an order with few points
   - *Afterwards the reader can* decide which finite distributive lattices are Boolean algebras
   - *Needs* [Which pictures are forbidden?](#lattices): The two pictures, and distributive lattices.
   - *Needs* [Which algebras cannot be taken apart any further?](#structures): Distributive lattices are lattices of sets.
   - *Needs* [Which operations can be composed from given ones?](#laws): What can be built from "and" and "or".
   - *Needs* [What is an arrow in the mirror image of finite orders?](categories.md#forgetting): Homomorphisms as monotone maps in the other direction.
   - *Leads to* [What is a point if there are no smallest pieces?](#lattices): Irreducible elements are the points of a finite lattice. What are the points if there are no smallest pieces?
   - *Leads to* [What is a topology on a finite set?](topology.md#without-distance): On a finite set the topologies are the same as the preorders. If different points can be told apart by an open set, the preorder is an order, and the open sets are its upper sets.
   - *For the writer:* The circuits for nine switches are one number, not a theorem. Say who found it, two groups independently, and that the known number includes the two constant circuits. The wrong turn comes from the subsets of a finite set. There the points are the smallest elements above the least one. For the divisors of $72$ these are $2$ and $3$, and they do not tell $2$, $4$ and $8$ apart. One needs $2$, $4$, $8$, $3$ and $9$, which form two chains. The proof that teaches most is the step in which an irreducible element below $x\vee y$ is below $x$ or below $y$. It is what one knows of a prime number that divides a product. The diamond shows where the distributive law is used in it. Then answer the opening. For three switches the small thing is an order with six elements. For $n$ switches it has $2^n-2$, and to count its lower sets is still the hard part. Say this openly. The picture shows the order with five points for $72$ beside the grid of its twelve divisors, with one lower set coloured in both. Close with x.alg.points.finite.
5. **What is a point if there are no smallest pieces?** 4 atoms.
   - *Answer:* A consistent way to answer for each element $a$ the question whether the point lies in $a$. In a Boolean algebra there are enough such points to tell any two elements apart. They form a compact space, and the algebra is found again as the family of the sets that are open and closed. Homomorphisms become continuous maps in the other direction.
   - *Opening:* Take all finite unions of intervals $[a,b)$ with rational numbers $0\le a<b\le1$. Unions, intersections and complements in $[0,1)$ stay in the family. Now forget the numbers. Keep only the names of the members of the family, and which one is the union, the intersection or the complement of which. No piece is smallest, since each interval can be halved. Can you find the points again? And how often will you find $\frac12$?
   - *Afterwards the reader can* find all points of some Boolean algebras, such as the one of the finite sets of numbers and their complements
   - *Afterwards the reader can* show that a Boolean algebra is not the algebra of all subsets of a set
   - *Afterwards the reader can* pass from a homomorphism of algebras to a map of spaces and back
   - *Needs* [Which sets are they if the lattice is finite?](#lattices): The points of a finite distributive lattice.
   - *Needs* [What if a filter decides about every set?](topology.md#convergence): Filters that decide about every set. Here they decide only about the members of a family.
   - *Needs* [How does one name every point with yes and no?](topology.md#compact): The space of all sequences of zeros and ones.
   - *Helped by* [What is the value of a ring element at a point?](rings.md#ideal-points): Prime ideals, for the ring at the end of the page.
   - *Helped by* [If any finitely many wishes can be granted, can all?](topology.md#compact): Compact spaces, and closed sets of which finitely many always have a common point.
   - *Helped by* [What is an arrow in the mirror image of sets?](categories.md#forgetting): Sets and their algebras of subsets.
   - *Leads to* [Is a proof with "and", "or" and "not" a calculation in an algebra?](#lattices): Sentences also form a Boolean algebra. What are its points?
   - *Leads to* [When does the space of primes fall into two pieces?](rings.md#spectrum): A Boolean algebra is a ring in which every element is its own square. Its prime ideals are the complements of the ultrafilters, so the space of this page is the space of the primes of this ring.
   - *For the writer:* Begin with a bridge. In a finite distributive lattice take with an irreducible element all elements above it. This family answers for each element whether the point lies in it, and its answers are consistent. Families with consistent answers can exist even if there are no irreducible elements. In the opening one finds every irrational number between $0$ and $1$ once, every rational number strictly between $0$ and $1$ twice, and each end once, $0$ and "just before $1$". The first wrong turn is to look for smallest pieces. For finite algebras this is right, and here there are none. The second one is to take a point for each number to which intervals shrink. At $\frac12$ the intervals $[\frac12,\frac12+\varepsilon)$ and $[\frac12-\varepsilon,\frac12)$ both shrink to $\frac12$, and the algebra can tell them apart. So there are two points, "$\frac12$" and "just before $\frac12$". The proof that teaches most is the step in which a largest filter decides every question. If it does not contain $a$, it contains some $f$ with $a\wedge f=0$, and then $f\le a'$. Zorn's lemma gives the largest filter. In the proof of alg.points.stone-round let the reader find the common point from compactness. Show of alg.points.boolean-ring the two formulas for $a+b$ and $ab$ and the part on prime ideals. Leave the way back to the reader, with the hint to square $a+b$ first. That the space of the opening is the Cantor space uses a theorem that is quoted here, top.characterisations.cantor. The picture shows the Cantor set, where the two ends of each gap are the two points of one rational number. Close with x.alg.points.boolean.
6. **Is a proof with "and", "or" and "not" a calculation in an algebra?** *(bridge)* 2 atoms.
   - *Answer:* Yes. Call two sentences equal if each can be proved from the other. Then the sentences form the freest Boolean algebra on the letters, and a sentence can be proved exactly if it equals $1$. The points of this algebra are the ways to make the letters true or false. That what is always true can be proved says that there are enough points.
   - *Opening:* Two people talk only about whether it rains and whether it is windy, and they use "and", "or", "not" and "if". They can talk for ever. But if one counts two sentences as equal when each can be proved from the other, there are only $16$ things to say. One of them says that if it rains it is windy, or if it is windy it rains. In daily speech this sounds wrong. Here "if A, then B" is false only if A is true and B is false. Which of the sixteen is it? And what if there are infinitely many letters, and infinitely many sentences that are assumed?
   - *Afterwards the reader can* decide by a calculation whether a sentence can be proved
   - *Afterwards the reader can* explain why a sentence that cannot be proved from given ones is false for some valuation for which these are true
   - *Afterwards the reader can* count the sentences with a given number of letters up to provable equivalence
   - *Needs* [What is a point if there are no smallest pieces?](#lattices): Every filter lies in an ultrafilter, and ultrafilters are points.
   - *Needs* [Which few rules of proof are enough?](logic.md#truth): Axioms, derivations and the deduction theorem.
   - *Needs* [What is the freest algebra with given laws?](#laws): The freest algebra with given laws.
   - *Helped by* [Which operations can be composed from given ones?](#laws): Every table can be composed from one operation.
   - *Leads to* [Can a world be made out of words?](logic.md#truth): With "every" and "some" one needs in addition a name for each thing that is said to exist. The plan is alike, but it is another theorem.
   - *Leads to* [Is the compactness of logic the compactness of a space?](logic.md#compactness): There the points are what is true in a structure, and compactness of the space is again the theorem on finite reasons.
   - Joins: [What does it mean to satisfy a law?](#laws) · [Why does everything that is true in every structure have a proof?](logic.md#truth)
   - *For the writer:* The sentence of the opening is always true, so it is the $1$ of the algebra. The wrong turn is to think that each sentence is now $0$ or $1$. Neither "it rains" nor "it does not rain" can be proved, so the letter $p$ is neither of the two. The algebra with two elements appears only when one chooses a point. So "cannot be proved" and "can be refuted" are different things already here. The proof that teaches most is the one of alg.points.theories. What follows from the premises and the denied sentence is a filter, and an ultrafilter that contains it is the valuation that one looks for. If the letters can be listed, one can go through the sentences one after another and decide each, as in the older proof with largest consistent sets, but in general no procedure carries this out. For arbitrarily many letters one uses Zorn's lemma. Do not use the completeness theorem to show that the classes form a Boolean algebra, or the page puts in what it wants to get out. Everything comes from the rules after the deduction theorem. Show Steps 1, 2, 4 and 5 of alg.points.sentences.proof and give Step 3 to the reader with the hint to derive the same sentence from $B$ and from $\neg B$. Steps 1 to 3 do not show that $0\ne1$ or that $p$ is neither. Step 5 does, with the algebra with two elements in Step 4, so settle the wrong turn after it. The number $16$ needs that sentences with equal tables are provably equivalent. The finite case of the theorem is known from the page on the rules of proof, where it was proved with tables. New on this page are infinitely many premises, and that valuations are points. The picture shows the sixteen sentences as a cube of four dimensions, with $1$ at the top and the four complete reports on the weather just above $0$. Close with x.alg.points.sentences.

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
