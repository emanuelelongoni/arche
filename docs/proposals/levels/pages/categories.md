<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Category theory

A turntable. It has few theorems of its own at the start; other trees are placed on it and turned.

## Arrows

Thinking with arrows only.

<a id="arrows-first"></a>

### Is an object anything more than the arrows into it?

1. **What are arrows allowed to be?** 12 atoms.
2. **What can be cancelled?** 9 atoms.
3. **Do points see everything?** 7 atoms.
   - *Needs, traced:* [Which subgroups are kernels?](groups.md#homs) · [What is an end of a category?](#uniqueness)
4. **Why does knowing all maps out of an object mean knowing the object?** 7 atoms.

<a id="forgetting"></a>

### What does a category forget about its objects?

1. **When are two objects the same?** 9 atoms.
2. **When are two categories the same?** 5 atoms.
3. **Is a group a category?** 7 atoms.
4. **What does turning all the arrows round prove?** *(tangent)* 7 atoms.

<a id="size"></a>

### How large may a category be?

1. **Which collections are too large to be sets?** 5 atoms.
   - *Missing, definition:* A Grothendieck universe, and what each convention on size allows. cat.size proves the obstructions; the choice of convention is explained nowhere.

<a id="build-cats"></a>

### How are new categories made from old ones?

1. **What are slices, products and quotients of categories?** 10 atoms.

## Universal constructions

One pattern, met as product, kernel, gluing and limit.

<a id="uniqueness"></a>

### Why does a universal property leave nothing to choose?

Because it says that every competitor has exactly one arrow to the object, or from it. Two objects with the property then have an arrow each way, and there and back must be the identity, since there is only one arrow. A product is the first case. The greatest common divisor, the intersection and the pairs of elements are products, each in its own category. The object is fixed up to one isomorphism, and it always comes with its arrows.

*What belongs here.* A reading belongs if it describes an object by the arrows into it or out of it and draws conclusions from this alone. How all limits are built from a few belongs with matching, and functors that have a best approximation belong with adjoints.

1. **What does a product know of its factors?** **Exists:** `dev.cat.products.comparison.known-by-arrows`. 1 atoms.
   - *Answer:* Taken with its two projections, a product knows exactly how things map into it: by one arrow to each factor. This decides it up to one isomorphism that respects the projections. It decides that pairs of group elements are multiplied entry by entry and which sets of pairs are open. The factors can be recovered from the projections, unless one of them is empty.
   - *Opening:* A number from 0 to 5 is known by its remainders by 2 and by 3. A number from 0 to 11 is not known by its remainders by 2 and by 6, though there are twelve pairs for twelve numbers.
   - *Afterwards the reader can* decide whether an object with two arrows is a product, and say whether existence or uniqueness fails
   - *Afterwards the reader can* find products among numbers, subsets, groups and spaces from the definition
   - *Afterwards the reader can* prove that two products are isomorphic in exactly one way that respects the projections, and say where each half of "exactly one" is used
   - *Afterwards the reader can* state the definition with all arrows reversed and find what it describes
   - *Leads to* [What is an end of a category?](#uniqueness): The second proof, made into a subject of its own.
   - *Leads to* [What is left of distance when only the open sets are kept?](topology.md#opens): Open sets are maps to a space with two points. There too a thing is known by its maps.
   - *For the writer:* What a category and an isomorphism are is recalled in the margin and not defined again (the owner, 24 December 2026). Once the inquiry on what is seen through maps has written readings, name the one that introduces them under `needs`.
2. **What is an end of a category?** 9 atoms.
   - *Answer:* An object with exactly one arrow to every object, or from every object. Two such objects are isomorphic in exactly one way. In sets the ends are the empty set and the sets with one element. For groups they coincide. Rings start with the integers. An order may have no end, or many copies of one.
   - *Opening:* From the ring of integers there is exactly one homomorphism to any ring with identity. So the integers can be found among all rings without mentioning a number.
   - *Afterwards the reader can* find the initial and terminal objects of a given category, or prove that there are none
   - *Afterwards the reader can* prove uniqueness once for all constructions of this kind
   - *Afterwards the reader can* recognise when both ends coincide, and what this gives
   - *Helped by* [What does a product know of its factors?](#uniqueness): The first object found in this way.
3. **How does one calculate with products that nobody has built?** 9 atoms.
   - *Answer:* By comparing composites with the projections. An arrow into a product is the pair of its components, pairs are composed component by component, and two arrows are equal as soon as their components are. So the product of several factors does not depend on their order or on brackets, up to one isomorphism each time, and the product of no factors is a terminal object.
   - *Opening:* $(X \times Y) \times Z$ and $X \times (Y \times Z)$ have not one element in common, if pairs are taken literally. Everyone writes $X \times Y \times Z$. By which right?
   - *Afterwards the reader can* prove an identity between arrows into a product by checking components
   - *Afterwards the reader can* keep $\langle f, g \rangle$ and $f \times g$ apart
   - *Afterwards the reader can* pass from two factors to finitely many, and to none
   - *Needs* [What does a product know of its factors?](#uniqueness): The definition, and the comparison of two products.
   - *Helped by* [What is an end of a category?](#uniqueness): The product of no factors.
4. **What does a product look like in twelve places?** *(tangent)* 9 atoms.
   - *Answer:* In sets with structure it is the set of pairs, with the structure that the projections force. In an order it is the greatest lower bound, among sentences it is "and", and over a fixed object it is the set of matching pairs. Reversed, it is the disjoint union, the least upper bound, "or" and the sum of numbers. In some categories it is missing.
   - *Opening:* "It rains and it is cold" follows from the same sentences as "it rains" and "it is cold" together. This is the definition of a product, word for word.
   - *Afterwards the reader can* compute products and sums in a new category from the definition
   - *Afterwards the reader can* show that a category lacks a product
   - *Needs* [What does a product know of its factors?](#uniqueness): The definition, which is only translated here.
5. **What can a pair encode?** *(tangent)* 8 atoms.
   - *Answer:* Two things in one, so that a function of two arguments becomes a function of one. Any code will do if both entries can be read off it. Single numbers can encode all pairs of numbers, and sets can encode pairs of sets. The code itself has properties that nobody asked for, and no theorem should use them.
   - *Opening:* List all pairs of natural numbers along the diagonals, $(0,0), (0,1), (1,0), (0,2), \dots$ Each pair gets a number, and no number is left over.
   - *Afterwards the reader can* compute the number of a pair and find the pair from its number
   - *Afterwards the reader can* tell which properties belong to the code and which to the pair
   - *Afterwards the reader can* replace a function of two arguments by one of one argument, and back
   - *Needs* [What does a product know of its factors?](#uniqueness): What is asked of a product, so that one sees what a code adds.

<a id="matching"></a>

### From which few constructions do all limits come?

1. **Where do two maps agree?** 8 atoms.
2. **What is a pullback?** 10 atoms.
3. **How are all limits built from two?** 8 atoms.
   - *Needs, traced:* [What is a pullback?](#matching)
4. **Which part of a diagram matters?** *(tangent)* 9 atoms.

<a id="gluing-cats"></a>

### How is something made by setting things equal?

1. **What does it cost to force an agreement?** 8 atoms.
   - *Needs, traced:* [When are two objects the same?](#forgetting) · [Which subgroups are kernels?](groups.md#homs) · [Why do the isomorphism theorems hold everywhere?](algebra.md#varieties)
2. **What is glued along what?** 8 atoms.
   - *Needs, traced:* [How are all colimits built?](#gluing-cats) · [What does it cost to force an agreement?](#gluing-cats)
3. **How are all colimits built?** 9 atoms.
   - *Needs, traced:* [What does turning all the arrows round prove?](#forgetting) · [How are all limits built from two?](#matching)

<a id="factorise"></a>

### When is a map a quotient followed by an inclusion?

1. **What is an image without elements?** 8 atoms.
   - *Needs, traced:* [What can be cancelled?](#arrows-first)
2. **What is needed to do linear algebra without vectors?** 5 atoms.
   - *Missing, statement:* The embedding theorem of Freyd and Mitchell for small abelian categories (quoted, with what it allows). The question "what does chasing a diagram really prove?" ends here.
3. **What can be ignored?** 2 atoms.
   - *Needs, traced:* [What is needed to do linear algebra without vectors?](#factorise)
4. **Are there enough objects that catch every map?** 4 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice) · [What is needed to do linear algebra without vectors?](#factorise) · [Which abelian groups can always be divided?](groups.md#infinite-abelian)

## Adjunction

The one pattern behind free groups, closures and function spaces.

<a id="adjoint-order"></a>

### What does an adjunction look like when there is at most one arrow each way?

1. **What does any relation between two sets give?** 16 atoms.
   - *Needs, traced:* [What does every closed family of sets share?](logic.md#order-laws)
2. **Where has this been met before?** 7 atoms.
   - *Needs, traced:* [What does every closed family of sets share?](logic.md#order-laws)

<a id="free-forget"></a>

### What do free groups, discrete spaces and function sets have in common?

1. **What does it mean to be free on something?** 6 atoms.
   - *Needs, traced:* [Why does knowing all maps out of an object mean knowing the object?](#arrows-first) · [What does a set of elements generate?](groups.md#subgroups)
2. **What does a right adjoint preserve?** 3 atoms.
   - *Needs, traced:* [What does it mean to be free on something?](#free-forget) · [What is an algebra for a monad?](#monads)
3. **When does a functor have an adjoint?** 2 atoms.
   - *Needs, traced:* [What does it mean to be free on something?](#free-forget) · [What does a right adjoint preserve?](#free-forget)

<a id="monads"></a>

### What does a round trip leave behind?

1. **What is an algebra for a monad?** 5 atoms.
   - *Needs, traced:* [What does it mean to be free on something?](#free-forget)
2. **How does one recognise a category of algebras?** 4 atoms.
   - *Needs, traced:* [What replaces sequences when sequences are not enough?](topology.md#opens)
3. **What does an algebra of a monad have to do with descent?** *(tangent)* 3 atoms.
   - *Needs, traced:* [How does one recognise a category of algebras?](#monads)

<a id="yoneda-density"></a>

### How is every set-valued functor glued from representable ones?

1. **What are presheaves for?** 4 atoms.
   - *Needs, traced:* [Why does knowing all maps out of an object mean knowing the object?](#arrows-first) · [What does it mean to be free on something?](#free-forget) · [What does a right adjoint preserve?](#free-forget)
2. **What is the best way to extend a functor beyond where it was defined?** 2 atoms.
   - *Needs, traced:* [What is adjoint to restriction?](groups.md#induction)
   - *Missing, statement:* Kan extensions as adjoints, and induction, coinduction and geometric realisation as three examples. The library has the pointwise formula only, and three trees need the examples.
3. **Which limits commute with which colimits?** 1 atoms.

## Categories as places to do mathematics

What sets supply, and which categories supply it.

<a id="functions-objects"></a>

### When can functions themselves be an object?

1. **What does it take to name a function?** 9 atoms.
   - *Needs, traced:* [What does a product look like in twelve places?](#uniqueness) · [How does one calculate with products that nobody has built?](#uniqueness)
2. **Which laws of exponents survive?** 8 atoms.
   - *Needs, traced:* [What does it take to name a function?](#functions-objects) · [What is an end of a category?](#uniqueness) · [What does a product look like in twelve places?](#uniqueness) · [How does one calculate with products that nobody has built?](#uniqueness)
3. **Which spaces have function spaces?** *(bridge)* 11 atoms.
   - *Needs, traced:* [What topology does a construction deserve?](topology.md#gluing-spaces)
   - Joins: [When do the maps between two spaces form a space?](topology.md#function-spaces)
4. **Why does one diagonal argument prove so much?** *(bridge)* 6 atoms.
   - *Needs, traced:* [What does it take to name a function?](#functions-objects)
   - Joins: [When do two infinite sets have the same size?](logic.md#sizes) · [What one argument do Cantor, Russell, Gödel and Turing share?](logic.md#one-argument) · [How large may a category be?](#size)

<a id="toposes"></a>

### What must a category have to do the work of sets?

1. **What is a part of an object?** 7 atoms.
   - *Needs, traced:* [What can be cancelled?](#arrows-first)
2. **What classifies the parts?** 8 atoms.
   - *Needs, traced:* [What is a pullback?](#matching) · [What is an end of a category?](#uniqueness)
3. **What is a power object?** 9 atoms.
   - *Needs, traced:* [What is a pullback?](#matching) · [How does one calculate with products that nobody has built?](#uniqueness)
4. **What logic lives inside a category?** *(bridge)* 7 atoms.
   - Joins: [In what sense is a proof a program?](logic.md#proofs-programs) · [What does a proof contain besides its theorem?](logic.md#cut)
   - *Missing, definition:* An elementary topos, with sets, $G$-sets, graphs and sheaves on a space as examples. cat.power-objects.give-exponentials names it in passing and no atom shows a second example.
   - *Missing, statement:* The slice of a topos is a topos; the fundamental theorem. First theorem about them.

<a id="numbers-cat"></a>

### Can the numbers be defined by what one can do with them?

1. **What is a natural numbers object?** 8 atoms.
   - *Needs, traced:* [What can be cancelled?](#arrows-first)
2. **When do the numbers collapse?** 7 atoms.

<a id="internal"></a>

### Can a group be made of something other than elements?

1. **What is a group inside a category?** 9 atoms.
   - *Needs, traced:* [What topology does a construction deserve?](topology.md#gluing-spaces)
2. **What do groups inside groups turn out to be?** 4 atoms.
   - *Needs, traced:* [What does a product receive, and what does it send?](groups.md#direct) · [What happens when two compositions share a unit?](topology.md#interchange) · [What is a group inside a category?](#internal)

## More than arrows

Tensor products, weights and shapes.

<a id="monoidal"></a>

### Why may brackets be ignored?

1. **What does coherence say?** 4 atoms.
   - *Needs, traced:* [When are two categories the same?](#forgetting) · [What do groups inside groups turn out to be?](#internal)
2. **What does it mean for an object to have a dual?** 3 atoms.
   - *Needs, traced:* [What is a braiding?](algebra.md#yang-baxter)
3. **What if the arrows form a number?** *(tangent)* 2 atoms.

<a id="simplicial-cats"></a>

### How does a category become a space?

1. **What is a simplicial set?** 3 atoms.
2. **What are groups and modules among simplicial sets?** 2 atoms.
3. **When do two worlds have the same homotopy theory?** 0 atoms.
   - *Missing, definition:* A model category, and the homotopy category of simplicial sets. The atlas's "what survives when some arrows are declared invertible?".
   - *Missing, statement:* Quillen's equivalence between spaces and simplicial sets (statement and the two adjoint functors with their unit). cat-simplicial/5 has the adjunction.
4. **What lies between two functors?** 0 atoms.
   - *Missing, definition:* A two-category, with categories, functors and natural transformations as the example, and the interchange law. Several atoms use the law; none states the structure.
