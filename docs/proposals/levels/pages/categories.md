<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Category theory

A turntable. It has few theorems of its own at the start; other trees are placed on it and turned.

## Arrows

Thinking with arrows only.

<a id="arrows-first"></a>

### Is an object anything more than the arrows into it?

After: [What does a homomorphism forget, and what does it keep?](groups.md#homs)

Together with: [What does a category forget about its objects?](#forgetting) · [Why does a universal property leave nothing to choose?](#uniqueness)

1. **What are arrows allowed to be?** 12 atoms.
2. **What can be cancelled?** 9 atoms.
3. **Do points see everything?** 7 atoms.
4. **Why does knowing all maps out of an object mean knowing the object?** 7 atoms.

<a id="forgetting"></a>

### What does a category forget about its objects?

After: [Is an object anything more than the arrows into it?](#arrows-first) · [What can be said when things are only compared?](logic.md#order-laws)

1. **When are two objects the same?** 9 atoms.
2. **When are two categories the same?** 5 atoms.
3. **Is a group a category?** 7 atoms.
4. **What does turning all the arrows round prove?** *(tangent)* 7 atoms.

<a id="size"></a>

### How large may a category be?

After: [Why does a universal property leave nothing to choose?](#uniqueness)

1. **Which collections are too large to be sets?** 5 atoms.
   - *Missing, definition:* A Grothendieck universe, and what each convention on size allows. cat.size proves the obstructions; the choice of convention is explained nowhere.

<a id="build-cats"></a>

### How are new categories made from old ones?

After: [What does a category forget about its objects?](#forgetting)

1. **What are slices, products and quotients of categories?** 10 atoms.

## Universal constructions

One pattern, met as product, kernel, gluing and limit.

<a id="uniqueness"></a>

### Why does a universal property leave nothing to choose?

After: [Is an object anything more than the arrows into it?](#arrows-first) · [What does a category forget about its objects?](#forgetting) · [What does a homomorphism forget, and what does it keep?](groups.md#homs)

1. **What is an end of a category?** 9 atoms.
2. **Why are products unique, and in what sense?** 10 atoms.
3. **What does a product look like in twelve places?** 9 atoms.
4. **What can a pair encode?** *(tangent)* 8 atoms.

<a id="matching"></a>

### From which few constructions do all limits come?

After: [Why does a universal property leave nothing to choose?](#uniqueness) · [Is an object anything more than the arrows into it?](#arrows-first) · [What does a homomorphism forget, and what does it keep?](groups.md#homs)

1. **Where do two maps agree?** 8 atoms.
2. **What is a pullback?** 10 atoms.
3. **How are all limits built from two?** 8 atoms.
4. **Which part of a diagram matters?** *(tangent)* 9 atoms.

<a id="gluing-cats"></a>

### How is something made by setting things equal?

After: [From which few constructions do all limits come?](#matching) · [What does a category forget about its objects?](#forgetting) · [When can the fibres themselves be multiplied, so that they form a group?](groups.md#quotient-group) · [Is an object anything more than the arrows into it?](#arrows-first) · [What does a homomorphism forget, and what does it keep?](groups.md#homs) · [What is a glued space, and what are the continuous maps out of it?](topology.md#gluing-spaces)

1. **What does it cost to force an agreement?** 8 atoms.
2. **What is glued along what?** 8 atoms.
3. **How are all colimits built?** 9 atoms.

<a id="factorise"></a>

### When is a map a quotient followed by an inclusion?

After: [From which few constructions do all limits come?](#matching) · [Is an object anything more than the arrows into it?](#arrows-first) · [How is something made by setting things equal?](#gluing-cats) · [What does a category forget about its objects?](#forgetting)

1. **What is an image without elements?** 8 atoms.
2. **What is needed to do linear algebra without vectors?** 5 atoms.
3. **What can be ignored?** 2 atoms.
4. **Are there enough objects that catch every map?** 4 atoms.
   - *Missing, statement:* The embedding theorem of Freyd and Mitchell for small abelian categories (quoted, with what it allows). The question "what does chasing a diagram really prove?" ends here.

## Adjunction

The one pattern behind free groups, closures and function spaces.

<a id="adjoint-order"></a>

### What does an adjunction look like when there is at most one arrow each way?

After: [What can be said when things are only compared?](logic.md#order-laws)

1. **What does any relation between two sets give?** 16 atoms.
2. **Where has this been met before?** 7 atoms.

<a id="free-forget"></a>

### What do free groups, discrete spaces and function sets have in common?

After: [Is an object anything more than the arrows into it?](#arrows-first)

1. **What does it mean to be free on something?** 6 atoms.
2. **What does a right adjoint preserve?** 3 atoms.
3. **When does a functor have an adjoint?** 2 atoms.

<a id="monads"></a>

### What does a round trip leave behind?

After: [What do free groups, discrete spaces and function sets have in common?](#free-forget)

1. **What is an algebra for a monad?** 5 atoms.
2. **How does one recognise a category of algebras?** 4 atoms.
3. **What does an algebra of a monad have to do with descent?** *(tangent)* 3 atoms.

<a id="yoneda-density"></a>

### How is every set-valued functor glued from representable ones?

After: [What do free groups, discrete spaces and function sets have in common?](#free-forget)

1. **What are presheaves for?** 4 atoms.
2. **What is the best way to extend a functor beyond where it was defined?** 2 atoms.
3. **Which limits commute with which colimits?** 1 atoms.
   - *Missing, statement:* Kan extensions as adjoints, and induction, coinduction and geometric realisation as three examples. The library has the pointwise formula only, and three trees need the examples.

## Categories as places to do mathematics

What sets supply, and which categories supply it.

<a id="functions-objects"></a>

### When can functions themselves be an object?

After: [Why does a universal property leave nothing to choose?](#uniqueness) · [What does a category forget about its objects?](#forgetting) · [What is left of distance when only the open sets are kept?](topology.md#opens) · [Is an object anything more than the arrows into it?](#arrows-first)

1. **What does it take to name a function?** 9 atoms.
2. **Which laws of exponents survive?** 8 atoms.
3. **Which spaces have function spaces?** *(bridge)* 11 atoms.
   - Joins: [When do the maps between two spaces form a space?](topology.md#function-spaces)
4. **Why does one diagonal argument prove so much?** *(bridge)* 6 atoms.
   - Joins: [When do two infinite sets have the same size?](logic.md#sizes) · [What one argument do Cantor, Russell, Gödel and Turing share?](logic.md#one-argument) · [How large may a category be?](#size)

<a id="toposes"></a>

### What must a category have to do the work of sets?

After: [From which few constructions do all limits come?](#matching) · [Is an object anything more than the arrows into it?](#arrows-first) · [Why does a universal property leave nothing to choose?](#uniqueness) · [When is a map a quotient followed by an inclusion?](#factorise) · [What does a category forget about its objects?](#forgetting) · [When can functions themselves be an object?](#functions-objects)

1. **What is a part of an object?** 7 atoms.
2. **What classifies the parts?** 8 atoms.
3. **What is a power object?** 9 atoms.
4. **What logic lives inside a category?** *(bridge)* 7 atoms.
   - Joins: [In what sense is a proof a program?](logic.md#proofs-programs) · [What does a proof contain besides its theorem?](logic.md#cut)
   - *Missing, definition:* An elementary topos, with sets, $G$-sets, graphs and sheaves on a space as examples. cat.power-objects.give-exponentials names it in passing and no atom shows a second example.
   - *Missing, statement:* The slice of a topos is a topos; the fundamental theorem. First theorem about them.

<a id="numbers-cat"></a>

### Can the numbers be defined by what one can do with them?

After: [Why does a universal property leave nothing to choose?](#uniqueness) · [Is an object anything more than the arrows into it?](#arrows-first) · [From which few constructions do all limits come?](#matching) · [How is something made by setting things equal?](#gluing-cats) · [What must a category have to do the work of sets?](#toposes) · [When can functions themselves be an object?](#functions-objects)

1. **What is a natural numbers object?** 8 atoms.
2. **When do the numbers collapse?** 7 atoms.

<a id="internal"></a>

### Can a group be made of something other than elements?

After: [What is a glued space, and what are the continuous maps out of it?](topology.md#gluing-spaces) · [Why do higher loops commute?](topology.md#interchange)

1. **What is a group inside a category?** 9 atoms.
2. **What do groups inside groups turn out to be?** 4 atoms.

## More than arrows

Tensor products, weights and shapes.

<a id="monoidal"></a>

### Why may brackets be ignored?

After: [Is an object anything more than the arrows into it?](#arrows-first)

1. **What does coherence say?** 4 atoms.
2. **What does it mean for an object to have a dual?** 3 atoms.
3. **What if the arrows form a number?** *(tangent)* 2 atoms.

<a id="simplicial-cats"></a>

### How does a category become a space?

After: [What does a category forget about its objects?](#forgetting) · [What do free groups, discrete spaces and function sets have in common?](#free-forget)

1. **What is a simplicial set?** 3 atoms.
2. **What are groups and modules among simplicial sets?** 2 atoms.
   - *Missing, definition:* A model category, and the homotopy category of simplicial sets. The atlas's "what survives when some arrows are declared invertible?".
   - *Missing, statement:* Quillen's equivalence between spaces and simplicial sets (statement and the two adjoint functors with their unit). cat-simplicial/5 has the adjunction.
   - *Missing, definition:* A two-category, with categories, functors and natural transformations as the example, and the interchange law. Several atoms use the law; none states the structure.
