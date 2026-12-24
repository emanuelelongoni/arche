<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Logic and sets

A grove beside a ladder: what can be said, what can be proved, what can be computed, and how large things are.

## Languages and structures

What a sentence can and cannot see.

<a id="truth"></a>

### Why does everything that is true in every structure have a proof?

Together with: [When does a theory have just one model of a given size?](#categorical)

1. **What are the rules of proof?** 2 atoms.
2. **Why does a consistent theory have a model?** 3 atoms.

<a id="compactness"></a>

### What does the finiteness of proofs force on infinite structures?

After: [When does a system of polynomial equations have a solution?](rings.md#nullstellensatz) · [What is left of distance when only the open sets are kept?](topology.md#opens) · [Why does everything that is true in every structure have a proof?](#truth)

1. **What is compactness, and what does it build?** 4 atoms.
2. **How does an ultraproduct prove it again?** 3 atoms.
3. **How large can models be?** 1 atoms.
4. **Why do injective polynomial maps hit everything?** *(bridge)* 3 atoms.
   - Joins: [How many free parameters does a field have?](fields.md#transcendence)
5. **Is the compactness of logic the compactness of spaces?** *(bridge)* 8 atoms.
   - Joins: [What does compactness let one do?](topology.md#compact) · [What is left of distance when only the open sets are kept?](topology.md#opens) · [How much disorder is possible?](combinatorics.md#ramsey) · [When can everyone be matched?](combinatorics.md#matching-c) · [What does an infinite extension know that its finite parts do not?](fields.md#infinite-galois)

<a id="categorical"></a>

### When does a theory have just one model of a given size?

After: [What does the finiteness of proofs force on infinite structures?](#compactness) · [How is a familiar space recognised among strangers?](topology.md#recognise)

1. **How does one go back and forth?** 5 atoms.
2. **What is a type?** 4 atoms.
3. **Which theories have one countable model?** 2 atoms.
4. **What cannot be told apart?** *(tangent)* 1 atoms.
   - *Missing, statement:* Morley's theorem on categoricity in one uncountable cardinal (statement, and the proof for strongly minimal theories). The question continues past the countable case and the library stops.

<a id="definable"></a>

### What can be defined once the language is fixed?

After: [What does the finiteness of proofs force on infinite structures?](#compactness) · [When can a field be ordered?](fields.md#ordered)

1. **Which properties of finite graphs have a probability of zero or one?** 2 atoms.
2. **What can a theory define without saying so?** 2 atoms.
3. **What can be defined with addition, multiplication and order?** 4 atoms.

<a id="real-algebra"></a>

### When does an order rule out wild sets?

1. **Which statements about real numbers can be decided?** 3 atoms.
2. **What certifies that inequalities have no solution?** 3 atoms.
   - *Missing, statement:* Cell decomposition for semialgebraic sets, and finiteness of the number of components. The inquiry "wild sets" needs the tame picture in more than one dimension.

<a id="modal"></a>

### What does a box know about other worlds?

After: [What does a proof contain besides its theorem?](#cut)

1. **What is true in all frames?** 4 atoms.
2. **What does the box say of provability?** 3 atoms.
3. **What does the box say of space?** *(bridge)* 3 atoms.

<a id="nonstandard"></a>

### What would infinitesimals be?

After: [What can be measured, and what cannot?](analysis.md#measure)

1. **How does one calculate with them?** 3 atoms.
2. **How does counting give measure?** 2 atoms.

## What a proof contains

Proofs as objects.

<a id="cut"></a>

### What does a proof contain besides its theorem?

After: [What does the finiteness of proofs force on infinite structures?](#compactness) · [In what sense is a proof a program?](#proofs-programs)

1. **Can every detour be removed?** 3 atoms.
2. **What does an intuitionistic proof give?** 4 atoms.

<a id="proofs-programs"></a>

### In what sense is a proof a program?

After: [What one argument do Cantor, Russell, Gödel and Turing share?](#one-argument)

1. **What does a term compute?** 4 atoms.
2. **When must a computation end?** 4 atoms.
   - *Missing, statement:* Dependent types: the rules for $\Pi$, $\Sigma$ and identity types, with $\mathbb{N}$ as an inductive type. The question "when are two things equal?" and "what must one trust when a machine accepts a proof?" need them; every certificate of the library rests on them.
   - *Missing, explanation:* What the Lean kernel checks, and what a certificate of an atom does and does not establish. Joins the subject to the way this library is verified.

<a id="strength"></a>

### How is the strength of a theory measured?

After: [How does one count beyond the finite?](#ordinals)

1. **Which processes end for a reason that arithmetic cannot give?** 5 atoms.
2. **Which orders have no infinite bad sequence?** 5 atoms.
   - *Missing, statement:* Gentzen's proof of the consistency of arithmetic by induction up to $\varepsilon_0$. The library measures functions by ordinals; the theory itself is not measured.
   - *Missing, proof:* Goodstein's theorem is not provable in Peano arithmetic (from the growth of its function). logic.termination.unprovable quotes it. Both halves of the comparison are held and the conclusion is not.

## What can be computed at all

Programs, and the sets out of their reach.

<a id="one-argument"></a>

### What one argument do Cantor, Russell, Gödel and Turing share?

1. **What does a program not know about programs?** 5 atoms.
2. **Can a program use its own number?** 4 atoms.
3. **What can a theory of arithmetic not prove about itself?** 4 atoms.
   - *Missing, statement:* Gödel's second incompleteness theorem, with the derivability conditions. Löb's theorem is held in modal form; the arithmetic is missing.

<a id="degrees"></a>

### When is one unsolvable problem harder than another?

After: [What one argument do Cantor, Russell, Gödel and Turing share?](#one-argument)

1. **What does an oracle add?** 4 atoms.
2. **Are there problems that do not help each other?** 3 atoms.
3. **What makes a single sequence random?** 2 atoms.

<a id="undecidable-math"></a>

### Which ordinary mathematical questions admit no procedure?

- *Missing, statement:* Diophantine sets are exactly the listable sets (Davis, Putnam, Robinson, Matiyasevich). The library has all solutions of Pell's equation, which is the main tool; the theorem is absent.
- *Missing, statement:* Post's correspondence problem is undecidable, with two reductions from it (matrices, grammars). The common source of undecidability in other trees.
- No reading can be written yet.

## Infinite sets

How large, in what order, and at what price.

<a id="sizes"></a>

### When do two infinite sets have the same size?

Together with: [What does it cost to choose?](#choice) · [When can functions themselves be an object?](categories.md#functions-objects)

1. **What fits into a list?** 7 atoms.
2. **How are two injections turned into a bijection?** 3 atoms.
3. **What is always larger?** 3 atoms.

<a id="choice"></a>

### What does it cost to choose?

After: [When do two infinite sets have the same size?](#sizes)

1. **In how many forms does choice appear?** 8 atoms.
2. **What does choice make that nobody can show?** 6 atoms.
3. **Which theorems of other fields are choice in disguise?** *(bridge)* 4 atoms.
   - Joins: [What does compactness let one do?](topology.md#compact) · [What shape do the prime ideals of a ring make?](rings.md#spectrum) · [What does a choice of basis let one say, and what does it hide?](linear.md#basis)

<a id="order-laws"></a>

### What can be said when things are only compared?

Together with: [When is a lattice a lattice of sets?](algebra.md#lattices)

1. **What does every closed family of sets share?** 9 atoms.
2. **What are the parts and quotients of an order?** 8 atoms.

<a id="ordinals"></a>

### How does one count beyond the finite?

After: [When do two infinite sets have the same size?](#sizes) · [Why does one complex derivative on an open set give all the others?](analysis.md#holomorphic)

1. **What is an ordinal?** 5 atoms.
2. **What does an uncountable order allow?** 6 atoms.
3. **What do the axioms make of the continuum in the plane?** *(tangent)* 2 atoms.

<a id="real-sets"></a>

### Which sets of real numbers behave well, and why?

After: [When do two infinite sets have the same size?](#sizes)

1. **How are Borel sets made?** 4 atoms.
2. **Do they have the size one hopes for?** 4 atoms.
3. **What do infinite games decide?** 3 atoms.

<a id="forcing"></a>

### How can a new set be added to a universe?

After: [What can be measured, and what cannot?](analysis.md#measure) · [What does it cost to choose?](#choice)

1. **What do dense sets ask of a filter?** 4 atoms.
2. **What does Martin's axiom decide?** 4 atoms.
3. **How does a condition decide a formula?** 2 atoms.
   - *Missing, statement:* The forcing theorem over a countable transitive model, and the consistency of the failure of the continuum hypothesis. The library has forcing without models; the result everyone comes for is absent.
   - *Missing, statement:* Gödel's constructible universe satisfies choice and the continuum hypothesis. The atlas's "smallest universe".
