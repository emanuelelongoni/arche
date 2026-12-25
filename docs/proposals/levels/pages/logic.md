<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Logic and sets

A grove beside a ladder: what can be said, what can be proved, what can be computed, and how large things are.

## Languages and structures

What a sentence can and cannot see.

<a id="truth"></a>

### Why does everything that is true in every structure have a proof?

1. **What are the rules of proof?** 2 atoms.
2. **Why does a consistent theory have a model?** 3 atoms.
   - *Needs, traced:* [How does one go back and forth?](#categorical) · [In how many forms does choice appear?](#choice) · [How large can models be?](#compactness) · [What are the rules of proof?](#truth)

<a id="compactness"></a>

### What does the finiteness of proofs force on infinite structures?

1. **What is compactness, and what does it build?** 4 atoms.
   - *Needs, traced:* [Is there a normal form over every field?](linear.md#canonical) · [Is the compactness of logic the compactness of spaces?](#compactness) · [How does an ultraproduct prove it again?](#compactness)
2. **How does an ultraproduct prove it again?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice) · [Is the compactness of logic the compactness of spaces?](#compactness)
3. **How large can models be?** 1 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness) · [How are two injections turned into a bijection?](#sizes)
4. **Why do injective polynomial maps hit everything?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin) · [In how many forms does choice appear?](#choice) · [What is compactness, and what does it build?](#compactness) · [How are two injections turned into a bijection?](#sizes) · [Why does a consistent theory have a model?](#truth)
   - Joins: [How many free parameters does a field have?](fields.md#transcendence)
5. **Is the compactness of logic the compactness of spaces?** *(bridge)* 8 atoms.
   - Joins: [What does compactness let one do?](topology.md#compact) · [What is left of distance when only the open sets are kept?](topology.md#opens) · [How much disorder is possible?](combinatorics.md#ramsey) · [When can everyone be matched?](combinatorics.md#matching-c) · [What does an infinite extension know that its finite parts do not?](fields.md#infinite-galois)

<a id="categorical"></a>

### When does a theory have just one model of a given size?

1. **How does one go back and forth?** 5 atoms.
2. **What is a type?** 4 atoms.
   - *Needs, traced:* [How large can models be?](#compactness) · [What is compactness, and what does it build?](#compactness) · [Which lattices come from Boolean spaces?](algebra.md#lattices)
3. **Which theories have one countable model?** 2 atoms.
   - *Needs, traced:* [What is a type?](#categorical) · [How large can models be?](#compactness)
4. **What cannot be told apart?** *(tangent)* 1 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness) · [What happens in infinite sets?](combinatorics.md#ramsey)
5. **When does one uncountable size decide all the others?** 2 atoms.
   - *Needs, traced:* [How large can models be?](#compactness) · [What fits into a list?](#sizes)

<a id="definable"></a>

### What can be defined once the language is fixed?

1. **Which properties of finite graphs have a probability of zero or one?** 2 atoms.
   - *Needs, traced:* [How does one go back and forth?](#categorical) · [What is compactness, and what does it build?](#compactness) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [Why does a consistent theory have a model?](#truth)
2. **What can a theory define without saying so?** 2 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness) · [Can every detour be removed?](#cut)
3. **What can be defined with addition, multiplication and order?** 4 atoms.
   - *Needs, traced:* [What prevents an order?](fields.md#ordered) · [Which statements about real numbers can be decided?](#real-algebra)

<a id="real-algebra"></a>

### When does an order rule out wild sets?

1. **Which statements about real numbers can be decided?** 3 atoms.
   - *Needs, traced:* [What prevents an order?](fields.md#ordered)
2. **What certifies that inequalities have no solution?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice) · [What certifies that there is none?](linear.md#inequalities) · [What prevents an order?](fields.md#ordered) · [What is special about the real numbers among all fields?](fields.md#ordered) · [Which statements about real numbers can be decided?](#real-algebra)
3. **What can finitely many inequalities draw?** 1 atoms.
   - *Needs, traced:* [What prevents an order?](fields.md#ordered) · [Which statements about real numbers can be decided?](#real-algebra)

<a id="modal"></a>

### What does a box know about other worlds?

1. **What is true in all frames?** 4 atoms.
2. **What does the box say of provability?** 3 atoms.
   - *Needs, traced:* [What is true in all frames?](#modal)
3. **What does the box say of space?** *(bridge)* 3 atoms.
   - *Needs, traced:* [What does an intuitionistic proof give?](#cut) · [What is true in all frames?](#modal)

<a id="nonstandard"></a>

### What would infinitesimals be?

1. **How does one calculate with them?** 3 atoms.
   - *Needs, traced:* [How does an ultraproduct prove it again?](#compactness)
2. **How does counting give measure?** 2 atoms.
   - *Needs, traced:* [What is length for a complicated set?](analysis.md#measure) · [How does one calculate with them?](#nonstandard)

## What a proof contains

Proofs as objects.

<a id="cut"></a>

### What does a proof contain besides its theorem?

1. **Can every detour be removed?** 3 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness)
2. **What does an intuitionistic proof give?** 4 atoms.

<a id="proofs-programs"></a>

### In what sense is a proof a program?

1. **What does a term compute?** 4 atoms.
2. **When must a computation end?** 4 atoms.
   - *Needs, traced:* [Can a program use its own number?](#one-argument) · [What does a term compute?](#proofs-programs)
3. **What does a proof checker check?** 3 atoms.

<a id="strength"></a>

### How is the strength of a theory measured?

1. **Which processes end for a reason that arithmetic cannot give?** 9 atoms.
2. **Which orders have no infinite bad sequence?** 5 atoms.

## What can be computed at all

Programs, and the sets out of their reach.

<a id="one-argument"></a>

### What one argument do Cantor, Russell, Gödel and Turing share?

1. **What does a program not know about programs?** 5 atoms.
2. **Can a program use its own number?** 4 atoms.
   - *Needs, traced:* [What does a program not know about programs?](#one-argument)
3. **What can a theory of arithmetic not prove about itself?** 6 atoms.
   - *Needs, traced:* [What does a program not know about programs?](#one-argument)

<a id="degrees"></a>

### When is one unsolvable problem harder than another?

1. **What does an oracle add?** 4 atoms.
2. **Are there problems that do not help each other?** 3 atoms.
   - *Needs, traced:* [What does an oracle add?](#degrees) · [What does a program not know about programs?](#one-argument) · [What happens in infinite sets?](combinatorics.md#ramsey)
3. **What makes a single sequence random?** 2 atoms.
   - *Needs, traced:* [Are there problems that do not help each other?](#degrees) · [What does a program not know about programs?](#one-argument)

<a id="undecidable-math"></a>

### Which ordinary mathematical questions admit no procedure?

1. **Which sets of numbers can one equation describe?** 3 atoms.
   - *Needs, traced:* [When does it repeat?](numbers.md#continued) · [What do rings of beads know about prime numbers?](groups.md#fixed-points) · [What can a theory of arithmetic not prove about itself?](#one-argument) · [What does a program not know about programs?](#one-argument)
2. **What can a finite list of words hide?** 4 atoms.
   - *Needs, traced:* [What can a theory of arithmetic not prove about itself?](#one-argument) · [Which sets of numbers can one equation describe?](#undecidable-math)

## Infinite sets

How large, in what order, and at what price.

<a id="sizes"></a>

### When do two infinite sets have the same size?

1. **What fits into a list?** 7 atoms.
2. **How are two injections turned into a bijection?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice) · [What is missing between the fractions?](analysis.md#line-gaps) · [What fits into a list?](#sizes)
3. **What is always larger?** 3 atoms.
   - *Needs, traced:* [Do points see everything?](categories.md#arrows-first) · [What does it take to name a function?](categories.md#functions-objects) · [How are two injections turned into a bijection?](#sizes)

<a id="choice"></a>

### What does it cost to choose?

1. **In how many forms does choice appear?** 8 atoms.
2. **What does choice make that nobody can show?** 6 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice)
3. **Which theorems of other fields are choice in disguise?** *(bridge)* 4 atoms.
   - *Needs, traced:* [Why is there always a basis?](linear.md#basis) · [How do local facts become finite ones?](topology.md#compact) · [Can a space be found again in its ring of functions?](rings.md#ideal-points)
   - Joins: [What does compactness let one do?](topology.md#compact) · [What shape do the prime ideals of a ring make?](rings.md#spectrum) · [What does a choice of basis let one say, and what does it hide?](linear.md#basis)

<a id="order-laws"></a>

### What can be said when things are only compared?

1. **What does every closed family of sets share?** 9 atoms.
2. **What are the parts and quotients of an order?** 8 atoms.

<a id="ordinals"></a>

### How does one count beyond the finite?

1. **What is an ordinal?** 5 atoms.
2. **What does an uncountable order allow?** 6 atoms.
   - *Needs, traced:* [What is an ordinal?](#ordinals)
3. **What do the axioms make of the continuum in the plane?** *(tangent)* 2 atoms.
   - *Needs, traced:* [How rigid is such a function?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What is an ordinal?](#ordinals)

<a id="real-sets"></a>

### Which sets of real numbers behave well, and why?

1. **How are Borel sets made?** 4 atoms.
   - *Needs, traced:* [What is an ordinal?](#ordinals)
2. **Do they have the size one hopes for?** 4 atoms.
   - *Needs, traced:* [How are two injections turned into a bijection?](#sizes)
3. **What do infinite games decide?** 3 atoms.

<a id="forcing"></a>

### How can a new set be added to a universe?

1. **What do dense sets ask of a filter?** 4 atoms.
   - *Needs, traced:* [What does choice make that nobody can show?](#choice)
2. **What does Martin's axiom decide?** 4 atoms.
   - *Needs, traced:* [What does choice make that nobody can show?](#choice) · [How does a condition decide a formula?](#forcing) · [What do dense sets ask of a filter?](#forcing) · [What is length for a complicated set?](analysis.md#measure)
3. **How does a condition decide a formula?** 6 atoms.
   - *Needs, traced:* [What do dense sets ask of a filter?](#forcing)
4. **Which universe holds nothing that it need not hold?** 2 atoms.
   - *Needs, traced:* [How large can models be?](#compactness) · [How are two injections turned into a bijection?](#sizes)
