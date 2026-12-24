<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Computation

What a finite procedure can do, and at what cost.

## Machines

From finite memory to all programs.

<a id="finite-memory"></a>

### What can be recognised with a finite memory?

1. **Why is guessing not necessary?** 4 atoms.
2. **When is an automaton the smallest?** 3 atoms.
3. **What is out of reach?** 4 atoms.

<a id="no-procedure"></a>

### Is there a question that no procedure can answer?

1. **What is a universal machine?** 4 atoms.
2. **How does one unsolvable question make others?** 3 atoms.

## What it costs

Good methods and the proofs that there are no better ones.

<a id="algorithms"></a>

### Why is an algorithm right, and how fast is it?

1. **How does one sort?** 4 atoms.
2. **What is the shortest way?** 4 atoms.
3. **How are numbers multiplied quickly?** 5 atoms.
4. **How fast can matrices be multiplied?** *(tangent)* 1 atoms.

<a id="hard"></a>

### What separates easy problems from hard ones?

1. **What does it mean to reduce one problem to another?** 5 atoms.
2. **What do more time and space buy?** 3 atoms.
3. **Why is the question P = NP difficult?** 1 atoms.
4. **What does a program prove?** *(tangent)* 2 atoms.

<a id="lower"></a>

### How can one prove that a thing is hard to compute?

1. **What does a conversation cost?** 6 atoms.
2. **Why can few layers not count?** 4 atoms.
3. **What do almost all functions need?** 2 atoms.

<a id="coins-help"></a>

### Does tossing coins help a machine?

After: [Which inequalities are worth knowing by heart?](analysis.md#inequalities-ana) · [What do remainders know about an equation?](numbers.md#remainders) · [When does an infinite sum have a value, and may its terms be moved?](analysis.md#series)

1. **How can one test with chance?** 4 atoms.
2. **What does a function with yes and no look like as waves?** 4 atoms.
3. **Which coordinates matter?** 4 atoms.
   - *Missing, statement:* The class BPP has polynomial circuits (Adleman) and lies in the second level of the polynomial hierarchy (Sipser, Gács, Lautemann). The question of the title.

<a id="nearly-best"></a>

### How near can one come to a best answer that is too hard to find?

1. **When does a simple rule come close?** 4 atoms.
   - *Missing, statement:* A two-approximation for vertex cover, a logarithmic one for set cover, and the $0.878$ approximation of Goemans and Williamson for the largest cut. The inquiry has no approximation algorithm at all.
   - *Missing, statement:* If the travelling salesman problem without the triangle inequality has a polynomial-time approximation within a constant factor then P = NP. The other half.

## Secrets and certainty

Number theory at work.

<a id="share-secret"></a>

### How can two strangers share a secret?

After: [How does one tell whether a polynomial factors?](rings.md#polynomials) · [Does tossing coins help a machine?](#coins-help) · [What are the subgroups of a group with one generator?](groups.md#cyclic) · [What does the order of one element know?](groups.md#order-of-element) · [Why do two primes know about each other?](numbers.md#reciprocity) · [What do remainders know about an equation?](numbers.md#remainders)

1. **Why does decryption give the message back?** 3 atoms.
2. **How is a large prime found and certified?** 6 atoms.
3. **How hard is it to undo a power?** 5 atoms.
   - *Missing, statement:* The group of an elliptic curve in key exchange, and why the generic square-root methods are the best generic ones (Shoup). The library has the methods and the curve; the bound that gives trust is missing.

<a id="convince"></a>

### How can one be convinced without being shown why?

1. **What does an interactive proof add?** 1 atoms.
   - *Missing, definition:* An interactive proof and a zero-knowledge proof, with the protocols for graph non-isomorphism and three-colouring. No atom on the inquiry.
   - *Missing, statement:* The sum-check protocol. The one algebraic idea behind the strong theorems.

<a id="quantum-comp"></a>

### What can a quantum computer do sooner?

1. **What does one question instead of many mean?** 2 atoms.
   - *Missing, statement:* Shor's algorithm: period finding by the Fourier transform on $\mathbb{Z}/N$ and the reduction from factoring. The finite Fourier transform and continued fractions are held; the algorithm everyone asks for is absent.
