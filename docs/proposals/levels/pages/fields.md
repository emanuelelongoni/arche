<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Fields

A tree from ruler and compass to groups of infinite extensions, with division algebras as its last branch.

## Adjoining numbers

Degrees, roots and what a drawing can reach.

<a id="adjoin"></a>

### What does it cost to give a polynomial a root?

After: [How does one tell whether a polynomial factors?](rings.md#polynomials) · [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](rings.md#kill) · [What does it take for factorisation to be unique, and what can be done when it is not?](rings.md#unique-factorisation) · [What does a choice of basis let one say, and what does it hide?](linear.md#basis)

1. **How do degrees multiply?** 7 atoms.
2. **What does one algebraic number generate?** 5 atoms.
3. **When are two ways of adding the roots the same?** 10 atoms.
4. **Is there a field where nothing is missing?** 5 atoms.

<a id="constructible"></a>

### What can be drawn with a ruler and a compass?

After: [What does it cost to give a polynomial a root?](#adjoin)

1. **What does each stroke of the pencil solve?** 9 atoms.
2. **Which lengths are out of reach?** 7 atoms.
3. **Which polygons can be drawn?** 3 atoms.
4. **What can one tool do alone?** *(tangent)* 5 atoms.

<a id="separable"></a>

### How can an irreducible polynomial have a repeated root?

After: [How does one tell whether a polynomial factors?](rings.md#polynomials) · [What may go wrong when one adds and multiplies?](rings.md#first-rings)

1. **What does the derivative detect?** 7 atoms.
2. **When is one element enough to generate an extension?** 2 atoms.
3. **What replaces symmetry when there are no automorphisms?** *(tangent)* 4 atoms.
   - *Missing, statement:* Jacobson's correspondence for purely inseparable extensions of exponent one, between subfields and restricted Lie subalgebras of derivations. The tangent's question. The library has derivations of fields and no correspondence.

## Fields and groups

Reversal: small group, large field.

<a id="galois"></a>

### How do the fields in between match the subgroups?

After: [What does it cost to give a polynomial a root?](#adjoin)

1. **What does a group of automorphisms fix?** 7 atoms.
2. **Why is nothing lost in either direction?** 7 atoms.
3. **What do all eighth roots of unity look like at once?** 6 atoms.
4. **What is common to all such reversals?** *(bridge)* 10 atoms.
   - Joins: [What does an adjunction look like when there is at most one arrow each way?](categories.md#adjoint-order) · [What do its maps to the circle know about an abelian group?](groups.md#duality-ab)
   - *Missing, proof:* The Galois correspondence from the equivalence between $k$-algebras split by $E$ and finite sets on which the group acts (Grothendieck's form). The atlas asks what a field looks like as a set on which a group acts. A second, conceptual proof.

<a id="group-of-equation"></a>

### What does the group of an equation do to its roots?

After: [What does it cost to give a polynomial a root?](#adjoin) · [How do the fields in between match the subgroups?](#galois) · [How can an irreducible polynomial have a repeated root?](#separable) · [What does the shape of a permutation decide?](groups.md#cycles) · [What does a homomorphism forget, and what does it keep?](groups.md#homs) · [Why is something counted the same number of times over every point?](groups.md#fibres)

1. **What does the cubic show?** 9 atoms.
2. **How can the group be found without finding the roots?** 3 atoms.
3. **Which expressions survive when the roots are permuted?** 3 atoms.

<a id="radicals"></a>

### Which equations can be solved by radicals?

After: [How do the fields in between match the subgroups?](#galois) · [What controls a soluble group from within?](groups.md#solvable) · [What does a homomorphism forget, and what does it keep?](groups.md#homs) · [What does the group of an equation do to its roots?](#group-of-equation)

1. **What does a radical step look like in the group?** 5 atoms.
2. **Why does the fifth degree fail?** 3 atoms.
3. **Why must cubic equations with real roots pass through complex numbers?** *(tangent)* 4 atoms.
4. **Which equations of prime degree can be solved?** *(tangent)* 2 atoms.
   - *Missing, refuted-claim:* There is a formula for the roots of a quintic using radicals and also continuous single-valued functions. Arnold's topological argument gives a second proof of Abel's theorem through loops of coefficients. New and independent of fields.
   - *Missing, proof:* Abel–Ruffini by the monodromy of the coefficients (Arnold). See the line before; joins fields to coverings.

<a id="kummer"></a>

### What does a field that contains the roots of unity know about its $n$th roots?

After: [What does an infinite extension know that its finite parts do not?](#infinite-galois) · [How do the fields in between match the subgroups?](#galois) · [How does one tell whether a polynomial factors?](rings.md#polynomials) · [Which equations can be solved by radicals?](#radicals)

1. **Which extensions are made of $n$th roots?** 5 atoms.
2. **What can be said about an element of norm one?** 3 atoms.
3. **Which fields are made of roots of unity?** 5 atoms.
   - *Missing, proof:* The theorem of Kronecker and Weber in general (local proof through Lubin–Tate, then globalised). nt.frobenius.quadratic states it without proof. The quadratic case and the Lubin–Tate extensions are proved; the last steps are missing.

<a id="inverse-galois"></a>

### Which finite groups are Galois groups over $\mathbb{Q}$?

After: [How do the fields in between match the subgroups?](#galois) · [What does a homomorphism forget, and what does it keep?](groups.md#homs) · [What does the group of an equation do to its roots?](#group-of-equation)

1. **Which groups come easily?** 4 atoms.
   - *Missing, statement:* Hilbert's irreducibility theorem over $\mathbb{Q}$. The atlas's question "how can a parameter be given a value without losing the group?" has no atom.
   - *Missing, statement:* Riemann's existence theorem (quoted) and the consequence that every finite group is a Galois group over $\mathbb{C}(t)$. Uses the coverings of the topology tree.

## Finite fields and infinite extensions

Where one automorphism generates everything, and what continuity adds.

<a id="finite-fields"></a>

### Which finite fields are there, and how do they sit inside one another?

After: [What may go wrong when one adds and multiplies?](rings.md#first-rings) · [What does it cost to give a polynomial a root?](#adjoin) · [What do the laws of a group already force?](groups.md#group-laws) · [How do subgroups sit together?](groups.md#subgroups) · [What does the order of one element know?](groups.md#order-of-element)

1. **Why is there one field for every prime power?** 7 atoms.
2. **Which contains which?** 5 atoms.
3. **What do the orbits of Frobenius count?** 3 atoms.
4. **Why is a finite division ring commutative?** *(bridge)* 6 atoms.

<a id="infinite-galois"></a>

### What does an infinite extension know that its finite parts do not?

After: [Which finite fields are there, and how do they sit inside one another?](#finite-fields) · [How do the fields in between match the subgroups?](#galois) · [What does compactness let one do?](topology.md#compact) · [What do its maps to the circle know about an abelian group?](groups.md#duality-ab) · [What is a glued space, and what are the continuous maps out of it?](topology.md#gluing-spaces) · [What do the laws of a group already force?](groups.md#group-laws)

1. **Why is a topology needed?** 6 atoms.
2. **What are all automorphisms of the algebraic closure of a finite field?** 15 atoms.
3. **What is a profinite group?** 2 atoms.
4. **Which fields are almost algebraically closed?** *(tangent)* 2 atoms.

## Fields with extra structure

Free parameters, orders, valuations.

<a id="transcendence"></a>

### How many free parameters does a field have?

After: [When do two infinite sets have the same size?](logic.md#sizes) · [How does one tell whether a polynomial factors?](rings.md#polynomials) · [What does it cost to choose?](logic.md#choice) · [What does it cost to give a polynomial a root?](#adjoin)

1. **What is algebraic independence?** 7 atoms.
2. **What do all algebraically closed fields have in common?** 4 atoms.
3. **Is every field between $k$ and $k(t)$ again a field of rational functions?** 2 atoms.
4. **What do derivations see?** 2 atoms.
5. **Which integrals have no formula?** *(tangent)* 0 atoms.
   - *Missing, statement:* Liouville's theorem on elementary antiderivatives. The question of an atlas inquiry; no atom.
   - *Missing, example:* $e^{-x^2}$ has no elementary antiderivative. The first use.

<a id="ordered"></a>

### When can a field be ordered?

After: [What does it cost to choose?](logic.md#choice)

Together with: [What can be defined once the language is fixed?](logic.md#definable)

1. **What prevents an order?** 3 atoms.
2. **What is special about the real numbers among all fields?** 3 atoms.
3. **When is a function that is never negative a sum of squares?** 3 atoms.

## Division algebras

Objects that become matrices over a larger field.

<a id="brauer"></a>

### Which division rings have a given centre?

After: [When does every module fall into simple ones?](rings.md#semisimple)

1. **What is a central simple algebra?** 6 atoms.
2. **How do they form a group?** 3 atoms.
3. **How is one built from a cyclic extension?** 3 atoms.
4. **Which are there over the real numbers?** 2 atoms.
   - *Missing, statement:* The Brauer group is $H^2$ of the absolute Galois group with values in the units of a separable closure. The library has crossed products and cocycles in different trees; this statement joins them.
   - *Missing, statement:* The Brauer group of a local field is $\mathbb{Q}/\mathbb{Z}$. Uses unramified extensions, now in the library.

<a id="descent"></a>

### Which objects become the same over a larger field?

After: [Which division rings have a given centre?](#brauer)

1. **What does a form of an object look like?** 2 atoms.
   - *Missing, statement:* Galois descent for vector spaces: semilinear actions and forms correspond. The first theorem of the subject; the library has faithfully flat descent and Hilbert 90 on either side of it.
   - *Missing, statement:* Forms of an object are classified by $H^1$ of the Galois group with values in its automorphisms. The general statement behind quaternions, conics and quadratic forms.
