<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Fields

A tree from ruler and compass to groups of infinite extensions, with division algebras as its last branch.

## Adjoining numbers

Degrees, roots and what a drawing can reach.

<a id="adjoin"></a>

### What does it cost to give a polynomial a root?

1. **How do degrees multiply?** 7 atoms.
   - *Needs, traced:* [When does a family give every vector exactly one name?](linear.md#basis)
2. **What does one algebraic number generate?** 5 atoms.
   - *Needs, traced:* [What can be divided when the coefficients form only a ring?](rings.md#polynomials)
3. **When are two ways of adding the roots the same?** 10 atoms.
   - *Needs, traced:* [What does one algebraic number generate?](#adjoin)
4. **Is there a field where nothing is missing?** 5 atoms.
   - *Needs, traced:* [What does one algebraic number generate?](#adjoin) · [When are two ways of adding the roots the same?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [What can be divided when the coefficients form only a ring?](rings.md#polynomials) · [When do two polynomials share a root?](rings.md#polynomials) · [What is a prime, and what is only irreducible?](rings.md#unique-factorisation) · [Why are principal ideal domains factorial?](rings.md#unique-factorisation)

<a id="constructible"></a>

### What can be drawn with a ruler and a compass?

1. **What does each stroke of the pencil solve?** 9 atoms.
2. **Which lengths are out of reach?** 7 atoms.
   - *Needs, traced:* [How do degrees multiply?](#adjoin)
3. **Which polygons can be drawn?** 3 atoms.
   - *Needs, traced:* [What does each stroke of the pencil solve?](#constructible) · [Which lengths are out of reach?](#constructible) · [For which $n$ are the units modulo $n$ cyclic?](groups.md#cyclic) · [Why is nothing lost in either direction?](#galois) · [Which fields are made of roots of unity?](#kummer) · [How many subgroups of each order are there?](groups.md#p-groups)
4. **What can one tool do alone?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What does each stroke of the pencil solve?](#constructible)

<a id="separable"></a>

### How can an irreducible polynomial have a repeated root?

1. **What does the derivative detect?** 7 atoms.
   - *Needs, traced:* [What is the characteristic?](rings.md#first-rings)
2. **When is one element enough to generate an extension?** 2 atoms.
3. **What replaces symmetry when there are no automorphisms?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What does Kähler's differential measure?](rings.md#dimension-ring) · [What does a group of automorphisms fix?](#galois) · [What does the derivative detect?](#separable) · [When is one element enough to generate an extension?](#separable)
   - *Missing, statement:* Jacobson's correspondence for purely inseparable extensions of exponent one, between subfields and restricted Lie subalgebras of derivations. The tangent's question. The library has derivations of fields and no correspondence.

## Fields and groups

Reversal: small group, large field.

<a id="galois"></a>

### How do the fields in between match the subgroups?

1. **What does a group of automorphisms fix?** 7 atoms.
2. **Why is nothing lost in either direction?** 7 atoms.
   - *Needs, traced:* [What do all eighth roots of unity look like at once?](#galois)
3. **What do all eighth roots of unity look like at once?** 6 atoms.
4. **What is common to all such reversals?** *(bridge)* 10 atoms.
   - *Needs, traced:* [What does any relation between two sets give?](categories.md#adjoint-order) · [When is there a smallest closed set around every set?](algebra.md#two-orders)
   - Joins: [What does an adjunction look like when there is at most one arrow each way?](categories.md#adjoint-order) · [What do its maps to the circle know about an abelian group?](groups.md#duality-ab)
   - *Missing, proof:* The Galois correspondence from the equivalence between $k$-algebras split by $E$ and finite sets on which the group acts (Grothendieck's form). The atlas asks what a field looks like as a set on which a group acts. A second, conceptual proof.

<a id="group-of-equation"></a>

### What does the group of an equation do to its roots?

1. **What does the cubic show?** 9 atoms.
2. **How can the group be found without finding the roots?** 3 atoms.
   - *Needs, traced:* [What generates the symmetric group?](groups.md#cycles) · [Why do all the cosets of a subgroup have the same size?](groups.md#fibres) · [What is the Frobenius element of a prime?](numbers.md#frobenius) · [What does a group of automorphisms fix?](#galois) · [Why is nothing lost in either direction?](#galois) · [Why are they all conjugate?](groups.md#sylow)
3. **Which expressions survive when the roots are permuted?** 3 atoms.
   - *Needs, traced:* [How do degrees multiply?](#adjoin) · [What does the action on cosets forget?](groups.md#coset-actions) · [What does a group of automorphisms fix?](#galois) · [Which polynomials survive every permutation?](rings.md#invariants) · [When do two polynomials share a root?](rings.md#polynomials) · [What is algebraic independence?](#transcendence)

<a id="radicals"></a>

### Which equations can be solved by radicals?

1. **What does a radical step look like in the group?** 5 atoms.
   - *Needs, traced:* [What does a group of automorphisms fix?](#galois) · [Why is nothing lost in either direction?](#galois) · [Which subgroups are kernels?](groups.md#homs)
2. **Why does the fifth degree fail?** 3 atoms.
   - *Needs, traced:* [Why is no value skipped?](analysis.md#continuity) · [What are the rules?](analysis.md#derivative-first) · [What does a group of automorphisms fix?](#galois) · [Why is nothing lost in either direction?](#galois) · [How small must a primitive group be?](groups.md#primitive) · [What does a radical step look like in the group?](#radicals) · [What do commutators measure?](groups.md#solvable) · [Which groups are built from abelian layers?](groups.md#solvable)
3. **Why must cubic equations with real roots pass through complex numbers?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What does a group of automorphisms fix?](#galois) · [What does the cubic show?](#group-of-equation)
4. **Which equations of prime degree can be solved?** *(tangent)* 2 atoms.
   - *Needs, traced:* [How does turning a word round prove Cauchy's theorem?](groups.md#fixed-points) · [Why is nothing lost in either direction?](#galois) · [How can the group be found without finding the roots?](#group-of-equation) · [What becomes of a conjugacy class that lies in a normal subgroup?](groups.md#orbit-counting) · [Why does the fifth degree fail?](#radicals) · [Which groups are built from abelian layers?](groups.md#solvable)
5. **What do the roots do when the coefficients go round a loop?** 0 atoms.
   - *Missing, refuted-claim:* There is a formula for the roots of a quintic using radicals and also continuous single-valued functions. Arnold's topological argument gives a second proof of Abel's theorem through loops of coefficients. New and independent of fields.
   - *Missing, proof:* Abel–Ruffini by the monodromy of the coefficients (Arnold). See the line before; joins fields to coverings.

<a id="kummer"></a>

### What does a field that contains the roots of unity know about its $n$th roots?

1. **Which extensions are made of $n$th roots?** 5 atoms.
   - *Needs, traced:* [What does a group of automorphisms fix?](#galois) · [What is a profinite group?](#infinite-galois) · [Why is a topology needed?](#infinite-galois) · [What can be said about an element of norm one?](#kummer)
2. **What can be said about an element of norm one?** 3 atoms.
   - *Needs, traced:* [What does a group of automorphisms fix?](#galois) · [What does dividing out the kernel leave?](groups.md#homs) · [Why is a topology needed?](#infinite-galois)
3. **Which fields are made of roots of unity?** 5 atoms.
   - *Needs, traced:* [What does the content of a polynomial carry?](rings.md#polynomials)
   - *Missing, proof:* The theorem of Kronecker and Weber in general (local proof through Lubin–Tate, then globalised). nt.frobenius.quadratic states it without proof. The quadratic case and the Lubin–Tate extensions are proved; the last steps are missing.

<a id="inverse-galois"></a>

### Which finite groups are Galois groups over $\mathbb{Q}$?

1. **Which groups come easily?** 4 atoms.
   - *Needs, traced:* [What does the action on cosets forget?](groups.md#coset-actions) · [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [Why is every finite abelian group a sum of cyclic groups?](groups.md#fg-abelian) · [Which contains which?](#finite-fields) · [What does a group of automorphisms fix?](#galois) · [Why is nothing lost in either direction?](#galois) · [How can the group be found without finding the roots?](#group-of-equation) · [Which fields are made of roots of unity?](#kummer) · [Which classes contain infinitely many?](numbers.md#primes-first) · [When is one element enough to generate an extension?](#separable) · [What do many coprime ideals give?](rings.md#split-ring)
   - *Missing, statement:* Hilbert's irreducibility theorem over $\mathbb{Q}$. The atlas's question "how can a parameter be given a value without losing the group?" has no atom.
   - *Missing, statement:* Riemann's existence theorem (quoted) and the consequence that every finite group is a Galois group over $\mathbb{C}(t)$. Uses the coverings of the topology tree.

## Finite fields and infinite extensions

Where one automorphism generates everything, and what continuity adds.

<a id="finite-fields"></a>

### Which finite fields are there, and how do they sit inside one another?

1. **Why is there one field for every prime power?** 7 atoms.
   - *Needs, traced:* [How do degrees multiply?](#adjoin) · [What is the characteristic?](rings.md#first-rings) · [What does a finite ring know by counting?](rings.md#first-rings) · [Why does the order of an element divide the order of a finite group?](groups.md#order-of-element)
2. **Which contains which?** 5 atoms.
   - *Needs, traced:* [Why is there one field for every prime power?](#finite-fields)
3. **What do the orbits of Frobenius count?** 3 atoms.
   - *Needs, traced:* [What does Möbius undo?](numbers.md#arithmetic-functions) · [What does a group of automorphisms fix?](#galois) · [Why does unique factorisation pass to polynomials?](rings.md#polynomials)
4. **Why is a finite division ring commutative?** *(bridge)* 6 atoms.

<a id="infinite-galois"></a>

### What does an infinite extension know that its finite parts do not?

1. **Why is a topology needed?** 6 atoms.
   - *Needs, traced:* [What are all automorphisms of the algebraic closure of a finite field?](#infinite-galois)
2. **What are all automorphisms of the algebraic closure of a finite field?** 15 atoms.
   - *Needs, traced:* [Which contains which?](#finite-fields)
3. **What is a profinite group?** 2 atoms.
   - *Needs, traced:* [Why are products of compact spaces compact?](topology.md#compact) · [How many characters has a finite abelian group?](groups.md#duality-ab)
4. **Which fields are almost algebraically closed?** *(tangent)* 2 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [How does turning a word round prove Cauchy's theorem?](groups.md#fixed-points) · [What does a group of automorphisms fix?](#galois) · [Why is nothing lost in either direction?](#galois) · [Which polynomials survive every permutation?](rings.md#invariants) · [How many subgroups of each order are there?](groups.md#p-groups) · [What does a radical step look like in the group?](#radicals)

## Fields with extra structure

Free parameters, orders, valuations.

<a id="transcendence"></a>

### How many free parameters does a field have?

1. **What is algebraic independence?** 7 atoms.
2. **What do all algebraically closed fields have in common?** 4 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [What is compactness, and what does it build?](logic.md#compactness) · [How are two injections turned into a bijection?](logic.md#sizes) · [What is algebraic independence?](#transcendence) · [Why does a consistent theory have a model?](logic.md#truth)
3. **Is every field between $k$ and $k(t)$ again a field of rational functions?** 2 atoms.
   - *Needs, traced:* [How do degrees multiply?](#adjoin) · [What does the content of a polynomial carry?](rings.md#polynomials)
4. **What do derivations see?** 2 atoms.
   - *Needs, traced:* [How do degrees multiply?](#adjoin) · [When are two ways of adding the roots the same?](#adjoin) · [What is algebraic independence?](#transcendence)
5. **Which integrals have no formula?** *(tangent)* 0 atoms.
   - *Missing, statement:* Liouville's theorem on elementary antiderivatives. The question of an atlas inquiry; no atom.
   - *Missing, example:* $e^{-x^2}$ has no elementary antiderivative. The first use.

<a id="ordered"></a>

### When can a field be ordered?

1. **What prevents an order?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
2. **What is special about the real numbers among all fields?** 3 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [Which polynomials survive every permutation?](rings.md#invariants) · [In how many ways can one say it?](analysis.md#line-gaps) · [What prevents an order?](#ordered) · [Which statements about real numbers can be decided?](logic.md#real-algebra) · [When is one element enough to generate an extension?](#separable)
3. **When is a function that is never negative a sum of squares?** 3 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](#adjoin) · [In how many forms does choice appear?](logic.md#choice) · [What can be defined with addition, multiplication and order?](logic.md#definable) · [What prevents an order?](#ordered) · [What is special about the real numbers among all fields?](#ordered)

## Division algebras

Objects that become matrices over a larger field.

<a id="brauer"></a>

### Which division rings have a given centre?

1. **What is a central simple algebra?** 6 atoms.
2. **How do they form a group?** 3 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [What is a central simple algebra?](#brauer)
   - *Missing, statement:* The Brauer group is $H^2$ of the absolute Galois group with values in the units of a separable closure. The library has crossed products and cocycles in different trees; this statement joins them.
   - *Missing, statement:* The Brauer group of a local field is $\mathbb{Q}/\mathbb{Z}$. Uses unramified extensions, now in the library.
3. **How is one built from a cyclic extension?** 3 atoms.
   - *Needs, traced:* [How do they form a group?](#brauer) · [What is a central simple algebra?](#brauer)
4. **Which are there over the real numbers?** 2 atoms.

<a id="descent"></a>

### Which objects become the same over a larger field?

1. **What does a form of an object look like?** 2 atoms.
   - *Needs, traced:* [How is one built from a cyclic extension?](#brauer) · [How does one recognise a category of algebras?](categories.md#monads)
   - *Missing, statement:* Galois descent for vector spaces: semilinear actions and forms correspond. The first theorem of the subject; the library has faithfully flat descent and Hilbert 90 on either side of it.
   - *Missing, statement:* Forms of an object are classified by $H^1$ of the Galois group with values in its automorphisms. The general statement behind quaternions, conics and quadratic forms.
