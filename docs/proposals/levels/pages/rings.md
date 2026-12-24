<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Rings

A tree whose trunk divides where commutativity is given up. A ring is known through its ideals first, then through its modules.

## Making, splitting, factoring

The trunk: rings one can compute in.

<a id="first-rings"></a>

### What may go wrong when one adds and multiplies?

After: [What do the laws of a group already force?](groups.md#group-laws) · [What are the subgroups of a group with one generator?](groups.md#cyclic) · [What does a homomorphism forget, and what does it keep?](groups.md#homs) · [What can be said when things are only compared?](logic.md#order-laws)

Together with: [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](#kill)

1. **Which laws survive in matrices, functions and residues?** 11 atoms.
2. **How are a subring and its identity recognised?** *(tangent)* 8 atoms.
3. **What rings do sequences form?** 11 atoms.
4. **What does a one-sided inverse allow?** 11 atoms.
5. **What is the characteristic?** 10 atoms.
6. **What does a finite ring know by counting?** 9 atoms.
7. **What can be said from one side only?** *(tangent)* 8 atoms.

<a id="kill"></a>

### When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?

After: [What does a homomorphism forget, and what does it keep?](groups.md#homs) · [What may go wrong when one adds and multiplies?](#first-rings) · [What can be said when things are only compared?](logic.md#order-laws)

Together with: [How does one tell whether a polynomial factors?](#polynomials) · [What does it take for factorisation to be unique, and what can be done when it is not?](#unique-factorisation)

1. **What else becomes zero?** **Exists:** `dev.ring.quotient.kill.what-else-is-zero`. 7 atoms.
2. **Which maps does a quotient receive?** 9 atoms.
3. **What is a polynomial ring for?** 9 atoms.
4. **How does one adjoin a root?** 8 atoms.
5. **What can a ring map do to units and identities?** *(tangent)* 7 atoms.

<a id="split-ring"></a>

### When does a ring come apart as a product, and how can one tell from inside?

After: [What shape do the prime ideals of a ring make?](#spectrum) · [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](#kill) · [What does a homomorphism forget, and what does it keep?](groups.md#homs)

Together with: [What can be proved about a ring whose ideals cannot climb for ever?](#noetherian)

1. **Which pairs of remainders occur?** **Exists:** `dev.ring.crt.pair.which-remainders-occur`. 7 atoms.
2. **What inside a ring shows that it is a product?** **Exists:** `dev.ring.splitting.idempotent.one-element`. 6 atoms.
3. **What do many coprime ideals give?** 9 atoms.
4. **What does a finite commutative ring fall into?** 8 atoms.
5. **How many theorems is the theorem on remainders?** *(bridge)* 6 atoms.
   - Joins: [How does one tell whether a polynomial factors?](#polynomials) · [When are two operators the same up to a change of basis?](linear.md#canonical) · [What is gained by looking at all places at once?](numbers.md#adeles)

<a id="unique-factorisation"></a>

### What does it take for factorisation to be unique, and what can be done when it is not?

After: [What may go wrong when one adds and multiplies?](#first-rings) · [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](#kill) · [What are the subgroups of a group with one generator?](groups.md#cyclic)

Together with: [What becomes of the prime numbers among the Gaussian integers?](#gaussian) · [What can be proved about a ring whose ideals cannot climb for ever?](#noetherian) · [How does one tell whether a polynomial factors?](#polynomials)

1. **What does it mean that one element divides another?** 11 atoms.
2. **What is a prime, and what is only irreducible?** 8 atoms.
3. **When does a greatest common divisor exist?** 12 atoms.
4. **How does division with remainder make every ideal principal?** 7 atoms.
5. **Why are principal ideal domains factorial?** 6 atoms.
6. **What fails with $\sqrt{-5}$?** 5 atoms.
7. **Is there a principal ideal domain without division?** *(tangent)* 7 atoms.
8. **How much freedom is there in the size that makes division work?** *(tangent)* 13 atoms.
9. **What do greatest common divisors do to ideals?** *(tangent)* 10 atoms.
10. **Which domains have elements that never finish factoring?** *(tangent)* 6 atoms.

<a id="polynomials"></a>

### How does one tell whether a polynomial factors?

After: [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](#kill) · [What does it take for factorisation to be unique, and what can be done when it is not?](#unique-factorisation) · [What may go wrong when one adds and multiplies?](#first-rings) · [How does one count beyond the finite?](logic.md#ordinals)

Together with: [How can an irreducible polynomial have a repeated root?](fields.md#separable)

1. **What does the content of a polynomial carry?** 8 atoms.
2. **Why does unique factorisation pass to polynomials?** 5 atoms.
3. **What does reduction modulo a prime prove?** 8 atoms.
4. **When do two polynomials share a root?** 11 atoms.
5. **Which values determine a polynomial?** *(tangent)* 7 atoms.
6. **What can be divided when the coefficients form only a ring?** 8 atoms.
7. **How is an integer polynomial factored by hand?** *(tangent)* 8 atoms.
8. **How are repeated factors removed?** *(tangent)* 7 atoms.

<a id="gaussian"></a>

### What becomes of the prime numbers among the Gaussian integers?

After: [What does it take for factorisation to be unique, and what can be done when it is not?](#unique-factorisation) · [What may go wrong when one adds and multiplies?](#first-rings) · [How does one tell whether a polynomial factors?](#polynomials) · [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](#kill)

1. **Which primes stay prime?** 17 atoms.
2. **Which quadratic rings allow division?** *(tangent)* 5 atoms.

## Rings as spaces

An ideal as a place and a ring as the functions there.

<a id="spectrum"></a>

### What shape do the prime ideals of a ring make?

After: [What may go wrong when one adds and multiplies?](#first-rings) · [What does it cost to choose?](logic.md#choice)

Together with: [When does a ring come apart as a product, and how can one tell from inside?](#split-ring)

1. **What is seen at a prime?** 7 atoms.
2. **Which functions vanish everywhere?** 11 atoms.
3. **What do open sets mean?** 3 atoms.
   - *Missing, statement:* The spectrum of a ring is quasi-compact and sober, and idempotents are its open and closed subsets. The atlas's turn from ring to space. The library gives axioms and functions but not these three facts.
   - *Missing, example:* The spectrum of $\mathbb{Z}[x]$, with its primes over each prime number. The picture a reader needs and cannot find.
4. **How do prime ideals treat products and unions?** *(tangent)* 7 atoms.

<a id="local"></a>

### What does a single point know about its surroundings?

After: [What shape do the prime ideals of a ring make?](#spectrum) · [What may go wrong when one adds and multiplies?](#first-rings) · [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](#kill)

1. **What is a fraction?** 9 atoms.
2. **What is a fraction when there are zero divisors?** 8 atoms.
3. **Which properties can be checked at each point?** 4 atoms.
4. **When do generators at one point generate?** 6 atoms.

<a id="noetherian"></a>

### What can be proved about a ring whose ideals cannot climb for ever?

After: [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](#kill) · [What shape do the prime ideals of a ring make?](#spectrum) · [What can be said when things are only compared?](logic.md#order-laws) · [When does a ring come apart as a product, and how can one tell from inside?](#split-ring) · [What may go wrong when one adds and multiplies?](#first-rings) · [What does it take for factorisation to be unique, and what can be done when it is not?](#unique-factorisation)

1. **What does finite generation give?** 8 atoms.
2. **Why does one more variable do no harm?** 5 atoms.
3. **What if ideals cannot descend either?** 10 atoms.
   - *Missing, proof:* The theorem of Hopkins and Levitzki: a ring with the descending chain condition on left ideals has the ascending one. `ring.chains.hopkins` states it and quotes the proof.
4. **What replaces prime factorisation for an ideal that is not a product of primes?** 2 atoms.
   - *Missing, statement:* Primary decomposition in a Noetherian ring: existence, and the uniqueness of the associated primes and isolated components. The reading's theorem. Only associated primes are in the library.
   - *Missing, example:* An ideal with two different minimal primary decompositions, $(x^2, xy)$. Shows what is not unique.
5. **How do chain conditions pass between rings?** *(tangent)* 9 atoms.
6. **What do the maximal ideals of an Artinian ring decide?** 9 atoms.

<a id="integral"></a>

### What happens to the primes when the ring is enlarged?

After: [What does a single point know about its surroundings?](#local)

1. **What is an integral element?** 3 atoms.
2. **Which primes lie over a given one?** 4 atoms.

<a id="nullstellensatz"></a>

### When does a system of polynomial equations have a solution?

After: [What happens to the primes when the ring is enlarged?](#integral) · [What can be proved about a ring whose ideals cannot climb for ever?](#noetherian)

1. **What do points say about polynomials?** 6 atoms.
2. **Why are maximal ideals points?** 5 atoms.
3. **How do equations and points mirror each other?** 3 atoms.

<a id="dimension-ring"></a>

### How many equations does it take to cut a space down to a point?

After: [What does a single point know about its surroundings?](#local) · [How can an irreducible polynomial have a repeated root?](fields.md#separable) · [When does a system of polynomial equations have a solution?](#nullstellensatz) · [What can be proved about a ring whose ideals cannot climb for ever?](#noetherian) · [How can a machine decide whether a polynomial lies in an ideal?](#groebner) · [What happens to the primes when the ring is enlarged?](#integral)

1. **What does one equation do?** 5 atoms.
2. **What does the growth of a graded ring measure?** 2 atoms.
3. **How can algebra tell that a point is smooth?** 4 atoms.
4. **What does Kähler's differential measure?** 7 atoms.

<a id="completion"></a>

### What can be solved in power series that could not be solved before?

After: [What can be proved about a ring whose ideals cannot climb for ever?](#noetherian) · [How does one tell whether a polynomial factors?](#polynomials) · [What does a single point know about its surroundings?](#local) · [What may go wrong when one adds and multiplies?](#first-rings) · [What does an integral round a loop pick up?](analysis.md#residues) · [What shape do the prime ideals of a ring make?](#spectrum)

1. **What is a completion?** 6 atoms.
2. **When does a factorisation lift?** 5 atoms.
3. **What does a power series look like near a zero?** 4 atoms.
4. **Are fractional exponents enough?** *(tangent)* 2 atoms.
5. **What does a complete ring contain?** *(tangent)* 2 atoms.

<a id="depth"></a>

### How long can independent equations continue?

After: [What relations hold among the relations?](#syzygies) · [What can be proved about a ring whose ideals cannot climb for ever?](#noetherian) · [How many equations does it take to cut a space down to a point?](#dimension-ring) · [In how many ways can two modules be stuck together?](algebra.md#extensions-modules) · [What does a single point know about its surroundings?](#local) · [What is lost when an exact sequence passes through a construction?](algebra.md#exact)

1. **What is a regular sequence?** 4 atoms.
2. **What does a resolution say about the ring?** 5 atoms.
3. **When does a ring have a duality with itself?** 1 atoms.
   - *Missing, statement:* Matlis duality over a complete local ring. The duality of dimension zero in general form; the reading has one theorem and needs the reason.

## Ideals as numbers

Where elements fail to factor, ideals succeed.

<a id="dedekind"></a>

### When is every ideal a product of primes?

After: [What does a single point know about its surroundings?](#local) · [How do primes behave in larger rings of numbers?](numbers.md#ideals)

1. **Which rings have this property?** 4 atoms.
2. **What do modules over such a ring look like?** 2 atoms.
3. **How do primes split in a larger ring?** 3 atoms.

<a id="valuations"></a>

### What can be seen of a field through its valuations?

After: [What happens to the primes when the ring is enlarged?](#integral)

1. **When is divisibility a total order?** 3 atoms.
2. **How are values of a polynomial bounded?** 2 atoms.

<a id="k0"></a>

### When is a projective module free, and what does $K_0$ see of the difference?

After: [What is lost when an exact sequence passes through a construction?](algebra.md#exact)

Together with: [How twisted can a family of vector spaces be?](topology.md#bundles)

1. **Which projective modules are not free?** 3 atoms.
2. **When is a vector bundle a module?** 2 atoms.
   - *Missing, definition:* The Grothendieck group $K_0$ of a ring. Named in the question and absent.
   - *Missing, statement:* $K_0$ of a Dedekind domain is $\mathbb{Z} \oplus \mathrm{Cl}(R)$. Joins this inquiry to class groups.
   - *Missing, statement:* The theorem of Quillen and Suslin (statement; proof in two variables or over a principal ideal domain by patching). Says which projective modules must be free.

## Ideals by machine

Existence theorems turned into procedures.

<a id="groebner"></a>

### How can a machine decide whether a polynomial lies in an ideal?

After: [How does one tell whether a polynomial factors?](#polynomials)

1. **What is division by several polynomials?** 4 atoms.
2. **When is a set of generators good enough?** 3 atoms.
3. **How are unknowns eliminated?** 3 atoms.

<a id="syzygies"></a>

### What relations hold among the relations?

After: [In how many ways can two modules be stuck together?](algebra.md#extensions-modules)

1. **How long must a resolution be?** 5 atoms.

<a id="invariants"></a>

### When do finitely many invariants suffice?

After: [How many equations does it take to cut a space down to a point?](#dimension-ring) · [What can be proved about a ring whose ideals cannot climb for ever?](#noetherian)

1. **Which polynomials survive every permutation?** 6 atoms.
2. **Why are there finitely many generators?** 3 atoms.
3. **How are invariants counted?** 2 atoms.
4. **What are the invariants of the solids and of matrices?** *(tangent)* 3 atoms.

<a id="real-roots"></a>

### How are the real roots of a polynomial counted?

1. **What do signs of coefficients show?** 4 atoms.
2. **Where do the roots of the derivative lie?** 1 atoms.
3. **Why is Fermat's equation easy for polynomials?** *(tangent)* 2 atoms.

## What a ring acts on

Modules, first over good rings and then over all.

<a id="modules-first"></a>

### What can a ring act on, and what do its actions say about it?

After: [What does a homomorphism forget, and what does it keep?](groups.md#homs) · [When can the fibres themselves be multiplied, so that they form a group?](groups.md#quotient-group)

1. **What are the maps and quotients of modules?** 7 atoms.
2. **What does a tensor product keep, and what does it destroy?** 10 atoms.

<a id="pid-modules"></a>

### What does linear algebra become when division is not allowed?

After: [What is an abelian group made of, and where does the description stop?](groups.md#fg-abelian)

Together with: [What can happen in an abelian group without finitely many generators?](groups.md#infinite-abelian)

1. **Which matrices are equivalent over the integers?** 3 atoms.
2. **What are the modules over a principal ideal domain?** 3 atoms.
3. **One theorem, two uses: abelian groups and operators** *(bridge)* 5 atoms.
   - Joins: [When are two operators the same up to a change of basis?](linear.md#canonical) · [Which polynomial equations does an operator satisfy?](linear.md#annihilate)

## Rings that do not commute

A ring through its simple modules.

<a id="semisimple"></a>

### When does every module fall into simple ones?

After: [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](#kill)

1. **What does Schur's lemma say of a ring?** 4 atoms.
2. **Which matrices generate everything?** 6 atoms.
3. **When does a group algebra fall apart?** 2 atoms.

<a id="radical"></a>

### What is left of a ring when its simple modules see nothing?

After: [When does every module fall into simple ones?](#semisimple)

1. **What is the Jacobson radical?** 4 atoms.
2. **When does a law on powers force commutativity?** *(tangent)* 1 atoms.

<a id="weyl"></a>

### What ring do multiplication by $x$ and differentiation generate?

1. **Why can position and momentum not be matrices?** *(bridge)* 3 atoms.
   - Joins: [What can a measurement find?](physics.md#measurement) · [Which polynomial equations does an operator satisfy?](linear.md#annihilate)
   - *Missing, statement:* Over a field of characteristic $0$ the Weyl algebra has the basis $x^i \partial^j$, is Noetherian and is not Artinian. ring.noncomm.weyl proves that it is simple; its size and its chain conditions are absent.
   - *Missing, statement:* Bernstein's inequality in characteristic $0$: a nonzero finitely generated module over the $n$th Weyl algebra has dimension at least $n$. First theorem about its modules.

<a id="ore"></a>

### When can fractions be formed without commutativity?

- *Missing, statement:* The condition of Ore: a domain has a division ring of left fractions exactly when any two nonzero left ideals meet. Nothing in the library touches this inquiry.
- *Missing, example:* The free algebra on two letters fails Ore's condition and the Weyl algebra satisfies it. The two cases that make the condition visible.
- *Missing, statement:* Goldie's theorem (statement, and the proof for prime rings). What the condition becomes with zero divisors.
- No reading can be written yet.
