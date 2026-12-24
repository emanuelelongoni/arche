<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Rings

A tree whose trunk divides where commutativity is given up. A ring is known through its ideals first, then through its modules.

## Making, splitting, factoring

The trunk: rings one can compute in.

<a id="first-rings"></a>

### What may go wrong when one adds and multiplies?

1. **Which laws survive in matrices, functions and residues?** 11 atoms.
2. **How are a subring and its identity recognised?** *(tangent)* 8 atoms.
   - *Needs, traced:* [Which laws survive in matrices, functions and residues?](#first-rings)
3. **What rings do sequences form?** 11 atoms.
4. **What does a one-sided inverse allow?** 11 atoms.
   - *Needs, traced:* [Which laws survive in matrices, functions and residues?](#first-rings)
5. **What is the characteristic?** 10 atoms.
6. **What does a finite ring know by counting?** 9 atoms.
7. **What can be said from one side only?** *(tangent)* 8 atoms.
   - *Needs, traced:* [What does a finite ring know by counting?](#first-rings)

<a id="kill"></a>

### When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?

1. **What else becomes zero?** **Exists:** `dev.ring.quotient.kill.what-else-is-zero`. 7 atoms.
   - *Needs, traced:* [What does every closed family of sets share?](logic.md#order-laws)
2. **Which maps does a quotient receive?** 9 atoms.
3. **What is a polynomial ring for?** 9 atoms.
4. **How does one adjoin a root?** 8 atoms.
   - *Needs, traced:* [How is an integer polynomial factored by hand?](#polynomials) · [What can be divided when the coefficients form only a ring?](#polynomials)
5. **What can a ring map do to units and identities?** *(tangent)* 7 atoms.

<a id="split-ring"></a>

### When does a ring come apart as a product, and how can one tell from inside?

1. **Which pairs of remainders occur?** **Exists:** `dev.ring.crt.pair.which-remainders-occur`. 7 atoms.
2. **What inside a ring shows that it is a product?** **Exists:** `dev.ring.splitting.idempotent.one-element`. 6 atoms.
3. **What do many coprime ideals give?** 9 atoms.
   - *Needs, traced:* [Which pairs of remainders occur?](#split-ring)
4. **What does a finite commutative ring fall into?** 8 atoms.
   - *Needs, traced:* [What if ideals cannot descend either?](#noetherian) · [What do the maximal ideals of an Artinian ring decide?](#noetherian) · [Which functions vanish everywhere?](#spectrum) · [What do many coprime ideals give?](#split-ring)
5. **How many theorems is the theorem on remainders?** *(bridge)* 6 atoms.
   - *Needs, traced:* [What do many coprime ideals give?](#split-ring)
   - Joins: [How does one tell whether a polynomial factors?](#polynomials) · [When are two operators the same up to a change of basis?](linear.md#canonical) · [What is gained by looking at all places at once?](numbers.md#adeles)

<a id="unique-factorisation"></a>

### What does it take for factorisation to be unique, and what can be done when it is not?

1. **What does it mean that one element divides another?** 11 atoms.
2. **What is a prime, and what is only irreducible?** 8 atoms.
3. **When does a greatest common divisor exist?** 12 atoms.
4. **How does division with remainder make every ideal principal?** 7 atoms.
5. **Why are principal ideal domains factorial?** 6 atoms.
6. **What fails with $\sqrt{-5}$?** 5 atoms.
7. **Is there a principal ideal domain without division?** *(tangent)* 7 atoms.
8. **How much freedom is there in the size that makes division work?** *(tangent)* 13 atoms.
9. **What do greatest common divisors do to ideals?** *(tangent)* 10 atoms.
   - *Needs, traced:* [When does a greatest common divisor exist?](#unique-factorisation)
10. **Which domains have elements that never finish factoring?** *(tangent)* 6 atoms.
   - *Needs, traced:* [What is a prime, and what is only irreducible?](#unique-factorisation)

<a id="polynomials"></a>

### How does one tell whether a polynomial factors?

1. **What does the content of a polynomial carry?** 8 atoms.
2. **Why does unique factorisation pass to polynomials?** 5 atoms.
   - *Needs, traced:* [What does the content of a polynomial carry?](#polynomials) · [Why are principal ideal domains factorial?](#unique-factorisation)
3. **What does reduction modulo a prime prove?** 8 atoms.
4. **When do two polynomials share a root?** 11 atoms.
   - *Needs, traced:* [What is a polynomial ring for?](#kill)
5. **Which values determine a polynomial?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What can be said from one side only?](#first-rings) · [What is a polynomial ring for?](#kill) · [What can be divided when the coefficients form only a ring?](#polynomials)
6. **What can be divided when the coefficients form only a ring?** 8 atoms.
   - *Needs, traced:* [How does division with remainder make every ideal principal?](#unique-factorisation)
7. **How is an integer polynomial factored by hand?** *(tangent)* 8 atoms.
   - *Needs, traced:* [What is a polynomial ring for?](#kill) · [What can be divided when the coefficients form only a ring?](#polynomials) · [Why does unique factorisation pass to polynomials?](#polynomials) · [How does division with remainder make every ideal principal?](#unique-factorisation) · [Why are principal ideal domains factorial?](#unique-factorisation)
8. **How are repeated factors removed?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What is the characteristic?](#first-rings) · [When do two polynomials share a root?](#polynomials) · [What does the derivative detect?](fields.md#separable)

<a id="gaussian"></a>

### What becomes of the prime numbers among the Gaussian integers?

1. **Which primes stay prime?** 17 atoms.
   - *Needs, traced:* [What is a prime, and what is only irreducible?](#unique-factorisation)
2. **Which quadratic rings allow division?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What can be said from one side only?](#first-rings)

## Rings as spaces

An ideal as a place and a ring as the functions there.

<a id="spectrum"></a>

### What shape do the prime ideals of a ring make?

1. **What is seen at a prime?** 7 atoms.
2. **Which functions vanish everywhere?** 11 atoms.
   - *Needs, traced:* [What is seen at a prime?](#spectrum)
3. **What do open sets mean?** 3 atoms.
   - *Missing, statement:* The spectrum of a ring is quasi-compact and sober, and idempotents are its open and closed subsets. The atlas's turn from ring to space. The library gives axioms and functions but not these three facts.
   - *Missing, example:* The spectrum of $\mathbb{Z}[x]$, with its primes over each prime number. The picture a reader needs and cannot find.
4. **How do prime ideals treat products and unions?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What is seen at a prime?](#spectrum)

<a id="local"></a>

### What does a single point know about its surroundings?

1. **What is a fraction?** 9 atoms.
   - *Needs, traced:* [What is a fraction when there are zero divisors?](#local)
2. **What is a fraction when there are zero divisors?** 8 atoms.
3. **Which properties can be checked at each point?** 4 atoms.
   - *Needs, traced:* [What are the modules over a principal ideal domain?](#pid-modules)
4. **When do generators at one point generate?** 6 atoms.
   - *Needs, traced:* [Which functions vanish everywhere?](#spectrum)

<a id="noetherian"></a>

### What can be proved about a ring whose ideals cannot climb for ever?

1. **What does finite generation give?** 8 atoms.
   - *Needs, traced:* [What are the parts and quotients of an order?](logic.md#order-laws)
2. **Why does one more variable do no harm?** 5 atoms.
   - *Needs, traced:* [How do chain conditions pass between rings?](#noetherian)
3. **What if ideals cannot descend either?** 10 atoms.
   - *Needs, traced:* [What do the maximal ideals of an Artinian ring decide?](#noetherian)
   - *Missing, proof:* The theorem of Hopkins and Levitzki: a ring with the descending chain condition on left ideals has the ascending one. `ring.chains.hopkins` states it and quotes the proof.
4. **What replaces prime factorisation for an ideal that is not a product of primes?** 2 atoms.
   - *Needs, traced:* [Which properties can be checked at each point?](#local) · [What does finite generation give?](#noetherian)
   - *Missing, statement:* Primary decomposition in a Noetherian ring: existence, and the uniqueness of the associated primes and isolated components. The reading's theorem. Only associated primes are in the library.
   - *Missing, example:* An ideal with two different minimal primary decompositions, $(x^2, xy)$. Shows what is not unique.
5. **How do chain conditions pass between rings?** *(tangent)* 9 atoms.
   - *Needs, traced:* [What does finite generation give?](#noetherian)
6. **What do the maximal ideals of an Artinian ring decide?** 9 atoms.

<a id="integral"></a>

### What happens to the primes when the ring is enlarged?

1. **What is an integral element?** 3 atoms.
   - *Needs, traced:* [When do generators at one point generate?](#local)
2. **Which primes lie over a given one?** 4 atoms.
   - *Needs, traced:* [What do modules over such a ring look like?](#dedekind) · [Which rings have this property?](#dedekind) · [What does a group of automorphisms fix?](fields.md#galois) · [What is an integral element?](#integral) · [When do generators at one point generate?](#local) · [Which properties can be checked at each point?](#local) · [What are the modules over a principal ideal domain?](#pid-modules) · [When is one element enough to generate an extension?](fields.md#separable) · [What do many coprime ideals give?](#split-ring)

<a id="nullstellensatz"></a>

### When does a system of polynomial equations have a solution?

1. **What do points say about polynomials?** 6 atoms.
2. **Why are maximal ideals points?** 5 atoms.
   - *Needs, traced:* [What is an integral element?](#integral)
3. **How do equations and points mirror each other?** 3 atoms.
   - *Needs, traced:* [What do points say about polynomials?](#nullstellensatz) · [Why are maximal ideals points?](#nullstellensatz)

<a id="dimension-ring"></a>

### How many equations does it take to cut a space down to a point?

1. **What does one equation do?** 5 atoms.
   - *Needs, traced:* [Which primes lie over a given one?](#integral) · [Which properties can be checked at each point?](#local) · [Why are maximal ideals points?](#nullstellensatz)
2. **What does the growth of a graded ring measure?** 2 atoms.
   - *Needs, traced:* [What does inclusion and exclusion undo?](combinatorics.md#count-first) · [What does one equation do?](#dimension-ring) · [What is division by several polynomials?](#groebner) · [What does finite generation give?](#noetherian) · [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian) · [Why does one more variable do no harm?](#noetherian)
3. **How can algebra tell that a point is smooth?** 4 atoms.
   - *Needs, traced:* [What does Kähler's differential measure?](#dimension-ring) · [What does one equation do?](#dimension-ring) · [When do generators at one point generate?](#local) · [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian) · [Why are maximal ideals points?](#nullstellensatz) · [When is one element enough to generate an extension?](fields.md#separable)
4. **What does Kähler's differential measure?** 7 atoms.
   - *Needs, traced:* [What does the derivative detect?](fields.md#separable) · [When is one element enough to generate an extension?](fields.md#separable)

<a id="completion"></a>

### What can be solved in power series that could not be solved before?

1. **What is a completion?** 6 atoms.
   - *Needs, traced:* [When do generators at one point generate?](#local) · [What does finite generation give?](#noetherian)
2. **When does a factorisation lift?** 5 atoms.
   - *Needs, traced:* [What is a $p$-adic number?](numbers.md#hasse)
3. **What does a power series look like near a zero?** 4 atoms.
   - *Needs, traced:* [What is a completion?](#completion) · [What rings do sequences form?](#first-rings) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What does the content of a polynomial carry?](#polynomials) · [Why does unique factorisation pass to polynomials?](#polynomials) · [How does an integral count zeros?](analysis.md#residues) · [What happens near a hole?](analysis.md#residues)
4. **Are fractional exponents enough?** *(tangent)* 2 atoms.
   - *Needs, traced:* [When does a factorisation lift?](#completion)
5. **What does a complete ring contain?** *(tangent)* 2 atoms.
   - *Needs, traced:* [When does a factorisation lift?](#completion) · [What does the derivative detect?](fields.md#separable)

<a id="depth"></a>

### How long can independent equations continue?

1. **What is a regular sequence?** 4 atoms.
   - *Needs, traced:* [What does one equation do?](#dimension-ring) · [What do Tor and Ext continue?](algebra.md#extensions-modules) · [When do generators at one point generate?](#local) · [What does finite generation give?](#noetherian) · [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian)
2. **What does a resolution say about the ring?** 5 atoms.
   - *Needs, traced:* [What is a regular sequence?](#depth) · [How can algebra tell that a point is smooth?](#dimension-ring) · [What do Tor and Ext continue?](algebra.md#extensions-modules) · [When do generators at one point generate?](#local) · [When does the chain of relations among relations stop?](#syzygies)
3. **When does a ring have a duality with itself?** 1 atoms.
   - *Needs, traced:* [What does an exact sequence say?](algebra.md#exact) · [Which modules lose nothing?](algebra.md#exact) · [What replaces prime factorisation for an ideal that is not a product of primes?](#noetherian)
   - *Missing, statement:* Matlis duality over a complete local ring. The duality of dimension zero in general form; the reading has one theorem and needs the reason.

## Ideals as numbers

Where elements fail to factor, ideals succeed.

<a id="dedekind"></a>

### When is every ideal a product of primes?

1. **Which rings have this property?** 4 atoms.
   - *Needs, traced:* [What is a completion?](#completion) · [What is an integral element?](#integral) · [When do generators at one point generate?](#local) · [Which properties can be checked at each point?](#local)
2. **What do modules over such a ring look like?** 2 atoms.
   - *Needs, traced:* [Which rings have this property?](#dedekind)
3. **How do primes split in a larger ring?** 3 atoms.
   - *Needs, traced:* [What do modules over such a ring look like?](#dedekind) · [Which rings have this property?](#dedekind) · [What does a group of automorphisms fix?](fields.md#galois) · [What are the integers of a field?](numbers.md#ideals) · [Which primes lie over a given one?](#integral) · [What are the modules over a principal ideal domain?](#pid-modules) · [When is one element enough to generate an extension?](fields.md#separable) · [What do many coprime ideals give?](#split-ring)

<a id="valuations"></a>

### What can be seen of a field through its valuations?

1. **When is divisibility a total order?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
2. **How are values of a polynomial bounded?** 2 atoms.
   - *Needs, traced:* [What is a tropical curve?](geometry.md#tropical)

<a id="k0"></a>

### When is a projective module free, and what does $K_0$ see of the difference?

1. **Which projective modules are not free?** 3 atoms.
   - *Needs, traced:* [Which rings have this property?](#dedekind) · [What does an exact sequence say?](algebra.md#exact)
2. **When is a vector bundle a module?** 2 atoms.
   - *Needs, traced:* [What does a clutching map glue?](topology.md#bundles) · [Where do all bundles come from?](topology.md#bundles) · [What does an invertible derivative give?](analysis.md#implicit) · [Which projective modules are not free?](#k0)
3. **What measures the failure to be free?** 0 atoms.
   - *Missing, definition:* The Grothendieck group $K_0$ of a ring. Named in the question and absent.
   - *Missing, statement:* $K_0$ of a Dedekind domain is $\mathbb{Z} \oplus \mathrm{Cl}(R)$. Joins this inquiry to class groups.
   - *Missing, statement:* The theorem of Quillen and Suslin (statement; proof in two variables or over a principal ideal domain by patching). Says which projective modules must be free.

## Ideals by machine

Existence theorems turned into procedures.

<a id="groebner"></a>

### How can a machine decide whether a polynomial lies in an ideal?

1. **What is division by several polynomials?** 4 atoms.
2. **When is a set of generators good enough?** 3 atoms.
   - *Needs, traced:* [What is division by several polynomials?](#groebner)
3. **How are unknowns eliminated?** 3 atoms.
   - *Needs, traced:* [What does the content of a polynomial carry?](#polynomials)

<a id="syzygies"></a>

### What relations hold among the relations?

1. **When does the chain of relations among relations stop?** 5 atoms.
   - *Needs, traced:* [What do Tor and Ext continue?](algebra.md#extensions-modules)

<a id="invariants"></a>

### When do finitely many invariants suffice?

1. **Which polynomials survive every permutation?** 6 atoms.
2. **Why are there finitely many generators?** 3 atoms.
   - *Needs, traced:* [Why does one more variable do no harm?](#noetherian)
3. **How are invariants counted?** 2 atoms.
   - *Needs, traced:* [What does a section fail by?](groups.md#cocycle) · [What does one equation do?](#dimension-ring) · [When is there a basis of eigenvectors?](linear.md#invariant) · [Why are there finitely many generators?](#invariants)
4. **What are the invariants of the solids and of matrices?** *(tangent)* 3 atoms.
   - *Needs, traced:* [How does one three-cycle bring all the others?](groups.md#alternating) · [Which polynomials survive every permutation?](#invariants) · [What does the icosahedron show?](groups.md#larger-specimens)

<a id="real-roots"></a>

### How are the real roots of a polynomial counted?

1. **What do signs of coefficients show?** 4 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin)
2. **Where do the roots of the derivative lie?** 1 atoms.
3. **Why is Fermat's equation easy for polynomials?** *(tangent)* 2 atoms.

## What a ring acts on

Modules, first over good rings and then over all.

<a id="modules-first"></a>

### What can a ring act on, and what do its actions say about it?

1. **What are the maps and quotients of modules?** 7 atoms.
   - *Needs, traced:* [What does an isomorphism keep?](groups.md#homs) · [How do the cosets form a group?](groups.md#quotient-group)
2. **What does a tensor product keep, and what does it destroy?** 10 atoms.

<a id="pid-modules"></a>

### What does linear algebra become when division is not allowed?

1. **Which matrices are equivalent over the integers?** 3 atoms.
   - *Needs, traced:* [Which abelian groups can always be divided?](groups.md#infinite-abelian) · [What are the modules over a principal ideal domain?](#pid-modules)
2. **What are the modules over a principal ideal domain?** 3 atoms.
3. **One theorem, two uses: abelian groups and operators** *(bridge)* 5 atoms.
   - *Needs, traced:* [Which matrices are equivalent over the integers?](#pid-modules)
   - Joins: [When are two operators the same up to a change of basis?](linear.md#canonical) · [Which polynomial equations does an operator satisfy?](linear.md#annihilate)

## Rings that do not commute

A ring through its simple modules.

<a id="semisimple"></a>

### When does every module fall into simple ones?

1. **What does Schur's lemma say of a ring?** 4 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)
2. **Which matrices generate everything?** 6 atoms.
3. **When does a group algebra fall apart?** 2 atoms.
   - *Needs, traced:* [What is an antipode?](algebra.md#hopf-algebras) · [What do integrals average?](algebra.md#hopf-algebras) · [What does Schur's lemma say of a ring?](#semisimple)

<a id="radical"></a>

### What is left of a ring when its simple modules see nothing?

1. **What is the Jacobson radical?** 4 atoms.
   - *Needs, traced:* [What does Schur's lemma say of a ring?](#semisimple) · [Which functions vanish everywhere?](#spectrum)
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
