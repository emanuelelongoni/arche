# Ring theory: the questions left by the writers of the atoms

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: gathered for ticket #475. This document proposes nothing and decides nothing.**

The tickets of issue #408 turned one book on ring theory into atoms. GPT-6.3 Astra wrote those atoms, and ended each pull request with a section "For levels 1 and 2": questions that the material answers and that a development could take, places where two proofs of one result need different things, and connections to group theory. This document gathers those sections, sorts them, and merges the questions that ask the same thing. It also gathers the technique candidates that the same pull requests list. The grouping and the wording of the merged questions are the gatherer's.

**Relation to the plan.** [The plan for ring theory](ring-theory.md) proposes four inquiries, "[forcing](ring-forcing.md)", "[splitting](ring-splitting.md)", "[factorisation](ring-factorisation.md)" and "[points](ring-points.md)", with 19 developments on their spines. It was written when the pull requests up to #665 were open, so it does not take account of the later ones. What stands on the spine is the owner's decision. Here each question names the development of the plan that would take it, or says "not in the plan". Such an entry is the gatherer's reading of the plan, and says nothing about whether the question should be added. Inquiries 1, 2, 3 and 6 below carry the questions of the four planned inquiries. Inquiry 11 is the one the plan names and leaves unplanned. The other seven are only headings that the questions suggested.

**How to read an entry.**

- *Atoms* are the atoms the writers named. Every ID exists in the library with the pull requests of #408 gathered.
- *Group theory* gives the connection, with its atoms. Where the writers named none, the gatherer added a connection in some entries because the atoms make it plain. "None named" means that the writers named none and that none is claimed here.
- *Sources* are pull requests. The number in brackets is the position of the question in that pull request's section, so that #650 (4) is the fourth question of #650. The references of the writers to other tickets of #408 are not repeated, since the atoms of those tickets are now in the library and are named where a question needs them.
- *Plan* uses the names of the plan. A name marked as a tangent or a connection is off the spine.

## Contents

1. What happens to a ring when an equation is imposed on it? (15 questions)
2. When does a ring come apart into independent coordinates? (13 questions)
3. What does it take for factorisation to be unique? (26 questions)
4. What do greatest common divisors know, and when do they exist? (12 questions)
5. What does division with remainder give, and how much of the norm matters? (12 questions)
6. What do prime and maximal ideals tell about elements? (19 questions)
7. When can multiplication by an element be undone? (16 questions)
8. Which theorems on groups hold for rings without new work? (17 questions)
9. What do values and roots tell about a polynomial? (18 questions)
10. How is a polynomial shown to be irreducible, or its factors found? (10 questions)
11. What can be proved about a ring whose ideals cannot climb, or descend, for ever? (13 questions)
12. What does a set generate, and when is there a least or a greatest object? (11 questions)

After these come the questions that fit no inquiry, the technique candidates and the counts.

## Candidate inquiries

### 1. What happens to a ring when an equation is imposed on it?

This is the question of the plan's inquiry "forcing". An ideal is what must vanish along with a given element. At stake is which maps leave the new ring, how one computes in it, and which elements of the old ring are lost when something is killed or made invertible.

#### 1.1 Why must an ideal absorb multiplication on both sides?

The set of matrices with second row zero absorbs on one side only, and the cosets of a one-sided ideal add but do not multiply. The converse asks which multiplication laws can be recovered from the zero coset, so that the definition is seen to be forced.

- Atoms: `ring.ideals.row`, `ring.split.two-sided.witness`, `ring.quotient.ring.proof`, `ring.quotient.false-left.witness`, `x.ring.maps.coset-test.solution`.
- Group theory: Every additive subgroup is normal, so the cosets already form an additive group. For multiplication to be well defined, the subgroup must absorb products on both sides. The congruences of an additive group are the comparison named in #648.
- Sources: #647 (1), #648 (1), #661 (2).
- Plan: kill.

#### 1.2 When does a map on representatives factor through a quotient?

The projection needs no second map, while descent needs a kernel inclusion. The first isomorphism theorem uses well-definedness exactly there.

- Atoms: `ring.forced.descent`, `ring.forced.fibre.witness`, `ring.forced.image`.
- Group theory: The same step for groups is the property of maps out of a quotient group; the technique is `tech.factor-through-the-quotient`.
- Sources: #661 (3), #665 (1).
- Plan: kill.

#### 1.3 What can a single fibre of a ring map tell us?

Injectivity is read from the kernel, and evaluation at a point gives the example.

- Atoms: `ring.maps.injective`, `ring.maps.evaluation`, `ring.forced.kernel`.
- Group theory: The fibres of an additive map are the cosets of its kernel, as for groups (`tech.fibres-are-cosets`).
- Sources: #706 (3).
- Plan: kill.

#### 1.4 When does a quotient gain inverses?

Three routes to one criterion: a condition on ideals solves an inverse equation, the inverse is constructed from a maximal ideal, or the ideals of the quotient are compared with those above the given one. Only the construction avoids comparing lattices of ideals.

- Atoms: `ring.ideals.field-iff-simple.proof`, `ring.maximal.field`, `ring.maximal.gain`, `ring.quotient.simple`, `ring.quotient.field-simple`.
- Group theory: The ideal route uses the correspondence, parallel to that of subgroups.
- Sources: #647 (4), #649 (1), #663 (3).
- Plan: field, for the case of polynomials, and units (points).

#### 1.5 What represents a class modulo a polynomial?

Two coefficients suffice modulo a monic quadratic. Reduction modulo $kx$ is treated by kernel and image instead of unique representatives, and the two methods can be compared.

- Atoms: `ring.quotient.linear`, `ring.quotient.binary`, `x.ring.quotient.complex.solution`, `x.ring.quotient.kx.solution`.
- Group theory: none named.
- Sources: #648 (3, 4).
- Plan: reduce.

#### 1.6 How much of an integer polynomial survives modulo $2$ and $x$?

Direct enlargement uses parity and subtraction. A quotient approach would identify the kernel of evaluation followed by reduction.

- Atoms: `x.ring.maximal.parity.solution`.
- Group theory: none named.
- Sources: #649 (5).
- Plan: kill.

#### 1.7 How does a quotient by an ideal recover congruence of integers?

- Atoms: `ring.crt.integer-congruence`.
- Group theory: The residue classes under addition are the group half. Atoms: `grp.foundations.eg-residues-under-addition`.
- Sources: #662 (4).
- Plan: kill.

#### 1.8 Why is the quotient of the Gaussian integers by a nonzero ideal finite?

Bounded representatives suffice, without a canonical one for each class. The bound comes from the norm of a nonzero generator, and modulo the zero ideal the quotient is infinite.

- Atoms: `x.ring.quadratic.gaussian-quotient.solution`, `ring.forced.classeslaw`.
- Group theory: The argument uses the equality test for cosets of an additive subgroup.
- Sources: #670 (5).
- Plan: not in the plan.

#### 1.9 How does a quotient supply a missing root?

- Atoms: `ring.splitting.quotient`, `x.ring.splitting.quotient`, `ring.splitting.circle`.
- Group theory: none named.
- Sources: #687 (1).
- Plan: field.

#### 1.10 Why does a shifted root give the same quadratic field?

The route by maximal ideals needs the principal ideal property. The route by evaluation uses conjugation and division by a monic polynomial, and identifies the field directly.

- Atoms: `ring.maps.quadratic-field`, `ring.maps.quadratic-polynomial`, `ring.maps.shifted-evaluation`.
- Group theory: none named.
- Sources: #665 (5).
- Plan: field.

#### 1.11 Why does a cross product need a multiplier when there are zero divisors, and when can the multiplier be forgotten?

Cancellation needs a domain and nonzero denominators. Without them the familiar relation on pairs is not transitive.

- Atoms: `ring.forced.pairs.proof`, `ring.forced.false-pairs-any-ring.witness`, `ring.forced.false-pairs-any-ring`, `ring.localisation.relation`, `ring.localisation.domain`, `ring.localisation.fractions`.
- Group theory: The comparison is with the partition into equivalence classes. Atoms: `grp.order.classes-equal-or-disjoint`.
- Sources: #667 (2), #671 (1, 3).
- Plan: invert.

#### 1.12 Which fractions are zero?

Killing one numerator needs one annihilator. Killing the identity forces a zero denominator.

- Atoms: `ring.localisation.collapse`, `ring.localisation.embedding`.
- Group theory: none named.
- Sources: #671 (2).
- Plan: invert.

#### 1.13 Which maps extend to fractions?

A map into a field must keep all nonzero denominators nonzero, while a map out of a quotient must kill the defining ideal.

- Atoms: `ring.forced.extension`, `ring.forced.embedding`, `ring.fractions.smallest`.
- Group theory: The second half is again the property of maps out of a quotient group.
- Sources: #667 (4).
- Plan: invert.

#### 1.14 How is a fraction field recognised inside a larger field?

In the Gaussian example a conjugate and a common denominator replace the presentation that is built into the other two examples.

- Atoms: `ring.fractions.integers`, `ring.fractions.polynomials`, `ring.fractions.gaussian`.
- Group theory: none named.
- Sources: #667 (5).
- Plan: invert.

#### 1.15 Can an epimorphism of rings miss an element?

The inclusion of the integers in the rationals is the example, and it leads to fractions.

- Atoms: `ring.maps.kinds`, `ring.maps.epic`, `ring.maps.units`.
- Group theory: none named.
- Sources: #706 (2).
- Plan: invert, as a possible addition; the plan does not mention it.

### 2. When does a ring come apart into independent coordinates?

This is the question of the plan's inquiry "splitting". A residue modulo $15$ is two independent residues, and one modulo $9$ is not. At stake is which element or which pair of ideals shows the splitting, and what is lost when commutativity or pairwise coprimeness is dropped.

#### 2.1 Which residues can be prescribed independently?

The gathering request #707 asks the same thing from the other side: which further hypothesis turns residue data into a product decomposition.

- Atoms: `ring.crt.onto`, `ring.crt.family`.
- Group theory: The theorem for coprime moduli in the cluster of products of groups. Atoms: `grp.products.crt`.
- Sources: #662 (1), #707 (1).
- Plan: pair.

#### 2.2 Where does commutativity enter the Chinese remainder theorem?

The intersection is a sum of products in both orders. A single product in one order can be too small.

- Atoms: `ring.crt.product`, `ring.crt.false-product-any-ring.witness`, `ring.crt.preimage`, `ring.crt.family-product`.
- Group theory: `grp.products.crt-two-moduli-bezout-inverse`.
- Sources: #653 (4), #662 (2).
- Plan: pair.

#### 2.3 How does a condition on pairs control a whole product of ideals?

One proof distributes, using ideal sums and containment. The other multiplies the equations that split $1$, and its choices also supply explicit coefficients.

- Atoms: `ring.crt.pairwise`, `ring.crt.intersection`, `ring.crt.pairwise.proof-by-distribution`, `ring.crt.pairwise.proof-by-splittings`.
- Group theory: none named.
- Sources: #653 (3).
- Plan: interpolate (connection).

#### 2.4 How does one build an element that is $1$ at one place and $0$ at the others?

Bézout coefficients, Euler powers and complementary products of linear polynomials all do it. Once such elements exist, each prescribed value can be changed without disturbing the rest. The approach by ideals needs comaximality, while the direct formula uses evaluation alone.

- Atoms: `ring.interpolation.crt`, `ring.crt.preimage`, `ring.interpolation.lagrange`, `ring.interpolation.three-values`, `ring.crt.bezout-formula`, `x.ring.crt.three-moduli.solution`.
- Group theory: The two group proofs use a Bézout idempotent and Euler powers. The technique is `tech.bezout-idempotents`. Atoms: `grp.products.crt.proof-bezout-idempotents`, `grp.products.crt-congruences.proof-euler-idempotents`.
- Sources: #659 (1, 4), #662 (3).
- Plan: interpolate (connection).

#### 2.5 What selects the interpolating polynomial of least degree?

Congruences determine a whole class, and the degree singles out one member.

- Atoms: `ring.interpolation.unique`, `ring.interpolation.crt`.
- Group theory: none named.
- Sources: #659 (3).
- Plan: interpolate (connection).

#### 2.6 How does an idempotent expose two zero divisors, or a product?

- Atoms: `ring.divisors.idempotents-six`, `ring.split.notation`.
- Group theory: none named.
- Sources: #639 (3).
- Plan: idempotent.

#### 2.7 What is missing from an additive splitting?

Two orthogonal idempotents with sum $1$ always split the additive group. They split the ring only when they are central.

- Atoms: `x.ring.split.roman.solution`, `ring.split.criterion`.
- Group theory: An additive splitting is an internal direct sum of abelian groups.
- Sources: #656 (2).
- Plan: idempotent.

#### 2.8 Which idempotent matrices are lost by dividing by an entry?

Using the trace before any division keeps the exceptional families visible.

- Atoms: `x.ring.divisors.idempotent-matrices.solution`.
- Group theory: none named.
- Sources: #639 (4).
- Plan: not in the plan.

#### 2.9 Why can ideals separate coordinates that additive subgroups cannot?

- Atoms: `x.ring.ideals.product-ring.solution`.
- Group theory: The diagonal is a subgroup of a product of groups and not a product of subgroups; an ideal of a product ring can be cut by the projections.
- Sources: #656 (1).
- Plan: idempotent.

#### 2.10 Why can maps into a product be tested one coordinate at a time?

- Atoms: `ring.maps.product`, `x.ring.maps.product.solution`.
- Group theory: The technique is `tech.map-into-a-product-by-components`.
- Sources: #661 (4).
- Plan: pair.

#### 2.11 Why does a product preserve equations and lose the domain condition?

- Atoms: `ring.maps.product`, `ring.crt.kernel`, `ring.divisors.pairs`, `ring.divisors.axes`.
- Group theory: `grp.products.false-product-of-fields-is-a-field.witness`.
- Sources: #704 (5).
- Plan: idempotent.

#### 2.12 Which distributive laws fail for sums and intersections of ideals?

The failure can be compared with the sum and intersection of comaximal ideals.

- Atoms: `ring.ideals.false-distributivity.witness`, `ring.crt.product`, `x.ring.ideals.meet-sum`, `x.ring.ideals.sum-meet`.
- Group theory: none named.
- Sources: #650 (5).
- Plan: three (tangent).

#### 2.13 Why are powers of maximal ideals taken before reducing, and may the exponents differ?

The coprimeness of two powers has one proof by primes, which uses commutativity, and one by a splitting of the identity, which does not. The vanishing of a product of powers then gives the product of local rings.

- Atoms: `ring.artinian.maximal-powers`, `ring.artinian.coprime`, `ring.artinian.decomposition`, `ring.artinian.twelve`, `ring.artinian.two-sided-powers`.
- Group theory: none named.
- Sources: #695 (5), #696 (1, 3).
- Plan: finite, where the plan already asks for a comparison with the Artinian proof (its atom S20).

### 3. What does it take for factorisation to be unique?

This is the question of the plan's inquiry "factorisation". Existence and uniqueness are separate, principal ideals give both, and new variables preserve unique factorisation although they destroy principal ideals.

#### 3.1 Which divisors label the same principal ideal?

Divisibility reverses containment, and no cancellation is needed for that.

- Atoms: `ring.ideals.principal`, `ring.ideals.divides`, `ring.factors.associates`, `ring.factors.proper`, `ring.factors.classes`.
- Group theory: The preorder of divisibility and the lattice of subgroups of the integers. Atoms: `grp.order.eg-preorders-on-groups`, `grp.foundations.lattice-of-z`.
- Sources: #650 (4), #672 (1).
- Plan: stop, principal.

#### 3.2 When does divisibility become an order, and how do units partition the ring?

Divisibility is reflexive and transitive but not antisymmetric. Unit multiples form an equivalence relation in any commutative ring.

- Atoms: `ring.divisibility.preorder`, `ring.divisibility.unit-equivalence`.
- Group theory: The unit group acts on the ring, and the classes are its orbits. Atoms: `grp.order.eg-number-orders`, `grp.order.eg-preorders-on-groups`, `grp.order.equivalence-relation`.
- Sources: #701 (5), #705 (5).
- Plan: two-notions.

#### 3.3 When does mutual divisibility give a unit multiplier?

In a domain one cancels. Cancellation at the particular element is enough. In a local or Artinian ring membership in the Jacobson radical, or a decomposition into local factors, replaces cancellation, and the global argument uses the descending chain condition. #708 asks which step uses the domain hypothesis.

- Atoms: `ring.factors.domain-strong`, `ring.factors.prime-is-irreducible.proof`, `ring.jacobson.strong`, `ring.artinian.local-associate`, `ring.artinian.product-associate`, `ring.artinian.associate`, `ring.divisibility.regular`.
- Group theory: none named.
- Sources: #658 (4), #696 (2), #705 (1), #708 (1).
- Plan: two-notions, for a domain; the Artinian case is not in the plan.

#### 3.4 Why can two generators of one ideal fail to differ by a unit?

One counterexample uses continuity, since no continuous unit changes just one sign. The other uses the units of the integers.

- Atoms: `ring.factors.false-unit-multiple.witness`, `ring.factors.false-unit-multiple.witness-continuous-functions`.
- Group theory: none named.
- Sources: #658 (5), #705 (2).
- Plan: not in the plan.

#### 3.5 What is proper about a proper divisor?

There are three tests: by units, by ideals and by a norm. For the norm, only the strict comparison needs the division step.

- Atoms: `ring.euclid.associates`, `ring.euclid.proper`, `ring.euclid.units`, `ring.divisibility.proper-test`.
- Group theory: none named.
- Sources: #675 (2), #705 (4).
- Plan: stop.

#### 3.6 Which Gaussian integers are units, and how many generators does a Gaussian ideal have?

A norm finds all inverses. The Bézout calculation of a residue inverse is the contrast.

- Atoms: `ring.residues.gaussian-units`, `ring.factors.gaussian-class`.
- Group theory: The units form a cyclic group of order $4$, and the generators of a nonzero ideal are one orbit under it.
- Sources: #641 (3), #672 (2).
- Plan: two-notions.

#### 3.7 Why do two sums of two squares multiply to a third?

One proof uses the complex modulus and the other an expansion in integer coordinates.

- Atoms: `ring.quadratic.norm`, `ring.residues.gaussian-norm`.
- Group theory: none named.
- Sources: #670 (1).
- Plan: two-notions, as the tool; two-squares (tangent).

#### 3.8 Why does principality make irreducibles prime?

One proof uses maximality and another uses uniqueness. The opposite direction needs only a domain, and has a proof by the product test and one through the prime ideal.

- Atoms: `ring.factors.pid-prime`, `ring.content.ufd`, `ring.factors.prime-is-irreducible`.
- Group theory: none named.
- Sources: #672 (3).
- Plan: principal.

#### 3.9 What prevents $3$ from being prime in a quadratic ring where every nonzero nonunit still factors?

The norm supplies the descent that gives factorisations and the obstruction that spoils uniqueness.

- Atoms: `ring.factors.four-atoms`, `ring.factors.false-converse.witness`, `ring.factors.quadratic-descent`.
- Group theory: none named.
- Sources: #672 (4), #679 (2).
- Plan: two-notions, stop.

#### 3.10 How does a chain of principal ideals constrain divisors, and how far does unique factorisation control ideals?

In a principal ideal domain a single generator suffices. The capture of finitely many generators works without principality. An irreducible need not generate a maximal ideal.

- Atoms: `ring.factors.pid-chain`, `ring.factors.proper-divisors`, `ring.factors.principal-chain`, `ring.factors.false-maximal.witness`.
- Group theory: none named.
- Sources: #669 (1, 3).
- Plan: stop, principal.

#### 3.11 Where does choice enter the existence of a factorisation?

The proof chooses a proper factor again and again. The route through greatest common divisors is the alternative for uniqueness.

- Atoms: `ring.factors.pid-unique`, `ring.factors.factor-criteria`.
- Group theory: The construction resembles the repeated enlargement of a subgroup.
- Sources: #669 (2).
- Plan: stop.

#### 3.12 What bounds the length of a splitting process?

Matching the factors of two given factorisations does not by itself show that a factorisation exists.

- Atoms: `x.ring.factors.splitting.solution`, `ring.factors.principal-chain`.
- Group theory: none named.
- Sources: #679 (5).
- Plan: stop.

#### 3.13 How can a nonunit keep splitting for ever, whatever factors are chosen?

Two rings do it: complex polynomials with nonnegative rational exponents, where this holds for every nonzero nonunit, and a tower in which each generator is the square of the next, where it holds for the nonunit divisors of the first generator. The tower also needs the proof that its quotient is a domain.

- Atoms: `ring.factors.square-tower`, `ring.factors.clear`, `ring.factors.quartic`, `ring.factors.no-atoms`.
- Group theory: none named.
- Sources: #669 (4), #672 (5).
- Plan: stop, for the first ring; the tower is not in the plan.

#### 3.14 What survives when units move between factors?

- Atoms: `ring.factors.redistribute`, `ring.factors.collect`, `ring.factors.signed-powers`.
- Group theory: Sign classes of integers under divisibility. Atoms: `grp.order.eg-preorders-on-groups`.
- Sources: #679 (1).
- Plan: unique.

#### 3.15 Can a prime be removed one copy at a time?

One argument uses uniqueness of the lists of factors, and the other uses primality and cancellation.

- Atoms: `ring.factors.exponent-order`, `x.ring.factors.exponents.solution`.
- Group theory: none named.
- Sources: #679 (3).
- Plan: unique.

#### 3.16 Why do minima and maxima of exponents control divisibility?

In a domain with unique factorisation this gives greatest common divisors and least common multiples of finite families, and the content of a polynomial over the fraction field. The route by principal ideals assumes more and allows infinite families.

- Atoms: `ring.factors.exponent-gcd`, `ring.factors.exponent-lcm`, `ring.content.fraction-extrema`, `ring.content.realize`, `ring.content.class`, `ring.content.agreement`.
- Group theory: The divisors of an integer as vectors of exponents. The classes up to units are familiar from quotients of groups. Atoms: `grp.order.eg-divisors-as-exponent-vectors`.
- Sources: #679 (4), #685 (3).
- Plan: unique; the use for fractions in polynomials.

#### 3.17 Which of the implications from Euclidean to principal to unique factorisation can be reversed?

For each converse #709 asks for the first implication that fails and the example that separates the classes. The chain, the prime test and the test by greatest common divisors separate existence from uniqueness.

- Atoms: `ring.euclid.domain-chain`, `ring.content.ufd`.
- Group theory: none named.
- Sources: #680 (4), #709 (1).
- Plan: principal, polynomials and euclid (tangent).

#### 3.18 What has to be true of a maximal nonprincipal ideal?

If such ideals must be prime, then testing prime ideals is enough for principality.

- Atoms: `ring.gcd.max-counterexample`, `ring.gcd.prime-criterion`.
- Group theory: Zorn's lemma for families of sets supplies such an ideal. Atoms: `grp.order.zorn-for-set-families`.
- Sources: #673 (4).
- Plan: not in the plan.

#### 3.19 Where do primes live when fractions are units?

The exponents of a prime become signed. This extends the count of factors from the domain to its fraction field.

- Atoms: `ring.content.field-primes`, `ring.content.fraction`, `ring.content.expansion`, `ring.content.false-count`.
- Group theory: none named.
- Sources: #685 (1).
- Plan: polynomials.

#### 3.20 When can a factor be moved through a denominator?

A scalar is extracted before Gauss's lemma is applied. The direct proof that contents scale works with arbitrary nonzero scalars, while the route by prime powers must treat units and zero separately.

- Atoms: `ring.content.integral`, `ring.content.membership`, `ring.content.primitive-part`, `ring.content.division`, `ring.content.homogeneity`, `ring.content.integer-example`, `ring.content.rational-example`, `ring.content.gauss-ufd`, `ring.content.multiply`, `ring.content.descend`, `ring.content.shift`, `ring.content.shift-example`.
- Group theory: none named.
- Sources: #685 (4, 5), #686 (1).
- Plan: polynomials.

#### 3.21 How can one polynomial be irreducible over a ring and reducible over another?

Units and degree have to be separated: the constant $2$ is a unit over the rationals and not over the integers.

- Atoms: `ring.content.twice-line`, `ring.content.twice-square`, `ring.content.degreewise`, `ring.content.criterion`.
- Group theory: none named.
- Sources: #686 (2).
- Plan: polynomials.

#### 3.22 Why does adjoining an indeterminate preserve unique factorisation?

Prime constants are treated by content, or by reduction modulo a prime. Polynomials of positive degree need divisibility over a field.

- Atoms: `ring.content.irreducibles`, `ring.content.prime-constant`, `ring.content.prime-polynomial`, `ring.content.inheritance`, `ring.content.gauss-ufd`.
- Group theory: none named.
- Sources: #686 (4).
- Plan: polynomials.

#### 3.23 When does a prime number remain prime in the Gaussian integers, and why do the two factors above $2$ agree up to a unit?

One proof uses unique factorisation of Gaussian integers. The other uses polynomial arithmetic over a field and quotient maps.

- Atoms: `ring.gauss.split`, `ring.gauss.polynomial-test`, `ring.gauss.conjugate`, `x.ring.gauss.thirty.solution`.
- Group theory: none named.
- Sources: #678 (1, 4).
- Plan: two-squares (tangent), order (connection).

#### 3.24 How does a factorial produce two squares?

- Atoms: `ring.gauss.half-factorial`, `ring.gauss.root-product`, `ring.gauss.fermat`.
- Group theory: Wilson's theorem, proved in group theory by pairing each element with its inverse.
- Sources: #678 (2).
- Plan: two-squares (tangent).

#### 3.25 How can a lattice point reveal that a Gaussian integer is prime?

The test on the axes differs from the test off them.

- Atoms: `ring.gauss.axes`, `ring.gauss.off-axis`.
- Group theory: none named.
- Sources: #678 (3).
- Plan: two-squares (tangent).

#### 3.26 Why does a denominator of $2$ lead to a congruence modulo $4$?

One proof uses only the equation of the generator, and the other needs rational independence.

- Atoms: `ring.quadratic.integers`, `ring.quadratic.halves`.
- Group theory: none named.
- Sources: #666 (5).
- Plan: not in the plan.

### 4. What do greatest common divisors know, and when do they exist?

In the integers a greatest common divisor exists, is a combination, and scales. Over a general domain these are three different properties. The plan sets this theory aside as a tangent of "factorisation" and gives it no development.

#### 4.1 Which greatest common divisor should be chosen when it is determined only up to a unit?

The integers choose a positive one, and polynomials over a field a monic one. The zero polynomial needs its own convention.

- Atoms: `ring.gcd.classes`, `ring.gcd.twelve`, `ring.poly.gcd-convention`, `ring.poly.zero-monic.witness`, `ring.poly.monic-gcd`.
- Group theory: The lattice of subgroups of the integers, where the subgroup makes the choice unnecessary. Atoms: `grp.foundations.lattice-of-z`, `grp.homs.eg-gcd-and-lcm`.
- Sources: #668 (1), #684 (1).
- Plan: not in the plan.

#### 4.2 Can two elements share only units and still fail a Bézout identity?

The answer is yes in polynomials with integer coefficients and no in a principal ideal domain, where the test by common divisors and comaximality agree.

- Atoms: `ring.gcd.false-bezout.witness`, `ring.divisibility.coprime`, `ring.gcd.pid-bezout`, `x.ring.gcd.coprime-ideals`.
- Group theory: none named.
- Sources: #668 (2), #673 (2).
- Plan: principal, ideals.

#### 4.3 Why does scaling create new common divisors but not new common multiples?

Every common multiple of the scaled family has the scalar as a factor. A common divisor may take part of its factors from the scalar, and integer Bézout coefficients exclude this only where they exist.

- Atoms: `ring.gcd.integer-products`, `ring.gcd.quadratic`, `ring.gcd.scaled-example`, `ring.gcd.multiples`, `ring.gcd.scale-lcm`, `ring.gcd.scale`, `ring.gcd.zero`.
- Group theory: none named.
- Sources: #668 (3, 4).
- Plan: not in the plan.

#### 4.4 When does a least common multiple exist, and why does a condition on every pair help?

A least element among bounded multiples can stop being least when all multiples are allowed. The second greatest common divisor in the proof depends on the competing multiple.

- Atoms: `ring.gcd.restricted`, `ring.gcd.least`, `ring.gcd.even-linear`, `ring.gcd.all-pairs`.
- Group theory: none named.
- Sources: #674 (2, 3).
- Plan: not in the plan.

#### 4.5 Can the identity "greatest common divisor times least common multiple is the product" survive a change of representatives?

The direct argument permits zero. Division needs nonzero inputs, and the group argument uses positive integers.

- Atoms: `ring.gcd.product`, `ring.gcd.paired-extrema`.
- Group theory: The subgroup proof for $\gcd$ and $\operatorname{lcm}$. Atoms: `grp.homs.eg-gcd-and-lcm`.
- Sources: #674 (4).
- Plan: not in the plan.

#### 4.6 When do complementary divisors exchange, and turn a greatest common divisor into a least common multiple?

Cancellation of a nonzero entry is what makes the exchange reversible.

- Atoms: `ring.divisibility.duality`, `ring.divisibility.false-zero.witness`, `ring.gcd.duality`, `ring.divisibility.cofactor`.
- Group theory: An order-reversing bijection of the divisors. Atoms: `grp.order.eg-order-reversing-bijections`.
- Sources: #643 (2), #674 (1), #701 (3).
- Plan: not in the plan.

#### 4.7 Which failures of factorisation preclude greatest common divisors?

A numerical norm gives the obstruction by square residues. The general obstruction, from two incompatible factorisations of one element, needs no norm. Existence of factorisations is a further requirement.

- Atoms: `ring.gcd.incompatible`, `ring.gcd.twenty-one`, `ring.gcd.euler`, `ring.gcd.primality`, `ring.euclid.false-factorisation-gcd.witness`.
- Group theory: none named.
- Sources: #674 (5), #675 (5).
- Plan: ideals, for the example $21$; otherwise not in the plan.

#### 4.8 How much information does a greatest common divisor preserve?

A finite family is reduced one entry at a time, and the reduced pair is tested by cancellation.

- Atoms: `ring.gcd.finite`, `ring.gcd.reduce`.
- Group theory: none named.
- Sources: #668 (5).
- Plan: not in the plan.

#### 4.9 What survives of the subgroup lattice of the integers in a principal ideal domain?

- Atoms: `ring.gcd.pid-finite`.
- Group theory: The finite reduction for subgroups of the integers is the model. Atoms: `grp.foundations.lattice-of-z`, `grp.foundations.subgroups-of-z.proof-gcd-of-the-members`.
- Sources: #673 (1).
- Plan: principal.

#### 4.10 Why do arbitrary least common multiples exist in a principal ideal domain?

The argument by intersection needs principality for that whole ideal. The argument two entries at a time needs only greatest common divisors of pairs.

- Atoms: `ring.gcd.pid-lcm`.
- Group theory: none named.
- Sources: #673 (5).
- Plan: not in the plan.

#### 4.11 How many ways can a greatest common divisor be written as a combination?

The coefficients form one solution plus the multiples of a fixed step.

- Atoms: `ring.divisibility.coefficients`, `x.ring.gcd.linear`.
- Group theory: The solutions are a coset of the solutions of the homogeneous equation; the subgroup lattice describes the values attained.
- Sources: #643 (3), #673 (3).
- Plan: not in the plan.

#### 4.12 What can change in a reduced fraction?

The exponents do not depend on the name. Two reduced names differ by one unit acting on both entries, which uses the divisor property of coprime elements.

- Atoms: `x.ring.content.names.solution`, `ring.content.reduced`, `x.ring.content.reduced-names.solution`, `ring.content.false-lowest`.
- Group theory: The unit group acts on pairs by simultaneous multiplication.
- Sources: #685 (2), #686 (5).
- Plan: not in the plan.

### 5. What does division with remainder give, and how much of the norm matters?

Division is the usual reason for principal ideals. At stake is what the numbers of a norm do beyond ordering the elements, and what remains true when division fails. In the plan division is a hypothesis of the development "principal", and the ring of discriminant $-19$ is a tangent.

#### 5.1 Why does a least element generate an ideal?

The proof needs only division and the ordering of the natural numbers. For polynomials it needs invertible leading coefficients. In the Gaussian integers the least element is a shortest vector, and the generator then controls factorisation.

- Atoms: `ring.divisibility.combinations.proof`, `ring.chains.integers`, `ring.ideals.degree-norm`, `ring.euclid.generator`, `ring.quadratic.gaussian-principal`, `ring.quadratic.gaussian-unique`.
- Group theory: The least positive element of a subgroup of the integers. One proof there goes through the classification of subgroups, the other only through well-ordering. The technique is `tech.take-least-exponent-and-divide`. Atoms: `grp.foundations.eg-generated-subgroups-of-z`.
- Sources: #643 (1), #654 (1), #670 (4), #675 (1).
- Plan: principal.

#### 5.2 When are the quotient and the remainder unique?

The existence of a division is not a canonical choice of remainder. Uniqueness is tied to a bound on the value of a sum, and for polynomials only degrees are compared.

- Atoms: `ring.euclid.sum-bound`, `ring.euclid.degree-division`, `ring.euclid.remainders`, `ring.euclid.integer-division`.
- Group theory: none named.
- Sources: #676 (2), #677 (1).
- Plan: not in the plan.

#### 5.3 How many remainders must a divisor allow?

Universal side divisors allow only zero and units as remainders.

- Atoms: `ring.euclid.side-integers`, `ring.euclid.side-linear`.
- Group theory: none named.
- Sources: #676 (1).
- Plan: euclid (tangent).

#### 5.4 What does division by constants tell about the coefficient ring?

Division by every nonzero polynomial is possible exactly over a division ring, and unique factorisation of the coefficients is no substitute.

- Atoms: `ring.poly.full`, `ring.poly.false-double`, `ring.poly.false-ufd-division`, `ring.poly.papers`.
- Group theory: none named.
- Sources: #682 (2).
- Plan: reduce, for the failing cases.

#### 5.5 How far can a point lie from a lattice, and when does the failure of rounding matter?

Rounding gives the positive proof and parity alone excludes larger weights. A failure of the nearest integer is not a failure of every norm.

- Atoms: `ring.quadratic.lattice`, `ring.quadratic.obstruction`, `ring.quadratic.division`, `ring.euclid.norm`, `ring.euclid.nineteen-principal`.
- Group theory: none named.
- Sources: #670 (2, 3), #680 (3).
- Plan: euclid (tangent).

#### 5.6 How can a norm prove principality without providing division?

One proof uses a chosen size, and the other excludes every candidate for a norm by testing dividends. An almost Euclidean pair exists exactly when the domain is principal, and the converse counts factors.

- Atoms: `ring.euclid.norm`, `ring.euclid.almost`, `ring.euclid.almost-iff-principal`, `ring.euclid.nineteen-principal`, `ring.euclid.nineteen-obstruction`.
- Group theory: Only the well-ordering of the natural numbers, which group theory uses too. Atoms: `grp.order.eg-well-ordering-of-n`.
- Sources: #680 (1, 2).
- Plan: euclid (tangent).

#### 5.7 How much of a norm is just order?

An increasing change of scale keeps the valid divisions. A real norm can be replaced by a natural one when lower segments are finite, and a dense set of values resists this. The degree and its exponential have the same divisions.

- Atoms: `ring.euclid.compose`, `ring.euclid.scales`, `ring.euclid.prescribe`, `ring.euclid.hahn`, `ring.euclid.rounding`, `ring.euclid.discretise`, `ring.euclid.polynomials`.
- Group theory: none named.
- Sources: #677 (2, 4, 5).
- Plan: not in the plan.

#### 5.8 Can multiplication repair a division?

Minimising over the nonzero multiples of an element restores monotonicity. The proof that an ideal has a generator minimises over the ideal instead.

- Atoms: `ring.euclid.repair`.
- Group theory: `grp.order.eg-well-ordering-of-n`.
- Sources: #677 (3).
- Plan: not in the plan.

#### 5.9 Can one table give both a greatest common divisor and a combination?

The rows can be read forwards for the coefficients and backwards for the divisor.

- Atoms: `ring.euclid.algorithm`, `ring.euclid.coefficients`, `x.ring.euclid.small-table`.
- Group theory: Column operations on integer matrices, as in the diagonal form of a relation matrix (`tech.diagonalise-the-relation-matrix`).
- Sources: #675 (3).
- Plan: principal.

#### 5.10 When do the units together with zero form a field?

The multiplicative group alone does not account for addition. When division is unique, a comparison of norms gives closure under sums.

- Atoms: `ring.euclid.unit-field`.
- Group theory: none named.
- Sources: #676 (3).
- Plan: not in the plan.

#### 5.11 When does a ring element behave like an indeterminate, and what freedom is left in the norm?

A side divisor that is independent over the units gives an expansion of every element, and so a classification of the rings with unique division.

- Atoms: `ring.euclid.side-independent`, `ring.euclid.side-expansion`, `x.ring.euclid.rename.solution`, `ring.euclid.side-degree`, `ring.euclid.classification`.
- Group theory: none named.
- Sources: #676 (4, 5).
- Plan: not in the plan.

#### 5.12 Which rings of polynomials and of series have every ideal principal?

Series over a field do, integer polynomials do not, and a second variable always defeats it. The obstruction can be shown by an explicit ideal, by degrees one variable at a time, or from the implication that principality of polynomials forces the coefficients to be a field, which does not exhibit the ideal.

- Atoms: `ring.ideals.series-pid`, `ring.ideals.integer-polynomials`, `ring.ideals.two-variables`, `ring.ideals.polynomial-pid`, `ring.euclid.coordinate-ideal`, `ring.euclid.generator`, `ring.poly.many`, `ring.poly.integer-failure`, `ring.poly.field-failure`, `ring.poly.origin`.
- Group theory: none named.
- Sources: #654 (2, 5), #675 (4), #683 (3).
- Plan: principal, polynomials.

### 6. What do prime and maximal ideals tell about elements?

This is the question of the plan's inquiry "points". Units are the elements outside every maximal ideal and nilpotents are the elements in every prime. At stake is what these tests decide, where Zorn's lemma is used, and what a ring looks like near one prime.

#### 6.1 Which extra condition turns a product test into primality?

The whole ring satisfies every product test, so properness has to be checked by itself. The zero ideal can be tested directly, without the quotient machinery of the general criterion.

- Atoms: `ring.spec.false-improper.witness`, `ring.spec.quotient-domain`.
- Group theory: none named.
- Sources: #652 (1, 6).
- Plan: value.

#### 6.2 When is a prime ideal not maximal?

- Atoms: `ring.spec.maximal`, `ring.spec.indeterminate`.
- Group theory: none named.
- Sources: #652 (2).
- Plan: value.

#### 6.3 Which residue rings are domains, and which residues generate a maximal ideal?

The direct proof uses remainders. The alternative pulls an ideal back to a subgroup of the integers. Classifying all candidates also needs principality and factorisation of integers.

- Atoms: `ring.maximal.six`, `ring.maximal.residues`, `ring.ideals.residue-pid`.
- Group theory: The correspondence theorem for subgroups, and the criterion for units modulo $n$. Atoms: `grp.homs.correspondence`.
- Sources: #649 (4), #654 (3).
- Plan: value, units.

#### 6.4 How does a forbidden set decide which prime ideal we get?

An ideal maximal among those that avoid a multiplicative set is prime, and a larger proper ideal may still exist that meets the set.

- Atoms: `ring.maximal.separation`, `ring.maximal.false-separator.witness`, `ring.maximal.above`, `ring.spec.separation`, `ring.spec.two-uses`.
- Group theory: The chain argument is Zorn's lemma for families of sets. The technique for subgroups is `tech.maximal-with-respect-to-avoiding`. Atoms: `grp.order.zorn-for-set-families`.
- Sources: #649 (2), #657 (1).
- Plan: nilpotents.

#### 6.5 What can a product of ideals tell about a prime that contains it, or about the intersection?

- Atoms: `ring.spec.products`, `ring.spec.intersections`.
- Group theory: none named.
- Sources: #652 (3).
- Plan: not in the plan.

#### 6.6 Why do nested primes behave differently from arbitrary ones?

The intersection of a chain of primes is prime, and that of two unrelated primes need not be.

- Atoms: `ring.spec.chain`, `ring.spec.false-intersection.witness`, `ring.spec.powers`.
- Group theory: none named.
- Sources: #652 (4).
- Plan: not in the plan.

#### 6.7 How does a prime ideal move through a homomorphism?

- Atoms: `x.ring.spec.preimage.solution`, `x.ring.spec.transport.solution`.
- Group theory: The preimage of a subgroup is a subgroup; the product test is the extra step.
- Sources: #652 (5).
- Plan: value.

#### 6.8 What information survives every prime test?

- Atoms: `ring.spec.powers`, `ring.spec.radical`, `ring.nilradical.quotient`.
- Group theory: none named.
- Sources: #657 (2).
- Plan: nilpotents.

#### 6.9 Why do nilpotents form an ideal?

The intersection argument uses separation by primes. The direct argument uses only commuting factors and a binomial expansion.

- Atoms: `x.ring.nilradical.ideal.solution`.
- Group theory: Sums of commuting nilpotent endomorphisms of a group (`tech.expand-a-power-of-a-sum-of-commuting-nilpotents`).
- Sources: #657 (3).
- Plan: nilpotents.

#### 6.10 Which primes cover the zero divisors?

- Atoms: `x.ring.nilradical.divisors.solution`, `ring.divisors.roman`, `ring.spec.separation`.
- Group theory: none named.
- Sources: #657 (5).
- Plan: not in the plan.

#### 6.11 How can one test for units detect every maximal ideal at once?

- Atoms: `ring.jacobson.units`.
- Group theory: none named.
- Sources: #658 (1).
- Plan: jacobson (tangent).

#### 6.12 Why can the Jacobson radical exceed the nilradical?

Formal power series give the example, and a geometric sum gives explicit inverses for nilpotent multiples.

- Atoms: `ring.jacobson.nilpotent`, `ring.jacobson.strict`, `ring.divisors.geometric-inverse`.
- Group theory: none named.
- Sources: #658 (2).
- Plan: nilpotents, jacobson (tangent).

#### 6.13 Why does dividing by the radical leave no radical?

One proof uses the correspondence of ideals. The other lifts units and applies the unit test twice.

- Atoms: `ring.jacobson.quotient`, `ring.jacobson.lift-unit`.
- Group theory: The correspondence is parallel to that of subgroups.
- Sources: #658 (3).
- Plan: jacobson (tangent).

#### 6.14 When do the nonunits form an ideal?

A sum of two nonunits that is a unit is the obstruction, and its absence is the local case.

- Atoms: `ring.maximal.nonunits`, `ring.maximal.false-partition.witness`, `ring.local.criteria.proof`, `ring.units.sums`, `ring.local.nonunits`.
- Group theory: none named.
- Sources: #649 (3), #651 (1), #703 (4).
- Plan: units, near.

#### 6.15 What fails for maximal ideals without an identity?

- Atoms: `ring.ideals.nonunital-generator`, `ring.ideals.even-maximal`, `ring.ideals.no-maximal`.
- Group theory: The additive group of the rationals has no maximal subgroup. Atoms: `grp.foundations.q-no-maximal-subgroup`.
- Sources: #654 (4).
- Plan: units.

#### 6.16 Why does parity decide invertibility for fractions with odd denominator?

The additive quotient by the fractions with even numerator is connected with a multiplicative map.

- Atoms: `x.ring.quotient.fractions.solution`, `x.ring.local.odd-denominators.solution`.
- Group theory: none named.
- Sources: #648 (5), #651 (4).
- Plan: near.

#### 6.17 What survives after reducing modulo a prime power?

In the commutative case one maximal ideal survives. Matrices over the field of two elements show that commutativity is used.

- Atoms: `ring.local.prime-power`, `ring.quotient.maximal-power`, `ring.quotient.false-local.witness`.
- Group theory: none named.
- Sources: #651 (3), #663 (4).
- Plan: finite (splitting).

#### 6.18 Why does a prime ideal give a local ring?

The model inside a fraction field needs a domain, and the general construction by classes does not.

- Atoms: `ring.spec.prime`, `ring.localisation.prime`.
- Group theory: none named.
- Sources: #671 (4).
- Plan: near.

#### 6.19 Why can a function have an inverse as a germ without a global reciprocal?

- Atoms: `ring.local.germs.proof`, `ring.seq.interval`, `ring.seq.germs`, `ring.local.germs`.
- Group theory: none named.
- Sources: #651 (2), #702 (4).
- Plan: near.

### 7. When can multiplication by an element be undone?

A unit can be undone, a zero divisor cannot, and in an infinite ring many elements are neither. At stake is what cancellation tests, how sides matter, and when finiteness or nilpotence gives an inverse. No inquiry of the plan has this as its question, although its developments assume parts of the answer.

#### 7.1 When does cancellation detect a domain, and what changes if zero counts as a zero divisor?

Properness of the ring must be tested apart, and the two conventions for zero divisors give different statements at zero.

- Atoms: `ring.quadratic.cancellation`, `x.ring.quadratic.prime.solution`, `ring.divisors.aluffi`, `ring.divisors.roman`, `ring.divisors.repair`, `ring.divisors.regular-test`.
- Group theory: none named.
- Sources: #666 (1), #704 (1).
- Plan: not in the plan.

#### 7.2 When does a failed inverse produce an annihilator?

In a finite ring this comes from counting an injective self-map. In an Artinian ring it comes from stabilising the powers of a principal ideal. In an infinite ring injectivity and surjectivity separate.

- Atoms: `ring.residues.annihilator`, `ring.residues.dichotomy`, `x.ring.residues.outside`, `ring.artinian.partition`.
- Group theory: none named.
- Sources: #641 (1, 4), #695 (1).
- Plan: finite (splitting) assumes the finite case; the question is not in the plan.

#### 7.3 Why do finite domains have inverses, and which finite set is permuted?

The ring proof permutes the whole ring. The group theorem permutes the nonzero elements, and first needs their closure under products.

- Atoms: `ring.residues.finite-domain.comparison`.
- Group theory: A finite cancellative monoid is a group. Atoms: `grp.foundations.finite-cancellative-monoid`, `grp.order.finite-injective-iff-surjective`.
- Sources: #641 (2), #666 (2).
- Plan: not in the plan.

#### 7.4 When does a slash denote an element of the original ring?

Exact division needs a nonzero divisor and the absence of zero divisors. Modulo an even number two inputs can have the same double.

- Atoms: `ring.divisibility.exact`, `ring.divisibility.unique`, `ring.quadratic.false-zero-quotient.witness`, `ring.forced.pairs`, `ring.divisibility.false-unique.witness`.
- Group theory: Solving an equation in a group always succeeds, and uniquely. Atoms: `grp.foundations.cancellation-solve-right`.
- Sources: #666 (4), #701 (1, 2).
- Plan: not in the plan; invert assumes it.

#### 7.5 Why is a single test at the identity enough to recognise a unit?

The test by a Euclidean norm needs more structure.

- Atoms: `ring.divisibility.unit`, `ring.ideals.unit`.
- Group theory: none named.
- Sources: #701 (4).
- Plan: kill.

#### 7.6 Can a nonunit act like a unit?

- Atoms: `ring.divisibility.two-multipliers`, `ring.divisibility.false-multiplier.witness`.
- Group theory: none named.
- Sources: #705 (3).
- Plan: not in the plan.

#### 7.7 When does a unit product force unit factors?

The result for monoids uses no addition. The arguments by difference and correction need subtraction and distributivity.

- Atoms: `ring.units.product`, `ring.units.commutative`, `ring.units.mixed`, `ring.units.false-product`.
- Group theory: The units of a monoid form a group.
- Sources: #703 (1, 5).
- Plan: not in the plan.

#### 7.8 How does a second right inverse detect a zero divisor?

- Atoms: `ring.units.left-divisor`, `x.ring.units.difference`.
- Group theory: none named.
- Sources: #703 (3).
- Plan: not in the plan.

#### 7.9 What is lost when a shift drops a coordinate, and why does dimension matter for tests by sides?

In finite dimension the one-sided tests agree. The two shifts on sequences separate them. The column example and the shifts use different spaces and the same order of composition.

- Atoms: `ring.seq.ambient`, `ring.seq.shifts`, `ring.units.superdiagonal`, `x.ring.units.first-row`, `ring.units.false-product.witness`, `ring.divisors.shift`, `ring.divisors.singular`.
- Group theory: The invertible matrices act regularly on ordered bases. Atoms: `grp.linear.regular-action-on-bases`.
- Sources: #702 (3), #703 (2), #704 (2).
- Plan: not in the plan.

#### 7.10 How can parity in one corner prevent cancellation?

The full matrix calculation can be compared with testing only a pure corner.

- Atoms: `ring.residues.classes`, `ring.divisors.mixed`, `ring.divisors.mixed-sides`.
- Group theory: none named.
- Sources: #704 (3).
- Plan: not in the plan.

#### 7.11 How far can a unit be moved by a nilpotent, and when does a finite geometric sum invert?

One proof avoids primes and the other uses a geometric sum. The sum needs only that the two elements commute, and no convergence.

- Atoms: `ring.divisors.geometric-inverse.proof`, `x.ring.nilradical.sum.solution`, `ring.nilradical.jacobson`.
- Group theory: none named.
- Sources: #639 (1), #657 (4).
- Plan: finite (splitting) and nilpotents (points) assume it.

#### 7.12 What controls the inverse of a formal series, and why can it need infinitely many coefficients?

The recursive route solves a triangular system. The geometric route needs an estimate of order and a locally finite sum in each degree.

- Atoms: `ring.content.units`, `ring.seq.series.unit`, `x.ring.local.series.solution`.
- Group theory: none named.
- Sources: #640 (1), #651 (5).
- Plan: not in the plan.

#### 7.13 When does degree detect the units of a polynomial ring?

Over a domain leading terms multiply. A square-zero coefficient, or a coefficient modulo $4$, gives a nonconstant unit.

- Atoms: `ring.seq.leading-product`, `x.ring.seq.matrix-inverse.solution`, `ring.seq.false-constant`, `ring.seq.false-constant.witness`, `ring.poly.product-degree`, `ring.content.units.proof`, `ring.poly.involution`.
- Group theory: none named.
- Sources: #640 (2), #683 (2).
- Plan: not in the plan.

#### 7.14 How far can a nonzero matrix entry travel under multiplication?

- Atoms: `x.ring.divisors.triangular.solution`.
- Group theory: The level calculation behind the unitriangular groups. Atoms: `grp.linear.superdiagonal-filtration`.
- Sources: #639 (2).
- Plan: not in the plan.

#### 7.15 How can a nonzero ring have no nonzero products?

- Atoms: `ring.isolated-entry`, `x.ring.zero-multiplication.solution`.
- Group theory: none named.
- Sources: #642 (4).
- Plan: not in the plan.

#### 7.16 Can two powers determine a nonunit?

In a domain two coprime exponents suffice. The group argument allows negative exponents and the ring argument cannot.

- Atoms: `x.ring.quadratic.powers.solution`, `ring.divisibility.coprime`.
- Group theory: The same exercise for groups. Atoms: `x.grp.foundations.exponents.04`.
- Sources: #666 (3).
- Plan: not in the plan.

### 8. Which theorems on groups hold for rings without new work?

The additive half of ring theory is a theorem about abelian groups. At stake is where multiplication, absorption or the identity asks for something more. The plan proposes one connection, "ring-case", for the isomorphism theorems, and gives the question no inquiry.

#### 8.1 How does a kernel remember multiplication, and which substructures can be divided out?

- Atoms: `ring.ideals.kernel.proof`, `ring.poly.quotients`, `ring.ideals.unit`.
- Group theory: Normal subgroups as kernels, and congruences on a group. Atoms: `grp.order.congruence-on-group`.
- Sources: #647 (3), #683 (1).
- Plan: kill, ring-case (connection).

#### 8.2 Why do images of ideals need a surjection while preimages do not?

Lifting a multiplier is contrasted with applying a map to it.

- Atoms: `ring.maps.image-ideal`, `ring.maps.false-image.witness`, `ring.maps.preimage-ideal`.
- Group theory: The tests for the image and the preimage of a subgroup, which need no surjection.
- Sources: #661 (1).
- Plan: ring-case (connection).

#### 8.3 Which additive subgroups between an ideal and the ring lift to subrings or ideals?

Closure under products and absorption are the two extra tests. The direct proof about order needs only representatives, and the proof by restriction starts from an order isomorphism for groups.

- Atoms: `ring.quotient.over`, `ring.quotient.additive`, `ring.quotient.membership`, `ring.quotient.subrings`, `ring.quotient.ideals`, `ring.quotient.correspondence-picture`, `x.ring.quotient.order.solution`.
- Group theory: The correspondence theorem and its order isomorphism. Atoms: `grp.order.correspondence-lattice-isomorphism`.
- Sources: #648 (2), #663 (1, 2).
- Plan: ring-case (connection).

#### 8.4 What do the second and third isomorphism theorems need beyond the group theorems?

The group proofs handle the additive kernel. The ring maps must also preserve products and the identity.

- Atoms: `ring.maps.subring-sum`, `ring.maps.second`, `ring.maps.quotient-ideal`, `ring.maps.third`.
- Group theory: `grp.homs.second-isomorphism`, `grp.homs.third-isomorphism`.
- Sources: #665 (2, 4).
- Plan: ring-case (connection).

#### 8.5 Does reduction commute with forming matrices?

A proof by representatives can be compared with one that identifies the kernel of entrywise reduction.

- Atoms: `x.ring.ideals.matrix-quotient.solution`.
- Group theory: none named.
- Sources: #656 (4).
- Plan: not in the plan.

#### 8.6 Can one matrix entry determine a whole ideal, and can a simple ring fail to be a field?

Multiplying by matrix units moves the entry anywhere. The commutative criterion for fields does not extend.

- Atoms: `x.ring.ideals.matrix-lattice.solution`, `ring.ideals.simple-matrices`.
- Group theory: none named.
- Sources: #656 (3, 5).
- Plan: kill, idempotent.

#### 8.7 Which identity belongs to a subring or an ideal that has its own?

A corner has an identity different from that of the ring. The convention that a subring contains the identity of the ring excludes proper ideals.

- Atoms: `ring.maps.corner`, `ring.seq.axis`, `ring.seq.shared.witness`, `x.ring.ideals.without-one.solution`, `ring.ideals.unit`, `ring.maps.quotient-identities`, `ring.maps.false-no-identity.witness`.
- Group theory: none named.
- Sources: #644 (1), #647 (2), #665 (3).
- Plan: idempotent, for the factors.

#### 8.8 What forces a one-sided identity to act on both sides?

A ring can have infinitely many right identities and no left one. Uniqueness repairs this by adding a difference. Another repair needs left inverses and a nontrivial ring.

- Atoms: `ring.equal-columns.right-identities`, `x.ring.equal-columns.solution`, `x.ring.unique-left-identity.repair`, `x.ring.unique-left-identity.solution`, `x.ring.right-unit-left-inverses.solution`.
- Group theory: For groups, a one-sided identity with inverses on the same side is enough.
- Sources: #642 (1, 3).
- Plan: not in the plan.

#### 8.9 Why must a ring map preserve the identity by decree?

- Atoms: `ring.maps.identity`, `ring.maps.false-identity`, `ring.maps.corner-map`.
- Group theory: For groups the identity is preserved because it can be cancelled.
- Sources: #706 (1).
- Plan: not in the plan.

#### 8.10 How do the additive and the multiplicative laws of a ring differ as group laws?

One can negate a multiple without inverting the element. Removing zero from a field leaves a group.

- Atoms: `ring.multiples-and-powers`, `ring.witt.units`, `ring.divisors.field-group`.
- Group theory: The units of a monoid. Atoms: `grp.foundations.units-of-a-monoid`.
- Sources: #642 (2), #704 (4).
- Plan: not in the plan.

#### 8.11 What does the identity determine about the whole ring?

The subring generated by nothing is the image of the integers, and its size is the characteristic when that is positive. The order of the identity needs a convention when it is infinite.

- Atoms: `ring.maps.empty-generators`, `x.ring.maps.integer-subrings`, `ring.characteristic.multiples`, `ring.characteristic`, `ring.characteristic.divisibility.proof`.
- Group theory: The order of an element and the least exponent that divides. Atoms: `grp.foundations.order-of-element.proof-divide-by-the-least-exponent`.
- Sources: #644 (3), #645 (1, 2).
- Plan: not in the plan.

#### 8.12 Which positive characteristics can occur in a domain?

- Atoms: `ring.characteristic.domain`, `ring.characteristic.values`.
- Group theory: none named.
- Sources: #645 (3).
- Plan: not in the plan.

#### 8.13 Which operations on functions and maps give a ring, and when do two maps commute?

Pointwise multiplication works on all functions. Composition distributes on one side only, unless the maps are additive.

- Atoms: `ring.divisors.functions`, `ring.seq.composition.witness`, `ring.seq.endomorphisms`, `ring.seq.endomorphisms.examples`.
- Group theory: The group of functions into a group, and the endomorphisms of an abelian group. Atoms: `grp.products.family-product-group-laws`, `x.grp.series.fitting-lemma.10`.
- Sources: #702 (1, 2).
- Plan: not in the plan.

#### 8.14 How can a set be an element of a ring?

Associativity of the sum can be proved by parity directly or carried over from indicator functions. The second way needs a value group with two elements.

- Atoms: `ring.seq.subsets`.
- Group theory: The group of subsets under symmetric difference. Atoms: `grp.foundations.eg-symmetric-difference`.
- Sources: #702 (5).
- Plan: not in the plan.

#### 8.15 What changes when finite support is dropped?

The additive group changes from a direct sum to a product, and multiplication still uses finite sums in each degree.

- Atoms: `ring.seq.series`.
- Group theory: Direct sums and direct products of infinitely many groups. Atoms: `grp.products.eg-polynomials-and-power-series`.
- Sources: #640 (3).
- Plan: not in the plan.

#### 8.16 Which operations on matrices are ring maps?

Testing the trace on the identity suffices over the reals. Two entries off the diagonal work in every characteristic.

- Atoms: `x.ring.maps.scalar`, `x.ring.maps.determinant`, `x.ring.maps.trace`.
- Group theory: none named.
- Sources: #706 (4).
- Plan: not in the plan.

#### 8.17 Can the units alone distinguish two polynomial rings?

The count needs three real constants and the classification of units over the integers.

- Atoms: `ring.maps.inverse`, `ring.maps.units`, `x.ring.maps.polynomial-rings`.
- Group theory: Isomorphic rings have isomorphic groups of units; the technique is `tech.distinguish-by-an-invariant`.
- Sources: #706 (5).
- Plan: not in the plan.

### 9. What do values and roots tell about a polynomial?

A polynomial is a list of coefficients, and it also defines a function and a set of roots. At stake is how much of the first can be recovered from the others, and in which field the roots are found. The plan uses roots in "root" and "field" and leaves splitting fields and multiple roots to tangents.

#### 9.1 Can functions distinguish two formal polynomials?

- Atoms: `ring.poly.equality`, `ring.poly.false-evaluation.witness`, `ring.poly.identity`.
- Group theory: none named.
- Sources: #681 (1).
- Plan: not in the plan.

#### 9.2 How many test points suffice in several variables, and must they form a field?

One proof of the case of a subfield uses a basis and the identity over the smaller field. The other needs only an injective image and the theorem on grids over the larger field.

- Atoms: `ring.poly.grid`, `ring.poly.false-infinite.witness`, `x.ring.poly.zeros`, `ring.poly.subfield.proof`, `ring.poly.subfield.proof-grid`, `ring.poly.positive`.
- Group theory: The same count for $X^e-1$ controls finite subgroups of the units of a field. Atoms: `grp.abelian.finite-subgroup-of-field-cyclic`.
- Sources: #681 (2, 3).
- Plan: not in the plan.

#### 9.3 Which side of a root carries the factor, and why does one value prescribe a remainder?

The proof over a field telescopes powers. The ordered proof needs only division by a monic linear polynomial, and works when the coefficients do not commute.

- Atoms: `geo.vanish.factor`, `ring.interpolation.value`, `ring.poly.left-evaluation`, `ring.poly.remainder`, `geo.vanish.factor.proof`.
- Group theory: none named.
- Sources: #659 (2), #682 (1).
- Plan: reduce, interpolate (connection).

#### 9.4 Why do repetitions count, and when does a list of linear factors give all the roots?

- Atoms: `ring.poly.root-bound`, `ring.poly.too-many`, `ring.splitting.linear`, `ring.splitting.determined`, `ring.splitting.false-lists.witness`.
- Group theory: The bound on roots modulo a prime, and the convention that a list with repetitions is a multiset (`tech.keep-the-multiplicities`). Atoms: `grp.foundations.root-bound-mod-p`, `tech.polynomial-root-bound`.
- Sources: #682 (3), #688 (1).
- Plan: all-roots (tangent).

#### 9.5 How can a quadratic have four roots?

The examples are modulo $15$. The reductions modulo $3$ and $5$ can be compared with simultaneous congruences.

- Atoms: `ring.poly.quadratic-formula`, `x.ring.poly.four-solutions`, `x.ring.poly.nonunit`.
- Group theory: A finite group of units need not be cyclic when there are zero divisors. Atoms: `grp.abelian.false-finite-unit-group-of-ring-cyclic.witness`.
- Sources: #682 (4).
- Plan: count (tangent).

#### 9.6 How do zeros become ideals?

The zero multiplier shows that the prescribed value must be zero, and evaluation as a unital map gives the converse through its kernel.

- Atoms: `x.ring.ideals.evaluation.solution`, `ring.ideals.kernel`, `ring.poly.evaluation`, `geo.vanish.substitution`, `geo.vanish.dictionary`.
- Group theory: none named.
- Sources: #647 (5), #681 (4).
- Plan: value; zeros (tangent).

#### 9.7 What survives when the coefficients are enlarged?

A combination from the old field fixes the greatest common divisor, although new factors can appear. A route by minimal polynomials needs a monic normalisation and the kernel of evaluation instead.

- Atoms: `ring.poly.field-independent`, `ring.poly.real-common`, `ring.poly.coefficient-field`, `ring.poly.smallest-field`, `ring.poly.bezout`, `ring.poly.successive`, `ring.splitting.common`, `ring.splitting.irreducible`.
- Group theory: none named.
- Sources: #684 (2, 3), #687 (4).
- Plan: all-roots (tangent).

#### 9.8 How can a relation detect a common factor?

Strict bounds on the degrees replace the identity with no bounds.

- Atoms: `x.ring.poly.bounded.solution`, `ring.poly.bezout`.
- Group theory: none named.
- Sources: #684 (4).
- Plan: not in the plan.

#### 9.9 How can a repeated root be detected without finding it?

The derivative decides by a greatest common divisor over the base. For roots of unity a special identity avoids the general computation.

- Atoms: `ring.poly.coprime`, `fld.unity.separable-iff`, `ring.multiple.test`, `ring.multiple.coprime`.
- Group theory: none named.
- Sources: #684 (5), #690 (1).
- Plan: double (tangent).

#### 9.10 Can the repetitions be deleted?

In characteristic zero one divides by the greatest common divisor with the derivative. In prime characteristic the formula can lose a root, and a minimal polynomial can forbid any answer.

- Atoms: `ring.multiple.cubic`, `ring.multiple.remove`, `x.ring.multiple.simple`.
- Group theory: none named.
- Sources: #690 (5).
- Plan: double (tangent).

#### 9.11 What does an irreducible polynomial with repeated roots look like?

All roots have one order. The proof by the residual factor avoids a field that contains every root. For the quadratic case, parity of degree serves the base and the Frobenius map serves the extension.

- Atoms: `ring.multiple.descent`, `ring.multiple.largest`, `ring.multiple.order`, `fld.choices.no-square`, `ring.multiple.double`, `ring.multiple.square-depth`.
- Group theory: none named.
- Sources: #690 (2, 4).
- Plan: not in the plan.

#### 9.12 Where does finiteness of a field enter separability?

One proof uses the power identity given by the size of the field. The alternative uses that the injective Frobenius map on a finite set is onto.

- Atoms: `ring.multiple.powers`, `ring.multiple.finite`.
- Group theory: The order of the multiplicative group gives the power identity.
- Sources: #690 (3).
- Plan: not in the plan.

#### 9.13 Why do the mixed terms of a prime power disappear?

The coefficients in the middle are divisible by the prime. The case of a commuting identity matrix and a nilpotent matrix is a comparison.

- Atoms: `ring.characteristic.middle`, `ring.characteristic.additive-power`, `x.ring.characteristic.powers`.
- Group theory: The same divisibility is used inside a proof of Sylow's theorem.
- Sources: #645 (4).
- Plan: not in the plan.

#### 9.14 How does squaring recover a whole cubic splitting field?

In characteristic two the equation of the root is enough. The general theorem uses irreducibility and uniqueness of a finite field of given size.

- Atoms: `ring.splitting.binary`, `fld.finite.splits-in-multiple`, `fld.frobenius.context`.
- Group theory: none named.
- Sources: #688 (5).
- Plan: all-roots (tangent).

#### 9.15 When is an embedded copy of a field good enough?

The union of a field with a copy need not work, and renaming the complement repairs it.

- Atoms: `ring.splitting.false-union`, `ring.splitting.transport`, `ring.splitting.rename`, `ring.splitting.names`.
- Group theory: Transport of structure along a bijection, with two operations in place of one (`tech.transport-structure-along-an-isomorphism`). Atoms: `grp.foundations.transport-of-structure`.
- Sources: #687 (2).
- Plan: field.

#### 9.16 Why can finitely many polynomials be split together, and how small can the field be?

Iteration uses only that a splitting persists when the coefficients are enlarged. An argument with the product would need splitting to pass to divisors. One ambient algebraic closure is the alternative.

- Atoms: `ring.splitting.root`, `ring.splitting.one`, `ring.splitting.family`, `ring.splitting.rounds`, `ring.splitting.least`, `ring.splitting.inside`, `ring.splitting.closures`.
- Group theory: none named.
- Sources: #687 (3), #688 (2).
- Plan: all-roots (tangent).

#### 9.17 When does one root generate the whole splitting field?

One root suffices for the quadratic and fails for the cubic. For quartics of opposite sign the roots differ and the field is the same, since a ratio of roots recovers the rotation.

- Atoms: `ring.splitting.square`, `fld.cube.short.witness`, `ring.splitting.cube`, `x.ring.splitting.unity`, `ring.splitting.quartic`, `x.ring.splitting.quartics`.
- Group theory: none named.
- Sources: #688 (3, 4).
- Plan: all-roots (tangent).

#### 9.18 Why must "unequal" and "nonassociate" be distinguished before counting roots?

Unequal irreducible polynomials can differ by an invertible constant.

- Atoms: `ring.splitting.separate`, `ring.splitting.false-distinct`.
- Group theory: none named.
- Sources: #687 (5).
- Plan: not in the plan.

### 10. How is a polynomial shown to be irreducible, or its factors found?

Reduction, Eisenstein's criterion, reversal and a finite search each decide some polynomials and miss others. At stake is what each test keeps. The plan holds this material as the tangent "tests" of "factorisation".

#### 10.1 What does a change of coefficients do to a factorisation, and why must the leading term survive?

Division by a prime ideal needs no unique factorisation. #710 asks which arguments survive a change of coefficients and where a leading coefficient can disappear.

- Atoms: `ring.poly.induced`, `ring.poly.reduction`, `ring.reduction.eisenstein`, `ring.reduction.map-degree`, `ring.reduction.prime-degree`, `ring.reduction.degree`.
- Group theory: none named.
- Sources: #683 (4), #691 (1), #710 (1).
- Plan: tests (tangent); the prime quotient in polynomials.

#### 10.2 Why can reduction to a reducible monomial still prove irreducibility, and what replaces the test on the square when it fails?

The proof by ideals allows zero divisors, and the addition of degrees is used only in the argument for a primitive polynomial over a domain. When the constant term is a square of the prime, removing a linear factor first moves the contradiction to the linear coefficient.

- Atoms: `ring.reduction.eisenstein`, `ring.reduction.monomial-product`, `ring.reduction.element`, `x.ring.reduction.prime-square`.
- Group theory: none named.
- Sources: #689 (1, 5).
- Plan: tests (tangent).

#### 10.3 Which variable should carry the degree, and which part should be prime?

A binomial can have a prime coefficient in a domain or a prime exponent over a field, and the two criteria differ.

- Atoms: `ring.reduction.two-variable`, `x.ring.reduction.circle`, `ring.reduction.binomial-prime`, `fld.choices.binomial`.
- Group theory: none named.
- Sources: #689 (2, 3).
- Plan: tests (tangent).

#### 10.4 Can a change of variable rescue a test?

A shift keeps the leading term and can change the lower coefficients, while reversal exchanges the two ends. A direct proof for the quartic avoids the automorphism.

- Atoms: `ring.reduction.prime-sum`, `ring.characteristic.middle`, `ring.witt.prime`, `fld.cube.cyclotomic`, `ring.reduction.shift`, `ring.reduction.wrong-shift.witness`, `x.ring.reduction.binary-quartic.solution`, `x.ring.reduction.backward`, `ring.reduction.false-backward-integer`.
- Group theory: The multiplicative order of a root of unity describes the cyclotomic case.
- Sources: #689 (4), #691 (2), #692 (3).
- Plan: tests (tangent).

#### 10.5 How can reduction modulo every prime fail?

- Atoms: `ring.reduction.everywhere-split`, `ring.reduction.converse`.
- Group theory: The finite group of units modulo a prime is cyclic, which lets one choose a square. Atoms: `grp.abelian.finite-subgroup-of-field-cyclic`.
- Sources: #691 (3).
- Plan: tests (tangent).

#### 10.6 What does a search for roots settle for a cubic, and how many cubics have no root?

Over a field a reducible cubic has a root. Over the integers the comparison of the two end coefficients is the alternative.

- Atoms: `ring.content.cubic-test`, `ring.reduction.cubic`, `x.ring.reduction.count-cubics.solution`.
- Group theory: none named.
- Sources: #686 (3), #691 (4).
- Plan: tests (tangent).

#### 10.7 How can finitely many values find every factor?

Values, descent to integer coefficients and interpolation combine in a finite search. Divisibility must still be tested, since the search can give false candidates.

- Atoms: `ring.reduction.divisor-values`, `ring.reduction.small-factor`, `ring.reduction.kronecker`.
- Group theory: none named.
- Sources: #691 (5).
- Plan: tests (tangent), interpolate (connection).

#### 10.8 What does reversing the coefficients forget, and which factors survive it?

An initial zero is lost, so a double reversal needs a condition on the constant term. Evaluation at the inverse avoids it. The argument over a domain uses units where that over a field could use degrees.

- Atoms: `ring.reduction.reversal-laws`, `ring.reduction.false-involution`, `x.ring.reduction.inverse-root`, `ring.reduction.reverse-irreducible`.
- Group theory: none named.
- Sources: #692 (1, 2).
- Plan: not in the plan.

#### 10.9 Why does odd symmetry force a linear factor?

- Atoms: `x.ring.reduction.even-reciprocal`, `geo.vanish.factor`.
- Group theory: Pairing a group element with its inverse; an odd total leaves no fixed point. Atoms: `tech.pair-off-with-an-involution`.
- Sources: #692 (4).
- Plan: not in the plan.

#### 10.10 Can a product be symmetric when its factors are not?

Reversal permutes the two classes of factors, trivially or by a transposition.

- Atoms: `ring.reduction.direct-match`, `x.ring.reduction.crossed-match`.
- Group theory: An action on two letters.
- Sources: #692 (5).
- Plan: not in the plan.

### 11. What can be proved about a ring whose ideals cannot climb, or descend, for ever?

The plan names this as a fifth inquiry and does not plan it, because its material was then unwritten. It now has the drafts of tickets #447 to #451. At stake is how a condition on chains becomes finite generation, a bound on primes, and a decomposition into local rings.

#### 11.1 Why does one stage of a chain contain the whole union?

A finite list of generators takes the maximum of their arrival times. For a principal ideal one arrival suffices.

- Atoms: `ring.chains.capture`, `ring.chains.reverse`, `ring.chains.pid`.
- Group theory: A group satisfies the ascending condition exactly when its subgroups are finitely generated. Atoms: `grp.series.max-iff-subgroups-finitely-generated`.
- Sources: #694 (1).
- Plan: stop and principal use the principal case.

#### 11.2 Which direction between chains and extremal members needs choice?

Descending through a family without a least member needs successive choices. Using a minimal member of the range needs none.

- Atoms: `ring.chains.maximal`, `ring.chains.minimal`.
- Group theory: `grp.order.acc-iff-maximal-condition`.
- Sources: #694 (2).
- Plan: not in the plan.

#### 11.3 How can one see that an ascending chain stops?

The integer proofs use a least positive generator or a generator of the union. Counting classes of divisors of a polynomial uses unique factorisation.

- Atoms: `ring.chains.integer-pattern`, `ring.chains.integer-acc`, `ring.chains.polynomial`.
- Group theory: none named.
- Sources: #694 (3).
- Plan: stop.

#### 11.4 When do two stable chains force a third to stop?

The version with sums adds ideals, and the version with images compares cosets.

- Atoms: `ring.quotient.chain-conditions`, `ring.chains.pieces`, `ring.chains.two-tests`.
- Group theory: The proof for a normal subgroup and its quotient compares the same nested terms. Atoms: `grp.series.chain-conditions-closure`.
- Sources: #663 (5), #693 (1).
- Plan: not in the plan.

#### 11.5 How do leading coefficients prove the basis theorem?

The ideal of leading coefficients contains zero by convention. A list of generators has to cover only finitely many degrees. Without commutativity the coefficient ideal needs both actions.

- Atoms: `ring.chains.leading-ideals`, `x.ring.chains.all-leading`, `ring.chains.hilbert`, `ring.chains.hilbert-example`, `ring.chains.finish`, `ring.chains.reverse`.
- Group theory: none named.
- Sources: #693 (2, 3).
- Plan: not in the plan.

#### 11.6 What detects a missing generator, and why do finitely many variables matter?

A map that kills all generators but one shows that an inclusion is strict.

- Atoms: `ring.chains.finitely-many`, `ring.chains.failure`, `ring.chains.separate`, `x.ring.chains.functions`, `ring.chains.relative`.
- Group theory: none named.
- Sources: #693 (4), #694 (4).
- Plan: not in the plan.

#### 11.7 Why does the side matter, and how do the two directions of stabilisation differ?

Closing on both sides makes membership pass through any map of higher rank already in the ideal. #711 asks to trace the uses of commutativity from quotients to local factors.

- Atoms: `ring.chains.hopkins`, `ring.chains.rank-example`, `ring.chains.patterns`.
- Group theory: In groups too the ascending condition does not imply the descending one. The rank argument extends a basis. Atoms: `grp.order.false-acc-implies-dcc`, `grp.order.basis-exists`.
- Sources: #694 (5), #711 (1).
- Plan: not in the plan.

#### 11.8 How can every element of an ideal be nilpotent when the ideal is not?

A nilpotent ideal needs one exponent that serves all products, including mixed ones.

- Atoms: `ring.crt.nilpotent-test`, `x.ring.crt.nilpotent`, `ring.artinian.nil`, `ring.artinian.variables`, `ring.chains.evaluation`.
- Group theory: A torsion group need not have finite exponent. Atoms: `grp.foundations.false-torsion-group-finite-exponent`.
- Sources: #653 (5), #695 (3).
- Plan: not in the plan.

#### 11.9 How can a ring have only finitely many prime ideals?

- Atoms: `ring.artinian.primes`, `ring.artinian.comaximal`, `ring.artinian.finite`.
- Group theory: none named.
- Sources: #695 (2).
- Plan: not in the plan.

#### 11.10 Why must a stationary power of the radical vanish?

- Atoms: `ring.artinian.radicals`, `ring.artinian.nilpotent`.
- Group theory: none named.
- Sources: #695 (4).
- Plan: not in the plan.

#### 11.11 Why does a commutative Artinian ring satisfy the ascending condition?

The argument by dimension handles one maximal factor. The general proof multiplies an ideal by finitely many maximal ideals and uses the step for an extension.

- Atoms: `ring.artinian.plan`, `ring.artinian.decomposition`, `ring.artinian.two-factors`, `ring.artinian.single`, `ring.artinian.product-acc`, `ring.artinian.noetherian`.
- Group theory: The step for extensions is the one for chain conditions on groups. Atoms: `grp.series.chain-conditions-closure`.
- Sources: #696 (4), #697 (3, 4).
- Plan: not in the plan.

#### 11.12 How can a descending chain detect an infinite basis?

Initial spans and tails use the same independent vectors.

- Atoms: `ring.artinian.dimension`.
- Group theory: `grp.order.basis-exists`.
- Sources: #697 (1).
- Plan: not in the plan.

#### 11.13 Which scalars can a vector forget?

A maximal ideal that annihilates the quotient makes it a vector space.

- Atoms: `ring.artinian.annihilator`, `ring.artinian.action`, `ring.artinian.scalar-laws`, `ring.artinian.subspaces`.
- Group theory: none named.
- Sources: #697 (2).
- Plan: not in the plan.

### 12. What does a set generate, and when is there a least or a greatest object?

Subrings, ideals, subgroups and subfields are all generated in one way: as the least closed object that contains a set. At stake is how to compute it, and which facts belong to the order alone. The plan has no inquiry on this, and the overview says that ideals as such are a tool.

#### 12.1 Why does a join generally contain more than the union, and when is the union enough?

Comparing chains needs two members at a time. Capturing generators also needs a finite generating set. #712 asks for the contrast of joins by unions with joins by intersecting all upper bounds.

- Atoms: `ring.maps.subring-lattice`, `ring.ideals.chain`, `ring.ideals.false-union.witness`, `ring.chains.capture`, `ring.sets.eight-points`, `ring.sets.subfields`, `ring.sets.subfield-join`, `ring.sets.unions-fail.witness`.
- Group theory: The union of a chain of subgroups, the join of two subgroups, and cyclic groups, where the subgroups correspond to divisors. Atoms: `grp.order.intersection-structure`, `grp.foundations.union-of-chain`, `grp.order.join-of-subgroups`, `grp.order.subgroups-of-cyclic-as-divisors`.
- Sources: #644 (2), #650 (1), #700 (3, 4), #712 (1).
- Plan: kill, in part.

#### 12.2 How is an object defined as an intersection computed from its generators?

The intersection needs no identity. Recovering a generator as a product uses one.

- Atoms: `ring.ideals.generated`, `ring.ideals.elements`, `ring.ideals.one-sided`.
- Group theory: Generation of a subgroup, by the technique `tech.generate-from-above-and-from-below`.
- Sources: #650 (2).
- Plan: kill.

#### 12.3 Why may a generator have to be repeated?

Commutativity lets the coefficients of one generator combine.

- Atoms: `ring.ideals.repeated-generator`, `ring.ideals.linear`.
- Group theory: none named.
- Sources: #650 (3).
- Plan: kill.

#### 12.4 When can a word be gathered into powers of one letter?

One proof concatenates in order. The other moves coefficients past the adjoined element, which leads to evaluation.

- Atoms: `ring.maps.generated-values.proof`, `x.ring.maps.adjoining.solution`.
- Group theory: Words in the generators of a subgroup.
- Sources: #644 (4).
- Plan: root.

#### 12.5 How are products and powers of ideals computed from generators?

A set of products is not closed under sums. The power of a principal ideal is generated by the power, and for two generators this fails.

- Atoms: `ring.crt.ordered`, `ring.crt.sums`, `ring.crt.distribute`, `ring.crt.principal-power`, `ring.crt.false-single-power.witness`, `ring.crt.false-pair-power.witness`.
- Group theory: none named.
- Sources: #653 (1, 2).
- Plan: ideals.

#### 12.6 When does a climb have to stop?

The count in a finite order uses no choice of an infinite sequence. Zorn's lemma needs an upper bound for each chain.

- Atoms: `x.ring.sets.maximal`.
- Group theory: `grp.order.finite-poset-has-maximal`, `grp.order.zorn`.
- Sources: #699 (1).
- Plan: units.

#### 12.7 Can an ordered set have two different greatest elements?

- Atoms: `x.ring.sets.greatest`.
- Group theory: `grp.order.maximal-and-greatest`, `grp.order.eg-two-divisor-sets`.
- Sources: #699 (2).
- Plan: not in the plan.

#### 12.8 What is the difference between one witness for each element and one witness for all?

- Atoms: `ring.sets.dominance`.
- Group theory: `grp.order.supremum`.
- Sources: #699 (3).
- Plan: not in the plan.

#### 12.9 When does the symbol for a strict step skip a point?

Covering is distinguished from strict inequality.

- Atoms: `ring.sets.number-orders`.
- Group theory: The subgroup lattice and its diagram. Atoms: `grp.order.covering-and-hasse`.
- Sources: #699 (4).
- Plan: not in the plan.

#### 12.10 How can a map preserve strict inequalities and lose information?

- Atoms: `ring.sets.strict-implications`, `ring.sets.strict-reflects.witness`, `ring.sets.constant`.
- Group theory: none named.
- Sources: #700 (1).
- Plan: not in the plan.

#### 12.11 When does a change of order turn a join into a meet?

One proof reverses the order of the target. The direct proof lifts every competing bound.

- Atoms: `ring.sets.lattice-duality`, `x.order.transport.pair`.
- Group theory: The invariants of an order isomorphism. Atoms: `grp.order.isomorphism-invariants`.
- Sources: #700 (2).
- Plan: not in the plan.

## Questions that fit no inquiry

These concern representatives, conventions, linear algebra or a single fact about integers. The first runs through several inquiries and belongs to none.

#### U1 When does a formula on representatives define a function on classes?

Fractions and quotients need the same check. The proof for fractions needs nonzero products where that for ideals uses absorption.

- Atoms: `ring.fractions.choices`, `ring.fractions.numerator.witness`, `x.ring.forced.half`, `ring.fractions.field.proof`, `ring.sets.difference`, `ring.sets.sum-classes`.
- Group theory: Well-defined maps on classes, by the technique `tech.check-well-definedness`. Atoms: `grp.order.well-defined-map`.
- Sources: #667 (1, 3), #698 (1), #712 (1).
- Plan: invert, kill.

#### U2 Why do classes recover a partition exactly?

The direct proof uses the unique block at a point. The other uses the fibres of a surjection.

- Group theory: `grp.order.equivalence-and-partition`.
- Sources: #698 (2).
- Plan: not in the plan.

#### U3 Why does degree zero need a different representative from the zero polynomial?

- Atoms: `ring.sets.degrees`.
- Group theory: none named.
- Sources: #698 (3).
- Plan: not in the plan.

#### U4 How can different choices of pivot give the same answer?

Existence uses division at the pivot. Uniqueness needs only the two systems of row combinations.

- Atoms: `ring.sets.elimination`, `ring.sets.row-example`, `ring.sets.row-representatives`, `lin.pivot.space`.
- Group theory: none named.
- Sources: #698 (4).
- Plan: not in the plan.

#### U5 Why can every invertible change be performed one row at a time?

- Atoms: `ring.sets.elementary`.
- Group theory: The row reduction of invertible matrices gives a stronger factorisation that separates a determinant term. Atoms: `grp.linear.row-reduction-in-gl`.
- Sources: #698 (5).
- Plan: not in the plan.

#### U6 How does a common prime help to build an infinite list with constant greatest common divisor?

- Atoms: `ring.factors.bounded-primes`.
- Group theory: none named.
- Sources: #669 (5).
- Plan: not in the plan.

## Technique candidates

A pull request lists a move as a candidate when it met the move repeatedly and found no technique atom that names it. The pull requests usually name the proofs by a word or two. The IDs below were found by reading the proofs in the library, and a list may be incomplete. The last line of each entry gives the technique the library already has, or the nearest one.

#### T1 Compare at one arbitrary position

Prove an identity of sequences, series or functions by evaluating both sides at one position that was not chosen specially.

- Met in: `ring.seq.series.ring.proof`, `ring.seq.shifts.proof`, `ring.seq.endomorphisms.proof`, `ring.seq.endomorphisms.linear.proof`.
- Sources: #640, #702.
- In the library: close to `tech.work-coordinatewise`, which is stated for products and already tags ring proofs.

#### T2 Cancel a common summand after distributing

Distribute over a sum that is zero, and cancel the summand that two equal expressions share, so that the other one is identified.

- Met in: `x.ring.zero-products.solution`, `x.ring.one-minus.solution`, `x.ring.two-minuses.solution`.
- Sources: #642.
- In the library: none; `tech.expand-and-cancel` concerns words in a group, and #642 removed that kind of tag.

#### T3 Refute absorption with a chosen multiplier

Multiply one known member of a subset by an element of the ring chosen to leave the subset.

- Met in: `ring.ideals.row`, `x.ring.ideals.without-one.solution`, `x.ring.ideals.gaussian.solution`.
- Sources: #647.
- In the library: none.

#### T4 Force an ideal to be the whole ring by producing $1$

Derive the identity, or a unit, inside an ideal, and conclude by absorption.

- Met in: `ring.maximal.field.proof`, `ring.maximal.above.proof`, `ring.maximal.nonunits.proof`, `x.ring.maximal.parity.solution`.
- Sources: #649.
- In the library: none.

#### T5 Test properness at the identity first

Check that $1$ is outside an ideal before applying a product test, since the whole ring passes every product test.

- Met in: `ring.spec.quotient-domain.proof`, `ring.spec.integers.proof`, `x.ring.spec.preimage.solution`.
- Sources: #652.
- In the library: none.

#### T6 Separate the one term that is not absorbed

Expand a product of sums, collect every term with a factor in a fixed ideal, and keep the single remaining term.

- Met in: `ring.crt.combine.proof`, `ring.crt.pairwise.proof-by-distribution`, `ring.crt.pairwise.proof-by-splittings`.
- Sources: #653.
- In the library: none.

#### T7 Choose the set that a prime must avoid

Choose a multiplicative set so that a prime ideal disjoint from it excludes exactly the unwanted elements: the powers of one element, the identity, or the regular elements.

- Met in: `ring.spec.radical.proof`, `ring.nilradical.jacobson.proof`, `ring.nilradical.divisors.proof`.
- Sources: #657.
- In the library: `tech.maximal-with-respect-to-avoiding` is the step for subgroups that avoid one element; the choice of the set is new.

#### T8 Turn a fixed-element equation into a zero product

Rewrite $b = cb$ as $b(1-c)=0$, and use what is known about zero divisors.

- Met in: `ring.factors.domain-strong.proof`, `ring.jacobson.strong.proof`, `ring.factors.prime-is-irreducible.proof-by-divisibility`.
- Sources: #658.
- In the library: none.

#### T9 Restrict an order isomorphism by checking closure

Take a correspondence already known for additive subgroups, and check that lifting and projecting preserve the extra closure conditions.

- Met in: `ring.quotient.subrings.proof`, `ring.quotient.ideals.proof`, `x.ring.quotient.order.solution`.
- Sources: #663.
- In the library: `tech.lift-from-a-quotient` already tags the additive lift; the restriction is new.

#### T10 Apply the first isomorphism theorem

Identify the kernel of a map, prove that the map is onto, and pass to the quotient.

- Met in: `ring.maps.second.proof`, `ring.maps.third.proof`, `ring.maps.shifted-evaluation.proof`.
- Sources: #665.
- In the library: `tech.identify-a-quotient-by-a-surjection`, stated for groups; the three proofs carry `tech.factor-through-the-quotient` for the descent step.

#### T11 Describe an image by writing each element as a quotient

Show that a field is the image of a fraction field by giving every element as a quotient of elements of the domain.

- Met in: `ring.fractions.smallest.proof`, `ring.fractions.integers.proof`, `ring.fractions.gaussian.proof`.
- Sources: #667.
- In the library: none; `tech.clear-denominators` concerns subgroups of the rationals, and #667 did not use it.

#### T12 Transfer divisibility by cancelling a common factor

Remove a visible nonzero factor from two products and read off a divisibility between the cofactors.

- Met in: `ring.gcd.integer-products.proof`, `ring.gcd.multiples.proof`, `ring.gcd.scale.proof`, `ring.gcd.scale-lcm.proof`, `ring.gcd.euler.proof`, `ring.gcd.all-pairs.proof`, `ring.gcd.incompatible.proof`.
- Sources: #668, #674.
- In the library: none.

#### T13 Identify an exact quotient by multiplying back

Propose an element as the quotient and verify it by one product, since the quotient is unique.

- Met in: `ring.divisibility.scale.proof`, `ring.divisibility.product.proof`, `ring.divisibility.cofactor.proof`, `ring.divisibility.nested.proof`.
- Sources: #701.
- In the library: none.

#### T14 Take the multiplier $1$

When the cross products already agree, use $1$ as the witness in the relation of fractions.

- Met in: `ring.localisation.identity.proof`, `ring.localisation.negatives.proof`, `ring.localisation.domain.proof`.
- Sources: #671.
- In the library: none.

#### T15 Test a principal ideal on its generator

Replace a containment of ideals by the membership of one generator, after extracting that generator if only principality is known.

- Met in: `ring.factors.unit-ideal.proof`, `ring.factors.proper.proof`, `ring.factors.maximal-principal.proof`, `ring.gcd.pid-gcd.proof`, `ring.gcd.pid-bezout.proof`, `ring.gcd.product-inclusion.proof`.
- Sources: #672, #673.
- In the library: none; `tech.check-on-generators` has the same idea for subgroups.

#### T16 Read a division table in both directions

Read the rows one way to reconstruct the entries, and the other way to carry common divisors or coefficients.

- Met in: `ring.euclid.algorithm.proof`, `ring.euclid.coefficients.proof`, `x.ring.euclid.small-table.solution`, `x.ring.euclid.large-table.solution`.
- Sources: #675.
- In the library: none.

#### T17 Transport a bound by reflecting order

Carry the inequality for a remainder through a function that preserves and reflects strict order on the values attained.

- Met in: `ring.euclid.compose.proof`, `ring.euclid.prescribe.proof`, `ring.euclid.discretise.proof`.
- Sources: #677.
- In the library: none.

#### T18 Take norms to restrict factors

Pass from a factorisation to the product of norms, and list the divisors of an integer.

- Met in: `ring.gauss.prime-norm.proof`, `ring.gauss.split.proof`, `ring.gauss.conjugate.proof`.
- Sources: #678.
- In the library: none.

#### T19 Align supports with zero exponents

Write two factorisations over one common list of primes, with exponent zero where a prime is missing, before comparing.

- Met in: `ring.factors.exponent-order.proof`, `ring.factors.exponent-gcd.proof`, `ring.factors.exponent-lcm.proof`.
- Sources: #679.
- In the library: none.

#### T20 Compare signed counts one prime class at a time

Prove an equality or a membership in a fraction field by comparing the exponent of each prime class.

- Met in: `ring.content.fraction.proof`, `ring.content.expansion.proof`, `ring.content.homogeneity.proof`, `ring.content.membership.proof`.
- Sources: #685.
- In the library: none; `tech.argue-one-prime-at-a-time` splits groups into primary parts.

#### T21 Multiply by a conjugate

Multiply by a conjugate so that the result is real, or has rational coordinates.

- Met in: `ring.euclid.nineteen-principal.proof`, `ring.fractions.gaussian.proof`.
- Sources: #680.
- In the library: none.

#### T22 Restrict an identity to a test grid

Check a polynomial identity only on a product of infinite sets.

- Met in: `ring.poly.identity.proof`, `ring.poly.subfield.proof-grid`, `ring.poly.positive.proof`.
- Sources: #681.
- In the library: none; `tech.polynomial-root-bound` is the case of one variable, used to bound groups.

#### T23 Test a division on one coefficient

Compare a single coefficient of the two sides to show that a division is impossible, or that a constant is invertible.

- Met in: `ring.poly.false-double.witness`, `ring.poly.false-ufd-division.witness`, `ring.poly.full.proof`.
- Sources: #682.
- In the library: none.

#### T24 Take a common divisor through a combination

Use that whatever divides two elements divides every combination of them.

- Met in: `ring.poly.monic-gcd.proof`, `ring.poly.field-independent.proof`, `ring.poly.bezout.proof`.
- Sources: #684.
- In the library: none.

#### T25 Extract the content and work with primitive polynomials

Take out a scalar, solve the problem for the primitive part, and restore the scalar.

- Met in: `ring.content.multiply.proof`, `ring.content.shift.proof`, `ring.content.prime-polynomial.proof`.
- Sources: #686.
- In the library: none.

#### T26 Follow evaluation through a map

Show that evaluation is compatible with a map applied to the coefficients and to the input at once.

- Met in: `ring.splitting.quotient.proof`, `ring.splitting.transport.proof`, `ring.splitting.rename.proof`.
- Sources: #687.
- In the library: `tech.transport-structure-along-an-isomorphism` already tags the last two for the arithmetic; the statement on evaluation is new.

#### T27 Transport a defining equation through a map

Apply a homomorphism to the equation that defines an identity, a unit or an inverse.

- Met in: `ring.maps.identity.proof`, `ring.maps.units.proof`, `ring.maps.inverse.proof`.
- Sources: #706.
- In the library: none.

#### T28 Shorten a list of field generators

Recover the old generators from the new ones and the new from the old, so that the two lists generate one field.

- Met in: `ring.splitting.square.proof`, `ring.splitting.cube.proof`, `x.ring.splitting.unity.solution`, `ring.splitting.quartic.proof`, `x.ring.splitting.quartics.solution`.
- Sources: #688.
- In the library: none; `tech.choose-better-generators` is its analogue for groups, and #688 set `tech.change-the-generator` aside.

#### T29 Collect in the variable that exposes a prime

Order a polynomial in several variables by the one variable for which a prime divides the lower terms only.

- Met in: `ring.reduction.two-variable.proof`, `x.ring.reduction.circle.solution`.
- Sources: #689.
- In the library: none.

#### T30 Split off a linear power and evaluate the rest

Write $f=(X-a)^m u$ and show $u(a)\ne 0$, so that the exponent is exact.

- Met in: `ring.multiple.test.proof`, `ring.multiple.order.proof`, `x.ring.multiple.simple.solution`.
- Sources: #690.
- In the library: none.

#### T31 Exclude a split by a prime that keeps the degree

Reduce modulo a prime that does not divide the leading coefficient, and exclude the smaller degrees there.

- Met in: `x.ring.reduction.first-cubic.solution`, `x.ring.reduction.second-cubic.solution`, `ring.reduction.mod-three.proof`, `x.ring.reduction.binary-quartic.solution`.
- Sources: #691.
- In the library: none; `tech.reduce-mod-p` concerns products of matrices.

#### T32 Track both ends of a coefficient list

Follow the first and last nonzero coefficients through reversal, products and evaluation.

- Met in: `ring.reduction.reversal-laws.proof`, `x.ring.reduction.inverse-root.solution`, `x.ring.reduction.direct-match.solution`.
- Sources: #692.
- In the library: none.

#### T33 Show strictness by a test that vanishes on the smaller ideal

Find a map, a point or a rank bound that kills the smaller ideal and not one element of the larger.

- Met in: `ring.chains.separate.proof`, `ring.chains.failure.proof`, `x.ring.chains.functions.solution`, `ring.chains.rank-example.proof`.
- Sources: #694.
- In the library: none.

#### T34 Recover a factor with an inverse on the correct side

Multiply by an inverse on the side where it cancels, and keep the order of the other factors.

- Met in: `ring.units.mixed.proof`, `x.ring.units.annihilator.solution`, `ring.units.product.proof`.
- Sources: #703.
- In the library: none.

Two remarks go with this list.

- The candidates of #680 and #689 were found here in two proofs only, although #689 calls its move repeated.
- The plan observes that the equation $1=a+b$, with $a$ and $b$ in two given ideals, returns in all four of its inquiries and may deserve a technique atom. No pull request lists it as a candidate. For moduli and orders it is `tech.bezout-idempotents`.

## Counts

The collection covers the pull requests through #712. The closing notes of #720 and #722 came later and are not in it. After those two had merged, only the names of the atoms were checked again.

| What | Number |
|---|---|
| Pull requests read | 70 |
| of these, one for each ticket #410 to #474 except #466, which is not a ticket of #408 | 64 |
| of these, pull requests that gather a chapter or the appendices | 6 |
| Questions listed in the ticket pull requests | 296 |
| Remarks after a list, attached to a question here | 2 |
| Requests in the gathering pull requests | 6 |
| Entries read in all | 304 |
| Questions after merging, in the 12 inquiries | 182 |
| Questions after merging, in no inquiry | 6 |
| Questions after merging, in all | 188 |
| of these, from a single entry | 102 |
| of these, merged from two or more entries | 86 |
| Technique candidates listed in the pull requests | 37 |
| Technique candidates after merging | 34 |

A script checked that each of the 304 entries is a source of at least one question above. Only the request of #712 is a source of two, because it asks two things. 77 of the 188 questions are marked "not in the plan".

Two names in the sources were replaced. `ring.quadratic.quotient` is now `ring.divisibility.exact` and `ring.divisibility.unique`. The phrase "both `x.ring.ideals` problems" of #650 stands for `x.ring.ideals.meet-sum` and `x.ring.ideals.sum-meet`. Names that the sources shortened, in #685, #686 and #704, are written in full.

Gathered by an Opus 5.6 subagent.
