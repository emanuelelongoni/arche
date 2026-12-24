<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Groups

A tree whose root is the action. Everything above the root is an answer to one of two questions: what does a group look like through what it acts on, and how is it put together from smaller ones.

## First words

From a multiplication table to every cyclic group. The only prerequisites are integers and proof.

<a id="group-laws"></a>

### What do the laws of a group already force?

Together with: [What does the order of one element know?](#order-of-element)

1. **Why does one cancellation law shape the whole table?** 11 atoms.
2. **How little must one assume to have a group?** 12 atoms.
3. **Why may brackets be forgotten?** 7 atoms.
4. **Can every set be made into a group?** *(tangent)* 4 atoms.

<a id="order-of-element"></a>

### What does the order of one element know?

After: [What do the laws of a group already force?](#group-laws)

Together with: [How do subgroups sit together?](#subgroups) · [What are the subgroups of a group with one generator?](#cyclic)

1. **When do the powers of an element come back?** 8 atoms.
2. **What is the order of a product of commuting elements?** 9 atoms.
3. **How is an element made from pieces of prime power order?** 3 atoms.
4. **What do small exponents force?** *(tangent)* 5 atoms.
5. **Why do elements of order two decide a parity?** 5 atoms.

<a id="cyclic"></a>

### What are the subgroups of a group with one generator?

After: [What does the order of one element know?](#order-of-element) · [What do the laws of a group already force?](#group-laws)

Together with: [How do subgroups sit together?](#subgroups) · [What does a homomorphism forget, and what does it keep?](#homs) · [When is a group a product of two of its subgroups?](#direct)

1. **What are the subgroups of the integers?** 6 atoms.
2. **Why has a cyclic group one subgroup for each divisor?** 9 atoms.
3. **Which counts betray a cyclic group?** 10 atoms.
4. **Why are the units modulo a prime cyclic?** 6 atoms.
5. **How is the cyclic structure of the units modulo n found?** *(bridge)* 11 atoms.

<a id="subgroups"></a>

### How do subgroups sit together?

After: [What are the subgroups of a group with one generator?](#cyclic) · [What do the laws of a group already force?](#group-laws) · [What can be said when things are only compared?](logic.md#order-laws) · [Why is something counted the same number of times over every point?](#fibres) · [What does the order of one element know?](#order-of-element)

Together with: [What does a homomorphism forget, and what does it keep?](#homs) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [When is a lattice a lattice of sets?](algebra.md#lattices)

1. **How does one test for a subgroup?** 11 atoms.
2. **What does a set of elements generate?** 8 atoms.
3. **When is there a maximal subgroup, and when not?** 8 atoms.
4. **What does the lattice of subgroups remember of the group?** *(tangent)* 11 atoms.
   - *Missing, example:* Two non-isomorphic groups with isomorphic subgroup lattices, with the lattice isomorphism written out. The reading asks what is remembered and needs one thing that is forgotten.
5. **Which laws hold in every lattice of subgroups?** *(tangent)* 8 atoms.

## The same number over every point

Cosets, orbits and fixed points: one map with equal fibres, met again and again. The first inquiry of the library lives here.

<a id="fibres"></a>

### Why is something counted the same number of times over every point?

After: [What do the laws of a group already force?](#group-laws)

Together with: [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [How do subgroups sit together?](#subgroups) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions)

1. **Why do all the cosets of a subgroup have the same size?** **Exists:** `dev.grp.cosets.lagrange.equal-cosets`. 8 atoms.
2. **How many ways can an element of $HK$ be written?** **Exists:** `dev.grp.cosets.product-formula.ambiguity`. 4 atoms.
3. **How large is a product of two subgroups?** **Exists:** `dev.grp.cosets.product-formula.size`. 6 atoms.
4. **What survives of the product formula without finiteness?** **Exists:** `dev.grp.cosets.product-formula.without-finiteness`. 5 atoms.
5. **Why are the fibres of an orbit map cosets?** **Exists:** `dev.grp.actions.orbit-map.fibres-are-cosets`. 5 atoms.
6. **What is a set on which a group acts without an origin?** *(bridge)* **Exists:** `dev.grp.actions.torsors.fibre-of-multiplication`. 6 atoms.
7. **When do two subgroups permute?** *(tangent)* 9 atoms.
8. **What do cosets do when they are cut and carried over?** *(tangent)* 8 atoms.

<a id="coset-actions"></a>

### What does a group look like through its action on the cosets of a subgroup?

After: [Why is something counted the same number of times over every point?](#fibres) · [What do the laws of a group already force?](#group-laws) · [What does a homomorphism forget, and what does it keep?](#homs) · [How do subgroups sit together?](#subgroups) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group)

Together with: [How does one count things that a group confuses?](#orbit-counting)

1. **Is every transitive action an action on cosets?** **Exists:** `dev.grp.actions.coset-action.every-transitive-action`. 6 atoms.
2. **What does the action on cosets forget?** **Exists:** `dev.grp.actions.coset-spaces.kernel-is-the-core`. 6 atoms.
3. **When do two subgroups give the same action?** **Exists:** `dev.grp.actions.coset-spaces.conjugate-subgroups`. 7 atoms.
4. **Which maps respect the action?** 7 atoms.
5. **What are the maps out of a set on which a group acts transitively?** *(bridge)* 8 atoms.

<a id="orbit-counting"></a>

### How does one count things that a group confuses?

After: [Why is something counted the same number of times over every point?](#fibres) · [What do the laws of a group already force?](#group-laws) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [What does the order of one element know?](#order-of-element) · [What does a homomorphism forget, and what does it keep?](#homs)

Together with: [When, and why, does a number prove that a thing is there?](#fixed-points)

1. **How do the sizes of the orbits add up?** **Exists:** `dev.grp.actions.orbit-equation.size-and-orbits`. 6 atoms.
2. **How do you count orbits when the stabilisers differ?** **Exists:** `dev.grp.actions.burnside.counting-orbits`. 6 atoms.
3. **How many necklaces, bracelets and coloured cubes are there?** 6 atoms.
4. **How likely is it that two elements commute?** *(tangent)* 7 atoms.
5. **How many conjugates has a subgroup or an element?** 10 atoms.
6. **What becomes of a conjugacy class in a normal subgroup?** *(tangent)* 8 atoms.

<a id="index"></a>

### What does the index of a subgroup control?

After: [Why is something counted the same number of times over every point?](#fibres) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [What does a homomorphism forget, and what does it keep?](#homs) · [What do the laws of a group already force?](#group-laws) · [How does one count things that a group confuses?](#orbit-counting)

Together with: [What does the shape of a permutation decide?](#cycles)

1. **How do indices multiply and intersect?** 10 atoms.
2. **Why is a subgroup of index two normal?** 10 atoms.
3. **When does a subgroup of small index force a normal one?** **Exists:** `dev.grp.actions.n-factorial.small-index`. 5 atoms.
4. **Why is a subgroup of smallest prime index normal?** **Exists:** `dev.grp.actions.smallest-prime-index.image-or-orbits`. 4 atoms.
5. **How often must two subgroups meet a double coset?** **Exists:** `dev.grp.cosets.double-cosets.count`. 9 atoms.

<a id="fixed-points"></a>

### When, and why, does a number prove that a thing is there?

After: [How does one count things that a group confuses?](#orbit-counting) · [What do the laws of a group already force?](#group-laws) · [Why is something counted the same number of times over every point?](#fibres) · [What does the order of one element know?](#order-of-element) · [What are the subgroups of a group with one generator?](#cyclic) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group)

1. **Why does a group of prime power order leave a point fixed?** **Exists:** `dev.grp.actions.fixed-point-congruence.modulo-p`. 6 atoms.
2. **How does turning a word round prove Cauchy's theorem?** **Exists:** `dev.grp.actions.cauchy.rotating-tuples`. 5 atoms.
3. **What happens when a group conjugates itself?** **Exists:** `dev.grp.actions.class-equation.conjugating-itself`. 7 atoms.
4. **Why has a group of prime power order a centre?** **Exists:** `dev.grp.pgroups.centre.fixed-by-conjugation`. 5 atoms.
5. **Which congruences for binomial coefficients come from actions?** *(tangent)* 5 atoms.

## What may be set equal to one

Homomorphisms, normal subgroups and the maps that a quotient forces.

<a id="quotient-group"></a>

### When can the fibres themselves be multiplied, so that they form a group?

After: [What do the laws of a group already force?](#group-laws) · [Why is something counted the same number of times over every point?](#fibres) · [How do subgroups sit together?](#subgroups) · [What are the subgroups of a group with one generator?](#cyclic)

Together with: [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [What does a homomorphism forget, and what does it keep?](#homs)

1. **When do blocks multiply?** **Exists:** `dev.grp.cosets.normal-subgroups.blocks-that-multiply`. 5 atoms.
2. **How do the cosets form a group?** **Exists:** `dev.grp.cosets.quotient-group.cosets-form-a-group`. 5 atoms.
3. **How is normality tested without testing everything?** 10 atoms.
4. **When may an argument pass from the quotient to the group?** 7 atoms.
5. **What do centralisers and normalisers hold?** 10 atoms.

<a id="homs"></a>

### What does a homomorphism forget, and what does it keep?

After: [Why is something counted the same number of times over every point?](#fibres) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [What do the laws of a group already force?](#group-laws) · [How do subgroups sit together?](#subgroups) · [What can be said when things are only compared?](logic.md#order-laws) · [What does the order of one element know?](#order-of-element)

1. **What does an isomorphism keep?** 12 atoms.
2. **Which subgroups are kernels?** **Exists:** `dev.grp.homs.kernel.which-subgroups`. 5 atoms.
3. **What does dividing out the kernel leave?** **Exists:** `dev.grp.homs.first-isomorphism.dividing-out-the-kernel`. 6 atoms.
4. **Which subgroups does a quotient have?** **Exists:** `dev.grp.homs.correspondence.subgroups-of-a-quotient`. 8 atoms.
5. **What does the diamond of subgroups say?** **Exists:** `dev.grp.homs.isomorphism-theorems.second-and-third`. 7 atoms.
6. **What are all the homomorphisms out of a cyclic group?** 10 atoms.

<a id="aut"></a>

### What are the symmetries of a group itself?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [Why is something counted the same number of times over every point?](#fibres) · [What do the laws of a group already force?](#group-laws) · [What are the subgroups of a group with one generator?](#cyclic) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [How do subgroups sit together?](#subgroups)

Together with: [What can one group show?](#small-specimens)

1. **What do conjugations contribute?** 7 atoms.
2. **Which subgroups does every symmetry keep?** 9 atoms.
3. **What are the automorphisms of the smallest groups?** 10 atoms.
4. **What does an automorphism without fixed points force?** *(tangent)* 3 atoms.

## Putting together

Products, complements, extensions and the class that measures a bad choice.

<a id="direct"></a>

### When is a group a product of two of its subgroups?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [How do subgroups sit together?](#subgroups) · [What does the order of one element know?](#order-of-element) · [What do the laws of a group already force?](#group-laws) · [When can the points be divided into blocks that the group respects?](#blocks)

Together with: [What can one group show?](#small-specimens) · [Can the groups of prime power order be sorted at all?](#p-groups)

1. **How does one recognise a direct product from inside?** **Exists:** `dev.grp.products.direct.normal-complement`. 9 atoms.
2. **What does a product receive, and what does it send?** 7 atoms.
3. **When is a product of cyclic groups cyclic?** 7 atoms.
4. **Which subgroups does a product have besides the obvious ones?** 7 atoms.
5. **May a common factor be cancelled?** *(tangent)* 4 atoms.
6. **What are the symmetries of a product?** 8 atoms.
7. **What is a central product?** *(tangent)* 4 atoms.

<a id="complements"></a>

### When does a subgroup map isomorphically onto the quotient?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [Why is something counted the same number of times over every point?](#fibres) · [What are the symmetries of a group itself?](#aut) · [What are the subgroups of a group with one generator?](#cyclic) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [When is a group a product of two of its subgroups?](#direct)

Together with: [How many groups have a given number of elements?](#small-groups) · [What can one group show?](#small-specimens)

1. **What is a complement?** **Exists:** `dev.grp.products.complement.transversal-subgroup`. 6 atoms.
2. **What makes a section a homomorphism?** **Exists:** `dev.grp.products.complement.homomorphic-section`. 4 atoms.
3. **What does the twist of a semidirect product do?** **Exists:** `dev.grp.products.semidirect.conjugation-twist`. 8 atoms.
4. **How many complements are there?** **Exists:** `dev.grp.products.complements.count-and-conjugacy`. 6 atoms.
5. **Which groups contain no copy of their quotient?** **Exists:** `dev.grp.products.complements.no-copy-inside`. 4 atoms.
6. **When do two twists give the same group?** 11 atoms.
7. **What are the centre and the classes of a semidirect product?** 9 atoms.
8. **For which points of a set does the stabiliser have a normal complement?** *(tangent)* 6 atoms.

<a id="wreath"></a>

### What does a group acting on copies of another group look like?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [What are the symmetries of a group itself?](#aut) · [When does a subgroup map isomorphically onto the quotient?](#complements) · [What does the shape of a permutation decide?](#cycles) · [When is a group a product of two of its subgroups?](#direct)

1. **What are the symmetries of a set in blocks?** 4 atoms.
2. **What is the largest group in which a group is normal and regular?** *(tangent)* 8 atoms.
   - *Missing, statement:* The universal embedding theorem of Krasner and Kaloujnine: every extension of $N$ by $Q$ embeds in the wreath product of $N$ by $Q$. It is what makes the wreath product the home of all extensions; nothing in the library states it.
   - *Missing, statement:* A wreath product $A \wr Q$ with $A \ne 1$ is finitely presented only if $A$ is finitely presented and $Q$ is finite (Baumslag), with the lamplighter group as the first case. The centre is held as a witness; the lamplighter group, which two readings on groups from afar need, is not.

<a id="cocycle"></a>

### What does a choice of representatives leave behind when it is not a homomorphism?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [Why is something counted the same number of times over every point?](#fibres) · [What are the symmetries of a group itself?](#aut) · [What controls a soluble group from within?](#solvable) · [How much of a finite group can be read off at one prime?](#sylow) · [What does a prime see of conjugacy in the whole group?](#fusion)

Together with: [When does a linear action fall into pieces?](#complete-reducibility)

1. **What does a section fail by?** 10 atoms.
2. **When may a better choice be made?** 5 atoms.
3. **Why do coprime orders always split?** 6 atoms.
4. **What does the group law of cohomology add up?** 7 atoms.
5. **Which groups cover a given group centrally?** 8 atoms.
   - *Missing, statement:* Universal central extensions exist exactly for perfect groups, and the kernel is the Schur multiplier. The last reading stops at examples without it.
   - *Missing, statement:* The formula of Hopf for the second homology of a group given by a presentation. Joins extensions to presentations; the bridge is drawn in the atlas and nothing carries it.

## Taking apart

Series, their factors, and what the factors do and do not decide.

<a id="jordan-holder"></a>

### What is left when a group has been taken apart as far as it will go?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [Why is something counted the same number of times over every point?](#fibres) · [What does the order of one element know?](#order-of-element) · [What are the subgroups of a group with one generator?](#cyclic) · [How do subgroups sit together?](#subgroups)

Together with: [What are the smallest normal subgroups made of?](#minimal-normal) · [Is a decomposition into indecomposable factors unique?](#indecomposables)

1. **Do two complete dismantlings give the same pieces?** 6 atoms.
2. **How are two series refined until they agree?** 6 atoms.
3. **What do the pieces count?** 8 atoms.
4. **What can stop the dismantling from ending?** 9 atoms.
5. **What are the composition factors of the groups we know?** 8 atoms.
6. **Which groups can be taken apart in only one way?** *(tangent)* 5 atoms.
7. **How is the same argument used for modules and for groups?** *(bridge)* 8 atoms.
   - Joins: [What is lost when an exact sequence passes through a construction?](algebra.md#exact)
   - *Missing, comparison:* Jordan–Hölder for groups with operators, for modules and for subspaces: the same refinement, with what each instance adds. The bridge reading would otherwise invent the comparison in prose.

<a id="indecomposables"></a>

### Is a decomposition into indecomposable factors unique?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When is a group a product of two of its subgroups?](#direct) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [What can one group show?](#small-specimens) · [When can the points be divided into blocks that the group respects?](#blocks) · [How do subgroups sit together?](#subgroups)

1. **What does an endomorphism do in the long run?** 7 atoms.
2. **Why are the indecomposable factors determined?** 9 atoms.
3. **Which familiar groups do not split?** *(tangent)* 7 atoms.
4. **When does a normal subgroup split off by itself?** *(tangent)* 6 atoms.

<a id="minimal-normal"></a>

### What are the smallest normal subgroups made of?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [When is a group a product of two of its subgroups?](#direct) · [Is a decomposition into indecomposable factors unique?](#indecomposables) · [What are the symmetries of a group itself?](#aut) · [Why is something counted the same number of times over every point?](#fibres)

Together with: [How far is a group from commuting, and how is the distance measured?](#nilpotent) · [What controls a soluble group from within?](#solvable)

1. **Why is a minimal normal subgroup a power of a simple group?** 7 atoms.
2. **What does a chief series see?** 7 atoms.
3. **What is generated by the minimal normal subgroups?** 5 atoms.
4. **How do subnormal subgroups behave?** *(tangent)* 8 atoms.

<a id="solvable"></a>

### What controls a soluble group from within?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [Why is something counted the same number of times over every point?](#fibres) · [What are the smallest normal subgroups made of?](#minimal-normal) · [What are the symmetries of a group itself?](#aut) · [What are the subgroups of a group with one generator?](#cyclic) · [What does the order of one element know?](#order-of-element)

Together with: [What does a choice of representatives leave behind when it is not a homomorphism?](#cocycle) · [What does linear algebra see of a group of prime power order?](#dimension-subgroups)

1. **What do commutators measure?** 8 atoms.
2. **Which groups are built from abelian layers?** 8 atoms.
3. **What are the chief factors and maximal subgroups of a soluble group?** 8 atoms.
4. **For which sets of primes does a group have a subgroup of exactly that part of its order?** 7 atoms.
5. **What does it mean that every chief factor is cyclic?** *(tangent)* 9 atoms.
   - *Missing, proof:* Huppert: a finite group whose maximal subgroups all have prime index is supersolvable. `grp.solvable.huppert-converse` proves two steps and leaves the last case.

<a id="nilpotent"></a>

### How far is a group from commuting, and how is the distance measured?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [Why is something counted the same number of times over every point?](#fibres) · [What are the symmetries of a group itself?](#aut) · [When, and why, does a number prove that a thing is there?](#fixed-points) · [How do subgroups sit together?](#subgroups)

Together with: [Can the groups of prime power order be sorted at all?](#p-groups)

1. **What do the two central series count?** 9 atoms.
2. **In how many ways can a finite group be nilpotent?** 8 atoms.
3. **What do commutators of commutators obey?** 8 atoms.
4. **What do the normal nilpotent subgroups generate?** 8 atoms.
5. **What may be left out of every generating set?** 10 atoms.
6. **What does a group that is almost nilpotent look like?** *(tangent)* 4 atoms.
7. **What fixes every layer of a chain?** *(tangent)* 6 atoms.
8. **What can be computed by hand in class two?** *(tangent)* 10 atoms.
9. **How large must an abelian normal subgroup be?** *(tangent)* 7 atoms.

## Abelian groups

A complete answer in the finitely generated case, and the first signs of where it stops.

<a id="fg-abelian"></a>

### What is an abelian group made of, and where does the description stop?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [Why is something counted the same number of times over every point?](#fibres) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [What does the order of one element know?](#order-of-element) · [When is a group a product of two of its subgroups?](#direct) · [How do subgroups sit together?](#subgroups)

Together with: [What can happen in an abelian group without finitely many generators?](#infinite-abelian) · [What do its maps to the circle know about an abelian group?](#duality-ab)

1. **How does a matrix describe an abelian group?** 11 atoms.
2. **What is the exponent, and which element has it?** 9 atoms.
3. **Why is every finite abelian group a sum of cyclic groups?** 7 atoms.
4. **When are two lists of cyclic groups the same group?** 9 atoms.
5. **What are the subgroups of a free abelian group?** 7 atoms.
6. **Which subgroups and quotients does a finite abelian group have?** 6 atoms.
7. **How many subgroups does it have?** *(bridge)* 3 atoms.
   - Joins: [What does a group of matrices do to projective space?](#gl)
   - *Missing, definition:* The Hall polynomial: the number of subgroups of type $\mu$ with quotient of type $\nu$ in a finite abelian $p$-group of type $\lambda$. The bridge to symmetric functions; the library counts subgroups case by case.
   - *Missing, statement:* Hall's algebra: the products of types under Hall polynomials are associative and commutative. Carries the bridge from abelian groups to partitions and tableaux.

<a id="infinite-abelian"></a>

### What can happen in an abelian group without finitely many generators?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When is a group a product of two of its subgroups?](#direct) · [What are the subgroups of a group with one generator?](#cyclic) · [Why is something counted the same number of times over every point?](#fibres) · [How do subgroups sit together?](#subgroups) · [What is an abelian group made of, and where does the description stop?](#fg-abelian)

Together with: [Which groups can be the symmetries of a pattern or a solid?](#rotations)

1. **Which abelian groups can always be divided?** 8 atoms.
2. **What is the group of all roots of unity of prime power order?** 7 atoms.
3. **What are the subgroups of the rational numbers?** 13 atoms.
4. **When does a group fail to be a sum?** 6 atoms.
   - *Missing, statement:* Ulm's theorem for countable abelian $p$-groups (statement, Ulm invariants, and the case of finite length). Says how far the description does reach; without it the inquiry has no end.
5. **What do the elements of finite order form?** 8 atoms.

<a id="duality-ab"></a>

### What do its maps to the circle know about an abelian group?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [What can happen in an abelian group without finitely many generators?](#infinite-abelian) · [When is a group a product of two of its subgroups?](#direct) · [Why is something counted the same number of times over every point?](#fibres) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [How do subgroups sit together?](#subgroups)

1. **How many characters has a finite abelian group?** 5 atoms.
2. **Why does the double dual give the group back?** 4 atoms.
3. **What are the orthogonality relations for?** 4 atoms.

## One prime at a time

What the primes in the order show, and what a single prime power can hide.

<a id="sylow"></a>

### How much of a finite group can be read off at one prime?

After: [Why is something counted the same number of times over every point?](#fibres) · [What does a homomorphism forget, and what does it keep?](#homs) · [When, and why, does a number prove that a thing is there?](#fixed-points) · [How does one count things that a group confuses?](#orbit-counting) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [What does the shape of a permutation decide?](#cycles)

Together with: [What does a group of matrices do to projective space?](#gl) · [Can the groups of prime power order be sorted at all?](#p-groups) · [How do flags organise all invertible matrices?](#flags)

1. **Why is there a subgroup of the full power of $p$?** **Exists:** `dev.grp.sylow.existence.full-power-subgroup`. 6 atoms.
2. **Why are they all conjugate?** **Exists:** `dev.grp.sylow.conjugacy.conjugate-and-counted`. 7 atoms.
3. **What does the normaliser of a Sylow subgroup contain?** 7 atoms.
4. **What happens to Sylow subgroups in subgroups and quotients?** 8 atoms.
5. **Which group is the product of its Sylow subgroups?** **Exists:** `dev.grp.sylow.all-normal.product-of-its-sylows`. 5 atoms.
6. **What are the Sylow subgroups of the matrices and of the permutations?** *(bridge)* **Exists:** `dev.grp.sylow.flags.what-each-one-belongs-to`. 7 atoms.
   - Joins: [What does a group acting on copies of another group look like?](#wreath)

<a id="fusion"></a>

### What does a prime see of conjugacy in the whole group?

After: [What controls a soluble group from within?](#solvable) · [What are the symmetries of a group itself?](#aut) · [Why is something counted the same number of times over every point?](#fibres) · [What does a homomorphism forget, and what does it keep?](#homs) · [How much of a finite group can be read off at one prime?](#sylow) · [What are the subgroups of a group with one generator?](#cyclic)

Together with: [What does a choice of representatives leave behind when it is not a homomorphism?](#cocycle)

1. **When does a normal complement at a prime exist?** 5 atoms.
2. **What does the transfer map compute?** 5 atoms.
3. **What are the groups whose Sylow subgroups are all cyclic?** *(tangent)* 7 atoms.
   - *Missing, statement:* Alperin's fusion theorem: conjugation of subsets of a Sylow subgroup is a chain of conjugations in normalisers of its subgroups. The atlas asks whether the pattern can be studied without the group. This is the first theorem of that study.
   - *Missing, statement:* Frobenius's criterion for a normal $p$-complement. The library has Burnside's; the reading compares them.
   - *Missing, definition:* A fusion system on a finite $p$-group, with the fusion system of a group. Needed to state the question of the inquiry at all.

<a id="dimension-subgroups"></a>

### What does linear algebra see of a group of prime power order?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [How far is a group from commuting, and how is the distance measured?](#nilpotent) · [When is a group a product of two of its subgroups?](#direct) · [What do the laws of a group already force?](#group-laws) · [How do subgroups sit together?](#subgroups)

Together with: [Can the groups of prime power order be sorted at all?](#p-groups) · [What does a group of matrices do to projective space?](#gl)

1. **When is a $p$-group a vector space?** 12 atoms.
2. **How does a code correct an error?** *(bridge)* 7 atoms.
   - Joins: [Can the groups of prime power order be sorted at all?](#p-groups) · [How can a message survive errors?](probability.md#noisy)
3. **What does the $p$-th power map do?** 5 atoms.
   - *Missing, statement:* The Lie ring attached to a central series: the commutator induces a bracket on the sum of the factors. Carries "linear algebra sees" beyond elementary abelian groups; also the bridge to Lie algebras.
   - *Missing, statement:* A $p$-group of maximal class of order $p^n$ is generated by two elements and has exactly one normal subgroup of each index $p^k$ with $2 \le k \le n$. A place to see that the sorting never becomes a list.

<a id="p-groups"></a>

### Can the groups of prime power order be sorted at all?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When, and why, does a number prove that a thing is there?](#fixed-points) · [What does linear algebra see of a group of prime power order?](#dimension-subgroups) · [Why is something counted the same number of times over every point?](#fibres) · [What does the order of one element know?](#order-of-element) · [What are the subgroups of a group with one generator?](#cyclic)

Together with: [How many groups have a given number of elements?](#small-groups)

1. **What do the maximal subgroups of a $p$-group meet in?** 8 atoms.
2. **How many subgroups of each order are there?** 8 atoms.
3. **Which groups of order $p^3$ are there?** 10 atoms.
4. **Which $p$-groups have a cyclic subgroup of index $p$?** 10 atoms.
5. **What does the commutator make of a group with small centre?** 15 atoms.
6. **What are the fourteen groups of order sixteen?** 5 atoms.
7. **How large can the automorphism group be?** *(tangent)* 8 atoms.
   - *Missing, proof:* Gaschütz: a finite $p$-group of order at least $p^2$ has an outer automorphism of order a power of $p$. `grp.pgroups.outer-automorphism-of-p-power-order` proves the abelian case only.
8. **What are the symmetries of a small $p$-group?** *(tangent)* 6 atoms.

## Permutations

Cycles, signs, blocks, and the groups that move points as they like.

<a id="cycles"></a>

### What does the shape of a permutation decide?

After: [How do subgroups sit together?](#subgroups) · [Why is something counted the same number of times over every point?](#fibres) · [When, and why, does a number prove that a thing is there?](#fixed-points) · [What does a homomorphism forget, and what does it keep?](#homs) · [What does the index of a subgroup control?](#index)

Together with: [Why is the alternating group simple?](#alternating)

1. **How is a permutation cut into cycles?** 9 atoms.
2. **When are two permutations conjugate?** 8 atoms.
3. **What is the sign?** 12 atoms.
4. **What generates the symmetric group?** 6 atoms.
5. **How many cycles has a permutation on average?** 3 atoms.

<a id="alternating"></a>

### Why is the alternating group simple?

After: [What does the shape of a permutation decide?](#cycles) · [What does a homomorphism forget, and what does it keep?](#homs) · [Why is something counted the same number of times over every point?](#fibres) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [When, and why, does a number prove that a thing is there?](#fixed-points) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group)

Together with: [Why has the symmetric group on six points one symmetry too many?](#outer-six)

1. **How does one three-cycle bring all the others?** 6 atoms.
2. **Which normal subgroups has the symmetric group?** 7 atoms.
3. **Which classes split in the alternating group?** 7 atoms.
4. **How small can the index of a subgroup be?** 7 atoms.
5. **What happens when there are infinitely many points?** *(tangent)* 5 atoms.

<a id="blocks"></a>

### When can the points be divided into blocks that the group respects?

After: [What does a homomorphism forget, and what does it keep?](#homs)

Together with: [When is a group a product of two of its subgroups?](#direct)

1. **What does a block know about a stabiliser?** 6 atoms.
2. **How is a group with blocks built from smaller ones?** 3 atoms.

<a id="primitive"></a>

### What are the actions without blocks made of?

After: [What does the shape of a permutation decide?](#cycles) · [When, and why, does a number prove that a thing is there?](#fixed-points) · [What does linear algebra see of a group of prime power order?](#dimension-subgroups) · [How does one count things that a group confuses?](#orbit-counting) · [When can the points be divided into blocks that the group respects?](#blocks) · [What do the laws of a group already force?](#group-laws)

1. **What does a normal subgroup do in a primitive group?** 6 atoms.
2. **Which primitive groups are affine?** 6 atoms.
3. **How small must a primitive group be?** 5 atoms.
4. **What do the orbits on pairs draw?** 4 atoms.
   - *Missing, statement:* The theorem of O'Nan and Scott: the types of finite primitive groups by their socle. The answer to the inquiry's question. The library has the affine case and the product action only.

<a id="multiply"></a>

### How many points can a group send wherever it likes?

After: [How does one count things that a group confuses?](#orbit-counting) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [What does a homomorphism forget, and what does it keep?](#homs)

Together with: [What does a group of matrices do to projective space?](#gl) · [Which groups can be the symmetries of a pattern or a solid?](#rotations)

1. **What does two-fold transitivity force?** 7 atoms.
2. **Which groups are sharply transitive on triples?** 6 atoms.
3. **What is a group in which only the identity fixes two points?** 4 atoms.
   - *Missing, statement:* Zassenhaus's theorem on sharply 2-transitive finite groups: they come from near-fields (statement and the reduction to an elementary abelian normal subgroup). The library has the examples and Frobenius groups, not the reason the examples are all.

<a id="outer-six"></a>

### Why has the symmetric group on six points one symmetry too many?

After: [What does the shape of a permutation decide?](#cycles) · [Why is the alternating group simple?](#alternating) · [What are the symmetries of a group itself?](#aut) · [How many points can a group send wherever it likes?](#multiply) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [What does a homomorphism forget, and what does it keep?](#homs)

1. **When is an automorphism conjugation by a permutation?** 8 atoms.
2. **How do six points give six other points?** 8 atoms.

<a id="perm-machine"></a>

### How can a machine know a huge group from two permutations?

After: [What does a group look like through its action on the cosets of a subgroup?](#coset-actions)

1. **What does a base with stabilisers say about the order?** 2 atoms.
   - *Missing, statement:* Schreier's lemma turned into the algorithm of Schreier and Sims, with its invariant and its proof of termination. The reading is about this algorithm and it is not in the library (only fr/135 and the base bound).
   - *Missing, example:* The Schreier–Sims run for the group of the $2\times2\times2$ cube. One worked case the reader can follow by hand.

## Groups of matrices

Linear groups through what they move: lines, flags, mirrors and lattices.

<a id="gl"></a>

### What does a group of matrices do to projective space?

After: [What can be said when things are only compared?](logic.md#order-laws) · [What does it cost to choose?](logic.md#choice) · [What are the subgroups of a group with one generator?](#cyclic) · [How many points can a group send wherever it likes?](#multiply) · [Why do all bases have the same size?](linear.md#dimension) · [What do the laws of a group already force?](#group-laws)

Together with: [How does one show that no normal subgroup is hidden?](#simplicity) · [Which groups can be the symmetries of a pattern or a solid?](#rotations)

1. **How many invertible matrices are there?** 7 atoms.
2. **What do transvections generate?** 9 atoms.
3. **How does the group act on lines?** 9 atoms.
4. **How are the elements of $\mathrm{GL}_2$ over a finite field sorted?** 9 atoms.
5. **What are the smallest groups of matrices?** *(tangent)* 7 atoms.

<a id="flags"></a>

### How do flags organise all invertible matrices?

After: [What does a group of matrices do to projective space?](#gl) · [What does a homomorphism forget, and what does it keep?](#homs) · [What can be said when things are only compared?](logic.md#order-laws) · [When does a subgroup map isomorphically onto the quotient?](#complements) · [What does it cost to choose?](logic.md#choice) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions)

1. **What stabilises a flag?** 9 atoms.
2. **How many double cosets do the triangular matrices have?** 9 atoms.
3. **Which axioms does this pattern satisfy?** 1 atoms.
   - *Missing, definition:* A building as a set of chambers with a distance in a Coxeter group. The question of the atlas "of which geometry is it the shadow" cannot be stated without it.
   - *Missing, statement:* A group with a BN-pair acts strongly transitively on a building, and a strongly transitive action on a thick building gives a BN-pair. The answer.

<a id="rotations"></a>

### Which groups can be the symmetries of a pattern or a solid?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [What are the subgroups of a group with one generator?](#cyclic) · [Why is something counted the same number of times over every point?](#fibres) · [What do the groups of the solids show?](#larger-specimens) · [What does a group of matrices do to projective space?](#gl) · [How does one count things that a group confuses?](#orbit-counting)

1. **What are the motions of a space?** 9 atoms.
2. **Which finite groups turn a sphere?** 9 atoms.
3. **Which rotations can a lattice have?** 4 atoms.
4. **Why must a full turn sometimes be made twice?** 5 atoms.
   - *Missing, statement:* The seventeen plane crystallographic groups up to isomorphism (with the point groups and the lattice types; classification proved for one point group in full). The library stops at the possible rotations.
   - *Missing, statement:* Bieberbach's first theorem: a crystallographic group contains a lattice of translations of finite index. Turns a pattern into an extension; joins this inquiry to cocycles.
5. **Which finite groups lie on a circle?** *(tangent)* 8 atoms.

<a id="reflections"></a>

### What does a group generated by mirrors remember of its mirrors?

1. **How are the shortest words found?** 5 atoms.
2. **Which mirrors can meet?** 6 atoms.
3. **What does the element that turns everything over do?** 3 atoms.
   - *Missing, statement:* A Coxeter group acts faithfully on its Tits cone, so every Coxeter group is linear. The library proves the relations for finite groups; the infinite ones need this.

<a id="integer-matrices"></a>

### What does a group of integer matrices inherit from the real matrices around it?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [What does a group look like from the tree it acts on?](#trees) · [Why is every subgroup of a free group free?](#free)

1. **What are the integer matrices of determinant one made of?** 5 atoms.
2. **When do two matrices play ping-pong?** *(tangent)* 5 atoms.
   - *Missing, statement:* Congruence subgroups: reduction $\mathrm{SL}_n(\mathbb{Z}) \to \mathrm{SL}_n(\mathbb{Z}/m)$ is onto. Needed for every statement about finite quotients of integer matrices.
   - *Missing, statement:* The congruence subgroup property fails for $\mathrm{SL}_2(\mathbb{Z})$ (a subgroup of finite index that is not a congruence subgroup). The surprise on which the inquiry turns; holds from free quotients already in the library.

## Simple groups

How one shows that nothing is hidden, and which small orders allow it.

<a id="simplicity"></a>

### How does one show that no normal subgroup is hidden?

After: [What does a group of matrices do to projective space?](#gl) · [How many points can a group send wherever it likes?](#multiply) · [What does the shape of a permutation decide?](#cycles) · [What does a homomorphism forget, and what does it keep?](#homs) · [Why do all bases have the same size?](linear.md#dimension) · [What controls a soluble group from within?](#solvable)

Together with: [How does an order betray that a group is not simple?](#no-simple-order)

1. **What does an action with a good stabiliser prove?** 8 atoms.
2. **Which matrix groups are simple?** 6 atoms.
3. **When are two simple groups the same?** 13 atoms.
   - *Missing, proof:* $\mathrm{GL}_4(\mathbb{F}_2) \cong A_8$. `grp.linear.exceptional-isomorphisms` lists it and leaves this row unproved.
4. **Which simple groups are not in any family?** 4 atoms.

<a id="small-groups"></a>

### How many groups have a given number of elements?

After: [How much of a finite group can be read off at one prime?](#sylow) · [Why is something counted the same number of times over every point?](#fibres) · [What are the subgroups of a group with one generator?](#cyclic) · [When does a subgroup map isomorphically onto the quotient?](#complements) · [What are the symmetries of a group itself?](#aut) · [What does the order of one element know?](#order-of-element)

Together with: [How does an order betray that a group is not simple?](#no-simple-order)

1. **How many groups have order $pq$?** **Exists:** `dev.grp.sylow.order-pq.how-many-groups`. 7 atoms.
2. **What are the groups of order up to fifteen?** 9 atoms.
3. **What are the groups of order $p^2q$?** 8 atoms.
4. **Which orders allow only one group?** 3 atoms.
5. **Which numbers tell two groups apart?** *(tangent)* 4 atoms.
6. **What do the data sheets of small groups have in common?** *(tangent)* 12 atoms.

<a id="no-simple-order"></a>

### How does an order betray that a group is not simple?

After: [How much of a finite group can be read off at one prime?](#sylow) · [Why is something counted the same number of times over every point?](#fibres) · [What does a homomorphism forget, and what does it keep?](#homs) · [When, and why, does a number prove that a thing is there?](#fixed-points) · [How many groups have a given number of elements?](#small-groups) · [What controls a soluble group from within?](#solvable)

1. **What does a number forbid?** **Exists:** `dev.grp.sylow.simple-orders.what-a-number-forbids`. 9 atoms.
2. **Why is there only one simple group of order sixty?** **Exists:** `dev.grp.sylow.order-sixty.only-one-simple-group`. 6 atoms.
3. **How is a group of order 168 pinned down?** 5 atoms.
4. **What do representations prove about orders?** 4 atoms.
   - *Missing, statement:* Brauer and Fowler: finitely many finite simple groups have an involution with a given centraliser. The first step from counting to the classification; the atlas asks for it.

## Words and relations

Free groups, presentations, and what can and cannot be read from them.

<a id="free"></a>

### Why is every subgroup of a free group free?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [How do subgroups sit together?](#subgroups) · [What do the laws of a group already force?](#group-laws) · [What are the subgroups of a group with one generator?](#cyclic) · [What does it cost to choose?](logic.md#choice) · [Which spaces lie evenly over a given one?](topology.md#coverings)

Together with: [What does a group look like from the tree it acts on?](#trees) · [What can a finite graph say about a subgroup of a free group?](#folding)

1. **What is a word that cannot be shortened?** 8 atoms.
2. **Which maps does a free group allow?** 7 atoms.
3. **What do the subgroups look like as graphs?** 9 atoms.
4. **When do two free generators appear unasked?** 6 atoms.
5. **What commutes with a word?** 9 atoms.
6. **How does one tell the rank of a free group?** 9 atoms.

<a id="folding"></a>

### What can a finite graph say about a subgroup of a free group?

After: [Why is every subgroup of a free group free?](#free) · [What does a homomorphism forget, and what does it keep?](#homs) · [How do subgroups sit together?](#subgroups) · [What does a group look like through its action on the cosets of a subgroup?](#coset-actions) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group)

1. **How is a graph folded until it tells the truth?** 7 atoms.
2. **How large is an intersection?** 6 atoms.
3. **How is a subgroup of finite index counted?** 4 atoms.

<a id="presentations"></a>

### What does a list of relations know about its group?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [How do subgroups sit together?](#subgroups) · [Why is every subgroup of a free group free?](#free) · [What do the laws of a group already force?](#group-laws) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [What are the symmetries of a group itself?](#aut)

1. **What is the largest group that obeys given relations?** 7 atoms.
2. **When are two presentations the same group?** 9 atoms.
3. **How is a familiar group recognised from its relations?** 11 atoms.
4. **When does a table of cosets come to an end?** 8 atoms.
5. **Can innocent relations kill a group?** *(tangent)* 4 atoms.
6. **What do the abelian quotients of a presentation show?** *(tangent)* 11 atoms.
7. **How is a presentation written for a group already built?** 9 atoms.

<a id="burnside"></a>

### When do bounds on the orders of elements make a group finite?

After: [What can a finite graph say about a subgroup of a free group?](#folding) · [Why is every subgroup of a free group free?](#free)

1. **Which small exponents are safe?** 2 atoms.
2. **Why are groups of matrices no counterexamples?** 2 atoms.
   - *Missing, proof:* Groups of exponent 3 and of exponent 4 with finitely many generators are finite. grp.free.burnside-small-exponents quotes both; exponent 3 has a short proof.
3. **How does a short list of relations leave an infinite group?** 4 atoms.

<a id="undecidable-words"></a>

### What can no procedure decide about a presentation?

After: [What can a finite graph say about a subgroup of a free group?](#folding) · [Why is every subgroup of a free group free?](#free) · [What does a homomorphism forget, and what does it keep?](#homs)

1. **When do finite quotients decide equality of words?** 5 atoms.
   - *Missing, statement:* A finitely presented group with unsolvable word problem exists (Novikov–Boone), with the embedding steps from a machine to HNN extensions. The library has HNN extensions and halting, and nothing that joins them.
   - *Missing, statement:* The theorem of Adian and Rabin: no procedure decides a Markov property. The inquiry's strongest answer.

## Groups seen from afar

A group as a space: trees, growth, negative curvature, averages.

<a id="trees"></a>

### What does a group look like from the tree it acts on?

After: [Why is every subgroup of a free group free?](#free) · [What does a homomorphism forget, and what does it keep?](#homs) · [What does a list of relations know about its group?](#presentations) · [What do the laws of a group already force?](#group-laws) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group)

1. **Which groups act freely on a tree?** 7 atoms.
2. **What does a product over a common subgroup look like?** 9 atoms.
3. **What if a group is glued to itself?** 4 atoms.
4. **Why is the modular group a free product?** 5 atoms.
   - *Missing, statement:* The structure theorem of Bass and Serre: a group acting on a tree is the fundamental group of a graph of groups. The library has the two one-edge cases only.
   - *Missing, statement:* Kurosh's theorem on subgroups of free products. The natural first use of the structure theorem.

<a id="shape"></a>

### What does a group look like from far away?

After: [Why is every subgroup of a free group free?](#free) · [How do subgroups sit together?](#subgroups)

1. **Do the generators matter?** 4 atoms.
2. **How fast can a group grow?** 3 atoms.
   - *Missing, statement:* Gromov's theorem on polynomial growth (quoted), with the theorem of Milnor and Wolf for solvable groups proved. Two readings already speak of growth types and cannot say which groups grow polynomially.
   - *Missing, definition:* The number of ends of a finitely generated group, with $0, 1, 2$ or infinitely many. The atlas asks what can be seen at infinity.
   - *Missing, statement:* A group with two ends is virtually infinite cyclic. First theorem about ends.

<a id="negative"></a>

### What does negative curvature force on a group?

After: [Why is every subgroup of a free group free?](#free) · [What does a group look like from far away?](#shape) · [What if there is more than one parallel?](geometry.md#hyperbolic)

1. **Why are all triangles thin?** 4 atoms.
2. **How is the word problem solved at a glance?** 3 atoms.
3. **What do single elements do?** 4 atoms.
4. **What is at infinity?** 2 atoms.

<a id="amenable"></a>

### Which infinite groups can be averaged over?

After: [Why is every subgroup of a free group free?](#free) · [What does a group look like from far away?](#shape)

1. **How can a ball be cut into two balls?** 5 atoms.
2. **Which groups allow a mean?** 4 atoms.
3. **What does a random walk know about amenability?** 1 atoms.
4. **Can a group be amenable without being built from the obvious ones?** 2 atoms.
   - *Missing, definition:* Kazhdan's property (T). The atlas's opposite of amenability; nothing in the library.
   - *Missing, statement:* A discrete amenable group with property (T) is finite; $\mathrm{SL}_3(\mathbb{Z})$ has property (T) (the second part quoted). Gives the opposite its content and a bridge to expanders.

<a id="braids"></a>

### What do strands know that permutations forget?

After: [How does one prove that a knot cannot be undone?](topology.md#knots)

1. **What are the relations between crossings?** 5 atoms.
2. **How does a braid act on loops?** 4 atoms.
3. **Which braids close to the same knot?** *(bridge)* 4 atoms.
   - Joins: [How does a solution of the Yang–Baxter equation tie a knot?](algebra.md#yang-baxter)
   - *Missing, proof:* Markov's theorem: braids with isotopic closures are joined by conjugations and stabilisations. `grp.braids.markov` quotes the hard direction, and two readings rest on it.

## Groups acting on vectors

Averages, traces and what they prove; then the cases where averaging fails.

<a id="complete-reducibility"></a>

### When does a linear action fall into pieces?

After: [What can be said when things are only compared?](logic.md#order-laws) · [What does it cost to choose?](logic.md#choice) · [When does every module fall into simple ones?](rings.md#semisimple) · [What does a choice of representatives leave behind when it is not a homomorphism?](#cocycle)

Together with: [Why does the trace remember the whole representation?](#characters)

1. **What does averaging buy?** 6 atoms.
2. **What can commute with an irreducible action?** 6 atoms.
3. **What is the group algebra?** 3 atoms.
4. **What does averaging prove, and over what may one average?** *(bridge)* 10 atoms.
   - Joins: [When do finitely many invariants suffice?](rings.md#invariants) · [When does every module fall into simple ones?](rings.md#semisimple) · [Which infinite groups can be averaged over?](#amenable) · [When does the average over time equal the average over space?](dynamics.md#ergodic)

<a id="characters"></a>

### Why does the trace remember the whole representation?

After: [When does a linear action fall into pieces?](#complete-reducibility)

1. **Why are characters orthogonal?** 6 atoms.
2. **How is a character table filled in?** 5 atoms.
3. **Which numbers can be degrees?** 4 atoms.
4. **What do characters count?** 4 atoms.

<a id="induction"></a>

### How do the representations of a subgroup produce those of the group?

After: [When does a linear action fall into pieces?](#complete-reducibility)

1. **What is adjoint to restriction?** 3 atoms.
2. **What do two subgroups do to an induced representation?** 3 atoms.
3. **Do small subgroups give everything?** 3 atoms.
4. **What do characters prove about groups that counting does not?** *(bridge)* 3 atoms.
   - Joins: [How does an order betray that a group is not simple?](#no-simple-order)

<a id="symmetric-reps"></a>

### What do the representations of the symmetric groups count?

After: [When does a linear action fall into pieces?](#complete-reducibility) · [When does every module fall into simple ones?](rings.md#semisimple)

1. **Where do the irreducible ones live?** 4 atoms.
2. **How are their characters computed?** 4 atoms.
3. **How do matrices and permutations determine each other on tensors?** *(bridge)* 2 atoms.
   - Joins: [Why does $\mathfrak{sl}_2$ control so much?](algebra.md#sl2)

<a id="finite-lie-reps"></a>

### What are the representations of the two by two matrices over a finite field?

After: [Why does the trace remember the whole representation?](#characters) · [How do the representations of a subgroup produce those of the group?](#induction) · [What does a group of matrices do to projective space?](#gl) · [What do its maps to the circle know about an abelian group?](#duality-ab)

1. **Which come from the triangular matrices?** 3 atoms.
2. **Which do not?** 4 atoms.
   - *Missing, statement:* The principal series and cuspidal pattern for $\mathrm{GL}_n(\mathbb{F}_q)$: every irreducible lies in the induction of a cuspidal of a Levi subgroup. Says what of the $2\times2$ case is general.

<a id="modular-reps"></a>

### What goes wrong when the characteristic divides the order?

After: [When does a linear action fall into pieces?](#complete-reducibility) · [What is left of a ring when its simple modules see nothing?](rings.md#radical) · [Why does the trace remember the whole representation?](#characters) · [When does every module fall into simple ones?](rings.md#semisimple)

1. **What is left of simplicity?** 4 atoms.
2. **How are the projective modules sized?** 4 atoms.
3. **What does reduction modulo $p$ remember?** 3 atoms.
4. **When are there finitely many modules?** 1 atoms.
   - *Missing, definition:* Blocks of a group algebra and the defect group. The last step of the inquiry: how the modules are linked.
   - *Missing, statement:* Brauer's first main theorem. What the defect groups are for.

## Groups one can hold in the hand

A cabinet of specimens. Each reading is one group seen from every side the tree has offered.

<a id="small-specimens"></a>

### What can one group show?

After: [What does a homomorphism forget, and what does it keep?](#homs) · [When does a subgroup map isomorphically onto the quotient?](#complements) · [When can the fibres themselves be multiplied, so that they form a group?](#quotient-group) · [What does a list of relations know about its group?](#presentations) · [What does the index of a subgroup control?](#index) · [How does one count things that a group confuses?](#orbit-counting)

Together with: [How many groups have a given number of elements?](#small-groups)

1. **What does the triangle show?** 9 atoms.
2. **What does the square show?** 13 atoms.
3. **What does the quaternion group show?** 11 atoms.
4. **What are the symmetries of a polygon?** 23 atoms.
5. **What are the dicyclic groups?** *(tangent)* 11 atoms.

<a id="larger-specimens"></a>

### What do the groups of the solids show?

After: [What does the shape of a permutation decide?](#cycles) · [What does a homomorphism forget, and what does it keep?](#homs) · [How does one count things that a group confuses?](#orbit-counting) · [Why is something counted the same number of times over every point?](#fibres) · [What does the index of a subgroup control?](#index) · [When, and why, does a number prove that a thing is there?](#fixed-points)

1. **What does the tetrahedron show?** 9 atoms.
2. **What does the cube show?** 11 atoms.
3. **What does the icosahedron show?** 9 atoms.
4. **Which groups hide between $S_4$ and $\mathrm{GL}_2(3)$?** 11 atoms.
5. **What does the plane with seven points show?** 5 atoms.
