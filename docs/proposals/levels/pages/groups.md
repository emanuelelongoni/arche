<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Groups

A tree whose root is the action. Everything above the root is an answer to one of two questions: what does a group look like through what it acts on, and how is it put together from smaller ones.

## First words

From a multiplication table to every cyclic group. The only prerequisites are integers and proof.

<a id="group-laws"></a>

### What do the laws of a group already force?

1. **Why does one cancellation law shape the whole table?** 11 atoms.
2. **How little must one assume to have a group?** 12 atoms.
3. **Why may brackets be forgotten?** 7 atoms.
   - *Needs, traced:* [How little must one assume to have a group?](#group-laws) · [Why does one cancellation law shape the whole table?](#group-laws)
4. **Can every set be made into a group?** *(tangent)* 4 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice)

<a id="order-of-element"></a>

### What does the order of one element know?

1. **When do the powers of an element come back?** 8 atoms.
   - *Needs, traced:* [Why may brackets be forgotten?](#group-laws)
2. **What is the order of a product of commuting elements?** 9 atoms.
   - *Needs, traced:* [Why may brackets be forgotten?](#group-laws) · [When do the powers of an element come back?](#order-of-element)
3. **How is an element made from pieces of prime power order?** 3 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why may brackets be forgotten?](#group-laws) · [What is the order of a product of commuting elements?](#order-of-element) · [When do the powers of an element come back?](#order-of-element)
4. **What do small exponents force?** *(tangent)* 5 atoms.
   - *Needs, traced:* [Why may brackets be forgotten?](#group-laws) · [Why does one cancellation law shape the whole table?](#group-laws)
5. **Why do elements of order two decide a parity?** 5 atoms.
   - *Needs, traced:* [Why may brackets be forgotten?](#group-laws)

<a id="cyclic"></a>

### What are the subgroups of a group with one generator?

1. **What are the subgroups of the integers?** 6 atoms.
   - *Needs, traced:* [When do the powers of an element come back?](#order-of-element) · [How does one test for a subgroup?](#subgroups)
2. **Why has a cyclic group one subgroup for each divisor?** 9 atoms.
   - *Needs, traced:* [What are the subgroups of the integers?](#cyclic) · [Why may brackets be forgotten?](#group-laws) · [When do the powers of an element come back?](#order-of-element)
3. **Which counts betray a cyclic group?** 10 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why may brackets be forgotten?](#group-laws) · [When do the powers of an element come back?](#order-of-element)
4. **Why are the units modulo a prime cyclic?** 6 atoms.
   - *Needs, traced:* [Which counts betray a cyclic group?](#cyclic)
5. **How is the cyclic structure of the units modulo n found?** *(bridge)* 11 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](#cyclic)

<a id="subgroups"></a>

### How do subgroups sit together?

1. **How does one test for a subgroup?** 11 atoms.
   - *Needs, traced:* [How little must one assume to have a group?](#group-laws)
2. **What does a set of elements generate?** 8 atoms.
   - *Needs, traced:* [Why may brackets be forgotten?](#group-laws) · [What does every closed family of sets share?](logic.md#order-laws) · [How does one test for a subgroup?](#subgroups)
3. **When is there a maximal subgroup, and when not?** 8 atoms.
   - *Needs, traced:* [What are the subgroups of the integers?](#cyclic) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [How does one test for a subgroup?](#subgroups) · [What does a set of elements generate?](#subgroups)
4. **What does the lattice of subgroups remember of the group?** *(tangent)* 11 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic)
   - *Missing, example:* Two non-isomorphic groups with isomorphic subgroup lattices, with the lattice isomorphism written out. The reading asks what is remembered and needs one thing that is forgotten.
5. **Which laws hold in every lattice of subgroups?** *(tangent)* 8 atoms.
   - *Needs, traced:* [Which subgroups does a quotient have?](#homs) · [What are the parts and quotients of an order?](logic.md#order-laws) · [What does the lattice of subgroups remember of the group?](#subgroups) · [What does a set of elements generate?](#subgroups)

## The same number over every point

Cosets, orbits and fixed points: one map with equal fibres, met again and again. The first inquiry of the library lives here.

<a id="fibres"></a>

### Why is something counted the same number of times over every point?

Because one subgroup moves each fibre about, freely and leaving nothing out. In every formula with a quotient in it, a map leaves a set on which a group acts, and what is counted over a point is a fibre of that map. For Lagrange the subgroup is $H$, for an orbit it is the stabiliser $G_x$, for a product of subgroups it is $H \cap K$. A fibre is therefore a copy of a subgroup that has lost its identity, and its size is the number one divides by.

*What belongs here.* A reading belongs if its subject is a fibre of a map made from a group: why the fibres are alike, what a fibre is, or what remains when they cannot be counted. Sums over unequal fibres belong to orbit counting and to double cosets under the index. Multiplying the fibres themselves belongs to quotient groups.

1. **Why do all the cosets of a subgroup have the same size?** **Exists:** `dev.grp.cosets.lagrange.equal-cosets`. 6 atoms.
   - *Answer:* Multiplication by $g$ carries $H$ onto $gH$ and can be undone, so every coset is a copy of $H$. That the copies do not overlap is the other half, and it is where $H$ must be a subgroup.
   - *Opening:* The multiples of three slide along the number line and only three sets ever appear. In $S_3$, a far less orderly group, the same happens with $\lbrace e, (1\,2) \rbrace$.
   - *Afterwards the reader can* prove Lagrange's theorem, and say which half of the proof fails for a subset that is not a subgroup
   - *Afterwards the reader can* decide from $a^{-1}b$ alone whether $aH$ and $bH$ are the same coset
   - *Afterwards the reader can* explain why a divisor of $|G|$ need not be the order of a subgroup
   - *Leads to* [How do you count orbits when the stabilisers differ?](#orbit-counting): There the pieces are no longer equal, and the count becomes an average.
2. **Why are the fibres of an orbit map cosets?** **Exists:** `dev.grp.actions.orbit-map.fibres-are-cosets`. 4 atoms.
   - *Answer:* If $g$ and $h$ both carry $x$ to $y$, then $h^{-1}g$ leaves $x$ alone. So one solution $h$ gives them all as the coset $hG_x$, and every point that is reached at all is reached equally often.
   - *Opening:* Ask each of the six permutations of $1, 2, 3$ only where it sends $1$. The answers form three piles of two, and only one of the piles is a subgroup.
   - *Afterwards the reader can* find every element that carries $x$ to $y$ from a single one
   - *Afterwards the reader can* compute the size of an orbit from a stabiliser, and of a stabiliser from an orbit
   - *Afterwards the reader can* recognise the fibres of a homomorphism and the conjugators of two elements as the same theorem
   - *Afterwards the reader can* explain why moves that cannot be undone break the count
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The answer is stated with cosets, and the count uses that they have one size.
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): The sheets over a point are again the cosets of a subgroup, of a fundamental group.
3. **How large is a product of two subgroups?** **Exists:** `dev.grp.cosets.product-formula.size`. 3 atoms.
   - *Answer:* $HK$ is a union of cosets of $K$, one for each coset of $H \cap K$ in $H$, so $|HK|\,|H \cap K| = |H|\,|K|$. The formula holds whether or not $HK$ is a subgroup, and counting is a good way to find out which.
   - *Opening:* In $S_3$ two subgroups of order two give four products, and no subgroup of $S_3$ has four elements.
   - *Afterwards the reader can* prove the formula by cutting $HK$ into cosets of $K$
   - *Afterwards the reader can* show by a count that two large subgroups must meet, or that they fill the group
   - *Afterwards the reader can* decide whether $HK$ is a subgroup by comparing it with $KH$
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The proof counts equal cosets of $K$ inside $HK$.
4. **How many ways can an element of $HK$ be written?** **Exists:** `dev.grp.cosets.product-formula.ambiguity`. 3 atoms.
   - *Answer:* Exactly $|H \cap K|$ ways, whichever element it is: from $hk$ one passes to $(hx)(x^{-1}k)$ with $x$ in both subgroups, and there is no other way. This is what the division in the product formula counts.
   - *Opening:* Multiply $A_3$ by itself. Nine products give three elements, and each comes up exactly three times.
   - *Afterwards the reader can* find all the ways of writing an element of $HK$ from one of them
   - *Afterwards the reader can* say where each hypothesis of the product formula is spent, and show the count going wrong for a subset
   - *Afterwards the reader can* see the product as an orbit of $H \times K$, and so recognise the formula as orbit and stabiliser again
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): The last section reads the count as an orbit with its stabiliser.
   - *Needs* [How large is a product of two subgroups?](#fibres): The formula is taken as known, and the question is what its denominator means.
   - *Leads to* [How often must two subgroups meet a double coset?](#index): Put $g$ between $h$ and $k$. The fibres stay even, but the subgroup now changes with $g$.
   - *Leads to* [How many solutions does a system of linear equations have?](linear.md#elimination): One solution of a linear system gives all the others by adding the kernel, for the same reason.
5. **What survives of the product formula without finiteness?** **Exists:** `dev.grp.cosets.product-formula.without-finiteness`. 3 atoms.
   - *Answer:* The matching of cosets survives: $h(H \cap K) \mapsto hK$ is one to one in every group. Read with indices it gives $[H : H \cap K] \le [G : K]$, and equality means $HK = G$ only while the indices are finite.
   - *Opening:* Put $6\mathbb{Z}$ and $10\mathbb{Z}$ into the product formula. Every number on the page becomes infinite, and yet something true about $2\mathbb{Z}$ and $30\mathbb{Z}$ is still in sight.
   - *Afterwards the reader can* separate the part of a proof that matches from the part that counts
   - *Afterwards the reader can* bound the index of an intersection, and say when the bound is reached
   - *Afterwards the reader can* produce an infinite group in which equal indices do not force $HK = G$
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): Indices multiply along a chain of subgroups.
   - *Needs* [How large is a product of two subgroups?](#fibres): The matching is the first half of the proof given there.
   - *Helped by* [How many ways can an element of $HK$ be written?](#fibres): It shows the other proofs of the formula, which do not survive.
   - *Leads to* [How do indices multiply and intersect?](#index): The bound is applied again and again, to several subgroups at once.
6. **What is a set on which a group acts without an origin?** *(bridge)* **Exists:** `dev.grp.actions.torsors.fibre-of-multiplication`. 6 atoms.
   - *Answer:* It is a copy of the group in which no element is entitled to be the identity. Choose any point as origin and it becomes the group; two choices differ by one element. Differences make sense before any choice, positions do not.
   - *Opening:* The ways of writing $g$ as $hk$ are as many as the elements of $H \cap K$, and look like it from each of themselves. But the set has no identity, and it is a coset in $H \times K$ only when $H \cap K$ is abelian.
   - *Afterwards the reader can* recognise a torsor among cosets, transporters, solutions of a linear equation and ordered bases
   - *Afterwards the reader can* turn a torsor into a group by choosing an origin, and say what changes with the choice
   - *Afterwards the reader can* explain why a section of a family of torsors is a choice of origin in every fibre at once
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): Transporters are the first examples.
   - *Needs* [How many ways can an element of $HK$ be written?](#fibres): The motivating fibre is the set of ways to write one element of $HK$.
   - *Leads to* [When does a family give every vector exactly one name?](linear.md#basis): The ordered bases of a space are a torsor, and a coordinate system is a choice of origin in it.
   - *Leads to* [What makes a section a homomorphism?](#complements): A section is a choice of origin in each coset, and one asks whether the choices can be made to multiply.
   - Joins: [What does a choice of basis let one say, and what does it hide?](linear.md#basis)
7. **When do two subgroups permute?** *(tangent)* 6 atoms.
   - *Answer:* Exactly when $HK$ is a subgroup, and normality of either is enough but not necessary. When they do permute, products behave as joins, and an intermediate subgroup splits along the same two factors.
   - *Opening:* In $D_4$ the subgroup generated by one reflection permutes with some subgroups and not with others. What does $HK = KH$ promise, if elements of $H$ and $K$ need not commute?
   - *Afterwards the reader can* use Dedekind's law to split a subgroup that lies between $H$ and $HK$
   - *Afterwards the reader can* show with $D_4$ that the law fails when neither subgroup contains the other
   - *Afterwards the reader can* prove that a maximal subgroup which permutes with its conjugates is normal
   - *Needs* [How large is a product of two subgroups?](#fibres): It asks when $HK$ is a subgroup, and answers with $HK = KH$.
8. **What does one gain by choosing a point in every coset?** *(tangent)* 4 atoms.
   - *Answer:* Coordinates. Every element of $G$ is $th$ in one way only, and choices for a chain of subgroups multiply to a choice for the whole chain. The price is that the chosen points need not form a subgroup, so the coordinates do not multiply as the elements do.
   - *Opening:* An hour and a number of minutes from $0$ to $59$ name each minute of the day once. The whole hours are a subgroup, the sixty numbers are chosen points in its cosets, and adding two times makes the minutes carry.
   - *Afterwards the reader can* choose a transversal, and write any element in the coordinates it gives
   - *Afterwards the reader can* build a transversal of $K$ in $G$ from one of $H$ in $G$ and one of $K$ in $H$
   - *Afterwards the reader can* say what a transversal must satisfy to be a subgroup, and show one that cannot be
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): One point is chosen in each coset.
   - *Helped by* [How many ways can an element of $HK$ be written?](#fibres): The factorisation of $HK$ through a transversal is a fourth proof of the count.
   - *Leads to* [What is a complement?](#complements): A transversal that is a subgroup is a complement, and that is a rare gift.
   - *Leads to* [What does a section fail by?](#cocycle): The carry is what the choice leaves behind.

<a id="coset-actions"></a>

### What does a group look like through its action on the cosets of a subgroup?

1. **Is every transitive action an action on cosets?** **Exists:** `dev.grp.actions.coset-action.every-transitive-action`. 6 atoms.
   - *Needs, traced:* [What does the action on cosets forget?](#coset-actions) · [When do two subgroups give the same action?](#coset-actions) · [Which maps respect the action?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [Why may brackets be forgotten?](#group-laws)
2. **What does the action on cosets forget?** **Exists:** `dev.grp.actions.coset-spaces.kernel-is-the-core`. 6 atoms.
   - *Needs, traced:* [When do two subgroups give the same action?](#coset-actions) · [How does one test for a subgroup?](#subgroups)
3. **When do two subgroups give the same action?** **Exists:** `dev.grp.actions.coset-spaces.conjugate-subgroups`. 7 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres)
4. **Which maps respect the action?** 7 atoms.
   - *Needs, traced:* [When do two subgroups give the same action?](#coset-actions)
5. **What are the maps out of a set on which a group acts transitively?** *(bridge)* 8 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [Why are the fibres of an orbit map cosets?](#fibres)

<a id="orbit-counting"></a>

### How does one count things that a group confuses?

1. **How do you count orbits when the stabilisers differ?** **Exists:** `dev.grp.actions.burnside.counting-orbits`. 6 atoms.
   - *Needs, traced:* [What does a prime see of a group action?](#fixed-points)
2. **How many necklaces, bracelets and coloured cubes are there?** 6 atoms.
   - *Needs, traced:* [How do you count orbits when the stabilisers differ?](#orbit-counting) · [When do the powers of an element come back?](#order-of-element)
3. **How likely is it that two elements commute?** *(tangent)* 7 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points) · [What does a prime see of a group action?](#fixed-points) · [When may an argument pass from the quotient to the group?](#quotient-group)
4. **How many conjugates has a subgroup or an element?** 10 atoms.
5. **What becomes of a conjugacy class in a normal subgroup?** *(tangent)* 8 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [When do two subgroups permute?](#fibres) · [How large is a product of two subgroups?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points) · [What does a prime see of a group action?](#fixed-points) · [Why may brackets be forgotten?](#group-laws)

<a id="index"></a>

### What does the index of a subgroup control?

1. **How do indices multiply and intersect?** 10 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres)
2. **Why is a subgroup of index two normal?** 10 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres)
3. **When does a subgroup of small index force a normal one?** **Exists:** `dev.grp.actions.n-factorial.small-index`. 5 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [What does the action on cosets forget?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [How do indices multiply and intersect?](#index)
4. **Why is a subgroup of smallest prime index normal?** **Exists:** `dev.grp.actions.smallest-prime-index.image-or-orbits`. 4 atoms.
   - *Needs, traced:* [What does the action on cosets forget?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How do indices multiply and intersect?](#index) · [When does a subgroup of small index force a normal one?](#index)
5. **How often must two subgroups meet a double coset?** **Exists:** `dev.grp.cosets.double-cosets.count`. 9 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [When do blocks multiply?](#quotient-group)

<a id="fixed-points"></a>

### When, and why, does a number prove that a thing is there?

1. **What does a prime see of a group action?** **Exists:** `dev.grp.actions.fixed-point-congruence.modulo-p`. 12 atoms.
2. **How does turning a word round prove Cauchy's theorem?** **Exists:** `dev.grp.actions.cauchy.rotating-tuples`. 5 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres)
3. **What does a group learn by conjugating itself?** **Exists:** `dev.grp.actions.class-equation.conjugating-itself`. 12 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points)
4. **What do rings of beads know about prime numbers?** *(tangent)* **Exists:** `dev.grp.actions.lucas-congruence.rings-of-beads`. 5 atoms.
   - *Needs, traced:* [What does a prime see of a group action?](#fixed-points)

## What may be set equal to one

Homomorphisms, normal subgroups and the maps that a quotient forces.

<a id="quotient-group"></a>

### When can the fibres themselves be multiplied, so that they form a group?

1. **When do blocks multiply?** **Exists:** `dev.grp.cosets.normal-subgroups.blocks-that-multiply`. 5 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres)
2. **How do the cosets form a group?** **Exists:** `dev.grp.cosets.quotient-group.cosets-form-a-group`. 5 atoms.
3. **How is normality tested without testing everything?** 10 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a set of elements generate?](#subgroups)
4. **When may an argument pass from the quotient to the group?** 7 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [Why may brackets be forgotten?](#group-laws) · [How do the cosets form a group?](#quotient-group) · [What does a set of elements generate?](#subgroups)
5. **What do centralisers and normalisers hold?** 10 atoms.
   - *Needs, traced:* [How does one test for a subgroup?](#subgroups)

<a id="homs"></a>

### What does a homomorphism forget, and what does it keep?

1. **What does an isomorphism keep?** 12 atoms.
2. **Which subgroups are kernels?** **Exists:** `dev.grp.homs.kernel.which-subgroups`. 5 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [Which subgroups does a quotient have?](#homs)
3. **What does dividing out the kernel leave?** **Exists:** `dev.grp.homs.first-isomorphism.dividing-out-the-kernel`. 6 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does an isomorphism keep?](#homs) · [How do the cosets form a group?](#quotient-group)
4. **Which subgroups does a quotient have?** **Exists:** `dev.grp.homs.correspondence.subgroups-of-a-quotient`. 8 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [How is normality tested without testing everything?](#quotient-group) · [What does the lattice of subgroups remember of the group?](#subgroups)
5. **What does the diamond of subgroups say?** **Exists:** `dev.grp.homs.isomorphism-theorems.second-and-third`. 7 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does an isomorphism keep?](#homs) · [How do the cosets form a group?](#quotient-group)
6. **What are all the homomorphisms out of a cyclic group?** 10 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why may brackets be forgotten?](#group-laws) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [When do the powers of an element come back?](#order-of-element)

<a id="aut"></a>

### What are the symmetries of a group itself?

1. **What do conjugations contribute?** 7 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs) · [How do the cosets form a group?](#quotient-group)
2. **Which subgroups does every symmetry keep?** 9 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [What does an isomorphism keep?](#homs)
3. **What are the automorphisms of the smallest groups?** 10 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [What are all the homomorphisms out of a cyclic group?](#homs)
4. **What does an automorphism without fixed points force?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What are the automorphisms of the smallest groups?](#aut) · [What does an isomorphism keep?](#homs) · [Why do elements of order two decide a parity?](#order-of-element)

## Putting together

Products, complements, extensions and the class that measures a bad choice.

<a id="direct"></a>

### When is a group a product of two of its subgroups?

1. **How does one recognise a direct product from inside?** **Exists:** `dev.grp.products.direct.normal-complement`. 9 atoms.
   - *Needs, traced:* [Which subgroups are kernels?](#homs)
2. **What does a product receive, and what does it send?** 7 atoms.
3. **When is a product of cyclic groups cyclic?** 7 atoms.
   - *Needs, traced:* [What are the subgroups of the integers?](#cyclic) · [Which counts betray a cyclic group?](#cyclic) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [When do the powers of an element come back?](#order-of-element)
4. **Which subgroups does a product have besides the obvious ones?** 7 atoms.
   - *Needs, traced:* [What are the symmetries of a product?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [How do the cosets form a group?](#quotient-group) · [How does one test for a subgroup?](#subgroups)
5. **May a common factor be cancelled?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What does a block know about a stabiliser?](#blocks) · [How does one recognise a direct product from inside?](#direct) · [What does a product receive, and what does it send?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs) · [Why are the indecomposable factors determined?](#indecomposables)
6. **What are the symmetries of a product?** 8 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [What does a product receive, and what does it send?](#direct) · [What does a group learn by conjugating itself?](#fixed-points) · [Why may brackets be forgotten?](#group-laws) · [What does an isomorphism keep?](#homs)
7. **What is a central product?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [What does a product receive, and what does it send?](#direct) · [Why may brackets be forgotten?](#group-laws) · [What are all the homomorphisms out of a cyclic group?](#homs) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs) · [When do the powers of an element come back?](#order-of-element) · [What is the largest group that obeys given relations?](#presentations) · [How do the cosets form a group?](#quotient-group) · [What does the quaternion group show?](#small-specimens) · [What does the square show?](#small-specimens) · [How does one test for a subgroup?](#subgroups) · [What does a set of elements generate?](#subgroups)

<a id="complements"></a>

### When does a subgroup map isomorphically onto the quotient?

1. **What is a complement?** **Exists:** `dev.grp.products.complement.transversal-subgroup`. 6 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres)
2. **What makes a section a homomorphism?** **Exists:** `dev.grp.products.complement.homomorphic-section`. 4 atoms.
   - *Needs, traced:* [What is a complement?](#complements) · [What does the twist of a semidirect product do?](#complements) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs) · [How do the cosets form a group?](#quotient-group) · [How does one test for a subgroup?](#subgroups)
3. **What does the twist of a semidirect product do?** **Exists:** `dev.grp.products.semidirect.conjugation-twist`. 8 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [How does one recognise a direct product from inside?](#direct) · [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs)
4. **How many complements are there?** **Exists:** `dev.grp.products.complements.count-and-conjugacy`. 6 atoms.
   - *Needs, traced:* [What are the centre and the classes of a semidirect product?](#complements) · [What is a complement?](#complements) · [What makes a section a homomorphism?](#complements) · [What does dividing out the kernel leave?](#homs) · [How do the cosets form a group?](#quotient-group)
5. **Which groups contain no copy of their quotient?** **Exists:** `dev.grp.products.complements.no-copy-inside`. 4 atoms.
   - *Needs, traced:* [What is a complement?](#complements) · [What does the twist of a semidirect product do?](#complements) · [How does one recognise a direct product from inside?](#direct) · [What does an isomorphism keep?](#homs) · [What does the quaternion group show?](#small-specimens)
6. **When do two twists give the same group?** 11 atoms.
   - *Needs, traced:* [What are the automorphisms of the smallest groups?](#aut) · [What are the centre and the classes of a semidirect product?](#complements) · [What does the twist of a semidirect product do?](#complements) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres)
7. **What are the centre and the classes of a semidirect product?** 9 atoms.
8. **For which points of a set does the stabiliser have a normal complement?** *(tangent)* 6 atoms.
   - *Needs, traced:* [Which normal subgroups has the symmetric group?](#alternating) · [What is a complement?](#complements) · [What does the twist of a semidirect product do?](#complements) · [How is a permutation cut into cycles?](#cycles) · [What is the sign?](#cycles) · [What does dividing out the kernel leave?](#homs) · [Which subgroups are kernels?](#homs)

<a id="wreath"></a>

### What does a group acting on copies of another group look like?

1. **What are the symmetries of a set in blocks?** 4 atoms.
   - *Needs, traced:* [What does the twist of a semidirect product do?](#complements) · [When do two subgroups give the same action?](#coset-actions) · [How is a permutation cut into cycles?](#cycles) · [When are two permutations conjugate?](#cycles) · [What does equal dimension buy?](linear.md#dimension) · [How does one recognise a direct product from inside?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How many double cosets do the triangular matrices have?](#flags) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs) · [What does the cube show?](#larger-specimens) · [What does the square show?](#small-specimens) · [What are the Sylow subgroups of the matrices and of the permutations?](#sylow) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
2. **What is the largest group in which a group is normal and regular?** *(tangent)* 8 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [When do two subgroups give the same action?](#coset-actions) · [Which maps respect the action?](#coset-actions) · [What does an isomorphism keep?](#homs)
3. **Which group holds every extension of one group by another?** 0 atoms.
   - *Missing, statement:* The universal embedding theorem of Krasner and Kaloujnine: every extension of $N$ by $Q$ embeds in the wreath product of $N$ by $Q$. It is what makes the wreath product the home of all extensions; nothing in the library states it.
   - *Missing, statement:* A wreath product $A \wr Q$ with $A \ne 1$ is finitely presented only if $A$ is finitely presented and $Q$ is finite (Baumslag), with the lamplighter group as the first case. The centre is held as a witness; the lamplighter group, which two readings on groups from afar need, is not.

<a id="cocycle"></a>

### What does a choice of representatives leave behind when it is not a homomorphism?

1. **What does a section fail by?** 10 atoms.
   - *Needs, traced:* [What does an isomorphism keep?](#homs)
2. **When may a better choice be made?** 5 atoms.
3. **Why do coprime orders always split?** 6 atoms.
   - *Needs, traced:* [Which subgroups does every symmetry keep?](#aut) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How large is a product of two subgroups?](#fibres) · [What does the diamond of subgroups say?](#homs) · [Which subgroups does a quotient have?](#homs)
4. **What does the group law of cohomology add up?** 7 atoms.
5. **Which groups cover a given group centrally?** 8 atoms.
   - *Needs, traced:* [What does a section fail by?](#cocycle) · [Why do coprime orders always split?](#cocycle) · [What can commute with an irreducible action?](#complete-reducibility) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [What do commutators measure?](#solvable)
   - *Missing, statement:* Universal central extensions exist exactly for perfect groups, and the kernel is the Schur multiplier. The last reading stops at examples without it.
   - *Missing, statement:* The formula of Hopf for the second homology of a group given by a presentation. Joins extensions to presentations; the bridge is drawn in the atlas and nothing carries it.

## Taking apart

Series, their factors, and what the factors do and do not decide.

<a id="jordan-holder"></a>

### What is left when a group has been taken apart as far as it will go?

1. **Do two complete dismantlings give the same pieces?** 6 atoms.
2. **How are two series refined until they agree?** 6 atoms.
   - *Needs, traced:* [How large is a product of two subgroups?](#fibres)
3. **What do the pieces count?** 8 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [Do two complete dismantlings give the same pieces?](#jordan-holder) · [How do the cosets form a group?](#quotient-group)
4. **What can stop the dismantling from ending?** 9 atoms.
   - *Needs, traced:* [How do subnormal subgroups behave?](#minimal-normal) · [What does a set of elements generate?](#subgroups)
5. **What are the composition factors of the groups we know?** 8 atoms.
   - *Needs, traced:* [How does one three-cycle bring all the others?](#alternating) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Do two complete dismantlings give the same pieces?](#jordan-holder) · [What do the pieces count?](#jordan-holder)
6. **Which groups can be taken apart in only one way?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What are the subgroups of the integers?](#cyclic) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [When is a product of cyclic groups cyclic?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [Which familiar groups do not split?](#indecomposables) · [What is the group of all roots of unity of prime power order?](#infinite-abelian) · [Do two complete dismantlings give the same pieces?](#jordan-holder) · [What are the composition factors of the groups we know?](#jordan-holder) · [What do the pieces count?](#jordan-holder) · [How do subnormal subgroups behave?](#minimal-normal) · [How do the cosets form a group?](#quotient-group)
7. **How is the same argument used for modules and for groups?** *(bridge)* 8 atoms.
   - *Needs, traced:* [When do two subgroups permute?](#fibres) · [How are two series refined until they agree?](#jordan-holder) · [Do two complete dismantlings give the same pieces?](#jordan-holder) · [How is normality tested without testing everything?](#quotient-group)
   - Joins: [What is lost when an exact sequence passes through a construction?](algebra.md#exact)
   - *Missing, comparison:* Jordan–Hölder for groups with operators, for modules and for subspaces: the same refinement, with what each instance adds. The bridge reading would otherwise invent the comparison in prose.

<a id="indecomposables"></a>

### Is a decomposition into indecomposable factors unique?

1. **What does an endomorphism do in the long run?** 7 atoms.
   - *Needs, traced:* [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs)
2. **Why are the indecomposable factors determined?** 9 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [When does a normal subgroup split off by itself?](#indecomposables)
3. **Which familiar groups do not split?** *(tangent)* 7 atoms.
   - *Needs, traced:* [Which normal subgroups has the symmetric group?](#alternating) · [How does one recognise a direct product from inside?](#direct) · [What does the diamond of subgroups say?](#homs) · [What are the symmetries of a polygon?](#small-specimens)
4. **When does a normal subgroup split off by itself?** *(tangent)* 6 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [How does one recognise a direct product from inside?](#direct)

<a id="minimal-normal"></a>

### What are the smallest normal subgroups made of?

1. **Why is a minimal normal subgroup a power of a simple group?** 7 atoms.
   - *Needs, traced:* [Which subgroups does every symmetry keep?](#aut) · [When does a normal subgroup split off by itself?](#indecomposables) · [How is normality tested without testing everything?](#quotient-group)
2. **What does a chief series see?** 7 atoms.
   - *Needs, traced:* [Which subgroups does a quotient have?](#homs) · [How is the same argument used for modules and for groups?](#jordan-holder) · [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal)
3. **What is generated by the minimal normal subgroups?** 5 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [When does a normal subgroup split off by itself?](#indecomposables) · [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal)
4. **How do subnormal subgroups behave?** *(tangent)* 8 atoms.
   - *Needs, traced:* [When do two subgroups give the same action?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [Which subgroups are kernels?](#homs) · [Which subgroups does a quotient have?](#homs) · [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal) · [How do the cosets form a group?](#quotient-group) · [How is normality tested without testing everything?](#quotient-group) · [What do centralisers and normalisers hold?](#quotient-group)

<a id="solvable"></a>

### What controls a soluble group from within?

1. **What do commutators measure?** 8 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](#homs) · [Which subgroups does a quotient have?](#homs) · [What does a set of elements generate?](#subgroups)
2. **Which groups are built from abelian layers?** 8 atoms.
   - *Needs, traced:* [What does the diamond of subgroups say?](#homs) · [Which subgroups does a quotient have?](#homs) · [What do commutators measure?](#solvable)
3. **What are the chief factors and maximal subgroups of a soluble group?** 8 atoms.
   - *Needs, traced:* [Which subgroups does every symmetry keep?](#aut) · [When is a $p$-group a vector space?](#dimension-subgroups) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [Which subgroups does a quotient have?](#homs) · [What does a chief series see?](#minimal-normal) · [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal) · [When do the powers of an element come back?](#order-of-element) · [Which groups are built from abelian layers?](#solvable)
4. **For which sets of primes does a group have a subgroup of exactly that part of its order?** 7 atoms.
   - *Needs, traced:* [Why do coprime orders always split?](#cocycle) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [When do two subgroups permute?](#fibres) · [How large is a product of two subgroups?](#fibres) · [Which subgroups does a quotient have?](#homs) · [How do indices multiply and intersect?](#index) · [What are the chief factors and maximal subgroups of a soluble group?](#solvable) · [Which groups are built from abelian layers?](#solvable) · [What happens to Sylow subgroups in subgroups and quotients?](#sylow)
5. **What does it mean that every chief factor is cyclic?** *(tangent)* 9 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How large is a product of two subgroups?](#fibres) · [What does dividing out the kernel leave?](#homs) · [Which subgroups does a quotient have?](#homs) · [What does a chief series see?](#minimal-normal) · [Which groups are built from abelian layers?](#solvable)
   - *Missing, proof:* Huppert: a finite group whose maximal subgroups all have prime index is supersolvable. `grp.solvable.huppert-converse` proves two steps and leaves the last case.

<a id="nilpotent"></a>

### How far is a group from commuting, and how is the distance measured?

1. **What do the two central series count?** 9 atoms.
   - *Needs, traced:* [What do commutators of commutators obey?](#nilpotent)
2. **In how many ways can a finite group be nilpotent?** 8 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How large is a product of two subgroups?](#fibres) · [How does turning a word round prove Cauchy's theorem?](#fixed-points) · [What do the two central series count?](#nilpotent) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
3. **What do commutators of commutators obey?** 8 atoms.
   - *Needs, traced:* [Why may brackets be forgotten?](#group-laws) · [What does a set of elements generate?](#subgroups)
4. **What do the normal nilpotent subgroups generate?** 8 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [Which subgroups does every symmetry keep?](#aut) · [What does dividing out the kernel leave?](#homs) · [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal) · [How is normality tested without testing everything?](#quotient-group) · [What do commutators measure?](#solvable)
5. **What may be left out of every generating set?** 10 atoms.
   - *Needs, traced:* [Which subgroups does a quotient have?](#homs) · [In how many ways can a finite group be nilpotent?](#nilpotent)
6. **What does a group that is almost nilpotent look like?** *(tangent)* 4 atoms.
   - *Needs, traced:* [When do two subgroups give the same action?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How large is a product of two subgroups?](#fibres) · [Which subgroups does a quotient have?](#homs) · [In how many ways can a finite group be nilpotent?](#nilpotent) · [What do commutators of commutators obey?](#nilpotent) · [What do the two central series count?](#nilpotent) · [How do the cosets form a group?](#quotient-group) · [What do centralisers and normalisers hold?](#quotient-group) · [What does it mean that every chief factor is cyclic?](#solvable) · [Which groups are built from abelian layers?](#solvable) · [Why are they all conjugate?](#sylow)
7. **What fixes every layer of a chain?** *(tangent)* 6 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [How does turning a word round prove Cauchy's theorem?](#fixed-points) · [What does a prime see of a group action?](#fixed-points)
8. **What can be computed by hand in class two?** *(tangent)* 10 atoms.
9. **How large must an abelian normal subgroup be?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [Which subgroups does a quotient have?](#homs)

## Abelian groups

A complete answer in the finitely generated case, and the first signs of where it stops.

<a id="fg-abelian"></a>

### What is an abelian group made of, and where does the description stop?

1. **How does a matrix describe an abelian group?** 11 atoms.
   - *Needs, traced:* [What are the subgroups of a free abelian group?](#fg-abelian) · [When are two lists of cyclic groups the same group?](#fg-abelian) · [When does a group fail to be a sum?](#infinite-abelian)
2. **What is the exponent, and which element has it?** 9 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [When do the powers of an element come back?](#order-of-element)
3. **Why is every finite abelian group a sum of cyclic groups?** 7 atoms.
   - *Needs, traced:* [What is the exponent, and which element has it?](#fg-abelian) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What do the elements of finite order form?](#infinite-abelian) · [How do the cosets form a group?](#quotient-group)
4. **When are two lists of cyclic groups the same group?** 9 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why is every finite abelian group a sum of cyclic groups?](#fg-abelian)
5. **What are the subgroups of a free abelian group?** 7 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [When are two lists of cyclic groups the same group?](#fg-abelian) · [What does a set of elements generate?](#subgroups)
6. **Which subgroups and quotients does a finite abelian group have?** 6 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [When are two lists of cyclic groups the same group?](#fg-abelian) · [Why is every finite abelian group a sum of cyclic groups?](#fg-abelian) · [What does dividing out the kernel leave?](#homs) · [What do the elements of finite order form?](#infinite-abelian) · [When do the powers of an element come back?](#order-of-element)
7. **How many subgroups does it have?** *(bridge)* 3 atoms.
   - *Needs, traced:* [When are two lists of cyclic groups the same group?](#fg-abelian) · [Why is every finite abelian group a sum of cyclic groups?](#fg-abelian) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How many invertible matrices are there?](#gl) · [What does dividing out the kernel leave?](#homs) · [What do the elements of finite order form?](#infinite-abelian) · [When do the powers of an element come back?](#order-of-element)
   - Joins: [What does a group of matrices do to projective space?](#gl)
   - *Missing, definition:* The Hall polynomial: the number of subgroups of type $\mu$ with quotient of type $\nu$ in a finite abelian $p$-group of type $\lambda$. The bridge to symmetric functions; the library counts subgroups case by case.
   - *Missing, statement:* Hall's algebra: the products of types under Hall polynomials are associative and commutative. Carries the bridge from abelian groups to partitions and tableaux.

<a id="infinite-abelian"></a>

### What can happen in an abelian group without finitely many generators?

1. **Which abelian groups can always be divided?** 8 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice) · [What does dividing out the kernel leave?](#homs) · [What do the elements of finite order form?](#infinite-abelian) · [What is the group of all roots of unity of prime power order?](#infinite-abelian)
2. **What is the group of all roots of unity of prime power order?** 7 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](#homs) · [What are the subgroups of the rational numbers?](#infinite-abelian) · [Which finite groups lie on a circle?](#rotations)
3. **What are the subgroups of the rational numbers?** 13 atoms.
   - *Needs, traced:* [How do the cosets form a group?](#quotient-group) · [What does a set of elements generate?](#subgroups)
4. **When does a group fail to be a sum?** 6 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct)
   - *Missing, statement:* Ulm's theorem for countable abelian $p$-groups (statement, Ulm invariants, and the case of finite length). Says how far the description does reach; without it the inquiry has no end.
5. **What do the elements of finite order form?** 8 atoms.
   - *Needs, traced:* [What is the exponent, and which element has it?](#fg-abelian) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [How do the cosets form a group?](#quotient-group)

<a id="duality-ab"></a>

### What do its maps to the circle know about an abelian group?

1. **How many characters has a finite abelian group?** 5 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What do the elements of finite order form?](#infinite-abelian)
2. **Why does the double dual give the group back?** 4 atoms.
   - *Needs, traced:* [How many characters has a finite abelian group?](#duality-ab) · [What does dividing out the kernel leave?](#homs) · [How do the cosets form a group?](#quotient-group)
3. **What are the orthogonality relations for?** 4 atoms.
   - *Needs, traced:* [How many characters has a finite abelian group?](#duality-ab) · [What do commuting operators share?](linear.md#several)

## One prime at a time

What the primes in the order show, and what a single prime power can hide.

<a id="sylow"></a>

### How much of a finite group can be read off at one prime?

1. **Why is there a subgroup of the full power of $p$?** **Exists:** `dev.grp.sylow.existence.full-power-subgroup`. 6 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points)
2. **Why are they all conjugate?** **Exists:** `dev.grp.sylow.conjugacy.conjugate-and-counted`. 7 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [Why is there a subgroup of the full power of $p$?](#sylow)
3. **What does the normaliser of a Sylow subgroup contain?** 7 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
4. **What happens to Sylow subgroups in subgroups and quotients?** 8 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [What does dividing out the kernel leave?](#homs) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
5. **Which group is the product of its Sylow subgroups?** **Exists:** `dev.grp.sylow.all-normal.product-of-its-sylows`. 5 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How large is a product of two subgroups?](#fibres) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
6. **What are the Sylow subgroups of the matrices and of the permutations?** *(bridge)* **Exists:** `dev.grp.sylow.flags.what-each-one-belongs-to`. 7 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [How many invertible matrices are there?](#gl) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
   - Joins: [What does a group acting on copies of another group look like?](#wreath)

<a id="fusion"></a>

### What does a prime see of conjugacy in the whole group?

1. **When does a normal complement at a prime exist?** 5 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [Why are they all conjugate?](#sylow)
   - *Missing, statement:* Frobenius's criterion for a normal $p$-complement. The library has Burnside's; the reading compares them.
2. **What does the transfer map compute?** 5 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [What do commutators measure?](#solvable)
3. **What are the groups whose Sylow subgroups are all cyclic?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What are the automorphisms of the smallest groups?](#aut) · [Which subgroups does every symmetry keep?](#aut) · [Why do coprime orders always split?](#cocycle) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [When does a normal complement at a prime exist?](#fusion) · [How is a presentation written for a group already built?](#presentations) · [What do commutators measure?](#solvable) · [What happens to Sylow subgroups in subgroups and quotients?](#sylow)
4. **Where is the conjugacy of $p$-elements decided?** 0 atoms.
   - *Missing, statement:* Alperin's fusion theorem: conjugation of subsets of a Sylow subgroup is a chain of conjugations in normalisers of its subgroups. The atlas asks whether the pattern can be studied without the group. This is the first theorem of that study.
   - *Missing, definition:* A fusion system on a finite $p$-group, with the fusion system of a group. Needed to state the question of the inquiry at all.

<a id="dimension-subgroups"></a>

### What does linear algebra see of a group of prime power order?

1. **When is a $p$-group a vector space?** 12 atoms.
   - *Needs, traced:* [How many invertible matrices are there?](#gl)
2. **How does a code correct an error?** *(bridge)* 7 atoms.
   - Joins: [Can the groups of prime power order be sorted at all?](#p-groups) · [How can a message survive errors?](probability.md#noisy)
3. **What does the $p$-th power map do?** 5 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](#homs) · [Which subgroups are kernels?](#homs)
4. **What bracket do commutators leave on the layers?** 0 atoms.
   - *Missing, statement:* The Lie ring attached to a central series: the commutator induces a bracket on the sum of the factors. Carries "linear algebra sees" beyond elementary abelian groups; also the bridge to Lie algebras.
5. **How slowly can a central series descend?** 0 atoms.
   - *Missing, statement:* A $p$-group of maximal class of order $p^n$ is generated by two elements and has exactly one normal subgroup of each index $p^k$ with $2 \le k \le n$. A place to see that the sorting never becomes a list.

<a id="p-groups"></a>

### Can the groups of prime power order be sorted at all?

1. **What do the maximal subgroups of a $p$-group meet in?** 8 atoms.
   - *Needs, traced:* [When is a $p$-group a vector space?](#dimension-subgroups) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [Which subgroups does a quotient have?](#homs) · [What does a set of elements generate?](#subgroups)
2. **How many subgroups of each order are there?** 8 atoms.
   - *Needs, traced:* [When is a $p$-group a vector space?](#dimension-subgroups) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points) · [What does a prime see of a group action?](#fixed-points) · [What do the maximal subgroups of a $p$-group meet in?](#p-groups)
3. **Which groups of order $p^3$ are there?** 10 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points)
4. **Which $p$-groups have a cyclic subgroup of index $p$?** 10 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic)
5. **What does the commutator make of a group with small centre?** 15 atoms.
   - *Needs, traced:* [What do the maximal subgroups of a $p$-group meet in?](#p-groups)
6. **What are the fourteen groups of order sixteen?** 5 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does an isomorphism keep?](#homs) · [Which subgroups does a quotient have?](#homs) · [When do the powers of an element come back?](#order-of-element) · [Which $p$-groups have a cyclic subgroup of index $p$?](#p-groups) · [What does the quaternion group show?](#small-specimens)
7. **How large can the automorphism group be?** *(tangent)* 8 atoms.
   - *Needs, traced:* [What are the automorphisms of the smallest groups?](#aut) · [How many invertible matrices are there?](#gl) · [What do the maximal subgroups of a $p$-group meet in?](#p-groups)
   - *Missing, proof:* Gaschütz: a finite $p$-group of order at least $p^2$ has an outer automorphism of order a power of $p$. `grp.pgroups.outer-automorphism-of-p-power-order` proves the abelian case only.
8. **What are the symmetries of a small $p$-group?** *(tangent)* 6 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What are all the homomorphisms out of a cyclic group?](#homs) · [What does dividing out the kernel leave?](#homs)

## Permutations

Cycles, signs, blocks, and the groups that move points as they like.

<a id="cycles"></a>

### What does the shape of a permutation decide?

1. **How is a permutation cut into cycles?** 9 atoms.
2. **When are two permutations conjugate?** 8 atoms.
   - *Needs, traced:* [How is a permutation cut into cycles?](#cycles) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points) · [How many conjugates has a subgroup or an element?](#orbit-counting)
3. **What is the sign?** 12 atoms.
   - *Needs, traced:* [How is a permutation cut into cycles?](#cycles) · [When are two permutations conjugate?](#cycles)
4. **What generates the symmetric group?** 6 atoms.
   - *Needs, traced:* [How is a permutation cut into cycles?](#cycles) · [What is the sign?](#cycles) · [When are two permutations conjugate?](#cycles) · [What does a set of elements generate?](#subgroups)
5. **How many cycles has a permutation on average?** 3 atoms.
   - *Needs, traced:* [How is a permutation cut into cycles?](#cycles) · [When are two permutations conjugate?](#cycles) · [Why may expectations always be added?](probability.md#independence)

<a id="alternating"></a>

### Why is the alternating group simple?

1. **How does one three-cycle bring all the others?** 6 atoms.
   - *Needs, traced:* [What generates the symmetric group?](#cycles) · [What is the sign?](#cycles) · [When are two permutations conjugate?](#cycles)
2. **Which normal subgroups has the symmetric group?** 7 atoms.
   - *Needs, traced:* [What is the sign?](#cycles) · [When are two permutations conjugate?](#cycles) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [Which subgroups are kernels?](#homs) · [How do the cosets form a group?](#quotient-group)
3. **Which classes split in the alternating group?** 7 atoms.
   - *Needs, traced:* [How is a permutation cut into cycles?](#cycles) · [What is the sign?](#cycles) · [When are two permutations conjugate?](#cycles)
4. **How small can the index of a subgroup be?** 7 atoms.
   - *Needs, traced:* [Which normal subgroups has the symmetric group?](#alternating) · [Is every transitive action an action on cosets?](#coset-actions) · [How is a permutation cut into cycles?](#cycles) · [What is the sign?](#cycles) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points)
5. **What happens when there are infinitely many points?** *(tangent)* 5 atoms.
   - *Needs, traced:* [How does one three-cycle bring all the others?](#alternating)

<a id="blocks"></a>

### When can the points be divided into blocks that the group respects?

1. **What does a block know about a stabiliser?** 6 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [What does a product receive, and what does it send?](#direct)
2. **How is a group with blocks built from smaller ones?** 3 atoms.
   - *Needs, traced:* [What does a block know about a stabiliser?](#blocks) · [How is a permutation cut into cycles?](#cycles) · [When are two permutations conjugate?](#cycles) · [Which subgroups are kernels?](#homs)

<a id="primitive"></a>

### What are the actions without blocks made of?

1. **What does a normal subgroup do in a primitive group?** 6 atoms.
   - *Needs, traced:* [How does turning a word round prove Cauchy's theorem?](#fixed-points) · [What does a group learn by conjugating itself?](#fixed-points)
2. **Which primitive groups are affine?** 6 atoms.
   - *Needs, traced:* [When is a $p$-group a vector space?](#dimension-subgroups) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What is the largest group in which a group is normal and regular?](#wreath)
3. **How small must a primitive group be?** 5 atoms.
   - *Needs, traced:* [What generates the symmetric group?](#cycles) · [What is the sign?](#cycles) · [When are two permutations conjugate?](#cycles) · [What does a set of elements generate?](#subgroups)
4. **What do the orbits on pairs draw?** 4 atoms.
   - *Needs, traced:* [How does turning a word round prove Cauchy's theorem?](#fixed-points) · [How do you count orbits when the stabilisers differ?](#orbit-counting)
   - *Missing, statement:* The theorem of O'Nan and Scott: the types of finite primitive groups by their socle. The answer to the inquiry's question. The library has the affine case and the product action only.

<a id="multiply"></a>

### How many points can a group send wherever it likes?

1. **What does two-fold transitivity force?** 7 atoms.
   - *Needs, traced:* [What does a prime see of a group action?](#fixed-points) · [What do transvections generate?](#gl)
2. **Which groups are sharply transitive on triples?** 6 atoms.
   - *Needs, traced:* [What does a prime see of a group action?](#fixed-points) · [What are the motions of a space?](#rotations)
3. **What is a group in which only the identity fixes two points?** 4 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [How does turning a word round prove Cauchy's theorem?](#fixed-points) · [What do characters prove about groups that counting does not?](#induction) · [How do you count orbits when the stabilisers differ?](#orbit-counting) · [Which values determine a polynomial?](rings.md#polynomials) · [What does a normal subgroup do in a primitive group?](#primitive) · [How many groups have order $pq$?](#small-groups)
   - *Missing, statement:* Zassenhaus's theorem on sharply 2-transitive finite groups: they come from near-fields (statement and the reduction to an elementary abelian normal subgroup). The library has the examples and Frobenius groups, not the reason the examples are all.

<a id="outer-six"></a>

### Why has the symmetric group on six points one symmetry too many?

1. **When is an automorphism conjugation by a permutation?** 8 atoms.
   - *Needs, traced:* [What does an automorphism without fixed points force?](#aut) · [What do conjugations contribute?](#aut) · [How is a permutation cut into cycles?](#cycles) · [What generates the symmetric group?](#cycles) · [What is the sign?](#cycles) · [When are two permutations conjugate?](#cycles) · [What does an isomorphism keep?](#homs)
2. **How do six points give six other points?** 8 atoms.
   - *Needs, traced:* [Which normal subgroups has the symmetric group?](#alternating) · [What does an automorphism without fixed points force?](#aut) · [Is every transitive action an action on cosets?](#coset-actions) · [How is a permutation cut into cycles?](#cycles) · [What is the sign?](#cycles) · [When are two permutations conjugate?](#cycles) · [Which groups are sharply transitive on triples?](#multiply) · [When is an automorphism conjugation by a permutation?](#outer-six)

<a id="perm-machine"></a>

### How can a machine know a huge group from two permutations?

1. **What does a base with stabilisers say about the order?** 2 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [When do blocks multiply?](#quotient-group)
   - *Missing, statement:* Schreier's lemma turned into the algorithm of Schreier and Sims, with its invariant and its proof of termination. The reading is about this algorithm and it is not in the library (only fr/135 and the base bound).
   - *Missing, example:* The Schreier–Sims run for the group of the $2\times2\times2$ cube. One worked case the reader can follow by hand.

## Groups of matrices

Linear groups through what they move: lines, flags, mirrors and lattices.

<a id="gl"></a>

### What does a group of matrices do to projective space?

1. **How many invertible matrices are there?** 7 atoms.
   - *Needs, traced:* [What does equal dimension buy?](linear.md#dimension)
2. **What do transvections generate?** 9 atoms.
   - *Needs, traced:* [How many invertible matrices are there?](#gl)
3. **How does the group act on lines?** 9 atoms.
   - *Needs, traced:* [What does equal dimension buy?](linear.md#dimension) · [How many invertible matrices are there?](#gl) · [What do transvections generate?](#gl)
4. **How are the elements of $\mathrm{GL}_2$ over a finite field sorted?** 9 atoms.
   - *Needs, traced:* [How many invertible matrices are there?](#gl)
5. **What are the smallest groups of matrices?** *(tangent)* 7 atoms.
   - *Needs, traced:* [Which normal subgroups has the symmetric group?](#alternating) · [Why are the units modulo a prime cyclic?](#cyclic) · [What do transvections generate?](#gl) · [What does two-fold transitivity force?](#multiply) · [Which groups are sharply transitive on triples?](#multiply) · [What does an action with a good stabiliser prove?](#simplicity) · [Which matrix groups are simple?](#simplicity)

<a id="flags"></a>

### How do flags organise all invertible matrices?

1. **What stabilises a flag?** 9 atoms.
   - *Needs, traced:* [How many invertible matrices are there?](#gl)
2. **How many double cosets do the triangular matrices have?** 9 atoms.
   - *Needs, traced:* [What stabilises a flag?](#flags) · [How many invertible matrices are there?](#gl)
3. **Which axioms does this pattern satisfy?** 1 atoms.
   - *Needs, traced:* [What generates the symmetric group?](#cycles) · [How many double cosets do the triangular matrices have?](#flags)
   - *Missing, definition:* A building as a set of chambers with a distance in a Coxeter group. The question of the atlas "of which geometry is it the shadow" cannot be stated without it.
   - *Missing, statement:* A group with a BN-pair acts strongly transitively on a building, and a strongly transitive action on a thick building gives a BN-pair. The answer.

<a id="rotations"></a>

### Which groups can be the symmetries of a pattern or a solid?

1. **What are the motions of a space?** 9 atoms.
   - *Needs, traced:* [Which finite groups lie on a circle?](#rotations)
2. **Which finite groups turn a sphere?** 9 atoms.
   - *Needs, traced:* [What does a prime see of a group action?](#fixed-points) · [What does an isomorphism keep?](#homs)
3. **Which rotations can a lattice have?** 4 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [Why are characters orthogonal?](#characters) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How many invertible matrices are there?](#gl) · [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs) · [When do the powers of an element come back?](#order-of-element) · [What are the motions of a space?](#rotations) · [Which finite groups lie on a circle?](#rotations) · [Which finite groups turn a sphere?](#rotations)
4. **Which matrices turn a sphere, and why two for each turn?** 5 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](#homs) · [Which subgroups are kernels?](#homs) · [Which finite groups turn a sphere?](#rotations) · [What are the dicyclic groups?](#small-specimens) · [How does one test for a subgroup?](#subgroups)
5. **Which finite groups lie on a circle?** *(tangent)* 8 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres)
6. **How many patterns can fill the plane?** 0 atoms.
   - *Missing, statement:* The seventeen plane crystallographic groups up to isomorphism (with the point groups and the lattice types; classification proved for one point group in full). The library stops at the possible rotations.
   - *Missing, statement:* Bieberbach's first theorem: a crystallographic group contains a lattice of translations of finite index. Turns a pattern into an extension; joins this inquiry to cocycles.

<a id="reflections"></a>

### What does a group generated by mirrors remember of its mirrors?

1. **How are the shortest words found?** 5 atoms.
2. **Which mirrors can meet?** 6 atoms.
3. **What does the element that turns everything over do?** 3 atoms.
   - *Needs, traced:* [How are the shortest words found?](#reflections) · [Which mirrors can meet?](#reflections) · [Why has a symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
   - *Missing, statement:* A Coxeter group acts faithfully on its Tits cone, so every Coxeter group is linear. The library proves the relations for finite groups; the infinite ones need this.

<a id="integer-matrices"></a>

### What does a group of integer matrices inherit from the real matrices around it?

1. **What are the integer matrices of determinant one made of?** 5 atoms.
   - *Needs, traced:* [Which subgroups are kernels?](#homs) · [How do the cosets form a group?](#quotient-group) · [What does a product over a common subgroup look like?](#trees)
2. **When do two matrices play ping-pong?** *(tangent)* 5 atoms.
   - *Needs, traced:* [What is a word that cannot be shortened?](#free) · [Which maps does a free group allow?](#free) · [Which subgroups are kernels?](#homs)
3. **Does some congruence see every subgroup of finite index?** 0 atoms.
   - *Missing, statement:* Congruence subgroups: reduction $\mathrm{SL}_n(\mathbb{Z}) \to \mathrm{SL}_n(\mathbb{Z}/m)$ is onto. Needed for every statement about finite quotients of integer matrices.
   - *Missing, statement:* The congruence subgroup property fails for $\mathrm{SL}_2(\mathbb{Z})$ (a subgroup of finite index that is not a congruence subgroup). The surprise on which the inquiry turns; holds from free quotients already in the library.

## Simple groups

How one shows that nothing is hidden, and which small orders allow it.

<a id="simplicity"></a>

### How does one show that no normal subgroup is hidden?

1. **What does an action with a good stabiliser prove?** 8 atoms.
   - *Needs, traced:* [What does a block know about a stabiliser?](#blocks) · [How large is a product of two subgroups?](#fibres) · [How does the group act on lines?](#gl) · [What do transvections generate?](#gl) · [What does the diamond of subgroups say?](#homs) · [Which subgroups does a quotient have?](#homs) · [What does two-fold transitivity force?](#multiply) · [What does a normal subgroup do in a primitive group?](#primitive) · [What do commutators measure?](#solvable)
2. **Which matrix groups are simple?** 6 atoms.
   - *Needs, traced:* [How many invertible matrices are there?](#gl) · [What do transvections generate?](#gl) · [Which groups hide between $S_4$ and $\mathrm{GL}_2(3)$?](#larger-specimens)
3. **When are two simple groups the same?** 13 atoms.
   - *Needs, traced:* [What does equal dimension buy?](linear.md#dimension) · [What do transvections generate?](#gl) · [Which groups are sharply transitive on triples?](#multiply) · [What does an action with a good stabiliser prove?](#simplicity) · [Which matrix groups are simple?](#simplicity)
   - *Missing, proof:* $\mathrm{GL}_4(\mathbb{F}_2) \cong A_8$. `grp.linear.exceptional-isomorphisms` lists it and leaves this row unproved.
4. **Which simple groups are not in any family?** 4 atoms.
   - *Needs, traced:* [When does a normal complement at a prime exist?](#fusion) · [What does two-fold transitivity force?](#multiply) · [What does the normaliser of a Sylow subgroup contain?](#sylow)

<a id="small-groups"></a>

### How many groups have a given number of elements?

1. **How many groups have order $pq$?** **Exists:** `dev.grp.sylow.order-pq.how-many-groups`. 7 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What is the order of a product of commuting elements?](#order-of-element)
2. **What are the groups of order up to fifteen?** 9 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [Why are they all conjugate?](#sylow)
3. **What are the groups of order $p^2q$?** 8 atoms.
   - *Needs, traced:* [When do two twists give the same group?](#complements) · [Why are the units modulo a prime cyclic?](#cyclic) · [When is a product of cyclic groups cyclic?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How large is a product of two subgroups?](#fibres) · [Which groups of order $p^3$ are there?](#p-groups) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
4. **Which orders allow only one group?** 3 atoms.
   - *Needs, traced:* [What are the automorphisms of the smallest groups?](#aut) · [What do conjugations contribute?](#aut) · [How is the cyclic structure of the units modulo n found?](#cyclic) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How large is a product of two subgroups?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [What are the groups whose Sylow subgroups are all cyclic?](#fusion) · [When does a normal complement at a prime exist?](#fusion) · [What is the order of a product of commuting elements?](#order-of-element) · [How many groups have order $pq$?](#small-groups) · [Why is there a subgroup of the full power of $p$?](#sylow)
5. **Which numbers tell two groups apart?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What does an isomorphism keep?](#homs) · [What are the groups of order up to fifteen?](#small-groups) · [How does one test for a subgroup?](#subgroups)
6. **What do the data sheets of small groups have in common?** *(tangent)* 12 atoms.
   - *Needs, traced:* [How is a permutation cut into cycles?](#cycles) · [What is the sign?](#cycles) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [Why is a subgroup of index two normal?](#index) · [How is normality tested without testing everything?](#quotient-group) · [Why are they all conjugate?](#sylow)

<a id="no-simple-order"></a>

### How does an order betray that a group is not simple?

1. **What does a number forbid?** **Exists:** `dev.grp.sylow.simple-orders.what-a-number-forbids`. 9 atoms.
   - *Needs, traced:* [What is the sign?](#cycles) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [Which subgroups are kernels?](#homs) · [When does a subgroup of small index force a normal one?](#index) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
2. **Why is there only one simple group of order sixty?** **Exists:** `dev.grp.sylow.order-sixty.only-one-simple-group`. 6 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a number forbid?](#no-simple-order) · [Which groups are built from abelian layers?](#solvable) · [Why are they all conjugate?](#sylow)
3. **How is a group of order 168 pinned down?** 5 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [When does a normal complement at a prime exist?](#fusion) · [What is the largest group that obeys given relations?](#presentations)
4. **What do representations prove about orders?** 4 atoms.
   - *Needs, traced:* [What do conjugations contribute?](#aut) · [When is a $p$-group a vector space?](#dimension-subgroups) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points) · [When does a normal complement at a prime exist?](#fusion) · [Which groups of order $p^3$ are there?](#p-groups) · [What are the groups of order $p^2q$?](#small-groups) · [Which groups are built from abelian layers?](#solvable) · [Why is there a subgroup of the full power of $p$?](#sylow) · [Why are they all conjugate?](#sylow)
5. **What does one involution know about a simple group?** 0 atoms.
   - *Missing, statement:* Brauer and Fowler: finitely many finite simple groups have an involution with a given centraliser. The first step from counting to the classification; the atlas asks for it.

## Words and relations

Free groups, presentations, and what can and cannot be read from them.

<a id="free"></a>

### Why is every subgroup of a free group free?

1. **What is a word that cannot be shortened?** 8 atoms.
2. **Which maps does a free group allow?** 7 atoms.
   - *Needs, traced:* [What is a word that cannot be shortened?](#free) · [What are all the homomorphisms out of a cyclic group?](#homs) · [What does dividing out the kernel leave?](#homs) · [What does a set of elements generate?](#subgroups)
3. **What do the subgroups look like as graphs?** 9 atoms.
   - *Needs, traced:* [How does one tell the rank of a free group?](#free) · [What is a word that cannot be shortened?](#free) · [Which groups act freely on a tree?](#trees)
4. **When do two free generators appear unasked?** 6 atoms.
   - *Needs, traced:* [What is a word that cannot be shortened?](#free) · [Which maps does a free group allow?](#free) · [Which subgroups are kernels?](#homs)
5. **What commutes with a word?** 9 atoms.
   - *Needs, traced:* [How does one tell the rank of a free group?](#free) · [What is a word that cannot be shortened?](#free)
6. **How does one tell the rank of a free group?** 9 atoms.
   - *Needs, traced:* [What is a word that cannot be shortened?](#free) · [Which maps does a free group allow?](#free) · [What does a set of elements generate?](#subgroups)

<a id="folding"></a>

### What can a finite graph say about a subgroup of a free group?

1. **How is a graph folded until it tells the truth?** 7 atoms.
   - *Needs, traced:* [What do the subgroups look like as graphs?](#free)
2. **How large is an intersection?** 6 atoms.
   - *Needs, traced:* [How is a graph folded until it tells the truth?](#folding) · [What do the subgroups look like as graphs?](#free) · [What does dividing out the kernel leave?](#homs)
3. **How is a subgroup of finite index counted?** 4 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [How is a graph folded until it tells the truth?](#folding) · [How large is an intersection?](#folding) · [What are all the homomorphisms out of a cyclic group?](#homs) · [What does dividing out the kernel leave?](#homs) · [How do indices multiply and intersect?](#index) · [What does a set of elements generate?](#subgroups)

<a id="presentations"></a>

### What does a list of relations know about its group?

1. **What is the largest group that obeys given relations?** 7 atoms.
   - *Needs, traced:* [What is a word that cannot be shortened?](#free) · [Which maps does a free group allow?](#free) · [What are all the homomorphisms out of a cyclic group?](#homs) · [What does dividing out the kernel leave?](#homs) · [What does a set of elements generate?](#subgroups)
2. **When are two presentations the same group?** 9 atoms.
   - *Needs, traced:* [What are all the homomorphisms out of a cyclic group?](#homs) · [What does dividing out the kernel leave?](#homs) · [What is the largest group that obeys given relations?](#presentations) · [How is normality tested without testing everything?](#quotient-group) · [What does a set of elements generate?](#subgroups)
3. **How is a familiar group recognised from its relations?** 11 atoms.
   - *Needs, traced:* [How is a presentation written for a group already built?](#presentations) · [What is the largest group that obeys given relations?](#presentations)
4. **When does a table of cosets come to an end?** 8 atoms.
   - *Needs, traced:* [What is the largest group that obeys given relations?](#presentations) · [What does a set of elements generate?](#subgroups)
5. **Can innocent relations kill a group?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](#cyclic) · [When do the powers of an element come back?](#order-of-element) · [What is the largest group that obeys given relations?](#presentations) · [What does a product over a common subgroup look like?](#trees)
6. **What do the abelian quotients of a presentation show?** *(tangent)* 11 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs)
7. **How is a presentation written for a group already built?** 9 atoms.
   - *Needs, traced:* [Which maps does a free group allow?](#free) · [What is the largest group that obeys given relations?](#presentations) · [How does one test for a subgroup?](#subgroups) · [What does a set of elements generate?](#subgroups)

<a id="burnside"></a>

### When do bounds on the orders of elements make a group finite?

1. **Which small exponents are safe?** 2 atoms.
2. **Why are groups of matrices no counterexamples?** 2 atoms.
   - *Needs, traced:* [What is a completion?](rings.md#completion) · [Why does one more variable do no harm?](rings.md#noetherian) · [Why are maximal ideals points?](rings.md#nullstellensatz)
   - *Missing, proof:* Groups of exponent 3 and of exponent 4 with finitely many generators are finite. grp.free.burnside-small-exponents quotes both; exponent 3 has a short proof.
3. **How does a short list of relations leave an infinite group?** 4 atoms.
   - *Needs, traced:* [How does one tell the rank of a free group?](#free) · [What do the maximal subgroups of a $p$-group meet in?](#p-groups) · [What is the largest group that obeys given relations?](#presentations)

<a id="undecidable-words"></a>

### What can no procedure decide about a presentation?

1. **When do finite quotients decide equality of words?** 5 atoms.
   - *Missing, statement:* A finitely presented group with unsolvable word problem exists (Novikov–Boone), with the embedding steps from a machine to HNN extensions. The library has HNN extensions and halting, and nothing that joins them.
   - *Missing, statement:* The theorem of Adian and Rabin: no procedure decides a Markov property. The inquiry's strongest answer.

## Groups seen from afar

A group as a space: trees, growth, negative curvature, averages.

<a id="trees"></a>

### What does a group look like from the tree it acts on?

1. **Which groups act freely on a tree?** 7 atoms.
   - *Needs, traced:* [What is a word that cannot be shortened?](#free)
2. **What does a product over a common subgroup look like?** 9 atoms.
   - *Needs, traced:* [What does a set of elements generate?](#subgroups)
3. **What if a group is glued to itself?** 4 atoms.
   - *Needs, traced:* [What does a product over a common subgroup look like?](#trees)
4. **Why is the modular group a free product?** 5 atoms.
   - *Needs, traced:* [Which subgroups are kernels?](#homs) · [How is a presentation written for a group already built?](#presentations) · [How do the cosets form a group?](#quotient-group) · [What does a product over a common subgroup look like?](#trees)
5. **How is a group read off from any tree it acts on?** 0 atoms.
   - *Missing, statement:* The structure theorem of Bass and Serre: a group acting on a tree is the fundamental group of a graph of groups. The library has the two one-edge cases only.
   - *Missing, statement:* Kurosh's theorem on subgroups of free products. The natural first use of the structure theorem.

<a id="shape"></a>

### What does a group look like from far away?

1. **Do the generators matter?** 4 atoms.
   - *Needs, traced:* [What do the subgroups look like as graphs?](#free) · [What does a set of elements generate?](#subgroups)
2. **How fast can a group grow?** 3 atoms.
   - *Needs, traced:* [Which groups allow a mean?](#amenable)
   - *Missing, statement:* Gromov's theorem on polynomial growth (quoted), with the theorem of Milnor and Wolf for solvable groups proved. Two readings already speak of growth types and cannot say which groups grow polynomially.
3. **How many ways lead to infinity?** 0 atoms.
   - *Missing, definition:* The number of ends of a finitely generated group, with $0, 1, 2$ or infinitely many. The atlas asks what can be seen at infinity.
   - *Missing, statement:* A group with two ends is virtually infinite cyclic. First theorem about ends.

<a id="negative"></a>

### What does negative curvature force on a group?

1. **Why are all triangles thin?** 4 atoms.
   - *Needs, traced:* [Do the generators matter?](#shape)
2. **How is the word problem solved at a glance?** 3 atoms.
   - *Needs, traced:* [What is out of reach?](computation.md#finite-memory)
3. **What do single elements do?** 4 atoms.
   - *Needs, traced:* [When do two free generators appear unasked?](#free) · [How is the word problem solved at a glance?](#negative) · [Why are all triangles thin?](#negative)
4. **What is at infinity?** 2 atoms.
   - *Needs, traced:* [What does the hyperbolic plane look like from inside?](geometry.md#hyperbolic)

<a id="amenable"></a>

### Which infinite groups can be averaged over?

1. **How can a ball be cut into two balls?** 5 atoms.
2. **Which groups allow a mean?** 4 atoms.
   - *Needs, traced:* [How can a ball be cut into two balls?](#amenable) · [Why are products of compact spaces compact?](topology.md#compact) · [What prevents a matching?](combinatorics.md#matching-c)
3. **What does a random walk know about amenability?** 1 atoms.
4. **Can a group be amenable without being built from the obvious ones?** 2 atoms.
   - *Needs, traced:* [Which groups allow a mean?](#amenable)
5. **Which groups refuse to be averaged over?** 0 atoms.
   - *Missing, definition:* Kazhdan's property (T). The atlas's opposite of amenability; nothing in the library.
   - *Missing, statement:* A discrete amenable group with property (T) is finite; $\mathrm{SL}_3(\mathbb{Z})$ has property (T) (the second part quoted). Gives the opposite its content and a bridge to expanders.

<a id="braids"></a>

### What do strands know that permutations forget?

1. **What are the relations between crossings?** 5 atoms.
2. **How does a braid act on loops?** 4 atoms.
   - *Needs, traced:* [What are the relations between crossings?](#braids)
3. **Which braids close to the same knot?** *(bridge)* 4 atoms.
   - *Needs, traced:* [What do words that never go below zero count?](combinatorics.md#count-first) · [What does a polynomial attached to a knot detect?](topology.md#knots)
   - Joins: [How does a solution of the Yang–Baxter equation tie a knot?](algebra.md#yang-baxter)
   - *Missing, proof:* Markov's theorem: braids with isotopic closures are joined by conjugations and stabilisations. `grp.braids.markov` quotes the hard direction, and two readings rest on it.

## Groups acting on vectors

Averages, traces and what they prove; then the cases where averaging fails.

<a id="complete-reducibility"></a>

### When does a linear action fall into pieces?

1. **What does averaging buy?** 6 atoms.
2. **What can commute with an irreducible action?** 6 atoms.
   - *Needs, traced:* [What does averaging buy?](#complete-reducibility)
3. **What is the group algebra?** 3 atoms.
   - *Needs, traced:* [How is a character table filled in?](#characters) · [What does averaging buy?](#complete-reducibility) · [What can commute with an irreducible action?](#complete-reducibility) · [What does Schur's lemma say of a ring?](rings.md#semisimple)
4. **What does averaging prove, and over what may one average?** *(bridge)* 10 atoms.
   - Joins: [When do finitely many invariants suffice?](rings.md#invariants) · [When does every module fall into simple ones?](rings.md#semisimple) · [Which infinite groups can be averaged over?](#amenable) · [When does the average over time equal the average over space?](dynamics.md#ergodic)

<a id="characters"></a>

### Why does the trace remember the whole representation?

1. **Why are characters orthogonal?** 6 atoms.
   - *Needs, traced:* [What does averaging buy?](#complete-reducibility) · [What can commute with an irreducible action?](#complete-reducibility)
2. **How is a character table filled in?** 5 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](#characters) · [What can commute with an irreducible action?](#complete-reducibility) · [How many characters has a finite abelian group?](#duality-ab) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What do commutators measure?](#solvable)
3. **Which numbers can be degrees?** 4 atoms.
   - *Needs, traced:* [How is a character table filled in?](#characters) · [Why are characters orthogonal?](#characters) · [What can commute with an irreducible action?](#complete-reducibility)
4. **What do characters count?** 4 atoms.
   - *Needs, traced:* [How is a character table filled in?](#characters) · [Why are characters orthogonal?](#characters) · [What can commute with an irreducible action?](#complete-reducibility)

<a id="induction"></a>

### How do the representations of a subgroup produce those of the group?

1. **What is adjoint to restriction?** 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](#characters)
2. **What do two subgroups do to an induced representation?** 3 atoms.
   - *Needs, traced:* [What can commute with an irreducible action?](#complete-reducibility) · [What is adjoint to restriction?](#induction) · [How large must an abelian normal subgroup be?](#nilpotent)
3. **Do small subgroups give everything?** 3 atoms.
   - *Needs, traced:* [What is adjoint to restriction?](#induction) · [What do two subgroups do to an induced representation?](#induction)
4. **What do characters prove about groups that counting does not?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points) · [What is adjoint to restriction?](#induction) · [Which groups are built from abelian layers?](#solvable) · [Why is there a subgroup of the full power of $p$?](#sylow)
   - Joins: [How does an order betray that a group is not simple?](#no-simple-order)

<a id="symmetric-reps"></a>

### What do the representations of the symmetric groups count?

1. **Where do the irreducible ones live?** 4 atoms.
   - *Needs, traced:* [What does averaging buy?](#complete-reducibility) · [What can commute with an irreducible action?](#complete-reducibility)
2. **How are their characters computed?** 4 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](#characters) · [How is a determinant computed cleverly?](linear.md#determinant) · [Where do the irreducible ones live?](#symmetric-reps)
3. **How do matrices and permutations determine each other on tensors?** *(bridge)* 2 atoms.
   - *Needs, traced:* [What is the group algebra?](#complete-reducibility) · [Which matrices generate everything?](rings.md#semisimple) · [What are its representations?](algebra.md#sl2)
   - Joins: [Why does $\mathfrak{sl}_2$ control so much?](algebra.md#sl2)

<a id="finite-lie-reps"></a>

### What are the representations of the two by two matrices over a finite field?

1. **Which come from the triangular matrices?** 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](#characters) · [What are the orthogonality relations for?](#duality-ab) · [How many invertible matrices are there?](#gl) · [What does an endomorphism do in the long run?](#indecomposables) · [What is adjoint to restriction?](#induction)
2. **Which do not?** 4 atoms.
   - *Needs, traced:* [How is a character table filled in?](#characters) · [Why are characters orthogonal?](#characters) · [What can commute with an irreducible action?](#complete-reducibility) · [What are the orthogonality relations for?](#duality-ab) · [Which come from the triangular matrices?](#finite-lie-reps) · [How many invertible matrices are there?](#gl) · [What is adjoint to restriction?](#induction)
   - *Missing, statement:* The principal series and cuspidal pattern for $\mathrm{GL}_n(\mathbb{F}_q)$: every irreducible lies in the induction of a cuspidal of a Levi subgroup. Says what of the $2\times2$ case is general.

<a id="modular-reps"></a>

### What goes wrong when the characteristic divides the order?

1. **What is left of simplicity?** 4 atoms.
   - *Needs, traced:* [What does averaging buy?](#complete-reducibility) · [What is the group algebra?](#complete-reducibility) · [What does a prime see of a group action?](#fixed-points) · [What is the Jacobson radical?](rings.md#radical)
2. **How are the projective modules sized?** 4 atoms.
   - *Needs, traced:* [What is the group algebra?](#complete-reducibility) · [What is left of simplicity?](#modular-reps) · [What is the Jacobson radical?](rings.md#radical) · [What does Schur's lemma say of a ring?](rings.md#semisimple) · [Why is there a subgroup of the full power of $p$?](#sylow)
3. **What does reduction modulo $p$ remember?** 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](#characters) · [What is the group algebra?](#complete-reducibility) · [How are the projective modules sized?](#modular-reps) · [What is left of simplicity?](#modular-reps)
4. **When are there finitely many modules?** 1 atoms.
   - *Needs, traced:* [Is there a normal form over every field?](linear.md#canonical) · [How are the projective modules sized?](#modular-reps)
5. **How do the modules fall into blocks?** 0 atoms.
   - *Missing, definition:* Blocks of a group algebra and the defect group. The last step of the inquiry: how the modules are linked.
   - *Missing, statement:* Brauer's first main theorem. What the defect groups are for.

## Groups one can hold in the hand

A cabinet of specimens. Each reading is one group seen from every side the tree has offered.

<a id="small-specimens"></a>

### What can one group show?

1. **What does the triangle show?** 9 atoms.
   - *Needs, traced:* [What does a group learn by conjugating itself?](#fixed-points)
2. **What does the square show?** 13 atoms.
   - *Needs, traced:* [Why is a subgroup of index two normal?](#index)
3. **What does the quaternion group show?** 11 atoms.
4. **What are the symmetries of a polygon?** 23 atoms.
   - *Needs, traced:* [When do the powers of an element come back?](#order-of-element)
5. **What are the dicyclic groups?** *(tangent)* 11 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [How do the cosets form a group?](#quotient-group)

<a id="larger-specimens"></a>

### What do the groups of the solids show?

1. **What does the tetrahedron show?** 9 atoms.
   - *Needs, traced:* [Why is a subgroup of index two normal?](#index)
2. **What does the cube show?** 11 atoms.
   - *Needs, traced:* [What is the sign?](#cycles) · [When are two permutations conjugate?](#cycles) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points)
3. **What does the icosahedron show?** 9 atoms.
   - *Needs, traced:* [When are two permutations conjugate?](#cycles) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [What do the data sheets of small groups have in common?](#small-groups)
4. **Which groups hide between $S_4$ and $\mathrm{GL}_2(3)$?** 11 atoms.
   - *Needs, traced:* [What does the cube show?](#larger-specimens)
5. **What does the plane with seven points show?** 5 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points) · [What does a prime see of a group action?](#fixed-points) · [How does the group act on lines?](#gl) · [How many invertible matrices are there?](#gl) · [What do transvections generate?](#gl) · [Which groups hide between $S_4$ and $\mathrm{GL}_2(3)$?](#larger-specimens) · [What is the largest group that obeys given relations?](#presentations) · [How is normality tested without testing everything?](#quotient-group)
