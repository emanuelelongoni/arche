# Fields and Galois theory

**Status: 22 December 2026. A proposal, drafted by an Opus 5.6 subagent. The mathematics is from memory. The owner has ruled on none of it.** GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. What it says about the library was found by searching the atoms. Levels and marks are those of [the group theory proposal](group-theory.md).

## The shape

A specialist takes a field and asks which larger fields it has, and what becomes solvable in them. Most of the day goes into turning such a question into one about a group or its cohomology, and into finding out what the group cannot see. The one idea is that the roots of an irreducible polynomial cannot be told apart from below, and that the group of their exchanges measures what is hidden.

A tree is natural only in part. The **trunk is a ladder with two rails**: fields go up one side, subgroups go down the other, and every rung is a theorem. Eight branches leave it. The tree can also be cut across, by asking all the questions of one base field. A specialist thinks in both ways, so the cross-cut is the first turn below.

## The tree

### Root: where the subject comes from

- What can be drawn with a ruler and a compass? **Enough**

### Trunk: a ladder with two rails

It teaches one to translate between fields, subgroups and sets with an action.

- What does it cost to give a polynomial a root? (Adjunction, degree, towers.) **Enough**
- When are two ways of adding the roots the same? (Splitting fields, embeddings, algebraic closure.) **Some**: embeddings are counted, but the existence of a closure is quoted
- How do the fields in between match the subgroups? **Some**: one example in full, and the degree formula quoted
- What does a field look like as a set on which a group acts? (Étale algebras.) **Nothing**

### Branch 1. Equations

It teaches one to read a polynomial through the permutations of its roots.

*Reading the group*
- What does the group of an equation do to its roots? **Some**: $X^3-2$ in full
- Which expressions survive when the roots are permuted? (Symmetric polynomials, the general equation, Noether's problem.) **Some**
- How can the group be found without finding the roots? (Discriminant, resolvents, reduction modulo a prime.) **Nothing**

*Radicals and roots of unity*
- Which equations can be solved by radicals? **Some**: one radical step, not the theorem
- What does a field that contains the roots of unity know about its $n$th roots? (Kummer theory.) **Some**: the first lemma
- Which fields are made of roots of unity? **Some**: cyclotomic polynomials, but not that they are irreducible

*Other formulas*
- Which integrals have no formula? (Liouville's theorem, differential fields.) **Nothing**

### Branch 2. What the group does not see

It teaches one to recognise failure of separability and to work with derivations when automorphisms are missing.

- How can an irreducible polynomial have a repeated root? **Enough**
- When is one element enough to generate an extension? **Nothing**, beyond a quoted case for finite fields
- What replaces symmetry when there are no automorphisms? (Derivations, purely inseparable extensions.) **Nothing**

### Branch 3. Finite fields and infinite extensions

It teaches one to compute with a single automorphism, and to assemble an infinite extension from finite ones.

- Which finite fields are there, and how do they sit inside one another? **Enough**
- What do the orbits of Frobenius count? (Irreducible polynomials, finite division rings.) **Some**
- What does an infinite extension know that its finite parts do not? (The Krull topology.) **Enough**, for unions of finite fields
- Over which fields must a form in more variables than its degree have a nontrivial zero? (Chevalley–Warning, Tsen, $C_1$ fields.) **Nothing**

### Branch 4. Free parameters

It teaches one to treat algebraic dependence as linear dependence is treated, and to see where geometry begins.

- How many free parameters does a field have? **Some**: exchange, but not that two transcendence bases have the same size
- Is every field between $k$ and $k(t)$ again a field of rational functions? (Lüroth's theorem.) **Nothing**
- What do all algebraically closed fields have in common? (Steinitz, the Lefschetz principle.) **Nothing**

### Branch 5. Order, signs and squares

It teaches one to use sums of squares as a substitute for inequality.

- When can a field be ordered? **Nothing**
- What is special about the real numbers among all fields? (Real closed fields, Artin–Schreier, Sturm.) **Nothing**
- When is a function that is never negative a sum of squares? (Hilbert's seventeenth problem.) **Nothing**
- What do its quadratic forms know about a field? (The Witt ring.) **Nothing**

### Branch 6. One place at a time

It teaches one to replace a field by its completions, solve there, and ask what comes back.

*Size*
- In how many ways can the size of a number be measured? (Ostrowski's theorem.) **Nothing** beyond the definition of the $p$-adic integers
- When does an approximate root become a root? (Hensel's lemma, Newton polygons, Krasner's lemma.) **Nothing**

*Local symmetry*
- What does the group see when a prime splits or ramifies? **Nothing**
- Can the abelian extensions of a local field be listed from within? (Local class field theory, quoted.) **Nothing**
- When does a solution at every place give a solution? (The Hasse principle and its failures.) **Nothing**

### Branch 7. The problem in reverse

It teaches one to start from a group and look for the field.

- Why is every finite group the group of an extension of $\mathbb{C}(t)$? **Nothing**
- How can a parameter be given a value without losing the group? (Hilbert's irreducibility theorem.) **Nothing**
- Which finite groups are Galois groups over $\mathbb{Q}$? (An open problem.) **Nothing**
- Can a field be recovered from its group? (Neukirch–Uchida, quoted.) **Nothing**

### Branch 8. Measuring descent

It teaches one to treat "the same over a larger field" as a cocycle.

- What can be said about an element of norm one? (Hilbert's Theorem 90.) **Some**: $H^1$ of cyclic groups is proved, but never applied to a field
- Which objects become the same over a larger field? (Forms and descent.) **Nothing**
- Which division rings have a given centre? (The Brauer group.) **Some**: only that finite division rings are commutative
- How much of Galois cohomology is built from elements of the field? (Milnor's $K$-theory and the norm residue theorem, quoted.) **Nothing**

## Turning it

**Sort by base field.** Let the first question be "which field?", and each branch supplies one line about it. For a finite field, the absolute Galois group is $\widehat{\mathbb{Z}}$ and the Brauer group is zero. For $\mathbb{R}$ they are $C_2$ and $\mathbb{Z}/2$. For $\mathbb{C}((t))$ they are $\widehat{\mathbb{Z}}$ and zero. So a finite field and $\mathbb{C}((t))$ come to stand together, as two fields with one topological generator. The turn is real by the theorem of Artin and Schreier: if an algebraically closed field has finite degree greater than one over a subfield $F$, that degree is 2 and $F$ is real closed. So the order of an absolute Galois group, when finite, already says whether the field is like $\mathbb{R}$.

**Replace fields by sets with an action.** Finite products of finite separable extensions of $F$ correspond, with arrows reversed, to finite sets with a continuous action of the absolute Galois group. Adjoining a separable root gives the orbit of that root, and choosing a point of it chooses an embedding. If $L_1$ and $L_2$ inside a finite Galois extension with group $G$ are the fixed fields of $H$ and $K$, then $L_1 \otimes_F L_2$ is a product of fields with one factor for each double coset in $H\backslash G/K$. The library's reading on counting double cosets is then a statement about fields.

**Local against global.** Look at one equation over all completions of $\mathbb{Q}$. Orders and $p$-adic sizes now stand side by side, so branches 5 and 6 become one. The theorem of Hasse and Minkowski makes the turn real: a quadratic form over $\mathbb{Q}$ has a nontrivial zero if and only if it has one over $\mathbb{R}$ and over every $\mathbb{Q}_p$. Cubic forms show its limit: Selmer's $3x^3+4y^3+5z^3=0$ has nontrivial zeros at every place and none over $\mathbb{Q}$.

## Bridges

| Inquiry here | Field there | What is there | Kind | The mathematics that carries it |
|---| --- |---| --- |---|
| What does a field look like as a set on which a group acts? | group-theory | What does a group look like through its action on the cosets of a subgroup? | dictionary | Finite étale $F$-algebras are anti-equivalent to finite sets with a continuous action of the absolute Galois group, and fields correspond to transitive actions. |
| How do the fields in between match the subgroups? | category-theory | What does an adjunction look like when there is at most one arrow each way? | is a case of | Fixing fields and fixing groups form a Galois connection for every extension; Galois theory finds its closed elements. |
| Which equations can be solved by radicals? | group-theory | What is left when a group has been taken apart as far as it will go? | dictionary | In characteristic 0, a polynomial is solvable by radicals if and only if its Galois group is soluble. |
| What does a field that contains the roots of unity know about its $n$th roots? | group-theory | What do its maps to the circle know about an abelian group? | uses | If $K$ contains a primitive $n$th root of unity, the Kummer pairing makes the group of a finite abelian extension of exponent dividing $n$ dual to a finite subgroup of $K^\times/(K^\times)^n$. |
| What can be said about an element of norm one? | group-theory | What does a choice of representatives leave behind when it is not a homomorphism? | uses | For a cyclic extension with generator $\sigma$, $H^1(G,L^\times)=0$ says that every element of norm one is $a/\sigma(a)$. |
| Which division rings have a given centre? | group-theory | What does a choice of representatives leave behind when it is not a homomorphism? | uses | For $L/K$ finite Galois, the classes of central simple algebras split by $L$ form $H^2(\mathrm{Gal}(L/K),L^\times)$, through crossed products. |
| Which division rings have a given centre? | group-theory | Why is something counted the same number of times over every point? | uses | The class equation of the unit group of a finite division ring forces the ring to be commutative (Wedderburn). |
| Which finite fields are there? | computation | How can a message survive errors? | uses | A nonzero polynomial of degree below $k$ has fewer than $k$ roots, which gives Reed–Solomon codes minimum distance $n-k+1$. |
| How many free parameters does a field have? | linear-algebra | Why do all bases have the same size? | same proof | Steinitz's exchange argument needs only a finitary closure operator with the exchange property, that is, a matroid. |
| Why is every finite group the group of an extension of $\mathbb{C}(t)$? | topology | What does a loop remember after it is deformed? | dictionary | By Riemann's existence theorem, finite extensions of $\mathbb{C}(t)$ are connected finite branched covers of the sphere, and the sphere without $r+1$ points has a free fundamental group of rank $r$. |
| How can the group be found without finding the roots? | number-theory | How often does a prime split completely? | uses | If a monic integer polynomial has distinct roots modulo $p$, the degrees of its factors are the cycle type of an element of the group (Dedekind); Chebotarev's theorem gives the frequencies. |
| Is every field between $k$ and $k(t)$ again a field of rational functions? | geometry | Which curves can be drawn by a formula? | same theorem | Lüroth's theorem says that a curve dominated by a line is birational to a line. |
| What do all algebraically closed fields have in common? | logic-and-set-theory | Which truths pass from one structure to another? | uses | The theory of algebraically closed fields of a fixed characteristic is complete. |
| What replaces symmetry when there are no automorphisms? | other-algebra | What does the bracket remember of a product? | uses | Jacobson: if $L/K$ is finite and $L^p\subseteq K$, intermediate fields correspond to the restricted Lie subalgebras of $\mathrm{Der}_K(L)$ that are $L$-subspaces. |

**A false friend.** Algebraic closure is a closure operator, but not a topological one: the closure of a union can be larger than the union of the closures.

## What is there now

The library has 407 atoms under `fld.`, 146 of them statements, all in draft. For 26 of these statements I found no proof atom, and several say that they are quoted. Forty-one of the 407 have both a title and a summary. Splitting fields, repeated roots, cyclotomic polynomials and the theorem on finite division rings are filed under rings.

The material was built around examples: $X^3-2$, the eighth roots of unity, constructible numbers, towers of finite fields. These are worked out closely, but the general theorems between them are absent. I found no full statement of the main theorem of Galois theory, no solubility criterion, and no isomorphism theorem for splitting fields. A search of all 23,451 atoms finds no occurrence of "Kummer", "Hensel", "Brauer", "real closed", "Lüroth", "inertia" or "Theorem 90".

My marks rest on the first lines of every field statement, word searches, and about thirty opened atoms.

## An order of growth

1. **Which finite fields are there, and how do they sit inside one another?** It can start now, and leans on two things the library proves: the subgroups of a cyclic group, and the cyclic unit group of a finite field. Missing: proofs for the quoted facts, and titles.
2. **How do the fields in between match the subgroups?** Everything later uses it. Missing: linear independence of characters (Dedekind); Artin's theorem on the fixed field of a finite group; the correspondence; normal subgroups and normal extensions; uniqueness of splitting fields.
3. **What can be said about an element of norm one?** It is short once 2 exists, and uses the proved computation of $H^1$ for cyclic groups. Missing: norm and trace; both forms of Theorem 90; the rational points of the circle.
4. **Which equations can be solved by radicals?** The groups are ready. Missing: the criterion; irreducibility of cyclotomic polynomials; the general equation; a quintic with group $S_5$, such as $X^5-4X+2$.
5. **What does a field look like as a set on which a group acts?** It ties the subject to the existing readings on cosets and double cosets. Missing: étale algebras; the anti-equivalence; tensor products and double cosets.
6. **Which division rings have a given centre?** It uses the proved computation of $H^2$ for cyclic groups. Missing: quaternion algebras; central simple algebras; the Skolem–Noether theorem; the Brauer group; crossed products.
7. **How many free parameters does a field have?** It opens the way to geometry. Missing: existence and equal size of transcendence bases; Lüroth's theorem.
8. **When does an approximate root become a root?** It opens branch 6. Missing: absolute values; completion; Hensel's lemma; Newton polygons.

## What I am unsure of

1. **Whether branch 6 belongs here.** Local fields are half number theory. I kept the general theory of valuations and would give primes and class field theory to that tree.
2. **Whether to teach the main theorem first through sets with an action.** It is the better statement, but it asks for tensor products. I placed it fifth.
3. **How many quoted theorems a branch can bear.** Class field theory, Riemann's existence theorem, Neukirch–Uchida and the norm residue theorem cannot soon be proved here. Branch 7 rests on such theorems more than any other.
4. **Whether "Which integrals have no formula?" is a leaf or a branch.** The Galois theory of differential equations is a subject of its own.
