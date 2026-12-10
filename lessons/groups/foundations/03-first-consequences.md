---
id: lesson.grp.foundations.first-consequences
title: First consequences of the axioms
cluster: grp.foundations
state: draft
assumes:
  - id: grp.foundations.group
    reason: Every statement about groups in this lesson is derived from the axioms alone (associativity, a two-sided identity, two-sided inverses); the statements about semigroups say when those axioms can be weakened.
  - id: grp.zoo.s3
    reason: The examples, two false statements and Exercises 1, 10 and 12 compute with the six permutations of a set with three elements, composed right to left.
techniques:
  - tech.evaluate-a-product-two-ways
  - tech.compare-sizes-to-force-equality
  - tech.pigeonhole-on-powers
  - tech.act-on-itself-by-translation
  - tech.drop-a-hypothesis
  - tech.ask-what-the-proof-used
  - tech.dualise-the-statement
  - tech.transport-structure-along-an-isomorphism
  - tech.look-at-the-smallest-case
  - tech.realise-inside-a-concrete-group
  - tech.rewrite-to-a-normal-form
  - tech.distinguish-by-an-invariant
  - tech.expand-one-plus-nilpotent-binomially
  - tech.search-the-small-groups-first
connections:
  - from: grp.foundations.division-characterisation
    rel: uses
    to: grp.foundations.one-sided-axioms
    reason: Proof A of the characterisation builds a left identity and left inverses from the solvability of the equations and then applies the theorem on one-sided axioms.
  - from: grp.foundations.finite-cancellative-monoid
    rel: same-idea-as
    to: grp.foundations.translations-are-bijections
    reason: 'Proof A of the theorem on finite cancellative monoids is Proof B of the theorem on translations run inside a monoid: a translation is injective by cancellation, hence onto because the set is finite.'
  - from: grp.foundations.order-of-element
    rel: uses
    to: grp.foundations.laws-of-exponents
    reason: The criterion g^k = e iff |g| divides k writes k = qn + r and computes g^k = (g^n)^q g^r, which uses a^m a^n = a^(m+n) and (a^m)^n = a^(mn) for integer exponents.
  - from: grp.permutations.cayley
    rel: uses
    to: grp.foundations.translations-are-bijections
    reason: Cayley's theorem sends g to the left translation x -> gx, which is a permutation of G by this theorem.
  - from: grp.foundations.exponent-two-abelian
    rel: uses
    to: grp.foundations.inverse-of-product
    reason: If every element is its own inverse then ab = (ab)^-1 = b^-1 a^-1 = ba, using the reversal rule for the inverse of a product.
  - from: grp.foundations.cayley-table
    rel: contrasts-with
    to: grp.foundations.false-latin-square-is-a-group-table
    reason: Every group table has each element once in each row and column, but a table with that property and an identity can still fail to be associative.
checks:
  scripts: [checks/first_consequences.py]
  attack: {date: 2026-12-05, objections: 23, open: 0, note: "two rounds: round 1 (2026-12-04) read the whole lesson, 13 objections; round 2 (2026-12-05) the 12 units changed after round 1 (all but the note of Exercise 7), 10 objections"}
---

# First consequences of the axioms

Throughout, a *group* is a set $G$ with an associative binary operation, written $ab$, an identity $e$ with $ea = ae = a$ for all $a \in G$, and for each $a \in G$ an inverse $a^{-1}$ with $a a^{-1} = a^{-1} a = e$ ([[grp.foundations.group]]). A *semigroup* is a set with an associative binary operation, and a *monoid* is a semigroup with a two-sided identity; both were introduced in the first lesson of this cluster (`lesson.grp.foundations.binary-operations`). Products of several elements are written without brackets, which associativity permits (`grp.foundations.generalised-associativity` in that lesson). Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$.

The lesson does two things. It derives from the axioms the rules used in every later computation: uniqueness of the identity and of inverses, the inverse of a product, cancellation, translations, integer powers and the multiplication table. Then it asks how much of the axioms is really needed, and finds three weaker sets of hypotheses that still force a group, with a witness for each nearby set that does not.

## Two cases first

<!-- unit: kind=pair id=grp.foundations.pair-residues-mod-4-and-rectangle check=attacked,script -->
**Two tables of order four.**

*Case 1: the residues modulo $4$ under addition.* The group has elements $0, 1, 2, 3$, written additively, with $x + y$ the remainder of the ordinary sum on division by $4$. Its table, with the entry in row $x$ and column $y$ equal to $x + y$:

| $+$ | $0$ | $1$ | $2$ | $3$ |
|---|---|---|---|---|
| $0$ | $0$ | $1$ | $2$ | $3$ |
| $1$ | $1$ | $2$ | $3$ | $0$ |
| $2$ | $2$ | $3$ | $0$ | $1$ |
| $3$ | $3$ | $0$ | $1$ | $2$ |

*Case 2: the symmetries of a rectangle that is not a square.* Label the corners $1$ (top right), $2$ (top left), $3$ (bottom left), $4$ (bottom right). The rectangle has four symmetries: the identity $e$, the half turn $r = (1\,3)(2\,4)$, the reflection in the horizontal axis $h = (1\,4)(2\,3)$, and the reflection in the vertical axis $v = (1\,2)(3\,4)$. Composing them as permutations (for instance $hv$: $1 \mapsto 2 \mapsto 3$, $3 \mapsto 4 \mapsto 1$, $2 \mapsto 1 \mapsto 4$, $4 \mapsto 3 \mapsto 2$, so $hv = (1\,3)(2\,4) = r$) gives the table, with the entry in row $x$ and column $y$ equal to $xy$:

| $\circ$ | $e$ | $r$ | $h$ | $v$ |
|---|---|---|---|---|
| $e$ | $e$ | $r$ | $h$ | $v$ |
| $r$ | $r$ | $e$ | $v$ | $h$ |
| $h$ | $h$ | $v$ | $e$ | $r$ |
| $v$ | $v$ | $h$ | $r$ | $e$ |

**Prompt.** Look along each row and down each column of both tables. What do you see, and why must it happen in any group? Then: is the second table the first one with the symbols renamed?

<details>
<summary>What the two cases share</summary>

In both tables every row and every column lists each of the four elements exactly once. The row of $x$ lists $xy$ as $y$ runs through the group. Two entries of that row can agree only if $xy = xy'$, and multiplying on the left by the inverse of $x$ gives $y = y'$; and every element $z$ appears, in the column of $y = x^{-1}z$. So the row is a rearrangement of the group. The same holds for columns with multiplication on the right. This is [[grp.foundations.translations-are-bijections]], and it is the reason behind [[grp.foundations.cayley-table]].

The two tables are not the same up to renaming. A renaming that turned one table into the other would send the identity to the identity (the identity is the one element whose row copies the header row), and it would send elements whose square is the identity to elements whose square is the identity. In the first table exactly two elements satisfy $x + x = 0$, namely $0$ and $2$; in the second all four satisfy $xx = e$. So the row-and-column pattern alone does not determine the group. Later in the lesson it turns out that it does not even guarantee a group ([[grp.foundations.false-latin-square-is-a-group-table]]).

</details>

## Statements

<!-- unit: kind=theorem id=grp.foundations.identity-and-inverse-unique check=attacked -->
**Theorem (one identity, one inverse).** Let $G$ be a group with identity $e$.

1. If $e' \in G$ satisfies $e'x = x$ for every $x \in G$, then $e' = e$. Likewise if $xe' = x$ for every $x \in G$.
2. Let $a \in G$. If $b \in G$ satisfies $ba = e$, then $b = a^{-1}$. Likewise if $ab = e$.

So a group has exactly one identity, each element has exactly one inverse, and an element that is an inverse on one side is the inverse.

<!-- unit: kind=theorem id=grp.foundations.inverse-of-product check=attacked -->
**Theorem (inverse of an inverse, inverse of a product).** In a group $G$, for all $a, b \in G$:

$$(a^{-1})^{-1} = a, \qquad (ab)^{-1} = b^{-1} a^{-1} .$$

More generally, for $a_1, \dots, a_n \in G$ with $n \ge 1$, $(a_1 a_2 \cdots a_n)^{-1} = a_n^{-1} \cdots a_2^{-1} a_1^{-1}$: the inverse of a product is the product of the inverses in the reverse order.

<!-- unit: kind=theorem id=grp.foundations.cancellation check=attacked -->
**Theorem (cancellation; solving equations).** Let $G$ be a group and $a, b, x, y \in G$.

1. *Left cancellation:* if $ax = ay$ then $x = y$. *Right cancellation:* if $xa = ya$ then $x = y$.
2. The equation $ax = b$ has exactly one solution $x \in G$, namely $x = a^{-1}b$. The equation $ya = b$ has exactly one solution $y \in G$, namely $y = ba^{-1}$.

<!-- unit: kind=theorem id=grp.foundations.translations-are-bijections check=attacked -->
**Theorem (translations are bijections).** Let $G$ be a group and $a \in G$. The *left translation* $\lambda_a \colon G \to G$, $x \mapsto ax$, and the *right translation* $\rho_a \colon G \to G$, $x \mapsto xa$, are bijections, with inverse maps $\lambda_{a^{-1}}$ and $\rho_{a^{-1}}$.

In particular, if $G$ is finite and $g_1, \dots, g_n$ lists its elements once each, then for each $a \in G$ the list $a g_1, a g_2, \dots, a g_n$ also lists every element of $G$ exactly once, and so does $g_1 a, \dots, g_n a$.

<!-- unit: kind=definition id=grp.foundations.integer-powers check=attacked -->
**Definition (integer powers and multiples).** Let $G$ be a group and $a \in G$. For integers $n \ge 0$ define $a^n$ as in a monoid, by $a^0 = e$ and $a^{n+1} = a^n a$; so $a^n$ is the product of $n$ copies of $a$. For integers $n \ge 1$ define

$$a^{-n} = (a^{-1})^n ,$$

the product of $n$ copies of $a^{-1}$. For $n = 1$ this gives $(a^{-1})^1 = e\,a^{-1} = a^{-1}$, so the new notation agrees with the notation for the inverse. By [[grp.foundations.laws-of-exponents]], $a^{-n}$ is also the inverse of $a^n$.

In additive notation, which is kept for abelian groups (`grp.foundations.additive-and-multiplicative-notation` in the previous lesson), the same definition reads: $0a = 0$, $(n+1)a = na + a$ for $n \ge 0$, and $(-n)a = n(-a)$ for $n \ge 1$. These are the *multiples* of $a$; the laws below become $ma + na = (m+n)a$, $n(ma) = (nm)a$, $-(na) = (-n)a = n(-a)$, and $n(a + b) = na + nb$.

<!-- unit: kind=theorem id=grp.foundations.laws-of-exponents check=attacked -->
**Theorem (laws of exponents).** Let $G$ be a group and $a, b \in G$. For all integers $m$ and $n$:

1. $a^m a^n = a^{m+n}$;
2. $(a^n)^{-1} = a^{-n}$;
3. $(a^m)^n = a^{mn}$;
4. if $ab = ba$, then $(ab)^n = a^n b^n$.

In particular any two powers of $a$ commute, since $a^m a^n = a^{m+n} = a^n a^m$. The hypothesis $ab = ba$ in statement 4 cannot be dropped: see [[grp.foundations.false-square-of-product]].

<!-- unit: kind=definition id=grp.foundations.cayley-table check=attacked -->
**Definition and proposition (the table of a finite group).** Let $G$ be a finite group and $g_1, \dots, g_n$ a list of its elements, each once. Its *table* (or *Cayley table*) is the square array with rows and columns labelled $g_1, \dots, g_n$ in that order, whose entry in row $g_i$ and column $g_j$ is the product $g_i g_j$. Then:

1. every row and every column of the table lists each element of $G$ exactly once;
2. the row of $e$ repeats the column labels and the column of $e$ repeats the row labels;
3. the table is symmetric about its main diagonal (the entry in row $g_i$, column $g_j$ equals the entry in row $g_j$, column $g_i$ for all $i, j$) if and only if $G$ is abelian.

A square array whose rows and columns each list every symbol once is called a *Latin square*. So a group table is a Latin square with an identity row and column. The converse fails: [[grp.foundations.eg-table-with-no-identity]] is a Latin square that has no identity, and [[grp.foundations.false-latin-square-is-a-group-table]] is a Latin square with an identity that is not associative.

<!-- unit: kind=theorem id=grp.foundations.one-sided-axioms check=attacked -->
**Theorem (one-sided axioms suffice).** Let $S$ be a semigroup. Call $e \in S$ a *left identity* if $ex = x$ for every $x \in S$, and, given such an $e$, call $b$ a *left inverse* of $a$ (with respect to $e$) if $ba = e$. Suppose that $S$ has a left identity $e$ and that every element of $S$ has a left inverse with respect to $e$. Then $S$ is a group: $e$ is a two-sided identity, and every left inverse $b$ of $a$ also satisfies $ab = e$.

The same holds with *right* in place of *left* throughout: a semigroup with an element $e$ such that $xe = x$ for all $x$, in which every $a$ has some $b$ with $ab = e$, is a group.

Conversely, a group has a left identity and left inverses (its identity and its inverses), so a semigroup is a group if and only if it has a left identity with respect to which every element has a left inverse. The two sides must match: a left identity with right inverses is not enough ([[grp.foundations.false-left-identity-with-right-inverses]]).

<!-- unit: kind=theorem id=grp.foundations.division-characterisation check=attacked -->
**Theorem (a group is a semigroup in which one can divide).** Let $S$ be a non-empty semigroup. For $a \in S$ write $aS = \lbrace as : s \in S \rbrace$ and $Sa = \lbrace sa : s \in S \rbrace$. The following are equivalent.

1. $S$ is a group.
2. $aS = S$ and $Sa = S$ for every $a \in S$.
3. For all $a, b \in S$ the equation $ax = b$ has a solution $x \in S$ and the equation $ya = b$ has a solution $y \in S$.

The hypothesis that $S$ is non-empty is needed: the empty semigroup (allowed in this library) satisfies statements 2 and 3 because there is nothing to check, and it is not a group, since a group contains its identity. Statements 2 and 3 say the same thing, since $aS$ and $Sa$ always lie inside $S$, and $b \in aS$ means exactly that $ax = b$ has a solution, $b \in Sa$ that $ya = b$ has one. Nothing is assumed about uniqueness of the solutions: in a group it follows from [[grp.foundations.cancellation]]. Half of statement 2 is not enough ([[grp.foundations.false-one-sided-division]]).

<!-- unit: kind=theorem id=grp.foundations.finite-cancellative-monoid check=attacked -->
**Theorem (a finite monoid with cancellation is a group).** Let $M$ be a finite monoid with identity $e$ in which left cancellation ($ax = ay$ implies $x = y$) and right cancellation ($xa = ya$ implies $x = y$) hold. Then $M$ is a group. Both proofs below use only left cancellation, so the theorem holds with left cancellation alone (and, by the mirror-image argument, with right cancellation alone).

Finiteness cannot be dropped ([[grp.foundations.false-cancellative-monoid-is-a-group]]). The identity can be dropped only if both cancellation laws are kept: a finite non-empty semigroup with both cancellation laws is a group (Exercise 11). In the version with one-sided cancellation it cannot be dropped ([[grp.foundations.false-one-sided-cancellation-suffices]]).

*A historical remark.* The groups of permutations studied by Galois and his successors were finite collections of permutations closed under composition, and closure was the property that defined them. For bijections cancellation holds automatically, so this theorem, in the form of Exercise 11(b), is the reason that for such collections the identity and the inverses did not have to be asked for. For infinite groups they must be required, and the axioms as stated now require them.

## Proofs

<!-- unit: kind=proof id=grp.foundations.identity-and-inverse-unique.proof-evaluate-a-product-two-ways of=grp.foundations.identity-and-inverse-unique check=attacked -->
**Proof that the identity and inverses are unique.**

*Idea.* Write down one product that contains both candidates and evaluate it in two ways.

*Statement 1.* Suppose $e'x = x$ for every $x$. Evaluate the product $e'e$ in two ways. Since $e$ is an identity of the group, $e'e = e'$. Since $e'$ is a left identity, $e'e = e$. So $e' = e$. If instead $xe' = x$ for every $x$, evaluate $ee'$: it equals $e'$ because $e$ is an identity, and it equals $e$ because $e'$ is a right identity. So again $e' = e$.

*Statement 2.* Suppose $ba = e$. Evaluate the product $b a a^{-1}$, bracketed in two ways, using associativity ([[grp.foundations.group]]):

$$b = be = b(a a^{-1}) = (ba)a^{-1} = e a^{-1} = a^{-1} .$$

The first and last equalities use that $e$ is an identity, the second that $a a^{-1} = e$, the third associativity, and the fourth the hypothesis $ba = e$. If instead $ab = e$, evaluate $a^{-1} a b$:

$$b = eb = (a^{-1} a) b = a^{-1}(ab) = a^{-1} e = a^{-1} . \qquad \blacksquare$$

*Uses.* [[grp.foundations.group]].
*Packaging.* Direct.

*What the proof used.* Statement 2 used one left inverse and one right inverse of $a$ and associativity, nothing else. So in any monoid, if $ba = e$ and $ac = e$ then $b = c$: a left inverse and a right inverse of the same element agree. This is the monoid statement `grp.foundations.inverse-in-a-monoid-unique` of the first lesson. No proof with a different idea is known to the writer: every proof found evaluates some product containing both candidates.

<!-- unit: kind=proof id=grp.foundations.inverse-of-product.proof-check-the-candidate of=grp.foundations.inverse-of-product check=attacked -->
**Proof of the rules for inverses.**

*Idea.* By [[grp.foundations.identity-and-inverse-unique]], to show that $c$ is the inverse of $d$ it is enough to check $cd = e$. So guess the inverse and check it.

*$(a^{-1})^{-1} = a$.* We have $a \, a^{-1} = e$. So $a$ is a left inverse of $a^{-1}$, and by statement 2 of [[grp.foundations.identity-and-inverse-unique]] it is the inverse of $a^{-1}$.

*$(ab)^{-1} = b^{-1} a^{-1}$.* Using associativity to regroup,

$$(b^{-1} a^{-1})(ab) = b^{-1} (a^{-1} a) b = b^{-1} e b = b^{-1} b = e .$$

So $b^{-1}a^{-1}$ is a left inverse of $ab$, hence its inverse.

*$n$ factors.* Induction on $n$. For $n = 1$ there is nothing to prove. Suppose $n \ge 2$ and the statement holds for $n - 1$ factors. Put $c = a_1 \cdots a_{n-1}$, so that $a_1 \cdots a_n = c\, a_n$. By the two-factor case and then the induction hypothesis,

$$(c\, a_n)^{-1} = a_n^{-1} c^{-1} = a_n^{-1} (a_{n-1}^{-1} \cdots a_1^{-1}) = a_n^{-1} a_{n-1}^{-1} \cdots a_1^{-1} . \qquad \blacksquare$$

*Uses.* [[grp.foundations.identity-and-inverse-unique]], and for the last step that products may be written without brackets (`grp.foundations.generalised-associativity`).
*Packaging.* Direct for two factors; induction on the number of factors.

<!-- unit: kind=proof id=grp.foundations.cancellation.proof-multiply-by-the-inverse of=grp.foundations.cancellation check=attacked -->
**Proof of cancellation.**

*Idea.* Undo $a$ by multiplying by $a^{-1}$ on the same side as $a$.

*Statement 1.* If $ax = ay$, multiply both sides on the left by $a^{-1}$: $a^{-1}(ax) = a^{-1}(ay)$. By associativity this is $(a^{-1}a)x = (a^{-1}a)y$, that is $ex = ey$, that is $x = y$. If $xa = ya$, multiply on the right by $a^{-1}$ and argue in the same way.

*Statement 2.* The element $x = a^{-1}b$ is a solution, because $a(a^{-1}b) = (a a^{-1})b = eb = b$. If $x'$ is another solution then $ax' = b = ax$, and left cancellation gives $x' = x$. For $ya = b$: $y = ba^{-1}$ satisfies $(ba^{-1})a = b(a^{-1}a) = b$, and any two solutions are equal by right cancellation. $\blacksquare$

*Uses.* [[grp.foundations.group]].
*Packaging.* Direct.

Multiplying on the wrong side does not work in a non-abelian group: from $ax = b$ one gets $x = a^{-1}b$, not $ba^{-1}$. Exercise 1 shows the two differ.

<!-- unit: kind=proof id=grp.foundations.translations-are-bijections.proof-write-down-the-inverse-map of=grp.foundations.translations-are-bijections check=attacked -->
**Proof A of the theorem on translations: write down the inverse map.**

*Idea.* Translation by $a^{-1}$ undoes translation by $a$.

For $x \in G$, $\lambda_{a^{-1}}(\lambda_a(x)) = a^{-1}(ax) = (a^{-1}a)x = x$ and $\lambda_a(\lambda_{a^{-1}}(x)) = a(a^{-1}x) = (aa^{-1})x = x$. So $\lambda_{a^{-1}}$ is a two-sided inverse of the map $\lambda_a$, and a map with a two-sided inverse is a bijection. The same computation on the right shows that $\rho_{a^{-1}}$ is inverse to $\rho_a$.

For the finite statement: the list $a g_1, \dots, a g_n$ is the list of images $\lambda_a(g_1), \dots, \lambda_a(g_n)$. Because $\lambda_a$ is injective the entries are distinct, and because it is surjective every element of $G$ occurs. $\blacksquare$

*Uses.* [[grp.foundations.group]].
*Packaging.* Direct: an explicit inverse.

<!-- unit: kind=proof id=grp.foundations.translations-are-bijections.proof-injective-and-count of=grp.foundations.translations-are-bijections check=attacked -->
**Proof B, for finite groups: injective, then count.**

*Idea.* On a finite set, an injective map to itself is onto.

Let $G$ be finite with $n$ elements. By left cancellation ([[grp.foundations.cancellation]]), $ax = ay$ implies $x = y$, so $\lambda_a$ is injective. Its image therefore has $n$ distinct elements, and it lies inside $G$, which has only $n$ elements. So the image is all of $G$, and $\lambda_a$ is a bijection. Right cancellation gives the same for $\rho_a$. $\blacksquare$

*Uses.* [[grp.foundations.cancellation]].
*Packaging.* Direct: an injection between finite sets of the same size.

**Comparing the two proofs.** Proof A uses the inverse $a^{-1}$ to build the inverse map, and works for every group. Proof B uses only that translations are injective, that is only cancellation, and gets surjectivity from counting; it fails for infinite sets, where $n \mapsto n + 1$ is an injective map from $\lbrace 0, 1, 2, \dots \rbrace$ to itself that is not onto. That weakness is also its strength: Proof B never mentions an inverse, so it runs in any finite structure with cancellation, and that is exactly how Proof A of [[grp.foundations.finite-cancellative-monoid]] produces inverses where none were assumed. The two are different ideas.

<!-- unit: kind=proof id=grp.foundations.laws-of-exponents.proof-shift-the-exponent-by-one of=grp.foundations.laws-of-exponents check=attacked -->
**Proof of the laws of exponents.**

*Idea.* First show that multiplying on the right by $a$ or by $a^{-1}$ moves the exponent up or down by one, whatever its sign. Then every law follows by induction, upwards from $0$ and downwards from $0$, with no case split on signs.

*Step 1: for every integer $n$, $a^n a = a^{n+1}$ and $a^n a^{-1} = a^{n-1}$.* For $n \ge 0$, $a^n a = a^{n+1}$ is the definition. For $n \le -1$ write $n = -k$ with $k \ge 1$. By the definition of powers of $a^{-1}$, $(a^{-1})^k = (a^{-1})^{k-1} a^{-1}$, so

$$a^n a = (a^{-1})^{k-1} a^{-1} a = (a^{-1})^{k-1} = a^{-(k-1)} = a^{n+1},$$

where $(a^{-1})^{k-1} = a^{-(k-1)}$ is the definition when $k - 1 \ge 1$, and both sides are $e$ when $k = 1$. For the second identity: if $n \ge 1$ then $a^n a^{-1} = a^{n-1} a a^{-1} = a^{n-1}$. If $n \le 0$, write $n = -k$ with $k \ge 0$; then $a^n = (a^{-1})^k$ (for $k = 0$ both sides are $e$), so $a^n a^{-1} = (a^{-1})^k a^{-1} = (a^{-1})^{k+1} = a^{-(k+1)} = a^{n-1}$.

*Step 2: $a^m a^n = a^{m+n}$.* Fix $m$. For $n = 0$ both sides are $a^m$. If the law holds for $n$, then by Step 1 (used twice) and associativity

$$a^m a^{n+1} = a^m (a^n a) = (a^m a^n) a = a^{m+n} a = a^{m+n+1},$$

$$a^m a^{n-1} = a^m (a^n a^{-1}) = (a^m a^n) a^{-1} = a^{m+n} a^{-1} = a^{m+n-1}.$$

So the law passes from $n$ to $n + 1$ and to $n - 1$; starting from $n = 0$ it holds for every integer $n$.

*Step 3: $(a^n)^{-1} = a^{-n}$.* By Step 2, $a^{-n} a^n = a^0 = e$, so $a^{-n}$ is a left inverse of $a^n$, hence its inverse by [[grp.foundations.identity-and-inverse-unique]].

*Step 4: $(a^m)^n = a^{mn}$.* Fix $m$. For $n = 0$ both sides are $e$. If it holds for some $n \ge 0$, then $(a^m)^{n+1} = (a^m)^n a^m = a^{mn} a^m = a^{mn + m}$ by Step 2. So it holds for all $n \ge 0$. For $n = -k$ with $k \ge 1$, Step 3 applied to the element $a^m$, then the case $k \ge 0$, then Step 3 again, give $(a^m)^{-k} = ((a^m)^k)^{-1} = (a^{mk})^{-1} = a^{-mk}$.

*Step 5: if $ab = ba$ then $(ab)^n = a^n b^n$.* First, $a$ commutes with every $b^k$, $k \ge 0$: true for $k = 0$, and if $ab^k = b^k a$ then $ab^{k+1} = ab^k b = b^k ab = b^k ba = b^{k+1}a$. Now induct on $n \ge 0$: $(ab)^0 = e = a^0 b^0$, and if $(ab)^n = a^n b^n$ then $(ab)^{n+1} = a^n b^n ab = a^n a b^n b = a^{n+1} b^{n+1}$. For negative exponents, note that $a^{-1}$ and $b^{-1}$ commute, because $a^{-1}b^{-1} = (ba)^{-1} = (ab)^{-1} = b^{-1}a^{-1}$ by [[grp.foundations.inverse-of-product]]. Applying the case just proved to the commuting pair $a^{-1}, b^{-1}$, for $k \ge 1$,

$$a^{-k} b^{-k} = (a^{-1})^k (b^{-1})^k = (a^{-1} b^{-1})^k = ((ab)^{-1})^k = (ab)^{-k}. \qquad \blacksquare$$

*Uses.* [[grp.foundations.identity-and-inverse-unique]], [[grp.foundations.inverse-of-product]], and the recursive definition of powers in a monoid (`grp.foundations.powers-in-a-monoid`). The laws for non-negative exponents proved in the first lesson are not needed: Steps 2 and 4 reprove them.
*Packaging.* Induction on $n$ in both directions from $0$, after a lemma for one step.

A proof by cases on the signs of $m$ and $n$ is also common: for $m \ge k \ge 0$ one writes $a^m a^{-k} = a^{m-k} a^k (a^{-1})^k$ and cancels the $k$ pairs $a a^{-1}$ in the middle. It is the same idea, cancelling one $a$ against one $a^{-1}$ at a time, organised as a count instead of an induction, and it needs four cases where the proof above needs none.

<!-- unit: kind=proof id=grp.foundations.cayley-table.proof-rows-are-translations of=grp.foundations.cayley-table check=attacked -->
**Proof of the properties of the table.**

*Idea.* A row of the table is the list of values of a left translation, a column the list of values of a right translation.

*Statement 1.* The row of $g_i$ is $g_i g_1, \dots, g_i g_n$, the values of $\lambda_{g_i}$ on the list $g_1, \dots, g_n$. By [[grp.foundations.translations-are-bijections]] this lists every element exactly once. The column of $g_j$ is $g_1 g_j, \dots, g_n g_j$, the values of $\rho_{g_j}$, and the same theorem applies.

*Statement 2.* The row of $e$ is $e g_1, \dots, e g_n = g_1, \dots, g_n$, and the column of $e$ is $g_1 e, \dots, g_n e = g_1, \dots, g_n$.

*Statement 3.* The entry in row $g_i$, column $g_j$ is $g_i g_j$, and the entry in row $g_j$, column $g_i$ is $g_j g_i$. The table is symmetric exactly when these agree for all $i, j$, that is when every two elements of $G$ commute, which is the definition of abelian. $\blacksquare$

*Uses.* [[grp.foundations.translations-are-bijections]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.foundations.one-sided-axioms.proof-left-inverse-of-the-left-inverse of=grp.foundations.one-sided-axioms check=attacked -->
**Proof A of the theorem on one-sided axioms: take a left inverse of the left inverse.**

*Idea.* To show that a left inverse $b$ of $a$ is also a right inverse, take a left inverse $c$ of $b$ and evaluate $(cb)(ab)$ in two ways. Only the hypotheses may be used: there is no right identity, no cancellation and no uniqueness of inverses yet, since each of those was proved above from the full group axioms.

Let $a \in S$ and let $b$ be any left inverse of $a$, so that $ba = e$ (one exists by hypothesis). Applying the hypothesis to $b$, there is $c \in S$ with $cb = e$.

*$b$ is a right inverse of $a$.* Since $e$ is a left identity, $ab = e(ab)$. Since $e = cb$, this is $(cb)(ab)$. By associativity, $(cb)(ab) = c\,((ba)\,b)$. Since $ba = e$ this is $c\,(eb)$, and since $e$ is a left identity, $eb = b$, so it is $cb$, which is $e$. Altogether

$$ab = e(ab) = (cb)(ab) = c\,((ba)\,b) = c\,(eb) = cb = e .$$

*$e$ is a right identity.* For any $a \in S$, with $b$ as above,

$$ae = a(ba) = (ab)a = ea = a ,$$

using $ba = e$, associativity, $ab = e$ (just proved), and that $e$ is a left identity.

So $e$ is a two-sided identity and each $a$ has $b$ with $ab = ba = e$. Together with associativity these are the axioms of a group.

*The right-hand version.* Define a new operation on $S$ by $a \circ b = ba$. It is associative: $(a \circ b) \circ c = c(ba)$ and $a \circ (b \circ c) = (cb)a$, which are equal by associativity of the original operation. An element $e$ with $xe = x$ for all $x$ satisfies $e \circ x = x$ for all $x$, and $ab = e$ is the same as $b \circ a = e$. So the right-hand hypotheses for the original operation are the left-hand hypotheses for $\circ$, and by what was just proved $(S, \circ)$ is a group with identity $e$. Its axioms, read back through $a \circ b = ba$, say that $e$ is a two-sided identity for the original operation and that for each $a$ some $b$ has $ab = ba = e$. So $S$ is a group. $\blacksquare$

*Uses.* Associativity and the two hypotheses; nothing proved earlier in this lesson.
*Packaging.* Direct; the right-hand version by passing to the opposite operation.

<!-- unit: kind=proof id=grp.foundations.one-sided-axioms.proof-only-idempotent-is-the-identity of=grp.foundations.one-sided-axioms check=attacked -->
**Proof B: the only element equal to its own square is $e$.**

*Idea.* Show first that $xx = x$ forces $x = e$, using only the left-hand hypotheses. Then show that $ab$ is equal to its own square when $ba = e$.

*Lemma.* If $x \in S$ and $xx = x$, then $x = e$. Indeed, choose $y$ with $yx = e$. Then

$$x = ex = (yx)x = y(xx) = yx = e ,$$

using that $e$ is a left identity, $e = yx$, associativity, $xx = x$, and $yx = e$.

*$b$ is a right inverse of $a$.* Let $ba = e$. Then

$$(ab)(ab) = a\,(ba)\,b = a\,(eb) = ab ,$$

by associativity, $ba = e$, and $eb = b$. So $ab$ equals its own square, and by the lemma $ab = e$.

*$e$ is a right identity.* As in Proof A: $ae = a(ba) = (ab)a = ea = a$.

So $S$ is a group. The right-hand version follows from the left-hand one exactly as in Proof A, through the operation $a \circ b = ba$. $\blacksquare$

*Uses.* Associativity and the two hypotheses.
*Packaging.* Direct, through a lemma.

**Comparing the two proofs.** Both prove first that $ab = e$ and then that $e$ is a right identity, and the second step is the same computation. The first step uses different ideas. Both proofs use the left-inverse hypothesis twice: once to get $b$ with $ba = e$, and once more. The difference is the element to which the second use is applied. Proof A applies it to $b$, bringing in a left inverse $c$ of $b$, and evaluates $(cb)(ab)$. Proof B applies it to $ab$, inside a lemma that is worth knowing on its own: in a semigroup with left identity and left inverses, $e$ is the only element equal to its own square. The lemma fails in a monoid in general (in the integers under multiplication $0 \cdot 0 = 0$), and seeing where it fails shows what the left inverses are for. Exercise 3 asks for the missing step of the mirror image of the lemma, and Exercise 14 shows that every finite non-empty semigroup has an element equal to its own square, which gives a second route to Exercise 11.

<!-- unit: kind=proof id=grp.foundations.division-characterisation.proof-reduce-to-one-sided-axioms of=grp.foundations.division-characterisation check=attacked -->
**Proof A of the characterisation: build a left identity and left inverses, then apply the one-sided theorem.**

*Idea.* Solve $ya = a$ for one element $a$; the solution is a left identity *for $a$*. Then show it serves every element before calling it a left identity.

*Statement 1 implies statement 3.* In a group, $x = a^{-1}b$ and $y = ba^{-1}$ solve the two equations, by [[grp.foundations.cancellation]].

*Statement 3 implies statement 1.* $S$ is not empty, so choose $a \in S$. The equation $ya = a$ has a solution; call it $e$, so $ea = a$. So far $e$ is known to fix only $a$.

*$e$ is a left identity.* Let $b \in S$. The equation $ax = b$ has a solution $x$, so $b = ax$. Then $eb = e(ax) = (ea)x = ax = b$. So $eb = b$ for every $b \in S$.

*Left inverses.* For each $b \in S$ the equation $yb = e$ has a solution $y$, which is a left inverse of $b$ with respect to $e$.

So $S$ is a semigroup with a left identity with respect to which every element has a left inverse, and by [[grp.foundations.one-sided-axioms]] it is a group. $\blacksquare$

*Uses.* [[grp.foundations.one-sided-axioms]], and for the easy direction [[grp.foundations.cancellation]].
*Packaging.* Direct.

*What the proof used.* Besides associativity, three things: that $ya = a$ has a solution for the one chosen $a$, that is $a \in Sa$; that $ax = b$ has a solution for that same $a$ and every $b$, that is $aS = S$; and that $yb = e$ has a solution for every $b$, that is $e \in Sb$. No other instance of statement 3 was used. Exercise 13 asks which conditions on the sets $aS$ and $Sa$ this leaves, and whether they can be weakened further.

<!-- unit: kind=proof id=grp.foundations.division-characterisation.proof-build-an-identity-then-inverses of=grp.foundations.division-characterisation check=attacked -->
**Proof B: build a left and a right identity, show they agree, then solve for inverses.**

*Idea.* Do on both sides what Proof A did on the left, so that nothing one-sided is needed afterwards.

Assume statement 3 and choose $a \in S$.

*A left identity.* As in Proof A: solve $ea = a$; every $b$ is $ax$ for some $x$, so $eb = (ea)x = ax = b$.

*A right identity.* Solve $af = a$ for $f$. Every $b \in S$ is $ya$ for some $y$, by solvability of $ya = b$, so $bf = (ya)f = y(af) = ya = b$. So $bf = b$ for every $b$.

*They agree.* Evaluate $ef$ in two ways: $ef = f$ because $e$ is a left identity, and $ef = e$ because $f$ is a right identity. So $e = f$, and $e$ is a two-sided identity.

*Inverses.* Let $b \in S$. Solve $bx = e$ and $yb = e$. Then

$$y = ye = y(bx) = (yb)x = ex = x ,$$

so $x = y$ satisfies $bx = xb = e$, and $x$ is an inverse of $b$. So $S$ is a group. $\blacksquare$

*Uses.* Associativity and statement 3.
*Packaging.* Direct.

**Comparing the two proofs.** Proof B is self-contained and symmetric, and every step is one evaluation of a product. Proof A is shorter because it hands the work to [[grp.foundations.one-sided-axioms]], and by doing so it uses only part of the hypothesis (see its "What the proof used"). Proof B uses both halves of the hypothesis for many elements, so it hides this. In both, the identity found by solving $ea = a$ is at first an identity for $a$ alone, and the next step, writing an arbitrary $b$ as $ax$, is what makes it an identity for every element. Skipping that step is the usual error in this proof.

<!-- unit: kind=proof id=grp.foundations.finite-cancellative-monoid.proof-injective-translation-is-onto of=grp.foundations.finite-cancellative-monoid check=attacked -->
**Proof A of the theorem on finite cancellative monoids: an injective translation is onto.**

*Idea.* Left translation by $a$ is injective by cancellation; on a finite set it is then onto, so it reaches $e$.

Let $a \in M$ and consider the map $\lambda_a \colon M \to M$, $x \mapsto ax$. By left cancellation it is injective. An injective map from a finite set to itself is onto, since its image has as many elements as the set. So $e = \lambda_a(b) = ab$ for some $b \in M$. Then

$$a(ba) = (ab)a = ea = a = ae ,$$

and left cancellation of $a$ gives $ba = e$. So $b$ is a two-sided inverse of $a$. As $a$ was arbitrary, $M$ is a group. $\blacksquare$

*Uses.* Left cancellation and finiteness. The step "injective, hence onto" is Proof B of [[grp.foundations.translations-are-bijections]] in a monoid.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.foundations.finite-cancellative-monoid.proof-powers-repeat of=grp.foundations.finite-cancellative-monoid check=attacked -->
**Proof B: the powers of an element repeat.**

*Idea.* The powers $a, a^2, a^3, \dots$ cannot all be different in a finite monoid. Cancel the shorter power from an equation between two of them, and a power of $a$ equals $e$; one power lower is then an inverse.

Let $a \in M$ and let $M$ have $N$ elements. The $N + 1$ powers $a^1, a^2, \dots, a^{N+1}$ lie in $M$, so two are equal: $a^i = a^j$ with $1 \le j < i$. By the law $a^m a^n = a^{m+n}$ for non-negative exponents in a monoid (`grp.foundations.powers-in-a-monoid`),

$$a^j a^{i-j} = a^i = a^j = a^j e .$$

Left cancellation of the element $a^j$ gives $a^{i-j} = e$. Put $k = i - j \ge 1$ and $b = a^{k-1}$ (with $a^0 = e$). Then $ab = a^k = e$ and $ba = a^k = e$, again by the law of exponents. So $b$ is an inverse of $a$, and $M$ is a group. $\blacksquare$

*Uses.* Left cancellation, finiteness, and the laws of exponents in a monoid.
*Packaging.* Direct; the pigeonhole principle on the list of powers.

**Comparing the two proofs.** Proof A finds the inverse of $a$ as an element that the translation by $a$ carries to $e$, without saying which. Proof B names it: the inverse of $a$ is a power of $a$. That extra information is what [[grp.foundations.order-of-element]] develops: in a finite group the least $k \ge 1$ with $a^k = e$ is the order of $a$, and $a^{-1} = a^{k-1}$. Proof A generalises in another direction: it cancels only the element $a$ itself, so it shows that in any finite monoid an element $a$ with $ax = ay \Rightarrow x = y$ is invertible, whether or not other elements can be cancelled.

*What the two proofs used.* Each cancels only on the left. Right cancellation, assumed in the statement, is never used; so a finite monoid with left cancellation alone is a group. The identity, on the other hand, is used in both (as the target of $\lambda_a$ in A, and to write $a^j = a^j e$ in B), and it cannot be dropped from the version with left cancellation alone: see [[grp.foundations.false-one-sided-cancellation-suffices]]. It can be dropped when both cancellation laws are kept (Exercise 11).

## Examples and false neighbours

<!-- unit: kind=example id=grp.foundations.eg-reversal-for-matrices-and-maps check=attacked,script -->
**Example (the order reverses: matrices and maps).**

*Matrices.* In the group of invertible $2 \times 2$ real matrices under multiplication, let

$$A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \qquad AB = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}.$$

Then $A^{-1}$ and $B^{-1}$ have $-1$ in place of the off-diagonal $1$, and

$$(AB)^{-1} = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix} = B^{-1}A^{-1}, \qquad A^{-1}B^{-1} = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix} \ne (AB)^{-1} .$$

*Maps.* In the group of bijections of the real line under composition, let $f(x) = 2x$ and $g(x) = x + 1$. Then $(f \circ g)(x) = 2x + 2$: first add one, then double. To undo this, first halve and then subtract one: $(f \circ g)^{-1}(y) = y/2 - 1 = (g^{-1} \circ f^{-1})(y)$. The other order, $(f^{-1} \circ g^{-1})(y) = (y - 1)/2$, is the inverse of $g \circ f$, not of $f \circ g$. This is the rule of [[grp.foundations.inverse-of-product]], seen in the everyday form: to undo putting on socks and then shoes, take off the shoes first.

<!-- unit: kind=example id=grp.foundations.eg-table-with-no-identity check=attacked,script -->
**Example (a table that is not a group table: no identity).** On the set with elements $1, a, b$ define an operation by the table below, the entry in row $x$ and column $y$ being $x \ast y$.

| $\ast$ | $1$ | $a$ | $b$ |
|---|---|---|---|
| $1$ | $1$ | $b$ | $a$ |
| $a$ | $b$ | $a$ | $1$ |
| $b$ | $a$ | $1$ | $b$ |

Every table defines a binary operation, and this one is even a Latin square: each row and each column lists every element once. But it is not a group table. A group table has a row that copies the column labels (statement 2 of [[grp.foundations.cayley-table]]), and here no row does: the row of $1$ is $1, b, a$. So no element is a left identity, and in particular the element called $1$ is not an identity; a name is not a property. The operation also fails associativity: $(1 \ast a) \ast b = b \ast b = b$, while $1 \ast (a \ast b) = 1 \ast 1 = 1$.

(This table is the operation $x \ast y = -x - y$ on the residues modulo $3$, with $1, a, b$ standing for $0, 1, 2$.)

<!-- unit: kind=example id=grp.foundations.eg-tables-of-order-at-most-four check=attacked,script -->
**Example (every Latin square with an identity of order at most four is a group table).** Fill in every table on $n \le 4$ symbols whose first row and column copy the labels (so that the first symbol $e$ is an identity) and in which each row and each column lists every symbol once. Then check which are group tables.

*$n = 1$ and $n = 2$.* On one symbol there is one table, the trivial group. On $e, a$ the entry $aa$ cannot be $a$, which already stands in column $a$ (in row $e$), so $aa = e$: the table of the residues modulo $2$.

*$n = 3$, symbols $e, a, b$.* Row $a$ already has $a$ (in column $e$) and column $a$ already has $a$ (in row $e$), so $aa \in \lbrace e, b \rbrace$. If $aa = e$, then the last entry of row $a$ is $ab = b$, but $b$ already stands in column $b$ (row $e$). So $aa = b$, then $ab = e$, and the columns force $ba = e$ and $bb = a$. There is exactly one table, and renaming $e, a, b$ as $0, 1, 2$ turns it into the table of the residues modulo $3$.

*$n = 4$, symbols $e, a, b, c$.* As before, $aa \ne a$, so $aa \in \lbrace e, b, c \rbrace$.

- $aa = e$. Row $a$ needs $b, c$ in columns $b, c$; column $b$ already has $b$, so $ab = c$ and $ac = b$. Column $a$ needs $b, c$ in rows $b, c$; row $b$ already has $b$, so $ba = c$ and $ca = b$. The four entries left in rows $b, c$ and columns $b, c$ must use $e$ and $a$, which gives two tables: either $bb = cc = e$, $bc = cb = a$, or $bb = cc = a$, $bc = cb = e$.
- $aa = b$. Row $a$ needs $e, c$ in columns $b, c$; column $c$ already has $c$, so $ac = e$ and $ab = c$. Column $a$ needs $c, e$ in rows $b, c$; row $c$ already has $c$, so $ca = e$ and $ba = c$. Row $b$ needs $e, a$ in columns $b, c$; column $c$ already holds $e$ (in row $a$), so $bc = a$ and $bb = e$. Row $c$ then needs $a, b$ in columns $b, c$; column $b$ already holds $b$ and $c$, so $cb = a$ and $cc = b$. One table.
- $aa = c$. Exchanging the names $b$ and $c$ turns this case into the previous one, so it gives one table.

So there are four tables. Each is a group table after renaming. The first table with $aa = e$ is the table of the rectangle in [[grp.foundations.pair-residues-mod-4-and-rectangle]], with $a, b, c$ named $r, h, v$. The second is the table of the residues modulo $4$ with $e, b, a, c$ named $0, 1, 2, 3$ (here $b$ plays the part of $1$: $bb = a$, $bbb = ab = c$, $bbbb = cb = e$). The table with $aa = b$ is the residues modulo $4$ with $e, a, b, c$ named $0, 1, 2, 3$, and the table with $aa = c$ is the same with $e, a, c, b$ named $0, 1, 2, 3$. A renaming carries products to products, so it carries associativity across: a table that becomes a group table after renaming is itself associative (this is `grp.foundations.transport-of-structure` of the previous lesson). So for $n \le 4$ the row-and-column rule with an identity does produce only group tables. For $n = 5$ it does not: [[grp.foundations.false-latin-square-is-a-group-table]].

<!-- unit: kind=example id=grp.foundations.eg-relation-forces-a-fifth-power check=attacked -->
**Example (relations force an order).** Let $a, b$ be elements of a group with $a^2 = e$ and $ab^2a = b^3$. Then $b^5 = e$.

Since $a^2 = e$, $a$ is its own inverse, so the relation says $ab^2a^{-1} = b^3$. Two facts about $x \mapsto axa$ are used. First, $(axa)(aya) = ax(aa)ya = axya$, so it respects products, and by induction $(axa)^k = ax^ka$ for every $k \ge 1$. Second, applying it twice gives $a(axa)a = (aa)x(aa) = x$.

*Cube the relation.* $b^9 = (b^3)^3 = (ab^2a)^3 = a(b^2)^3 a = ab^6a$.

*Undo the relation, then square.* Applying $x \mapsto axa$ to both sides of $ab^2a = b^3$ gives $b^2 = ab^3a$. Squaring, $b^4 = (ab^3a)^2 = ab^6a$.

So $b^9 = ab^6a = b^4$, and multiplying both sides by $b^{-4}$ gives $b^5 = e$ by [[grp.foundations.laws-of-exponents]].

This does not say $b$ has five distinct powers; $b = e$ satisfies both relations. The order of $b$ divides $5$ (in the sense of [[grp.foundations.order-of-element]]), and Exercise 12 finds a group in which it is exactly $5$.

<!-- unit: kind=false-statement id=grp.foundations.false-left-identity-with-right-inverses check=attacked,script -->
**False: "a semigroup with a left identity, with respect to which every element has a right inverse, is a group."**

*Why it is tempting.* [[grp.foundations.one-sided-axioms]] holds for left-and-left and for right-and-right, so it seems the sides should not matter.

*Witness.* Let $S$ have two elements $p, q$, with $x \ast y = y$ for all $x, y$. It is associative: $(x \ast y) \ast z = z$ and $x \ast (y \ast z) = y \ast z = z$. Every element is a left identity, since $e \ast y = y$. Take $e = p$; for every $a$, $a \ast p = p$, so $p$ is a right inverse of every element with respect to $p$. But $S$ is not a group: an identity $f$ would need $x \ast f = x$, that is $f = x$, for both $x = p$ and $x = q$.

*Where the argument fails.* The right-hand version of the theorem came from the left-hand version through the operation $a \circ b = ba$, which turns a left identity into a right identity and left inverses into right inverses at the same time. A mixed hypothesis goes to a mixed hypothesis, so it is never reached that way. Directly: Proof A needs to compute $(cb)(ab) = c\,((ba)\,b)$ and replace $ba$ by $e$; with right inverses the known equation is $ab = e$, and the product that would collapse needs $e$ to act on the right. Exercise 7 shows exactly where a "proof" goes wrong.

<!-- unit: kind=false-statement id=grp.foundations.false-one-sided-division check=attacked,script -->
**False: "a non-empty semigroup in which $aS = S$ for every $a$ is a group."**

*Why it is tempting.* In a group each left translation is onto, and Proof A of [[grp.foundations.division-characterisation]] looks as though it could get a left identity from $aS = S$ alone.

*Witness.* The same semigroup, $x \ast y = y$ on $\lbrace p, q \rbrace$. For each $a$, $aS = \lbrace a \ast p, a \ast q \rbrace = \lbrace p, q \rbrace = S$. It is not a group, as shown above. Here $Sa = \lbrace a \rbrace$ for each $a$.

*Where the argument fails.* Proof A obtains its candidate identity by solving $ya = a$, and the left inverses by solving $yb = e$. Both are equations of the form $ya = b$, about which $aS = S$ says nothing. In this witness the step that finds $e$ happens to succeed ($p \ast p = p$), but the step that finds left inverses fails: $y \ast b = b$ for every $y$, so $y \ast b = e$ has no solution when $b \ne e$.

In general even the first step can fail, since it needs $a \in Sa$, which $aS = S$ does not supply. For a witness, let $S$ be the set of injective maps $f$ from $\lbrace 0, 1, 2, \dots \rbrace$ to itself whose image leaves out infinitely many numbers (for instance $n \mapsto 2n$), with the product $fg$ defined as *first $f$, then $g$*, that is $g \circ f$. Composites of such maps are again such maps, and composition is associative. For each $f$, $fS = S$: given $h \in S$, define $g$ on the image of $f$ by $g(f(n)) = h(n)$, which is well defined because $f$ is injective, split the infinite set of numbers outside the image of $h$ into two infinite halves, and send the numbers outside the image of $f$ injectively into the first half. Then $g$ is injective, the second half lies outside its image, so $g \in S$, and $fg = g \circ f = h$. But $f \notin Sf$: if $gf = f$, that is $f \circ g = f$, then $g(n) = n$ for every $n$ because $f$ is injective, and the identity map is not in $S$. So the equation $yf = f$ has no solution for any $f$.

<!-- unit: kind=false-statement id=grp.foundations.false-one-sided-cancellation-suffices check=attacked,script -->
**False: "a finite non-empty semigroup with left cancellation is a group."**

*Why it is tempting.* Both proofs of [[grp.foundations.finite-cancellative-monoid]] cancel only on the left.

*Witness.* Again $x \ast y = y$ on $\lbrace p, q \rbrace$. If $a \ast x = a \ast y$ then $x = y$, so left cancellation holds. Right cancellation fails: $p \ast p = q \ast p$ with $p \ne q$. It is not a group.

*Where the argument fails.* The proofs used the identity, not right cancellation. Proof A needs an identity $e$ for the translation $\lambda_a$ to reach; here $\lambda_a$ is onto but there is no $e$. So the true statement is: with an identity, one-sided cancellation suffices; without an assumed identity, two-sided cancellation suffices (Exercise 11), and the semigroup above shows that one side is then not enough.

<!-- unit: kind=false-statement id=grp.foundations.false-cancellative-monoid-is-a-group check=attacked -->
**False: "a monoid with left and right cancellation is a group" (finiteness dropped).**

*Why it is tempting.* Cancellation is what a group gives, and [[grp.foundations.finite-cancellative-monoid]] says it is enough.

*Witness.* The non-negative integers $0, 1, 2, \dots$ under addition form a monoid with identity $0$, and $m + x = m + y$ implies $x = y$. But $1 + x = 0$ has no solution among the non-negative integers, so $1$ has no inverse.

*Where the argument fails.* In Proof A, the translation $x \mapsto 1 + x$ is injective but misses $0$: "injective implies onto" needs a finite set. In Proof B, the powers of $1$ in additive notation, $1, 2, 3, \dots$, never repeat.

<!-- unit: kind=false-statement id=grp.foundations.false-inverse-of-product-keeps-the-order check=attacked,script -->
**False: "$(ab)^{-1} = a^{-1}b^{-1}$."**

*Why it is tempting.* It is the rule $(xy)^{-1} = x^{-1}y^{-1}$ for non-zero numbers, which do commute.

*Witness.* In the group of permutations of $\lbrace 1, 2, 3 \rbrace$ ([[grp.zoo.s3]]) let $a = (1\,2)$ and $b = (2\,3)$. Then $ab = (1\,2\,3)$, whose inverse is $(1\,3\,2)$, while $a^{-1}b^{-1} = ab = (1\,2\,3)$.

*Where the argument fails.* The true rule is $(ab)^{-1} = b^{-1}a^{-1}$ ([[grp.foundations.inverse-of-product]]). So the false rule holds for a pair $a, b$ exactly when $b^{-1}a^{-1} = a^{-1}b^{-1}$. Taking inverses of both sides, by the true rule, this is $ab = ba$. Since $x \mapsto x^{-1}$ is a bijection (it is its own inverse), the two equations are equivalent: the false rule holds for $a, b$ if and only if $a$ and $b$ commute.

<!-- unit: kind=false-statement id=grp.foundations.false-square-of-product check=attacked,script -->
**False: "$(ab)^2 = a^2b^2$."**

*Why it is tempting.* It is the rule for numbers, and statement 4 of [[grp.foundations.laws-of-exponents]] proves it for commuting elements.

*Witness.* With $a = (1\,2)$ and $b = (2\,3)$ as above, $(ab)^2 = (1\,2\,3)^2 = (1\,3\,2)$, while $a^2 = b^2 = e$, so $a^2b^2 = e$.

*Where the argument fails.* $(ab)^2 = abab$ and $a^2b^2 = aabb$. By left cancellation of $a$ and right cancellation of $b$ ([[grp.foundations.cancellation]]), $abab = aabb$ holds if and only if $ba = ab$. So the rule holds for a pair exactly when the pair commutes; the step that fails in the tempting argument is the rearrangement $abab = aabb$, which moves $b$ past $a$.

<!-- unit: kind=false-statement id=grp.foundations.false-latin-square-is-a-group-table check=attacked,script -->
**False: "a Latin square with an identity row and column is the table of a group."**

*Why it is tempting.* Every group table is such a square ([[grp.foundations.cayley-table]]), and for at most four symbols every such square is a group table ([[grp.foundations.eg-tables-of-order-at-most-four]]).

*Witness.* On $e, a, b, c, d$:

| $\ast$ | $e$ | $a$ | $b$ | $c$ | $d$ |
|---|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $c$ | $d$ |
| $a$ | $a$ | $e$ | $c$ | $d$ | $b$ |
| $b$ | $b$ | $d$ | $e$ | $a$ | $c$ |
| $c$ | $c$ | $b$ | $d$ | $e$ | $a$ |
| $d$ | $d$ | $c$ | $a$ | $b$ | $e$ |

Each row and each column lists every symbol once, and $e$ is a two-sided identity. Every element is its own inverse. But $(a \ast a) \ast b = e \ast b = b$, while $a \ast (a \ast b) = a \ast c = d$. So the operation is not associative.

*Where the argument fails.* The row-and-column property is equivalent to the solvability and uniqueness of the equations $ax = b$ and $ya = b$, and with an identity it gives everything in the definition of a group except associativity, which it does not touch. The derivation for $n \le 4$ found only group tables because there were so few squares, not because of a general reason.

## Exercises

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) Let $a, b, c$ be elements of a group. Find all $x$ with $axb = c$.

(b) In the group of permutations of $\lbrace 1, 2, 3 \rbrace$, take $a = (1\,2\,3)$, $b = (1\,2)$ and $c = (2\,3)$, and compute the answer to (a) as a permutation. Compare it with $a^{-1}b^{-1}c$.

<details>
<summary>Solution</summary>

**Answer.** (a) Exactly one, $x = a^{-1}cb^{-1}$. (b) $x = (1\,2\,3)$, while $a^{-1}b^{-1}c = e$, which is not a solution.

(a) Put $z = xb$. The equation $az = c$ has exactly one solution, $z = a^{-1}c$, and $xb = z$ has exactly one solution, $x = zb^{-1}$ ([[grp.foundations.cancellation]], statement 2). So $axb = c$ holds exactly when $x = a^{-1}cb^{-1}$.

(b) $a^{-1} = (1\,3\,2)$ and $b^{-1} = b$. Compute $x = (1\,3\,2)(2\,3)(1\,2)$ from right to left: $1 \mapsto 2 \mapsto 3 \mapsto 2$, $2 \mapsto 1 \mapsto 1 \mapsto 3$, $3 \mapsto 3 \mapsto 2 \mapsto 1$. So $x = (1\,2\,3)$. Check: $axb = (1\,2\,3)(1\,2\,3)(1\,2) = (1\,3\,2)(1\,2)$, which sends $1 \mapsto 2 \mapsto 1$, $2 \mapsto 1 \mapsto 3$, $3 \mapsto 3 \mapsto 2$, that is $(2\,3) = c$.

The expression $a^{-1}b^{-1}c$, obtained by moving $b$ to the other side as if the group were abelian, is $(1\,3\,2)(1\,2)(2\,3)$: $1 \mapsto 1 \mapsto 2 \mapsto 1$, $2 \mapsto 3 \mapsto 3 \mapsto 2$, $3 \mapsto 2 \mapsto 1 \mapsto 3$, the identity. And $a\,e\,b = ab = (1\,3)$, which is not $c$.

**Techniques.** None from the registry. The solution applies cancellation twice, each time on the side where the factor stands.

**Where else.** The same solution, written $x = a^{-1}cb^{-1}$, says that the set of $x$ with $axb = c$ is a single point; for a subgroup in place of a point, sets of the form $aHb$ are studied in [[grp.cosets.coset]]. Conjugation, $x = a^{-1}ca$, is the case $b = a^{-1}$ read backwards, and [[grp.homs.inner-automorphisms]] studies it.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false? Give a proof or a witness.

(a) In every group, if $xx = x$ then $x = e$.

(b) In every monoid, if $xx = x$ then $x$ is the identity.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) $xx = x = xe$, and left cancellation of $x$ ([[grp.foundations.cancellation]]) gives $x = e$.

(b) The integers under multiplication form a monoid with identity $1$, and $0 \cdot 0 = 0$ with $0 \ne 1$. The proof of (a) fails at the cancellation: $0$ cannot be cancelled, since $0 \cdot 1 = 0 \cdot 2$ with $1 \ne 2$. The proof of cancellation in a group multiplied by the inverse of the cancelled element, and $0$ has no inverse in this monoid.

**Techniques.** None from the registry. Part (a) is one cancellation; part (b) is a witness in a familiar monoid.

**Where else.** The lemma of [[grp.foundations.one-sided-axioms.proof-only-idempotent-is-the-identity]] proves (a) under weaker hypotheses, with a left identity and left inverses only. Assuming finiteness does not repair (b): the residues $0, 1$ modulo $2$ under multiplication form a monoid with identity $1$, and $0 \cdot 0 = 0$; so do the residues modulo $4$ under multiplication, in which $0$ and $1$ are the elements with $xx = x$.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Let $S$ be a semigroup with an element $e$ such that $xe = x$ for every $x \in S$, and such that every $x \in S$ has some $y \in S$ with $xy = e$. Supply the missing expression in the following proof, and the reason for each of the two equalities on either side of it.

> Let $x \in S$ with $xx = x$, and choose $y$ with $xy = e$. Then $x = xe = \ \underline{\qquad}\ = (xx)y = xy = e$.

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $x(xy)$.

The equality $xe = x(xy)$ replaces $e$ by $xy$, which is allowed because $xy = e$ by the choice of $y$. The equality $x(xy) = (xx)y$ is associativity. The other steps: $x = xe$ because $e$ is a right identity, $(xx)y = xy$ because $xx = x$, and $xy = e$ again by the choice of $y$. No step uses a left identity or cancellation, which are not yet available under these hypotheses.

**Techniques.** [[tech.evaluate-a-product-two-ways]]: the product $xxy$ is evaluated as $x(xy) = xe = x$ and as $(xx)y = xy = e$.

**Where else.** This is the mirror image of the lemma in [[grp.foundations.one-sided-axioms.proof-only-idempotent-is-the-identity]], with every product written in the reverse order. The same move proves the uniqueness of inverses in [[grp.foundations.identity-and-inverse-unique.proof-evaluate-a-product-two-ways]], and the agreement of the left and right identities in [[grp.foundations.division-characterisation.proof-build-an-identity-then-inverses]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.04 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 4.** The invertible residues modulo $5$ are $1, 2, 3, 4$ and the invertible residues modulo $8$ are $1, 3, 5, 7$; each set is a group under multiplication of residues. Write out the two tables. For each, decide whether it becomes the table of the residues modulo $4$ under addition, or the table of the symmetries of a rectangle, after renaming its elements, and give a renaming where one exists.

<details>
<summary>Solution</summary>

**Answer.** Modulo $5$ the table becomes the table of the residues modulo $4$, by $1, 2, 4, 3 \mapsto 0, 1, 2, 3$. Modulo $8$ it becomes the table of the rectangle, by $1, 3, 5, 7 \mapsto e, h, v, r$. Neither becomes the other table.

The tables (products reduced modulo $5$ and modulo $8$):

| $\cdot$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|
| $1$ | $1$ | $2$ | $3$ | $4$ |
| $2$ | $2$ | $4$ | $1$ | $3$ |
| $3$ | $3$ | $1$ | $4$ | $2$ |
| $4$ | $4$ | $3$ | $2$ | $1$ |

| $\cdot$ | $1$ | $3$ | $5$ | $7$ |
|---|---|---|---|---|
| $1$ | $1$ | $3$ | $5$ | $7$ |
| $3$ | $3$ | $1$ | $7$ | $5$ |
| $5$ | $5$ | $7$ | $1$ | $3$ |
| $7$ | $7$ | $5$ | $3$ | $1$ |

*Telling them apart.* A renaming that carries one table to another sends the identity to the identity, and so it sends elements whose square is the identity to elements whose square is the identity. Count those elements. Modulo $5$: $1 \cdot 1 = 1$ and $4 \cdot 4 = 16 \equiv 1$, while $2 \cdot 2 = 4$ and $3 \cdot 3 = 9 \equiv 4$; so two. Modulo $8$: $1, 9, 25, 49$ are all $\equiv 1$; so four. The residues modulo $4$ have two such elements ($0$ and $2$) and the rectangle has four. So the table modulo $5$ can only match the residues modulo $4$, and the table modulo $8$ can only match the rectangle.

*Finding the renamings.* Modulo $5$ the powers of $2$ are $2^0 = 1$, $2^1 = 2$, $2^2 = 4$, $2^3 = 8 \equiv 3$, $2^4 = 16 \equiv 1$. Renaming $2^k$ as $k$, the product $2^j \cdot 2^k = 2^{j+k}$ becomes $j + k$ modulo $4$, because $2^4 \equiv 1$. Modulo $8$, every element other than $1$ squares to $1$ and the product of two different ones is the third ($3 \cdot 5 = 15 \equiv 7$, $3 \cdot 7 = 21 \equiv 5$, $5 \cdot 7 = 35 \equiv 3$); the rectangle has the same pattern ($hv = r$, $hr = v$, $vr = h$), so any renaming with $1 \mapsto e$ works.

**Techniques.** [[tech.distinguish-by-an-invariant]]: the number of elements whose square is the identity is preserved by any renaming that respects the tables.

**Where else.** The same count distinguishes the cyclic group of order $4$ ([[grp.zoo.cn]] with $n = 4$) from [[grp.zoo.v4]], and the structure of the unit groups modulo $n$ is the subject of [[grp.zoo.units-mod-n]]. A renaming that respects the operation is an isomorphism ([[grp.homs.homomorphism]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $a, b$ be elements of a group.

(a) Prove that $(aba^{-1})^n = ab^na^{-1}$ for every integer $n$, negative ones included.

(b) Deduce that if $aba^{-1} = b^k$ for some integer $k$, then $ab^na^{-1} = b^{kn}$ for every integer $n$.

<details>
<summary>Solution</summary>

(a) *For $n \ge 0$, by induction.* For $n = 0$ both sides are $e$, since $aea^{-1} = aa^{-1} = e$. If $(aba^{-1})^n = ab^na^{-1}$, then

$$(aba^{-1})^{n+1} = (aba^{-1})^n (aba^{-1}) = ab^n a^{-1} a b a^{-1} = ab^n b a^{-1} = ab^{n+1}a^{-1},$$

using the definition of powers, the induction hypothesis, $a^{-1}a = e$, and $b^nb = b^{n+1}$.

*For $n = -k$ with $k \ge 1$.* By statement 2 of [[grp.foundations.laws-of-exponents]] applied to the element $aba^{-1}$, then the case just proved, then the reversal rule for three factors ([[grp.foundations.inverse-of-product]]) together with $(a^{-1})^{-1} = a$ and $(b^k)^{-1} = b^{-k}$:

$$(aba^{-1})^{-k} = \bigl((aba^{-1})^k\bigr)^{-1} = (ab^ka^{-1})^{-1} = (a^{-1})^{-1}(b^k)^{-1}a^{-1} = ab^{-k}a^{-1}.$$

(b) By (a) and statement 3 of [[grp.foundations.laws-of-exponents]], $ab^na^{-1} = (aba^{-1})^n = (b^k)^n = b^{kn}$.

**Techniques.** None from the registry. Part (a) is an induction on $n$ upwards from $0$, with the negative case reduced to it by the rule for inverses; part (b) substitutes.

**Where else.** Part (a) says that $x \mapsto axa^{-1}$ respects powers; it respects all products, which is the statement that conjugation is an automorphism ([[grp.homs.inner-automorphisms]]). It gives at once that $b$ and $aba^{-1}$ have the same order, part of `grp.foundations.order-of-conjugate` in the next lesson. Part (b) is the computation behind [[grp.foundations.eg-relation-forces-a-fifth-power]] and Exercise 12, and it is used to multiply in semidirect products ([[grp.products.semidirect-product]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.06 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 6.** Let $G$ be a group. True or false? Give a proof or a witness for each.

(a) If $(ab)^{-1} = a^{-1}b^{-1}$ for all $a, b \in G$, then $G$ is abelian.

(b) If $(ab)^2 = a^2b^2$ for all $a, b \in G$, then $G$ is abelian.

(c) If $(ab)^3 = a^3b^3$ for all $a, b \in G$, then $G$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False.

(a) Let $x, y \in G$. Apply the hypothesis to $a = y^{-1}$ and $b = x^{-1}$: $(y^{-1}x^{-1})^{-1} = (y^{-1})^{-1}(x^{-1})^{-1} = yx$. By [[grp.foundations.inverse-of-product]] the left side is $(x^{-1})^{-1}(y^{-1})^{-1} = xy$. So $xy = yx$.

(b) $abab = aabb$ for all $a, b$. Cancel $a$ on the left and $b$ on the right ([[grp.foundations.cancellation]]): $ba = ab$.

(c) Let $G$ be the set of $3 \times 3$ matrices

$$\begin{pmatrix} 1 & u & w \\ 0 & 1 & v \\ 0 & 0 & 1 \end{pmatrix}$$

with $u, v, w$ in the field $\mathbb{F}_3$ of residues modulo $3$. These $27$ matrices form a group under matrix multiplication ([[grp.zoo.heisenberg-p]] for $p = 3$): the product of two of them has the same shape, with top-right entry $w + w' + uv'$, and each has determinant $1$ and an inverse of the same shape.

*Every element cubes to $I$.* Write such a matrix as $I + N$, where $N$ is the strictly upper triangular part. Then $N^2$ has only its top-right entry possibly non-zero, and $N^3 = 0$. Since $I$ commutes with $N$, the binomial expansion holds: $(I + N)^3 = I + 3N + 3N^2 + N^3 = I$, because $3 = 0$ in $\mathbb{F}_3$ and $N^3 = 0$. So $(ab)^3 = I = I \cdot I = a^3b^3$ for all $a, b \in G$.

*$G$ is not abelian.* Let $X$ have $u = 1, v = w = 0$ and $Y$ have $v = 1, u = w = 0$. Then $XY$ has $u = v = w = 1$, and $YX$ has $u = v = 1, w = 0$. So $XY \ne YX$.

Why (b) and (c) differ: the proof of (b) cancels $abab = aabb$ down to $ba = ab$. The same attempt for cubes starts from $ababab = aaabbb$, and cancelling $a$ on the left and $b$ on the right leaves only $baba = aabb$, that is $(ba)^2 = a^2b^2$, which is not a commutation.

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]] in (c), to show that every element has cube $I$.

**Where else.** Part (a) and the rule $(ab)^{-1} = b^{-1}a^{-1}$ give [[grp.foundations.exponent-two-abelian]] in one line. Groups in which $x \mapsto x^n$ respects products for some $n$ are studied in the commutator calculus of the nilpotent-groups cluster; the Heisenberg group returns as the standard example of a group of order $p^3$ ([[grp.zoo.heisenberg-p]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following argument claims to show that a semigroup $S$ with a left identity $e$, with respect to which every element has a right inverse, is a group. Exactly one step is wrong. Which, and why?

> Let $a \in S$. Choose $b$ with $ab = e$, and then $c$ with $bc = e$.
> (1) $ba = (ba)e$.
> (2) $(ba)e = (ba)(bc)$, since $bc = e$.
> (3) $(ba)(bc) = b\,(ab)\,c$, by associativity.
> (4) $b\,(ab)\,c = b\,(ec) = bc$, since $ab = e$ and $e$ is a left identity.
> (5) $bc = e$. So $ba = e$, and $b$ is a two-sided inverse of $a$.
> (6) $ae = a(ba) = (ab)a = ea = a$, so $e$ is also a right identity.
> Hence $S$ is a group.

<details>
<summary>Solution</summary>

**Answer.** Step (1).

Step (1) writes $ba = (ba)e$, which uses $e$ as a right identity. The hypothesis gives only $ex = x$. Every other step is the hypothesis, associativity, or a substitution of an equation already established: (2) substitutes $bc = e$; (3) is associativity; (4) uses $ab = e$ and $ec = c$; (5) is the choice of $c$; (6) uses (5), associativity, $ab = e$ and $ea = a$.

The conclusion is false, so some step had to fail: in the semigroup $x \ast y = y$ on two elements, with $e = p$, every element has right inverse $p$, and $S$ is not a group ([[grp.foundations.false-left-identity-with-right-inverses]]). There step (1), with $a = q$ and $b = p$ (a right inverse of $q$, since $q \ast p = p$), would say $p \ast q = (p \ast q) \ast p$, that is $q = p$.

**Techniques.** None from the registry. Each step is checked against the hypotheses, and the false conclusion is confirmed by a witness.

**Where else.** The same slip, using an identity or an inverse on the side where it was not given, is what [[grp.foundations.one-sided-axioms.proof-left-inverse-of-the-left-inverse]] avoids by bringing in the left inverse $c$ of $b$. Exercise 8 puts in order the correct proof for a right identity with right inverses, where this same first step, $ba = (ba)e$, is legitimate.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Let $S$ be a semigroup with an element $e$ such that $xe = x$ for every $x \in S$, and such that every $a \in S$ has some $b \in S$ with $ab = e$. A proof that $S$ is a group consists of six of the eight lettered lines below, each used once, followed by the closing line *So $e$ is a two-sided identity, each $a$ has some $b$ with $ab = ba = e$, and $S$ is a group*, which is not lettered and comes last. A line may be used only where the reason it gives is already established. The proof first shows $ba = e$ by one chain of equalities starting from $ba$, written over several lines, each beginning with the expression on which the previous line ended; then it shows that $e$ is also a left identity. Give the order of the six lines and name the two that do not belong.

- **A.** Then $ea = (ab)a = a(ba) = ae = a$, so $e$ is also a left identity.
- **B.** Since $e$ is a right identity, $ba = (ba)e$.
- **C.** Let $a \in S$. Choose $b$ with $ab = e$, and then $c$ with $bc = e$.
- **D.** Since $e$ is a left identity, $ba = e(ba)$.
- **E.** By associativity, then $ab = e$, then $be = b$: $(ba)(bc) = (b(ab))c = (be)c = bc$.
- **F.** Since $bc = e$, $(ba)e = (ba)(bc)$.
- **G.** By the choice of $c$, $cb = e$; so $c(ba) = (cb)a = ea$.
- **H.** And $bc = e$. So $ba = e$: the right inverse $b$ is also a left inverse of $a$.

<details>
<summary>Solution</summary>

**Answer.** C, B, F, E, H, A. Lines D and G do not belong.

C introduces $a$, $b$ and $c$, and must come first, since every other line mentions them. The chain from $ba$ must begin with a line that begins with $ba$: B or D, and D is excluded (below). Then each line is the only one that begins where the previous one ended: B ends at $(ba)e$, F starts there and ends at $(ba)(bc)$, E starts there and ends at $bc$, and H starts from $bc = e$ and concludes $ba = e$. Without the requirement that the chain be written in order, B, F and E could stand in any order between C and H, since each states its own equation and its reasons are all available after C; the statement asks for the chain so that the answer is unique. A uses $ba = e$, so it comes after H; since $a$ was arbitrary, it shows $ea = a$ for every $a$. The closing line then collects $xe = x$ (the hypothesis), $ex = x$ (line A) and $ab = ba = e$ (lines C and H).

Line D gives as its reason that $e$ is a left identity, which is what A proves, and A needs $ba = e$; so D cannot stand before A, and after A nothing remains that it could be used for, since the proof has six lines and the six above are all needed. Line G gives as its reason that $cb = e$ by the choice of $c$, but $c$ was chosen with $bc = e$: it uses a right inverse as a left inverse. That is the counterpart, for inverses, of the slip of Exercise 7, which used an identity on the side where it was not given; the mirror image of that slip is line D.

**Techniques.** [[tech.evaluate-a-product-two-ways]]: the product $b\,a\,b\,c$ is evaluated as $(ba)(bc) = (ba)e = ba$ and as $(b(ab))c = (be)c = bc = e$.

**Where else.** [[grp.foundations.one-sided-axioms.proof-left-inverse-of-the-left-inverse]] is the left-hand version of this proof, with every product reversed; there the right-hand version is obtained through the opposite operation instead. Line B is step (1) of Exercise 7, wrong there and right here, because here $e$ is a right identity. The order of the lines matters for the same reason in [[grp.foundations.division-characterisation.proof-reduce-to-one-sided-axioms]], where the identity for one element must be shown to serve every element before it is used.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.09 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 9.** Find each of the following, or show that none exists.

(a) A monoid with an element $a$ that has a left inverse ($ba = e$ for some $b$) but no right inverse.

(b) A monoid that is not a group, in which every element $a$ has a right inverse ($ab = e$ for some $b$).

<details>
<summary>Solution</summary>

**Answer.** (a) The monoid of all maps from $\lbrace 0, 1, 2, \dots \rbrace$ to itself under composition, with $a$ the map $n \mapsto n + 1$. (b) None exists.

(a) Let $M$ be the set of all maps $\mathbb{N} \to \mathbb{N}$, where $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$. Composition of maps is associative and the identity map is an identity, so $M$ is a monoid. Let $s(n) = n + 1$, and let $t(n) = n - 1$ for $n \ge 1$ and $t(0) = 0$. Then $t(s(n)) = t(n + 1) = n$ for every $n$, so $t \circ s$ is the identity map: $t$ is a left inverse of $s$. If $u$ were a right inverse, $s(u(0))$ would equal $0$; but every value of $s$ is at least $1$. So $s$ has no right inverse.

No finite monoid would do. If $ba = e$ in a finite monoid, then $ax = ay$ implies $x = bax = bay = y$, so $x \mapsto ax$ is injective, hence onto, so $ac = e$ for some $c$, and then $c = b$ by the remark after [[grp.foundations.identity-and-inverse-unique.proof-evaluate-a-product-two-ways]].

(b) Let $M$ be a monoid with identity $e$ in which every element has a right inverse. Then $e$ is in particular a right identity ($xe = x$ for all $x$), and every element has a right inverse with respect to it. By the right-hand version of [[grp.foundations.one-sided-axioms]], $M$ is a group. So no such monoid exists, finite or infinite.

**Techniques.** [[tech.compare-sizes-to-force-equality]] in the remark on finite monoids: an injective translation of a finite set is onto. Part (a) uses none from the registry: it takes the standard monoid of all maps of $\mathbb{N}$ and computes in it, and part (b) applies [[grp.foundations.one-sided-axioms]] directly.

**Where else.** The invertible elements of a monoid and the monoid of all maps of a set are in the first two lessons of this cluster (`grp.foundations.invertible-element`, `grp.foundations.eg-bijections-of-a-set`). The shift $s$ is the standard example of an operator with a one-sided inverse: written as an infinite matrix it shows that $AB = I$ need not imply $BA = I$, while for $n \times n$ matrices over a field it does, by a dimension argument that plays the part that finiteness plays in [[grp.foundations.finite-cancellative-monoid]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.10 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 10.** (a) A group has six elements $e, a, b, c, d, f$, with $e$ the identity, and part of its table is known:

$$aa = b, \qquad ab = e, \qquad cc = e, \qquad ca = d, \qquad ac = f .$$

Complete the table: give all thirty-six entries. Is the completion the table of a group, that is, does such a group exist?

(b) Is there a group table on six distinct elements $e, a, b, c, d, f$, with $e$ the identity, that contains the three entries $cc = a$, $ca = d$ and $ac = f$?

The table and the two verdicts are marked by rule; the reasons are in the solution.

<details>
<summary>Solution</summary>

**Answer.** (a) The completed table, entry in row $x$ and column $y$ equal to $xy$:

| $\cdot$ | $e$ | $a$ | $b$ | $c$ | $d$ | $f$ |
|---|---|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $c$ | $d$ | $f$ |
| $a$ | $a$ | $b$ | $e$ | $f$ | $c$ | $d$ |
| $b$ | $b$ | $e$ | $a$ | $d$ | $f$ | $c$ |
| $c$ | $c$ | $d$ | $f$ | $e$ | $a$ | $b$ |
| $d$ | $d$ | $f$ | $c$ | $b$ | $e$ | $a$ |
| $f$ | $f$ | $c$ | $d$ | $a$ | $b$ | $e$ |

It is the table of a group.

(b) No: any such table would have $d = f$.

(a) *What the given entries say.* $b = aa = a^2$ and $a^3 = ab = e$, so $b = a^{-1}$. $c^2 = e$, so $c = c^{-1}$. And $d = ca$, $f = ac$, with $d \ne f$, so $ca \ne ac$.

*The element $cac$.* Put $x = cac$. Test each of the six elements, using only cancellation ([[grp.foundations.cancellation]]) and the fact that the six names are distinct. If $x = e$ then $ca = c^{-1} = c$, so $a = e$. If $x = a$ then $cac = a$, so $ca = ac$ (multiply on the right by $c$), that is $d = f$. If $x = c$, cancelling $c$ on the left gives $ac = e$, so $a = c^{-1} = c$. If $x = d = ca$, cancelling $ca$ on the left gives $c = e$. If $x = f = ac$, cancelling $c$ on the right gives $ca = a$, so $c = e$. Each is a contradiction, so $cac = b = a^{-1}$.

*Every element has the form $a^ic^j$.* From $cac = a^{-1}$ and $c = c^{-1}$, Exercise 5 gives $ca^ic = (cac)^i = a^{-i}$, so $ca^i = a^{-i}c$ for every integer $i$. In particular $d = ca = a^{-1}c = bc$. The six elements are therefore $e = a^0$, $a$, $b = a^2$, $c$, $f = ac$, $d = a^2c$, and any product can be moved into the form $a^ic^j$ by the rule $ca^i = a^{-i}c$ and the laws of exponents:

$$(a^ic^j)(a^kc^l) = a^{i + (-1)^j k} c^{j + l},$$

with exponents of $a$ read modulo $3$ and of $c$ modulo $2$. Each entry of the table follows. For instance $cd = c\,a^2c = a^{-2}cc = a$, $df = a^2c\,ac = a^2a^{-1} = a$, and $fc = ac\,c = a$.

*It is a group table.* So far the table is only what a group with the given entries would be forced to have; that shows the completion is unique, not that it exists. For existence, take the permutations of $\lbrace 1, 2, 3 \rbrace$ ([[grp.zoo.s3]]) with $a = (1\,2\,3)$ and $c = (1\,2)$. Then $a^2 = (1\,3\,2)$, $a^3 = e$, $c^2 = e$, $ca = (2\,3)$, $ac = (1\,3)$ and $cac = (1\,3\,2) = a^{-1}$; the six permutations $e, a, a^2, c, ca, ac$ are distinct, so they are all the permutations of three points. Name them $e, a, b, c, d, f$. The given entries hold, and since these permutations satisfy $a^3 = c^2 = e$ and $cac = a^{-1}$, the computation above applies to them word for word, so their table is the table above. It is therefore the table of a group.

(b) Since $a = cc$, associativity gives $ac = (cc)c = c(cc) = ca$, so $f = d$, contradicting that the six elements are distinct. The row-and-column rule does not catch this by itself: there are Latin squares with identity $e$ that contain these three entries, and none of them is associative.

**Techniques.** [[tech.rewrite-to-a-normal-form]]: every element and every product is pushed into the shape $a^ic^j$. [[tech.realise-inside-a-concrete-group]]: associativity of the completed table is borrowed from the permutations of three points.

**Where else.** The rule $ca = a^{-1}c$ with $a^3 = c^2 = e$ is a presentation of the dihedral group of order $6$ ([[grp.zoo.dn]], [[grp.free.presentation]]). Pushing words into the shape $a^ic^j$ is the main tool for groups with one normal cyclic subgroup, as in [[grp.free.metacyclic-by-generators]]. That a group of order $6$ with a non-commuting pair has this table is part of the classification of small groups.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** (a) Let $S$ be a finite non-empty semigroup in which both cancellation laws hold: $ax = ay$ implies $x = y$, and $xa = ya$ implies $x = y$. Prove that $S$ is a group. (No identity is assumed.)

(b) Let $X$ be a set and $P$ a finite non-empty set of bijections from $X$ to $X$, such that $f \circ g \in P$ whenever $f, g \in P$. Prove that $P$ contains the identity map of $X$ and the inverse map of each of its elements.

<details>
<summary>Solution</summary>

(a) Let $a \in S$. The map $x \mapsto ax$ from $S$ to $S$ is injective, by left cancellation, and $S$ is finite, so it is onto: $aS = S$. Likewise $x \mapsto xa$ is injective by right cancellation, hence onto: $Sa = S$. This holds for every $a$, so by [[grp.foundations.division-characterisation]] $S$ is a group.

Both cancellation laws were needed: with left cancellation only, the semigroup $x \ast y = y$ on two elements has $aS = S$ for all $a$ and is not a group ([[grp.foundations.false-one-sided-cancellation-suffices]]).

(b) Composition of maps is associative, so $P$ is a finite non-empty semigroup. Both cancellation laws hold in it: if $f \circ g = f \circ h$, apply the inverse map $f^{-1}$ of the bijection $f$ (which exists as a map of $X$, though it is not yet known to lie in $P$) on the left to get $g = h$; if $g \circ f = h \circ f$, compose with $f^{-1}$ on the right. By (a), $P$ is a group under composition, with some identity element $u \in P$.

*$u$ is the identity map.* $u \circ u = u$, and composing on the left with the inverse map $u^{-1}$ gives $u = \mathrm{id}_X$.

*Inverses.* For $f \in P$, let $g \in P$ be its inverse in the group $P$. Then $f \circ g = \mathrm{id}_X$, and composing with $f^{-1}$ on the left gives $g = f^{-1}$. So $f^{-1} \in P$.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: an injective translation of a finite set is onto.

**Where else.** Part (b) is the observation behind the historical remark under [[grp.foundations.finite-cancellative-monoid]]: a finite set of permutations closed under composition is already a group. In the subgroup lesson it becomes the finite subgroup test (`grp.foundations.finite-subgroup-test`): a finite non-empty subset of a group closed under products is a subgroup. Exercise 14 gives a second proof of (a), through an element equal to its own square.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.12 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $a, b$ be elements of a group with $a^2 = e$ and $ab^ma = b^n$ for some integers $m$ and $n$.

(a) Find an exponent $N$, given by a formula in $m$ and $n$, such that $b^N = e$ always, and such that $N \ne 0$ whenever $n^2 \ne m^2$. Prove your answer.

(b) What does (a) give for $m = 1$, $n = 2$? Find a group and elements $a, b$ satisfying these relations in which $b \ne e$.

(c) Do the same for $m = 2$, $n = 3$.

(d) What does (a) give when $n = -m$? Is there any bound on the order of $b$ in that case?

<details>
<summary>Solution</summary>

**Answer.** (a) $N = n^2 - m^2$: $b^{n^2 - m^2} = e$. (b) $b^3 = e$; the permutations of three points with $a = (1\,2)$, $b = (1\,2\,3)$. (c) $b^5 = e$; the ten symmetries of a regular pentagon. (d) Nothing; there is no bound, for any $m$: $b$ can have every finite order $k \ge 1$, and infinite order.

(a) Write $\varphi(x) = axa$. Since $a^2 = e$, $a = a^{-1}$ and $\varphi(x) = axa^{-1}$. By Exercise 5(a), $\varphi(x^k) = \varphi(x)^k$ for every integer $k$; and $\varphi(\varphi(x)) = (aa)x(aa) = x$. The hypothesis says $\varphi(b^m) = b^n$, so applying $\varphi$ gives $\varphi(b^n) = b^m$. Now compute $\varphi(b^{mn})$ in two ways, using statement 3 of [[grp.foundations.laws-of-exponents]]:

$$\varphi(b^{mn}) = \varphi\bigl((b^m)^n\bigr) = \varphi(b^m)^n = (b^n)^n = b^{n^2}, \qquad \varphi(b^{mn}) = \varphi\bigl((b^n)^m\bigr) = \varphi(b^n)^m = (b^m)^m = b^{m^2}.$$

So $b^{n^2} = b^{m^2}$, and multiplying by $b^{-m^2}$ gives $b^{n^2 - m^2} = e$. The worked case $m = 2$, $n = 3$ of [[grp.foundations.eg-relation-forces-a-fifth-power]] is the special case $9 - 4 = 5$.

The exponent $n^2 - m^2$ is not always the best that can be said. For $m = 0$ the relation reads $a\,e\,a = b^n$, and $a\,e\,a = a^2 = e$, so $b^n = e$ directly, while (a) gives only $b^{n^2} = e$. Parts (b) and (c) are cases in which it cannot be improved.

(b) $n^2 - m^2 = 3$, so $b^3 = e$. In the permutations of $\lbrace 1, 2, 3 \rbrace$, with $a = (1\,2)$ and $b = (1\,2\,3)$: $a^2 = e$, and $aba = (1\,2)(1\,2\,3)(1\,2)$ sends $1 \mapsto 2 \mapsto 3 \mapsto 3$, $3 \mapsto 3 \mapsto 1 \mapsto 2$, $2 \mapsto 1 \mapsto 2 \mapsto 1$, so $aba = (1\,3\,2) = b^2$. Here $b \ne e$ and $b^3 = e$, so the bound of (a) is reached.

(c) $n^2 - m^2 = 5$, so $b^5 = e$. Let $b$ be the rotation of a regular pentagon by a fifth of a turn and $a$ the reflection in a line through a vertex and the centre. Then $a^2 = e$ and $aba = b^{-1}$, since reflecting, rotating and reflecting back rotates the other way. By Exercise 5(b), $ab^2a = b^{-2} = b^3$, because $b^5 = e$. And $b, b^2, b^3, b^4$ are rotations by non-zero angles less than a full turn, so none is $e$: the first positive power of $b$ equal to $e$ is $b^5$, and the bound is reached.

(d) $n^2 - m^2 = 0$ and $b^0 = e$ says nothing. It is enough to find, for each order, elements with $a^2 = e$ and $aba = b^{-1}$: since $a = a^{-1}$, the relation is $aba^{-1} = b^{-1}$, and Exercise 5(b), with the exponent there equal to $-1$, then gives $ab^ma = b^{-m}$ for every integer $m$, so the same $a$ and $b$ serve every case $n = -m$ at once.

Let $k \ge 1$, and consider the bijections of the residues $0, 1, \dots, k - 1$ modulo $k$, composed right to left, with $a(x) = -x$ and $b(x) = x + 1$. Then $a(a(x)) = x$, so $a^2 = e$, and $(aba)(x) = a(b(-x)) = a(-x + 1) = x - 1 = b^{-1}(x)$. The power $b^j$ is $x \mapsto x + j$, which is the identity exactly when $k$ divides $j$; so $b$ has exactly $k$ distinct powers, its order is $k$. For $k \ge 3$ this is the group of symmetries of a regular $k$-gon ([[grp.zoo.dn]]), with the vertices numbered $0, \dots, k - 1$ around it: $a$ is a reflection and $b$ the rotation by $1/k$ of a turn. The same formulas on all the integers, $a(x) = -x$ and $b(x) = x + 1$ as bijections of $\mathbb{Z}$, satisfy the same two relations by the same computation, and $b^j(0) = j \ne 0$ for $j \ne 0$, so there $b$ has infinite order.

*What else a reader might find.* Once orders are defined ([[grp.foundations.order-of-element]]), (a) says that the order of $b$ divides $n^2 - m^2$. When $m = 1$ the relation $aba = b^n$ says conjugation by $a$ raises $b$ to the power $n$, and (a) becomes the congruence $n^2 \equiv 1$ modulo the order of $b$; the next lesson proves the general form, for $a$ of any finite order (`grp.foundations.eg-conjugation-relation-and-a-congruence`).

**Techniques.** [[tech.transport-structure-along-an-isomorphism]], in the form the registry gives for conjugation: $\varphi(x) = axa$ is conjugation by $a$, a bijection that is its own inverse and respects powers (Exercise 5(a)), and the relation is carried across it. That $\varphi$ respects all products, and so is an isomorphism, is not used. [[tech.search-the-small-groups-first]]: the witness in (b) is the first non-abelian group on the standard list, $S_3$.

**Where else.** Relations of the form $aba^{-1} = b^n$ define the metacyclic groups ([[grp.free.metacyclic-by-generators]]) and the semidirect products of cyclic groups ([[grp.products.semidirect-product]]), where the same calculation decides which values of $n$ are allowed.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.13 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 13.** Let $S$ be a non-empty semigroup, and write $aS = \lbrace as : s \in S \rbrace$ and $Sa = \lbrace sa : s \in S \rbrace$. True or false? Give a proof or a witness.

(a) If $Sa = S$ for every $a \in S$, then $S$ is a group.

(b) If $Sa = S$ for every $a \in S$, and $a_0S = S$ for at least one $a_0 \in S$, then $S$ is a group.

(c) If $a_0S = S$ and $Sa_0 = S$ for at least one $a_0 \in S$, then $S$ is a group.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False.

(a) Let $S$ have two elements $p, q$ with $x \ast y = x$ for all $x, y$. It is associative: $(x \ast y) \ast z = x = x \ast (y \ast z)$. For each $a$, $Sa = \lbrace p \ast a, q \ast a \rbrace = \lbrace p, q \rbrace = S$. But $pS = \lbrace p \rbrace \ne S$, while in a group every left translation is onto ([[grp.foundations.translations-are-bijections]]). So $S$ is not a group. (This is the mirror image of the witness to [[grp.foundations.false-one-sided-division]].)

(b) Since $a_0 \in S = Sa_0$, there is $e \in S$ with $ea_0 = a_0$. Let $b \in S$. Since $b \in a_0S$, $b = a_0x$ for some $x$, and then $eb = (ea_0)x = a_0x = b$. So $e$ is a left identity. For each $b$, since $e \in Sb$, some $y$ has $yb = e$: a left inverse. By [[grp.foundations.one-sided-axioms]], $S$ is a group.

(c) Let $S$ be the residues $0, 1$ modulo $2$ under multiplication, and $a_0 = 1$. Then $1 \cdot S = S \cdot 1 = S$. But $S$ is not a group: an identity would have to be $1$, because $0 \cdot 1 = 0 \ne 1$; and $0 \cdot y = 0 \ne 1$ for every $y$, so $0$ has no inverse. In any monoid the identity $e$ has $eS = Se = S$, so (c) asks nothing beyond having an identity. What (b) adds is the condition on $Sa$ for *every* $a$, which supplies the left inverses.

**Techniques.** [[tech.ask-what-the-proof-used]]: (b) is read off from Proof A of [[grp.foundations.division-characterisation]], which used $aS = S$ for one element only. [[tech.drop-a-hypothesis]]: (a) drops the condition on one $a_0S$ and (c) weakens the condition on every $Sa$ to one $Sa_0$, and each finds a witness.

**Where else.** The same economy appears in [[grp.foundations.finite-cancellative-monoid]], where only left cancellation was used, and in the theorem on one-sided axioms, where a left identity and left inverses replace the two-sided ones. The witnesses $x \ast y = x$ and $x \ast y = y$ are the smallest non-empty semigroups that are not groups and have no zero element (an element $z$ with $zx = xz = z$ for every $x$); they are standard first tests for any claim about semigroups.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.14 form=prove marking=judged level=4 check=attacked -->
**Exercise 14.** (a) Prove that every finite non-empty semigroup has an element $x$ with $xx = x$.

(b) Give an infinite semigroup with no such element.

(c) Use (a) to give a second proof of Exercise 11(a): a finite non-empty semigroup with both cancellation laws is a group.

<details>
<summary>Solution</summary>

(a) Let $S$ be a finite non-empty semigroup with $N$ elements, and let $a \in S$. Positive powers $a^1, a^2, \dots$ are defined in any semigroup, and $a^ra^s = a^{r+s}$ for $r, s \ge 1$ by associativity. Among $a^1, \dots, a^{N+1}$ two are equal: $a^i = a^j$ with $1 \le i < j$. Put $k = j - i \ge 1$.

*Claim: $a^r = a^{r+k}$ for every $r \ge i$.* For $r = i$ this is $a^i = a^j$. For $r > i$, $a^{r+k} = a^{r-i}a^{i+k} = a^{r-i}a^j = a^{r-i}a^i = a^r$.

Applying the claim $t$ times gives $a^r = a^{r + tk}$ for every $r \ge i$ and $t \ge 0$. Take $r = ik$, which is at least $i$ because $k \ge 1$, and $t = i$:

$$a^{ik}a^{ik} = a^{ik + ik} = a^{ik} .$$

So $x = a^{ik}$ satisfies $xx = x$.

(b) The positive integers under addition: $n + n = n$ has no positive solution.

(c) Let $S$ be finite, non-empty and cancellative on both sides, and let $e \in S$ with $ee = e$, by (a). For any $x \in S$, $e(ex) = (ee)x = ex$, which says $e \cdot (ex) = e \cdot x$; left cancellation of $e$ gives $ex = x$. Likewise $(xe)e = x(ee) = xe$, and right cancellation gives $xe = x$. So $e$ is a two-sided identity, $S$ is a finite monoid with cancellation, and [[grp.foundations.finite-cancellative-monoid]] makes it a group.

Part (c) needs both cancellations; the semigroup $x \ast y = y$ on two elements has $p \ast p = p$ but no identity.

**Techniques.** [[tech.pigeonhole-on-powers]] in (a): two of the powers $a, a^2, \dots, a^{N+1}$ coincide. Without an identity there is nothing to cancel down to, so the move is completed differently: the repetition is used to find a power equal to its own square.

**Where else.** With cancellation, the same repetition gives $a^k = e$, which is Proof B of [[grp.foundations.finite-cancellative-monoid]] and, in a group, the finiteness of the order ([[grp.foundations.order-of-element]]). Elements with $xx = x$ (idempotents) are a basic tool in the study of finite semigroups.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.first-consequences.15 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 15.** Let $G$ be a finite group with $n$ elements and $A$ a subset of $G$ with more than $n/2$ elements. Prove that every element of $G$ can be written as $ab$ with $a, b \in A$. Show also that "more than $n/2$" cannot be replaced by "at least $n/2$".

<details>
<summary>Solution</summary>

Let $g \in G$ and put $B = \lbrace gb^{-1} : b \in A \rbrace$. The map $b \mapsto gb^{-1}$ from $A$ to $B$ is onto by the definition of $B$, and injective: if $gb^{-1} = gc^{-1}$ then $b^{-1} = c^{-1}$ by left cancellation ([[grp.foundations.cancellation]]), and taking inverses gives $b = c$ ([[grp.foundations.inverse-of-product]]). So $B$ has as many elements as $A$, more than $n/2$.

If $A$ and $B$ had no common element, $A \cup B$ would have more than $n/2 + n/2 = n$ elements, which is impossible inside $G$. So some $a$ lies in both: $a \in A$ and $a = gb^{-1}$ for some $b \in A$. Then $ab = g$.

*The bound is sharp.* In the group of residues modulo $2$ under addition, with $n = 2$, the subset $A = \lbrace 0 \rbrace$ has $n/2$ elements, and the only sum of two of its elements is $0 + 0 = 0$, so $1$ is not reached.

**Techniques.** None from the registry. The solution uses that a translate of the set of inverses of $A$ has the size of $A$, and that two subsets of a finite set whose sizes add up to more than the whole must meet.

**Where else.** A larger example of the sharp case: a subgroup $H$ of index $2$ has exactly $n/2$ elements and every product of two of them stays in $H$ ([[grp.cosets.index]]). Translates of subsets, and the fact that they keep their size, are the basis of [[grp.cosets.coset]] and of [[grp.cosets.product-formula]].

</details>

## Techniques in this lesson

**[[tech.evaluate-a-product-two-ways]]: write one product that contains both candidates and evaluate it twice.** Used in the uniqueness of the identity and of inverses ([[grp.foundations.identity-and-inverse-unique.proof-evaluate-a-product-two-ways]]), in both proofs of [[grp.foundations.one-sided-axioms]] (the product $(cb)(ab)$ in Proof A, the product $yxx$ in the lemma of Proof B), in Proof B of [[grp.foundations.division-characterisation]] (the products $ef$ and $ybx$), and in Exercises 3 and 8. Where else: the uniqueness of a two-sided identity in a monoid (`grp.foundations.neutral-element-unique`); [[grp.foundations.exponent-two-abelian]], where $ab$ is evaluated as its own inverse and as $b^{-1}a^{-1}$; the proof that a homomorphism sends the identity to the identity ([[grp.homs.homomorphism]]).

**[[tech.compare-sizes-to-force-equality]]: on a finite set, injective is enough.** Used in Proof B of [[grp.foundations.translations-are-bijections]], in Proof A of [[grp.foundations.finite-cancellative-monoid]], in Exercise 11 and in the remark on finite monoids in Exercise 9. Where else: the finite subgroup test under [[grp.foundations.subgroup]]; the proof that the units modulo $n$ form a group by injective multiplication (`grp.foundations.units-mod-n-form-a-group`); recognising an internal direct product by comparing orders ([[grp.products.internal-direct-product]]).

**[[tech.pigeonhole-on-powers]]: two of the powers of an element coincide.** Used in Proof B of [[grp.foundations.finite-cancellative-monoid]] and, adapted to a semigroup with no identity, in Exercise 14. Where else: that every element of a finite group has finite order ([[grp.foundations.order-of-element]], with the proof `grp.foundations.finite-group-is-torsion.proof-two-powers-coincide` in the next lesson).

**[[tech.act-on-itself-by-translation]]: multiplication by a fixed element permutes the group.** This lesson proves the fact behind the technique: [[grp.foundations.translations-are-bijections]], used again for the rows and columns of [[grp.foundations.cayley-table]] and in the pair. Where else: Cayley's theorem ([[grp.permutations.cayley]]); left cosets as orbits of a subgroup acting by translation ([[grp.cosets.coset]]).

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used in the false statements [[grp.foundations.false-cancellative-monoid-is-a-group]] (finiteness dropped), [[grp.foundations.false-one-sided-cancellation-suffices]] (the identity dropped from the version with one-sided cancellation), [[grp.foundations.false-one-sided-division]] (half the division hypothesis dropped), [[grp.foundations.false-square-of-product]] (commutativity dropped from statement 4 of the laws of exponents), and in Exercise 13(a) and (c). Where else: the monoid version of orbit–stabiliser ([[grp.actions.false-monoid-orbit-stabiliser]]).

**[[tech.ask-what-the-proof-used]]: reread the proof and keep only what it used.** Used after the proofs of [[grp.foundations.identity-and-inverse-unique]] (a left inverse and a right inverse agree in any monoid), of [[grp.foundations.finite-cancellative-monoid]] (left cancellation suffices), and of [[grp.foundations.division-characterisation]] (Proof A uses only part of the hypothesis), and in Exercise 13(b). Where else: Proof B of [[grp.actions.orbit-stabiliser]], which shows that Lagrange's theorem is not needed there.

**[[tech.dualise-the-statement]]: pass to the mirror image.** Used to get the right-hand version of [[grp.foundations.one-sided-axioms]] from the left-hand one through the operation $a \circ b = ba$, and in [[grp.foundations.false-left-identity-with-right-inverses]] to see why a mixed hypothesis is not reached that way. Where else: right cosets from left cosets by inversion ([[grp.cosets.coset]]).

**[[tech.transport-structure-along-an-isomorphism]]: carry a property across a renaming.** Used in [[grp.foundations.eg-tables-of-order-at-most-four]] to carry associativity from a known group to a table, and in Exercise 12 to carry a relation across conjugation by $a$, using only that conjugation is a bijection respecting powers. Where else: `grp.foundations.transport-of-structure` in the previous lesson; [[grp.homs.inner-automorphisms]].

**[[tech.look-at-the-smallest-case]]: work out the small cases in full first.** Used in [[grp.foundations.eg-tables-of-order-at-most-four]], which shows that the first Latin square with identity that is not a group table cannot have fewer than five symbols. Where else: [[grp.zoo.counterexamples]] collects smallest witnesses.

**[[tech.realise-inside-a-concrete-group]]: compute in a model.** Used in Exercise 10 (associativity borrowed from permutations). Where else: [[grp.permutations.cayley]], which realises every group as a group of permutations; the matrix model of [[grp.zoo.heisenberg-p]].

**[[tech.rewrite-to-a-normal-form]]: push every element into one shape.** Used in Exercise 10, where every element is $a^ic^j$. Where else: [[grp.zoo.dn]]; [[grp.free.metacyclic-by-generators]].

**[[tech.distinguish-by-an-invariant]]: count something a renaming preserves.** Used in the pair and in Exercise 4 (the number of elements whose square is the identity). Where else: telling the cyclic group of order $4$ ([[grp.zoo.cn]] with $n = 4$) from [[grp.zoo.v4]]; [[grp.zoo.d4]] from [[grp.zoo.q8]] by the number of elements of order $2$.

**[[tech.expand-one-plus-nilpotent-binomially]]: expand $(I + N)^k$.** Used in Exercise 6(c) to show that every element of the Heisenberg group over $\mathbb{F}_3$ has cube $I$. Where else: [[grp.zoo.heisenberg-p]] and the unitriangular groups of the linear-groups cluster.

**[[tech.search-the-small-groups-first]]: try the standard small groups.** Used for the witnesses in $S_3$ to [[grp.foundations.false-inverse-of-product-keeps-the-order]] and [[grp.foundations.false-square-of-product]], and in Exercise 12. Where else: [[grp.zoo.counterexamples]].

Exercises 1, 2, 5, 7 and 15 use none of these techniques, and Exercise 9 uses one only in a remark; each says so in its solution, with what it uses instead.

## Connections

- **What the lesson uses.** Only the definition of a group ([[grp.foundations.group]]) and, for semigroups and monoids, the definitions and the recursive definition of powers from the first lesson of the cluster (`lesson.grp.foundations.binary-operations`). The proof of the laws of exponents reproves the non-negative case rather than citing it.
- **What uses it.** Every later computation in group theory. Specifically: the criterion $g^k = e$ if and only if $|g|$ divides $k$ in [[grp.foundations.order-of-element]] uses the laws of exponents; the finite subgroup test under [[grp.foundations.subgroup]] uses that translations are bijections, as does Cayley's theorem ([[grp.permutations.cayley]]); [[grp.foundations.exponent-two-abelian]] is one line from the inverse of a product; every argument with cosets ([[grp.cosets.coset]]) uses cancellation.
- **Three routes to a group.** The lesson gives three theorems that produce a group from less than the axioms: one-sided axioms, solvable equations, and finite cancellation. They are linked: the second reduces to the first (Proof A of [[grp.foundations.division-characterisation]]), and the third reduces to the second when no identity is assumed (Exercise 11) or is proved directly when it is (both proofs of [[grp.foundations.finite-cancellative-monoid]]). Proof A of the last theorem is the same idea as Proof B of [[grp.foundations.translations-are-bijections]].
- **What it is easily confused with.** The sides in the one-sided axioms must match ([[grp.foundations.false-left-identity-with-right-inverses]]). The inverse of a product reverses the order ([[grp.foundations.false-inverse-of-product-keeps-the-order]]), and powers of a product split only for commuting factors ([[grp.foundations.false-square-of-product]]). The row-and-column property of a table is necessary but not sufficient ([[grp.foundations.false-latin-square-is-a-group-table]]). Cancellation gives a group only with finiteness and an identity, or with finiteness and both sides.
- **What generalises it.** A set with an operation whose table is a Latin square with an identity is called a *loop*, and an associative loop is a group; by [[grp.foundations.eg-tables-of-order-at-most-four]] and the 5 by 5 table above, the smallest loops that are not groups have five elements. No connection was looked for outside algebra.

## Check record

**Independent mathematics review, 10 December 2026.** Re-derived the arguments and checked finite examples in SageMath, including all Latin squares with an identity on up to four symbols and the matrix inverse calculations. No mathematical corrections were needed.

**State.** Written on 4 December 2026 and attacked in two rounds. *Round 1*, on 4 December 2026: a second agent, given only the lesson file, read the whole lesson, re-derived every proof and solution, and checked in particular that the proofs of [[grp.foundations.one-sided-axioms]], [[grp.foundations.division-characterisation]] and [[grp.foundations.finite-cancellative-monoid]], and Exercises 3, 7, 8, 11, 13(b) and 14(c), use no right identity, right inverse, uniqueness of inverses or cancellation before deriving it from the hypotheses given; it found no circularity. It recomputed the concrete claims (all agreed, including an exhaustive search for Exercise 10(b)) and raised thirteen objections. *Round 2*, on 5 December 2026: a further agent examined the twelve units changed in answer to round 1, namely [[grp.foundations.finite-cancellative-monoid]], [[grp.foundations.false-one-sided-division]], both proofs of [[grp.foundations.one-sided-axioms]], Proof A of [[grp.foundations.division-characterisation]], and Exercises 2, 3, 4, 8, 10, 12 and 13 (the note of Exercise 7, also changed after round 1, was not re-examined). It re-derived each proof and solution, recomputed their concrete claims independently (all agreed, including a search of all Latin squares with identity on six symbols for Exercise 10 and an enumeration of the semigroups on two elements for Exercise 13), checked the infinite witness of the false statement by hand, confirmed that ten of the thirteen first-round fixes resolved their objections, and raised ten objections, three of them completing first-round fixes 8, 10 and 13. All twenty-three objections were resolved by a fix to the text; none is open, and no unit is disputed. Every unit is marked `attacked` (round 1 read them all); units whose concrete claims the script asserts are also marked `script`. Nothing here has been read by a mathematician. The fix after round 2 changed these units, which have not been re-attacked since: [[grp.foundations.finite-cancellative-monoid]] (the historical remark), its Proof B `grp.foundations.finite-cancellative-monoid.proof-powers-repeat` (the paragraph "What the two proofs used"), Proof B of the characterisation `grp.foundations.division-characterisation.proof-build-an-identity-then-inverses` (the comparison of the proofs), and Exercises 2, 8, 12 and 13; it also changed two entries of the section on techniques, which is not a unit. No third attack is planned.

**Script.** `checks/first_consequences.py` asserts: the two tables of the pair, that both are Latin squares, and that no renaming carries one to the other; the matrix and map computations of [[grp.foundations.eg-reversal-for-matrices-and-maps]]; that the table of [[grp.foundations.eg-table-with-no-identity]] is a Latin square with no left identity and is not associative; that there are exactly $1, 1, 1, 4$ Latin squares with identity on $1, 2, 3, 4$ symbols, all associative, split by the value of $aa$ as in the text; that the 5 by 5 table is a Latin square with identity and $(aa)b \ne a(ab)$; the properties of the semigroups $x \ast y = y$ and $x \ast y = x$ used in three false statements and in Exercises 7 and 13, and the witness of Exercise 13(c); the witnesses in $S_3$ for the two false statements about products, and that in $S_3$ each of the two rules holds for a pair exactly when the pair commutes; the answers to Exercises 1, 2(b) (with $0 \cdot 1 = 0 \cdot 2$, and the finite witnesses modulo $2$ and $4$ named after it), 4 and 10 (for Exercise 10, by a search over all Latin squares with identity on six symbols that contain the given entries: exactly one is associative in part (a), none in part (b)); the Heisenberg group of Exercise 6(c) (all $27$ elements, closure, cubes, and the non-commuting pair); the witnesses of Exercise 12 in $S_3$ and the pentagon, and for part (d) the maps $x \mapsto -x$ and $x \mapsto x + 1$ of the residues modulo $k$ for $1 \le k \le 12$ (the relations $a^2 = e$ and $ab^ma = b^{-m}$ for $-5 \le m \le 5$, and that $b$ has order exactly $k$); that on two elements the semigroups that are not groups and have no zero element are exactly $x \ast y = x$ and $x \ast y = y$, and that the one-element semigroup is a group (Exercise 13); and the witness of Exercise 15.

It also asserts instances that do not earn the mark `script`: the conclusion $b^5 = e$ of [[grp.foundations.eg-relation-forces-a-fifth-power]] for every pair in $S_5$ satisfying the relations; the conclusion of Exercise 12(a) for every pair in $S_4$ and $-6 \le m, n \le 6$, and for $m = 0$ that the relation gives $b^n = e$; the infinite witness of Exercise 12(d), the maps $x \mapsto -x$ and $x \mapsto x + 1$ of the integers, on the window $-50 \le x \le 50$ (its relations and infinite order are argued in the text); Exercise 11(b) for one set of eight permutations; Exercise 14(a) for every map of a three-element set to itself; and Exercise 15 for every subset of $S_3$ with more than three elements. The semigroup of injective maps in [[grp.foundations.false-one-sided-division]] is infinite; its properties are argued in the text and not tested by the script.

**Objections from the first attack.**

1. `grp.foundations.finite-cancellative-monoid`, error. The statement said that neither finiteness nor the identity can be dropped, but with both cancellation laws the identity can be dropped (Exercise 11(a)); the cited witness $x \ast y = y$ drops the identity and right cancellation together. Fixed: the statement now says that finiteness cannot be dropped, that the identity can be dropped only if both cancellation laws are kept (Exercise 11), and that in the one-sided version it cannot be dropped; the Techniques entry for [[tech.drop-a-hypothesis]] now says "the identity dropped from the version with one-sided cancellation".
2. `x.grp.foundations.first-consequences.02`, error. "Where else" inferred from Exercise 14 that finiteness cannot repair (b), which does not follow, since in a monoid the identity is always an element with $xx = x$. Fixed: the appeal to Exercise 14 is gone; the note now gives finite witnesses, the residues modulo $2$ and modulo $4$ under multiplication, where $0 \cdot 0 = 0$; the script asserts both.
3. `grp.foundations.false-one-sided-division`, gap. "Where the argument fails" said that with only $aS = S$ the step that finds $e$ is still available; in general it needs $a \in Sa$, which $aS = S$ does not supply. Fixed: the text now says the step happens to succeed in this witness, and adds a witness where it fails, the semigroup of injective maps of $\lbrace 0, 1, 2, \dots \rbrace$ whose image leaves out infinitely many numbers, multiplied as "first $f$, then $g$", with proofs that $fS = S$ and $f \notin Sf$ for every $f$.
4. `grp.foundations.one-sided-axioms.proof-left-inverse-of-the-left-inverse`, nit. The theorem claims that every left inverse is a right inverse, but the proof began with one chosen $b$. Fixed: "let $b$ be any left inverse of $a$ (one exists by hypothesis)".
5. `grp.foundations.one-sided-axioms` (comparison of the proofs, in the unit `grp.foundations.one-sided-axioms.proof-only-idempotent-is-the-identity`), unclear. It said Proof B uses the hypothesis only once, but it also uses it twice. Fixed: the paragraph now says both proofs use the hypothesis twice and that the difference is the element of the second use, $b$ in Proof A and $ab$ in Proof B.
6. `grp.foundations.one-sided-axioms` (same paragraph), nit. "Every finite semigroup has an element equal to its own square" fails for the empty semigroup. Fixed: "every finite non-empty semigroup".
7. `grp.foundations.division-characterisation.proof-reduce-to-one-sided-axioms`, nit. "What the proof used" said the solvability of $ya = b$ was used for all $a, b$, but only $ya = a$ for the chosen $a$ and $yb = e$ for every $b$ were solved. Fixed: the paragraph now lists exactly $a \in Sa$ and $aS = S$ for the one chosen $a$, and $e \in Sb$ for every $b$.
8. `x.grp.foundations.first-consequences.08`, nit. Distractors D and G were valid once line A was proved, so "do not belong" was determinate only by reading A as the end. Fixed: the exercise was rewritten (see 9); the closing line is now given separately, unlettered, and must come last; the statement says the proof has six lines, each used once, and that a line may be used only where its reason is established; one distractor (G) now gives a reason that is wrong at any point, and the solution explains why the other (D) has no place among the six.
9. `x.grp.foundations.first-consequences.03` and `x.grp.foundations.first-consequences.08`, nit. Both answers stood verbatim earlier in the lesson. Fixed: Exercise 3 now asks for the missing step of the mirror-image lemma, for a right identity with right inverses (answer $x(xy)$); Exercise 8 now orders the mirror image of Proof A, for a right identity with right inverses, so that every product must be reversed, and its note contrasts its line B with the wrong step (1) of Exercise 7. Exercise 7's note was updated to match.
10. `x.grp.foundations.first-consequences.13`, nit. Part (b) was stated and justified in the text after Proof A of the characterisation. Fixed: that corollary sentence was removed from the proof unit, which now lists only what the proof used (see 7) and leaves the set-level conclusion to the exercise; and a new part (c) asks whether $a_0S = Sa_0 = S$ for one $a_0$ is enough (false: the residues modulo $2$ under multiplication with $a_0 = 1$, asserted by the script).
11. `x.grp.foundations.first-consequences.10`, nit. Marked `rule`, but parts (a) and (b) asked the reader to "show". Fixed: (a) now asks for the thirty-six entries and whether such a group exists, (b) asks whether such a group table exists; the statement says the table and the two verdicts are rule-marked and the reasons are in the solution, and the answer gives both verdicts.
12. `x.grp.foundations.first-consequences.12`, nit. The tag [[tech.transport-structure-along-an-isomorphism]] was a stretch, since the solution never uses that $\varphi$ is an isomorphism. Fixed: the tag is kept, since the registry's move includes carrying a statement across conjugation, but the line now says that only "conjugation by $a$ is a bijection, its own inverse, respecting powers" is used, not that it respects all products; the Techniques section says the same.
13. `x.grp.foundations.first-consequences.04`, nit. "Distinguishes [[grp.zoo.cn]] from [[grp.zoo.v4]] in general" makes sense only for $n = 4$. Fixed: "distinguishes the cyclic group of order $4$ ([[grp.zoo.cn]] with $n = 4$) from [[grp.zoo.v4]]".

**Objections from the second attack.**

1. `grp.foundations.finite-cancellative-monoid`, nit. The historical remark said that for the first groups "the identity and the inverses were not demanded", which is broader than can be supported: Cayley's abstract definition of 1854 lists the identity among the elements. Fixed: the remark now speaks only of the groups of permutations studied by Galois and his successors, defined by closure, and says that for such collections the identity and inverses did not have to be asked for, citing Exercise 11(b).
2. `grp.foundations.finite-cancellative-monoid` (the paragraph "What the two proofs used", in the unit `grp.foundations.finite-cancellative-monoid.proof-powers-repeat`), nit. "It cannot be dropped" said of the identity was not scoped, and read alone is false when both cancellation laws are kept. Fixed: it now says the identity cannot be dropped from the version with left cancellation alone, and can be dropped when both cancellation laws are kept (Exercise 11).
3. `x.grp.foundations.first-consequences.02`, nit. Part (b) said cancellation of $0$ fails "because $0$ has no inverse"; having no inverse does not by itself make cancellation fail. Fixed: the solution now gives the failing pair $0 \cdot 1 = 0 \cdot 2$ with $1 \ne 2$, and says separately that the group proof used an inverse, which $0$ lacks; the script asserts the pair.
4. `x.grp.foundations.first-consequences.12`, gap. Part (d) exhibited only the case $m = 1$, $n = -1$, and the $k$-gons give only the orders $k \ge 3$, while the answer claimed every order. Fixed: the solution now uses Exercise 5(b) to get $ab^ma = b^{-m}$ for every $m$ from $aba = b^{-1}$, and gives for every $k \ge 1$ the maps $x \mapsto -x$ and $x \mapsto x + 1$ of the residues modulo $k$ (the $k$-gon when $k \ge 3$), with $b$ of order exactly $k$, and the same maps of the integers for infinite order; the answer says "no bound, for any $m$: every finite order $k \ge 1$, and infinite order". The script asserts the finite cases for $1 \le k \le 12$ and $-5 \le m \le 5$.
5. `x.grp.foundations.first-consequences.12`, nit. Part (a), "find a power of $b$ that must equal $e$", is answered literally by $b^0$, and $n^2 - m^2$ is not always the best exponent (for $m = 0$ the relation gives $b^n = e$). Fixed: (a) now asks for an exponent $N$, given by a formula in $m$ and $n$, with $b^N = e$ always and $N \ne 0$ whenever $n^2 \ne m^2$; the solution adds that $n^2 - m^2$ is not always the best, with the case $m = 0$, and that (b) and (c) cannot be improved.
6. `x.grp.foundations.first-consequences.08`, gap. Under the stated rule (a line may be used only where its reason is established), lines B, F and E could stand in any order between C and H, so the single rule-marked answer was not forced. Fixed: the statement now says that the proof first shows $ba = e$ by one chain of equalities starting from $ba$, each line beginning with the expression on which the previous one ended, and then shows that $e$ is a left identity; the solution derives the unique order from this and notes that without it B, F and E could be permuted.
7. `x.grp.foundations.first-consequences.08`, nit. The solution called line G "the slip of Exercise 7 in mirror image", but that slip used an identity on the wrong side, and its mirror image is line D; G uses a right inverse as a left inverse. Fixed: G is now described as using a right inverse as a left inverse, the counterpart for inverses of the slip of Exercise 7, whose mirror image is line D.
8. `x.grp.foundations.first-consequences.13`, nit. "Where else" called $x \ast y = x$ and $x \ast y = y$ the smallest semigroups that are not groups and have no zero element, but the empty semigroup, allowed in this library, is smaller. Fixed: "the smallest non-empty semigroups", with a zero element defined in passing; the script asserts the claim by enumerating every operation on one and two elements.
9. `x.grp.foundations.first-consequences.13`, nit. First-round fix 10 was incomplete: the comparison after Proof B of the characterisation ("only one left translation $x \mapsto ax$ has to be onto") and the Techniques entry for [[tech.ask-what-the-proof-used]] ("one onto left translation suffices") still gave away part (b), and read literally next to part (c) they mislead, since the condition $e \in Sb$ for every $b$ is also needed. Fixed: both now say only that Proof A uses part of the hypothesis, pointing to its "What the proof used", and leave the set-level statement to Exercise 13.
10. `x.grp.foundations.first-consequences.04`, nit. First-round fix 13 was incomplete: the Techniques entry for [[tech.distinguish-by-an-invariant]] still said "telling [[grp.zoo.cn]] from [[grp.zoo.v4]]" without restricting to $n = 4$. Fixed: "telling the cyclic group of order $4$ ([[grp.zoo.cn]] with $n = 4$) from [[grp.zoo.v4]]".
