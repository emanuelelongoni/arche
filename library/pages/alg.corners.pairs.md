---
id: alg.corners.pairs
status: draft
reading:
  - id: dev.alg.corners.vote.middle-one
    says: Where the vote comes from, and what it does for intervals and for congruences.
  - id: dev.alg.corners.laws.square-and-quaternions
    says: What a majority term says about finite algebras with the same laws.
says: |-
  For a class of algebras that is described by laws the following are equivalent. (a) There is a term $m$ with $m(x, x, y) = m(x, y, x) = m(y, x, x) = x$ in all members. (b) In each finite product of at least two members every part $R$ is known from two places at a time: an element $a$ of the product belongs to $R$ as soon as for any two places some element of $R$ agrees with $a$ in both.
needs: '[Terms and laws](/atom/alg.universal.variety), products of algebras, and [the free algebra of a class](/atom/alg.universal.free) on two letters. A term as in (a) is called a *majority term*. A *part* is a subalgebra.'
techniques:
  - name: Three candidates with one fault each
    says: 'Leave out one place, solve the smaller problem, and do this three times, each time with another place. A vote removes the faults.'
  - name: Ask the free algebra
    says: 'To get a term, let the most general elements generate a part, and ask whether it contains what the term should give.'
  - name: A row that the shadows allow
    says: 'To show that there is no majority term, find a part of a product and an element outside that agrees with it at any two places.'
neighbours:
  weaker:
    items:
      - atom: alg.corners.eg-two-values
        name: Rows of zeros and ones
        says: 'A set of rows is closed under the majority exactly if it is given by conditions on two places at a time.'
  stronger:
    items:
      - atom: alg.corners.common-point
        name: The middle one belongs to all
        says: 'The same vote for sets, without any algebra. Finitely many intervals that meet in pairs have a common point.'
  confused:
    items:
      - atom: alg.corners.rectangles
        name: Three corners force the fourth
        says: 'There one asks for $p(x, y, y) = x$ and $p(x, x, y) = y$. Of two equal neighbours and a third entry the third one wins. Groups have such a term and no majority term, and lattices have it the other way round.'
      - atom: geo.convex.helly
        name: Helly's theorem
        says: 'Convex sets in the plane need three at a time. There no vote exists.'
  next:
    items:
      - atom: alg.corners.distributive-congruences
        name: Distributive congruences
        says: 'With a majority term the congruences on every member form a distributive lattice.'
      - atom: alg.corners.small-pieces
        name: Laws and small pieces
        says: 'So the laws of a finite algebra with a majority term know its small irreducible pieces.'
---

## Two sets of rows

Rows with three places and entries $0$ and $1$. On the left are the rows with $x \le y \le z$, on the right those with an even sum.

| $x \le y \le z$ | $x + y + z$ even |
| --- | --- |
| $000$ | $000$ |
| $001$ | $011$ |
| $011$ | $101$ |
| $111$ | $110$ |

Look only at two places at a time. On the left one sees that $x \le y$ and $y \le z$, and this is everything. On the right one sees all four pairs at any two places, and so nothing.

:::pause
Let three rows vote, place by place. What happens on the left and on the right?
+++
On the left the vote of three rows is again in the set. The four rows form a chain, and the vote is the one in the middle.

On the right $011$, $101$ and $110$ give $111$, and this has an odd sum.
:::

::live alg-corners/cube

::drills rows

## The move it allows

With a majority term one may write: *it is enough to check any two places.*

- *To prove* that an element lies in a part of a product of $n$ algebras, find for each two places a member of the part that is right there. There are $\frac{n(n-1)}2$ easy questions instead of one hard one.
- *To describe* a part, name its shadows on two places each. There is no further information.
- *To refute* a majority term, one single part that its shadows do not determine is enough.

What it does not say: the shadows cannot be chosen freely. If one chooses for each two places a set of pairs, there may be no row at all that fits.

::drills use

## The proof

**From the vote to the pairs.** We use induction on the number $n$ of places. For $n = 2$ the assumption says that $a$ is in $R$. Let $n \ge 3$, and let $k$ be $1$, $2$ or $3$. Leave out the $k$-th place. The shortened elements of $R$ form a part of a product of $n - 1$ members, and at any two places one of them agrees with the shortened $a$. So by induction the shortened $a$ is one of them. This gives an element $r^k$ of $R$ that agrees with $a$ except perhaps at the place $k$.

Now $m(r^1, r^2, r^3)$ is in $R$. At each place at most one of the three is wrong. So the vote is $a$.

:::note
![cube]
*The rows with an even sum* are four corners of a cube. Each face of the cube sees all four pairs.
:::

**From the pairs to the vote.** Let $F$ be the free algebra of the class on the letters $x$ and $y$. It is a member. Let $R$ be the part of $F \times F \times F$ that is generated by

$$(x, x, y), \quad (x, y, x), \quad (y, x, x) .$$

At any two places one of the three has $x$ twice. So by (b) the element $(x, x, x)$ is in $R$. Hence some term $m$ gives $(x, x, x)$ from the three generators. Place by place this says $m(x, x, y) = x$, $m(x, y, x) = x$ and $m(y, x, x) = x$ in $F$. An equation between terms in the letters of $F$ is a law of the class. $\blacksquare$

## Who has one, and who has not

- *Lattices.* $m(x, y, z) = (x \wedge y) \vee (y \wedge z) \vee (z \wedge x)$. In $m(x, x, y)$ the first bracket is $x$, and the two others lie below it.
- *Algebras of subsets* with union, intersection and complement, by the same term.
- *Groups, rings and modules* in general have none. For a commutative group the triples with sum $0$ look at any two places like all triples.
- *Rings in which $x^2 = x$ always holds* have one: $xy + yz + zx$.

:::pause
Check the last one. What are $x + x$ and $xy - yx$ in such a ring?
+++
From $(x + x)^2 = x + x$ follows $4x = 2x$, so $x + x = 0$. From $(x + y)^2 = x + y$ follows $xy + yx = 0$, so $xy = yx$. Now $m(x, x, y) = x^2 + xy + yx = x$. As the product is commutative, $m$ does not change if one permutes the letters. So the two other rules hold as well.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.alg.corners.meetings

:::write finitely-many-relations proof | Only finitely many relations
Let $A$ be a finite algebra with a majority term. Show that an operation $f$ with $n$ places on the set $A$ is given by a term as soon as it respects every part $S$ of $A \times A$. This means: if $(a_1, b_1), \dots, (a_n, b_n)$ are in $S$, so is $\bigl( f(a_1, \dots, a_n), f(b_1, \dots, b_n) \bigr)$. You may suppose that $A$ has at least two elements and that $n \ge 1$.
+++ hint
Write an operation with $n$ places as a row whose places are all choices of values.
+++
Let $I$ be the finite set of all rows $(a_1, \dots, a_n)$ with entries in $A$. It has at least two members. An operation $f$ with $n$ places is a row with places in $I$, that is, an element of $A^I$. The operations that are given by terms form a part $R$ of $A^I$: it is generated by the $n$ operations $x_i$ that pick the $i$-th entry.

Let $f$ respect every part of $A \times A$. By the theorem, for the class of all algebras with the laws of $A$, it is enough to find for any two places $u = (a_1, \dots, a_n)$ and $v = (b_1, \dots, b_n)$ in $I$ a term that agrees with $f$ at $u$ and at $v$. Let $S$ be the part of $A \times A$ that is generated by $(a_1, b_1), \dots, (a_n, b_n)$. As $f$ respects $S$, the pair $\bigl( f(u), f(v) \bigr)$ is in $S$. So it is the value of a term $t$ at the generators, and this says $t(u) = f(u)$ and $t(v) = f(v)$.

So $f$ belongs to $R$, and it is given by a term. *A finite algebra has only finitely many parts of $A \times A$. So finitely many relations decide what can be composed.*
:::
