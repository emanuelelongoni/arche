---
id: dev.grp.series.length-additive.pieces-of-the-cube
title: How does one find the pieces, and what do they count?
status: draft
commission: the reading "what-pieces-count" of the inquiry "jordan-holder" in docs/proposals/levels
mathematics: dev.grp.series.length-additive.pieces-of-the-cube/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

The group $S_4$ has $24$ elements and falls into four pieces, with $2, 3, 2, 2$ elements.

The group $S_{100}$ of all permutations of $100$ things has a number of elements with $158$ digits. It falls into *two* pieces.

The turns of Rubik's cube generate a group with $43\,252\,003\,274\,489\,856\,000$ elements.

:::write guess line
Into how many pieces will the group of the cube fall? Nobody wants to go down through it step by step. What would you look at first?
:::

## One normal subgroup is enough

One step is easy to see. Every arrangement of the cube says two things: *where* the corners and edges are, and *how* they are turned at their places. Forget how they are turned. Then a turn of the cube becomes a permutation of places, and what is forgotten is [the kernel of a homomorphism](/read/dev.grp.homs.kernel.which-subgroups), a normal subgroup $N$. So the big group $G$ is divided into two parts, $N$ and $G/N$. Can one find the pieces of $G$ from the pieces of the two?

In one direction this is clear. Let there be a complete route down through $G/N$ and one through $N$. The groups of the first route [correspond to subgroups between $G$ and $N$](/read/dev.grp.homs.correspondence.subgroups-of-a-quotient), with the same quotients. So one goes down from $G$ to $N$, and then on through $N$. This is a complete route, with the pieces of both. By [the theorem on two routes](/read/dev.grp.series.jordan-holder.two-routes-down) every other complete route has the same pieces.

But suppose only that $G$ has a complete route, and we know nothing about $N$. Then we *cut the route by $N$*. Let $G = G_0 > \dots > G_n = \lbrace e \rbrace$ be the route. Take one step with the piece $S = G_i/G_{i+1}$, and let $A_i$ be the image of $N \cap G_i$ in $S$.

This image is normal in $S$, because $N$ is normal in $G$. And $S$ is simple. So $A_i$ is everything or nothing.

- *If it is everything*, the step is a step inside $N$: from $N \cap G_i$ to $N \cap G_{i+1}$ the same piece is taken off. In $G/N$ nothing happens at this step.
- *If it is nothing*, then $N \cap G_i = N \cap G_{i+1}$, and the piece is taken off in $G/N$.

So [every piece of $G$ goes either to $N$ or to $G/N$][^cut], and it goes there whole.

[^cut]: ![cut]
  A route through $S_4$ cut by the group $V$ with four elements. The pieces $2$ and $3$ belong to the quotient, the last two to $V$.

:::atom grp.series.length-additive | The pieces of two parts together
Let $G$ have a composition series, and let $N$ be a normal subgroup. Then $N$ and $G/N$ have composition series too. The factors of $G$ are those of $N$ together with those of $G/N$, each counted as often as it occurs.
:::

So the number of pieces *adds up* where the number of elements *multiplies*. It behaves like a logarithm.

:::note
*What happens in $G/N$?* An element of $G_i$ keeps $G_{i+1}$ when it renames it, so its image in $G/N$ keeps the image of $G_{i+1}$. So $G_{i+1}N/N$ is normal in $G_iN/N$, and by [the correspondence](/atom/grp.homs.correspondence) $G_{i+1}N$ is normal in $G_iN$, and the step has the quotient $G_iN/G_{i+1}N$. *In the second case* let the image of $N \cap G_i$ in the piece be trivial. Carry $g$ in $G_i$ to its class $gG_{i+1}N$ in $G_iN/G_{i+1}N$. Every class is reached, because $gn$ and $g$ lie in the same class for each $n$ in $N$. An element $x$ of $G_i$ becomes trivial exactly if it is in $G_{i+1}N$, say $x = gy$ with $g$ in $G_{i+1}$ and $y$ in $N$. Then $y = g^{-1}x$ lies in $N \cap G_i$. So its image in the piece is trivial, and $x$ lies in $G_{i+1}$. So nothing else is lost, and the quotient is the whole piece. In the first case $G_i = (N \cap G_i)G_{i+1}$, and so $G_iN = G_{i+1}N$.
:::

::drills cut-by-n

## Pieces of familiar groups

With this one sees many pieces at once.

**Commutative groups.** [A commutative group is simple exactly if it has a prime number of elements](/atom/grp.homs.simple-abelian). Take a complete route through a commutative group. All its pieces are commutative and simple, so they have a prime number of elements. Now go back up from $\lbrace e \rbrace$. Each group consists of finitely many cosets of the one below. So all are finite, and the product of the primes is the number of elements of the whole group. Conversely, every finite group has a complete route. So in a finite commutative group the number of elements tells the pieces. One need not know anything else about the group.

:::atom grp.series.abelian-composition-series | Commutative groups
A commutative group has a composition series exactly if it is finite. Then its factors are cyclic groups of prime order, one for each prime factor of the number of elements, counted as often as it occurs.
:::

**All permutations.** For $n \ge 5$ [the group $A_n$ is simple](/read/dev.grp.renaming.three-cycle.hundred-cards), and $S_n/A_n$ has two elements. So $S_n$ has two pieces, however large $n$ is.

:::atom grp.series.composition-factors-of-symmetric-groups | Permutations
$S_4$ has the factors $C_2, C_3, C_2, C_2$, and $A_4$ the last three of them. For $n \ge 5$ the factors of $S_n$ are $C_2$ and $A_n$.
:::

So the number of pieces does not say how large a group is. [The cyclic group with $1024$ elements has ten pieces, and $S_{100}$ has two][^scale]. A simple group can be enormous.

[^scale]: ![scale]
  To the right the number of digits of the number of elements, upwards the number of pieces.

::live grp-pieces/how-many

::drills familiar

## The cube

Rubik's cube has $8$ corners and $12$ edges that can move. A corner can stand at its place in three ways, an edge in two. We describe an arrangement by a permutation $\sigma$ of the corners, a permutation $\tau$ of the edges, eight numbers $x_i$ modulo $3$ and twelve numbers $y_i$ modulo $2$.

Not everything can be reached. A quarter turn of a face moves four corners in a circle and four edges in a circle. Each of these is [an odd permutation](/read/dev.grp.permutations.sign.twenty-five-exchanges). So $\sigma$ and $\tau$ always change their signs together, and *they always have the same sign*. For the numbers $x_i$ and $y_i$ one has to fix, at every place, what counts as "not turned". This can be done so that the following holds. A quarter turn of the top or the bottom turns no corner. A quarter turn of a side turns two corners by $+1$ and two by $-1$. And a quarter turn adds $1$ to the numbers of either no edge or four edges. So at each quarter turn one first moves the numbers to the new places of their corners and edges, which changes neither sum. Then one adds what has just been said, and this does not change the sums modulo $3$ and modulo $2$ either. So $\sum x_i = 0$ and $\sum y_i = 0$ always remain true. We take this choice from the literature. That there are no other conditions, and that everything else can be reached, is a known theorem, and we take it from there too.

:::atom grp.pieces.cube | The group of the cube
Take all $(x, y, \sigma, \tau)$ with $x \in (\mathbb Z/3)^8$, $y \in (\mathbb Z/2)^{12}$, $\sigma \in S_8$, $\tau \in S_{12}$ such that $\sum x_i = 0$, $\sum y_i = 0$, and $\sigma$ and $\tau$ have the same sign. With the product that belongs to moving and turning they form a group with $43\,252\,003\,274\,489\,856\,000$ elements. Its composition factors are $A_8$ and $A_{12}$, each once, $C_2$ twelve times and $C_3$ seven times.

It is known, and not proved here, that the group generated by the turns of the faces is isomorphic to this one.
:::

Let us find the pieces. Forget $x$ and $y$.

*What is forgotten* consists of the $(x, y)$ with the two sums $0$. This group is commutative. The first seven of the numbers $x_i$ are free, and the last one is determined, and of the $y_i$ eleven are free. So it has $3^7 \cdot 2^{11}$ elements. By the statement on commutative groups we know its pieces without looking: seven times $C_3$ and eleven times $C_2$.

*What remains* are the pairs $(\sigma, \tau)$ with the same sign.

:::pause
Find the pieces of this group. Which normal subgroup would you take?
+++
The pairs in which both are even, $A_8 \times A_{12}$. The quotient has two elements. And $A_8 \times A_{12}$ has the normal subgroup $A_8$ with the quotient $A_{12}$. So the pieces are $C_2$, $A_8$ and $A_{12}$.
:::

Together these are $7 + 11 + 1 + 2 = 21$ pieces. Nineteen of them are tiny. The other two, $A_8$ and $A_{12}$, are the only ones that are not commutative. Both come from the places, and none from the turning.

:::recall guess
Twenty-one. And the first look was at what one forgets.
:::

## A theorem on numbers

What does the theorem on routes say about the simplest groups of all, the cyclic ones?

Let $n = q_1q_2\cdots q_l$ with prime numbers $q_j$. [For every divisor $d$ of $n$ the cyclic group with $n$ elements has exactly one subgroup with $d$ elements](/read/dev.grp.foundations.subgroups-of-cyclic.every-divisor), and if $c$ divides $d$, the one with $c$ elements lies in the one with $d$. So we can go down through the subgroups with
$$n, \quad \frac{n}{q_1}, \quad \frac{n}{q_1q_2}, \quad \dots, \quad 1$$
elements. The pieces have $q_1, q_2, \dots, q_l$ elements. These are primes, so the route is complete.

*Every way to write $n$ as a product of primes is a complete route.* And two complete routes have the same pieces.

:::atom grp.series.arithmetic-from-jordan-holder | Prime factors are unique
If $n = p_1\cdots p_k = q_1\cdots q_l$ with prime numbers $p_i$ and $q_j$, then $k = l$, and the $q_j$ are the $p_i$ in some order.
:::

Is this a circle? Have we used somewhere that the factorisation is unique? The theorem on routes speaks only of subgroups. For the subgroups of a cyclic group one needs division with remainder, and nothing about primes. So it is a real proof. It is not the shortest one, but it shows what the theorem on routes is: *the unique factorisation, for groups*.

:::pause
Where exactly does the comparison with numbers stop?
+++
A number is known if its prime factors are known. The cyclic group with four elements and the group of the rectangle have the same pieces, $C_2$ and $C_2$, and are different groups.
:::

::drills numbers

## Smaller groups with more pieces

If a group has a complete route, every normal subgroup has at most as many pieces as the whole group, because the numbers add up. And for other subgroups?

:::atom grp.series.false-composition-length-monotone | A smaller group, so fewer pieces?
"If $H$ is a subgroup of a finite group $G$, then $H$ has at most as many composition factors as $G$."

No. $A_5$ is simple and has one factor. It contains $A_4$, which has three.
:::

Where does the proof break? If $N$ is any subgroup, the image of $N \cap G_i$ in the piece need not be normal. Then "everything or nothing" is lost. In $A_5 > \lbrace e \rbrace$ the image of $A_4$ is something in between.

:::write whole-proof proof | Cut a route, from memory
Let $G = G_0 > \dots > G_n = \lbrace e \rbrace$ be a composition series and $N$ a normal subgroup of $G$. Show that the groups $N \cap G_i$, after striking out repetitions, form a composition series of $N$, and that every factor of it is a factor of $G$.
+++ hint
What is the kernel of the map $N \cap G_i \to G_i/G_{i+1}$?
+++ hint
Why is its image normal?
+++
$N \cap G_{i+1}$ is normal in $N \cap G_i$, because $G_{i+1}$ is normal in $G_i$. The map $N \cap G_i \to G_i/G_{i+1}$ has the kernel $N \cap G_{i+1}$. So $(N \cap G_i)/(N \cap G_{i+1})$ is isomorphic to the image $A_i$.

Let $\bar x$ be in $A_i$, coming from $x \in N \cap G_i$, and let $g \in G_i$. Then $gxg^{-1}$ lies in $N$, because $N$ is normal in $G$, and it lies in $G_i$. So the conjugate of $\bar x$ by the image of $g$ lies in $A_i$, and $A_i$ is normal in $G_i/G_{i+1}$. This group is simple. So $A_i$ is trivial, and then $N \cap G_i = N \cap G_{i+1}$, or it is the whole factor.

The chain begins with $N \cap G_0 = N$ and ends with $\lbrace e \rbrace$. After striking out repetitions all factors are simple, and each is a factor $G_i/G_{i+1}$ of $G$, for different $i$.
:::

## What to take with you

- To find the pieces of a group that has a complete route, find a homomorphism from it. The pieces of the kernel and of the image are all.
- In a simple group a normal subgroup is everything or nothing. So a normal subgroup $N$ divides the *pieces* of $G$ between itself and $G/N$, and cuts none of them.
- For a finite commutative group the number of elements says what the pieces are. For other groups it need not: $S_5$ and $D_{60}$ both have $120$ elements, and two and five pieces.
- The number of pieces measures how far a group can be taken apart. It does not measure its size.

## Problems

:::write towers proof | Pieces of an equation
Let $K$ be a field with $\mathbb Q \subset K$ such that $K$ is the splitting field of a polynomial with rational coefficients, and let $G$ be the group of its symmetries. [Subgroups of $G$ correspond to fields between $\mathbb Q$ and $K$](/atom/fld.galois.correspondence), larger subgroups to smaller fields, and $H$ is normal in $G$ exactly if the field of $H$ is itself a splitting field over $\mathbb Q$.

(a) Suppose that $G$ is isomorphic to $S_5$. Let $L$ be a field between $\mathbb Q$ and $K$ that is a splitting field over $\mathbb Q$. What are the possible degrees of $L$ over $\mathbb Q$?

(b) Suppose that $K$ can be reached from $\mathbb Q$ through a tower $\mathbb Q = K_0 \subset K_1 \subset \dots \subset K_r = K$ in which each $K_{i+1}$ is a splitting field over $K_i$ and has a prime degree over it. Show that all composition factors of $G$ have prime order. Can $G$ then be isomorphic to $S_5$?
+++ hint
For (b): the group of the symmetries of $K$ that leave $K_i$ alone, for $i = 0, 1, \dots, r$, is a route.
+++
(a) $L$ belongs to a normal subgroup $N$ of $S_5$, and the degree of $L$ over $\mathbb Q$ is the index of $N$. [The normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$](/read/dev.grp.permutations.normal-subgroups-of-sn.two-notes). So the degree is $120$, $2$ or $1$.

(b) Let $G_i$ be the group of all symmetries of $K$ that leave every element of $K_i$ alone. Then $G_0 = G$ and $G_r = \lbrace e \rbrace$. The correspondence can be used over the field $K_i$ too, since $K$ is a splitting field over $K_i$. It says that the index of $G_{i+1}$ in $G_i$ is the degree of $K_{i+1}$ over $K_i$. And [$G_{i+1}$ is normal in $G_i$](/atom/fld.galois.normal-subgroups), because $K_{i+1}$ is a splitting field over $K_i$. The correspondence needs polynomials without multiple roots, and one can always take such ones here. For all these fields contain $\mathbb Q$, and [over a field of characteristic $0$ an irreducible polynomial has no multiple roots](/atom/ring.multiple.characteristic-zero). So take each irreducible factor of the given polynomial, with first coefficient $1$, only once. This gives a polynomial without multiple roots and with the same splitting field, and [this is what the correspondence asks for](/atom/fld.galois.equivalent). So all factors $G_i/G_{i+1}$ have prime order. A group of prime order is simple, so this is a composition series, and by the theorem on routes these are all factors of $G$.

The factors of $S_5$ are $C_2$ and $A_5$, and $A_5$ has $60$ elements. So $G$ is not isomorphic to $S_5$. This is the heart of the proof that there is no formula with roots for the general equation of degree five.
:::

:::write matrices proof | Matrices over three elements
Let $G$ be the group of the invertible matrices with two rows over the field with three elements. Find its composition factors.
+++ hint
How many elements has $G$? What does $G$ do with the lines through $0$?
+++ hint
There are four lines through $0$. Which matrices leave all of them alone?
+++
The first row can be any of the $8$ vectors other than $0$, the second any vector that is no multiple of the first. So $G$ has $8 \cdot 6 = 48$ elements.

$G$ permutes the four lines through $0$, those of $(1,0)$, $(0,1)$, $(1,1)$ and $(1,2)$. A matrix that leaves the first two alone is diagonal, and if it also leaves the line of $(1,1)$ alone, the two entries are equal. So the kernel is $\lbrace E, -E \rbrace$, with two elements, and the image has $24$ elements. [It is therefore all of $S_4$](/read/dev.grp.linear.lines.fourth-line).

So the factors of $G$ are $C_2$ and those of $S_4$. Together these are $C_2$ four times and $C_3$ once, five pieces.
:::
