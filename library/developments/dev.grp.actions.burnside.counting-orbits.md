---
id: dev.grp.actions.burnside.counting-orbits
title: How do you count orbits when the stabilisers differ?
status: draft
checks: dev.grp.actions.burnside.counting-orbits/checks/
proof_structure: dev.grp.actions.burnside.counting-orbits/proof-structure.yaml
purpose: >-
  For a reader who can count the points of one orbit and has seen a group cut into double cosets
  of unequal sizes: how to count the orbits themselves when no single division will do, why the
  count is an average, where the uniform fibres went, and how many double cosets there are.
assumes:
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.double-coset, capability: read}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.order.uniform-fibres, capability: state}
  - {atom: grp.actions.fixed-points, capability: read}
  - {atom: grp.actions.conjugation-action, capability: read}
---

You know how to count the points of one orbit. If a finite group $G$ acts on a set $X$ and $x$ is a point of $X$, then

$$|G| = |G \cdot x| \cdot |G_x| ,$$

so the orbit of $x$ has $|G| / |G_x|$ points. This development is about the question that comes next and is not answered by that formula: how many orbits are there?

The question has become pressing. The study of double cosets (`dev.grp.cosets.double-cosets.count`) cut a finite group $G$ into the sets $HgK$, and recognised each as the union of the cosets in one orbit of $H$ acting on the cosets of $K$. It found that they need not be all of one size: the double coset $HgK$ has $|H| \cdot |K| / |H \cap gKg^{-1}|$ elements, and the subgroup in the denominator can change with $g$, and its order with it. So $|G|$ is a sum of terms that may be unequal, and in general the number of terms cannot be found by dividing. How many double cosets there are was left open. We shall answer it here, by a method that has nothing in particular to do with cosets.

One small example will be with us throughout. Let

$$G = \lbrace e,\ (1\,2),\ (3\,4),\ (1\,2)(3\,4) \rbrace ,$$

a group of order $4$, act on the set $X$ with elements $1, 2, 3, 4, 5$ by permuting them.

::check check-01

The count that first comes to mind is a division.

::atom grp.actions.false-orbits-number-size-over-order

::atom grp.actions.false-orbits-number-size-over-order.witness

In our example the quotient is $5/4$. It would be a mistake, though, to think that the only trouble is a quotient that fails to be a whole number. Let the same group act on the four points $1, 2, 3, 4$ alone: then $|X| / |G| = 1$, and there are two orbits.

The two examples fail in different ways, and it is worth keeping them apart. An orbit has $|G| / |G_x|$ points. To divide $|X|$ by $|G|$ is to suppose that every orbit has $|G|$ points, which requires every stabiliser to be trivial. On the four points every stabiliser has order $2$, so that supposition is false; but the stabilisers are all of one order, both orbits have $4/2 = 2$ points, and a division does count them: $|X| / 2 = 2$. Division by a common orbit size is available whenever the stabilisers have one order, and division by $|G|$ is the case in which that order is $1$. On the five points even this fails. The stabilisers have order $2$ at four of the points and order $4$ at the fifth, the orbits have $2$, $2$ and $1$ points, and there is no number to divide by. So there are three situations: free actions, actions whose orbits are of one size, and all the others. What we want is a count that does not care which of the three we are in.

## 1. A grid of marks

The condition $g \cdot x = x$ involves an element and a point, and it can be read from either side. You have met the definition that follows; read it again for its last paragraph.

::atom grp.actions.fixed-points

Draw a grid with a row for each element of $G$ and a column for each point of $X$, and put a mark in the row of $g$ and the column of $x$ whenever $g \cdot x = x$. The marks in the row of $g$ stand over the points of $\mathrm{Fix}(g)$. The marks in the column of $x$ stand beside the elements of $G_x$.

::check check-02

The rows give $5 + 3 + 3 + 1 = 12$ marks and the columns give $2 + 2 + 2 + 2 + 4 = 12$. They must agree, since the same marks were counted twice. Stated in general:

::atom grp.actions.fixing-pairs-count

::atom grp.actions.fixing-pairs-count.proof-sort-the-pairs

Parts 1 and 2 are bookkeeping. They use nothing about groups, and would hold for any relation between two finite sets: the marks of a grid can be added by rows or by columns. The action enters only in part 3, through the one formula we began with.

Notice how the situation differs from those in which a quotient appeared. There a set was counted along a map all of whose fibres had one size, and the count was a product. The set $F$ of marks has two evident maps out of it, to $G$ by $(g, x) \mapsto g$ and to $X$ by $(g, x) \mapsto x$. The fibres of the first are the rows, of sizes $5, 3, 3, 1$ in the example. The fibres of the second are the columns, of sizes $2, 2, 2, 2, 4$. Neither map has uniform fibres, and accordingly we have two sums and no product.

## 2. What one orbit contributes

Look at the columns of the example once more, this time gathered by orbit. The columns of $1$ and $2$ hold $2 + 2$ marks. Those of $3$ and $4$ hold $2 + 2$. The column of $5$ holds $4$. Each orbit accounts for exactly four marks, and four is the order of the group.

::check check-03

So a large orbit has small stabilisers, in exact compensation: an orbit of $m$ points has $m$ columns of $|G| / m$ marks each. Every orbit, whatever its size, contributes $|G|$ marks, and the whole grid holds $|G|$ marks for each orbit. The number of orbits has appeared, and counting the same marks by rows turns it into something that can be computed.

::atom grp.actions.orbit-counting

::atom grp.actions.orbit-counting.proof-count-pairs-two-ways

Three remarks before we use it.

First, the false count is a special case. If no element other than $e$ fixes any point, the only non-zero term of the sum is $|\mathrm{Fix}(e)| = |X|$, and the theorem says that there are $|X| / |G|$ orbits. The division was the theorem with every term but the first left out, and it is right exactly when those terms vanish.

Secondly, the theorem asserts something that is not evident from its right-hand side: that the sum of the numbers $|\mathrm{Fix}(g)|$ is divisible by $|G|$. In the example $12$ is divisible by $4$. Had it not been, we should have known that a row had been miscounted.

Thirdly, consider what is given and what is obtained. To apply the theorem we need not know a single orbit or a single stabiliser. We need to know, for each element of the group, how many points it fixes, and that is a question about one permutation at a time. Knowledge about the elements is traded for knowledge about the orbits.

::atom tech.count-orbits-by-averaging

Here is the use for which the theorem is best known. Colour each of the four corners of a square black or white. There are $2^4 = 16$ colourings. The four rotations of the square, through $0°$, $90°$, $180°$ and $270°$, form a group of order $4$ which acts on the colourings, and two colourings are in one orbit when one of them can be turned into the other. The orbits are the colourings that remain different when the square is free to turn. A rotation fixes a colouring when the colouring looks the same after the turn.

::check check-04

Sixteen is divisible by four, and the answer is not $16/4$.

## 3. Where the uniformity went

Before we look at the proof from further off, put it together once yourself.

::check check-05

We said that neither of the two maps out of $F$ has uniform fibres. There is a third map. Send the mark $(g, x)$ to the orbit of $x$:

$$F \longrightarrow \lbrace \text{orbits} \rbrace, \qquad (g, x) \longmapsto G \cdot x .$$

::check check-06

The fibre of the third map over an orbit $O$ consists of the marks in the columns of $O$, and section 2 found that there are $|G|$ of them, whatever the orbit. So the count of orbits is a count by uniform fibres after all, and the principle is the one that has served throughout.

::atom grp.order.uniform-fibres

The equation $|F| = N \cdot |G|$ is part 2 of the proposition, with $m = |G|$: a set, a map onto the set of orbits, and fibres all of one size. The map was simply not one of the two that the definition of $F$ offers. And the first projection, whose fibres are as irregular as one pleases, serves only to compute $|F|$.

It is worth asking how far the resemblance to the earlier quotients goes. There the fibres were not only equal in size: one subgroup, such as $H \cap K$ for the expressions of an element of $HK$, moved each fibre about freely and transitively, and it did so by a formula that the situation itself supplied. Here the situation supplies less.

The fibre over $O$ is the disjoint union of the stabilisers $G_y$ of the points $y$ of $O$, each tagged by its point. Fix a point $x$ of $O$. The group $G$ is also a disjoint union over the points of $O$: of the sets $\lbrace a \in G : a \cdot x = y \rbrace$, one for each $y \in O$, which are the fibres of the orbit map $a \mapsto a \cdot x$ and are the left cosets of $G_x$. If $t \cdot x = y$, then $g \mapsto gt$ carries $G_y$ bijectively onto $\lbrace a : a \cdot x = y \rbrace$. For if $g$ fixes $y$ then $gt \cdot x = g \cdot y = y$; and if $a \cdot x = y$ then $at^{-1}$ fixes $y$. So a choice of one such $t_y$ for every $y \in O$ gives a bijection

$$b : \lbrace \text{marks over } O \rbrace \longrightarrow G, \qquad (g, y) \longmapsto g\,t_y .$$

That is a family of bijections of the kind part 1 of the proposition speaks of. Through it, left multiplication in $G$ becomes an action of $G$ on the fibre, $a \cdot p = b^{-1}(a \, b(p))$, which is free and transitive because left multiplication is. So a single group, $G$ itself, can be made to act freely and transitively on every fibre. But this action was made by choosing: it depends on $x$ and on every $t_y$, and another choice gives another action.

What the given action supplies without any choosing is different. $G$ acts on the marks by

$$a \cdot (g, y) = (aga^{-1},\ a \cdot y) ,$$

since $aga^{-1}$ fixes $a \cdot y$ when $g$ fixes $y$. This action carries each fibre to itself. It is free and transitive on the fibres when the original action is free, for then the marks over $O$ are the pairs $(e, y)$ and $a \cdot (e, y) = (e, a \cdot y)$. In general it is not transitive: it never carries a mark $(e, y)$ to a mark whose first entry is not $e$. In our example, where $G$ is abelian, it sends $(g, y)$ to $(g, a \cdot y)$, and over the orbit $\lbrace 1, 2 \rbrace$ the four marks fall into two orbits of two.

So the fibres over the orbits are equal in size, and each can be identified with $G$; but the identification is chosen, and the action that comes with the data does not make it. The equality of sizes is orbit and stabiliser in balance at each point separately.

The theorem has a second proof, which begins from the third map and does not find it at the end.

::atom grp.actions.orbit-counting.proof-reduce-to-one-orbit

In a transitive action the columns of the grid *are* uniform: every stabiliser has order $|G| / |X|$, and the count of marks is the product $|X| \cdot |G| / |X|$. That is the orbit–stabiliser formula and nothing more. The second proof shows that the general theorem is this formula used once in each orbit and the results added. Read for a transitive action, the theorem says that the average number of points fixed by an element is exactly $1$.

## 4. The number of double cosets

We return to the question that sent us here. Let $H$ and $K$ be subgroups of $G$, and let $H$ act on the set $G/K$ of left cosets of $K$ by left multiplication. What the study of double cosets established is this.

::atom grp.actions.orbits-on-cosets-are-double-cosets

The orbit of $gK$ has $[H : H \cap gKg^{-1}]$ points, a number that can vary with $g$. It need not: when $K$ is normal in $G$ the subgroup $H \cap gKg^{-1}$ is $H \cap K$ for every $g$, and different subgroups may in any case have one order. But nothing ensures a common orbit size, and without one there is nothing by which to divide $[G : K]$. We no longer need the orbits to be of one size. We need to know how many cosets each element of $H$ fixes.

::check check-07

With that, the theorem of section 2 applies as it stands.

::atom grp.actions.double-cosets-by-orbit-counting

::atom grp.actions.double-cosets-by-orbit-counting.proof-count-orbits-on-cosets

::check check-08

In the first row there is a single double coset, which is to say $HK = G$. That agrees with the product formula: $|HK| = 3 \cdot 2 / 1 = 6$.

Part 2 of the theorem deserves a second look, because $H$ and $K$ enter it more evenly than the derivation suggests. To give a pair $(h, g)$ with $g^{-1}hg \in K$ is to give a triple $(h, g, k)$ with $h \in H$, $k \in K$ and $hg = gk$; the element $k$ is $g^{-1}hg$. Now double cosets are orbits in a second way: the group $H \times K$ acts on $G$ by $(h, k) \cdot g = hgk^{-1}$, and the orbit of $g$ is $HgK$. This is an action, and the inverse is what makes it one:

$$(h_1, k_1) \cdot \bigl( (h_2, k_2) \cdot g \bigr) = h_1 (h_2 g k_2^{-1}) k_1^{-1} = (h_1 h_2)\, g\, (k_1 k_2)^{-1} = (h_1 h_2,\ k_1 k_2) \cdot g ,$$

and $(e, e) \cdot g = g$. The orbit of $g$ is the set of all $hgk^{-1}$, which is $HgK$ because $k^{-1}$ runs over $K$ as $k$ does. For this action $(h, k)$ fixes $g$ exactly when $hgk^{-1} = g$, that is, when $hg = gk$. So the triples are the marks of the grid for $H \times K$ acting on $G$, and part 2 is the theorem of section 2 for that action, where the group has order $|H| \cdot |K|$. The two ways of seeing a double coset as an orbit lead to one count.

::problem x.grp.actions.orbit-counting.09

Part (a) of this problem is the example that closes the theorem, with the sizes added. Part (b) is the real exercise.

## 5. The way out

Two formulas now stand beside each other, and both are sums. The other is one you may have met as the plain statement that a set is the union of its orbits.

::atom grp.actions.orbit-equation

The orbit equation has one term for each orbit, and to write it down one must already know the orbits, or at least a representative of each. Orbit counting has one term for each element of the group, and asks nothing about the orbits. The first is of little use for counting orbits. Its strength lies elsewhere: every term divides $|G|$. When $|G|$ is a power of a prime $p$, each index in the second sum is therefore a power of $p$ and is at least $2$, so it is divisible by $p$, and the equation becomes the congruence $|X^G| \equiv |X| \pmod p$. If $p$ does not divide $|X|$, there must then be a fixed point. The condition is needed: a group of order $p$ acting on itself by left multiplication has none. That is another subject, and it begins where this one stops.

The action that leads there is the action of a group on itself by conjugation, $g \cdot x = gxg^{-1}$. Its orbits are the conjugacy classes, and $g$ fixes $x$ exactly when $gx = xg$. Try the theorem on it.

::check check-09

::atom grp.actions.commuting-pairs

The grid for this action is square, with a row and a column for each element of $G$, and it is symmetric: the mark at $(g, x)$ says that $g$ and $x$ commute, which is the same as the mark at $(x, g)$. Rows and columns are then the same sets, the centralisers, and the two sums of section 1 are one sum. What the orbit equation says about the same action is the class equation.

## Work

The problems are in increasing order of demand. The first is practice with the average. The second asks you to find the error in an argument for the false count. In the third the theorem is run backwards, from the number of orbits to the fixed points. The fourth tests what the theorem does and does not imply. The last asks for an example and for a proof that none is smaller.

::problem x.grp.actions.orbit-counting.01

::problem x.grp.actions.orbit-counting.05

::problem x.grp.actions.orbit-counting.02

::problem x.grp.actions.orbit-counting.06

::problem x.grp.actions.orbit-counting.14
