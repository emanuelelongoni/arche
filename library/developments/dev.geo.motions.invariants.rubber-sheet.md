---
id: dev.geo.motions.invariants.rubber-sheet
title: What does a group leave alone?
status: draft
commission: the bridge "what-does-a-group-leave-alone" of the inquiry "plane-motions" in docs/proposals/levels, a join between plane geometry, projective geometry, languages and gates
checks: dev.geo.motions.invariants.rubber-sheet/checks/
mathematics: dev.geo.motions.invariants.rubber-sheet/mathematics.yaml
assumes: []
---

Draw a triangle on a thin sheet of rubber and stretch the sheet, by the same factor everywhere in one direction. [What can one still find][^sheet] on the stretched sheet, if nobody tells how it was stretched?

[^sheet]: ![sheet]
  The same triangle before and after. The dot is the middle of a side, before and after.

The middle of a side is still the middle. Parallel lines are still parallel. But the right angle in the picture is gone, though some other right angles may survive, and the longest side may now be another one.

That was easy to see. The harder question is this. We say that lengths are lost. But could a clever person not define *some* number for two points of the sheet, perhaps by a long construction with parallels and middles, that is the same before and after, and that is not simply the same for all pairs? How could one ever be certain that there is no such number?

:::write guess line
How could one prove that something can *not* be measured on the sheet? Guess in one line.
:::

## When nothing can be measured

The sheet may be stretched in any direction and by any positive factor. It may also be turned, shifted, or laid down with the other side up. These maps and everything that one can make of them, forwards and backwards, form a group. [It consists of all][^all] invertible [affine maps][^affine] of the plane. A *kept quantity* for pairs of points gives a value to every two different points $P$ and $Q$, and it gives the same value to $g(P)$ and $g(Q)$, for each $g$ in the group. The value may be a number, or a colour, or "yes".

[^affine]: Maps $x \mapsto Ax + b$ with an invertible matrix $A$. They send averages to averages and lines to lines. We met them when we asked [how much of a map one must know](/read/dev.geo.affine.determined.three-points).

[^all]: Let $A$ be an invertible matrix. Take perpendicular directions $u$ and $v$ of length $1$ and turn both by a quarter turn. Then $\langle Au, Av\rangle$ changes its sign, so it is $0$ somewhere on the way. For such $u$ and $v$ stretch by $|Au|$ along $u$ and by $|Av|$ along $v$. Then turn the plane, or turn it over, so that $u$ and $v$ come to the directions of $Au$ and $Av$. This is $x \mapsto Ax$, and a shift does the rest.

:::atom geo.affine.determined | Three points decide
Let $P, Q, R$ be three points of the plane that are not on one line, and let $P', Q', R'$ be three such points, too. Then there is exactly one invertible affine map with $P \mapsto P'$, $Q \mapsto Q'$ and $R \mapsto R'$.
:::

:::aloud
$P'$ | P prime
$P \mapsto P'$ | P goes to P prime
$x \mapsto Ax + b$ | x goes to A x plus b
:::

:::write no-length proof | The clever person
Show that every kept quantity for pairs of different points is constant: it has the same value for all pairs.
+++ hint
Take two pairs. What would connect their values?
+++
Let $P \ne Q$ and $P' \ne Q'$. Choose a point $R$ that is not on the line through $P$ and $Q$, and $R'$ likewise. By the theorem there is a map $g$ in the group with $g(P) = P'$ and $g(Q) = Q'$. A kept quantity has the same value for $P, Q$ as for $g(P), g(Q)$, that is, for $P', Q'$.
:::

So if a construction, however long, gives a number for two different points of the sheet, and the maps do not change it, then it does not tell one pair from another. We have not gone through the constructions. We have looked at the group.

With three points on one line it is different. If $P \ne Q$ and $R$ is on their line, then $R = P + t(Q - P)$ for exactly one number $t$. An invertible affine map keeps such combinations, and the images of $P$ and $Q$ are different again. So $t$ is kept. It says how far along $R$ lies, if one goes from $P$ to $Q$ in one unit of time.

:::pause
Is there any other quantity for such three points, one that $t$ does not already know?
+++
No. Let $P', Q', R'$ have the same $t$. Some $g$ in the group sends $P$ to $P'$ and $Q$ to $Q'$. Then it sends $R = P + t(Q - P)$ to $P' + t(Q' - P') = R'$. So every kept quantity has the same value for both. It is decided by $t$.
:::

The pattern is general. Let a group $G$ act on a set $L$ of *figures*: pairs of points, triples on a line, triangles, whatever we like. The figures to which $G$ carries one figure form its [orbit](/read/dev.grp.actions.decomposition-into-orbits.pieces).

> **What can be measured.** A quantity on $L$ is kept by $G$ exactly if it is constant on each orbit. So to know the orbits is to know all kept quantities. If there is only one orbit, there is nothing to measure.

If a group is contained in a larger one, each of its orbits lies in an orbit of the larger group. When orbits merge, less is kept. When none do, the same is kept. Here are four groups of maps of the plane. Each contains the one above it. For the last one the plane also needs its [points at infinity][^photo]. The second and the third row show that a larger group may keep just as much.

| the maps | two different points | three on a line |
|---|---|---|
| keep distances | the distance | the distance of the first two, and $t$ |
| keep shapes: distances times one factor | nothing | $t$ |
| affine | nothing | $t$ |
| photographs of photographs | nothing | nothing, if all three are different |

[^photo]: A photograph of a plane may send a point to infinity. For three different points of a line [nothing is kept, and for four different points one number](/read/dev.geo.infinity.cross-ratio.the-car), the cross ratio.

:::pause yes
In the first row, is every kept quantity for two points decided by the distance?
+++
Yes. If $|PQ| = |P'Q'|$, shift the plane so that $P$ goes to $P'$. Then turn it about $P'$ until $Q$ arrives at $Q'$. So two pairs with the same distance are in one orbit.
:::

::drills measured

## One triangle is enough

The theorem also has a cheerful side. If the orbits are large, there is little to measure, and so there is little to prove. For a *statement* about figures is a quantity as well. Its values are "true" and "false".

:::write medians proof | Work with the best one
A *median* of a triangle joins a corner to the middle of the opposite side. Prove that the three medians of every triangle have a common point, by looking at one triangle only.
+++ hint
Which triangle would you like best?
+++ hint
Why is "the three medians have a common point" a kept statement for the affine maps?
+++
An invertible affine map sends corners to corners of the new triangle, middles to middles and lines to lines. So it sends medians to medians, and a common point of them to a common point. The statement is kept.

By the theorem on three points all triangles are in one orbit. So the statement is true for all triangles or for none. Now take a triangle with three equal sides. Each median is the mirror line of a reflection that exchanges two corners. [The centre](/read/dev.geo.motions.centre.impossible-brooch), the average of the three corners, is left alone by each of these reflections. So it lies on all three lines.
:::

This is more than a trick for medians. *First ask which group keeps the statement. Then, for each orbit of this group, take the best figure.* The larger the orbit, the more figures one may choose from.

:::pause
The three *heights* of a triangle have a common point, too. In a triangle with equal sides the heights are the medians. Why does this not prove it for all triangles?
+++
A height stands at a right angle on a side, and affine maps do not keep right angles. They need not send a height to a height. Only the maps that keep shapes send the heights of *every* triangle to heights. For let an invertible affine map $x \mapsto Ax + b$ do this. In a triangle with a right angle the two short sides lie on heights, so the map keeps all right angles. A step $u$ from one point to another becomes the step $Au$. Let $u$ and $v$ be perpendicular and of length $1$. Then $u + v$ and $u - v$ are perpendicular too. So $Au$ and $Av$ are perpendicular, and $Au + Av$ and $Au - Av$ as well. The product of the last two is $|Au|^2 - |Av|^2 = 0$, so $Au$ and $Av$ are equally long. So $A$ multiplies all lengths by one factor. For the smaller group of these maps not all triangles are in one orbit. One triangle of each shape would have to be tested.
:::

::drills enough

## From what is kept to the group

So far the group came first. Let us turn round. Somebody tells us what is kept. Which maps keep it?

If distances are kept, we know the answer: shifts, turns, reflections and [glides](/read/dev.geo.motions.centre.impossible-brooch). Now take any group. If we know *everything* that it keeps, do we know the group?

Let $X$ be a finite set with the points $x_1, \dots, x_n$, and let $G$ be a group of bijections of $X$. What is kept may be told by *relations*. A relation with $k$ places is a set $R$ of lists of $k$ points. A bijection $f$ keeps $R$ if it sends each list in $R$ to a list in $R$, point by point.

:::write recover proof | One relation knows the group
Find one relation that all elements of $G$ keep, and no other bijection of $X$.
+++ hint
You may use as many places as you like. How many places does one need, to write down a whole bijection?
+++
Let $R$ consist of the lists $(g(x_1), \dots, g(x_n))$ for all $g$ in $G$. This is the orbit of the list of all points. If $h$ is in $G$, it sends such a list to the list of $hg$, so $h$ keeps $R$.

Now let $f$ keep $R$. The list $(x_1, \dots, x_n)$ is in $R$, since the identity is in $G$. So $(f(x_1), \dots, f(x_n))$ is in $R$, and it is the list of some $g$ in $G$. Then $f(x_i) = g(x_i)$ for all $i$, and $f = g$.
:::

So on a finite set a group and what it keeps are two ways to say the same. *Every* group of bijections of $X$ is the group of all bijections that keep some relation. But the relation may need many places.

:::write few-places proof | Too few places
Let $n \ge 3$, and let $G$ consist of [the even permutations][^even] of $n$ points. Let $R$ be a relation with at most $n - 2$ places that all of $G$ keeps. Show that every permutation keeps it.
+++ hint
A list with at most $n - 2$ places leaves two points out. What may one do with them, and nobody notices?
+++
Let $\sigma$ be an odd permutation, and take a list in $R$. At least two points do not occur in it. Let $\tau$ exchange two such points. Then $\tau$ does not change the list, so $\sigma$ sends it to the same list as $\sigma\tau$. But $\sigma\tau$ is even, so this list is in $R$. So $\sigma$ keeps $R$.
:::

[^even]: A permutation is even if it can be made of an even number of exchanges. [None can be made both ways](/read/dev.grp.permutations.sign.twenty-five-exchanges).

With two places one cannot see on four points whether a permutation is even. With four places one can.

And on an infinite set? There no finite list names all points. And there are groups that one cannot recover, even from *all* relations with finitely many places that they keep. Take the bijections of the natural numbers that move only finitely many numbers. They form a group.

:::pause
Let $f$ be *any* bijection of the natural numbers. Show that $f$ keeps every relation, with finitely many places, that this group keeps.
+++
Take a list $(a_1, \dots, a_k)$ in the relation. Let $A$ be the set of the $a_i$, and $B$ the set of the $f(a_i)$. They have equally many elements, so $A \cup B$ has as many points outside of $A$ as outside of $B$. So one can complete $f$ from $A$ to $B$ to a bijection of $A \cup B$, and leave all other numbers alone. This gives a $g$ in the group with $g(a_i) = f(a_i)$ for all $i$. So $f$ sends the list where $g$ sends it, and that is in the relation.
:::

> **What finitely many places can tell.** Let $G$ be a group of bijections of a set $X$. A bijection $f$ keeps every relation with finitely many places that $G$ keeps, exactly if for each finite list of points there is a $g$ in $G$ that does the same with it as $f$.

One direction is the argument above. For the other take the orbit of the list. It is a relation that $G$ keeps, and the list belongs to it.

::drills back

## Two scales

We have a set of maps on the one side, and what they keep on the other. [The more maps, the less is kept][^scales], or the same. The more is to be kept, the fewer maps do it, or the same. It is worth seeing how little this uses.

[^scales]: ![scales]
  To the left the groups grow downwards. To the right what they keep becomes less, or stays the same.

Let there be two kinds of things, and between them one relation: "$g$ keeps $R$". For a set $M$ of things of the first kind let $M^*$ be the set of all things of the second kind to which *all* members of $M$ are related. For a set $S$ of the second kind let $S^*$ be the same in the other direction.

:::aloud
$M^*$ | M star
$M^{**}$ | M double star
$M \subseteq M^{**}$ | M is contained in M double star
:::

:::write star proof | Three steps are one step
Show that $M \subseteq M^{**}$, and that $M^{***} = M^*$.
+++ hint
What happens to $M^*$ if $M$ grows?
+++
If $g$ is in $M$, it is related to everything in $M^*$, for that is how $M^*$ is made. So $g$ is in $M^{**}$. In the same way $S \subseteq S^{**}$ for each $S$ on the other side.

If $M$ grows, the condition for $M^*$ becomes harder, or stays the same, so $M^*$ shrinks or stays the same. Apply this to $M \subseteq M^{**}$: we get $M^{***} \subseteq M^*$. And $S \subseteq S^{**}$ for $S = M^*$ is the other inclusion.
:::

So there are always *closed* sets on both sides, those with $M^{**} = M$, and they correspond one to one, with the order reversed. This costs nothing. The mathematics is in the question which sets are closed. For bijections of a finite set the answer is: exactly the groups. We have seen that a group is recovered from what it keeps. And whatever is to be kept, the bijections that keep it form a group. The identity keeps it, with $f$ and $g$ also $fg$, and the inverse of $f$ too, since on a finite set it is $f$ done several times. Here is the same question in other places.

| one side | the other side | closed are |
|---|---|---|
| bijections of a finite set | relations | all groups |
| vectors in $F^n$ | linear equations with $0$ on the right | [all subspaces](/read/dev.lin.dual.annihilator.equations-of-a-subspace) |
| operations with at least one place on a finite set, not empty | relations | [sets that contain the projections and all that can be composed from their members](/read/dev.alg.closure.pol-inv.a-reason-for-every-no) |

And what can be *said* in a language is kept by the symmetries of the things about which one speaks. There [the way back fails](/read/dev.logic.sentences.symmetry.which-hand): a set of things may be kept by all symmetries, and there is still no formula that describes it without naming single things.

:::recall guess
Your guess at the beginning:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that nothing can be measured, find for any two figures a map in the group that carries one to the other. To show that *one* quantity is not kept, a single map that changes its value is enough.
- To know all kept quantities, know the orbits.
- A statement is a quantity with two values. If a group keeps it, test it on one figure in each orbit, the best one.
- Before you choose a good figure, ask which maps keep the statement.
- On a finite set a group can be recovered from what it keeps, but perhaps only with many places.
:::

## Problems

:::write seventh short | One seventh
On each side of a triangle $ABC$ mark a point: $D$ on $BC$, $E$ on $CA$ and $F$ on $AB$, so that $BD$, $CE$ and $AF$ are one third of their sides. The lines $AD$, $BE$ and $CF$ [enclose a small triangle][^seventh]. Show that its area is one seventh of the large one, whatever the triangle is.
+++ hint
An invertible affine map $x \mapsto Ax + b$ multiplies all areas by the same number, $|\det A|$. What does it do with a quotient of two areas?
+++ hint
Take $A = (0, 0)$, $B = (3, 0)$ and $C = (0, 3)$.
+++
Invertible affine maps keep points at one third of a side, lines, and quotients of areas. So the statement is kept, and one triangle is enough. With the corners $(0,0)$, $(3,0)$, $(0,3)$ we get $D = (2, 1)$, $E = (0, 2)$ and $F = (1, 0)$. The lines are $y = \frac x2$, $y = 2 - \frac{2x}3$ and $y = 3 - 3x$. They meet in $\frac17(12, 6)$, $\frac17(6, 3)$ and $\frac17(3, 12)$. The sides that leave the second of these points are $\frac17(6, 3)$ and $\frac17(-3, 9)$. So the small triangle has the area
$$\tfrac12 \cdot \tfrac1{49}\,(6 \cdot 9 + 3 \cdot 3) = \tfrac12 \cdot \tfrac97 .$$
The large one has $\frac12 \cdot 9$, and this is seven times as much.
:::

[^seventh]: ![seventh]
  The three lines and the small triangle between them.

:::write square-turns short | Only turns
The four turns of a square, by $0°$, $90°$, $180°$ and $270°$, are a group of bijections of its four corners. Find a relation with two places that they keep, and no other bijection of the corners. Can a relation with one place do it?
+++ hint
The reflections must not keep it. What do they do with "the next corner"?
+++
Let $R$ consist of the pairs $(P, Q)$ for which $Q$ is the next corner after $P$, against the clock. The turns keep it. Let $f$ be a bijection that keeps $R$, and let $g$ be the turn with $g(P) = f(P)$ for one corner $P$. Then $f$ sends the next corner after $P$ to the next corner after $f(P)$, as $g$ does, and so on round the square. So $f = g$.

A relation with one place is a set of corners. If the turns keep it, it is empty or consists of all corners, because each corner can be turned to each other one. Every bijection keeps these two.
:::

:::write triples proof | Nothing but equality
Let $X$ have at least $k$ points, and let a group $G$ act on $X$. Suppose that $G$ can carry every list of $k$ *different* points to every other such list. Show that for all relations with at most $k$ places $G$ keeps no more than the group of all bijections does. Which relations with two places are kept by all bijections of $X$?
+++ hint
A list may contain the same point several times.
+++
Let $R$ be kept by $G$, let $(a_1, \dots, a_m)$ with $m \le k$ be in $R$, and let $f$ be a bijection. Write down the different points among the $a_i$, and complete them to a list of $k$ different points. Some $g$ in $G$ sends this list where $f$ sends it. So $g(a_i) = f(a_i)$ for all $i$, and $f$ sends the list in $R$ to a list in $R$.

For two places only equality can be seen: the pairs $(a, b)$ with $a = b$, those with $a \ne b$, all pairs, and none. For a bijection can carry each pair with $a = b$ to each other such pair, and each pair with $a \ne b$ to each other such pair. So a relation that all bijections keep contains all pairs of one of the two sorts or none of them. If $X$ has only one point, there are no pairs with $a \ne b$, and if $X$ is empty, there are no pairs at all.
:::
