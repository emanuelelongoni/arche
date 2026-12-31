---
id: dev.grp.portrait.corners-inside.only-the-table
title: Can the triangle be found again in the table of its six motions?
status: draft
commission: the reading "what-triangle-show" of the inquiry "small-specimens" in docs/proposals/levels
mathematics: dev.grp.portrait.corners-inside.only-the-table/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Somebody has an equilateral triangle. It can be turned and reflected in six ways so that it covers itself again. They call the six motions $p, q, r, u, v, w$, in an order that they do not tell us, and write down what happens if one does two of them, one after the other. In the row of $p$ and the column of $q$ stands $pq$, first $q$ and then $p$.

|  | $p$ | $q$ | $r$ | $u$ | $v$ | $w$ |
| --- | --- | --- | --- | --- | --- | --- |
| $p$ | $q$ | $u$ | $v$ | $p$ | $w$ | $r$ |
| $q$ | $u$ | $p$ | $w$ | $q$ | $r$ | $v$ |
| $r$ | $w$ | $v$ | $u$ | $r$ | $q$ | $p$ |
| $u$ | $p$ | $q$ | $r$ | $u$ | $v$ | $w$ |
| $v$ | $r$ | $w$ | $p$ | $v$ | $u$ | $q$ |
| $w$ | $v$ | $r$ | $q$ | $w$ | $p$ | $u$ |

Then they throw the triangle away. You get only the table. Where are the corners?

:::write guess line
A corner is a point in the plane, and there is no point in the table. What in the table could stand for a corner?
:::

## Reading a table

Some things can be seen at once. The row of $u$ repeats the headings, so $u$ is the motion that moves nothing. We write $e$ for it from now on.

Along the diagonal stand the squares. We see $rr = vv = ww = e$. So $r$, $v$ and $w$ undo themselves. The other two do not: $pp = q$, and $pq = e$. So $p$ and $q$ have the order three.

Which motions of the triangle are these? A turn by a third has the order three, and there are two of them, to the left and to the right. [A reflection has the order two, and there are three][^triangle]. So $p$ and $q$ are the turns, and $r, v, w$ the reflections.

[^triangle]: ![mirrors]
  Each mirror of the triangle goes through one corner. So one may call the corners by the names of the mirrors.

:::pause
Can you find out from the table which of $p$ and $q$ is the turn to the left?
+++
No. If one looks at the triangle from behind, left and right are exchanged, and every reflection remains a reflection. The table is the same for both. If you exchange the letters $p$ and $q$ everywhere, and also $v$ and $w$, you get a table with the same content.
:::

So a table does not remember everything. All that it knows is what can be said by products. If somebody else writes the same table with other names, [the two groups are isomorphic](/read/dev.grp.homs.isomorphism.what-is-kept), and no question about products can tell them apart.

## A corner is a mirror

Each mirror passes through exactly one corner. So we may simply *let the three elements of order two be the corners*. The corner $r$ is the one that the reflection $r$ leaves in its place.

That gives us three points with names. But a triangle is more. We must also know what the motions do with the corners. For example, to which corner does the turn $p$ carry the corner $r$? Without the triangle this must be read from the table.

Let us think with the triangle first. Let $s$ be the reflection that leaves the corner $c$ alone, and let $g$ be any motion. What does $gsg^{-1}$ do with the corner $g(c)$? First $g^{-1}$ brings it back to $c$. There $s$ leaves it alone. Then $g$ brings it to $g(c)$ again. So $gsg^{-1}$ leaves $g(c)$ alone. It is also a reflection, because $(gsg^{-1})(gsg^{-1}) = gssg^{-1} = e$, and it is not $e$. So it is *the* reflection through $g(c)$.

:::atom grp.portrait.corners-inside | The corners inside the group
For a corner $c$ of the triangle let $s_c$ be the reflection that leaves $c$ in its place. Then for every motion $g$
$$g\,s_c\,g^{-1} = s_{g(c)} .$$
So the group moves its three elements of order two, by $s \mapsto gsg^{-1}$, exactly as it moves the three corners.
:::

And $gsg^{-1}$ can be calculated from the table. For $p$ and $r$ we need $p^{-1} = q$. Then $pr = v$ and $vq = w$. So $prp^{-1} = w$: the turn $p$ carries the corner $r$ to the corner $w$. In the same way $w$ goes to $v$, and $v$ to $r$.

We have the triangle back, as far as its motions know it. It has the corners $r$, $v$, $w$, and we know for each of the six elements what it does with them. How large the triangle was, the table does not say.

::live grp-portrait/only-table

::drills read-it

## In how many ways?

You draw a triangle and write $r$, $v$, $w$ at its corners. Somebody else writes the three letters in another order. Who is right?

There are six orders. If both have drawn the same triangle, a motion carries one drawing to the other, since [the motions produce all six orders of three corners][^all-six]. So both are right. More cannot be asked.

[^all-six]: This is special for the triangle. Of the $24$ orders of the corners of a square the motions produce only eight.

But perhaps the table permits stranger exchanges, which have nothing to do with a motion of the triangle? A renaming of the six elements under which the table remains the same is an isomorphism from the group to itself, an *automorphism*. For every $g$ there is one, $x \mapsto gxg^{-1}$, since
$$(gxg^{-1})(gyg^{-1}) = g(xy)g^{-1} .$$
It is called the *conjugation* by $g$, or an *inner* automorphism, because it comes from an element of the group itself. Are there others?

:::pause
Suppose that an automorphism leaves $r$ and $v$ where they are. Why does it leave everything where it is?
+++
Everything can be written with $r$ and $v$: $rv = q$, $vr = p$, $rr = e$, and $w = rvr$. An automorphism that leaves $r$ and $v$ alone leaves their products alone too.
:::

An automorphism does not change the order of an element. So it exchanges $r$, $v$, $w$ among themselves, in one of six ways. And it is known if we know this. So there are at most six automorphisms. But we already have six: the conjugations move the three elements as the motions move the corners, and this gives all six orders.

:::atom grp.zoo.s3-automorphisms | Nothing but motions
Let $G$ be the group of the six motions of the triangle. Every automorphism of $G$ is $x \mapsto gxg^{-1}$ for exactly one $g$ in $G$. So $G$ has exactly six automorphisms, and they form a group isomorphic to $G$.
:::

So one can recover from the table how the motions move the three corners, up to the names of the corners. What the table cannot say is which of the two turns goes to the left, or how large the triangle is. But every renaming that it permits comes from a motion of the triangle.

::drills renamings

## Three are not enough

We found three elements of order two, and there were three corners. It looks as if this were the reason. Let us test it with another figure.

A rectangle that is not a square has [four motions][^rectangle]: $e$, two reflections and a half turn. All three except $e$ have the order two, and the product of any two of them is the third. This group is called the *Klein four-group*.

[^rectangle]: ![rectangle]
  Two mirrors and a half turn. The table cannot say which of the three is the turn.

So there are again three elements of order two. Are they the corners of a triangle that is hidden in the rectangle?

Take the bench above and choose the rectangle. Whatever $g$ you take, nothing moves. For the four motions commute, so $gsg^{-1} = s$. There are three things, but conjugation does not move them.

And yet the table does not know any difference between the three. Any exchange of them is an automorphism, because the rule "the product of two is the third" mentions no names. So there are six automorphisms, as for the triangle. But only one of them, the one that does nothing, is a conjugation.

:::atom grp.portrait.eg-rectangle-and-box | A rectangle and a box
The group of the four motions of a rectangle has six automorphisms, one for each exchange of its three elements of order two. In the rectangle one of these is the half turn and the other two are reflections. The group cannot say which one it is.

A box with three different edges can be turned into itself in four ways, by $e$ and by the half turns about its three axes. This is the same group. Here the three are of the same kind.
:::

So this is what the triangle had and the rectangle lacks: *by conjugation the group moves the three elements itself*. In the triangle they move exactly as the corners do. In the rectangle conjugation moves nothing, although every motion except $e$ moves all four corners.

:::recall guess
In the triangle a corner can be told by the motions that leave it alone: $e$ and one reflection, a different one for each corner. So one can ask a table for it: not "which point?", but "which element of order two?"
:::

## Other triangles

The table can come from quite another place. Then we find a triangle there that nobody has drawn.

Take the plane over the field with two elements. It has three vectors different from $0$, namely $(1,0)$, $(0,1)$ and $(1,1)$. The sum of two of them is the third. An invertible matrix exchanges the three among themselves, and it is known if one knows where the first two go. There are six ways, and all occur.

:::atom grp.zoo.s3-realisations | Three models of one group
These three groups are isomorphic: the group of the motions of an equilateral triangle, the group $S_3$ of all permutations of three things, and the group of the invertible $2 \times 2$ matrices over the field with two elements.
:::

So the three vectors are the corners. Each of them belongs to a matrix of order two, the one that leaves this vector alone.

Another example: the equation $x^3 = 2$ has three complex solutions. [The symmetries of the numbers that can be made from them](/atom/fld.galois.eg-cubics) exchange the three solutions in all six ways. Each of the three symmetries of order two leaves exactly one solution alone. So whoever knows only the table finds three things in it that move as the solutions do. Which numbers the solutions are, the table does not say. For the equation $x^3 = 3$ gives the same table, with suitable names. This polynomial $x^3 - 3$ has no rational zero, so it is irreducible over $\mathbb Q$. Its discriminant is $-27 \cdot 3^2 = -243$, and this is not the square of a rational number. So by [the test for cubic equations](/atom/fld.galois.cubic) its three solutions, too, are exchanged in all six ways.

:::write whole-proof proof | All automorphisms, from memory
Let $G$ be the group of all permutations of three points. Show that every automorphism of $G$ is a conjugation, and that different elements of $G$ give different conjugations.
+++ hint
What does an automorphism do with the three exchanges?
+++ hint
How many automorphisms can there be at most, and how many conjugations do you know?
+++
Let $t_1, t_2, t_3$ be the three exchanges, where $t_i$ leaves the point $i$ alone. They are the elements of order two. An automorphism does not change orders and is injective, so it permutes the three. If it leaves all three alone, it is the identity, because every permutation of the points is a product of exchanges. If two automorphisms permute them in the same way, then one after the inverse of the other leaves all three alone, so they are equal. So there are at most six automorphisms.

For $g$ in $G$ the element $gt_ig^{-1}$ has order two and leaves the point $g(i)$ alone. So it is $t_{g(i)}$. So the conjugation by $g$ permutes the exchanges as $g$ permutes the points, and different $g$ give different conjugations. These are six automorphisms. So there are no others.
:::

::drills which-triangle

## What to take with you

- To find a thing in a group, ask which elements leave it alone. This can tell two things apart only if the answers are different.
- The points that $gxg^{-1}$ leaves alone are exactly the images under $g$ of the points that $x$ leaves alone. For $gxg^{-1}(d) = d$ says the same as $x(g^{-1}(d)) = g^{-1}(d)$: apply $g^{-1}$ to the first equation, or $g$ to the second. In the triangle each reflection leaves exactly one corner alone, and each corner has its own reflection. So the reflections move as the corners do.
- To list all automorphisms of a finite group, choose a few elements that generate it, ask where they can go, and compare with those you know already.
- Equal numbers are no proof. Three elements of order two are three corners only if the group moves them in this way.

## Problems

:::write matrices proof | The mirror of a vector
Work in the plane over the field with two elements. For each of the three vectors different from $0$ find the invertible matrix of order two that leaves it alone. Write down what the matrix $\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ does with the three vectors, and check on one of them that $g s_c g^{-1} = s_{g(c)}$.
+++ hint
The matrix that belongs to a vector exchanges the other two.
+++
Let $a = (1,0)$, $b = (0,1)$ and $c = (1,1)$, as columns. The matrix that leaves $a$ alone and exchanges $b$ and $c$ has the columns $a$ and $c$, so
$$s_a = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \quad s_b = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \quad s_c = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} .$$
The matrix $g$ has the columns $b$ and $c$. So it sends $a$ to $b$, $b$ to $c$, and $c = a + b$ to $b + c = a$. It is a turn.

For the vector $a$ we should have $gs_ag^{-1} = s_b$, that is, $gs_a = s_bg$. Both sides are $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$.
:::

:::write recognise proof | When is it the triangle?
In a finite group $G$ there are exactly three elements of order two, and every element of $G$ is a product of some of them. No element except $e$ commutes with all elements of $G$. Show that $G$ is isomorphic to the group of the triangle. Which of the conditions fails for the rectangle?
+++ hint
Let $G$ act on the three elements by conjugation.
+++ hint
Which elements of $G$ leave all three alone?
+++
Let $T$ be the set of the three elements of order two. If $t$ is in $T$, so is $gtg^{-1}$. So every $g$ gives a permutation of $T$, and to a product belongs the product of the permutations. This is a homomorphism from $G$ to the group of all permutations of three things.

If $g$ leaves all three alone, then $g$ commutes with each of them, and so with every product of them. So $g$ commutes with everything, and $g = e$. So the homomorphism is injective, and $G$ is isomorphic to a subgroup of $S_3$. This subgroup contains three elements of order two. With $e$ there are at least four, and the number of elements divides six. So it is all of $S_3$.

In the group of the rectangle everything commutes. So the last condition fails: each of the three elements different from $e$ commutes with all elements.
:::

::problem x.grp.zoo.symmetric-group-s3.15
