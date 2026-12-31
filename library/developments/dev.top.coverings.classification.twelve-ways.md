---
id: dev.top.coverings.classification.twelve-ways
title: How do coverings match subgroups?
status: draft
commission: the reading "how-coverings-match-subgroups" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.coverings.classification.twelve-ways/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Squared paper without end is rolled up so that all squares fall on one: each square on its right neighbour, and each on the one above. This gives a torus. Now roll it up less, again only by shifting the paper, so that exactly *two* squares remain. Paint the paper red and blue, and let two squares fall on each other only if they have the same colour.

One way is to paint the columns in turn red and blue. Another is to paint the rows.

:::write guess line | Is there a third way?
And in how many ways can exactly six squares remain? Write down your guess before you count.
:::

In each case the result is again a torus, and it lies over the small one, with two sheets or with six. *How can one say that two of them are different, if all are tori?*

## The third way

Paint the paper [like a chessboard][^three]. Two squares have the same colour if one gets from one to the other by $a$ steps to the right and $b$ steps up with an even sum $a + b$.

[^three]: ![three]
  Three ways to keep two squares. Shifts that respect the colours: those with even $a$, those with even $b$, and those with even $a + b$.

The shifts that are still allowed form a subgroup of $\mathbb Z \times \mathbb Z$. For the columns it consists of all $(a, b)$ with even $a$, for the rows of those with even $b$, and for the chessboard of those with even $a + b$. *These are three different subgroups, and all have index two.*

:::pause
Why is there no fourth way?
+++
A subgroup with index two is the kernel of a homomorphism from $\mathbb Z \times \mathbb Z$ to the group with two elements. Such a homomorphism is determined by the values of $(1, 0)$ and $(0, 1)$. There are four choices, and one of them is trivial. So there are three.
:::

::live top-coverings/roll-up

## What names a covering?

One would like to name a covering by the group of the space above. For all three tori this is $\mathbb Z \times \mathbb Z$. *So this name does not tell them apart.*

What counts is not the group but [where it lies in the group below](/read/dev.top.turns.moebius-rim.which-strip). Mark a point $e$ above. The loops at $e$ have shadows below, and the classes of these shadows form a subgroup. For the columns this subgroup consists of the loops $(a, b)$ with even $a$.

First we have to say what *the same* means. Let $p$ from $E$ to $X$ and $p'$ from $E'$ to $X$ be coverings. They are *isomorphic* if there is a homeomorphism $\varphi$ from $E$ to $E'$ with $p' \circ \varphi = p$. So $\varphi$ carries each point to a point *over the same place*.

:::pause
The coverings by columns and by rows are exchanged if one reflects the paper in a diagonal. Is this an isomorphism of coverings?
+++
No. The reflection carries the big torus to the other big torus. But it moves the points of the small torus too: a point is carried over another place. An isomorphism has to leave every place below as it is.
:::

## From a subgroup to a covering

Let $X$ be path connected and locally path connected, let $x$ be a point of it, and let every point have a neighbourhood whose loops can be pulled to a point in $X$. Then $X$ [can be unfolded](/read/dev.top.coverings.universal.map-of-walks). The points of the unfolded space are the walks from $x$, up to deformation. Now let $H$ be any subgroup of the group of loops at $x$. *Count two walks to the same place as one if they differ by a loop in $H$*: go out along the one and back along the other, and require that the class of this loop belongs to $H$.

:::pause
What do you get if $H$ contains only the neutral element? And if $H$ is the whole group?
+++
In the first case two walks count as one only if they are homotopic. This is the unfolded space. In the second case all walks to the same place count as one. A point is then just a place, and one gets $X$ itself.
:::

Is this a covering of $X$? The points of the new space are classes of points of the unfolded space, and its open sets are those whose inverse images are open. Let $U$ be a small open set below in which any two points are joined by a path and whose loops can be pulled to a point in $X$. If two walks end at one place of $U$, one may add the same path in $U$ to both of them: they count as one before exactly if they do so after it, for in the loop out and back the added piece cancels. *So whole sheets over $U$ are made one, or nothing of them.* Each group of such sheets gives one copy of $U$. And the new space is path connected, for the unfolded space is.

Let $e$ be the class of standing still. Which loops at $x$ have a closed lift from $e$? Those that count as standing still, and these are the loops whose class lies in $H$. *So every subgroup occurs.* The number of sheets [is the index of $H$](/read/dev.top.coverings.criterion.two-impossible-roots).

What if $H$ lies in another subgroup $K$? Send each class of walks for $H$ to the class for $K$ that contains it. Every class for $K$ is reached. Over a small $U$ as above whole sheets go to whole sheets, each as a copy, for the place below stays the same. *So the space for $H$ is a covering of the space for $K$*, and over each place of $X$ it has at least as many points.

## From a covering to a subgroup

Conversely take a covering with a space above in one piece. For each point $e$ over $x$ we get a subgroup $H_e$, the loops whose lift from $e$ is closed. *But which point over $x$ shall we take?*

For the torus it does not matter, because its loops commute. To see what may happen take two rings that touch, with the loops $a$ and $b$, and a covering with three sheets. Let $a$ exchange the sheets $1$ and $2$, and [let $b$ exchange $2$ and $3$][^sheets].

[^sheets]: ![sheets]
  The covering of two rings with three sheets. An edge of the one kind lies over the first ring, and one of the other kind over the second.

:::pause
From which of the three points is the lift of $a$ closed? From which that of $b$? What follows for the three subgroups?
+++
The lift of $a$ is closed only from $3$, that of $b$ only from $1$. So $a$ belongs only to $H_3$, and $b$ only to $H_1$. *The three subgroups are different*, although they come from one covering.
:::

They are not strangers to each other. If a loop $g$ leads from $e$ to $e'$, a loop $h$ is closed at $e'$ exactly if $g h g^{-1}$ is closed at $e$: go to $e'$, run through $h$, and go back. So $H_{e'} = g^{-1} H_e \, g$. [Such subgroups are called conjugate](/read/dev.grp.actions.coset-spaces.conjugate-subgroups).

:::atom top.coverings.classification | Coverings and subgroups
Let $X$ be path connected and locally path connected, and let every point have a neighbourhood whose loops can be pulled to a point in $X$. Let $x$ be a point of $X$.

(a) For every subgroup $H$ of $\pi_1(X, x)$ there are a covering $p$ from a path connected $E$ to $X$ and a point $e$ over $x$ such that $H$ consists of the loops whose lift from $e$ is closed.

(b) Take two coverings with nonempty path connected spaces above, and choose a point over $x$ in each of them. The coverings are isomorphic exactly if the subgroups of these two points are conjugate.
:::

One half of (b) is short. An isomorphism $\varphi$ carries lifts from $e$ to lifts from $\varphi(e)$, and its inverse carries them back. So $H_e = H_{\varphi(e)}$, and this is conjugate to $H_{e'}$ for every other point $e'$ over $x$ in the same space. The interesting half is this: *conjugate subgroups give the same covering.* By choosing another point over $x$ we may assume that the subgroups are equal. Then [the criterion for lifting maps](/read/dev.top.coverings.criterion.two-impossible-roots) applies twice. The map $p$ has a lift $\varphi$ from $E$ to $E'$ with $\varphi(e) = e'$. And $p'$ has a lift $\psi$ back, with $\psi(e') = e$.

:::pause
Why is $\psi \circ \varphi$ the identity?
+++
It is a lift of $p$ from $E$ to $E$, and so is the identity. Both have the value $e$ at $e$. *Two lifts that agree at one point are equal.* The same holds for $\varphi \circ \psi$. So $\varphi$ is a homeomorphism, and it respects the maps to $X$.
:::

::drills name-the-covering

## Six squares

For the torus every subgroup is conjugate only to itself. So we count subgroups of $\mathbb Z \times \mathbb Z$ with index $n$. Take the shifts to the right that are still allowed. They are the multiples of some $c$. In the direction upwards let $d$ be the least positive height that occurs among the allowed shifts, with $cd = n$. A shift with this height goes $r$ steps to the right, and only the remainder of $r$ after division by $c$ matters. *So for each divisor $c$ of $n$ there are $c$ subgroups.*

:::atom top.sheets.torus-coverings | The coverings of a torus
Let $T = S^1 \times S^1$ and $n \ge 1$. Up to isomorphism $T$ has exactly $\sigma(n)$ path connected coverings with $n$ sheets, where $\sigma(n)$ is the sum of the positive divisors of $n$. The space above is each time homeomorphic to $T$.

For $n = 2$ they are given by the maps $(z, w) \mapsto (z^2, w)$, $(z, w^2)$ and $(zw, zw^{-1})$.
:::

For two squares this gives $1 + 2 = 3$. For six squares it gives $1 + 2 + 3 + 6 = 12$.

:::recall guess
This was your guess. Did you find twelve?
:::

:::note
*The circle.* Its loops form the group $\mathbb Z$, and the subgroups are the multiples of $n$. For $n \ge 1$ one gets the circle that goes $n$ times around, and for the subgroup with the only element $0$ the endless line. Up to isomorphism there are no other coverings with a nonempty space above in one piece.
:::

::drills count-the-coverings

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A covering in one piece with a marked point $e$ over $x$ is named by a subgroup: the classes of the loops at $x$ whose lift from $e$ is closed. If the space below is as in the theorem, every subgroup occurs.
- The number of sheets is the index.
- Another marked point gives a conjugate subgroup. Let the space below be path connected and locally path connected. Then two coverings with nonempty path connected spaces above are isomorphic exactly if their subgroups for points over the same $x$ are conjugate.
- The space above alone does not name the covering. If a covering of a torus is in one piece and has a finite number $n \ge 1$ of sheets, the space above is a torus.
- If $H$ is a part of $K$, the space that belongs to $H$ is a covering of the one that belongs to $K$. Over the space below it has at least as many sheets.
:::

## Problems

:::write klein proof | Wallpaper on a Klein bottle
Let $K$ be the set of the motions $(x, y) \mapsto (x + m, (-1)^m y + n)$ of the plane, with whole numbers $m$ and $n$. They form a group. The space of orbits $Q$ is called the *Klein bottle*.

(a) Show that the plane is a covering of $Q$ and that the group of loops of $Q$ is not commutative.

(b) How many path connected coverings with two sheets has $Q$, up to isomorphism? Which of them have a torus as the space above?

(c) Is there a covering of the torus by $Q$?
+++ hint
For (b), a subgroup with index two is the kernel of a homomorphism to the group with two elements. $K$ is generated by $(m, n) = (1, 0)$ and $(0, 1)$.
+++
Write $(m, n)$ for the motion. First $(m', n')$ and then $(m, n)$ gives $(m + m', (-1)^m n' + n)$.

(a) If $m \ne 0$, the first coordinate of each point changes by at least $1$. If $m = 0$ and $n \ne 0$, the second one does. So a disc of radius $\frac13$ is moved off itself by all motions except the identity. So the plane is a covering of $Q$. As it is simply connected, the group of loops of $Q$ is isomorphic to $K$. We have $(1, 0)(0, 1) = (1, -1)$ and $(0, 1)(1, 0) = (1, 1)$, so $K$ is not commutative.

(b) *There are three, and one of them is a torus.* A homomorphism from $K$ to the group with two elements is determined by its values at $(1, 0)$ and $(0, 1)$. The three nontrivial choices occur: $m$, $n$ and $m + n$ modulo $2$ are homomorphisms, since $(-1)^m n'$ and $n'$ have the same remainder. So there are three subgroups of index two. They are normal, so each is conjugate only to itself.

For a subgroup $H$ the covering is the plane modulo $H$. For the same small discs give the sheets, and a loop whose lift to the plane leads from $u$ to $k u$ has a closed lift from the class of $u$ exactly if $k \in H$. If $H$ consists of the motions with even $m$, these are the shifts by $(m, n)$ with even $m$, and one gets a torus. The other two subgroups contain $(1, 0)$ and $(0, 2)$, or $(1, 1)$ and $(0, 2)$. In both cases the two products differ in the second coordinate, by $4$. So these subgroups are not commutative. They are the groups of loops of the spaces above, so these are no tori. (They are Klein bottles again. If $n$ is even for all motions of $H$, the map $(x, y) \mapsto (x, \frac y2)$ carries the motions of $H$ to those of $K$. If $m + n$ is even, $(x, y) \mapsto (x, \frac{y - 1/2}2)$ does so. Hence the spaces of orbits are homeomorphic.)

(c) No. The group of loops of the space above is isomorphic to a subgroup of that below. But $\mathbb Z \times \mathbb Z$ is commutative and $K$ is not.
:::

:::write prime-index proof | A prime number of squares
Let $\ell$ be a prime number.

(a) Show that a subgroup of index $\ell$ in $\mathbb Z \times \mathbb Z$ contains all $(\ell a, \ell b)$.

(b) Conclude that there are exactly $\ell + 1$ such subgroups, without using $\sigma(\ell)$. Describe them by one equation each.

(c) Let $\ell = 3$. For each of the four subgroups paint the squared paper with three colours, so that two squares have the same colour exactly if a shift of the subgroup leads from one to the other. Draw the four patterns. Patterns that differ only by an exchange of the colours count as one.
+++ hint
For (a), what is the order of an element in a group with $\ell$ elements?
+++ hint
For (b), look at the lines through $0$ in the plane over the field with $\ell$ elements.
+++
(a) Let $\Lambda$ be such a subgroup. The quotient has $\ell$ elements, so $\ell$ times each element is $0$ there. So $(\ell a, \ell b) \in \Lambda$.

(b) So $\Lambda$ is determined by its image in the pairs of remainders modulo $\ell$. This is a plane over the field $\mathbb F$ with $\ell$ elements, and it has $\ell^2$ points. The image is a subgroup with $\ell$ elements. It contains with a vector all its multiples, so it is a line through $0$. Conversely the inverse image of each line has index $\ell$. There are $\frac{\ell^2 - 1}{\ell - 1} = \ell + 1$ lines through $0$. The subgroups are given by the equations $a + kb \equiv 0$ modulo $\ell$, with $k = 0, 1, \dots, \ell - 1$, and by $b \equiv 0$.

(c) Give the square $(a, b)$ the colour $a$, $a + b$, $a + 2b$ or $b$, each time modulo $3$. One gets columns, rows, and two kinds of slanted stripes.
:::

:::write memory proof | From memory
Let $p$ from $E$ to $X$ and $p'$ from $E'$ to $X$ be coverings of a path connected and locally path connected space $X$ by path connected spaces, and let $e$ and $e'$ lie over $x$. Suppose that the same loops at $x$ have a closed lift from $e$ and from $e'$. Show that the coverings are isomorphic.
+++ hint
Lift each of the two maps along the other one.
+++
$E$ and $E'$ are locally path connected, because near each point they look like open parts of $X$. The images of the loops at $e$ under $p$ are exactly the loops at $x$ with a closed lift from $e$, up to deformation. By assumption these have closed lifts from $e'$. So by the criterion $p$ has a lift $\varphi$ from $E$ to $E'$ with $p' \circ \varphi = p$ and $\varphi(e) = e'$. In the same way there is a continuous $\psi$ from $E'$ to $E$ with $p \circ \psi = p'$ and $\psi(e') = e$.

The map $\psi \circ \varphi$ satisfies $p \circ \psi \circ \varphi = p' \circ \varphi = p$. So it is a lift of $p$, as the identity is, and both send $e$ to $e$. The space $E$ is connected, so they are equal. In the same way $\varphi \circ \psi$ is the identity. So $\varphi$ is a homeomorphism with $p' \circ \varphi = p$.
:::
