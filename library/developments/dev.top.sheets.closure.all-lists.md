---
id: dev.top.sheets.closure.all-lists
title: Can one add sheets until all are alike?
status: draft
commission: the reading "can-one-make-sheets-alike" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.sheets.closure.all-lists/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

[No continuous rule](/read/dev.top.coverings.deck.no-rule-for-the-roots) makes another root of $z^3 - 3z = w$ out of a root $z$. The obstacle was the square root of $12 - 3z^2$.

Now put $z = u + \frac1u$, and look at $12 - 3z^2$ again.

:::write guess line | Try it
What becomes of $12 - 3z^2$? What becomes of $z^3 - 3z$? How many values of $u$ belong to one $w$, for most $w$? Which rules lead from one of these values to the others?
:::

## Six instead of three

With $z = u + \frac1u$ one gets
$$\begin{aligned} 12 - 3z^2 &= 12 - 3 \left( u^2 + 2 + \frac1{u^2} \right) \\ &= -3 \left( u - \frac1u \right)^2. \end{aligned}$$
*This is a square.* So the obstacle is gone, and the other two roots can be written down without a jump.

:::pause
Let $\omega = e^{2\pi i/3}$. Write the other two roots as nicely as the first one. And what is $z^3 - 3z$ in terms of $u$?
+++
$$\begin{aligned} z^3 - 3z &= \left( u + \frac1u \right)^3 - 3 \left( u + \frac1u \right) \\ &= u^3 + \frac1{u^3}. \end{aligned}$$
This does not change if $u$ is replaced by $\omega u$ or $\omega^2 u$. So the three roots are
$$u + \frac1u, \qquad \omega u + \frac1{\omega u}, \qquad \omega^2 u + \frac1{\omega^2 u}.$$
:::

Now let $w$ be given, different from $2$ and $-2$. From $u^3 + \frac1{u^3} = w$ one gets two values for $u^3$, and three values of $u$ for each. *So six values of $u$ belong to one $w$.* If $u$ is one of them, the others are
$$\omega u, \quad \omega^2 u, \quad \frac1u, \quad \frac\omega u, \quad \frac{\omega^2}u.$$

Together with $u \mapsto u$ these are six rules, and each is good for all $u$ at once. In the space of the $u$ [all six points are alike][^six].

[^six]: ![six]
  Six values of $u$ over one $w$. Three lie on a circle of radius $r$, and three on a circle of radius $\frac1r$. Rotations by thirds and $u \mapsto \frac1u$ lead from one to all.

:::atom top.sheets.cubic | Six sheets over three
Let $\widehat E$ be the set of all $u \ne 0$ with $u^6 \ne 1$, $E$ the plane without $\pm 1, \pm 2$, and $B$ the plane without $\pm 2$. Let $r(u) = u + \frac1u$ and $f(z) = z^3 - 3z$, and $g(u) = u^3 + \frac1{u^3}$. Let $\omega = e^{2\pi i/3}$.

(a) $r$ is a covering of $E$ by $\widehat E$ with two sheets, $g$ is a covering of $B$ by $\widehat E$ with six sheets, and $f \circ r = g$. The space $\widehat E$ is path connected.

(b) The three roots of $z^3 - 3z = g(u)$ are $r(u)$, $r(\omega u)$ and $r(\omega^2 u)$.

(c) The symmetries of $g$ are the six maps $u \mapsto \omega^k u$ and $u \mapsto \frac{\omega^k}u$. They lead from each point over $w$ to each other one. They permute the three roots in (b) in all six ways.
:::

:::pause
What does $u \mapsto \frac1u$ do with the three roots? What does $u \mapsto \omega u$ do?
+++
$r(\frac1u) = r(u)$, so the first root stays. The second becomes $r(\frac\omega u) = r(\omega^2 u)$, the third. *So the last two are exchanged.* The map $u \mapsto \omega u$ carries the first to the second, the second to the third, and the third to the first.
:::

## Was it luck?

Could it be done with fewer than six sheets? Suppose that a covering of $B$ lies over $E$, that it is in one piece, and that all its sheets are alike.

:::pause
Let a loop of $w$ bring one point $m$ of the upper space back. What does it do to the three roots of the cubic?
+++
The point $m$ lies over one root, so this root comes back. But all sheets of the upper space are alike. So the loop brings back all points of the upper space over this $w$. Some points lie over the second root and some over the third, so these come back too. *A loop that brings back one point above brings back all three roots.*
:::

So two loops that lead from $m$ to the same point also shuffle the roots in the same way. The loops shuffle the three roots in all six ways. So there are at least six points above.

*But this remark says also how to build such a space.* A point above must know what a loop has done with all three roots.

::live top-coverings/lists

## Lists as points

From here on let $X$ be path connected and locally path connected, and let $p$ be a covering of $X$ by a path connected $E$ with $n$ sheets, $n \ge 1$ finite. We take as a new point **a list of all $n$ points over one place**, in some order. Over each place there are $n!$ such lists. If the place moves, each entry of the list moves along.

:::pause
Let a loop bring one list back. What has it done with the points over $x$? And what does it do with another list?
+++
It has brought each entry back, so *it has moved no point at all*. So it brings back every other list too.
:::

This is the whole trick. The loops that bring a list back are those that move no point over $x$. They are [the kernel](/read/dev.grp.actions.coset-spaces.kernel-is-the-core) of the map from loops to shuffles, and a kernel is normal.

The space of all lists may fall into pieces. *Then one takes one piece.* Take two rings that touch at $x$, with the loops $a$ and $b$. If $a$ shuffles three sheets by $(1\,2)$ and $b$ by $(2\,3)$, all six lists over $x$ lie in one piece. [They are the knots of a hexagon][^hexagon]. If $a$ and $b$ both shuffle by $(1\,2\,3)$, there are two pieces, and each contains three lists over $x$.

[^hexagon]: ![hexagon]
  Above the three knots in a row lie six knots, the lists $123$, $213$ and so on. All knots of the hexagon are alike.

:::atom top.sheets.closure | Every such covering lies under one whose sheets are alike
Let $X$ be path connected and locally path connected, and let $p$ be a covering of $X$ by a path connected $E$ with $n$ sheets, $n \ge 1$ finite. Let $P$ be the group of the shuffles of the points over $x$ that come from loops at $x$.

(a) There is a normal covering $q$ of $X$ by a path connected space $\widehat E$ with $|P|$ sheets, and it lies over $E$: there is a covering $r$ of $E$ by $\widehat E$ with $p \circ r = q$.

(b) The group of symmetries of $q$ is isomorphic to $P$.

(c) Every normal covering of $X$ by a path connected space that lies over $E$ also lies over $\widehat E$.

So the number of sheets of $q$ is a multiple of $n$ and a divisor of $n!$.
:::

:::pause
Why is the number of sheets $|P|$? Why is it a multiple of $n$?
+++
Take a list over $x$ in the chosen piece. The other lists over $x$ in this piece are those that one gets from it by loops at $x$. Two loops give the same list exactly if they shuffle in the same way. So there are $|P|$ lists over $x$ in this piece.

The group $P$ leads from each of the $n$ points to each other. So [its order is the number of points times](/read/dev.grp.actions.orbit-map.fibres-are-cosets) the number of shuffles that leave one point in its place.
:::

For (c) use the remark from before: a loop that brings back one point of a normal covering over $E$ moves none of the $n$ points. So it also brings back the lists, and the criterion for lifting maps gives a continuous map $s$ to $\widehat E$ that keeps the place in $X$. [Here is this in detail](/atom/top.sheets.closure).

Is $s$ a covering too? Take a path connected open set $U$ in $X$ that is evenly covered from both spaces. Each sheet of the first space over $U$ is path connected, so $s$ carries it into one sheet of $\widehat E$. Both sheets are carried to $U$ by homeomorphisms, so $s$ carries the one onto the other by a homeomorphism. So over each sheet of $\widehat E$ lie only whole sheets, and $s$ is a covering. The first space is not empty, and so $s$ reaches every point of $\widehat E$: join it to a point that is reached, and lift the path. *So there are at least as many sheets as in $q$.*

::drills how-many-lists

## The same thing with roots

The points over $w$ were roots of a polynomial. A list of all points is a list of all roots. *To add all lists is to add all roots at once*, and not only one. For fields this is what one does too: one takes one root after the other into the field, until the polynomial falls into linear factors. For degree $n$ [the degree of the new field is at most $n!$](/atom/fld.embeddings.factorial). The first root costs at most the degree $n$, the next one at most $n - 1$, and so on. The new field $L$ is called the *splitting field* over the old field $K$. If the roots are all different, [there are exactly as many symmetries of $L$ that fix each element of $K$ as the degree says](/atom/fld.galois.equivalent). They shuffle the roots, and two different ones do it differently, because the roots generate $L$ over $K$. So the degree is the number of these shuffles, just as the number of sheets is the number of shuffles that come from loops. [Is this more than a likeness?](/read/dev.top.coverings.equivalence.two-lists)

:::recall guess
This was your calculation. Six values of $u$: each stands for one list of the three roots, $r(u), r(\omega u), r(\omega^2 u)$ in this order.
:::

::drills with-roots

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let a covering have finitely many sheets, at least one, and a path connected space above, and let the space below be path connected and locally path connected. If the sheets are not alike, take as new points the lists of all points over one place. Take one piece of the space of lists.
- A loop that brings one list back has moved nothing. So all sheets above are alike.
- The number of sheets above is the number of shuffles that the loops make. It is a multiple of $n$ and a divisor of $n!$.
- It cannot be done with less. Every normal covering in one piece that lies over the old one lies over this one too.
- For the cubic $z^3 - 3z = w$ the new points are the numbers $u$ with $z = u + \frac1u$. For each $w$ except $2$ and $-2$ there are six, one for each order of the three roots.
:::

## Problems

:::write laid-out proof | A hexagon with doubled sides
Let $X$ be path connected and locally path connected, $p$ a covering of $X$ by a path connected $E$ with $n \ge 1$ sheets, and $q$ the normal covering by a piece of the space of lists.

(a) Show that $q$ has $n$ sheets exactly if $p$ is normal. Conclude that $p$ is normal if $n = 2$.

(b) Let $X$ be two rings that touch, with the loops $a$ and $b$, and let $n = 3$. Let $a$ exchange the sheets $1$ and $2$ and leave $3$ in its place, and let $b$ exchange $2$ and $3$ and leave $1$ in its place. Draw $\widehat E$. How many independent loops has it?

(c) Show that for each $n \ge 1$ the two rings have a covering in one piece with $n$ sheets for which $q$ has $n!$ sheets.
+++ hint
For (a), compare the loops that bring one point back with those that bring all points back.
+++ hint
For (c), which two shuffles generate all shuffles of $n$ things?
+++
(a) Let $H$ consist of the loops that bring back one point $e$, and $K$ of those that bring back all points over $x$. Then $K \subseteq H$, the index of $H$ is $n$, and that of $K$ is the number of sheets of $q$. These numbers are finite, so they are equal exactly if $H = K$. If $H = K$, then $H$ is normal, as a kernel. If $H$ is normal, it is equal to all its conjugates. These belong to the other points over $x$, because $E$ is path connected. So a loop in $H$ brings back all points, and $H = K$. For $n = 2$ the number of sheets of $q$ is a multiple of $2$ and a divisor of $2! = 2$.

(b) The six lists are the knots. The loop $a$ exchanges the entries $1$ and $2$ of a list, and $b$ exchanges $2$ and $3$. So from each list a wire $a$ goes to another list, and from there a wire $a$ comes back. These are two wires between the same two knots. The same holds for $b$. If one follows $a$ and $b$ in turn, one comes back only after six steps. So $\widehat E$ is a hexagon whose sides are doubled, in turn by two wires $a$ and by two wires $b$. It has $6$ knots and $12$ wires, and *$12 - 6 + 1 = 7$ independent loops*.

(c) For $n = 1$ take the identity of $X$. For $n \ge 2$ let $a$ exchange $1$ and $2$ and leave all others in their places, and let $b$ lead from $1$ to $2$, from $2$ to $3$, and so on, and from $n$ to $1$. Any two shuffles may be chosen. Take $n$ knots over the point where the rings touch. From each knot $i$ let a wire lead to $a(i)$ that runs once around the first ring, and one to $b(i)$ that runs once around the second. At each knot one wire of each kind begins and one ends. So over a small star around the point below lie $n$ copies of it, and over a short piece of a ring lie $n$ copies too. The space above is in one piece because of $b$. If one does $b$ some times, then $a$, and then $b$ backwards as many times, one exchanges two neighbours, and all pairs of neighbours $i, i + 1$ occur. Every shuffle can be put together from exchanges of neighbours. So $P$ contains all $n!$ shuffles.
:::

:::write four-sheets proof | Which numbers occur for four sheets?
Let $p$ be a covering in one piece with four sheets of two touching rings, and $q$ the normal covering by a piece of the space of lists. Which numbers of sheets can $q$ have? Give an example for each.
+++ hint
First use only that the number is a multiple of $4$ and a divisor of $4!$.
+++ hint
For the example with twelve look at the rotations of a regular tetrahedron, and for that with eight at the symmetries of a square.
+++
The number is a multiple of $4$ and a divisor of $24$, so it is $4$, $8$, $12$ or $24$. *All four occur.* In each example $a$ and $b$ lead from each sheet to each other.

*Four*: $a = (1\,2\,3\,4)$, and $b$ moves nothing. The shuffles are the four powers of $a$.

*Eight*: $a = (1\,2\,3\,4)$ and $b = (1\,3)$. If one writes $1, 2, 3, 4$ at the corners of a square, $a$ is a quarter of a turn and $b$ is a reflection in a diagonal. They generate the eight symmetries of the square.

*Twelve*: $a = (1\,2\,3)$ and $b = (1\,2)(3\,4)$. If one writes the numbers at the corners of a regular tetrahedron, both are rotations. There are twelve rotations. The number of shuffles generated by $a$ and $b$ is at most $12$, it is a multiple of $4$, and it is a multiple of $3$, because it contains the powers of $a$. So it is $12$.

*Twenty-four*: $a = (1\,2)$ and $b = (1\,2\,3\,4)$. They generate all shuffles.
:::

:::write memory proof | From memory
Let $p$ be a covering of $X$ by $E$ with $n$ sheets, $1 \le n < \infty$. Let $L$ be the set of all lists of the $n$ different points over one place, and let $q$ send a list to this place. Show that $q$ is a covering with $n!$ sheets. Show also that a loop at $x$ that has one closed lift to $L$ has only closed lifts to $L$.
+++ hint
Over a small set $U$ a list is an order of the $n$ sheets of $E$.
+++
$L$ is a part of the product $E^n$. Let $U$ be open and evenly covered by $p$, with the sheets $V_1, \dots, V_n$. A list over a point of $U$ has exactly one entry in each sheet. So there is exactly one order $\pi$ with $e_j \in V_{\pi(j)}$ for all $j$. Let $U_\pi$ be the set of the lists with the order $\pi$. It is $L \cap (V_{\pi(1)} \times \dots \times V_{\pi(n)})$, so it is open in $L$. The map $q$ from $U_\pi$ to $U$ is continuous and bijective. Its inverse sends a place to the list of the points over it in $V_{\pi(1)}, \dots, V_{\pi(n)}$, and this is continuous. The $n!$ sets $U_\pi$ are disjoint, and their union is $q^{-1}(U)$. So $U$ is evenly covered with $n!$ sheets.

The lift of a loop $\gamma$ from a list $(f_1, \dots, f_n)$ consists of the lifts of $\gamma$ to $E$ from $f_1, \dots, f_n$. If it is closed, all these lifts are closed. These are the lifts from *all* points over $x$. A lift from another list has the same points as entries, in another order. So it is closed too.
:::
