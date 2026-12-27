---
id: dev.top.built.orbit-space.when-orbits-stay-apart
title: When do the orbits of a group form a good space?
status: draft
commission: the tangent "what-orbits-form" of the inquiry "gluing-spaces" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.built.orbit-space.when-orbits-stay-apart/checks/
mathematics: dev.top.built.orbit-space.when-orbits-stay-apart/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Let us call two real numbers equal if they differ by a whole number. We have done this often: it is the time of day, and the numbers [become a circle][^clock].

[^clock]: A set of classes is *open* if the numbers in these classes form an open set of the line. The space of the classes is a *quotient* of the line. [How are points glued?](/read/dev.top.built.quotient-map.the-superfluous-point)

Now let us be a little more generous and call two numbers equal if they differ by a *fraction* $\frac mn$ of whole numbers, positive, negative or $0$. So $\sqrt 2$ is equal to $\sqrt 2 + \frac 12$ and to $\sqrt 2 - \frac{17}{100}$, but not to $0$. The numbers that are equal in this sense form a class. Which space do we get? There are very many classes, [more than one can list][^many]. So one might expect a rich space.

[^many]: Each class can be listed, because the fractions can. If the classes could be listed too, then all real numbers could be, and this is impossible.

Let $V$ be an open set of classes that is not empty. The numbers behind it form an open set of the line, so they contain some interval, perhaps a very short one. Now take any number $x$ whatsoever. Between any two different numbers there is a fraction. So we can add a suitable fraction to $x$ and move it into this interval. So the class of $x$ is in $V$. This holds for every $x$, so $V$ contains all classes.

There are only two open sets, the empty one and the whole. The space has more points than one can count, and it cannot tell any one of them from any other.

What went so well for whole numbers, and so badly for fractions? We shall call a space of classes *good* if any two of its points can be kept apart by open sets.

## Orbits

In both cases a group moves the points of the line. A number $g$ of the group moves $x$ to $x + g$, and two points are glued if one can be moved to the other. The class of $x$ is the [orbit][^orbit] of $x$.

[^orbit]: A group $G$ *acts* on $X$ if each $g$ moves each point $x$ to a point $gx$, so that $1x = x$ and $g(hx) = (gh)x$. The orbit of $x$ consists of all $gx$. Two orbits are equal or have no common point. [What is an arbitrary action made of?](/read/dev.grp.actions.decomposition-into-orbits.pieces)

Let $G$ be a group that acts on a space $X$ so that for each $g$ the map $x \mapsto gx$ is continuous. Write $X / G$ for the space of orbits, and $q$ for the map that sends each point to its orbit. A set of orbits is open if the points in these orbits form an open set of $X$.

:::aloud
$x \mapsto gx$ | x goes to g x
$X / G$ | X modulo G, or X over G
$\lbrace x, y \rbrace$ | the pair of x and y, in no order
:::

Gluing along a group has an advantage over gluing in general. Let $U$ be an open set of $X$. Which points lie in the orbits that meet $U$? All points $gu$ with $u$ in $U$. For each $g$ [the set $gU$][^moved] of these points is open. So their union is open. Hence $q(U)$ is an open set of orbits: the map $q$ carries open sets to open sets.

[^moved]: A point $x$ lies in $gU$ if and only if $g^{-1}x$ lies in $U$. The map $x \mapsto g^{-1}x$ is continuous, so $gU$ is open.

:::pause
The two ends of the interval $[0, 1]$ are glued, and nothing else. Does the map to the glued space carry open sets to open sets?
+++
No. The set of all $t$ with $0 \le t < \frac 12$ is open in $[0, 1]$. The points that lie in the same classes are these $t$ and also $1$, and that is not an open set. This gluing does not come from a group that acts on $[0, 1]$ by continuous maps.
:::

::drills count-orbits

## Pairs without an order

Here is a group with only two elements that makes an interesting space. Let $X$ be the plane, and let the group consist of $1$ and the exchange $(x, y) \mapsto (y, x)$. An orbit is a pair of numbers of which we have forgotten the order. We write $\lbrace x, y \rbrace$ for it, and allow $x = y$.

What does the space of these unordered pairs look like? Each orbit has exactly one member with $x \le y$. So we may [fold the plane][^fold] along the diagonal, and get a half plane with its border.

[^fold]: ![fold]
  Full dots have $x \le y$, and the hollow ones are their partners. The points $(x, y)$ and $(y, x)$ lie symmetrically to the diagonal. If one folds the plane there, each fits on the other. The pairs $\lbrace x, x \rbrace$ form the crease.

Let us check that this is a homeomorphism and not only a bijection. Send $(x, y)$ to (the smaller one, the larger one). The two numbers are $\frac{x + y - |x - y|}2$ and $\frac{x + y + |x - y|}2$, so this is continuous. It takes the same value on each orbit, so it gives a continuous map from the space of orbits to the half plane. The way back sends a point of the half plane to its orbit. It is continuous, because $q$ is.

The same space can be seen [in another way][^roots]. Two numbers without an order are the two roots of a polynomial,

$$(t - x)(t - y) = t^2 - (x + y)\,t + xy .$$

The numbers $x + y$ and $xy$ do not change when $x$ and $y$ are exchanged. And they determine the pair $\lbrace x, y \rbrace$, for a polynomial determines its roots.

[^roots]: The coefficients $x + y$ and $xy$ depend continuously on $x$ and $y$. The text shows the converse: the unordered pair of roots depends continuously on the coefficients.

:::pause
Which pairs of numbers $(s, p)$ are of the form $(x + y, xy)$ with real $x$ and $y$?
+++
Those with $s^2 \ge 4p$. For $s^2 - 4p = (x - y)^2 \ge 0$. And if $s^2 \ge 4p$, then the polynomial $t^2 - st + p$ has the roots $\frac{s \pm \sqrt{s^2 - 4p}}2$, which are real. This formula also shows that the smaller root and the larger root are continuous functions of $s$ and $p$.
:::

So $\lbrace x, y \rbrace \mapsto (x + y, xy)$ is a bijection from the space of unordered pairs to the region of all $(s, p)$ with $s^2 \ge 4p$. It is continuous, and so is the way back, by the formula for the roots. The half plane has been bent into the region below the parabola $4p = s^2$, with the parabola as its border.

::drills pairs

## When are orbits kept apart?

In the line and in the plane any two different points have open sets around them without a common point. Such a space is called a [Hausdorff space][^hausdorff]. The circle has this property, and so has the space of unordered pairs. For the shifts by fractions it is lost completely. When does it survive?

[^hausdorff]: In a Hausdorff space a sequence has at most one limit. [When are there enough opens to tell points apart?](/read/dev.top.separation.compact.enough-opens)

Take two different orbits, those of $x$ and $y$. We look for open sets $U$ around $x$ and $U'$ around $y$ such that no orbit meets both. Then $q(U)$ and $q(U')$ are open, since $q$ carries open sets to open sets, and they have no common point. That no orbit meets both means: there is no $u$ in $U$ and no $g$ with $gu$ in $U'$.

This is a statement about pairs of points. So let us look at the set of all pairs that lie in one orbit,

$$E = \lbrace (x, gx) : x \in X, \; g \in G \rbrace ,$$

[as a part of $X \times X$][^stripes]. We want around each point $(x, y)$ outside $E$ a rectangle $U \times U'$ that contains no point of $E$. The open rectangles are a base of $X \times X$. So this says that the complement of $E$ is open.

[^stripes]: ![stripes]
  The pairs of real numbers that differ by a whole number form lines at equal distances. The pairs that differ by a fraction form lines that come near to every point. Only a few of them are drawn.

:::atom top.built.orbit-space | The space of orbits
Let a group $G$ act on a space $X$ so that each map $x \mapsto gx$ is continuous.

1. The map $q : X \to X / G$ carries open sets to open sets.
2. $X / G$ is a Hausdorff space if and only if the set $E$ of all pairs $(x, gx)$ is closed in $X \times X$.
3. If $G$ is finite and $X$ is a Hausdorff space, then $X / G$ is a Hausdorff space.
:::

We have shown that $X / G$ is a Hausdorff space if $E$ is closed. Conversely, let $X / G$ be a Hausdorff space and $(x, y)$ a pair outside $E$. The orbits of $x$ and $y$ have open sets $V$ and $V'$ around them without a common orbit. The points in the orbits of $V$ and the points in the orbits of $V'$ form open sets of $X$, and their product contains $(x, y)$ and no point of $E$.

Now look at the lines again. For the shifts by whole numbers $E$ consists of the lines $y = x + n$. They keep their distance, and a point between two of them has room around it. For the shifts by fractions the lines $y = x + r$ come near to every point of the plane. But $(0, \sqrt 2)$ lies on none of them. So $E$ is not closed.

::live top-built/own-shifts

:::pause
It remains to show the third statement. Let $G$ be finite and $X$ a Hausdorff space. Why is $E$ closed?
+++
For each $g$ let $E_g$ be the set of all pairs $(x, gx)$. It is the graph of a continuous map to a Hausdorff space, and such a graph is closed: if $y \ne gx$, take open sets $U$ around $gx$ and $U'$ around $y$ without a common point; then the $(z, z')$ with $gz$ in $U$ and $z'$ in $U'$ form an open set around $(x, y)$, because $z \mapsto gz$ is continuous, and none of them lies in $E_g$. And $E$ is the union of the finitely many closed sets $E_g$.
:::

::drills hausdorff

## What a bad space still says

A space with only two open sets seems worthless. But it answers a question. Which continuous real functions on the line do not change if one adds a fraction to $x$? Such a function takes the same value at glued points. So it gives a continuous function on the space of orbits. Let $c$ be one of its values. The numbers different from $c$ form an open set of the line. So the orbits where the function does *not* have the value $c$ form an open set, and this is not the whole. So it is empty, and the function is constant.

We have used no $\varepsilon$ and no sequence. The space has told us the answer by having no open sets but the empty one and the whole.

The space of unordered pairs says more. A continuous real function on the plane that does not change when $x$ and $y$ are exchanged gives a continuous function on the space of these pairs, and so on the region $s^2 \ge 4p$. So it can be written as $h(x + y, xy)$ with exactly one continuous function $h$ on this region. For example, $|x - y| = \sqrt{s^2 - 4p}$ and $x^2 + y^2 = s^2 - 2p$.

:::note
*Functions that do not change.* The continuous functions on a space of orbits are the continuous functions on the old space that the group does not change. They need not tell all: for the shifts by fractions the real ones are the same as for a single point. Algebra asks this question with polynomials, topology with continuous functions.
:::

::drills invariant

:::write whole-proof proof | Shifts by fractions
Without looking back: glue two real numbers if their difference is a fraction. Prove that the glued space has only two open sets. Conclude that a continuous real function $f$ on the line with $f(x + r) = f(x)$ for all real $x$ and all fractions $r$ is constant. Then prove this again without the glued space, with sequences.
+++ hint
Between any two different real numbers there is a fraction.
+++ hint
For the second proof, find fractions that converge to a given number.
+++
Let $V$ be an open set of classes that is not empty. The numbers behind it form an open set of the line that is not empty, so they contain an open interval from $a$ to $b$ with $a < b$. Let $x$ be a real number. There is a fraction $r$ with $a - x < r < b - x$. Then $x + r$ lies between $a$ and $b$, so its class is in $V$, and this is the class of $x$. So $V$ contains all classes.

The function $f$ takes the same value at glued numbers, so it gives a continuous function $g$ on the glued space. Let $c = f(0)$. The classes at which $g$ is not equal to $c$ form an open set, which does not contain the class of $0$. So it is empty, and $f(x) = c$ for all $x$.

For the second proof let $x$ be a real number, and let $r_1, r_2, \dots$ be fractions that converge to $x$. Then $f(r_n) = f(0 + r_n) = f(0)$ for all $n$. Since $f$ is continuous, $f(x)$ is the limit of the $f(r_n)$. So $f(x) = f(0)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the classes are the orbits of a group that acts by continuous maps, then the map to the classes carries open sets to open sets.
- Whether orbits can be kept apart is a question about one set of pairs: is it closed?
- On a Hausdorff space a finite group does no harm. An infinite group may bring an orbit near to every point.
- A continuous function that a group does not change is a continuous function on the space of orbits. A space with few open sets has few of them.
:::

## Problems

:::write signs proof | Divide the line by the positive numbers
The positive real numbers form a group under multiplication. Let $g > 0$ move the real number $x$ to $gx$. How many orbits are there, and which sets of orbits are open? Draw an arrow from an orbit $a$ to an orbit $b$ if every open set of orbits that contains $a$ contains $b$. Which continuous real functions $f$ on the line satisfy $f(gx) = f(x)$ for all $g > 0$ and all $x$?
+++ hint
Which orbits lie near to $0$?
+++
There are three orbits: the negative numbers, the number $0$ alone, and the positive numbers. We call them $m$, $o$ and $p$. The sets $\varnothing$, $\lbrace m \rbrace$, $\lbrace p \rbrace$, $\lbrace m, p \rbrace$ and the whole are open, because the numbers in these orbits form open sets of the line. The sets $\lbrace o \rbrace$, $\lbrace m, o \rbrace$ and $\lbrace o, p \rbrace$ are not open: they contain $0$ and miss numbers as near to $0$ as one likes.

The only open set that contains $o$ is the whole. So there are arrows from $o$ to $m$ and from $o$ to $p$. There is no other arrow between different orbits, because $\lbrace m \rbrace$ and $\lbrace p \rbrace$ are open.

Only the constant functions. Such a function $f$ gives a continuous function on the space of orbits. The orbits at which its value is not $f(1)$ form an open set. If it contained $o$, it would be the whole, but it does not contain $p$. So $f(0) = f(1)$. In the same way $f(0) = f(-1)$. Since $f$ is constant on each orbit, it is constant.
:::

:::write two-steps proof | Steps of one and steps of the square root of two
Let $G$ be the group of all numbers $m + n\sqrt 2$ with integers $m$ and $n$. It acts on the line by shifts. Show that every open interval contains an element of $G$, and that the space of orbits has only two open sets. Conclude: a continuous real function on the line that repeats after $1$ and also after $\sqrt 2$ is constant.
+++ hint
How many of the numbers $n \sqrt 2$, moved into $[0, 1)$ by whole numbers, can keep a distance of at least $\frac 1k$ from each other?
+++
Let $k \ge 1$ be a whole number. For each $n = 0, 1, \dots, k$ there is an integer $m_n$ such that $x_n = n\sqrt 2 + m_n$ lies in $[0, 1)$. These are $k + 1$ numbers. Divide $[0, 1)$ into $k$ intervals of length $\frac 1k$. Two of the numbers, $x_n$ and $x_{n'}$ with $n \ne n'$, lie in the same one. Their difference $d$ is in $G$, it is smaller than $\frac 1k$ in absolute value, and it is not $0$, because $\sqrt 2$ is not a fraction. All multiples of $d$ by integers are in $G$. If an open interval is longer than $\frac 1k$, then one of these multiples lies in it. Since $k$ was arbitrary, each open interval contains an element of $G$.

Let $V$ be an open set of orbits that is not empty. The numbers in these orbits contain an open interval from $a$ to $b$. For each real $x$ there is an element $g$ of $G$ between $a - x$ and $b - x$. So $x + g$ lies in the interval, and the orbit of $x$ is in $V$.

A real function that repeats after $1$ and after $\sqrt 2$ does not change under $G$. If it is continuous, it gives a continuous function on the space of orbits. The orbits at which it does not have the value $f(0)$ form an open set that is not the whole. So it is empty, and $f$ is constant.
:::

:::write half-turn proof | Half a turn
Let the group with two elements act on the plane, where one of them moves $(x, y)$ to $(-x, -y)$. Show that the space of orbits is homeomorphic to the plane. You may use complex numbers, and that every bounded sequence in the plane has a subsequence that converges.
+++ hint
Find a continuous function of $z = x + iy$ that takes the same value exactly at $z$ and $-z$.
+++ hint
Show that this function carries closed sets to closed sets.
+++
Let $f(z) = z^2$. It is continuous. Every complex number has a square root, so $f$ is surjective. And $z^2 = v^2$ means $(z - v)(z + v) = 0$, so $f$ takes the same value exactly on the orbits $\lbrace z, -z \rbrace$. Hence $f$ gives a continuous bijection $h$ from the space of orbits to the plane.

Let $C$ be a closed subset of the plane, and let $z_1^2, z_2^2, \dots$ with $z_n$ in $C$ converge to $w$. Since $|z_n|^2 = |z_n^2|$ is bounded, so is the sequence $z_n$, and some subsequence converges to a number $z$. Since $C$ is closed, $z$ is in $C$, and $z^2 = w$. So $f(C)$ contains all limits of its sequences, and it is closed.

Now let $B$ be a closed set of orbits, and $C$ the set of the points in these orbits. It is closed, and $h(B) = f(C)$ is closed. So $h$ is a continuous bijection that carries closed sets to closed sets, and it is a homeomorphism.

A sheet of paper shows it: cut the plane along a line through the origin, keep one half, and glue the two halves of its border to each other. You get a cone that widens without end, and it can be projected straight down onto the whole plane.
:::
