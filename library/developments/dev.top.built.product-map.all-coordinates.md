---
id: dev.top.built.product-map.all-coordinates
title: How many coordinates may an open set restrict?
status: draft
commission: the reading "how-many-coordinates-at-once" of the inquiry "gluing-spaces" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.built.product-map.all-coordinates/checks/
mathematics: dev.top.built.product-map.all-coordinates/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Send a number $t$ to the endless list $(t, t, t, \dots)$. Nothing could be more harmless. If $t$ moves a little, each entry of the list moves a little.

Now somebody examines the lists. They allow the first entry an error of $1$, the second an error of $\frac 12$, the third an error of $\frac 13$, and so on. Every single condition leaves some room around $0$. Which numbers $t$ [pass the examination][^bars], if the correct list is $(0, 0, 0, \dots)$? We need $|t| < \frac 1n$ for all $n$. Only $t = 0$ is left.

[^bars]: ![bars]
  The entry number $n$ may differ from $0$ by less than $\frac 1n$. A list with the same number everywhere is a horizontal line. The dashed line passes three gates and misses the fourth. Only the line at height $0$ fits through all of them.

If we called this set of lists an open set, then our harmless map would not be continuous. For the numbers $t$ that it sends into this set would form the set $\lbrace 0 \rbrace$, and that is not open in the line.

So with infinitely many coordinates we have to be careful. How many of them may an open set restrict?

## Two coordinates

Begin with the plane. A point $(x, y)$ consists of two numbers, and near to it are the points whose first number is near $x$ and whose second is near $y$. So [open rectangles][^rectangles] should be open: all $(x, y)$ with $x$ in $U$ and $y$ in $V$, for open sets $U$ and $V$. We write $U \times V$ for this set.

[^rectangles]: ![rectangles]
  A disc is a union of open rectangles, although it is not a rectangle itself. Four are drawn, but it takes infinitely many. The set $U \times V$ is the part that the strip over $U$ and the strip beside $V$ have in common.

They are a [base][^base] of a topology, because they cover the plane and the intersection of two of them is one again. It is the usual topology of the plane. Around each point of an open rectangle there is room for a small disc, and around each point of an open disc there is room for a small rectangle.

[^base]: A *base* is a family of open sets such that every open set is a union of some of them. A family that covers the set and is closed under intersections of two members is a base of a topology. [How few open sets does one have to name?](/read/dev.top.nearness.base-criterion.a-few-sets)

Why is this the right topology? Because of what it says about maps into the plane. A map $f$ from a space $W$ to the plane consists of two functions, $f(w) = (f_1(w), f_2(w))$. Which points $w$ does $f$ send into $U \times V$? Those that $f_1$ sends into $U$ and $f_2$ into $V$. We write $f^{-1}(\dots)$ for the points that are sent into a set. So

$$f^{-1}(U \times V) = f_1^{-1}(U) \cap f_2^{-1}(V) .$$

If $f_1$ and $f_2$ are continuous, this is the intersection of two open sets, so it is open. Hence $f$ is continuous [as soon as both coordinates are][^wasreason]. We use this all the time. The walk $t \mapsto (\cos t, \sin t)$ is continuous because $\cos$ and $\sin$ are.

[^wasreason]: To see that a map is continuous, it is enough to test it on the members of a base. For $f$ sends a point into a union of sets exactly if it sends it into at least one of them.

## Infinitely many

Let us try the same with a family of spaces $X_i$, one for each $i$ in some set $I$ of names, finite or infinite. A point $x$ of the product is a family of points: for each $i$ it has a *coordinate* $x_i$ in $X_i$. In our example all $X_i$ are lines, the names are $1, 2, 3, \dots$, and the points are endless lists of numbers.

Which sets shall be open? Let $f$ be a map from a space $W$ into the product whose coordinates $f_i$ are all continuous. For open sets $U_i$, one in each $X_i$, we write $\prod_i U_i$ for the set of all $x$ with $x_i$ in $U_i$ for every $i$. We find as before

:::aloud
$U \times V$ | U times V
$\prod_i U_i$ | the product over i of the U i
$\bigcap_i f_i^{-1}(U_i)$ | the intersection over i of f i inverse of U i
:::

$$f^{-1}\Bigl(\prod_i U_i\Bigr) = \bigcap_i f_i^{-1}(U_i) .$$

On the right there is an intersection of open sets. For finitely many of them it is open. For infinitely many it need not be, and in the opening it was not. But there is a loophole. If $U_i$ is the *whole* space $X_i$, then $f_i^{-1}(U_i)$ is all of $W$, and it does not disturb the intersection. So we may allow infinitely many factors, if only finitely many of them restrict anything.

:::atom top.built.product | The product topology
Let $(X_i)$ be a family of spaces. The *product topology* on the set $\prod_i X_i$ of all families $x = (x_i)$ has as a base the sets $\prod_i U_i$, where each $U_i$ is open in $X_i$ and $U_i = X_i$ for all but finitely many $i$.
:::

They are a base, because the whole product is one of these sets, and the intersection of two of them is one again: two finite sets of restricted coordinates make a finite set.

::live top-built/own-gates

The map $p_i$ that sends each $x$ to its coordinate $x_i$ is called the $i$-th *projection*. It is continuous: $p_i^{-1}(U)$ is the set of all $x$ with $x_i$ in $U$, and this is a member of the base that restricts one coordinate. In fact we have allowed no more than necessary. If all projections are to be continuous, then all the sets $p_i^{-1}(U)$ have to be open, and with them their finite intersections, and these are the members of the base.

:::pause
Is the set of all lists of numbers whose entries are all positive open in the product?
+++
No. Every member of the base around the list $(1, 1, 1, \dots)$ restricts only finitely many entries. So it contains lists that have the entry $-1$ somewhere, far out. The set of all lists with *some* positive entry, however, is open. It is the union of the sets $p_n^{-1}(U)$, where $U$ is the set of positive numbers.
:::

::drills boxes

## Known by its coordinates

:::atom top.built.product-map | Maps into a product are families of maps
Let $P = \prod_i X_i$ carry the product topology. A map $f$ from a space $W$ to $P$ is continuous if and only if all its coordinates $f_i = p_i \circ f$ are continuous. And the product topology is the only topology on the set $P$ for which this holds for all spaces $W$ and all maps $f$.
:::

We have shown one direction. For the other, $f_i$ is $f$ followed by a projection, and both are continuous.

Why is it the only one? Suppose that two topologies on $P$ pass the test. Let $P_1$ and $P_2$ be the set $P$ with the first and with the second. Consider the map from $P_1$ to $P_2$ that moves nothing. Is it continuous? We ask the test for $P_2$: it is, if all its coordinates $p_i : P_1 \to X_i$ are continuous. And they are, by the test for $P_1$, applied to the map from $P_1$ to $P_1$ that moves nothing. This map is certainly continuous, so its coordinates are. So every open set of $P_2$ is open in $P_1$. Now exchange the two.

This is a remarkable proof. We never asked what the open sets look like. We asked only which maps are continuous. If you have read [how products are described by arrows][^arrows], you have met the same argument there.

[^arrows]: There a product of two objects is described by the maps into it, and any two things with this description can be exchanged for each other in exactly one way that respects the projections. [What does a product know of its factors?](/read/dev.cat.products.comparison.known-by-arrows)

:::note
*A universal property.* That is the name for such a description: a map into the thing is the same as some data that one understands, here one map for each $i$. The definition with finitely many coordinates looks arbitrary. The property does not, and it leaves no choice.
:::

## Coming near, one entry at a time

A sequence of points $x^{(1)}, x^{(2)}, \dots$ converges to $x$ if every open set around $x$ contains all $x^{(n)}$ from some $n$ on. What does this mean in the product? It is enough to look at the members of the base around $x$. Each restricts finitely many coordinates. If each coordinate converges, then for each of these finitely many there is an $n$ from which on it lies where it has to, and from the largest of these $n$ on all of them do. Conversely, let the sequence converge to $x$, and let $U$ be an open set around the coordinate $x_i$. Then $p_i^{-1}(U)$ is an open set around $x$, so from some $n$ on it contains $x^{(n)}$, and $U$ contains $x_i^{(n)}$.

> A sequence in a product converges to $x$ if and only if for each $i$ the coordinates $x_i^{(n)}$ converge to $x_i$.

This has a strange consequence. Take the lists that have [a single $1$, which moves to the right][^wandering]:

$$(1, 0, 0, 0, \dots), \quad (0, 1, 0, 0, \dots), \quad (0, 0, 1, 0, \dots), \quad \dots$$

[^wandering]: ![wandering]
  Row $n$ is the list number $n$. A full point is a $1$, an empty one a $0$. In each column there is only one full point, and then only empty ones. So each entry converges to $0$, although no row consists of zeros.

:::pause
Does this sequence of lists converge?
+++
Yes, to $(0, 0, 0, \dots)$. The entry number $i$ is $1$ only once, and from then on it is $0$. The $1$ never disappears, but it leaves every place that one is watching. It would not help to replace the $1$ by a larger number.
:::

This is the price, and also the use, of the product topology. It knows nothing about all coordinates at once. If a list lies in an open set, then finitely many of its entries already guarantee it.

::drills entries

## Maps out of a product

So maps *into* a product are easy. What about maps out of it? Let $f$ be a function of two numbers. If we hold $y$ fixed, we get a function of $x$, and if we hold $x$ fixed, a function of $y$. If all these functions are continuous, is $f$ continuous?

Let $f(x, y) = \dfrac{xy}{x^2 + y^2}$, and $f(0, 0) = 0$. For a fixed $y \ne 0$ this is a quotient of polynomials in $x$ whose denominator is never $0$. For $y = 0$ it is always $0$. So it is continuous in $x$, and in the same way in $y$.

But walk to the origin [along the diagonal][^rose]. There $f(t, t) = \frac 12$ for every $t \ne 0$, and at the origin the value jumps to $0$. So $f$ is not continuous.

[^rose]: ![rose]
  The values of $f$ on some lines through the origin, without the origin itself. On each line $f$ is constant. All these values come together at one point.

What has happened? If one coordinate is fixed, one sees the plane along two lines through each point, a horizontal one and a vertical one. An open set around the point contains much more than what lies on this cross.

## Shadows

The projection of the plane to its first axis throws a set to its shadow. Is the shadow of an open set open? If $U \times V$ is an open rectangle and not empty, its shadow is $U$. Every open set is a union of open rectangles, and the shadow of a union is the union of the shadows. So yes. The same argument works for every product and each of its projections.

:::pause
Is the shadow of a closed set closed? Try the set of all $(x, y)$ with $xy = 1$.
+++
Not always. [This set][^shadow] is closed, because $(x, y) \mapsto xy$ is continuous and $\lbrace 1 \rbrace$ is closed. Its shadow consists of all $x \ne 0$, since above $x$ there is the point $(x, \frac 1x)$, and above $0$ there is none. And this shadow is not closed: every interval around $0$ meets it, but $0$ is not in it.
:::

[^shadow]: ![shadow]
  The set of all $(x, y)$ with $xy = 1$, and below it its shadow, drawn on a copy of the first axis. Only $0$ is missing.

The points $(\frac 1n, n)$ belong to the set, and their shadows run to $0$. The points themselves run away upwards. Had the set been held in a strip $|y| \le c$, this could not have happened. The difference between a factor that lets points escape and one that does not will become a whole subject, under the name *compact*.

::drills out

:::write whole-proof proof | The test for maps into a product
Let $P = \prod_i X_i$ carry the product topology, and let $f : W \to P$ be a map whose coordinates $f_i : W \to X_i$ are all continuous. Prove that $f$ is continuous. Say where you use that only finitely many coordinates are restricted. Then find a map from the line into the endless lists of real numbers, other than $t \mapsto (t, t, t, \dots)$, that shows what goes wrong otherwise.
+++ hint
It is enough to look at the members of the base.
+++
Let $B = \prod_i U_i$ be a member of the base, with $U_i$ open in $X_i$ and $U_i = X_i$ for all $i$ except $i_1, \dots, i_k$. A point $w$ is sent into $B$ if and only if $f_i(w)$ is in $U_i$ for all $i$. For the $i$ with $U_i = X_i$ this is always so. Hence
$$f^{-1}(B) = f_{i_1}^{-1}(U_{i_1}) \cap \dots \cap f_{i_k}^{-1}(U_{i_k}) .$$
(If no coordinate is restricted, this is all of $W$.) These are finitely many open sets, so their intersection is open. This is where it was used. Every open set $V$ of $P$ is a union of members $B$ of the base, and $f^{-1}(V)$ is the union of the sets $f^{-1}(B)$. So $f$ is continuous.

If all products of open sets were open, then the set of all lists $x$ with $|x_n| < \frac 1n$ for all $n$ would be open, and also the set of all $x$ with $|x_n| < 1$ for all $n$. The map $t \mapsto (t, 2t, 3t, \dots)$ has continuous coordinates. It sends $t$ into the second set only if $|t| < \frac 1n$ for all $n$, so only if $t = 0$. And $\lbrace 0 \rbrace$ is not open in the line.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Around each of its points, an open set of a product contains a set that is given by conditions on finitely many coordinates. This is a consequence, and not a taste: maps into a product are to be tested by their coordinates.
- If one knows which maps into a set are continuous, one knows its topology.
- In a product things converge entry by entry. Nothing is said about all entries at once.
- A map out of a product can be continuous in each variable and still not be continuous.
- Projections carry open sets to open sets. The shadow of a closed set need not be closed.
:::

## Problems

:::write graph proof | The graph as a space
Let $f : X \to Y$ be a map between spaces, and let $G$ be the set of all pairs $(x, f(x))$, as a part of $X \times Y$. Show that $f$ is continuous if and only if $x \mapsto (x, f(x))$ is a homeomorphism from $X$ to $G$. Suppose that any two different points of $Y$ have open sets around them, one each, without a common point, and that $f$ is continuous. Show that $G$ is closed. Is a function from the line to the line with a closed graph always continuous?
+++ hint
The way back from $G$ to $X$ is a projection.
+++ hint
For the last question take the picture of the shadow, and add one point.
+++
Let $g(x) = (x, f(x))$. This is a bijection from $X$ to $G$, and its inverse is the restriction of the projection to $X$, so the inverse is always continuous. Hence $g$ is a homeomorphism if and only if it is continuous. A map into a part is tested in the whole, and a map into a product by its coordinates. The coordinates of $g$ are $x \mapsto x$ and $f$. So $g$ is continuous if and only if $f$ is.

Let $(x, y)$ be a point that is not in $G$. Then $y \ne f(x)$. Choose open sets $V$ around $f(x)$ and $V'$ around $y$ without a common point. The set $f^{-1}(V) \times V'$ is open and contains $(x, y)$. If it contained a point $(z, f(z))$, then $f(z)$ would be in $V$ and in $V'$. So the complement of $G$ is open.

No. Let $f(x) = \frac 1x$ for $x \ne 0$ and $f(0) = 0$. Its graph is the union of the closed set of all $(x, y)$ with $xy = 1$ and the point $(0, 0)$, so it is closed. But $f$ is not continuous at $0$, since $f(\frac 1n) = n$ does not converge to $0$.
:::

:::write diagonal proof | Where two maps agree
Let $X$ be a space, and let $D$ be the set of all pairs $(x, x)$ in $X \times X$. Show that $D$ is closed if and only if any two different points of $X$ have open sets around them, one each, without a common point. Suppose that this holds. Show that for continuous maps $f, g : W \to X$ the set of all $w$ with $f(w) = g(w)$ is closed.
+++ hint
When does a rectangle $U \times V$ contain no point of $D$?
+++
A rectangle $U \times V$ contains the pair $(z, z)$ if and only if $z$ lies in $U$ and in $V$. So it contains no point of $D$ if and only if $U$ and $V$ have no common point.

The set $D$ is closed if and only if its complement is open. This means that around each $(x, y)$ with $x \ne y$ there is an open rectangle $U \times V$ that contains no point of $D$. So it means that there are open sets $U$ around $x$ and $V$ around $y$ without a common point.

The map $h : W \to X \times X$ with $h(w) = (f(w), g(w))$ is continuous, because its coordinates are. The points $w$ with $f(w) = g(w)$ form the set $h^{-1}(D)$. If $D$ is closed, then so is this set.
:::

:::write distance proof | A distance for endless lists
For endless lists $x$ and $y$ of real numbers let $m_n$ be the smaller one of the numbers $|x_n - y_n|$ and $\frac 1n$, and let $d(x, y)$ be the largest of the numbers $m_1, m_2, m_3, \dots$ Show that there is a largest one, and that $d$ is a distance that gives the product topology.
+++ hint
How many of the numbers $m_n$ can be greater than a given $r > 0$?
+++ hint
Which coordinates does the condition $d(x, y) < r$ restrict?
+++
If all $m_n$ are $0$, the largest is $0$. Otherwise some $m_k > 0$. Since $m_n \le \frac 1n$, only finitely many $m_n$ are at least $m_k$, and the largest of these is the largest of all.

We have $d(x, y) = 0$ if and only if all $m_n$ are $0$, so if and only if $x = y$. And $d(x, y) = d(y, x)$. For the triangle inequality let $x, y, z$ be lists. For each $n$ the smaller one of $|x_n - z_n|$ and $\frac 1n$ is at most the smaller one of $|x_n - y_n|$ and $\frac 1n$ plus the smaller one of $|y_n - z_n|$ and $\frac 1n$. This is clear if one of these two is $\frac 1n$, and otherwise it is the triangle inequality for numbers. So it is at most $d(x, y) + d(y, z)$, for each $n$.

Let $r > 0$. The condition $d(x, y) < r$ says that $m_n < r$ for all $n$. If $\frac 1n < r$, this always holds. For the finitely many other $n$ it says that $|x_n - y_n| < r$, since $\frac 1n < r$ is false for them. So a ball around $x$ is a member of the base: it restricts finitely many entries, each to an open interval. Conversely, let $B$ be a member of the base that contains $x$. It restricts finitely many entries. Choose $r > 0$ such that for each restricted entry $n$ we have $r \le \frac 1n$ and all numbers with a distance less than $r$ from $x_n$ are allowed. If $d(x, y) < r$, then $|x_n - y_n| < r$ for these $n$, so $y$ is in $B$. So the two topologies have the same open sets.
:::
