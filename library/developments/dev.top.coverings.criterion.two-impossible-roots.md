---
id: dev.top.coverings.criterion.two-impossible-roots
title: What does a loop do to the points above it?
status: draft
commission: the reading "what-loop-does-to-sheets" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.coverings.criterion.two-impossible-roots/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Take [the segment from $-2$ to $2$][^cut] out of the complex plane. For which of the three functions
$$z - 2, \qquad z + 2, \qquad z^2 - 4$$
can one choose a square root at every place that is left, so that the choice never jumps?

[^cut]: ![cut]
  The plane without the segment, and a walk around it. At the beginning both $z - 2$ and $z + 2$ are positive. The right arrow shows the direction of their two positive roots, and the left arrow the direction of both roots after one round.

For $z - 2$ walk once around the segment. The number $z - 2$ turns once around $0$. Its root turns half as fast, and it comes back [with the other sign](/read/dev.top.functions.partition.hats). For $z + 2$ it is the same. *Neither has a root.* And $z^2 - 4$ is their product.

:::write guess line | If the first two are impossible
Can the product have a root? Say why, or try to find one.
:::

## Two signs

Walk once around the segment and carry both roots along. Both come back with the other sign. So their product comes back with the sign $(-1)(-1) = 1$. *Two impossibilities do not add up. They cancel.*

::live top-coverings/two-roots

For the straight segment there is even a formula:
$$(z + 2) \sqrt{\frac{z - 2}{z + 2}}.$$

:::pause
The usual square root is continuous on the plane without the numbers $\le 0$. Why does the formula never jump outside the segment?
+++
When is $\frac{z - 2}{z + 2} = r$ with a real $r \le 0$? Then $z = 2 \, \frac{1 + r}{1 - r}$. This is real. And $z + 2 = \frac{4}{1 - r} > 0$ and $2 - z = \frac{-4r}{1 - r} \ge 0$, so $-2 < z \le 2$. So outside the segment the quotient is never one of the forbidden numbers. The square of the formula is $(z + 2)^2 \, \frac{z - 2}{z + 2} = z^2 - 4$.
:::

Now bend the segment into [a zigzag][^zigzag] from $-2$ to $2$. Parts of the old segment now belong to the plane again. If one crosses them, the formula jumps to the other sign. Is there still a root?

[^zigzag]: ![zigzag]
  Another cut from $-2$ to $2$. The plane without it is in one piece.

We answer this by looking at *all* loops at once. This also works for a curved cut.

## A loop shuffles the points above it

Let $p$ be a covering from $E$ to $X$, and $x$ a point below. A loop $\gamma$ at $x$ [can be lifted](/read/dev.top.coverings.homotopy-lifting.ant-and-shadow) from each point $e$ over $x$. The lift ends over $x$ again, *but perhaps at another point*. Write $e \cdot \gamma$ for this end. If $\gamma$ is deformed with fixed ends, the end above does not change. So it depends only on the class $[\gamma]$.

If one runs first through $\gamma$ and then through $\delta$, one gets first to $e \cdot \gamma$, and from there to $(e \cdot \gamma) \cdot \delta$. We read products of loops from left to right. *So loops act from the right.* This action is called the *monodromy* of the covering.

You have seen this [with three roots and two nails](/read/dev.top.turns.two-nails.picture-on-two-nails): the solutions of $z^3 - 3z = w$ are the points over $w$, and each of the two loops exchanges two of them.

:::atom top.coverings.fibre-action | Loops permute the points of a fibre
Let $p$ from $E$ to $X$ be a covering, and let $x$ be a point of $X$.

(a) The classes of loops at $x$ act on the points over $x$ from the right: $(e \cdot g) \cdot h = e \cdot (gh)$.

(b) Let $e$ be a point over $x$. The homomorphism $p_*$ from $\pi_1(E, e)$ to $\pi_1(X, x)$ is injective. Its image $H$ consists of the classes $g$ with $e \cdot g = e$.

(c) Let $e$ be a point over $x$, and let any two points of $E$ be joined by a path. Then loops lead from each point over $x$ to every other. The points over $x$ correspond to the cosets $Hg$, and their number is the index of $H$. If $X$ is connected, this is the number of sheets.
:::

:::pause
Which loops below have a *closed* lift from $e$? Why is this part (b)?
+++
Exactly those whose class $g$ has $e \cdot g = e$. The lift is then a loop at $e$, and its image is the loop below. Conversely each loop at $e$ has an image whose lift from $e$ is closed, namely this loop. So the classes $g$ with $e \cdot g = e$ are the image of $p_*$. That $p_*$ is injective says: if the image of a loop can be pulled to a point, one can lift the deformation, and so the loop itself can be pulled to a point.
:::

For (c) a path above from $e$ to $e'$ has a shadow, and this is a loop that leads from $e$ to $e'$. Two loops $g$ and $g'$ lead from $e$ to the same point exactly if $Hg = Hg'$. This is [the counting of an orbit](/read/dev.grp.actions.orbit-map.fibres-are-cosets).

::drills shuffle

## When can a map be lifted?

A square root of $f$ is a lift. For let $f$ be a continuous complex function without zeros on a space $Y$, and let $p(u) = u^2$. A continuous $g$ with $g^2 = f$ is exactly a lift of $f$ over $p$. So we ask in general: *when does a continuous map $f$ from $Y$ to $X$ have a lift to $E$?*

Let us try. Prescribe the value $e$ at one place $y$, over $f(y)$. Let any two points of $Y$ be joined by a path. To find the value at another place $z$, walk from $y$ to $z$. The image of this walk under $f$ is a path below. Lift it from $e$, and take the end as the value at $z$.

:::pause
What can go wrong?
+++
*Two walks from $y$ to $z$ may give two ends.* Go to $z$ on the one walk and back on the other. This is a loop in $Y$, and its image is a loop in $X$. Both ends agree exactly if the lift of this loop from $e$ is closed.
:::

So for every loop $\alpha$ at $y$ in $Y$ the lift of $f \circ \alpha$ from $e$ has to be closed. In the language of groups: the image of $\pi_1(Y, y)$ under $f_*$ has to lie in $H$. *If this holds, the value at $z$ is well defined.* It remains to see that it depends continuously on $z$. For this one needs that near $z$ [short walks are enough][^local].

[^local]: A space is *locally path connected* if every neighbourhood of a point contains an open neighbourhood of it in which any two points are joined by a path. Open sets in the plane have this property. It is used only here, for the continuity: nearby places are reached by a short walk, during which the lift stays in one sheet.

:::atom top.coverings.criterion | The criterion
Let $p$ from $E$ to $X$ be a covering, $p(e) = x$. Let $Y$ be path connected and locally path connected, and let $f$ from $Y$ to $X$ be continuous with $f(y) = x$. There is a lift of $f$ with the value $e$ at $y$ exactly if
$$f_* \, \pi_1(Y, y) \subseteq p_* \, \pi_1(E, e).$$
There is at most one. If $Y$ is simply connected, there is always one.
:::

## Roots and logarithms

For $p(u) = u^n$ a loop below turns $k$ times around $0$, and its lift turns $\frac kn$ times. So the lift is closed exactly if $n$ divides $k$. For the exponential function, $p(u) = e^u$, the lift climbs by $2 \pi i k$, and it is closed only if $k = 0$.

:::atom top.sheets.roots-and-logarithms | Count the turns along every loop
Let $Y$ be path connected and locally path connected, and let $f$ be a continuous complex function on $Y$ without zeros.

(a) There is a continuous $g$ with $g^n = f$ exactly if, for every loop $\alpha$ in $Y$, the number of turns of $f \circ \alpha$ around $0$ is divisible by $n$. Here $n \ge 1$.

(b) There is a continuous $g$ with $e^g = f$ exactly if this number is $0$ for every loop.

(c) If $Y$ is simply connected, $f$ has a continuous logarithm and continuous roots of every order.

(d) On the plane without the segment from $-2$ to $2$ the function $z^2 - 4$ has a continuous square root, and $z - 2$ and $z + 2$ have none.
:::

*Now the zigzag.* Let $\alpha$ be a loop that does not touch the cut. Count how often it turns around a point $c$ of the cut, and [move $c$ along the cut][^move] from $-2$ to $2$. The number depends continuously on $c$, for $\alpha$ never meets $c$. It is whole, so it does not change. *So $\alpha$ turns equally often around both ends of the cut*, say $k$ times. For $z^2 - 4 = (z - 2)(z + 2)$ the turns are added, and $2k$ is even. So there is a root. The form of the cut did not matter, only that it leads from $-2$ to $2$. (The theorem is quoted for a plane without the cut that is in one piece.)

[^move]: ![move]
  A loop around the cut. Seen from each point of the cut it makes the same number of turns.

:::note
*What is this root good for?* If $g$ is a continuous root of $z^2 - 4$, let $u = \frac{z + g}2$. Then $\frac1u = \frac{z - g}2$, so $u + \frac1u = z$. Outside the cut this equation can be solved without a jump.
:::

:::recall guess
The product has a root, for every cut that joins $-2$ and $2$ and leaves the plane in one piece. Did you ask about one walk, or about all loops? One walk shows that a root is impossible, if it comes back with the other sign. That there is a root needs a formula, or a reason that holds for all loops. Here they are easy to survey.
:::

::drills choose-a-root

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A loop below permutes the points above it, and this depends only on its class. Loops act from the right.
- The classes of the loops at $x$ with a closed lift from $e$ form a subgroup $H$, the image of $p_*$. If the space above is path connected, its index is the number of points over $x$.
- To lift a continuous map $f$ on a path connected and locally path connected space, choose a place $y$ and a point $e$ over $f(y)$, and follow walks. It works exactly if for every loop $\alpha$ at $y$ the lift of $f \circ \alpha$ from $e$ is closed.
- Let $f$ be a continuous complex function without zeros on a path connected and locally path connected space. It has a continuous $n$-th root exactly if its turns along every loop are divisible by $n$, and a continuous logarithm exactly if they are $0$.
- Two functions without a root may have a product with a root.
:::

## Problems

:::write circle-equation proof | Is every solution of $p^2 + q^2 = 1$ a cosine and a sine?
For a complex number $g$ let $\cos g = \frac{e^{ig} + e^{-ig}}2$ and $\sin g = \frac{e^{ig} - e^{-ig}}{2i}$. Let $Y$ be path connected and locally path connected, and let $p$ and $q$ be continuous complex functions on $Y$ with $p^2 + q^2 = 1$.

(a) Let $Y$ be simply connected. Show that there is a continuous $g$ with $p = \cos g$ and $q = \sin g$.

(b) Find $p$ and $q$ on the circle for which there is no such $g$.

(c) For general $Y$ say by numbers of turns when there is such a $g$.
+++ hint
Factorise $p^2 + q^2$.
+++
Let $h = p + iq$. Then $(p + iq)(p - iq) = 1$, so $h$ has no zero, and $p - iq = \frac1h$.

*There is such a $g$ exactly if $h$ has a continuous logarithm.* If $g$ exists, $h = \cos g + i \sin g = e^{ig}$. Conversely let $h = e^l$ with a continuous $l$, and let $g = -il$. Then $p + iq = e^{ig}$ and $p - iq = e^{-ig}$. Adding and subtracting gives $p = \cos g$ and $q = \sin g$.

(c) So by the theorem there is such a $g$ exactly if $p + iq$ makes no turns around $0$ along any loop in $Y$.

(a) If $Y$ is simply connected, there is always a logarithm.

(b) On the circle let $p(z)$ be the real part and $q(z)$ the imaginary part of $z$. Then $h(z) = z$, and along the circle it makes one turn. So there is no $g$.
:::

:::write memory proof | From memory
Let $p$ from $E$ to $X$ be a covering with $p(e) = x$. Let $Y$ be path connected and locally path connected, $f$ a continuous map from $Y$ to $X$ with $f(y) = x$, and suppose that for every loop $\alpha$ at $y$ the lift of $f \circ \alpha$ from $e$ is closed. Construct a lift of $f$ and prove that it is continuous.
+++ hint
The value at $z$ is the end of a lifted walk.
+++
*The construction.* For $z \in Y$ choose a path $\alpha$ from $y$ to $z$, and let $\tilde f(z)$ be the end of the lift of $f \circ \alpha$ from $e$. Let $\beta$ be another path from $y$ to $z$. The loop that runs through $\alpha$ and back along $\beta$ has an image whose lift from $e$ is closed. The first half of this lift is the lift of $f \circ \alpha$. The second half, run backwards, begins at $e$ and is a lift of $f \circ \beta$. Both halves meet at one point. So both walks give the same end. We have $p(\tilde f(z)) = f(z)$, and $\tilde f(y) = e$ with the path that stands still.

*Continuity at $z$.* Let $U$ be an evenly covered open set around $f(z)$, and let $V$ be the sheet that contains $\tilde f(z)$. As $Y$ is locally path connected and $f$ is continuous, there is an open neighbourhood $N$ of $z$ with $f(N) \subseteq U$ in which any two points are joined by a path. For $z' \in N$ walk first to $z$ and then in $N$ to $z'$. The image of the second part lies in $U$, and its lift from $\tilde f(z)$ stays in $V$, because following the path by the inverse of $p$ on $V$ gives such a lift, and there is only one. So $\tilde f(z')$ is the point of $V$ over $f(z')$. On $N$ the map $\tilde f$ is $f$ followed by the inverse of $p$ on $V$, and this is continuous.
:::

:::write roots-of-products proof | Which products have a root?
Let $a_1, \dots, a_m$ be different complex numbers with $m \ge 1$, and let $Y$ be the plane without a closed disc $D$ that contains all of them.

(a) For which $n \ge 1$ has $f(z) = (z - a_1) \cdots (z - a_m)$ a continuous $n$-th root on $Y$?

(b) Now take out only the points $a_1, \dots, a_m$ themselves. For which $n$ has $f$ a continuous $n$-th root on the rest?

(c) Has $z^2 - 4$ a continuous logarithm on the plane without the segment from $-2$ to $2$?
+++ hint
Which loops are there in $Y$? The plane without a disc can be pulled to a circle.
+++
(a) Let $\alpha$ be a loop in $Y$. Moving a point inside $D$ does not change how often $\alpha$ turns around it, so $\alpha$ turns equally often, say $k$ times, around all $a_j$. So $f \circ \alpha$ turns $mk$ times around $0$. For a large circle $k = 1$. So $mk$ is divisible by $n$ for all loops exactly if $n$ divides $m$. The set $Y$ is path connected and locally path connected, so by the theorem there is a root *exactly if $n$ divides $m$*.

(b) A small circle around $a_1$ turns once around $a_1$ and not at all around the others. So $f$ makes one turn along it, and $n$ must divide $1$. So there is a root *only for $n = 1$*.

(c) No. Along a large circle $z^2 - 4$ makes two turns. For a logarithm it would have to be $0$.
:::
