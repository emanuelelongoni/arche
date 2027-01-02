---
id: dev.top.turns.two-nails.picture-on-two-nails
title: Does it matter which loop comes first?
status: draft
commission: the reading "does-order-matter" of the inquiry "loops-first" in docs/proposals/levels
mathematics: dev.top.turns.two-nails.picture-on-two-nails/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

A picture hangs on two nails. Its cord runs once around the first nail, once around the second, then back around the first and back around the second. In short, $a \, b \, a^{-1} b^{-1}$.

Pull out the second nail. What is left is $a \, a^{-1}$, and [the picture falls][^fall]. In the same way it falls if one pulls out the first. In all, the cord goes around each nail *zero* times.

[^fall]: ![cord]
  The cord on its two nails. For the real cord, let each later part lie in front of the earlier ones, and keep this order. Then it does not meet itself while it slips off.

Does it come off while both nails are there?

:::write guess line | Will it come off?
Try it with a string and two fingers of a friend. What do you believe, and how would you convince somebody who says "you have not tried long enough"?
:::

Let us even allow the cord to pass through itself. This only makes it easier to come off. Then the question is about [loops up to deformation](/read/dev.top.loops.group.forget-the-timetable). Let $X$ be the complex plane without the points $2$ and $-2$, the nails. Let $a$ be the loop at $0$ that runs once around $2$, counterclockwise on a circle of radius $2$, and $b$ the one around $-2$. The cord comes off exactly if $a b a^{-1} b^{-1}$ is homotopic to standing still. This means that *$ab$ and $ba$ are homotopic*.

## Counting turns does not help

Around each nail the cord makes zero turns. On a circle this would be enough: average the angle with a constant one. With one nail this works too, if one averages the distance as well. Here there are two angles, one for each nail. One can average both. *But not every pair of angles belongs to a point of the plane.* The averages are two numbers, and there may be no place from which the nails are seen at these angles.

:::atom top.turns.false-zero-winding | Is it true?
"If a loop makes zero turns around each of finitely many points, it can be pulled to a point in the plane without these points."
:::

So the numbers of turns cannot decide. They would be the same for $ab$ and for $ba$.

## Where the order does not matter

There are spaces in which the cord comes off. On a torus a point *is* a pair of angles, and one may average both. There is a more general reason, and it is a picture of a square.

Let $G$ be a [*topological group*](/read/dev.top.connected.group.small-steps): a space that is also a group, such that product and inverse are continuous. Examples are the circle, the torus, and the invertible matrices. Let $\alpha$ and $\beta$ be loops at the neutral element $1$. For each point $(s, t)$ of the square take
$$F(s, t) = \alpha(s) \, \beta(t).$$
On the lower side, where $t = 0$, one sees $\alpha$. On the right side one sees $\beta$. On the left side it is $\beta$, and above $\alpha$.

:::pause
What does this say about $\alpha \cdot \beta$ and $\beta \cdot \alpha$?
+++
The way "below, then right" gives $\alpha \cdot \beta$. The way "left, then above" gives $\beta \cdot \alpha$. In the square both ways are homotopic, since one can average them. *The square is filled*, because $F$ is defined on all of it. So $\alpha \cdot \beta$ and $\beta \cdot \alpha$ are homotopic.
:::

:::atom top.loops.topological-group | In a topological group the order does not matter
Let $G$ be a topological group. Then $\pi_1(G, 1)$ is commutative. The loop $\alpha \cdot \beta$ is homotopic to $s \mapsto \alpha(s) \beta(s)$.
:::

[Around two nails][^squares] we also have the border of such a square: $a$ below and above, $b$ on the left and on the right. But nothing seems to fill it.

[^squares]: ![squares]
  Below and above the one loop, on the left and on the right the other. In a group the square is filled. Around two nails it seems to have a hole.

::drills fill-the-square

## A witness that notices the order

"Nothing seems to fill it" is not a proof. We need *a witness* that sees a difference between $ab$ and $ba$, and that is not deceived by any deformation. Which things do we know whose order matters? *Shuffles.* If one first exchanges the first two of three cards and then the last two, the result is not the same as the other way round.

So let the loops shuffle something. For each point $w$ of the plane take the three roots of
$$z^3 - 3z = w.$$
When $w$ moves, the roots move. When do two of them meet? Then $z^3 - 3z - w$ has a double root, so its derivative $3z^2 - 3$ is $0$ there. This gives $z = 1$ with $w = -2$, or $z = -1$ with $w = 2$. *Two roots meet only if $w$ is at a nail.* As long as $w$ stays in $X$, there are three different roots.

:::atom top.turns.follow-roots | Roots can be followed
Let $w$ move in $X$ along a path, and let $z_0$ be a root for its first point. There is exactly one continuous way to follow this root along the path. The same holds for a continuous map from the square to $X$ in place of a path.
:::

The proof is [the one for the angle](/read/dev.top.loops.degree-homotopy.four-bearings) once more: take steps so short that the roots move only a little compared with their distances, and go to the nearest root each time.

Begin at $w = 0$. The roots are $0$, $\sqrt 3$ and $-\sqrt 3$. Let $w$ run through a loop at $0$. At the end the three roots are again $0$, $\sqrt 3$, $-\sqrt 3$, *but perhaps they have changed places*.

::live top-loops/nails

**Along $a$ the roots $0$ and $-\sqrt 3$ change places, and $\sqrt 3$ returns.** Here is why, [without a computer][^walk].

[^walk]: ![walk]
  The walks of the three roots along the loop around $2$. None of them crosses the line, and the two on the left are mirror images of each other.

*A line that no root crosses.* On the loop $a$ the real part of $w$ is never negative. But for $z = 1 + iy$ the real part of $z^3 - 3z$ is $-2 - 3y^2$, which is negative. So no root ever crosses the line of all $z$ with real part $1$. The root that begins at $\sqrt 3$ stays to the right of it, and it comes back to $\sqrt 3$.

*A mirror.* Half way we have $w = 4$. There only one real root exists, and it is greater than $2$. So it lies to the right of the line, and it is the place of the root that began at $\sqrt 3$. The other two, $c$ and $\overline c$, are mirror images. The root that begins at $0$ is at one of them, say at $c$, and the one that begins at $-\sqrt 3$ is at $\overline c$. The second half of the loop $a$ is the mirror image of the first half, run backwards. So from $c$ on, the first root runs [through the mirror image][^mirror] of the way on which the other one came, backwards. It ends at $-\sqrt 3$. The other one ends at the place that is left, $0$.

[^mirror]: If $z$ is a root for $w$, then $\overline z$ is a root for $\overline w$. And there is only one way to follow a root.

:::pause
What do the roots do along $b$, the loop around $-2$?
+++
$b$ is the loop $a$ with the opposite sign, and if $z$ is a root for $w$, then $-z$ is a root for $-w$. So everything happens with opposite signs: $0$ and $\sqrt 3$ change places, and $-\sqrt 3$ returns.
:::

## The verdict

Follow the root $\sqrt 3$ along $a \, b \, a^{-1} b^{-1}$. After $a$ it is at $\sqrt 3$. After $b$ it is at $0$. After $a^{-1}$ it is at $-\sqrt 3$. Along $b^{-1}$ it moves, but it returns to $-\sqrt 3$. *It does not come back.*

Suppose that the cord could be pulled off. Then there would be a homotopy $H$ from the cord to standing still at $0$, a map from the square to $X$. Follow the root $\sqrt 3$ on the whole square. On three sides, left, above and right, $H$ is $0$. There the root cannot move, for it would have to jump from one of the three numbers to another. So at the right lower corner it is still $\sqrt 3$. But the lower side is the cord, and we have seen that along the cord it goes to $-\sqrt 3$. This is a contradiction.

:::atom top.turns.two-nails | The picture hangs
The loop $a \, b \, a^{-1} b^{-1}$ can be pulled to a point in the plane without $2$, and in the plane without $-2$, but not in the plane without both. So the group of the plane without two points is not commutative. And this plane is not homeomorphic to any topological group.
:::

The product $a \, b \, a^{-1} b^{-1}$ is called the *commutator* of $a$ and $b$. It is the neutral element exactly if $ab = ba$. In fact no word in $a$ and $b$ can be pulled to a point, unless it can be cancelled letter by letter: they generate a *free group*. We do not prove this here. The plane without two points [can be pulled to a figure eight][^eight] whose two loops are $a$ and $b$, and for such nets the proof is in the next link. [How many loops does a net of wires have?](/read/dev.top.coverings.graph-free.spider-on-a-cube)

[^eight]: Take the two circles of radius $2$ around $2$ and $-2$. Move the points inside each circle radially to the circle. Move the points outside with $|x| \le 4$ straight up or down to the circle, on the same side of the real axis, and all points with $x > 4$ or $x < -4$ straight to $4$ or $-4$. These rules agree at the borders, the points of the circles stay, and nobody crosses a nail. So a loop on the two circles that can be pulled to a point in $X$ can also be pulled to a point on the circles.

*No number of attempts was needed.* One witness is enough, if no deformation can deceive it.

:::recall guess
The picture hangs. To somebody who asks you to go on trying you can now show three roots and a calculation with four steps. It speaks about all attempts at once.
:::

:::note
*If the beginning may move*, $b$ and $a \, b \, a^{-1}$ are the same loop, for they are conjugate. With a fixed beginning they are not. Along $b$ the roots $0$ and $\sqrt 3$ change places, and along $a \, b \, a^{-1}$ the roots $\sqrt 3$ and $-\sqrt 3$.
:::

## What the witness overlooks

Along $a \, a$ the exchange is made twice, and all roots are back. So this witness sees nothing. But $a \, a$ goes twice around the nail at $2$, and the number of turns notices it. *Two witnesses see more than one.* And both together still overlook the loop $a^2 \, b \, a^{-2} b^{-1}$. It makes no turns in all, and it moves no root in the end. That it is caught too needs a finer witness.

::drills ask-the-roots

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a topological group any two loops at the neutral element commute, because the products $\alpha(s) \beta(t)$ fill a square.
- Around two nails the order matters. The cord $a \, b \, a^{-1} b^{-1}$ makes zero turns around each nail, and still it holds.
- To show that something is impossible, find a witness that no deformation can deceive. Here these are the three roots of a cubic equation.
- The two loops exchange different pairs of roots, and the order of these exchanges matters.
- Each witness overlooks something: the numbers of turns the order, and the roots two rounds of $a$ or two rounds of $b$.
:::

## Problems

:::write two-witnesses proof | What each witness overlooks
Let $X$ be the plane without $2$ and $-2$, with the loops $a$ and $b$ at $0$. For each loop at $0$ follow the three roots of $z^3 - 3z = w$ that begin at $0$, $\sqrt 3$, $-\sqrt 3$. Their ends are a permutation of these three numbers.

(a) Show that homotopic loops give the same permutation. Which permutations occur?

(b) Show that $a \cdot a$ moves no root in the end, and still is not homotopic to standing still.

(c) Show that $a \cdot b \cdot a$ and $b \cdot a \cdot b$ give the same permutation. Are they homotopic?

(d) Let $f(w)$ consist of the directions of $w - 2$ and of $w + 2$. This is a map from $X$ to the torus $S^1 \times S^1$. Show that $f$ sends the cord $a \, b \, a^{-1} b^{-1}$ to a loop that can be pulled to a point in the torus. What has been lost on the way?
+++ hint
For (a), follow a root on the square of the homotopy.
+++ hint
For (b) and (c), count the turns around $2$.
+++
(a) Let $H$ be a homotopy with fixed ends, and follow a root $z_0$ on the whole square. On the left and on the right side $H$ is $0$, so there the root stands still. On the left it is $z_0$. So on the right it is the same root for both loops. The loop $a$ exchanges $0$ and $-\sqrt 3$, and $b$ exchanges $0$ and $\sqrt 3$. A product of loops gives one permutation after the other. Two such exchanges generate all six permutations.

(b) The exchange made twice moves nothing. Around $2$ the loop $a$ turns once, so $a \cdot a$ turns twice. A loop that is homotopic to standing still in $X$ makes no turns around $2$.

(c) We say where each root is after each letter. Along $a \cdot b \cdot a$ the root $0$ is at $-\sqrt 3$, again at $-\sqrt 3$, and at $0$. The root $\sqrt 3$ is at $\sqrt 3$, at $0$, and at $-\sqrt 3$. So $-\sqrt 3$ ends at $\sqrt 3$. Along $b \cdot a \cdot b$ the root $0$ is at $\sqrt 3$, again at $\sqrt 3$, and at $0$. The root $\sqrt 3$ is at $0$, at $-\sqrt 3$, and again at $-\sqrt 3$. This is the same permutation. But around $2$ the first loop turns twice and the second one once, for $b$ makes no turns around $2$. So they are not homotopic.

(d) The torus is a topological group, so its loops at $1$ commute. The group at another point is isomorphic, so it is commutative too. So the image of $a \, b \, a^{-1} b^{-1}$ is the neutral element there. The homomorphism $f_*$ sends an element that is not neutral to the neutral one. It keeps the numbers of turns and loses the order.
:::

:::write memory proof | From memory
Let $G$ be a topological group with the neutral element $1$. Prove that $\pi_1(G, 1)$ is commutative. Then explain why the plane without two points is not homeomorphic to a topological group. You may use that its group is not commutative.
+++ hint
Look at $\alpha(s) \beta(t)$ on the square.
+++
Let $\alpha$ and $\beta$ be loops at $1$, and $F(s, t) = \alpha(s) \beta(t)$. This is continuous, since the product of $G$ is. Because $\alpha$ and $\beta$ are $1$ at both ends, $F(s, 0) = F(s, 1) = \alpha(s)$ and $F(0, t) = F(1, t) = \beta(t)$. In the square let $\rho$ be the path from $(0, 0)$ along the lower side to $(1, 0)$ and then up to $(1, 1)$, and $\rho'$ the path up to $(0, 1)$ and then along the upper side. As the square is convex, $(1 - t) \rho + t \rho'$ is a homotopy with fixed ends in the square. Follow it by $F$. Then $F \circ \rho = \alpha \cdot \beta$ and $F \circ \rho' = \beta \cdot \alpha$ are homotopic with fixed ends.

If $X$, the plane without two points, were homeomorphic to a topological group $G$, then $\pi_1(X, x)$ would be isomorphic to $\pi_1(G, 1)$ for the point $x$ that belongs to $1$, so it would be commutative. Any two points of $X$ are joined by a path, so the groups at all points are isomorphic. But the group of $X$ is not commutative.
:::

:::write three-nails proof | A cord on three nails
(a) Let $a$, $b$, $c$ be loops at one point. Each runs once around its own nail, inside a disc that contains neither of the other two nails. Find a product of these loops and their inverses that can be pulled off as soon as *any one* of the three nails is taken out. Why does the picture fall?

(b) Your product has the property for three nails. Describe how one goes on to four nails.

(c) Count the letters in your products. How does the number grow with the number of nails?
+++ hint
For two nails the answer has the form $x \, y \, x^{-1} y^{-1}$. What could $x$ be for three nails?
+++
(a) Let $x = a \, b \, a^{-1} b^{-1}$ and take $x \, c \, x^{-1} c^{-1}$. If the nail of $a$ or of $b$ is taken out, $x$ can be pulled to a point, and $c \, c^{-1}$ is left. If the nail of $c$ is taken out, $c$ can be pulled to a point, and $x \, x^{-1}$ is left.

(b) Choose the loops for all $n + 1$ nails together, all at one common point. Each runs once around its own nail, inside a disc that contains none of the other nails. Let $y$ be the product for $n$ nails, made of the first $n$ loops, and let $d$ be the last loop. Take $y \, d \, y^{-1} d^{-1}$. If one of the first $n$ nails is taken out, its loop can be pulled to a point inside its disc, where the new nail is not either. So $y$ disappears as before. If the new one is taken out, $d$ disappears.

(c) For two nails there are $4$ letters. If there are $L$ letters for $n$ nails, there are $2L + 2$ for $n + 1$. So the numbers are $4, 10, 22, 46, \dots$, that is $3 \cdot 2^{n - 1} - 2$. (From four nails on one can do it with fewer letters: divide the nails into two groups, as nearly equal as possible, and take the products of both groups for $x$ and $y$. For four nails this gives $2 (4 + 4) = 16$ letters in place of $22$.)

That the picture really hangs as long as all nails are there, needs a witness again. This is not shown here.
:::
