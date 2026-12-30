---
id: dev.grp.root-systems.rank-two.whole-number-game
title: Which mirrors can meet if whole numbers must stay whole?
status: draft
commission: the reading "which-mirrors-can-meet" of the inquiry "reflections" in docs/proposals/levels
mathematics: dev.grp.root-systems.rank-two.whole-number-game/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Choose two whole numbers $p, q \ge 0$. Begin with a pair $(x,y)$, first with $(1,0)$ and later also with $(0,1)$, and do two steps by turns, as often as you like:

- replace $y$ by $px - y$,
- replace $x$ by $qy - x$.

With $p = q = 1$ one gets $(1,0)$, $(1,1)$, $(0,1)$, $(0,-1)$, $(-1,-1)$, $(-1,0)$ and then $(1,0)$ again.

:::write guess line | When does the game return?
For which $p$ and $q$ does it return from both beginnings, so that from then on everything repeats? Write down a guess after some trials.
:::

::live grp-mirrors/game

## Why some games return

Each of the two steps undoes itself if one does it twice at once. Two steps together are a matrix. Do first the one that changes $y$ and then the one that changes $x$:
$$M = \begin{pmatrix} pq-1 & -q \\ p & -1 \end{pmatrix} .$$

:::pause
Check the first row. Then find the determinant and the trace of $M$.
+++
The new $y$ is $px - y$, and the new $x$ is $q(px-y) - x = (pq-1)x - qy$. The determinant is $-(pq-1) + pq = 1$, and the trace is $pq - 2$.
:::

By the theorem of [Cayley and Hamilton](/atom/lin.charpoly.cayley-hamilton) $M^2 = (pq-2)M - I$. So if neither number is $0$, only the product $pq$ matters. From both beginnings the game repeats after $2k$ steps exactly if $M^k = I$, for a matrix that fixes $(1,0)$ and $(0,1)$ is the identity.

:::write returns proof | One, two, three
Show that the game repeats from both beginnings after $4$, $6$, $8$, $12$ steps, and not earlier, if $p = q = 0$, $pq = 1$, $pq = 2$, $pq = 3$.
+++ hint
For $pq = 1$ one has $M^2 = -M - I$. Multiply by $M$.
+++
For $p = q = 0$ one has $M = -I$, so $M^2 = I$, which is $4$ steps.

For $pq = 1$: $M^2 = -M - I$, so $M^3 = -M^2 - M = I$, which is $6$ steps.

For $pq = 2$: $M^2 = -I$, so $M^4 = I$, which is $8$ steps.

For $pq = 3$: $M^2 = M - I$, so $M^3 = M^2 - M = -I$ and $M^6 = I$, which is $12$ steps.

In each case no smaller power is $I$. For $pq = 1$ neither $M$ nor $M^2 = M^{-1}$ is $I$. In the other cases $M^2$, $M^4 = -M$ and similar powers with smaller exponents are different from $I$: for $pq = 2$ one has $M^2 = -I$, so $M$, $M^2$, $M^3 = -M$ are not $I$, and for $pq = 3$ the powers $M, M^2 = M - I, -I, -M, -M^2$ are not $I$ either, since $M$ is no multiple of $I$.
:::

:::write never proof | Never
Show that for $pq \ge 4$ the game never returns to $(1,0)$ after an even number of steps. Show also that it fails to return from at least one of the two beginnings if exactly one of $p$, $q$ is $0$.
+++ hint
For $pq \ge 4$ look only at the first number $x_k$ after $k$ double steps. It satisfies $x_{k+1} = (pq-2)x_k - x_{k-1}$.
+++
Let $pq \ge 4$, and let $x_k$ be the first number of $M^k(1,0)$. Then $x_0 = 1$, $x_1 = pq - 1 \ge 3$ and, as $M^{k+1} = (pq-2)M^k - M^{k-1}$, $x_{k+1} = (pq-2)x_k - x_{k-1}$. We show that $x_0 < x_1 < x_2 < \cdots$, with all numbers positive. If $0 < x_{k-1} < x_k$, then
$$x_{k+1} \ge 2x_k - x_{k-1} = x_k + (x_k - x_{k-1}) > x_k .$$
So $x_k$ is never $1$ again, and no power of $M$ is $I$.

If exactly one of $p$, $q$ is $0$, then the trace is $-2$, and $M = -I + N$, where $N \ne 0$ has only one entry beside the diagonal, $p$ or $-q$, and $N^2 = 0$. So $M^k = \pm(I - kN)$, and for $k \ge 1$ this is not $I$. So at least one beginning does not come back. For $p = 0$ the pair $(1,0)$ does come back, after $4$ steps, because $M(1,0) = (-1,0)$. But $(0,1)$ never does. *That one vector returns says little about the matrix.*
:::

:::recall guess
The game returns from both beginnings exactly if $p = q = 0$ or $pq$ is $1$, $2$ or $3$. *Four numbers and no more*, although nothing in the rules seems to forbid $pq = 5$.
:::

::drills play

## The mirrors behind the game

Let $\alpha$ and $\beta$ be two arrows in the plane, not on one line, and let $s_\alpha$ and $s_\beta$ be the reflections that turn them round. The reflection $s_\beta$ changes $\alpha$ only by a multiple of $\beta$, and $s_\alpha$ changes $\beta$ only by a multiple of $\alpha$:
$$s_\beta(\alpha) = \alpha + p\,\beta, \qquad s_\alpha(\beta) = \beta + q\,\alpha .$$

:::pause
Calculate $s_\beta(x\alpha + y\beta)$ and $s_\alpha(x\alpha + y\beta)$ in the coordinates $x$, $y$.
+++
$s_\beta(x\alpha + y\beta) = x\alpha + (px - y)\beta$ and $s_\alpha(x\alpha+y\beta) = (qy - x)\alpha + y\beta$. *These are the two steps of the game.*
:::

If $p$ and $q$ are whole numbers, the images of $\alpha$ and $\beta$ have whole coordinates, and we have the game. If the reflections generate a finite group, some power of $M$ is $I$, and the game returns. What do $p$ and $q$ mean for the mirrors?

:::write angle proof | From numbers to an angle
Let $\theta$ be the angle between $\alpha$ and $\beta$. Show that $pq = 4\cos^2\theta$, and that $\frac{|\beta|^2}{|\alpha|^2} = \frac qp$ if $p, q \neq 0$.
+++ hint
$s_\beta(\alpha) = \alpha - \frac{2(\alpha,\beta)}{(\beta,\beta)}\beta$.
+++
The formula gives $p = -\frac{2(\alpha,\beta)}{(\beta,\beta)}$ and $q = -\frac{2(\alpha,\beta)}{(\alpha,\alpha)}$. The product is
$$pq = \frac{4(\alpha,\beta)^2}{|\alpha|^2|\beta|^2} = 4\cos^2\theta ,$$
and the quotient is $\frac qp = \frac{(\beta,\beta)}{(\alpha,\alpha)}$.
:::

*Each of the two numbers depends on the lengths, but their product depends only on the angle.* As the arrows are not on one line, $\cos^2\theta < 1$, so $pq < 4$. Here the four cases come back, now for a reason that one can see:

| $pq$ | $\theta$ if $p,q \ge 0$ | angle of the mirrors | $\frac{\lvert\beta\rvert^2}{\lvert\alpha\rvert^2}$ for $p \le q$ |
|---|---|---|---|
| $0$ | $90^\circ$ | $90^\circ$ | any |
| $1$ | $120^\circ$ | $60^\circ$ | $1$ |
| $2$ | $135^\circ$ | $45^\circ$ | $2$ |
| $3$ | $150^\circ$ | $30^\circ$ | $3$ |

:::pause no
Five mirrors through one point stand at equal angles of $36^\circ$. They belong to a finite group. Can one choose two arrows orthogonal to two of them so that $p$ and $q$ are whole numbers different from $0$?
+++
No. The angle of two different ones of these mirrors is $36^\circ$ or $72^\circ$, up to $180^\circ$. But $4\cos^2 36^\circ = \frac{3+\sqrt5}2$ and $4\cos^2 72^\circ = \frac{3-\sqrt5}2$ are not whole numbers. No choice of lengths helps, since the lengths cancel in the product.
:::

:::atom grp.root-systems.false-angle | Any angle
"For every angle between $0^\circ$ and $180^\circ$ there are two arrows with this angle for which the numbers $p$ and $q$ are whole."

No. Only $30^\circ$, $45^\circ$, $60^\circ$, $90^\circ$, $120^\circ$, $135^\circ$ and $150^\circ$ are possible.
:::

The numbers $30$, $45$, $60$, $90$ remind one of the turns that [a lattice in the plane](/read/dev.grp.reflections.crystal.five-arrows) allows. The reason is the same: a matrix with whole entries has a whole trace. Here the trace is $4\cos^2\theta - 2 = 2\cos2\theta$, and $s_\alpha s_\beta$ is a turn by $2\theta$.

## What the game leaves behind

Collect all pairs that appear, from both beginnings $(1,0)$ and $(0,1)$. They are the coordinates of a finite set of arrows that every one of its own reflections keeps.

:::atom grp.root-systems.system | Root systems
A *root system* in a Euclidean space $E$ is a finite set $\Phi$ of vectors different from $0$ that spans $E$, such that for all $\alpha$, $\beta$ in $\Phi$

- the reflection $s_\alpha(\beta) = \beta - n\,\alpha$ is in $\Phi$ again,
- the number $n = \frac{2(\beta,\alpha)}{(\alpha,\alpha)}$ is whole,
- the only multiples of $\alpha$ in $\Phi$ are $\alpha$ and $-\alpha$.
:::

:::write twelve proof | Twelve arrows
Let $p = 1$ and $q = 3$. Find all arrows that the game leaves behind, from both beginnings. How many short ones and how many long ones are there?
+++ hint
From $(0,1)$ begin with the step that changes $x$.
+++
From $(1,0)$ one gets $(1,1)$, $(2,1)$, $(2,1)$, $(1,1)$, $(1,0)$, $(-1,0)$ and so on. These are $\pm(1,0)$, $\pm(1,1)$, $\pm(2,1)$. From $(0,1)$, with the other step first, one gets $(3,1)$, $(3,2)$, $(3,2)$, $(3,1)$, $(0,1)$, $(0,-1)$ and so on. These are $\pm(0,1)$, $\pm(3,1)$, $\pm(3,2)$. So there are twelve arrows.
Reflections keep lengths. So the short ones $\pm\alpha$, $\pm(\alpha+\beta)$, $\pm(2\alpha+\beta)$ are as long as $\alpha$, and the long ones $\pm\beta$, $\pm(3\alpha+\beta)$, $\pm(3\alpha+2\beta)$ as long as $\beta$, and $|\beta|^2 = 3|\alpha|^2$.
:::

The table of angles gives [four figures][^four].

[^four]: ![four]
  The root systems $A_1 \times A_1$, $A_2$, $B_2$ and $G_2$. Their mirrors cut the plane into $4$, $6$, $8$ and $12$ rooms.

:::atom grp.root-systems.rank-two | Four figures in the plane
Every root system that spans a plane is isomorphic to exactly one of the systems $A_1 \times A_1$, $A_2$, $B_2$, $G_2$. They have $4$, $6$, $8$ and $12$ roots.
:::

:::write four-proof proof | Why there are no others
Show that a root system in the plane is one of the four. You may use that a finite group of mirrors has a room, and that the arrows on the walls of a room generate all roots by reflections.
+++ hint
Which angle do the two arrows on the walls of a room form?
+++
Let $\Phi$ be a root system in the plane and $W$ the group of its reflections. It permutes the finite set $\Phi$, which spans the plane, so it is finite. The lines orthogonal to the roots are mirrors, and there are no others. For $W$ is generated by the reflections in these lines and permutes them and the pieces between them, and [the walk that is folded](/read/dev.grp.reflections.simple-roots.ten-candles) shows that only $e$ keeps a piece. A reflection in another line would fix a point of a piece, so it would keep this piece. As $\Phi$ spans the plane, there are at least two mirrors, and a room has two walls. Let $\alpha$ and $\beta$ be the roots on these walls that point into the room, with $|\alpha| \le |\beta|$. Their angle is at least $90^\circ$. So $p, q \ge 0$, these numbers are whole, and by the table $(p,q)$ is $(0,0)$, $(1,1)$, $(1,2)$ or $(1,3)$. Every root is carried by the reflections in the two walls to $\pm\alpha$ or $\pm\beta$, so $\Phi$ is exactly what the game leaves behind, and $(p,q)$ determines it up to isomorphism. The four cases have $4$, $6$, $8$ and $12$ roots, so they are different.
:::

::drills figures

## A table of whole numbers

With more than two walls one plays the game with each pair of them. The numbers that belong to all pairs form a table, the *Cartan matrix*. Its entries are $2$ on the diagonal, and $-p$ and $-q$ elsewhere.

:::atom grp.root-systems.cartan-matrix | The table knows everything
Two root systems with the same Cartan matrix are isomorphic.
:::

The idea is the game itself: *begin with the arrows on the walls and reflect until nothing new appears.* For this one needs only the table. The mirrors alone do not know so much. The arrows of $B_3$ are $\pm e_i$ and $\pm e_i \pm e_j$, those of $C_3$ are $\pm2e_i$ and $\pm e_i\pm e_j$. Both have the nine mirrors of the cube. But $B_3$ has $6$ short roots and $C_3$ has $12$. What one can find from the mirrors alone is their number, and [which element turns all of them over](/read/dev.grp.root-systems.longest.inside-out).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two reflections, written in the coordinates of their own arrows, are two steps with numbers $p$ and $q$. The product $pq = 4\cos^2\theta$ does not depend on the lengths.
- If $p$ and $q$ are whole, only $pq = 0, 1, 2, 3$ is possible. So the mirrors form $90^\circ$, $60^\circ$, $45^\circ$ or $30^\circ$.
- A root system is a finite set of arrows that its own reflections keep, with whole numbers. In the plane there are four.
- A table of whole numbers for the walls of one room determines all roots.
:::

:::write from-memory proof | Four angles, from memory
Let $\alpha$, $\beta$ be two vectors of a root system that are not on one line. Show without looking back that the angle between their mirrors is $30^\circ$, $45^\circ$, $60^\circ$ or $90^\circ$.
+++ hint
Multiply the two whole numbers.
+++
The numbers $\frac{2(\alpha,\beta)}{(\beta,\beta)}$ and $\frac{2(\alpha,\beta)}{(\alpha,\alpha)}$ are whole. Their product is $4\cos^2\theta$, where $\theta$ is the angle of the vectors. It is a whole number, at least $0$, and smaller than $4$, since the vectors are not on one line. So $\cos^2\theta$ is $0$, $\frac14$, $\frac12$ or $\frac34$, and $|\cos\theta|$ is $0$, $\frac12$, $\frac{\sqrt2}2$ or $\frac{\sqrt3}2$. The angle between the mirrors is $\theta$ or $180^\circ - \theta$, whichever is at most $90^\circ$. So it is $90^\circ$, $60^\circ$, $45^\circ$ or $30^\circ$.
:::

## Problems

:::write difference proof | Sum or difference
Let $\alpha \neq \pm\beta$ be in a root system $\Phi$. Show: if $(\alpha,\beta) > 0$, then $\alpha - \beta$ is a root, and if $(\alpha,\beta) < 0$, then $\alpha + \beta$ is a root.
+++ hint
One of the two whole numbers is $1$ or $-1$.
+++
Let $(\alpha,\beta) > 0$. Both numbers $n = \frac{2(\alpha,\beta)}{(\beta,\beta)}$ and $n' = \frac{2(\alpha,\beta)}{(\alpha,\alpha)}$ are positive and whole. The vectors are not on one line, because the only multiples of $\alpha$ in $\Phi$ are $\pm\alpha$. So $nn' \le 3$, and one of them is $1$. If $n = 1$, then $s_\beta(\alpha) = \alpha - \beta$ is a root. If $n' = 1$, then $s_\alpha(\beta) = \beta - \alpha$ is a root, and with it $\alpha - \beta = -(\beta - \alpha)$, since $s_\gamma(\gamma) = -\gamma$.

If $(\alpha,\beta) < 0$, apply this to $\alpha$ and $-\beta$.
:::

:::write two-lengths proof | How many lengths?
Let $\Phi$ be a root system, and suppose that any two of its roots can be joined by a chain of roots in which neighbours are not orthogonal. Show that the roots of $\Phi$ have at most two different lengths.
+++ hint
First let $\alpha$ and $\beta$ be any two roots. Show that some image of $\beta$ under the group of reflections is not orthogonal to $\alpha$.
+++ hint
Then only the quotients $1$, $2$, $3$ and their inverses are possible. What if three lengths appear?
+++
Let $\alpha$ and $\beta$ be roots, joined by a chain $\alpha = \gamma_0, \gamma_1, \ldots, \gamma_k = \beta$ that is as short as possible among all chains from $\alpha$ to an image $w\beta$ under the group. Suppose $k \ge 2$. Then $(\gamma_0,\gamma_2) = 0$, because otherwise one could leave out $\gamma_1$. Apply the reflection of $\gamma_1$ to $\gamma_2$: $\gamma_2' = \gamma_2 - n\gamma_1$ with $n \neq 0$, so $(\gamma_0,\gamma_2') = -n(\gamma_0,\gamma_1) \neq 0$. If one applies this reflection to $\gamma_3, \ldots, \gamma_k$ too, then $\gamma_0, \gamma_2', \ldots, \gamma_k'$ is a shorter chain to an image of $\beta$. This is impossible. So $k \le 1$, and some image of $\beta$ is not orthogonal to $\alpha$, or is $\alpha$ itself. It has the same length as $\beta$. By the table $\frac{|\beta|^2}{|\alpha|^2}$ is $1$, $2$, $3$, $\frac12$ or $\frac13$.

Suppose there are three lengths, with squares $a < b < c$. Then $\frac ba$ and $\frac ca$ are $2$ and $3$, so $\frac cb = \frac32$. This is not in the list.
:::

:::write lattice proof | A lattice that stays
Let $\Phi$ be a root system in the plane with $\alpha$, $\beta$ on the walls of a room. Show that all its reflections keep the set of all $x\alpha + y\beta$ with whole $x$ and $y$. Which turns does the group contain in the four cases?
+++
The reflections $s_\alpha$ and $s_\beta$ act on the coordinates by the two steps of the game, and these make whole numbers from whole numbers. Each step undoes itself, so the set is kept and not only mapped into itself. All other reflections are products of these two.

The product $s_\alpha s_\beta$ is a turn by twice the angle of the mirrors, so by $180^\circ$, $120^\circ$, $90^\circ$ or $60^\circ$. The turns in the group are its powers. So there are $2$, $3$, $4$ or $6$ turns, with the identity among them.
:::
