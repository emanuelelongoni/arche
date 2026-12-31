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

In each case no smaller power is $I$. For $p = q = 0$ the only smaller one is $M = -I$. In the other cases $M$ is no multiple of $I$, for $p$ and $q$ are not $0$. For $pq = 1$ the smaller powers are $M$ and $M^2 = -M - I$. For $pq = 2$ they are $M$, $-I$ and $-M$. For $pq = 3$ they are $M$, $M - I$, $-I$, $-M$ and $I - M$. None of these is $I$. And an odd number of steps cannot bring both beginnings back: each step has the determinant $-1$, so an odd number of them has it too and is not the identity.
:::

:::write never proof | Never
Show that for $pq \ge 4$ the game never returns to $(1,0)$ after an even number of steps. Show also that it fails to return from at least one of the two beginnings if exactly one of $p$, $q$ is $0$.
+++ hint
For $pq \ge 4$ look only at the first number $x_k$ after $k$ double steps. It satisfies $x_{k+1} = (pq-2)x_k - x_{k-1}$.
+++
Let $pq \ge 4$, and let $x_k$ be the first number of $M^k(1,0)$. Then $x_0 = 1$, $x_1 = pq - 1 \ge 3$ and, as $M^{k+1} = (pq-2)M^k - M^{k-1}$, $x_{k+1} = (pq-2)x_k - x_{k-1}$. We show that $x_0 < x_1 < x_2 < \cdots$, with all numbers positive. If $0 < x_{k-1} < x_k$, then
$$x_{k+1} \ge 2x_k - x_{k-1} = x_k + (x_k - x_{k-1}) > x_k .$$
So $x_k$ is never $1$ again, and no power of $M$ is $I$.

If exactly one of $p$, $q$ is $0$, then the trace is $-2$, and $M = -I + N$, where $N \ne 0$ has only one entry beside the diagonal, $p$ or $-q$, and $N^2 = 0$. So $M^k = (-1)^k(I - kN)$. For $p = 0$ this gives $M^k(0,1) = (-1)^k(kq, 1)$, so $(0,1)$ never comes back after an even number of steps. The pair $(1,0)$ does come back, after $4$ steps, because $M(1,0) = (-1,0)$. For $q = 0$ it gives $M^k(1,0) = (-1)^k(1, -kp)$, so $(1,0)$ never comes back after an even number of steps. And for a return of the game it must also be the turn of the same step as at the beginning, so the number of steps has to be even. *That one vector returns says little about the matrix.*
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

If $p$ and $q$ are whole numbers, the images of $\alpha$ and $\beta$ have whole coordinates, and if both are at least $0$, we have the game. If one is negative, the other is too, and one takes $-\alpha$ in place of $\alpha$. If the reflections generate a finite group, some power of $M$ is $I$, and the game returns. What do $p$ and $q$ mean for the mirrors?

:::write angle proof | From numbers to an angle
Let $\theta$ be the angle between $\alpha$ and $\beta$. Show that $pq = 4\cos^2\theta$, and that $\frac{|\beta|^2}{|\alpha|^2} = \frac qp$ if $p, q \neq 0$.
+++ hint
$s_\beta(\alpha) = \alpha - \frac{2(\alpha,\beta)}{(\beta,\beta)}\beta$.
+++
The formula gives $p = -\frac{2(\alpha,\beta)}{(\beta,\beta)}$ and $q = -\frac{2(\alpha,\beta)}{(\alpha,\alpha)}$. The product is
$$pq = \frac{4(\alpha,\beta)^2}{|\alpha|^2|\beta|^2} = 4\cos^2\theta ,$$
and the quotient is $\frac qp = \frac{(\beta,\beta)}{(\alpha,\alpha)}$.
:::

*If the arrows are not orthogonal, each of the two numbers depends on the lengths, but their product depends only on the angle.* At a right angle both are $0$ for all lengths. As the arrows are not on one line, $\cos^2\theta < 1$, so $pq < 4$. Now suppose that $p$ and $q$ are both whole numbers. Then $pq$ is $0$, $1$, $2$ or $3$, and if $0 < p \le q$, only the pairs $(1,1)$, $(1,2)$ and $(1,3)$ are possible. So the four cases come back, now for a reason that one can see:

| $pq$ | $\theta$ if $p,q \ge 0$ | angle of the mirrors | $\frac{\lvert\beta\rvert^2}{\lvert\alpha\rvert^2}$ for $0 \le p \le q$ |
|---|---|---|---|
| $0$ | $90^\circ$ | $90^\circ$ | any |
| $1$ | $120^\circ$ | $60^\circ$ | $1$ |
| $2$ | $135^\circ$ | $45^\circ$ | $2$ |
| $3$ | $150^\circ$ | $30^\circ$ | $3$ |

:::pause no
Five mirrors through one point stand at equal angles of $36^\circ$. They belong to a finite group. Can one choose two arrows orthogonal to two of them so that $p$ and $q$ are whole numbers different from $0$?
+++
No. The angle of two different ones of these mirrors is $36^\circ$ or $72^\circ$, up to $180^\circ$. But $36^\circ$ lies between $30^\circ$ and $45^\circ$, so $4\cos^2 36^\circ$ lies strictly between $2$ and $3$. And $72^\circ$ lies between $60^\circ$ and $90^\circ$, so $4\cos^2 72^\circ$ lies strictly between $0$ and $1$. Neither is a whole number. No choice of lengths helps, since the lengths cancel in the product.
:::

:::atom grp.root-systems.false-angle | Any angle
"For every angle between $0^\circ$ and $180^\circ$ there are two arrows with this angle for which the numbers $p$ and $q$ are whole."

No. Only $30^\circ$, $45^\circ$, $60^\circ$, $90^\circ$, $120^\circ$, $135^\circ$ and $150^\circ$ are possible.
:::

The numbers $30$, $45$, $60$, $90$ remind one of the turns that [a lattice in the plane](/read/dev.grp.reflections.crystal.five-arrows) allows. The reason is the same: a matrix with whole entries has a whole trace. Here the trace is $4\cos^2\theta - 2 = 2\cos2\theta$, and $s_\alpha s_\beta$ is a turn by $2\theta$ in one of the two directions.

## What the game leaves behind

Let the game return from both beginnings, and let $\alpha$ and $\beta$ be two arrows that belong to it. Collect all pairs that appear, from $(1,0)$ and from $(0,1)$. *They are the coordinates of a finite set of arrows that every one of its own reflections keeps.*

Why? Let $W$ be the group that $s_\alpha$ and $s_\beta$ generate. In a product of the two, equal neighbours cancel, so each element of $W$ is a product in which they alternate. If $s_\beta$ acts first, this is the game. If $s_\alpha$ acts first, it is the game run backwards. For each step undoes itself, and the last step before the return was $s_\alpha$. Backwards one meets the same pairs. So the set consists of all $w\alpha$ and $w\beta$ with $w$ in $W$, and $W$ keeps it. And the reflection that belongs to the arrow $w\alpha$ is $w s_\alpha w^{-1}$, so it is in $W$.

:::atom grp.root-systems.system | Root systems
A *root system* in a Euclidean space $E$ of positive dimension is a finite set $\Phi$ of vectors different from $0$ that spans $E$, such that for all $\alpha$, $\beta$ in $\Phi$

- the reflection $s_\alpha(\beta) = \beta - n\,\alpha$ is in $\Phi$ again,
- the number $n = \frac{2(\beta,\alpha)}{(\alpha,\alpha)}$ is whole,
- the only multiples of $\alpha$ in $\Phi$ are $\alpha$ and $-\alpha$.
:::

:::write twelve proof | Twelve arrows
Let $p = 1$ and $q = 3$. Find all arrows that the game leaves behind, from both beginnings. How many short ones and how many long ones are there?
+++ hint
From $(0,1)$ begin with the step that changes $x$. This is the game run backwards, and it meets the same pairs.
+++
From $(1,0)$ one gets $(1,1)$, $(2,1)$, $(2,1)$, $(1,1)$, $(1,0)$, $(-1,0)$ and so on. These are $\pm(1,0)$, $\pm(1,1)$, $\pm(2,1)$. From $(0,1)$, with the other step first, one gets $(3,1)$, $(3,2)$, $(3,2)$, $(3,1)$, $(0,1)$, $(0,-1)$ and so on. These are $\pm(0,1)$, $\pm(3,1)$, $\pm(3,2)$. So there are twelve arrows.
Reflections keep lengths. So the short ones $\pm\alpha$, $\pm(\alpha+\beta)$, $\pm(2\alpha+\beta)$ are as long as $\alpha$, and the long ones $\pm\beta$, $\pm(3\alpha+\beta)$, $\pm(3\alpha+2\beta)$ as long as $\beta$, and $|\beta|^2 = 3|\alpha|^2$.
:::

The table of angles gives [four figures][^four].

[^four]: ![four]
  The root systems $A_1 \times A_1$, $A_2$, $B_2$ and $G_2$. Their mirrors cut the plane into $4$, $6$, $8$ and $12$ rooms. From the centre to the tip, a long arrow is $\sqrt2$ times as long as a short one in $B_2$, and $\sqrt3$ times as long in $G_2$.

:::atom grp.root-systems.rank-two | Four figures in the plane
Every root system that spans a plane is isomorphic to exactly one of the systems $A_1 \times A_1$, $A_2$, $B_2$, $G_2$. They have $4$, $6$, $8$ and $12$ roots.
:::

:::write four-proof proof | Why there are no others
Show that a root system in the plane is one of the four. You may use that a finite group of mirrors has a room, and that the arrows on the walls of a room generate all roots by reflections.
+++ hint
Which angle do the two arrows on the walls of a room form?
+++
Let $\Phi$ be a root system in the plane and $W$ the group of its reflections. It permutes the finite set $\Phi$, which spans the plane, so it is finite. 

*The mirrors.* Let $r$ be the number of lines orthogonal to roots. As $\Phi$ spans the plane, $r \ge 2$. The reflection in one of these lines permutes them, so it exchanges the two angles on both sides of its own line. Hence all neighbours form the same angle $\frac{180^\circ}r$, and the lines stand at the angles $j\cdot\frac{180^\circ}r$, counted from one of them. The reflection in such a line carries the direction $t$ to $2j\cdot\frac{180^\circ}r - t$. A product of an odd number of them has this form again, and a product of an even number is a turn. So $W$ has no other mirrors.

*The two numbers.* A room is the part between two neighbouring lines. Let $\alpha$ and $\beta$ be the roots on its walls that point into it, with $|\alpha| \le |\beta|$. Their angle is $180^\circ - \frac{180^\circ}r \ge 90^\circ$. So $p, q \ge 0$, these numbers are whole, and by the table $(p,q)$ is $(0,0)$, $(1,1)$, $(1,2)$ or $(1,3)$. Every root is carried by the reflections in the two walls to $\pm\alpha$ or $\pm\beta$. So $\Phi$ is exactly what the game leaves behind, and $(p,q)$ determines it up to isomorphism. The four cases have $4$, $6$, $8$ and $12$ roots, so they are different.

*All four exist.* Choose two arrows with the angle and the lengths of the table. The game returns, so it leaves behind a finite set that its reflections keep, and it spans the plane. Write $n(v,\gamma) = \frac{2(v,\gamma)}{(\gamma,\gamma)}$. For $v$ in the set and $\gamma = \alpha$ or $\beta$ the arrow $s_\gamma(v) = v - n(v,\gamma)\gamma$ has whole coordinates, so $n(v,\gamma)$ is whole. Every arrow of the set is $w\gamma$ with $w$ in $W$ and such a $\gamma$, and $n(v,w\gamma) = n(w^{-1}v,\gamma)$ is whole too. Finally $w$ and $w^{-1}$ have whole matrices, so the two coordinates of $w\gamma$ have no common divisor except $\pm1$. So two arrows of the set on one line are equal or opposite.
:::

::drills figures

## A table of whole numbers

With more than two walls one plays the game with each pair of them. Let $\alpha_1, \ldots, \alpha_r$ be the roots on the walls of a room that point into it. The numbers
$$a_{ij} = \frac{2(\alpha_i,\alpha_j)}{(\alpha_j,\alpha_j)}$$
form a table, the *Cartan matrix*. On the diagonal stands $2$. For the pair $\alpha = \alpha_i$, $\beta = \alpha_j$ with $i \ne j$ we have $a_{ij} = -p$ and $a_{ji} = -q$. The places matter: if one exchanges rows and columns, the table of $B_3$ becomes that of $C_3$.

:::atom grp.root-systems.cartan-matrix | The table knows everything
Two root systems with the same Cartan matrix are isomorphic: the linear map that carries the roots on the walls of the one to those of the other, in the order of the table, carries all roots to roots and keeps all the whole numbers.
:::

The idea is the game itself: *begin with the arrows on the walls and reflect until nothing new appears.* For this one needs only the table. It does not give the lengths themselves: $\pm e_1, \pm e_2$ and $\pm e_1, \pm 2e_2$ have the same table.

The mirrors alone do not know so much. The arrows of $B_3$ are $\pm e_i$ and $\pm e_i \pm e_j$, those of $C_3$ are $\pm2e_i$ and $\pm e_i\pm e_j$, with $i < j$ and all choices of the signs. Both have the nine mirrors of the cube. But $B_3$ has $6$ short roots and $C_3$ has $12$. From the mirrors alone one can find how many roots there are, two for each mirror, and for each room [which element carries it to the opposite room](/read/dev.grp.root-systems.longest.inside-out).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Take two arrows that are not on one line. Their reflections, written in the coordinates of these arrows, are two steps with numbers $p$ and $q$. The product $pq = 4\cos^2\theta$ does not depend on the lengths.
- If $p$ and $q$ are whole for two such arrows, only $pq = 0, 1, 2, 3$ is possible. So the mirrors form $90^\circ$, $60^\circ$, $45^\circ$ or $30^\circ$.
- A root system in a Euclidean space of positive dimension is a finite set of arrows different from $0$ that spans the space and that its own reflections keep. All the numbers in these reflections are whole, and on each of its lines there are only two opposite arrows. In the plane there are four, up to isomorphism.
- A table of whole numbers for the walls of one room determines the root system up to isomorphism.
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
If the roots are not orthogonal, one of the two whole numbers is $1$ or $-1$.
+++
Let $(\alpha,\beta) > 0$. Both numbers $n = \frac{2(\alpha,\beta)}{(\beta,\beta)}$ and $n' = \frac{2(\alpha,\beta)}{(\alpha,\alpha)}$ are positive and whole. The vectors are not on one line, because the only multiples of $\alpha$ in $\Phi$ are $\pm\alpha$. So $nn' \le 3$, and one of them is $1$. If $n = 1$, then $s_\beta(\alpha) = \alpha - \beta$ is a root. If $n' = 1$, then $s_\alpha(\beta) = \beta - \alpha$ is a root, and with it $\alpha - \beta = -(\beta - \alpha)$, since $s_\gamma(\gamma) = -\gamma$.

If $(\alpha,\beta) < 0$, apply this to $\alpha$ and $-\beta$.
:::

:::write two-lengths proof | How many lengths?
Let $\Phi$ be a root system, and suppose that any two of its roots can be joined by a chain of roots in which neighbours are not orthogonal. Show that the roots of $\Phi$ have at most two different lengths.
+++ hint
First let $\alpha$ and $\beta$ be any two roots. Show that some image of $\beta$ under the group of reflections is not orthogonal to $\alpha$.
+++ hint
Then the quotient of the *squares* of the lengths can only be $1$, $2$, $3$, $\frac12$ or $\frac13$. What if three lengths appear?
+++
Let $\alpha$ and $\beta$ be roots. Look at all elements $w$ of the group and all chains $\alpha = \gamma_0, \gamma_1, \ldots, \gamma_k = w\beta$ in which neighbours are not orthogonal. There are such chains, for instance with $w = e$. Choose $w$ and the chain so that $k$ is as small as possible. Suppose $k \ge 2$. Then $(\gamma_0,\gamma_2) = 0$, because otherwise one could leave out $\gamma_1$. Apply the reflection of $\gamma_1$ to $\gamma_2$: $\gamma_2' = \gamma_2 - n\gamma_1$ with $n \neq 0$, so $(\gamma_0,\gamma_2') = -n(\gamma_0,\gamma_1) \neq 0$. If one applies this reflection to $\gamma_3, \ldots, \gamma_k$ too, then $\gamma_0, \gamma_2', \ldots, \gamma_k'$ is a shorter chain to an image of $\beta$. This is impossible. So $k \le 1$, and some image of $\beta$ is not orthogonal to $\alpha$, or is $\alpha$ itself. It has the same length as $\beta$. If the two are on one line, they are equal or opposite, and the lengths are equal. If not, make the scalar product negative by a change of sign and use the table, where the two roots may have to change places. So $\frac{|\beta|^2}{|\alpha|^2}$ is $1$, $2$, $3$, $\frac12$ or $\frac13$.

Suppose there are three lengths, with squares $a < b < c$. Then $\frac ba$ and $\frac ca$ are $2$ and $3$, so $\frac cb = \frac32$. This is not in the list.
:::

:::write lattice proof | A lattice that stays
Let $\Phi$ be a root system in the plane with $\alpha$, $\beta$ on the walls of a room. Show that all its reflections keep the set of all $x\alpha + y\beta$ with whole $x$ and $y$. Which turns does the group contain in the four cases?
+++
The reflections $s_\alpha$ and $s_\beta$ act on the coordinates by the two steps of the game, and these make whole numbers from whole numbers. Each step undoes itself, so the set is kept and not only mapped into itself. All other reflections are products of these two.

The product $s_\alpha s_\beta$ is a turn by twice the angle of the mirrors, in one of the two directions, so by $180^\circ$, $120^\circ$, $90^\circ$ or $60^\circ$. The turns in the group are its powers. So there are $2$, $3$, $4$ or $6$ turns, with the identity among them.
:::
