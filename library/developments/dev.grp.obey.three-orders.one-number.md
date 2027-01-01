---
id: dev.grp.obey.three-orders.one-number
title: If $a$, $b$ and $ab$ have finite order, must the group be finite?
status: draft
commission: the reading "when-three-orders-leave-finite" of the inquiry "presentations" in docs/proposals/levels
mathematics: dev.grp.obey.three-orders.one-number/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Let $n \ge 2$ be an integer. Two elements $a$ and $b$ obey $a^2 = e$, $b^3 = e$ and $(ab)^n = e$, and nothing more is demanded. How many elements has the largest group that they can generate? By [counting cosets](/read/dev.grp.presentations.table.twelve-rows), or [with the solids that belong to them](/atom/grp.free.polyhedral-presentations), one finds:

| $n$ | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- |
| elements | 6 | 12 | 24 | 60 |

Find a formula with $n$ for these four numbers. It is a fraction, and its denominator becomes smaller and smaller.

:::write guess line | How does it go on?
What does your formula say for $n = 6$, and what for $n = 7$? And what do you expect to happen with the group?
:::

## A formula that breaks

The numbers are $\frac{12n}{6 - n}$. For $n = 6$ one would have to divide by zero. For $n = 7$ the result is $-84$.

Is there no such group for $n = 7$, because no group has $-84$ elements? There is one, for [every list of rules has a group](/read/dev.grp.free.von-dyck.two-short-rules). Perhaps it is very small, and the rules force $a = b = e$. Or the number of elements is infinite, though $a$, $b$ and $ab$ all return to $e$ after a few steps.

:::pause no
If $a$, $b$ and $ab$ all have finite order, must then every product of these letters have finite order?
+++
No. Take two reflections of a line at two different points. Each has the order two. But one after the other they give a shift, and its powers never return. But here $ab$ has infinite order. For $a$, $b$ and $ab$ the question is less easy, since the product must return as well.

Take the complex plane, and let $a(z) = -z$ and $b(z) = iz + 1$. These are a half turn about $0$ and a quarter turn about another point. Then $ab(z) = -iz - 1$ is a quarter turn too. So $a$, $b$ and $ab$ have the orders $2$, $4$ and $4$. But $aba^{-1}b^{-1}$ sends $z$ to $z - 2$, and this shift never returns.
:::

For our rules, too, let us look at a word with four letters:

$$c = a\,b\,a^{-1}\,b^{-1} .$$

It is called the *commutator* of $a$ and $b$. It measures how much it matters which of the two comes first.

## Six: two points in the plane

For $n = 6$ let us look for a model. In the plane let $a$ be the turn by $180$ degrees about a point $P$, and $b$ the turn by $120$ degrees about [another point $Q$][^turns].

[^turns]: ![turns]
  A turn by a half about $P$ and a turn by a third about $Q$. Doing both and undoing both moves every point by the same arrow.

:::pause
What kind of motion is $ab$, and what kind is $aba^{-1}b^{-1}$? You may write a motion that does not mirror as $z \mapsto uz + v$ with $|u| = 1$. It turns by the angle of $u$.
+++
If two such motions are carried out one after the other, the numbers $u$ are multiplied, so the angles are added. For $u \ne 1$ the point $\frac v{1 - u}$ stays in its place, and the motion is a turn about it. For $u = 1$ the motion is the shift by $v$. The angles of $a$ and $b$ add up to $300$ degrees. So $ab$ is a turn by $300$ degrees about some point, and its order is $6$. In $aba^{-1}b^{-1}$ the angles add up to $180 + 120 - 180 - 120 = 0$. So it is a shift. It is not the shift by nothing, since otherwise $ab = ba$. But $ba$ sends $P$ to $b(P)$, and $ab$ sends $P$ to $a(b(P))$. They are different, because $a$ leaves only $P$ where it is, and $b(P) \ne P$.
:::

So all three rules hold, and $c$ is a shift, whose powers never return. *For $n = 6$ the group is infinite.* The infinitely many powers of $c$ are different already in this model.

## Seven: two matrices

For $n = 7$ the plane fails. The angles $\frac12 + \frac13$ of a full turn add up to $\frac56$, and never to a multiple of $\frac17$. We need a model that works for every $n \ge 2$.

*Try matrices with two rows and the determinant $1$.* Nearly everything that we need to know of such a matrix can be read from its [trace](/read/dev.lin.det.maps.same-factor), the sum of the two numbers on the diagonal. For by multiplying out one sees that $M^2 - (\operatorname{tr}M)\,M + 1 = 0$ for every such matrix $M$, where $1$ stands for the unit matrix. Only at the trace $2$ or $-2$ one has to look at the matrix itself. If the eigenvalues are $e^{i\theta}$ and $e^{-i\theta}$, the trace is $2\cos\theta$. For $\theta = \frac\pi n$ the $n$th power has the eigenvalues $-1$ and $-1$. The two eigenvalues $e^{\pm i\theta}$ are different, so the matrix is similar to a diagonal one, and its $n$th power is the negative of the unit matrix. That is nearly what we want. We write $-1$ for the negative of the unit matrix. *So let us not distinguish a matrix from its negative.* This is allowed. The pairs $\pm M$ can be multiplied, because $(\pm M)(\pm N) = \pm MN$, and they form a group.

The orders $2$, $3$ and $n$ of $a$, $b$ and $ab$ belong to the traces $2\cos\frac\pi2 = 0$, $2\cos\frac\pi3 = 1$ and $2\cos\frac\pi n$. For the last one the sign does not matter. Take

$$A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & w \\ -w^{-1} & 1 \end{pmatrix}, \qquad w = -e^{i\pi/n} .$$

Both have the determinant $1$. The product is

$$AB = \begin{pmatrix} w^{-1} & -1 \\ 0 & w \end{pmatrix} .$$

:::pause
Check that $A^2 = \pm1$, $B^3 = \pm1$ and $(AB)^n = \pm1$. For $B$ use the equation $B^2 = B - 1$, which is the equation above for the trace $1$.
+++
We have $A^2 = -1$. From $B^2 = B - 1$ we get $B^3 = B^2 - B = -1$. The matrix $AB$ has the eigenvalues $w^{-1}$ and $w$. They are different, as $w$ is neither $1$ nor $-1$. So $AB$ is similar to the diagonal matrix with these two numbers. The $n$th power of $w$ is $(-1)^n e^{i\pi} = \pm1$, and $w^{-n}$ is the same number. So $(AB)^n = \pm1$.
:::

By [von Dyck's theorem](/read/dev.grp.free.von-dyck.two-short-rules) there is a homomorphism from the group to these matrices up to sign. Now calculate the commutator:

$$\begin{aligned} C &= AB\,A^{-1}B^{-1} = (AB)(BA)^{-1}, \\ \operatorname{tr} C &= (w + w^{-1})^2 - 1 = 4\cos^2\tfrac\pi n - 1 . \end{aligned}$$

This is one real number for each $n$:

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- |
| trace of $C$ | $-1$ | $0$ | $1$ | $1.618\dots$ | $2$ | $2.246\dots$ |

*And at $2$ something changes.* If the trace of $C$ is greater than $2$, the eigenvalues are two positive numbers $\lambda$ and $\frac1\lambda$ with $\lambda + \frac1\lambda > 2$. So one of them, say $\lambda$, is greater than $1$. Its powers grow without end, and no power of $C$ is $\pm1$. If the trace is exactly $2$, both eigenvalues are $1$. The matrix $AB$ has $0$ in the lower left corner. There $BA$ has the entry $1$. So $AB \ne \pm BA$, and $C$ is not $\pm1$. So $C = 1 + N$ with $N \ne 0$. The equation above says $C^2 - 2C + 1 = 0$, and this is $N^2 = 0$. Then $C^k = 1 + kN$, and this does not return either.

:::recall guess
From $n = 6$ on the group is infinite. The formula breaks at the same place at which the trace of the commutator reaches $2$.
:::

:::pause
Why does the table not prove that the groups for $n = 2, 3, 4, 5$ are finite?
+++
These traces lie between $-2$ and $2$, and this says only that the powers of the matrix do not grow. The matrices are a model, an image of the group. That an image is small does not say that the group is small. That these four groups are finite, and how large they are, [has been shown in another way](/atom/grp.free.polyhedral-presentations): from above by a list of forms or a closed table of cosets, from below by the symmetries of a triangle and the rotations of three solids.
:::

::drills seven

## Any three orders

Now take any whole numbers $l, m, n \ge 2$ and the *triangle group*

$$T(l, m, n) = \langle a, b \mid a^l, \; b^m, \; (ab)^n \rangle .$$

For $l = 2$ and $m = 3$ our formula can be written as $2 / \bigl(\frac12 + \frac13 + \frac1n - 1\bigr)$. *In this form it does not know any more which number is the $2$ and which the $3$.*

::live grp-presentations/orders

:::atom grp.obey.three-orders | When three orders leave a finite group
In $T(l, m, n)$ the elements $a$, $b$ and $ab$ have exactly the orders $l$, $m$ and $n$. The group is finite if and only if
$$\frac1l + \frac1m + \frac1n > 1 .$$
If the sum is at most $1$, the commutator $aba^{-1}b^{-1}$ has infinite order.
:::

The proof is the same as before. One takes matrices with the traces $2\cos\frac\pi l$ and $2\cos\frac\pi m$, and with $-2\cos\frac\pi n$ for the product, and calculates the trace of the commutator. The $k$th power of $A$ is $\pm1$ only if $l$ divides $k$, and the same holds for $B$ and $AB$. So the orders are exactly $l$, $m$ and $n$. With $\alpha = \frac\pi l$, $\beta = \frac\pi m$, $\gamma = \frac\pi n$ and $\sigma = \frac12(\alpha + \beta + \gamma)$ it is

$$2 + 16 \, \cos\sigma \, \cos(\sigma - \alpha) \, \cos(\sigma - \beta) \, \cos(\sigma - \gamma) .$$

The last three factors are always positive. *So only $\cos\sigma$ decides*, and it is positive, zero or negative if $\alpha + \beta + \gamma$ is less than, equal to or greater than $\pi$. The calculation is one of the problems. If $\cos\sigma = 0$, the trace is $2$, and one still has to see that the commutator is not the unit matrix. For the matrices in the problem $AB$ has the number $w^{-1}$ in the upper left corner, and $BA$ has $w$ there, with $w = -e^{i\gamma}$. These are different, since $0 < \gamma \le \frac\pi2$. So $AB \ne BA$, and the powers never return, as for $n = 6$.

If the sum is greater than $1$, there are few cases. Put the numbers in order, $l \le m \le n$. This is allowed, since [the three orders may be exchanged][^exchange].

[^exchange]: Put $c = (ab)^{-1}$. Then $abc = e$, and the group is generated by $a, b, c$ with $a^l = b^m = c^n = abc = e$. From $abc = e$ follows $bca = e$. So the three may be moved round. And with $a^{-1}, b^{-1}, c^{-1}$ one gets $c^{-1}b^{-1}a^{-1} = e$, the opposite order.

:::pause
Find all $l \le m \le n$ with $\frac1l + \frac1m + \frac1n > 1$.
+++
If all three were at least $3$, the sum would be at most $1$. So $l = 2$, and $\frac1m + \frac1n > \frac12$. For $m = 2$ every $n$ is allowed. For $m = 3$ we need $\frac1n > \frac16$, so $n$ is $3$, $4$ or $5$. For $m \ge 4$ the sum of the two is at most $\frac12$. So the cases are $(2, 2, n)$, $(2, 3, 3)$, $(2, 3, 4)$ and $(2, 3, 5)$.
:::

The first ones are [the dihedral groups](/read/dev.grp.obey.hamilton.lost-minus-one) with $2n$ elements, and the others have $12$, $24$ and $60$. So all of them are finite. In every case the number of elements is $2 / \bigl(\frac1l + \frac1m + \frac1n - 1\bigr)$.

:::atom grp.free.false-triangle-presentations-are-finite | Three finite orders are not enough
"If $a$, $b$ and $ab$ have finite order, they generate a finite group." *This is false.* It is false for $T(3, 3, 3)$, and for all $T(l, m, n)$ in which the sum is at most $1$.
:::

::drills any

## Where is the triangle?

The angles $\alpha$, $\beta$, $\gamma$ have the sum $\pi$ exactly if [they are the angles of a triangle in the plane][^triangles]. If the sum is greater, there is such a triangle on a sphere, and if it is less, there is one in the hyperbolic plane. We have not drawn any triangle. *The formula for the trace has found it by itself.* That the triangles can be used for a second proof, in which they tile their surface, [is a story of its own](/atom/geo.tilings.poincare).

[^triangles]: ![triangles]
  The values of the trace for the orders $2, 3, n$. To the left of $2$ the triangles lie on a sphere, at $2$ in the plane, to the right of it in the hyperbolic plane. The small triangles show only the kind of surface, and not the true angles.

*One warning remains.* The theorem speaks of the largest group. A finite group may very well contain elements $a$, $b$, $ab$ with the orders $2$, $3$, $7$. The subgroup that $a$ and $b$ generate is then a finite image of the infinite group $T(2, 3, 7)$. In the last problem you find one among the permutations of seven points.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $a$, $b$ and $ab$ have finite order, the group need not be finite. For the largest group $\frac1l + \frac1m + \frac1n > 1$ decides.
- To see that a group is infinite, look for an element of infinite order, and for a model in which one sees it. The commutator is a good candidate.
- Complex matrices with two rows and the determinant $1$, up to sign, are a flexible model. If the trace is $2\cos\frac\pi n$ with $n \ge 2$, the order up to sign is $n$.
- If such a matrix has a real trace greater than $2$, none of its powers is $\pm1$. With the trace $2$ it returns only if it is the unit matrix.
- The number that decides is the sum of the angles of a triangle, divided by $\pi$.
:::

## Problems

:::write memory proof | From memory
Show that $T(2, 3, 7) = \langle a, b \mid a^2, \; b^3, \; (ab)^7 \rangle$ is infinite. You may use that there are complex matrices $A$, $B$ with two rows and the determinant $1$ for which $A^2$, $B^3$, $(AB)^7$ are $\pm1$ and $\operatorname{tr}(ABA^{-1}B^{-1}) = 4\cos^2\frac\pi7 - 1$.
+++ hint
Is this trace greater than $2$?
+++
The matrices with the determinant $1$, up to sign, form a group. In it the images of $A$ and $B$ obey the three rules. So there is a homomorphism of $T(2, 3, 7)$ to this group with $a \mapsto \pm A$, $b \mapsto \pm B$. It sends $aba^{-1}b^{-1}$ to $\pm C$ with $C = ABA^{-1}B^{-1}$.

As $\frac\pi7 < \frac\pi6$, we have $\cos^2\frac\pi7 > \frac34$, so $\operatorname{tr}C > 2$. The eigenvalues $\lambda$, $\lambda^{-1}$ of $C$ solve $\lambda^2 - (\operatorname{tr}C)\lambda + 1 = 0$. The two solutions are real, positive and different. So one of them is greater than $1$. For $k \ge 1$ the matrix $C^k$ has the eigenvalue $\lambda^k > 1$, so it is neither $1$ nor $-1$. Hence the image of $aba^{-1}b^{-1}$ has infinite order, and the group is infinite.
:::

:::write trace proof | Four cosines
Let $x = 2\cos\alpha$, $y = 2\cos\beta$, $w = -e^{i\gamma}$ with $0 < \alpha, \beta, \gamma \le \frac\pi2$, and
$$A = \begin{pmatrix} x & -1 \\ 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & w \\ -w^{-1} & y \end{pmatrix} .$$
Show that $C = ABA^{-1}B^{-1}$ has the trace $x^2 + y^2 + z^2 - xyz - 2$ with $z = w + w^{-1}$. Show then that this is $2 + 16\cos\sigma\cos(\sigma - \alpha)\cos(\sigma - \beta)\cos(\sigma - \gamma)$ with $\sigma = \frac12(\alpha + \beta + \gamma)$, and that the last three cosines are positive.
+++ hint
Calculate $AB$ and $BA$. Then $C = (AB)(BA)^{-1}$.
+++ hint
Use $2\cos p\cos q = \cos(p + q) + \cos(p - q)$ for the first two cosines and for the last two.
+++
We have
$$\begin{aligned} AB &= \begin{pmatrix} w^{-1} & xw - y \\ 0 & w \end{pmatrix}, \\ BA &= \begin{pmatrix} w & 0 \\ y - xw^{-1} & w^{-1} \end{pmatrix}, \\ (BA)^{-1} &= \begin{pmatrix} w^{-1} & 0 \\ xw^{-1} - y & w \end{pmatrix} . \end{aligned}$$
So $\operatorname{tr}C = w^{-2} + (xw - y)(xw^{-1} - y) + w^2$. The middle term is $x^2 - xy(w + w^{-1}) + y^2$, and $w^2 + w^{-2} = z^2 - 2$. This gives $x^2 + y^2 + z^2 - xyz - 2$.

With $z = -2\cos\gamma$ we get
$$\begin{aligned} \tfrac14(\operatorname{tr}C - 2) = {} & \cos^2\alpha + \cos^2\beta + \cos^2\gamma \\ & + 2\cos\alpha\cos\beta\cos\gamma - 1 . \end{aligned}$$
On the other hand $2\cos\sigma\cos(\sigma - \alpha) = \cos(\beta + \gamma) + \cos\alpha$, since $2\sigma - \alpha = \beta + \gamma$, and $2\cos(\sigma - \beta)\cos(\sigma - \gamma) = \cos\alpha + \cos(\beta - \gamma)$. The product of the two is
$$\begin{aligned} \cos^2\alpha &+ \cos\alpha\,\bigl(\cos(\beta + \gamma) + \cos(\beta - \gamma)\bigr) \\ &+ \cos(\beta + \gamma)\cos(\beta - \gamma) . \end{aligned}$$
The bracket is $2\cos\beta\cos\gamma$, and the last term is $\cos^2\beta + \cos^2\gamma - 1$. So four times the product of the four cosines is a quarter of $\operatorname{tr}C - 2$, and the formula follows.

Finally $\sigma - \alpha = \frac12(\beta + \gamma - \alpha)$. As $\beta + \gamma \le \pi$ and $\alpha > 0$, this is less than $\frac\pi2$. As $\beta + \gamma > 0$ and $\alpha \le \frac\pi2$, it is greater than $-\frac\pi4$. So its cosine is positive, and the other two are treated in the same way.
:::

:::write seven-points proof | A finite group with the orders 2, 3 and 7
Find permutations $a$ and $b$ of seven points with the orders $2$ and $3$, such that $ab$ has the order $7$. Show then that every homomorphism from $T(2, 3, 7)$ to a commutative group sends everything to $e$.
+++ hint
Take two exchanges for $a$ and two cycles of three points for $b$. Draw the points and join them.
+++ hint
In a commutative group, written additively, the rules are $2a = 0$, $3b = 0$, $7a + 7b = 0$.
+++
Take $a = (1\,2)(4\,5)$ and $b = (1\,3\,4)(2\,6\,7)$. If the right factor acts first, then $ab$ sends $1$ to $3$, then $3 \to 4 \to 5$, so $3$ to $5$. Further $5 \to 5 \to 4$, $4 \to 1 \to 2$, $2 \to 6 \to 6$, $6 \to 7 \to 7$ and $7 \to 2 \to 1$. So $ab = (1\,3\,5\,4\,2\,6\,7)$, a cycle of seven points. There are many other solutions.

In a commutative group $7a + 7b = 0$. From $2a = 0$ follows $7a = a$, and from $3b = 0$ follows $7b = b$. So $a + b = 0$, and $b = -a$. Then $3b = 0$ gives $3a = 0$. Together with $2a = 0$ this gives $a = 0$, and so $b = 0$.
:::
