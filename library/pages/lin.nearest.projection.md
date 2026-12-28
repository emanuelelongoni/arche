---
id: lin.nearest.projection
status: draft
reading: dev.lin.nearest.shadow.stick-and-table
says: |-
  Let $V$ be a space with an inner product over $\mathbb{R}$ or $\mathbb{C}$, and let $U$ be a subspace of finite dimension. For every $v \in V$ there is exactly one point $Pv$ of $U$ that is nearest to $v$. It is also the only point of $U$ for which $v - Pv$ is perpendicular to all of $U$.

  If $e_1, \dots, e_k$ is a basis of $U$ of perpendicular vectors of length $1$, then
  $$Pv = \langle v, e_1 \rangle e_1 + \dots + \langle v, e_k \rangle e_k .$$
  The map $P$ is linear. It is called the *orthogonal projection* onto $U$.
needs: 'What an *inner product* $\langle x, y \rangle$ is, linear in $x$. On $\mathbb{R}^n$ it is $x_1 y_1 + \dots + x_n y_n$. The *length* is $\|x\| = \sqrt{\langle x, x \rangle}$, and $\|x - y\|$ is the distance. Two vectors are *perpendicular* if their product is $0$. Then the theorem of Pythagoras holds: $\|x + y\|^2 = \|x\|^2 + \|y\|^2$. The set of all vectors perpendicular to $U$ is called $U^\perp$. One of the three proofs uses that a continuous function on a closed and bounded set that is not empty, in finite dimension, has a least value. Another uses systems of linear equations.'
techniques:
  - name: Test, do not compare
    says: 'To show that $p$ is the nearest point of $U$, do not look at other points. First check that $p$ lies in $U$. Then test $v - p$ against vectors that span $U$: it must be perpendicular to each of them.'
  - name: Guess the two parts
    says: 'If you can write $v = p + r$ with $p \in U$ and $r \in U^\perp$, you are done, however you found it. No basis is needed.'
  - atom: lin.rail.next
    name: Make the basis perpendicular first
    says: 'From any basis of $U$ one gets a perpendicular one, step by step: take away from each vector its projection onto the span of the vectors before it. This is the sum of its parts along the perpendicular vectors found so far.'
neighbours:
  same:
    items:
      - name: $V = U \oplus U^\perp$ for $U$ of finite dimension
        says: 'Every $v$ is in exactly one way the sum of a vector of $U$ and one of $U^\perp$. The first is the nearest point.'
      - name: $P^2 = P$ and $\langle Pv, w \rangle = \langle v, Pw \rangle$
        says: 'The orthogonal projections onto subspaces of finite dimension are the linear maps $V \to V$ with these two properties and an image of finite dimension.'
  stronger:
    items:
      - atom: lin.nearest.perp
        name: Perpendicular without lengths
        says: 'For a symmetric bilinear form on a space of finite dimension, over any field, $V = U \oplus U^\perp$ holds exactly if no vector of $U$ except $0$ is perpendicular to all of $U$. In general *nearest* has no meaning there.'
      - name: Convex sets in a complete space
        says: 'If the space is complete, every closed convex set that is not empty has exactly one nearest point, whatever its dimension.'
  weaker:
    items:
      - atom: lin.nearest.cauchy-schwarz
        name: One line
        says: 'For the multiples of $w \ne 0$ the nearest point is $\frac{\langle v, w \rangle}{\langle w, w \rangle} w$. That it is not longer than $v$ is the inequality of Cauchy and Schwarz.'
  elsewhere:
    items:
      - name: The mean of some numbers
        how: the same theorem, for the line of $(1, \dots, 1)$ in $\mathbb{R}^n$
        says: 'Let $n \ge 1$. Among all lists with $n$ equal entries, the one nearest to $(x_1, \dots, x_n)$ has the mean of the $x_i$ in each place.'
      - atom: lin.nearest.eg-polynomials
        name: The best polynomial of smaller degree
        how: the same theorem, with an integral as the product
        says: 'On $[-1, 1]$, with the integral of the square of the difference as the measure, $\frac35 x$ is the polynomial of degree at most $2$ that is nearest to $x^3$.'
  confused:
    items:
      - name: Every map with $P^2 = P$
        says: 'It projects onto its image, but perhaps at a slant. For $P(x, y) = (x, x)$ the point $(0, 2)$ goes to $(0, 0)$, although $(1, 1)$ is nearer.'
      - atom: lin.nearest.false-nearest
        name: The same for every subspace
        says: 'False. A subspace of infinite dimension may come as near to $v$ as one likes without a nearest point.'
      - name: The sum of the parts along any basis
        says: 'If the vectors of the basis are not perpendicular, their parts of $v$ overlap, and the sum is in general not the nearest point.'
  next:
    items:
      - atom: lin.svd.pseudo-inverse
        name: Equations without a solution
        says: 'If $Ax = b$ has no solution, one solves $Ax = p$, where $p$ is the point nearest to $b$ among all values $Ax$.'
      - atom: lin.spectral.decomposition
        name: Operators as sums of projections
        says: 'In finite dimension every self-adjoint operator is a sum of numbers times projections onto spaces that are perpendicular to each other.'
---

## Which tones are in the recording?

:::note
![tworhythms]
*From above:* the recording, $3$ times the first pattern, $2$ times the second, and what is left. In each column the three lower bars add up to the first.
:::

A device listens and writes down four numbers, one after the other: $v = (6, 0, -2, -4)$. It knows two patterns,
$$a = (1, 1, -1, -1) , \qquad b = (1, -1, 1, -1) ,$$
a slow one and a quick one. How much of each is in the recording? Some noise is there too, so no exact answer is to be expected.

Multiply place by place and add up:

$$\begin{aligned} \langle v, a \rangle &= 6 + 0 + 2 + 4 = 12 , \\ \langle v, b \rangle &= 6 - 0 - 2 + 4 = 8 . \end{aligned}$$

And $\langle a, a \rangle = \langle b, b \rangle = 4$. The device answers: $12/4 = 3$ times $a$, and $8/4 = 2$ times $b$. Together this is $(5, 1, -1, -5)$. What is left is $(1, -1, -1, 1)$.

Is this a good answer? The rest is perpendicular to $a$ and to $b$. So the device can hear nothing more of the two patterns in it. And this has a second meaning, which one does not see at once: no other mixture $xa + yb$ comes as near to $v$.

:::claim nearest-is-perpendicular | Nearest means perpendicular
Let $U$ be a subspace of a space $V$ with an inner product, of any dimension. Let $v \in V$ and $p \in U$. Then $p$ is a nearest point of $U$ to $v$ if and only if $v - p$ is perpendicular to every vector of $U$. There is at most one such $p$.
+++
Put $r = v - p$.

*If $r$ is perpendicular to $U$*, let $u$ be another point of $U$. Then $v - u = r + (p - u)$, and the two parts are perpendicular. By Pythagoras $\|v - u\|^2 = \|r\|^2 + \|p - u\|^2$. This is more than $\|r\|^2$. So $p$ is nearest, and it is the only nearest point.

*If $r$ is not perpendicular to $U$*, there is $u \in U$ with $c = \langle r, u \rangle \ne 0$. Go a little way from $p$, to the point $p + tcu$ with a small $t > 0$. Then
$$\|r - tcu\|^2 = \|r\|^2 - 2t\,|c|^2 + t^2 |c|^2\, \|u\|^2 .$$
If $t\,\|u\|^2 < 2$, this is less than $\|r\|^2$. So $p$ was not nearest.
:::

Now let $U$ have finite dimension again. The three proofs below show that then the point $Pv$ exists. To test it, one only needs the products with the vectors of a basis. So a question about infinitely many distances becomes a question about a few products. This is what one uses all the time:

- *To find*: with perpendicular vectors, each part is calculated alone. If the device learns a third pattern, perpendicular to $a$ and $b$, the numbers $3$ and $2$ remain.
- *To measure*: $\|v\|^2 = \|Pv\|^2 + \|v - Pv\|^2$. Here $56 = 52 + 4$.
- *To cut in two*: every vector is a part in $U$ and a part in $U^\perp$, and each can be treated alone.

::drills use

## Three proofs

By the claim it is enough to find a point $p$ of $U$ for which $v - p$ is perpendicular to $U$. There are three ways to find it.

### Take a good basis

Let $e_1, \dots, e_k$ be a basis of $U$ of perpendicular vectors of length $1$. [One can always make one](/atom/lin.rail.next) from any other basis. Put $p = \langle v, e_1 \rangle e_1 + \dots + \langle v, e_k \rangle e_k$. In $\langle p, e_j \rangle$ every term except the $j$-th is $0$, and the $j$-th is $\langle v, e_j \rangle$. So $\langle v - p, e_j \rangle = 0$ for each $j$. As the $e_j$ span $U$, $v - p$ is perpendicular to all of $U$.

### Solve equations

Let $b_1, \dots, b_k$ be any basis of $U$. We look for $p = x_1 b_1 + \dots + x_k b_k$ with $\langle v - p, b_i \rangle = 0$ for each $i$, that is,
$$x_1 \langle b_1, b_i \rangle + \dots + x_k \langle b_k, b_i \rangle = \langle v, b_i \rangle .$$
These are $k$ linear equations with $k$ unknowns. Look at the same equations with $0$ on the right. A solution gives a vector $w = x_1 b_1 + \dots + x_k b_k$ of $U$ that is perpendicular to all $b_i$, so to all of $U$, and so to itself. Then $\langle w, w \rangle = 0$, so $w = 0$, and all $x_i$ are $0$. If $k$ equations with $k$ unknowns have only this solution for the right side $0$, they have exactly one for every right side.

### Go as near as possible

Look for the nearest point itself. $0$ is a point of $U$ at the distance $\|v\|$. So only the points $u$ of $U$ with $\|v - u\| \le \|v\|$ matter. They form a closed and bounded set in a space of finite dimension, and $0$ is one of them. The distance from $v$ is continuous, so it has a least value there, at some point $p$. This $p$ is nearest, and by the claim $v - p$ is perpendicular to $U$.

|  | Take a good basis | Solve equations | Go as near as possible |
| --- | --- | --- | --- |
| What one must have | a perpendicular basis | any basis | no basis, but limits |
| What one gets | a formula | a calculation | only that the point exists |
| Where finite dimension is used | the sum must end | as many equations as unknowns | the least distance is reached |
| Where $\langle w, w \rangle > 0$ for $w \ne 0$ is used | to give the $e_i$ the length $1$ | only that no $w \ne 0$ in $U$ is perpendicular to all of $U$ | in the notion of distance |

::drills proofs

## How the three are related

:::write guess-shared line
The three proofs go very different ways. Why can they not end at different points? Guess in one line.
:::

All three find a $p$ in $U$ with $v - p$ perpendicular to $U$, and there is only one. The first two begin with *perpendicular* and learn at the end that the point is nearest. The third begins with *nearest* and learns that the difference is perpendicular. The claim is the bridge, and one may cross it in both directions.

::proofs nearest-three

The first proof is the second with the best possible equations. If the $b_i$ are perpendicular and have length $1$, the numbers $\langle b_j, b_i \rangle$ are $1$ for $i = j$ and $0$ otherwise. Then the equations say $x_i = \langle v, b_i \rangle$: they are solved before one begins.

What happens if one changes the setting?

- *Over another field*, with a symmetric bilinear form in place of the inner product, there is in general no length, and so no nearest point. The second proof still works, if no vector of $U$ except $0$ is perpendicular to all of $U$. For the vector $w$ in it is perpendicular to all of $U$, so it is $0$. The product of $w$ with itself is not needed: there may well be other vectors with $\langle x, x \rangle = 0$.
- *If $U$ has infinite dimension*, there may be no nearest point. What is missing is the place where the sum, the equations or the approach should end. In a complete space the third proof can be saved: if $U$ is closed, a sequence of points of $U$ whose distances from $v$ come near the least one has a limit in $U$.

:::pause
Let $p$ and $q$ be two points of $U$ with $\|v - p\| = \|v - q\| = d$ and $p \ne q$. Show without the theorem that their midpoint $m$ is nearer to $v$ than $d$.
+++
Put $x = v - m$ and $y = m - p$. Then $x + y = v - p$ and $x - y = v - 2m + p = v - q$. Both have the length $d$. Now add
$$\|x + y\|^2 + \|x - y\|^2 = 2\|x\|^2 + 2\|y\|^2 .$$
This gives $d^2 = \|v - m\|^2 + \|m - p\|^2$, and $m \ne p$. So $\|v - m\| < d$.

The same sum helps when the two distances differ. Let $d$ now be the greatest number that is not above any distance from $v$ to a point of $U$. As $m$ lies in $U$, $\|v - m\| \ge d$, and so
$$\begin{aligned} & \|p - q\|^2 \\ &\quad = 2\|v - p\|^2 + 2\|v - q\|^2 - 4\|v - m\|^2 \\ &\quad \le 2\|v - p\|^2 + 2\|v - q\|^2 - 4d^2 . \end{aligned}$$
If both distances come near $d$, the right side comes near $0$. So points of $U$ that come near the least distance come near each other. In a complete space they then have a limit, and if $U$ is closed, the limit lies in $U$. Only the midpoint of two points was used. So the same holds for every closed convex set that is not empty.
:::

## Techniques

::techniques

::drills moves

## Its neighbours

::neighbours

## Problems

:::write hyperplane proof | One condition
Let $V$ be a space with an inner product, of any dimension, perhaps infinite. Let $w \ne 0$ be a vector and $c$ a number, and let $H$ be the set of all $x$ with $\langle x, w \rangle = c$. Show that for every $v$ there is exactly one point of $H$ that is nearest to $v$, and that its distance from $v$ is
$$\frac{|\langle v, w \rangle - c|}{\|w\|} .$$
Why does this not contradict the example of a subspace without a nearest point?
+++ hint
From $v$, go in the direction of $w$ until you reach $H$.
+++ hint
If $p$ and $x$ are in $H$, what is $\langle p - x, w \rangle$?
+++
The point $p = v - tw$ lies in $H$ exactly when $\langle v, w \rangle - t \langle w, w \rangle = c$. So take $t = (\langle v, w \rangle - c) / \|w\|^2$. For every $x \in H$ we have $\langle p - x, w \rangle = c - c = 0$. So $v - x = tw + (p - x)$ is a sum of two perpendicular vectors, and
$$\|v - x\|^2 = \|tw\|^2 + \|p - x\|^2 .$$
This is least exactly for $x = p$. The least distance is $|t|\, \|w\| = |\langle v, w \rangle - c| / \|w\|$.

The theorem asks for finite dimension of $U$, but this is only one way to be certain that a perpendicular difference can be found. Here the directions *perpendicular* to $H$ form a line, and one can walk along it. In the example without a nearest point no vector except $0$ is perpendicular to the subspace.
:::

:::write sum-of-two proof | When is a sum of projections a projection?
Let $P$ and $Q$ be the orthogonal projections of $V$ onto two subspaces $U$ and $W$ of finite dimension. Show that $P + Q$ is an orthogonal projection onto some subspace if and only if every vector of $U$ is perpendicular to every vector of $W$. Onto which subspace does it project then?
+++ hint
Let $x$ be in $U$, and compare the lengths of $x$ and of $(P + Q)x$. Use that $\langle Qx, x \rangle = \|Qx\|^2$.
+++
*Let $U$ and $W$ be perpendicular.* For $v \in V$ put $p = Pv + Qv$, a point of $U + W$. For $u \in U$ we have $\langle v - Pv - Qv, u \rangle = 0$, because $v - Pv$ and $Qv$ are both perpendicular to $u$. In the same way it is $0$ for the vectors of $W$. So $p$ is the nearest point of $U + W$, and $P + Q$ is the orthogonal projection onto $U + W$.

*Let $R = P + Q$ be an orthogonal projection.* A projection makes no vector longer. Let $x \in U$. Then $Rx = x + Qx$, and
$$\begin{aligned} \|x\|^2 &\ge \langle Rx, x \rangle = \langle x, x \rangle + \langle Qx, x \rangle \\ &= \|x\|^2 + \|Qx\|^2 . \end{aligned}$$
Here we used $\langle Rx, x \rangle = \|Rx\|^2$ and $\langle Qx, x \rangle = \|Qx\|^2$, which hold because $x - Rx$ is perpendicular to $Rx$, and $x - Qx$ to $Qx$. So $Qx = 0$. This says that $x$ is perpendicular to $W$.
:::

::problem x.lin.nearest.traces
