---
id: dev.lin.spectral.adjoint.tests-for-an-equation
title: What is the adjoint of an operator?
status: draft
commission: the reading "what-adjoint-operator" of the inquiry "spectral" in docs/proposals/levels (issue 1297)
checks: dev.lin.spectral.adjoint.tests-for-an-equation/checks/
mathematics: dev.lin.spectral.adjoint.tests-for-an-equation/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Three numbers $b_1, b_2, b_3$ are given. Are there $x$ and $y$ with

$$x - y = b_1, \qquad 2y = b_2, \qquad x + y = b_3\,?$$

Add the first two equations. On the left you get $x + y$, which is the left side of the third. So $b_1 + b_2 = b_3$ is necessary. For $(1, 4, 5)$ there is a solution, and for $(1, 4, 6)$ there is none.

This condition is a test. It can be written with a single vector: the product of $b$ with $(1, 1, -1)$ must be $0$. A larger system may have more tests, or none. How does one find them all? And if $b$ passes all tests, is there a solution?

:::write guess line | Write your guess
A system has ten equations and ten unknowns. If all right sides are $0$, its solutions form a space of dimension $3$. How many independent tests do you expect for the right sides?
:::

## To measure with a vector

Call a linear map from a space $V$ to its numbers a *measurement*. Each vector $w$ of an inner product space gives one: $v \mapsto \langle v, w \rangle$. Are there others?

:::pause
On $\mathbb{R}^3$ let $f(x, y, z) = 2x - y + 3z$. Which $w$ gives this measurement? Now take the real polynomials $a + bx$ with $\langle p, q \rangle = \int_{-1}^{1} p(x)q(x)\,dx$, and let $f(p) = p(1)$. Is there a $w$ too?
+++
For the first $w = (2, -1, 3)$. For the second look for $w = c + dx$. Then $\langle a + bx, c + dx \rangle = 2ac + \frac23bd$, and this must be $a + b$ for all $a$ and $b$. So $c = \frac12$ and $d = \frac32$. *For these polynomials, to take the value at $1$ is to multiply with $\frac12 + \frac32x$ and to integrate.*
:::

In finite dimension there are no others.

:::atom lin.spectral.riesz | Every linear functional is the product with one vector
Let $V$ be an inner product space of finite dimension over $K = \mathbb{R}$ or $\mathbb{C}$, with $\langle v, w \rangle$ linear in $v$. A linear map $f \colon V \to K$ is called a *linear functional*. For every such $f$ there is exactly one $w \in V$ with

$$f(v) = \langle v, w \rangle \qquad \text{for all } v \in V .$$
:::

To find $w$, take an [orthonormal basis][^orthonormal] $e_1, \dots, e_n$ and put $w = \overline{f(e_1)}\,e_1 + \dots + \overline{f(e_n)}\,e_n$. Then $\langle e_j, w \rangle = f(e_j)$ for each $j$, and two linear maps that agree on a basis are equal. And there is only one such $w$: if $w'$ does the same, then $w - w'$ is perpendicular to everything, also to itself.

[^orthonormal]: Vectors of length $1$, any two of them perpendicular. See [What does the procedure of Gram and Schmidt give?](/read/dev.lin.nearest.steps.parabola-and-lines)

So in finite dimension an inner product matches the vectors with [the measurements][^dual], one to one. (Over $\mathbb{C}$ the matching conjugates numbers: if $w$ gives $f$, then $cw$ gives $\overline c f$.)

[^dual]: For a space without a product the measurements form a second space, the dual space, and no isomorphism between the two is distinguished. See [Why does only the second dual come for free?](/read/dev.lin.dual.second.baskets-and-prices)

::drills measures

## To the other side

Let $V$ have finite dimension, and let $T$ be an operator on $V$, that is, a linear map from $V$ to $V$. Fix a vector $w$. Then $v \mapsto \langle Tv, w \rangle$ is a measurement. So there is exactly one vector that gives it. Call it $T^*w$.

:::atom lin.spectral.adjoint | The adjoint of an operator
Let $V$ be an inner product space of finite dimension over $\mathbb{R}$ or $\mathbb{C}$, and let $T$ be an operator on $V$. There is exactly one map $T^* \colon V \to V$ with

$$\langle Tv, w \rangle = \langle v, T^*w \rangle \qquad \text{for all } v, w \in V .$$

It is linear, and it is called the *adjoint* of $T$. In an orthonormal basis its matrix is the conjugate transpose of the matrix of $T$. Moreover $(T^*)^* = T$ and $(ST)^* = T^*S^*$. An operator with $T^* = T$ is called *self-adjoint*, and one with $T^*T = TT^*$ is called *normal*.
:::

:::aloud
$T^*$ | T star, or: the adjoint of T
$(ST)^* = T^*S^*$ | S T, star, is T star S star
:::

The rules follow by moving. For the product, $\langle STv, w \rangle = \langle Tv, S^*w \rangle = \langle v, T^*S^*w \rangle$. If one conjugates the equation of the definition, one gets $\langle T^*w, v \rangle = \langle w, Tv \rangle$, and so $(T^*)^* = T$. And $T^*$ is linear, because $\langle v, T^*(cw + w') \rangle = \langle Tv, cw + w' \rangle = \langle v, cT^*w + T^*w' \rangle$ for all $v$. Now the matrix: the entry of $T$ in the row $i$ and the column $j$ is $\langle Te_j, e_i \rangle = \langle e_j, T^*e_i \rangle$. This is the conjugate of $\langle T^*e_i, e_j \rangle$, the entry of $T^*$ in the row $j$ and the column $i$.

One can often find an adjoint without any matrix.

:::pause
Let $V$ consist of the real functions $a + b\cos x + c\sin x$, with $\langle f, g \rangle = \int_0^{2\pi} f(x)g(x)\,dx$. Let $D$ send each function to its derivative. Find $D^*$.
+++
Integrate by parts: $\int_0^{2\pi} f'g\,dx = f(2\pi)g(2\pi) - f(0)g(0) - \int_0^{2\pi} fg'\,dx$. The functions have the same values at $0$ and at $2\pi$. So $\langle Df, g \rangle = \langle f, -Dg \rangle$, and $D^* = -D$.
:::

::drills adjoints

Take an operator and two vectors of your own.

::live lin-spectral/other-side show=move

## The tests

When does $Tv = b$ have a solution? A *test* is a vector $w$ that is perpendicular to all $Tv$. If $b$ is some $Tv$, it must be perpendicular to $w$.

:::pause
Show that $w$ is a test exactly if $T^*w = 0$.
+++
$T^*w = 0$ says that $\langle v, T^*w \rangle = 0$ for all $v$. (For the converse take $v = T^*w$.) And this is $\langle Tv, w \rangle = 0$ for all $v$.
:::

So one finds [all tests][^tests] by solving [one equation][^lamps]. And there are enough of them. For a subspace $U$ let $U^\perp$ be the space of all vectors that are perpendicular to every vector of $U$.

[^tests]: ![tests]
  Here the vectors $Tv$ fill a plane, as in the system of the beginning. The line perpendicular to it consists of the tests. $b$ lies in the plane, so it is perpendicular to the line. $b'$ is not.

[^lamps]: Over any field, and without a product, the tests are measurements, and the dual map finds them. In a puzzle with lamps and buttons they show that all lamps can be switched on, without telling how. See [What does a map become among the measurements?](/read/dev.lin.dual.transpose.all-lamps-on)

:::atom lin.spectral.kernel-image | The kernel of the adjoint
Let $T$ be an operator on an inner product space $V$ of finite dimension over $\mathbb{R}$ or $\mathbb{C}$. Then

$$\ker T^* = (\operatorname{im} T)^\perp, \qquad \operatorname{im} T^* = (\ker T)^\perp .$$

So $V = \operatorname{im} T \oplus \ker T^*$, and $T$ and $T^*$ have the same rank. The equation $Tv = b$ has a solution if and only if $b$ is perpendicular to every solution of $T^*w = 0$.
:::

:::aloud
$\ker T^*$ | the kernel of T star
$(\operatorname{im} T)^\perp$ | the image of T, perp
$V = \operatorname{im} T \oplus \ker T^*$ | V is the direct sum of the image of T and the kernel of T star
:::

The first equation is the last question. Take perpendicular spaces on both sides: $\operatorname{im} T = (\ker T^*)^\perp$. So the tests are enough. The second equation is this one, with $T^*$ in the place of $T$.

::proofs read-twice

Look again at the system of the beginning. Read it as an operator on $\mathbb{R}^3$ that does not use the third number: $T(x, y, z) = (x - y, 2y, x + y)$. Its matrix and the transposed one are

$$\begin{pmatrix} 1 & -1 & 0 \\ 0 & 2 & 0 \\ 1 & 1 & 0 \end{pmatrix}, \qquad \begin{pmatrix} 1 & 0 & 1 \\ -1 & 2 & 1 \\ 0 & 0 & 0 \end{pmatrix} .$$

The second one sends exactly the multiples of $(1, 1, -1)$ to $0$. So there is only one test, up to a factor, and it is enough.

And the derivative: $Df = b$ has a solution in our space of functions exactly if $b$ is perpendicular to the kernel of $D^* = -D$. This kernel consists of the constants. So the test is $\int_0^{2\pi} b(x)\,dx = 0$. *In finite dimension, what an operator forgets and what it misses have the same size:* $T$ and $T^*$ have the same rank, so their kernels have the same dimension. The ten equations of your guess have three independent tests.

::drills tests

Now three equations of your own, with all their tests.

::live lin-spectral/own-test

## Without an adjoint

All this began with a basis of finitely many vectors.

:::atom lin.spectral.false-adjoint | Has every operator an adjoint?
Let $V$ be an inner product space over $\mathbb{R}$, and let $T$ be an operator on $V$. Then there is an operator $A$ on $V$ with $\langle Tx, y \rangle = \langle x, Ay \rangle$ for all $x, y \in V$.
:::

This is false. Let $V$ consist of the infinite lists $x = (x_0, x_1, x_2, \dots)$ of real numbers with only finitely many entries other than $0$, with $\langle x, y \rangle = \sum x_iy_i$. Let $e_i$ be the list with $1$ at the place $i$ and $0$ elsewhere, and let $Tx = (x_0 + x_1 + x_2 + \cdots)\,e_0$.

:::pause
Suppose that $A$ is an adjoint. Which entries has $Ae_0$?
+++
The entry at the place $i$ is $\langle e_i, Ae_0 \rangle = \langle Te_i, e_0 \rangle = \langle e_0, e_0 \rangle = 1$. So all entries are $1$. But such a list is not in $V$.
:::

The measurement "add up all entries" is linear, but no vector of $V$ gives it. Other operators on this space do have an adjoint. Exchange $x_0$ with $x_1$, $x_2$ with $x_3$, and so on: this operator is its own adjoint.

::drills missing

:::write whole-proof proof | Tests that are enough
Let $V$ be an inner product space of finite dimension, $f \colon V \to K$ a linear functional, and $T$ an operator on $V$ with the adjoint $T^*$. Prove without looking back:

(a) There is exactly one $w$ with $f(v) = \langle v, w \rangle$ for all $v$.

(b) $\ker T^* = (\operatorname{im} T)^\perp$.

(c) $Tv = b$ has a solution exactly if $b$ is perpendicular to every $w$ with $T^*w = 0$.

(You may use that $V$ has an orthonormal basis, and that $(U^\perp)^\perp = U$ for each subspace $U$.)
+++ hint
(a) Which numbers must $\langle e_j, w \rangle$ be? (c) What does (b) say about $(\ker T^*)^\perp$?
+++
(a) Let $e_1, \dots, e_n$ be an orthonormal basis, and $w = \sum_i \overline{f(e_i)}\,e_i$. Then $\langle e_j, w \rangle = f(e_j)$. Both sides of $f(v) = \langle v, w \rangle$ are linear in $v$, and they agree on a basis. So they are equal. If $w'$ has the same property, then $\langle v, w - w' \rangle = 0$ for all $v$. For $v = w - w'$ this gives $w = w'$.

(b) $T^*w = 0$ holds exactly if $\langle v, T^*w \rangle = 0$ for all $v$, that is, if $\langle Tv, w \rangle = 0$ for all $v$. This says that $w$ is perpendicular to the image of $T$.

(c) By (b) $(\ker T^*)^\perp = ((\operatorname{im} T)^\perp)^\perp = \operatorname{im} T$. So $b$ lies in the image exactly if it is perpendicular to the kernel of $T^*$.
:::

:::recall guess
This was your guess for the ten equations:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a space of finite dimension with an inner product each linear map to the numbers is the product with one vector.
- The adjoint does in the second place what $T$ does in the first: $\langle Tv, w \rangle = \langle v, T^*w \rangle$. In an orthonormal basis one transposes the matrix and conjugates its entries.
- In finite dimension $Tv = b$ has a solution exactly if $b$ is perpendicular to the kernel of $T^*$. For an operator there are as many independent tests as independent solutions of $Tv = 0$.
- In infinite dimension an operator may have no adjoint.
:::

## Problems

:::write fixed-weights proof | What stays the same from evening to evening
Let $T$ be an operator on an inner product space $V$ of finite dimension.

(a) Show that $T(U) \subseteq U$ exactly if $T^*(U^\perp) \subseteq U^\perp$, for a subspace $U$.

(b) Show that $\lambda$ is an eigenvalue of $T$ exactly if $\overline\lambda$ is one of $T^*$.

(c) Somebody is each evening in one of $n$ places. From the place $i$ they go on to the place $j$ with the probability $p_{ij}$, wherever they were before, and $p_{i1} + \dots + p_{in} = 1$ for each $i$. Let $P$ be the matrix of these numbers. Find an eigenvector of $P$ at once. What does (b) say about $P^{\mathsf T}$, its adjoint for the usual product on $\mathbb{R}^n$?

(d) Let $P = \begin{pmatrix} 0.5 & 0.5 \\ 0.2 & 0.8 \end{pmatrix}$. Find weights $w_1, w_2 \ge 0$ with the sum $1$ and $P^{\mathsf T}w = w$. What do they mean?
+++ hint
(b) Write $T - \lambda$ for the operator $v \mapsto Tv - \lambda v$. $\lambda$ is an eigenvalue exactly if it is not injective. What is its adjoint? (c) For which vector does every row give the same number?
+++
(a) Let $T(U) \subseteq U$, $w \in U^\perp$ and $u \in U$. Then $\langle u, T^*w \rangle = \langle Tu, w \rangle = 0$. So $T^*w \in U^\perp$. For the other direction apply this to $T^*$ and $U^\perp$, because $(T^*)^* = T$ and $(U^\perp)^\perp = U$.

(b) $(T - \lambda)^* = T^* - \overline\lambda$, for $\langle \lambda v, w \rangle = \langle v, \overline\lambda w \rangle$. An operator and its adjoint have the same rank, so their kernels have the same dimension. So one of them is not $0$ exactly if the other is not.

(c) $P$ sends the column of ones to itself, because each row has the sum $1$. So $1$ is an eigenvalue of $P$, and by (b) also of $P^{\mathsf T}$. There is a $w \ne 0$ with $P^{\mathsf T}w = w$.

(d) The equation $0.5\,w_1 + 0.2\,w_2 = w_1$ gives $0.2\,w_2 = 0.5\,w_1$, so $w = \left(\frac27, \frac57\right)$. If the person is in the two places with these probabilities on one evening, the same holds on the next evening, and on all later ones. *For the eigenvalue $1$ the eigenvector of $P$ was trivial. The one of its adjoint tells something.*
:::

:::write going-round proof | Heights and round trips
Take a finite graph, and give each edge a direction. Let $V$ be the space of all real functions on the vertices, and $E$ the space of all real functions on the edges, both with the sum of the products of the values as inner product. For a function $h$ of $V$, the *heights*, let $dh$ be the function on the edges that gives the number $h(q) - h(p)$ to each edge that goes from $p$ to $q$.

(a) Here two spaces occur. Find the map $d^* \colon E \to V$ with $\langle dh, g \rangle = \langle h, d^*g \rangle$. What does $d^*g = 0$ say, if $g$ tells how much water flows along each edge?

(b) Somebody gives you a function $b$ on the edges and claims that it consists of differences of heights. Which tests must $b$ pass, and why are they enough?

(c) Go round a closed path, and add up the numbers $b$ on its edges, with a minus sign where you go against the direction. Show that this sum is $\langle b, g \rangle$ for a test $g$.

(d) Let the graph be a triangle. Show that there is only one test, up to a factor. In [Which solution is best when none exists?](/read/dev.lin.nearest.best.three-points) a team $A$ beat $B$ by $3$, $B$ beat $C$ by $2$, and $C$ beat $A$ by $1$. Can these results be differences of strengths?
+++ hint
(a) Fix a vertex $r$. In which terms of $\langle dh, g \rangle$ does the number $h(r)$ occur?
+++
(a) $\langle dh, g \rangle$ is the sum of $(h(q) - h(p))\,g(e)$ over all edges $e$, where $e$ goes from $p$ to $q$. Fix a vertex $r$. The number $h(r)$ is multiplied by what arrives at $r$ minus what leaves it. So $(d^*g)(r)$ is the sum of $g$ over the edges that end at $r$ minus the sum over those that begin at $r$. $d^*g = 0$ says that nothing is lost or gained at any vertex: what flows in flows out.

(b) $b$ must be perpendicular to each $g$ with $d^*g = 0$. They are enough by the same proof as for operators: the kernel of $d^*$ is $(\operatorname{im} d)^\perp$, and $((\operatorname{im} d)^\perp)^\perp = \operatorname{im} d$ in $E$.

(c) Let $g$ be the number of times that the path uses each edge, where the uses against the direction count negatively. At each vertex the path arrives as often as it leaves. So $d^*g = 0$, and the sum is $\langle b, g \rangle$.

(d) If one turns an edge round, the numbers of $b$, $dh$ and $g$ on it only change their sign, and all products stay the same. So let the edges go round the triangle. $d^*g = 0$ says at each vertex that the two numbers there are equal, so $g$ is constant. The test is that the sum of $b$ is $0$. The results $3, 2, 1$ of the three teams have the sum $6$, so they are not differences of strengths. *Differences of heights and round trips are perpendicular to each other.*
:::

:::write commutator-tests proof | Which matrices are commutators with a given one?
Let $A$ be a real $n$ by $n$ matrix, $n \ge 1$. On the space of all real $n$ by $n$ matrices take $\langle X, Y \rangle = \operatorname{tr}(XY^{\mathsf T})$, the sum of the products of the entries, and let $T(X) = AX - XA$.

(a) Show that $T^*(Y) = A^{\mathsf T}Y - YA^{\mathsf T}$.

(b) Show that $B = AX - XA$ has a solution $X$ exactly if $\operatorname{tr}(BZ) = 0$ for every matrix $Z$ that commutes with $A$.

(c) Which $B$ are these if $A$ is diagonal with $n$ different entries?

(d) Show that $I$ is never of this form.
+++ hint
(a) $\operatorname{tr}(CD) = \operatorname{tr}(DC)$. (b) Let $Z = Y^{\mathsf T}$.
+++
(a) $\langle AX, Y \rangle = \operatorname{tr}(AXY^{\mathsf T}) = \operatorname{tr}(XY^{\mathsf T}A) = \langle X, A^{\mathsf T}Y \rangle$, because $(A^{\mathsf T}Y)^{\mathsf T} = Y^{\mathsf T}A$. And $\langle XA, Y \rangle = \operatorname{tr}(XAY^{\mathsf T}) = \langle X, YA^{\mathsf T} \rangle$. Subtract.

(b) There is a solution exactly if $\langle B, Y \rangle = 0$ for all $Y$ with $A^{\mathsf T}Y = YA^{\mathsf T}$. Put $Z = Y^{\mathsf T}$. Then the condition on $Y$, transposed, is $ZA = AZ$, and $\langle B, Y \rangle = \operatorname{tr}(BZ)$.

(c) The matrices that commute with $A$ are the diagonal ones, for $AZ = ZA$ says $(a_i - a_j)z_{ij} = 0$ for all $i$ and $j$. So $\operatorname{tr}(BZ) = \sum b_{ii}z_{ii}$ must be $0$ for all numbers $z_{ii}$. These are the $B$ with only zeros on the diagonal.

(d) $Z = I$ commutes with $A$, and $\operatorname{tr}(I \cdot I) = n \ne 0$. *One failed test is enough to say no. To say yes, $B$ must pass a whole basis of the tests.*
:::
