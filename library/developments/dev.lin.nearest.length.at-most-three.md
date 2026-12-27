---
id: dev.lin.nearest.length.at-most-three
title: What does positivity add?
status: draft
commission: the reading "what-does-positivity-add" of the inquiry "nearest" in docs/proposals/levels (issue 1297)
checks: dev.lin.nearest.length.at-most-three/checks/
mathematics: dev.lin.nearest.length.at-most-three/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Three real numbers satisfy $x^2 + y^2 + z^2 = 1$. How large can $x + 2y + 2z$ be?

Try. For $(1, 0, 0)$ one gets $1$. For $(0, 1, 0)$ one gets $2$. For $(0, 0.7, 0.7)$ the squares give a little less than $1$, and one gets $2.8$. If all three are different from $0$, one can do a little better still. But where does it end? One cannot try all points of a sphere.

:::write guess line | Write your guess
What is the largest value? Can you say in one line why no point gives more?
:::

## A product that is positive

A [symmetric bilinear form][^form] tells which vectors are perpendicular. Now we ask for one thing more: the product of a vector with itself shall be positive, except for $0$. For this one needs numbers for which "positive" has a meaning.

[^form]: A number $b(v, w)$ for two vectors, linear in each of them, with $b(v, w) = b(w, v)$. See [What does a form say without lengths?](/read/dev.lin.nearest.form.perpendicular-to-itself)

:::pause
Over the complex numbers there is a difficulty. Suppose that $b$ is linear in both places and $b(x, x) > 0$. What is $b(ix, ix)$?
+++
$i \cdot i \cdot b(x, x) = -b(x, x)$, which is negative. So over $\mathbb{C}$ a form that is linear in both places cannot be positive, unless $0$ is the only vector. The way out: let a number leave the second place *conjugated*. Then the factor is $i \cdot \overline{i} = 1$.
:::

:::atom lin.rail.inner | Inner products
Let $K$ be $\mathbb{R}$ or $\mathbb{C}$, and let $V$ be a vector space over $K$. An *inner product* on $V$ gives a number $\langle x, y \rangle \in K$ for all $x, y \in V$, with three properties.

(a) It is linear in the first argument: $\langle ax + a^\prime x^\prime, y \rangle = a\langle x, y \rangle + a^\prime\langle x^\prime, y \rangle$.

(b) Exchanging the arguments conjugates the value: $\langle y, x \rangle = \overline{\langle x, y \rangle}$. Over $\mathbb{R}$ this says that the value stays the same.

(c) $\langle x, x \rangle$ is a real number with $\langle x, x \rangle \ge 0$, and $\langle x, x \rangle = 0$ only for $x = 0$.

A space with an inner product is called an *inner product space*.
:::

So $\langle x, ay \rangle = \overline{a}\,\langle x, y \rangle$. (Some authors make the second argument the linear one. Look before you calculate with a formula from another book.)

The *standard example* on $K^n$ is $\langle x, y \rangle = x_1\overline{y_1} + \dots + x_n\overline{y_n}$. There $\langle x, x \rangle = |x_1|^2 + \dots + |x_n|^2$.

:::atom lin.rail.length | The length of a vector
Let $V$ be an inner product space over $\mathbb{R}$ or $\mathbb{C}$. The *length*, or *norm*, of a vector $v \in V$ is $\|v\| = \sqrt{\langle v, v \rangle}$. For a number $a$ we have $\|av\| = |a|\,\|v\|$. A vector of length $1$ is called a *unit vector*.
:::

:::aloud
$\langle x, y \rangle$ | the inner product of x and y
$\overline{y}$ | y bar
$\|v\|$ | the norm of v
:::

:::atom lin.rail.right | Orthogonal vectors
Let $V$ be an inner product space. Vectors $v, w \in V$ are *orthogonal*, or *perpendicular*, if $\langle v, w \rangle = 0$. Then also $\langle w, v \rangle = 0$. The vector $0$ is orthogonal to every vector, and it is the only vector that is orthogonal to itself.
:::

::drills products

## What is left has a length too

If two vectors are perpendicular, [Pythagoras][^pythagoras] holds, in every space with an inner product.

[^pythagoras]: Expand $\langle v + w, v + w \rangle = \|v\|^2 + \langle v, w \rangle + \langle w, v \rangle + \|w\|^2$. The two terms in the middle are $0$.

:::atom lin.rail.pythagoras | The theorem of Pythagoras
Let $v$ and $w$ be orthogonal vectors in an inner product space over $\mathbb{R}$ or $\mathbb{C}$. Then

$$\|v + w\|^2 = \|v\|^2 + \|w\|^2 .$$
:::

And if they are not perpendicular? Then one can make them so. Let $w \ne 0$. Take away from $v$ a multiple of $w$, so that [the rest is perpendicular to $w$][^rest].

[^rest]: ![rest]
  The vector $v$ is $aw$ and a rest $r$ that is perpendicular to $w$. So $aw$ is not longer than $v$.

:::pause
For which number $a$ is $r = v - aw$ perpendicular to $w$? And what does Pythagoras say about $v = aw + r$?
+++
$\langle v - aw, w \rangle = \langle v, w \rangle - a\,\|w\|^2$. This is $0$ for $a = \dfrac{\langle v, w \rangle}{\|w\|^2}$. Then

$$\begin{aligned} \|v\|^2 &= |a|^2\|w\|^2 + \|r\|^2 \\ &\ge |a|^2\|w\|^2 = \frac{|\langle v, w \rangle|^2}{\|w\|^2} . \end{aligned}$$

Multiply by $\|w\|^2$ and take roots: $|\langle v, w \rangle| \le \|v\|\,\|w\|$. We have thrown away only $\|r\|^2$. So there is equality exactly if $r = 0$.
:::

:::atom lin.nearest.cauchy-schwarz | The inequality of Cauchy and Schwarz
Let $V$ be an inner product space over $\mathbb{R}$ or $\mathbb{C}$, of any dimension, and let $v, w \in V$.

(a) $|\langle v, w \rangle| \le \|v\|\,\|w\|$. Equality holds if and only if $v$ and $w$ are dependent.

(b) $\|v + w\| \le \|v\| + \|w\|$.

(c) With the distance $d(v, w) = \|v - w\|$ we have $d(u, w) \le d(u, v) + d(v, w)$ for all $u, v, w \in V$.
:::

(For (b) expand $\|v + w\|^2$ and use (a). For (c) use (b) with $u - v$ and $v - w$. You will write out the proof below, with the case $w = 0$.)

::live lin-nearest/own-rest

Now the question at the beginning takes one line. Read the sum as a product of two vectors:

$$\begin{aligned} x + 2y + 2z &= \langle (x, y, z), (1, 2, 2) \rangle \\ &\le 1 \cdot \sqrt{1 + 4 + 4} = 3 . \end{aligned}$$

And $3$ is reached where the two vectors point in the same direction, at $\left(\tfrac13, \tfrac23, \tfrac23\right)$. *To bound a sum, read it as a product.* The art is to see which two vectors.

Part (c) says that a detour is never shorter. Also $d(v, w) = d(w, v)$, and $d(v, w) = 0$ only for $v = w$. So every space with an inner product is a space with [distances][^distances], and one can speak of limits there.

[^distances]: See [What can be said with distances alone?](/read/dev.ana.near.limits.distances-alone)

::drills bounds

## Do the lengths know the product?

The product gives the lengths. Suppose somebody can only measure lengths. Can they find the product of $v$ and $w$?

:::pause
Work over the real numbers. Expand $\|v + w\|^2$ and $\|v - w\|^2$. What is their difference? What is their sum?
+++
$\|v \pm w\|^2 = \|v\|^2 \pm 2\langle v, w \rangle + \|w\|^2$. So the difference is $4\langle v, w \rangle$: two lengths are enough, those of $v + w$ and $v - w$. And the sum is $2\|v\|^2 + 2\|w\|^2$. In it the product does not occur.
:::

$v + w$ and $v - w$ are the [two diagonals][^diagonals] of a parallelogram with the sides $v$ and $w$.

[^diagonals]: ![diagonals]
  The squares of the two diagonals together are as large as the squares of all four sides.

:::atom lin.nearest.polarisation | Lengths know the inner product
Let $V$ be an inner product space over $\mathbb{R}$ or $\mathbb{C}$, and let $v, w \in V$.

(a) $\|v + w\|^2 + \|v - w\|^2 = 2\|v\|^2 + 2\|w\|^2$ (the *rule of the parallelogram*).

(b) Over $\mathbb{R}$ we have $4\langle v, w \rangle = \|v + w\|^2 - \|v - w\|^2$. Over $\mathbb{C}$ we have

$$\begin{aligned} 4\langle v, w \rangle = {} &\|v + w\|^2 - \|v - w\|^2 \\ &+ i\,\|v + iw\|^2 - i\,\|v - iw\|^2 . \end{aligned}$$

(c) If $W$ is another inner product space over the same field and $T \colon V \to W$ is linear with $\|Tv\| = \|v\|$ for all $v \in V$, then $\langle Tv, Tw \rangle = \langle v, w \rangle$ for all $v, w \in V$.
:::

Over $\mathbb{C}$ the first difference gives $4$ times the real part of $\langle v, w \rangle$, and the second gives the imaginary part. For (c) note that $T(v + w) = Tv + Tw$, so $T$ keeps all lengths that occur in (b).

Part (c) is a small surprise. *A linear map that keeps all lengths keeps all right angles too.*

::drills lengths

## Does every length come from a product?

Part (b) computes the product from the lengths. So perhaps one can start with any reasonable way to measure lengths, and find a product behind it.

:::atom lin.nearest.false-norm | Does every way to measure lengths come from an inner product?
Let $V$ be a real vector space, and let $N \colon V \to \mathbb{R}$ satisfy $N(v) > 0$ for $v \ne 0$, $N(cv) = |c|\,N(v)$ and $N(v + w) \le N(v) + N(w)$ for all $v, w \in V$ and $c \in \mathbb{R}$. Then there is an inner product on $V$ with $N(v) = \sqrt{\langle v, v \rangle}$ for all $v$.
:::

:::pause
A machine moves a tool with two motors, one for each coordinate, both at the same time and each with the speed $1$. The time it needs to move by $(x, y)$ is the larger of $|x|$ and $|y|$. Call it $N(x, y)$. Does it come from an inner product? Test one parallelogram.
+++
No. Take $v = (1, 0)$ and $w = (0, 1)$. Then $N(v + w) = N(1, 1) = 1$ and $N(v - w) = N(1, -1) = 1$. So [the two diagonals][^square] give $1 + 1 = 2$, but the four sides give $4$. The rule of the parallelogram fails.
:::

[^square]: ![square]
  Measured by the larger coordinate, the sides and the diagonals of this square all have the length $1$.

So the claim is false. *One parallelogram is enough to refute a product.* And if all parallelograms obey the rule? Then there is a product. Jordan and von Neumann [proved this in 1935](https://doi.org/10.2307/1968653). It is harder, and we do not need it here.

::drills other-lengths

::live lin-nearest/own-rule

:::write whole-proof proof | The inequality and its equality
Let $V$ be an inner product space over $\mathbb{R}$ or $\mathbb{C}$. Prove without looking back:

(a) $|\langle v, w \rangle| \le \|v\|\,\|w\|$ for all $v, w \in V$.

(b) Equality holds exactly if $v$ and $w$ are dependent.

(c) $\|v + w\| \le \|v\| + \|w\|$.
+++ hint
(a) Take the part along $w$ away from $v$. Do not forget $w = 0$.
+++
(a) If $w = 0$, both sides are $0$. Let $w \ne 0$, put $a = \langle v, w \rangle / \|w\|^2$ and $r = v - aw$. Then $\langle r, w \rangle = 0$. By the theorem of Pythagoras

$$\|v\|^2 = \|aw\|^2 + \|r\|^2 = \frac{|\langle v, w \rangle|^2}{\|w\|^2} + \|r\|^2 .$$

As $\|r\|^2 \ge 0$, the inequality follows.

(b) If $w = 0$, there is equality, and $v$ and $w$ are dependent. Let $w \ne 0$. By (a) there is equality exactly if $r = 0$. If $r = 0$, then $v = aw$. Conversely, if $v$ and $w$ are dependent and $w \ne 0$, then $v = cw$ for a number $c$, so $a = c$ and $r = 0$.

(c) $\|v + w\|^2 = \|v\|^2 + 2\operatorname{Re}\langle v, w \rangle + \|w\|^2$. The real part of a number is at most its absolute value. So by (a) this is at most $\|v\|^2 + 2\|v\|\,\|w\| + \|w\|^2 = (\|v\| + \|w\|)^2$. Take roots.
:::

:::recall guess
This was your guess about $x + 2y + 2z$:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An inner product is linear in the first place, exchanging the two vectors conjugates it (over $\mathbb{R}$ it changes nothing), and every vector except $0$ has a positive product with itself.
- The product of two vectors is, in absolute value, at most the product of their lengths. Equality holds exactly for dependent vectors.
- The proof splits $v$ into a part along $w$ and a rest that is perpendicular to $w$. The rest has a length too, and its square is not negative.
- The lengths determine the product. A way to measure lengths that violates the rule of the parallelogram comes from no product.
:::

## Problems

:::write matrices-with-a-length proof | Matrices with a length
For real $n$ by $n$ matrices, $n \ge 1$, put $\langle A, B \rangle = \operatorname{tr}(B^{\mathsf T}A)$, where the trace $\operatorname{tr}$ is the sum of the diagonal entries.

(a) Show that this is an inner product, and that $\|A\|^2$ is the sum of the squares of all entries of $A$.

(b) Show that $|\operatorname{tr} A| \le \sqrt{n}\,\|A\|$. For which matrices is this an equality?

(c) Show that $\|AB\| \le \|A\|\,\|B\|$.
+++ hint
(b) $\operatorname{tr} A$ is the product of $A$ with which matrix? (c) Each entry of $AB$ is a product of two lists.
+++
(a) The entry of $B^{\mathsf T}A$ in the place $(j, j)$ is $\sum_i b_{ij}a_{ij}$. So $\langle A, B \rangle$ is the sum of all $a_{ij}b_{ij}$: the standard inner product of the lists of the $n^2$ entries.

(b) $\operatorname{tr} A = \langle A, I \rangle$ and $\|I\| = \sqrt{n}$. This is the inequality of Cauchy and Schwarz. As $I \ne 0$, there is equality exactly if $A$ is a multiple of $I$.

(c) The entry $c_{ij}$ of $AB$ is the product of the row $i$ of $A$ and the column $j$ of $B$. So $c_{ij}^2 \le p_iq_j$, where $p_i$ is the sum of the squares in the row $i$ of $A$, and $q_j$ is the sum of the squares in the column $j$ of $B$. Add over all $i$ and $j$: $\|AB\|^2 \le (p_1 + \dots + p_n)(q_1 + \dots + q_n) = \|A\|^2\|B\|^2$.
:::

:::write averages proof | The average knows less
Let $x_1, \dots, x_n$ be real numbers, $n \ge 1$.

(a) Show that the square of the average is at most the average of the squares. When are they equal?

(b) Somebody drives $n$ stretches of the same length with the speeds $x_1, \dots, x_n > 0$. Show that $(x_1 + \dots + x_n)\left(\frac{1}{x_1} + \dots + \frac{1}{x_n}\right) \ge n^2$, and that the average speed of the whole journey is at most the average of the $n$ speeds.

(c) A class is divided into $n$ groups of the sizes $x_1, \dots, x_n > 0$. Ask each *group* for its size, and take the average. Then ask each *pupil* for the size of their group, and take the average. Which one is larger, and when are they equal?
+++ hint
(b) Which two lists have the product $n$? (c) How often is the number $x_1$ named by pupils?
+++
(a) Take the product with $(1, \dots, 1)$: $(x_1 + \dots + x_n)^2 \le n\,(x_1^2 + \dots + x_n^2)$. Divide by $n^2$. There is equality exactly if the list is a multiple of $(1, \dots, 1)$, that is, if all $x_i$ are equal.

(b) Take the lists with the entries $\sqrt{x_i}$ and $1/\sqrt{x_i}$. Their product is $n$. The squares of their lengths are the two sums. If each stretch has the length $1$, the journey takes the time $\frac{1}{x_1} + \dots + \frac{1}{x_n}$, and the average speed is $n$ divided by this. By the inequality this is at most $\frac{x_1 + \dots + x_n}{n}$.

(c) The groups give $\frac{x_1 + \dots + x_n}{n}$. The number $x_i$ is named by $x_i$ pupils. So the pupils give $\frac{x_1^2 + \dots + x_n^2}{x_1 + \dots + x_n}$. By (a) this is at least the average of the groups, and it is larger as soon as two groups have different sizes. *For the same reason passengers find their buses fuller, on average, than the bus company says.*
:::

:::write obtuse proof | How many vectors can avoid each other?
In $\mathbb{R}^n$ with the standard inner product let $v_1, \dots, v_m$ be vectors with $\langle v_i, v_j \rangle < 0$ for all $i \ne j$. So any two of them form an angle larger than a right angle. How large can $m$ be?

(a) Find three such vectors in $\mathbb{R}^2$, and four in $\mathbb{R}^3$.

(b) Let $w = v_m$, and let $r_i = v_i - a_iw$ be the rest of $v_i$ that is perpendicular to $w$, for $i < m$. Show that $\langle r_i, r_j \rangle < 0$ for $i \ne j$.

(c) Show that $m \le n + 1$, for $n \ge 1$. Is $m = n + 1$ possible for every $n$?
+++ hint
(b) Calculate $\langle r_i, r_j \rangle$ with $a_i = \langle v_i, w \rangle / \|w\|^2$. Which sign has $a_ia_j$?
+++
(a) In the plane $(1, 0)$, $(-1, 1)$, $(-1, -1)$ do not work, because $\langle(-1, 1), (-1, -1)\rangle = 0$. But $(1, 0)$, $(-1, 2)$, $(-1, -2)$ do. In space take $(1, 1, 1)$, $(1, -1, -1)$, $(-1, 1, -1)$, $(-1, -1, 1)$, with all products $-1$.

(b) Let $m \ge 2$. Then $w \ne 0$, because its product with $v_1$ is not $0$. As $r_j$ is perpendicular to $w$, we get $\langle r_i, r_j \rangle = \langle v_i, r_j \rangle = \langle v_i, v_j \rangle - a_j\langle v_i, w \rangle = \langle v_i, v_j \rangle - a_ia_j\|w\|^2$. Both $a_i$ and $a_j$ are negative, so $a_ia_j > 0$, and the whole is negative.

(c) We show it for every real space with an inner product of the dimension $n \ge 0$, step by step. For $n = 0$ all vectors are $0$, so $m \le 1$. Let $n \ge 1$. If $m \le 1$, there is nothing to show. If $m \ge 2$, then $w \ne 0$. The $m - 1$ vectors $r_1, \dots, r_{m-1}$ lie in the space of all vectors perpendicular to $w$. This is the kernel of the linear map $\langle \cdot, w \rangle \ne 0$, so it has the dimension $n - 1$. The calculation in (b) holds in every real inner product space, so the $r_i$ avoid each other in the same way. So $m - 1 \le n$.

And $n + 1$ is possible. With $u = (1, \dots, 1)$ take $-u$ and the $n$ vectors $2n\,e_i - u$. The product of $-u$ with each of them is $-2n + n = -n$, and two of the others have the product $-2n - 2n + n = -3n$. *Taking a part away was the idea of the first proof. Here it takes a dimension away.*
:::
