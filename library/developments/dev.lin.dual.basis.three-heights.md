---
id: dev.lin.dual.basis.three-heights
title: Which measurements read off the coordinates?
status: draft
commission: the reading "which-basis-measures-basis" of the inquiry "dual" in docs/proposals/levels (issue 1297)
checks: dev.lin.dual.basis.three-heights/checks/
mathematics: dev.lin.dual.basis.three-heights/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You want to know the area under a parabola, between $0$ and $1$. You may measure [its height at three places][^heights]. Measure at $0$, at $\frac12$ and at $1$. Count the middle height four times, and divide the sum by $6$:

$$\int_0^1 p(x)\,dx = \frac{p(0) + 4p(\frac12) + p(1)}6 .$$

This is not an approximation. It is the exact area, for every parabola. (If the curve runs below the axis, area counts as negative there.) Try it with $p(x) = x^2$: the sum is $0 + 1 + 1$, and a sixth of it is $\frac13$.

[^heights]: ![heights]
  Three heights, and the area that they know. The rule is called Simpson's rule.

Three heights fix a parabola. So it is clear that they know the area *somehow*. But why by such a simple rule, with the same three numbers every time?

:::write guess line
Somebody has measured at $0$, at $\frac14$ and at $1$ instead. Is there again one rule for all parabolas, with three fixed numbers? If so, what would you guess about the numbers?
:::

## Questions with a number as answer

A polynomial $p(x) = a + bx + cx^2$ with real coefficients is a vector, in a space $P$ of dimension $3$. The height $p(\frac12)$ is a number that belongs to it, and so is the area. Both respect sums and multiples. They are linear maps, from $P$ to the scalars.

:::atom lin.maps.functional | Linear functional
Let $V$ be a vector space over a field $K$. A *linear functional* on $V$ is a linear map $f : V \to K$. So $f(v + w) = f(v) + f(w)$ and $f(av) = a\,f(v)$ for all $v, w \in V$ and $a \in K$.
:::

Think of a functional as a *measurement*: a question about a vector that has a number as its answer. For a polynomial one can ask for its height at a place, its slope at a place, one of its coefficients, or its area between two places. Not every question with a number as answer is linear, and one has to check. On this page a measurement is always linear.

Now comes a small step with large consequences. Measurements can themselves be added and scaled. "Four times the height at $\frac12$, plus the height at $1$" is again a measurement. So the measurements are vectors too.

:::atom cat.bidual.dual | The dual space
Let $V$ be a vector space over a field $K$. The *dual space* $V^*$ is the set of all linear functionals $f : V \to K$, with $(f + g)(v) = f(v) + g(v)$ and $(af)(v) = a\,f(v)$ for $f, g \in V^*$, $a \in K$ and $v \in V$. It is again a vector space over $K$.
:::

:::aloud
$V^*$ | V star, or: the dual of V
$f : V \to K$ | f, from V to K
$\int_0^1 p(x)\,dx$ | the integral of p of x d x, from zero to one
:::

Now we can say what Simpson's rule is. It is an equation between vectors of $P^*$: the area is a *combination* of three heights. So we should ask for a basis of $P^*$.

::drills measure

## One question for each coordinate

Let $V$ have a basis. Which measurements does the basis give us? The coordinates.

:::atom lin.maps.dual | Dual vectors of a basis
Let $(b_i)_{i \in I}$ be a basis of a vector space $V$ over a field $K$. For $j \in I$ the *dual vector* $b_j^*$ is the linear functional on $V$ with

$$b_j^*(b_j) = 1, \qquad b_j^*(b_i) = 0 \text{ for } i \ne j .$$

It sends each vector to its coordinate at $b_j$.
:::

:::aloud
$b_j^*$ | b j star
:::

There is exactly one such functional, since [on a basis one may choose the values, and they decide the map](/read/dev.lin.bases.maps.any-values). For the basis $1, x, x^2$ of $P$ the dual vectors are "the coefficient of $1$", "the coefficient of $x$" and "the coefficient of $x^2$".

Now let the basis be finite. What can one say about *any* measurement $f$? By linearity $f(\sum a_i b_i) = \sum a_i\,f(b_i)$. The number $a_i$ is what $b_i^*$ measures. So $f$ is put together from the dual vectors, and the weights are the values $f(b_i)$.

:::atom cat.bidual.finite | The dual basis
Let $V$ be a vector space over a field, with a finite basis $b_1, \dots, b_n$. Then the dual vectors $b_1^*, \dots, b_n^*$ form a basis of $V^*$, the *dual basis*. So $\dim V^* = \dim V$. Every $f \in V^*$ and every $v \in V$ satisfy

$$f = \sum_i f(b_i)\,b_i^*, \qquad v = \sum_i b_i^*(v)\,b_i .$$
:::

They span, as we just saw. They are independent: if $\sum c_i b_i^* = 0$, then apply this to $b_j$, and $c_j = 0$ is left.

Read the two formulas side by side. The functional $f$ is known from its values at the vectors $b_i$, and the vector $v$ is known from the values of the $b_i^*$ at it. Vectors and measurements play the same game, with exchanged roles.

::drills expand

## Heights as a basis

The coefficients are one basis of $P^*$. Are three heights another one? Since $\dim P^* = 3$, it is enough to show that they are independent.

Take the three places $0, \frac12, 1$. There is a parabola with the heights $1, 0, 0$ there, one with $0, 1, 0$, and one with $0, 0, 1$. [This was shown by counting](/read/dev.lin.dimension.equal.two-for-one): only $0$ has the heights $0, 0, 0$, since it would have three roots, and the space of the heights has dimension $3$ as well. Call them $p_1$, $p_2$, $p_3$. Suppose that $c_1 p(0) + c_2 p(\frac12) + c_3 p(1) = 0$ for all $p$ in $P$. Put $p_1$ into it: $c_1 = 0$. In the same way $c_2 = 0$ and $c_3 = 0$.

Nothing here depended on the three places, only that they are different. And in the same way $n$ different places work for the polynomials of degree less than $n$. A height at a chosen place is also called a *sample*.

:::atom lin.dual.eg-samples | On polynomials of bounded degree every linear measurement is a weighted sum of samples
Let $K$ be a field, $P$ the space of the polynomials of degree less than $n$ over $K$, and $a_1, \dots, a_n$ different elements of $K$. Then the functionals $p \mapsto p(a_i)$ form a basis of $P^*$. So for every functional $f$ on $P$ there are weights $w_1, \dots, w_n$ such that for all $p \in P$

$$f(p) = w_1\,p(a_1) + \dots + w_n\,p(a_n),$$

and they are $w_j = f(p_j)$, where $p_j \in P$ has the value $1$ at $a_j$ and $0$ at the other $a_i$.
:::

So this is the secret of the parabola. The area is a measurement. The three heights are a basis of all measurements. So there *must* be three weights, and there is only one choice of them.

To find them one does not even need the $p_j$. Test the rule with $1$, $x$ and $x^2$:

$$\begin{aligned} w_1 + w_2 + w_3 &= 1, \\ \tfrac12 w_2 + w_3 &= \tfrac12, \\ \tfrac14 w_2 + w_3 &= \tfrac13 . \end{aligned}$$

The last two give $w_2 = \frac23$ and $w_3 = \frac16$, and then $w_1 = \frac16$. That is Simpson's rule.

:::pause
Now do it for the places $0$, $\frac14$ and $1$. Does anything surprise you?
+++
The equations are $w_1 + w_2 + w_3 = 1$, $\frac14 w_2 + w_3 = \frac12$ and $\frac1{16} w_2 + w_3 = \frac13$. They give $w_2 = \frac89$, $w_3 = \frac5{18}$ and $w_1 = -\frac16$. So

$$\begin{aligned} & \int_0^1 p(x)\,dx \\ & \quad = -\tfrac16\,p(0) + \tfrac89\,p(\tfrac14) + \tfrac5{18}\,p(1) . \end{aligned}$$

The height at $0$ counts *negatively*. If a parabola is raised at $0$ and held at $\frac14$ and at $1$, [the area gets smaller][^negative].
:::

[^negative]: ![negative]
  The parabola with the heights $1, 0, 0$ at $0, \frac14, 1$. Its area is the weight of the first height. More of it lies below the axis than above.

::live lin-dual/own-places

Simpson's rule has a bonus. It is right for polynomials of degree $3$ too, although nobody asked for it. The polynomial $q(x) = x(x - \frac12)(x - 1)$ has the height $0$ at all three places. Its area is $0$ too, since it is [turned into its negative when $0$ and $1$ change places][^cubic]. And every polynomial of degree $3$ is a multiple of $q$ plus a polynomial from $P$. At degree $4$ the luck ends: for $x^4$ the rule gives $\frac5{24}$, and the area is $\frac15$.

[^cubic]: We have $q(1 - x) = (1 - x)(\frac12 - x)(-x) = -q(x)$. So what lies above the axis on the left lies below it on the right.

::drills samples

## A dual vector looks at all the others

The symbol $b_1^*$ looks as if it belonged to the vector $b_1$. But one vector alone has no coordinate. Look at two bases of the plane that have the same first vector.

:::pause
Let $b_1 = (1, 0)$ and $b_2 = (t, 1)$ in $K^2$, for some scalar $t$. Find $b_1^*(x, y)$ and $b_2^*(x, y)$. Which of them depends on $t$?
+++
We have $(x, y) = (x - ty)\,b_1 + y\,b_2$. So $b_1^*(x, y) = x - ty$, and $b_2^*(x, y) = y$. The vector that was left alone has the dual vector that changes! The reason is [in the zeros][^tilted]: $b_1^*$ is $0$ exactly on the multiples of $b_2$, and these change with $t$. And $b_2^*$ is $0$ exactly on the multiples of $b_1$, which stay. It also has the value $1$ at $(0, 1) = b_2 - t\,b_1$ for every $t$, so it stays the same.
:::

[^tilted]: ![tilted]
  The same vector $b_1$ in two bases, above with $t = 0$ and below with $t = 1$. The thin lines are those on which $b_1^*$ has the values $0$, $1$ and $2$.

::live lin-dual/own-dual

So in a space of dimension at least $2$ the question "what is $v^*$?" has no answer, as long as only $v$ is given. In dimension $1$ there are no other vectors in the basis, and each $b \ne 0$ does have its $b^*$. Choose one such $b$. Then there is exactly one *linear* map that sends $b$ to $b^*$, and it matches all vectors with all measurements. One might hope that this linear map does not depend on the choice of $b$.

:::atom cat.bidual.independent | Does the matching depend on the basis?
Let $J_b : \mathbb{R} \to \mathbb{R}^*$ be the isomorphism that sends the basis vector $b \ne 0$ of the real line to its dual vector $b^*$. Then $J_b$ is the same map for every $b$.
:::

:::pause
This is false. Let the vectors be lengths, and compare a metre with a kilometre. If $b$ becomes a thousand times as long, what becomes of $b^*$?
+++
Then $b^*$, "how many times does $b$ fit into it?", becomes a *thousandth*. So the matching made with the kilometre sends the kilometre to a thousandth of the metre's question. But the matching made with the metre is linear, so it sends the kilometre to a *thousand times* the metre's question. The two matchings differ. In numbers: $J_1$ sends $1$ to the functional $y \mapsto y$. And $J_2$ sends $2$ to $y \mapsto \frac y2$, so it sends $1$ to $y \mapsto \frac y4$.
:::

Each $J_b$ is a perfectly good isomorphism. There are only many of them, and among lengths, where no unit is given, none is better than the others. Whether one can match a space with its dual space *without* any choice is a question for a later page.

::drills others

## And if the basis is infinite?

Take all polynomials with real coefficients, with the basis $1, x, x^2, \dots$. The dual vectors are "the coefficient of $x^n$", for $n = 0, 1, 2, \dots$. They are independent, by the same argument as before. Do they still span?

Take a very simple measurement, the height at $1$. For $p = a_0 + a_1x + a_2x^2 + \dots$ it is $p(1) = a_0 + a_1 + a_2 + \dots$, the sum of *all* coefficients. A combination of dual vectors has finitely many terms, so it looks at finitely many coefficients. It gives $0$ for every power $x^n$ beyond them. But the height of $x^n$ at $1$ is $1$, always. So this measurement is no combination of the dual vectors.

The same happens for every infinite basis $(b_i)$. There is a functional with the value $1$ at every $b_i$, and it is no combination of the $b_i^*$. So the dual vectors are a basis of $V^*$ *only if* the basis of $V$ is finite. The other formula, $v = \sum b_i^*(v)\,b_i$, stays true: for each single $v$ only finitely many terms are not $0$.

There is more room among the measurements than among the vectors. A polynomial has only finitely many coefficients other than $0$. A measurement may have *any* sequence of numbers as its values at $1, x, x^2, \dots$.

::drills infinite

:::write whole-proof proof | The dual basis
Let $b_1, \dots, b_n$ be a basis of a vector space $V$. Define the dual vectors, and prove without looking back that they are a basis of $V^*$. Then show where the proof breaks for an infinite basis, with an example.
+++ hint
Two functionals are equal if they agree on a basis. Test at $b_j$.
+++
Let $b_j^*$ be the linear functional with $b_j^*(b_j) = 1$ and $b_j^*(b_i) = 0$ for $i \ne j$. There is exactly one, since the values on a basis can be chosen and decide the map.

*They span.* Let $f$ be a functional on $V$. Then $g = \sum_i f(b_i)\,b_i^*$ is a functional, and $g(b_j) = f(b_j)$ for every $j$. So $f$ and $g$ agree on a basis, and $f = g$.

*They are independent.* Let $\sum_i c_i b_i^* = 0$. The value at $b_j$ is $c_j$. So all $c_j$ are $0$.

For an infinite basis the second part stays true, since each relation has only finitely many terms. In the first part $\sum_i f(b_i)\,b_i^*$ makes no sense as a combination if infinitely many $f(b_i)$ are not $0$. For example let $s$ be the functional with $s(b_i) = 1$ for all $i$. Every combination of dual vectors uses finitely many of them, and is $0$ at all the other $b_i$. So $s$ is no such combination.
:::

:::recall guess
This was your guess about the places $0$, $\frac14$ and $1$:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A measurement is a linear map to the scalars. Measurements can be added and scaled, so they form a space of their own.
- A finite basis gives a basis of measurements: one for each coordinate. The weight at $b_i^*$ is the value at $b_i$.
- If some measurements form a basis of the dual space, then every other one is a weighted sum of them, with fixed weights. This is why three heights know the area.
- In dimension at least $2$ a dual vector belongs to a basis, and not to a single vector.
- For an infinite basis the dual vectors do not span.
:::

## Problems

:::write two-places proof | Two places are enough
Find places $a < b$ between $0$ and $1$ and two weights $u$ and $w$ such that

$$\int_0^1 p(x)\,dx = u\,p(a) + w\,p(b)$$

for *all* real polynomials of degree at most $3$. Two measurements instead of three, and still right up to degree $3$! Then show that no choice of two places and two weights works for all polynomials of degree at most $4$.
+++ hint
Let the places lie symmetrically, $a = \frac12 - h$ and $b = \frac12 + h$, with equal weights. Which $h$ is right for $x^2$?
+++ hint
For the last part: find a polynomial of degree $4$ that is $0$ at both places and never negative.
+++
With $p = 1$ the equal weights must be $u = w = \frac12$. Then $p = x$ is right too: both sides are $\frac12$. For $p = x^2$ the right side is $\frac12\left((\frac12 - h)^2 + (\frac12 + h)^2\right) = \frac14 + h^2$, and this must be $\frac13$. So $h^2 = \frac1{12}$ and $h = \frac1{2\sqrt3}$, about $0.289$. The places are about $0.211$ and $0.789$.

For degree $3$ take $p = (x - \frac12)^3$. The area is $0$, and the right side is $\frac12(-h^3 + h^3) = 0$. The polynomials $1, x, x^2, (x - \frac12)^3$ span all polynomials of degree at most $3$, and both sides are linear. So the rule is right for all of them.

Now let two places $a$, $b$ and two weights be given, whatever they are. The polynomial $(x - a)^2(x - b)^2$ is $0$ at both places, so the right side is $0$. But it is positive everywhere else, so its area is positive.

The space of the polynomials of degree at most $3$ has a dual space of dimension $4$, and two heights span only a plane in it. If one moves the places, the plane turns, and one can turn it until the area lies in it. This is an idea of Gauss. It works with more places too, which is not proved here.
:::

:::note
![differences]
The heights of $x^2$ at $0, 1, 2, 3, 4$, and below them the differences, again and again.
:::

:::write differences proof | What the differences measure
For a real polynomial $p$ let $\Delta p$ be the polynomial $p(x + 1) - p(x)$. Doing this again and again gives $\Delta^2 p$, $\Delta^3 p$ and so on, and $\Delta^0 p = p$. Let $c_0 = 1$, $c_1 = x$, $c_2 = \frac{x(x - 1)}2$, and in general

$$c_k = \frac{x(x - 1) \cdots (x - k + 1)}{k!} .$$

At a whole number $m \ge 0$ the value $c_k(m)$ is the number of ways to choose $k$ things out of $m$.

(a) Show that $\Delta c_k = c_{k - 1}$ for $k \ge 1$.

(b) The polynomials $c_0, \dots, c_n$ are a basis of the polynomials of degree at most $n$, since there is one of each degree. Show that their dual vectors are the measurements $p \mapsto (\Delta^k p)(0)$, for $k = 0, \dots, n$.

(c) Write $x^3$ in terms of the $c_k$, and find a formula for $1^3 + 2^3 + \dots + m^3$.

(d) A real polynomial $p$ has whole values at all whole numbers $m \ge 0$. Must its coefficients be whole? Which coordinates must be whole?
+++ hint
For (a): both sides are polynomials. It is enough to compare them at all whole numbers $m \ge 0$, and there you may count choices, with one thing singled out.
+++ hint
For (c): if $p = \Delta q$, then $p(0) + p(1) + \dots + p(m) = q(m + 1) - q(0)$.
+++
(a) At a whole number $m \ge 0$ the claim says $c_k(m + 1) = c_k(m) + c_{k - 1}(m)$. Choose $k$ things out of $m + 1$, and look at the last thing. Either it is not chosen, and there are $c_k(m)$ ways, or it is, and there are $c_{k - 1}(m)$ ways. So the two polynomials agree at infinitely many places, and they are equal.

(b) By (a) $\Delta^j c_k = c_{k - j}$ for $j \le k$, and $\Delta^j c_k = 0$ for $j > k$, since $\Delta c_0 = 0$. Now $c_0(0) = 1$, and $c_i(0) = 0$ for $i \ge 1$. So $(\Delta^j c_k)(0)$ is $1$ for $j = k$ and $0$ otherwise. Each of these measurements is linear. So they are the dual vectors.

(c) The heights $0, 1, 8, 27$ have the differences $1, 7, 19$, these have $6, 12$, and these $6$. So the measurements at $0$ are $0, 1, 6, 6$. By (b) these are the coordinates, so $x^3 = c_1 + 6c_2 + 6c_3$. By (a) this is $\Delta q$ for $q = c_2 + 6c_3 + 6c_4$, and $q(0) = 0$. So $1^3 + \dots + m^3 = q(m + 1)$, and multiplying out gives $\left(\frac{m(m + 1)}2\right)^2$.

(d) No: $c_2 = \frac12x^2 - \frac12x$ has only whole values there. But the *coordinates with respect to the $c_k$* must be whole. For they are the numbers $(\Delta^k p)(0)$, and these are made from the whole numbers $p(0), p(1), \dots$ by subtracting. Conversely, if they are whole, then so are all values $p(m)$, since each $c_k(m)$ is whole.
:::
