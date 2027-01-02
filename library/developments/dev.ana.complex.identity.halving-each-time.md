---
id: dev.ana.complex.identity.halving-each-time
title: How much of such a function decides all of it?
status: draft
commission: the reading "how-rigid-such-function" of the inquiry "holomorphic" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.identity.halving-each-time/checks/
mathematics: dev.ana.complex.identity.halving-each-time/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: no
---

Is there a function with $f(1) = \frac12$, $f(\frac12) = \frac14$, $f(\frac13) = \frac18$, and so on? At $\frac1n$ it should have the value $2^{-n}$, for every $n$.

On the line this is easy. Take $f(x) = 2^{-1/x}$ for $x > 0$. For $x \le 0$ take $f(x) = 0$. [This function is very smooth][^smooth]: it has derivatives of all orders, also at $0$.

[^smooth]: ![smooth]
  For $x > 0$ every derivative is $2^{-1/x}$ times a polynomial in $\frac1x$. (Go from one to the next with the product rule and the chain rule.) And $\frac{2^{-1/x}}{x^k}$ tends to $0$ for every $k$, if $x > 0$ tends to $0$. So each derivative, divided by $x$, tends to $0$ from the right, and on the left everything is $0$. Hence all derivatives at $0$ exist and are $0$.

Now ask for a *holomorphic* function on some disc around $0$. It need not satisfy all the wishes, but it should satisfy all from some $n$ on.

:::write guess line
Suppose there is one. Near $0$ it is a power series $a_0 + a_1z + a_2z^2 + \cdots$ What is $a_0$? What is $a_1$? How does it go on?
:::

## The first coefficient that is not zero

[Holomorphic functions are power series][^series] near each point. So the question above is a fair one. As $f$ is continuous, $a_0 = f(0)$ is the limit of $2^{-n}$, which is $0$. Then $\frac{f(z)}z = a_1 + a_2z + \cdots$, so $a_1$ is the limit of $n2^{-n}$. This is $0$, too. Then $a_2$ is the limit of $n^22^{-n}$.

[^series]: One complex derivative at each point is enough for this. [What does a circle know about its inside?](/read/dev.ana.complex.cauchy-formula.four-points)

:::recall guess
All coefficients are $0$, one after the other, because $n^k2^{-n}$ tends to $0$ for every $k$. So $f$ is $0$ near $0$. But then $f(\frac1n)$ is not $2^{-n}$. There is no such function.
:::

What made this work? A power series that is not $0$ has a *first* coefficient that is not $0$, say $a_m$. Near the point it behaves like $a_m z^m$. It cannot be flatter than every power. The smooth function on the line can.

:::atom ana.complex.local-form | Zeros have a whole order
Let $f$ be holomorphic on an open set $U$, and let $a$ be a point of $U$. Either $f$ is $0$ on some disc around $a$, or there are exactly one whole number $m \ge 0$ and exactly one holomorphic function $g$ on $U$ with

$$f(z) = (z - a)^mg(z), \qquad g(a) \ne 0 .$$

The number $m$ is called the *order* of the zero. (If $m = 0$, there is no zero at $a$.) In this case $f$ has no zeros near $a$, except perhaps $a$ itself.
:::

:::pause
How does one find $g$? And why has $f$ no other zeros near $a$?
+++
Let $f(z) = a_m(z - a)^m + a_{m + 1}(z - a)^{m + 1} + \cdots$ with $a_m \ne 0$. Take out $(z - a)^m$. What remains is a power series $g(z) = a_m + a_{m + 1}(z - a) + \cdots$, so it is holomorphic near $a$. Elsewhere in $U$ put $g(z) = \frac{f(z)}{(z - a)^m}$. Now $g(a) = a_m \ne 0$, and $g$ is continuous. So $g$ is not $0$ near $a$. And $(z - a)^m$ is not $0$ for $z \ne a$.
:::

So the zeros of a holomorphic function *stand apart*, unless the function is $0$ on a whole disc. It is as with polynomials: if $a$ is a zero, one can divide by $z - a$, as often as the order says.

::drills orders

## It spreads

Suppose now that two holomorphic functions $f$ and $g$ on an open set $U$ agree at points $z_1, z_2, z_3, \dots$ of $U$ that crowd at a point $a$ *of* $U$: they are different from $a$ and converge to $a$. Then $h = f - g$ has zeros arbitrarily near to $a$, besides $a$. This is possible only in the first case. So $f = g$ on a whole disc around $a$.

And farther away? Look at the set $A$ of all points around which $h$ is $0$ on some disc. Has this set an edge?

:::write spread proof | No edge
Let $h$ be holomorphic on an open set $U$, and let $A$ be the set of the points of $U$ around which $h$ is $0$ on some disc.

1. Show that $A$ is open.
2. Let $b$ be a point of $U$ that is not in $A$. Show that a whole disc around $b$ contains no point of $A$.
3. Let $U$ be [connected][^connected], and let $A$ contain a point. Conclude.
+++ hint
At $b$ the second case holds. What does it say about the points near $b$?
+++
1. If $h$ is $0$ on a disc around $a$, then each point of this disc has a smaller disc around it on which $h$ is $0$.
2. At $b$ the second case holds. So near $b$ there are no zeros, except perhaps $b$ itself. A point of $A$ is a zero, and has only zeros around it. So near $b$ there is no point of $A$.
3. $A$ and the rest of $U$ are both open, and they have no common point. As $U$ is one piece and $A$ is not empty, the rest is empty. So $h = 0$ on $U$.
:::

[^connected]: One piece: $U$ is not made of two non-empty open parts without a common point. We went in the same way from ball to ball for a map with the derivative $0$: [How far apart can two maps with the same derivative be?](/read/dev.ana.linearise.antiderivatives.two-altimeters)

:::atom ana.complex.identity | The identity theorem
Let $U$ be open and connected, and let $f$ and $g$ be holomorphic on $U$. Let there be points of $U$, different from $a$, that converge to a point $a$ *of* $U$ and at which $f$ and $g$ have the same values. Then $f = g$ on $U$.
:::

A tiny piece of the line in $U$ is enough, or a sequence of points that converges to another point of $U$. So a formula that is true on the line is often true in the plane, without a new proof.

:::pause
For real $x$ we have $\sin^2x + \cos^2x = 1$. Why is $\sin^2z + \cos^2z = 1$ for all complex $z$? (Here $\sin z$ and $\cos z$ are the sums of the well-known series.)
+++
Both sides are holomorphic on the whole plane, which is connected. They agree on the real line, and its points crowd at $0$, for example. So they agree everywhere.
:::

This is also why there is only one good way to define $\sin z$: at most one holomorphic function on the plane has the known values on the line. (That there is one, the series shows.)

## Where they crowd

Is it enough that there are infinitely many zeros? The function $\sin z$ has infinitely many, at all multiples of $\pi$, and it is not $0$. But they do not crowd. They run away.

:::atom ana.plane.false-zeros | Crowding is enough?
Let $U$ be open and connected, and let $f$ be holomorphic on $U$. Let $f$ have infinitely many different zeros in $U$ that converge to a point of the plane. Then $f = 0$.
:::

:::pause no
Look at [$\sin\frac\pi z$][^crowd] on the plane without $0$.
+++
It is holomorphic there, and it is $0$ at $1, \frac12, \frac13, \dots$ These points converge to $0$. But at $2$ the value is $\sin\frac\pi2 = 1$. The claim is false.

The zeros crowd at $0$, and $0$ does not belong to the set where the function lives. There is no power series around $0$, so there is no first coefficient. Nor can one repair the function there. With any value at $0$ that made it holomorphic, the theorem would make it $0$ everywhere.
:::

[^crowd]: ![crowd]
  The function $\sin\frac\pi x$ on the line, for $0.1 \le x \le 1.6$. The zeros $\frac1n$ crowd at $0$.

So look at the point where they crowd, and ask if it lies *inside*. That zeros crowd at a point of the edge does not force the function to be $0$.

::drills identity

## Far away

What the function does near one point decides it on the whole connected set. What does it do far away? On the line $\sin x$ stays between $-1$ and $1$ for ever. Can a holomorphic function on the whole plane be bounded, without being constant?

We know a bound for the coefficients. If $|f| \le M$ on the circle $|z| = r$, then $|a_k| \le \frac M{r^k}$. And in the whole plane we may choose the circle as large as we like.

:::pause
Finish the proof.
+++
The series $a_0 + a_1z + \cdots$ is $f$ on the whole plane, and its coefficients do not depend on $r$. If $|f| \le M$ everywhere, then $|a_k| \le \frac M{r^k}$ for *every* $r > 0$. For $k \ge 1$ this tends to $0$. So $a_k = 0$, and $f = a_0$.
:::

:::atom ana.complex.liouville | Liouville's theorem
A holomorphic function on the whole plane that is bounded is constant.
:::

There is a second proof, in which there are no coefficients at all. The value $f(z)$ is the average of $f$ over each circle around $z$. So it is also the average over each *disc* around $z$, for a disc is made of circles. Now take two points, $z$ and $0$, and [two very large discs][^discs] of the same radius around them.

[^discs]: ![discs]
  Two discs with different centres. They differ only in the two crescents. If the discs grow, their area grows like $R^2$, and that of the crescents only like $R$.

:::pause
Why are the two averages nearly equal? Say it first in words. Then estimate: let $|f| \le M$, $d = |z|$, and let $R$ be the radius.
+++
The discs share nearly all their points. The averages differ only by what $f$ does in the two crescents, and as $f$ is bounded, it cannot do much there. In numbers: every crescent lies in a ring between the radii $R$ and $R + d$, so its area is at most $\pi(2Rd + d^2)$. Hence

$$|f(z) - f(0)| \le \frac{2M\pi(2Rd + d^2)}{\pi R^2} .$$

For $R \to \infty$ this tends to $0$. So $f(z) = f(0)$.
:::

:::note
*Why discs, and not circles?* Two different circles have at most two points in common, however large they are. So that $f$ is bounded only says that the two averages differ by at most $2M$. There is no common part that would make this smaller for large circles.
:::

::proofs two-proofs

The first proof gives more. [A holomorphic function on the whole plane that grows at most like $|z|^n$](/atom/ana.complex.liouville.comparison) is a polynomial of degree at most $n$. The second one asks for less: it needs averages only, and no multiplication of complex numbers. So it also works for bounded functions on the whole space whose value at each point is the average over every ball around it.

And the sine? On the whole plane it must be unbounded. Going up the imaginary axis one sees it: $|\sin(iy)| = \frac{e^y - e^{-y}}2$ for $y > 0$. [The real line shows only a small part of the function.](/atom/ana.complex.false-real-liouville)

:::pause
A holomorphic function $f$ on the whole plane satisfies $|f(z)| \ge 1$ for all $z$. What can it be?
+++
It is never $0$, so $\frac1f$ is holomorphic on the whole plane, and $|\frac1f| \le 1$. By Liouville's theorem $\frac1f$ is constant, and so is $f$. A function that keeps away from one value, by a fixed distance, is constant.
:::

::drills bounded

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look at the first coefficient that is not $0$. If a holomorphic function is on no disc around its zero $a$ the constant $0$, it is near $a$ the product of $(z - a)^m$ with something that is not $0$ there, and $m \ge 1$.
- So zeros stand apart, or the function is $0$ on a disc. And two holomorphic functions on a connected open set that agree on a disc in it agree on the whole set.
- On a connected open set the values at points that crowd *inside* decide everything. If the points crowd only at the edge, two different functions may agree there.
- A bounded holomorphic function on the whole plane is constant. If a function is not bounded, look for another one that is, such as $\frac1f$.
- A condition on a holomorphic function often leaves only a short list. So ask first: which are on the list?
:::

## Problems

:::write squared-paper proof | Two steps on squared paper
For which pairs $(\alpha, \beta)$ of complex numbers is there a holomorphic function $f$ on the whole plane with

$$\begin{aligned}f(z + 1) &= f(z) + \alpha\\f(z + i) &= f(z) + \beta\end{aligned}$$

for all $z$? Find all these functions.
+++ hint
What does $f'$ satisfy?
+++
Exactly for the pairs with $\beta = i\alpha$, and then the functions are $f(z) = \alpha z + c$.

These functions satisfy both equations. Conversely let $f$ be such a function. Differentiate: $f'(z + 1) = f'(z)$ and $f'(z + i) = f'(z)$. So $f'$ takes all its values already on the square with the corners $0$, $1$, $1 + i$, $i$. There $|f'|$ is bounded, as a continuous function on a closed and bounded set. Moreover $f'$ is holomorphic on the plane. So it is a constant $a$, and $f(z) = az + c$. The two equations give $\alpha = a$ and $\beta = ia$.
:::

:::write ring proof | Functions that one may cancel
Let $U$ be an open set that is not empty. Holomorphic functions on $U$ can be added and multiplied.

1. Let $U$ be connected, and let $fg = 0$ on $U$. Show that $f = 0$ or $g = 0$. So one may cancel: if $fg = fk$ and $f \ne 0$, then $g = k$.
2. Show that this is false if $U$ is not connected.
3. Find two functions on the line with derivatives of all orders, neither of them $0$, whose product is $0$.
4. Which holomorphic functions on $U$ are multiples of $z - a$, for a point $a$ of $U$?
+++ hint
If $f$ is not $0$, it has a point where it is not $0$. What about the points near it?
+++
1. Let $f \ne 0$. Then $f(b) \ne 0$ for some $b$, and as $f$ is continuous, it is not $0$ on a disc around $b$. There $g = 0$. By the identity theorem $g = 0$ on $U$. The second sentence is the first one for $f(g - k) = 0$.
2. $U$ is made of two non-empty open parts without a common point. Let $f$ be $1$ on the first and $0$ on the second, and let $g = 1 - f$. Both are holomorphic, and $fg = 0$.
3. $f(x) = 2^{-1/x}$ for $x > 0$ and $0$ for the others, and $g(x) = f(-x)$. At every point at least one of them is $0$.
4. Exactly those with $f(a) = 0$. A multiple of $z - a$ is $0$ at $a$. Conversely let $f(a) = 0$. If $f$ is $0$ on a disc around $a$, put $g = 0$ on this disc and $g(z) = \frac{f(z)}{z - a}$ elsewhere in $U$. If not, then $f(z) = (z - a)^mg(z)$ with $m \ge 1$, and $f$ is $z - a$ times $(z - a)^{m - 1}g(z)$.
:::
