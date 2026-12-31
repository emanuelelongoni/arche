---
id: dev.top.most.vanishing-derivative.name-a-point
title: Must a function be a polynomial if at each point one of its derivatives vanishes?
status: draft
commission: the reading "when-some-derivative-vanishes" of the inquiry "baire" in docs/proposals/levels
checks: dev.top.most.vanishing-derivative.name-a-point/checks/
mathematics: dev.top.most.vanishing-derivative.name-a-point/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

The function $x^3 - x$ has the derivatives $3x^2 - 1$, $6x$, $6$, and then $0$ for ever. A polynomial is used up by differentiating. The function $e^x$ is never used up, and none of its derivatives is $0$ anywhere. The sine lies between the two. At $0$ it is $0$ itself, and at $\frac\pi2$ its first derivative is. But at the point $1$ none of its derivatives vanishes, for they are all $\pm\sin1$ or $\pm\cos1$.

Now somebody has a function $f$ on the line, with derivatives of every order, and does not show it to you. They say only this: "Name a point, and I shall name a number $n$ such that the $n$th derivative of $f$ is $0$ at your point."

You say $0$, and hear $7$. You say $\frac13$, and hear $1000$. You say $\pi$, and hear $2$. There may be no pattern in these numbers, and no largest one.

:::write guess line
What can you say about $f$? Could it be something wild, put together from many pieces?
:::

If one and the same number $n$ served for all points, there would be nothing to ask. A function whose $n$th derivative is $0$ everywhere is a polynomial of degree less than $n$: [integrate $n$ times][^integrate]. But here each point has a number of its own.

[^integrate]: More exactly: a function with the derivative $0$ on an interval is constant there. For $n = 0$ the function is $0$ itself, the zero polynomial. For $n > 0$ the derivative of order $n - 1$ is constant, the one before it, if there is one, is of the form $ax + b$, and so on, back to $f$.

## Some order in every interval

We have met this situation. A number for each point, and countably many numbers: collect the points that have the number $n$. Let $A_n$ be the set of all $x$ with $f^{(n)}(x) = 0$, where $f^{(0)}$ is $f$ itself. Each $f^{(n)}$ is continuous, because it has a derivative. So each $A_n$ is closed. And together they fill the line. That is what the voice has promised.

So by [Baire's theorem](/read/dev.top.most.baire.keep-some-room) each interval contains a smaller open interval that lies in one of the $A_n$. (All intervals here have positive length.) On this small interval one derivative is $0$ everywhere, and there $f$ is a polynomial.

This holds inside *every* interval, however small. So wherever we look there is order close by.

:::pause no
Take any continuous function on $[0, 1]$ that is a polynomial on some interval inside every interval. Must it be a polynomial on the whole of $[0, 1]$?
+++
No. [The staircase of Cantor][^staircase] is constant on infinitely many intervals, and inside each interval, however small, there is one on which it is constant. It is continuous, and it climbs from $0$ to $1$ all the same: [here is its construction](/atom/ana.lebesgue.false-staircase.witness). The climbing takes place on what is left between the intervals, a dust without any length, for after $m$ steps it lies in $2^m$ intervals of length $3^{-m}$, and $(2/3)^m$ tends to $0$. The staircase does not have a continuous derivative. So it says nothing against our $f$. But it shows that order inside every interval is not enough by itself.
:::

[^staircase]: ![staircase]
  A continuous function that is constant on each of infinitely many intervals, and yet climbs from $0$ to $1$.

If each point of an open interval has a neighbourhood on which $f$ is a polynomial, then it is [the same polynomial all along the interval][^same]. So the line is cut into pieces, a polynomial on each, and between the pieces lies [a rest][^rest] about which we know nothing.

[^same]: Near one point $f$ is a polynomial $p$. The points near which $f$ is this same $p$ form an open set. The points near which it is another polynomial form an open set too. No point is in both, since two polynomials that agree on a piece of positive length are equal. An interval is not the union of two open sets without a common point, unless one of them is empty. So it is $p$ everywhere.

[^rest]: ![rest]
  Intervals, each with its polynomial, given by degrees. What lies between them?

## The rest

Let $O$ be the set of all points that have an interval around them on which $f$ is a polynomial. It is open. Let $F$ be the rest. We should like to show that $F$ is empty. So let us suppose that it is not, and look at it.

*$F$ is closed*, since $O$ is open. *And no point of $F$ stands alone.* Suppose that $c$ is in $F$ and that there is no other point of $F$ near $c$. Then $f$ is a polynomial $p$ just to the left of $c$ and a polynomial $q$ just to the right. Can two different polynomials meet so smoothly?

::live top-most/seam

:::pause
Show that they cannot, if $f$ has continuous derivatives of every order.
+++
Choose $n$ larger than the degrees of $p$ and $q$. Then $f^{(n)}$ is $0$ to the left of $c$ and to the right, and as it is continuous, it is $0$ at $c$ too. So on an interval around $c$ the $n$th derivative is $0$, and $f$ is one polynomial there. Then $c$ belongs to $O$ and not to $F$.
:::

So $F$ is a closed set in which no point is isolated. It may be a dust like Cantor's. The staircase shows how much can happen on such a dust.

Here is the idea on which everything turns. A dust is thin as a part of the line. But it is also *a space of its own*, with the distance that it has from the line. As a closed subset of a complete space [it is complete itself](/read/dev.ana.near.nested.nowhere-to-meet). And for a complete space we have a theorem.

:::note
*Small outside, large inside.* On the line $F$ contains no interval of positive length, by what we have shown. In the space $F$ the whole space is $F$, and nothing in Baire's theorem asks how it looks from the line.
:::

The sets $F \cap A_0$, $F \cap A_1$, $F \cap A_2, \dots$ are closed and fill $F$. So one of them contains a ball of the space $F$. A ball of $F$ consists of all points of $F$ in some interval $I$. In plain words:

*There are an open interval $I$ that contains points of $F$, and one number $n$, such that $f^{(n)} = 0$ at all points of $F$ in $I$.*

::drills dust

## The dust is swallowed

Now one number serves for a whole piece of the dust. We want it to serve for the whole interval $I$.

*First, the later derivatives.* Let $x$ be a point of $F$ in $I$. It is not isolated, so there are points $x_1, x_2, \dots$ of $F$ in $I$, different from $x$, that converge to $x$. At all of them $f^{(n)}$ is $0$, and at $x$ too. The derivative of $f^{(n)}$ at $x$ exists. So we may calculate it [with these points alone][^alone]:

$$f^{(n+1)}(x) = \lim_{k \to \infty} \frac{f^{(n)}(x_k) - f^{(n)}(x)}{x_k - x} = 0 .$$

[^alone]: If a limit exists for all ways to approach $x$, it is the same for one special way. We do not leave the dust.

So $f^{(n+1)}$ is $0$ at all points of $F$ in $I$ as well. By the same argument so is $f^{(n+2)}$, and so on. All derivatives from the $n$th on vanish on this piece of the dust.

*Then the gaps.* Let $y$ be a point of $I$ that is not in $F$, and let $J$ be [the gap around it][^gap], the largest open interval in $I$ that contains $y$ and no point of $F$. One end $c$ of $J$ is a point of $F$ in $I$. On $J$ the function is a polynomial of some degree $d$.

[^gap]: ![gap]
  The gap $J$ around a point $y$ of $I$. As $I$ contains points of the dust, go from $y$ towards one of them. The first point of $F$ that you meet, and there is a first one since $F$ is closed, is an end of the gap. The other end may be an end of $I$.

:::pause
Suppose that $d \ge n$. Look at the $d$th derivative, on $J$ and at the end $c$. What goes wrong?
+++
On $J$ the $d$th derivative is a constant, and not $0$. As $f^{(d)}$ is continuous, it has this same value at $c$. But $c$ is a point of the dust in $I$, and there all derivatives from the $n$th on are $0$. That is a contradiction. So $d < n$, and $f^{(n)} = 0$ on $J$.
:::

So $f^{(n)}$ is $0$ at the points of the dust in $I$, and it is $0$ in all the gaps in $I$. It is $0$ on the whole of $I$. Then $f$ is one polynomial on $I$, and all points of $I$ belong to $O$. But $I$ contains points of $F$!

This is impossible. So there is no dust. $F$ is empty, $f$ is a polynomial near every point of the line, and as polynomials do not change on the way, it is one polynomial everywhere.

:::atom top.most.vanishing-derivative | One of them vanishes
Let $f : \mathbb R \to \mathbb R$ have derivatives of every order. Suppose that for each $x$ there is a number $n \ge 0$ with $f^{(n)}(x) = 0$. Then $f$ is a polynomial.
:::

So the numbers $7$, $1000$ and $2$ were a disguise. From some number on, every answer would have been right at every point.

::drills swallowed

## What was used?

Let us go through the hypotheses once more, for each of them has its place.

*Derivatives of every order.* They were needed for the points that stand alone: with $n$ larger than both degrees the $n$th derivative had to be continuous at the seam. Suppose that only $1000$ continuous derivatives are given on the whole line, but that at each point one may name any order that exists there. Then the theorem is false. Let $f(x) = 0$ for $x \le 0$ and $f(x) = x^{1001}$ for $x > 0$. This function has a continuous $1000$th derivative. At each $x \le 0$ the function itself is $0$, and at each $x > 0$ the $1002$nd derivative exists and is $0$. It is no polynomial.

*Each point.* It is not enough that many points have a number. The function with $f(x) = 0$ for $x \le 0$ and $f(x) = e^{-1/x}$ for $x > 0$ has derivatives of every order. All points $x \le 0$ have their number. But to the right of $0$ [only countably many points have one][^few], and [the function is no polynomial][^flat]. (A few points without a number would do no harm: the proof still works [if they fit on a list][^list].)

[^few]: Put $t = \frac1x$. For $x > 0$ the $n$th derivative is $e^{-t}P_n(t)$ with polynomials $P_0 = 1$ and $P_{n+1} = t^2(P_n - P_n')$. So $P_n$ begins with $t^{2n}$ and has only finitely many zeros. All these zeros together, for $n = 0, 1, 2, \dots$, fit on a list.

[^list]: Add to the closed sets, for each such point, the set that has this point alone. Neither the line nor $F$ has isolated points. So none of these small sets contains a ball, and Baire's theorem still names one of the old sets.

[^flat]: ![flat]
  The function $e^{-1/x}$, continued by $0$ to the left. It leaves the axis so slowly that all its derivatives at $0$ are $0$: if the $n$th is, then the quotient for the next one from the right is $te^{-t}P_n(t)$ with $t = \frac1x$, and this tends to $0$ as $t$ grows.

*Countably many.* The numbers $0, 1, 2, \dots$ can be listed. This is the least visible hypothesis and the one on which the proof stands: with more kinds of numbers than fit on a list, the closed sets $A_n$ could be single points.

And the theorem of the beginning was used twice, first for the line and then for the dust. It is the second time that does the work. The same second step shows that some functions are [no limits of continuous functions](/read/dev.top.most.pointwise-limit.with-more-patience).

:::recall guess
This was your guess. Compare:
:::

It is a polynomial, a single one on the whole line. If you thought of many pieces, you were on the way of the proof: on some interval of positive length inside each such interval $f$ is a polynomial, and up to that point the pieces could be different. Which step then shows that there is only one?

:::write whole-proof proof | The proof, with nothing in front of you
Let $f$ have derivatives of every order on the line, and let some derivative vanish at each point. Suppose that you know already: the set $F$ of all points without an interval on which $f$ is a polynomial is closed, and it has no isolated points. Prove that $F$ is empty.
+++ hint
Suppose that it is not empty. It is a complete space.
+++ hint
You get an interval $I$ with points of $F$, and a number $n$. First treat the higher derivatives on $F \cap I$, then the gaps in $I$.
+++
Suppose that $F$ is not empty. As a closed subset of the line it is a complete space. The sets $\lbrace x \in F : f^{(n)}(x) = 0 \rbrace$ are closed and fill $F$. By Baire's theorem in the space $F$ there are $n$ and an open interval $I$ with $I \cap F$ not empty and $f^{(n)} = 0$ on $I \cap F$.

All higher derivatives vanish on $I \cap F$ too. For if $f^{(m)}$ does, then for $x \in I \cap F$ there are points $x_k \ne x$ in $I \cap F$ with $x_k \to x$, and $f^{(m+1)}(x)$ is the limit of the quotients $\frac{f^{(m)}(x_k) - f^{(m)}(x)}{x_k - x} = 0$.

Let $y$ be a point of $I$ outside $F$, and let $J$ be the largest open interval in $I$ that contains $y$ and no point of $F$. One end $c$ of $J$ is in $I \cap F$, namely the first point of the closed set $F$ on the way from $y$ to a point of $I \cap F$. On $J$ the function $f$ is one polynomial, for it is one near each point and cannot change along an interval. Let $d$ be its degree. If $f^{(n)}$ were not $0$ on $J$, then $d \ge n$, and $f^{(d)}$ would be a constant other than $0$ on $J$, and by continuity also at $c$. But $f^{(d)}(c) = 0$. So $f^{(n)} = 0$ on $J$, and altogether on $I$. So $f$ is a polynomial on $I$, and the points of $I$ do not belong to $F$, a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Good behaviour inside every interval is not good behaviour everywhere. Ask what is left over.
- What is left over is often closed. In a complete space it is then complete itself, and the theorem that made it small can be used on it once more.
- If the derivative at $x$ exists, it can be calculated from any sequence of points that converges to $x$ and avoids $x$ itself, for instance without leaving a dust.
- To show that a bad set is empty, look at a place where it is not as bad as it could be.
:::

## Problems

:::write fractions-values proof | Values that are fractions
Let $f$ be a continuous function on $[0, 1]$, and suppose that $f(x)$ is a fraction for each $x$. Show that $f$ is constant, first with the theorem that a continuous function on an interval skips no value. Then try to prove it with Baire's theorem instead, and say how far you get. What is still missing at the end?
+++ hint
For each fraction $q$ let $A_q$ be the set of all $x$ with $f(x) = q$.
+++
*Without Baire.* If $f$ had two different values, it would take every value between them, and there is one that is not a fraction.

*With Baire.* The sets $A_q$ are closed, countably many, and fill $[0, 1]$. So every interval of positive length contains a smaller one on which $f$ is constant. Let $O$ be the set of points with an interval around them, in $[0, 1]$, on which $f$ is constant, and let $F$ be the rest. If $F$ is empty, $f$ is constant, for it cannot change along the interval. Suppose that it is not. $F$ is closed and has no isolated point, since near such a point $f$ is constant on each side (at $0$ and at $1$ there is only one side), and by continuity each constant is the value at the point. By Baire's theorem for the space $F$ there is an interval $I$, open in $[0, 1]$, with points of $F$ such that $f$ has one value $q$ on $I \cap F$. Each gap of $F$ in $I$ has an end in $I \cap F$. On the gap $f$ is constant, and by continuity the constant is $q$. So $f = q$ on $I$, against the choice of $I$. Nothing is missing: the same steps lead to the end.
:::

:::write next-to-it proof | Two numbers for each point
Let $f$ have derivatives of every order on the line, and suppose that for each $x$ there is a number $n \ge 0$ with $f^{(n)}(x) = f^{(n + 2)}(x)$. What can you say about $f$? Prove as much as you can with Baire's theorem on the line alone.
+++ hint
On which intervals is $f^{(n)} - f^{(n+2)} = 0$? Which functions satisfy $g'' = g$?
+++
The sets of all $x$ with $f^{(n)}(x) = f^{(n+2)}(x)$ are closed and fill the line. So every interval of positive length contains a smaller one on which $g = f^{(n)}$ satisfies $g'' = g$. There $e^{-x}(g + g')$ and $e^x(g - g')$ have the derivative $0$, so they are constant. Adding $g + g'$ and $g - g'$ we get $g(x) = ae^x + be^{-x}$ with constants $a$ and $b$, and integrating $n$ times gives $f(x) = Ae^x + Be^{-x} + p(x)$ with a polynomial $p$. So on some interval inside every interval $f$ is of this form.

*On the whole line, with one formula.* Put $h = f - f''$. At each $x$ some $h^{(n)}(x)$ is $0$. So $h$ is a polynomial by the theorem above, whose proof used Baire's theorem a second time, on the bad points. But the line alone is enough. Here is a way.

Suppose that $h$ is not a polynomial on an open interval $U$, and let $n \ge 0$ be given. We look for a closed interval in $U$ on which $h^{(n)}$ is nowhere $0$, and inside which $h$ is still not a polynomial. Somewhere in $U$ we have $h^{(n)} \ne 0$, and so on an open interval too. By Baire's theorem on the line this interval contains a smaller one on which some derivative of $h$ is $0$, so that $h$ is a polynomial $P$ there. Its degree $d$ is at least $n$, since $h^{(n)}$ is not $0$. Take the largest open interval in $U$ that contains this one and on which $h = P$. It is not all of $U$, so it has an end $c$ in $U$. By continuity $h$ and $P$ have the same derivatives at $c$, and $h^{(d)}(c) \ne 0$.

Beyond $c$, close to it, $h^{(n)}$ has no zeros. For if it had zeros there as close to $c$ as we like, then by Rolle's theorem, used $d - n$ times, $h^{(d)}$ would have such zeros too, and by continuity $h^{(d)}(c) = 0$. So $h^{(n)}$ is nowhere $0$ on some open interval that begins at $c$ and lies beyond it. On this interval $h$ is not a polynomial: such a polynomial would have the same derivatives at $c$ as $P$, so it would be $P$, against the choice of $c$. Then $h$ is not a polynomial either inside some closed bounded interval in it, for otherwise it would be one near each point, and so on the whole interval.

Now suppose that $h$ is not a polynomial on the line. Do this for $n = 0$, then for $n = 1$ inside the closed interval that we have found, and so on. These closed bounded intervals lie in each other, so they have a common point. There no derivative of $h$ is $0$, a contradiction. So $h$ is a polynomial.

Put $p = h + h'' + h^{(4)} + \cdots$. This sum ends, since $h$ is a polynomial, and $p - p'' = h$. So $g = f - p$ satisfies $g'' = g$ on the whole line, and $f = Ae^x + Be^{-x} + p$.
:::

::problem x.top.most.disjoint
