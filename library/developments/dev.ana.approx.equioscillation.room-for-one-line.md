---
id: dev.ana.approx.equioscillation.room-for-one-line
title: How close can a polynomial of a given degree come?
status: draft
commission: the reading "how-close-can-degree-come" of the inquiry "function-limits" in docs/proposals/levels
checks: dev.ana.approx.equioscillation.room-for-one-line/checks/
mathematics: dev.ana.approx.equioscillation.room-for-one-line/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A pocket calculator is to show the square roots of the numbers from $0$ to $1$. There is hardly any memory left in it, just enough for one straight line. It will multiply $x$ by a number and add another number, and what comes out has to pass for $\sqrt x$.

Which line do you give it? The user may type any $x$, so what counts is the greatest error.

The line $x$ itself is right at $0$ and at $1$. In between it is too low, and at worst, for $x = \frac14$, it shows $\frac14$ in place of $\frac12$. Take hold of the two ends and try to do better.

::live ana-functions/own-line

:::write guess line
How small can you make the greatest error? Move both ends, one after the other and more than once. At how many places is it reached for your best line?
:::

## Three errors of the same size

Push the line $x$ up by $\frac18$. At $\frac14$ the error goes down to $\frac18$. At the two ends it goes up to $\frac18$, in the other direction. So $x + \frac18$ is [too high by $\frac18$ at $0$, too low by $\frac18$ at $\frac14$, and too high by $\frac18$ at $1$][^line], and nowhere is it worse.

[^line]: ![line]
  The square root, the line $x$ (thin) and the line $x + \frac18$. The three upright strokes have the same length.

Can another line do better at all three places? At $0$ it would have to be lower than ours, at $\frac14$ higher, at $1$ lower again. Two lines that change sides twice cross twice. But different lines cross at most once. So no line has a greatest error below $\frac18$.

No other line was tried out here. Three points were enough to rule out all of them.

:::pause
Use the same idea for $x^2$ on the interval from $0$ to $1$. Which line is best, and how large is its greatest error?
+++
The line $x$ joins the ends and is too high in between. The gap is $x - x^2 = \frac14 - (x - \frac12)^2$, at most $\frac14$. Push the line *down* by half of this. For $x - \frac18$ the errors at $0$, $\frac12$ and $1$ are $\frac18$, $-\frac18$ and $\frac18$. A better line would have to cross it twice.
:::

This works for every curve that is bent in one direction only. Let $f$ be continuous and convex or concave on $[a, b]$. Join the ends of the curve by a line. If the curve is this line, there is no error at all. Otherwise it stays on one side of it, and somewhere in between it is furthest away, by some $h$. Push the line towards the curve by $\frac h2$. The errors at $a$, at this place and at $b$ are then $\frac h2$ in size, with alternating signs, and no line is better.

## When nothing can be improved

Now let there be room for more. A polynomial of degree at most $n$ has $n + 1$ coefficients. Counting zeros works as before: a polynomial of degree at most $n$ that is not $0$ [has at most $n$ zeros](/atom/ring.poly.root-bound). So one needs one more change of side than that.

:::atom ana.approx.equioscillation | The best approximation
Let $f$ be continuous on $[a, b]$, where $a < b$, and let $n \ge 0$. There is exactly one polynomial $p$ of degree at most $n$ for which the greatest error $E = \max|f - p|$ is as small as possible. If $E > 0$, one recognises it by its errors: there are $n + 2$ points $t_0 < t_1 < \cdots < t_{n+1}$ at which the error $f - p$ is alternately $E$ and $-E$.
:::

*Enough changes make it best.* Let $p$ have such errors, and suppose that $q$, of degree at most $n$, has a smaller greatest error. The difference

$$q - p = (f - p) - (f - q)$$

has at each $t_i$ the sign of $f - p$, since there $f - p$ is the larger of the two in size. So $q - p$ changes its sign $n + 1$ times and has $n + 1$ zeros. Its degree is at most $n$, so $q = p$. But $p$ is not better than itself.

Look at what was used at the points $t_i$. The errors of $p$ need not be equal there. If they alternate in sign and *each of them is at least $m$ in size*, then the same argument shows that no polynomial of degree at most $n$ has a greatest error below $m$. So even a poor polynomial tells how good the best one can be.

:::pause
You have the line $x + \frac18$ for $\sqrt x$ on $[0, 1]$. What does it say about $|x|$ on $[-1, 1]$? Put $x^2$ in place of $x$.
+++
For $x$ from $-1$ to $1$ we get $\bigl||x| - (x^2 + \frac18)\bigr| \le \frac18$, since $|x| = \sqrt{x^2}$. The error is alternately $-\frac18$ and $\frac18$ at the five points $-1, -\frac12, 0, \frac12, 1$. Five is $3 + 2$. So $x^2 + \frac18$ is best not only among the polynomials of degree at most $2$, but even among those of degree at most $3$.
:::

*Too few changes can be repaired.* Let $e = f - p$ be the error of some $p$, with the greatest size $E > 0$. Call a point *worst* if $|e| = E$ there. Go through the worst points from left to right and suppose that the sign of $e$ changes only $r$ times, with $r \le n$. (It does not change infinitely often. If both signs occur, the points with $e = E$ and those with $e = -E$ form two closed bounded sets without a common point, so there is a least distance between them. If only one sign occurs, $r = 0$, and $q$ is the constant $1$ or $-1$.) Choose a point $c_i$ inside each gap where it changes. Then

$$q(x) = \pm(x - c_1)(x - c_2)\cdots(x - c_r)$$

has the degree $r \le n$, and with the right sign in front it has at every worst point the sign of $e$. So [adding a little of $q$ to $p$][^tilt] makes the error smaller at all worst points.

[^tilt]: ![tilt]
  An error that reaches its greatest size at two places only, and the line that has the same signs there. Subtract a little of the line.

Does it become too large elsewhere? The product $e\,q$ is positive on the set of worst points, which is closed and bounded, so it is at least $2\eta$ there for some $\eta > 0$. Let $|q| \le Q$ on $[a, b]$, and let $\delta > 0$. Where $e\,q > \eta$ we have

$$(e - \delta q)^2 = e^2 - 2\delta\,e\,q + \delta^2q^2 \le E^2 - 2\delta\eta + \delta^2Q^2 ,$$

and this is less than $E^2$ if $\delta$ is small. The points with $e\,q \le \eta$ form a closed set without worst points. So $|e| \le E'$ on it for some $E' < E$, and a change by at most $\delta Q$ does no harm if $\delta$ is small. Hence $p + \delta q$ is better than $p$. A best polynomial must therefore have worst points with at least $n + 1$ changes of sign, and this gives the $n + 2$ points.

*There is a best one.* The zero polynomial has the greatest error $\max|f|$. A polynomial that is at least as good is at most $2\max|f|$ in size, and the polynomials of degree at most $n$ with this bound form a closed bounded set. Every sequence in it has a subsequence that converges to one of its members, since [in finite dimension only the coordinates count](/atom/ana.near.finite-dimension). The greatest error depends continuously on the polynomial, so somewhere in this set it is least.

*There is only one.* Let $p$ and $q$ both have the least possible greatest error $E$, with $E > 0$. Their middle $\frac{p + q}2$ is no worse, because its error is the middle of the two errors. So it is a best one too, and there are $n + 2$ points where its error is $E$ or $-E$. The middle of two numbers between $-E$ and $E$ is $E$ only if both are $E$, and in the same way for $-E$. So at these points $f - p = f - q$. Hence $p$ and $q$ agree at $n + 2$ points, and $p = q$. If $E = 0$, both are $f$. $\blacksquare$

::drills signs

## Level the errors

How does one find the best polynomial if there is no trick? The theorem says what to look for. Choose $n + 2$ points. Ask for a polynomial of degree at most $n$ whose errors at these points are $h, -h, h, -h, \dots$ with some number $h$, which may also turn out negative or $0$. There are $n + 1$ coefficients and the number $h$ to find, from $n + 2$ linear equations, and there is always exactly one solution. Then look at the error everywhere, not only at the points.

If the greatest error is $M$, the best error lies between $|h|$ and $M$. Move the points to where the error is largest, and level again.

::live ana-functions/levelling

:::pause
Why do these $n + 2$ equations always have exactly one solution?
+++
There are as many equations as unknowns, so it is enough that all right sides $0$ force all unknowns to be $0$. This means a polynomial $p$ of degree at most $n$ with $p(t_i) = \pm h$ and alternating signs. If $h \ne 0$, it would change its sign $n + 1$ times. So $h = 0$, and $p$ is $0$ at $n + 2$ points.
:::

One can even calculate $h$ without calculating the polynomial. Give each of the points $t_0 < \cdots < t_{n+1}$ the weight

$$\lambda_k = \prod_{j \ne k}\frac1{|t_k - t_j|} > 0 .$$

Any $n + 2$ values at the points are taken by [exactly one polynomial](/atom/ring.interpolation.lagrange) of degree at most $n + 1$, and its coefficient of $x^{n+1}$ is, up to the sign, the sum of the values with the weights $\lambda_0, -\lambda_1, \lambda_2, \dots$ For a polynomial $q$ of degree at most $n$ this coefficient is $0$. So this sum does not see such a $q$ at all, and

$$\begin{aligned}\Bigl|\sum_k(-1)^k\lambda_kf(t_k)\Bigr| &= \Bigl|\sum_k(-1)^k\lambda_k\bigl(f(t_k) - q(t_k)\bigr)\Bigr| \\ &\le \sum_k\lambda_k\cdot\max|f - q| .\end{aligned}$$

On the left there is no $q$. So the left side, divided by the sum of the weights, is a bound for all polynomials of degree at most $n$ together. For the levelled one all terms in the middle have the same sign, and the bound is exactly $|h|$.

:::pause
Do it for $\sqrt x$ and the points $0, \frac14, 1$.
+++
The weights are $\frac1{\frac14\cdot1} = 4$, then $\frac1{\frac14\cdot\frac34} = \frac{16}3$, and $\frac1{1\cdot\frac34} = \frac43$. Their sum is $\frac{32}3$. The alternating sum is $4\cdot0 - \frac{16}3\cdot\frac12 + \frac43\cdot1 = -\frac43$. And $\frac43$ divided by $\frac{32}3$ is $\frac18$. Three square roots, and one knows that no line does better.
:::

::proofs zeros-or-weights

The weights also show why moving the points helps. Let the levelled $p$ have errors of the size $h > 0$ at the old points, and move the points to places where its errors still alternate, are at least $h$ in size, and at one place are larger. The new bound is the average of these sizes with the new weights, all of them positive. So it is larger than $h$. The lower bound climbs with every step.

## The smallest wave

For one kind of function the best polynomial can be written down for every degree. How closely can $x^n$ be imitated on $[-1, 1]$ by polynomials of smaller degree? In other words, how small can a polynomial $x^n + a_{n-1}x^{n-1} + \cdots + a_0$ stay on the whole interval?

By the theorem we should look for one that swings evenly, between $E$ and $-E$, and reaches these two values $n + 1$ times in all. The cosine swings evenly. And $\cos 2\varphi = 2\cos^2\varphi - 1$ is a polynomial in $\cos\varphi$, as is $\cos3\varphi = 4\cos^3\varphi - 3\cos\varphi$. From

$$\cos(n + 1)\varphi = 2\cos\varphi\cos n\varphi - \cos(n - 1)\varphi$$

one gets, step by step, polynomials $T_n$ of degree $n$ with $T_n(\cos\varphi) = \cos n\varphi$. Each step doubles the *leading* coefficient, the one of the highest power, so for $n \ge 1$ it is $2^{n-1}$.

:::atom ana.approx.chebyshev | Chebyshev's polynomials
Let $n \ge 1$. If a polynomial $p$ has the degree $n$ and the leading coefficient $1$, then $|p(x)| \ge 2^{1-n}$ for some $x$ in $[-1, 1]$. Only $2^{1-n}T_n$ stays within this bound everywhere.
:::

:::pause
Prove it with the theorem on best approximation.
+++
Let $E = 2^{1-n}$. At the $n + 1$ points $\cos\frac{k\pi}n$ with $k = 0, \dots, n$ the polynomial $E\,T_n$ is alternately $E$ and $-E$, and it is nowhere larger in size, because all values are cosines times $E$. The difference $x^n - E\,T_n$ has a degree of at most $n - 1$. So it is a polynomial of degree at most $n - 1$ whose error, compared with $x^n$, alternates at $(n - 1) + 2$ points. It is the best one, and the only best one.
:::

[The wave $T_5$][^wave] shows why polynomials are so willing to swing near the ends of an interval. The places where $T_n$ is $1$ or $-1$ are the shadows of equal steps on a half circle, so they are crowded at the ends. If one lets a polynomial pass through given points of a curve, the zeros of $T_n$ are therefore often a much better choice than equal steps.

[^wave]: ![wave]
  The polynomial $T_5$ swings evenly between $1$ and $-1$. The six places where it is $1$ or $-1$, the two ends among them, lie below equal steps on the half circle.

How much better? Let $f$ have $n + 1$ derivatives on $[-1, 1]$, the last one at most $M$ in size, and let $p$ be the polynomial of degree at most $n$ through the points of the curve over the $n + 1$ zeros of $T_{n+1}$. By [the formula for the error](/atom/ana.approx.interpolation) $f(x) - p(x)$ is a value of the last derivative, divided by $(n + 1)!$, times the product of the differences between $x$ and the points. This product is $2^{-n}T_{n+1}(x)$. So

$$|f(x) - p(x)| \le \frac M{2^n(n+1)!}\qquad(-1 \le x \le 1) .$$

For $e^x$ and degree $5$ this is less than $\frac{12}{100\,000}$. One could put $e^x$ into the calculator with six numbers.

## How fast?

The square root is steep at $0$, and $|x|$ has a corner. There the formula with derivatives says nothing. What can one still expect, if one knows only that the curve is not too steep?

By an average over $n$ tosses of a coin [one gets a polynomial](/read/dev.ana.integral.weierstrass.only-plus-and-times) of degree at most $n$, and for the corner $|x - \frac12|$ on $[0, 1]$ it took about $1600$ tosses to bring the error below $\frac1{100}$. The best polynomial of degree $14$ does the same.

:::atom ana.approx.jackson | Jackson's theorem
Let $f$ be continuous on $[-1, 1]$, and let $\omega(\delta)$ be the largest value of $|f(x) - f(y)|$ for $|x - y| \le \delta$. For each $n \ge 1$ there is a polynomial $p$ of degree at most $n$ with $|f - p| \le 112\,\omega\bigl(\frac1n\bigr)$ on $[-1, 1]$.
:::

If $f$ has slopes of at most $L$, that is, if $|f(x) - f(y)| \le L|x - y|$, then $\omega(\frac1n) \le \frac Ln$. So the error falls at least like $\frac1n$. The share of heads in $n$ tosses is typically about $\frac1{\sqrt n}$ away from the chance, and this is why the coin needs so many. One has to average with a narrower hill.

*A narrower hill.* Walk along a half circle instead of the interval: put $x = \cos\varphi$ and $g(\varphi) = f(\cos\varphi)$. If $f$ has slopes of at most $L$, so has $g$. Now replace $g(\varphi)$ by an average of the values $g(\varphi - s)$, where the shift $s$ is chosen with [a weight $J(s)$][^narrow] that is a sum of multiples of $1, \cos s, \cos2s, \dots, \cos ns$. What comes out is

$$\int_{-\pi}^\pi g(\varphi - s)J(s)\,ds = \int_{-\pi}^\pi g(s)J(\varphi - s)\,ds ,$$

and since $\cos k(\varphi - s) = \cos k\varphi\cos ks + \sin k\varphi\sin ks$, it is a sum of multiples of $\cos k\varphi$ and $\sin k\varphi$ with $k \le n$. The sines drop out, because $g(s)$ is the same for $s$ and $-s$. And $\cos k\varphi = T_k(x)$. So the average is a polynomial in $x$ of degree at most $n$.

[^narrow]: ![narrow]
  Above, the chances for the share of heads in $64$ tosses of a fair coin, over the interval from $0$ to $1$. Below, the weight $J$ for the degree $64$, over the whole circle, drawn equally wide and equally high.

Its error is at most $L$ times the average size of the shift $s$. A good weight is

$$J(s) = c\left(\frac{\sin\frac{ms}2}{\sin\frac s2}\right)^4 ,\qquad m = \Bigl\lfloor\frac n2\Bigr\rfloor + 1 ,$$

where $c$ makes the total weight $1$, and the quotient has the value $m$ at $s = 0$, its limit there. The square of the quotient is $m + 2\sum_{k=1}^{m-1}(m - k)\cos ks$, so $J$ is of the kind that is needed, with multiples up to $2m - 2 \le n$. On average the shift is [at most $\frac7m$ of the whole circle](/atom/ana.approx.jackson), that is, $\frac{14\pi}m$, and $\frac1m \le \frac2n$. So the error is at most $\frac{28\pi L}n$, which is at most $\frac{88L}n$.

The number $88$ is generous. What matters is that $n$ stands below it and not $\sqrt n$.

*Each derivative gains such a factor.* Let $E_n(f)$ be the least possible greatest error for degree at most $n$ on $[-1, 1]$. Suppose that $f$ has a continuous derivative, and let $q$ be the best polynomial of degree at most $n - 1$ for $f'$. Let $Q$ be a polynomial with $Q' = q$. Then $f - Q$ has slopes of at most $E_{n-1}(f')$. So some polynomial $P$ of degree at most $n$ is within $\frac{88}nE_{n-1}(f')$ of $f - Q$. The degree of $Q + P$ is at most $n$, and therefore

$$E_n(f) \le \frac{88}n\,E_{n-1}(f') .$$

If the slopes of $f'$ are bounded, $E_{n-1}(f')$ is for $n \ge 2$ again at most a constant times $\frac1{n-1}$, and $E_n(f)$ falls at least like $\frac1{n^2}$. If there is a second derivative and *its* slopes are bounded, one can do the step twice, and it is $\frac1{n^3}$ for $n \ge 3$. And so on: what counts is up to which derivative the slopes stay bounded. *Smoothness is speed.*

::live ana-functions/needed-degree

The corner $|x|$ really is that slow. Its best errors for the degrees $2, 4, 8, 16$ are about $0.125$, $0.068$, $0.035$ and $0.017$, so twice the degree halves the error, more or less. Sergei Bernstein showed in 1914 that for even degrees the best error times the degree tends to a number between $0.278$ and $0.286$.[^bernstein]

[^bernstein]: S. Bernstein, "Sur la meilleure approximation de $|x|$ par des polynômes de degrés donnés", *Acta Mathematica* 37 (1914), 1–57.

::drills speed

:::recall guess
This was your guess about the line for the square root.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $f$ is not itself a polynomial of degree at most $n$, the best such polynomial is recognised by its errors: the greatest error is reached at $n + 2$ points or more, with alternating signs. There is exactly one best polynomial.
- To show that nothing better exists, count the zeros of a difference.
- If the errors of any polynomial of degree at most $n$ alternate at $n + 2$ points, the smallest of them in size is a lower bound for the best error.
- $2^{1-n}T_n$ stays smallest on $[-1, 1]$ among the polynomials of degree $n \ge 1$ with the leading coefficient $1$.
- On $[-1, 1]$ bounded slopes of $f$ give an error of the order $\frac1n$ at worst. Each further derivative whose slopes are bounded too gives a further factor of this kind.
:::

## Problems

:::write reciprocal proof | Dividing without dividing
A machine cannot divide. For $x$ between $1$ and $2$ it is to begin with a line in place of $\frac1x$. Find the line with the smallest greatest error, and this error.
+++ hint
The curve is bent in one direction only. Where is it furthest from the line through its ends?
+++
The line through $(1, 1)$ and $(2, \frac12)$ is $\frac32 - \frac x2$. The curve is convex, so it lies below. The gap $\frac32 - \frac x2 - \frac1x$ has the derivative $\frac1{x^2} - \frac12$, which is $0$ at $x = \sqrt2$, and the gap there is $\frac32 - \sqrt2$. Push the line down by half of this. The best line is

$$\frac34 + \frac1{\sqrt2} - \frac x2 ,$$

with the greatest error $\frac34 - \frac1{\sqrt2}$, which is about $0.043$. It is reached at $1$, $\sqrt2$ and $2$ with alternating signs.
:::

:::write length-four proof | An interval of length four
Let $p$ be a polynomial of degree $n \ge 1$ with the leading coefficient $1$. Prove that on every closed interval of length $4$ it reaches a size of at least $2$. For which lengths can one find such polynomials, of suitable degrees, that stay as small as one likes?
+++ hint
Stretch the interval to $[-1, 1]$. What happens to the leading coefficient?
+++
Let the interval have the middle $c$ and the length $\ell > 0$. Then $q(y) = p\bigl(c + \frac\ell2y\bigr)$ for $-1 \le y \le 1$ has the leading coefficient $\bigl(\frac\ell2\bigr)^n$. By Chebyshev's theorem its greatest size is at least

$$\Bigl(\frac\ell2\Bigr)^n\cdot2^{1-n} = 2\Bigl(\frac\ell4\Bigr)^n ,$$

and it is exactly this number if $q$ is the right multiple of $T_n$. For $\ell = 4$ the number is $2$ for every degree. For $\ell < 4$ it tends to $0$ as $n$ grows, so there one can go as low as one likes. For $\ell > 4$ it is always more than $2$.
:::

:::write mirror proof | The same on both sides
Let $f$ be continuous on $[-1, 1]$ with $f(-x) = f(x)$ for all $x$. Prove that its best polynomial $p$ of degree at most $n$ also satisfies $p(-x) = p(x)$. What does this say about the degrees $2k$ and $2k + 1$? And how are the best errors for $|x|$ on $[-1, 1]$ and for $\sqrt x$ on $[0, 1]$ related?
+++ hint
How good is the polynomial $p(-x)$?
+++
The polynomial $p(-x)$ has a degree of at most $n$, and its error at $x$ is $f(x) - p(-x) = f(-x) - p(-x)$, the error of $p$ at $-x$. So it has the same greatest error, and since there is only one best polynomial, $p(-x) = p(x)$.

Then $p$ has only even powers. So the best polynomial for the degree $2k + 1$ has in fact a degree of at most $2k$, and the best errors for $2k$ and $2k + 1$ are the same.

Let $q$ be any polynomial of degree at most $k$. With $t = x^2$ the greatest value of $\bigl||x| - q(x^2)\bigr|$ on $[-1, 1]$ is the greatest value of $|\sqrt t - q(t)|$ on $[0, 1]$. The best $p$ for $|x|$ and the degree $2k$ is of the form $q(x^2)$, as it has only even powers. So the best error for $|x|$ and the degree $2k$ is the best error for $\sqrt t$ and the degree $k$. For $k = 1$ both are $\frac18$.
:::

:::write from-below proof | A bound from the other side
Let $f$ have $n + 1$ derivatives on $[-1, 1]$, and let the last one be at least $m > 0$ everywhere. Prove that no polynomial of degree at most $n$ has a greatest error on $[-1, 1]$ below $\frac m{2^n(n+1)!}$. Between which bounds does this place the best error for $e^x$ and degree $5$?
+++ hint
Take the weights for the $n + 2$ points where $T_{n+1}$ is $1$ or $-1$, the two ends among them. What is the alternating sum for $T_{n+1}$ itself, and what is it for $f$?
+++
Let $t_0 < \cdots < t_{n+1}$ be the points $\cos\frac{k\pi}{n+1}$ in increasing order, and $\lambda_k$ their weights. The alternating sum of the values of a function is, up to the sign, the coefficient $c$ of $x^{n+1}$ in the polynomial of degree at most $n + 1$ through these values.

For $T_{n+1}$ all terms have the same sign, and the sum is $\sum\lambda_k = 2^n$ in size.

For $f$ let $r$ be this polynomial. The function $f - r$ has $n + 2$ zeros. Between two zeros of a function its derivative [has a zero](/atom/ana.deriv.rolle). So $f' - r'$ has at least $n + 1$ zeros, and so on, and the derivative of order $n + 1$ has at least one, at some $\xi$. This says $f^{(n+1)}(\xi) = (n + 1)!\,c$. So $|c| \ge \frac m{(n+1)!}$.

For every $q$ of degree at most $n$ we have $|c| \le 2^n\max|f - q|$. This is the claim.

All derivatives of $e^x$ lie between $\frac1e$ and $e$ on $[-1, 1]$. So the best error for degree $5$ lies between $\frac1{23\,040\,e}$ and $\frac e{23\,040}$, that is, between about $0.000016$ and $0.000118$.
:::
