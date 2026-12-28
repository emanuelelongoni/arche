---
id: dev.ana.fourier.isoperimetric.always-improve
title: Why does a circle enclose the largest area?
status: draft
commission: the reading "why-is-the-circle-best" of the inquiry "fourier-series" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.fourier.isoperimetric.always-improve/checks/
mathematics: dev.ana.fourier.isoperimetric.always-improve/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

A closed fence of a given length shall enclose as much land as possible. The answer is a circle. Here is a proof.

Take any fence that is not a circle. Then one can improve it: there is another fence of the same length that encloses more. For example, if the fence has a dent, [turn the dent outwards][^dent]. For fences without dents there are other tricks, and one can really show that each fence except the circle can be improved. So the circle is best.

[^dent]: ![dent]
  The dent is reflected in the dotted line. The length stays the same, and the area grows.

And here, by the same method, is a proof that $1$ is the largest positive whole number. Take any other positive whole number $n$. Then one can improve it: $n^2$ is larger. So $1$ is the largest.

:::write guess line
What is missing in both proofs?
:::

## No best one

The second proof shows only this: *if* there is a largest positive whole number, it is $1$. There is none. In the same way the first proof shows: *if* there is a best fence, it is the circle. But why should there be one? Perhaps one can improve for ever, and no fence is best.

:::recall guess
Both proofs show that nothing else can be best. That something is best is missing. For the numbers it is false. For the fences it is true, but it must be proved.
:::

One can prove it with a sequence of better and better fences. But then one must show that these have a limit, and that the limit is again a fence of the same length. We shall go another way. We take *every* fence without corners, compare it directly with the circle, and never ask whether there is a best one. For this we need a formula for the length and the area. The waves will give it.

::drills improve

## The slowest wave

First a warm-up without curves. Let $f$ be a real function with period $1$ and a continuous derivative. Let it have the average $0$, and let it not be $0$ everywhere. So it swings above and below $0$. How flat can it be? Compare the mean square of $f$ with that of its slope.

We know two things. [The shares determine the mean square](/read/dev.ana.fourier.unique.invisible-to-powers): $\int_0^1|f|^2 = \sum|\hat f(n)|^2$. And [a derivative multiplies the share at $n$ by $2\pi in$](/read/dev.ana.fourier.smooth.same-waves-moved).

:::pause
Write $\int_0^1|f'|^2$ with the shares of $f$. Compare it with $\int_0^1|f|^2$, if $\hat f(0) = 0$.
+++
$$\int_0^1|f'(x)|^2\,dx = 4\pi^2\sum_nn^2|\hat f(n)|^2 .$$

The term with $n = 0$ is missing in both sums. For all other whole numbers $n^2 \ge 1$. So the integral is at least $4\pi^2\sum|\hat f(n)|^2 = 4\pi^2\int_0^1|f|^2$.
:::

:::atom ana.fourier.wirtinger | Wirtinger's inequality
Let $f$ have period $1$ and a continuous derivative, and let $\int_0^1f(x)\,dx = 0$. Then

$$\int_0^1|f(x)|^2\,dx \le \frac1{4\pi^2}\int_0^1|f'(x)|^2\,dx .$$

Equality holds if and only if $f = ae_1 + be_{-1}$ with complex numbers $a$ and $b$.
:::

:::pause
Why does equality hold only for these functions?
+++
The difference of the two sides is $\sum_{n \ne 0}(n^2 - 1)|\hat f(n)|^2$, up to a factor. No term is negative. If the sum is $0$, every term is $0$. So $\hat f(n) = 0$ whenever $n^2 > 1$. Only the shares at $1$ and $-1$ are left, and the shares determine $f$.
:::

An inequality between integrals has come from the inequality $n^2 \ge 1$, which holds for all whole numbers but $0$. And the case of equality came for free: it is read off from the numbers $n$ with $n^2 = 1$.

::drills slowest

## A curve is a sum of circular motions

Now the fence. A point runs once along it, in the time from $0$ to $1$. At the time $x$ it is at the place $z(x)$ in the complex plane. After one round it is back, and it can go on. So $z$ has period $1$. It is a function with complex values, and it has shares $c_n = \hat z(n)$. Let it have a continuous derivative. Then

$$z(x) = \sum_nc_ne^{2\pi inx} .$$

Look at a single term. The point $c_ne^{2\pi inx}$ runs on a circle around $0$ with the radius $|c_n|$, and it goes round $n$ times. If $n$ is negative, it runs clockwise. So [every closed curve is a sum of circular motions][^motions], one for each whole number. The motion with $n = 0$ stands still. It only says where the centre is.

[^motions]: ![motions]
  Four circular motions, one on top of the other, with $n = 1, -1, -2, 3$. Their end runs along the curve. Two moments are drawn.

:::pause
What does the point $z(x) = 2e_1(x) + e_{-1}(x)$ do?
+++
With $\varphi = 2\pi x$ it is $(2 + 1)\cos\varphi + i(2 - 1)\sin\varphi$. So it runs along an ellipse, with the half axes $3$ and $1$, counterclockwise.
:::

## Length and area

The fence has no corners. So let the point move with constant speed. Then the speed is the length $L$ of the curve, since a round takes the time $1$. So $|z'(x)| = L$ for all $x$. [Every fence without corners can be run through in this way.][^speed]

[^speed]: Without corners means: one can run through the fence with a continuous velocity that is never $0$. Then one can take the length of the way, divided by $L$, as the new time. This changes neither the length nor the area. The inequality holds for fences with corners, too, but this needs one more step.

:::write formulas proof | Two formulas
Let $z$ have period $1$, a continuous derivative and constant speed $L$, and let $c_n = \hat z(n)$. The area is

$$A = \frac12\int_0^1\operatorname{Im}\bigl(\overline{z(x)}\,z'(x)\bigr)\,dx .$$

1. Why is this the area? Look at the thin triangle with the corners $0$, $z(x)$ and $z(x + \Delta x)$.
2. Show that $L^2 = 4\pi^2\sum n^2|c_n|^2$.
3. Show that $A = \pi\sum n|c_n|^2$.
+++ hint
In part 3 use $\int f\bar g = \sum\hat f(n)\overline{\hat g(n)}$ with $f = z'$ and $g = z$.
+++
1. For complex numbers $v$ and $w$ the number $\frac12\operatorname{Im}(\bar vw)$ is the area of the triangle $0, v, w$, with a minus sign if one goes clockwise from $v$ to $w$. Here $w$ is about $v + z'(x)\Delta x$, and $\operatorname{Im}(\bar vv) = 0$. So the integral adds up the area that the ray from $0$ to the point sweeps over. If the curve has no crossings and runs counterclockwise around a region, what is swept over forwards and backwards outside the region cancels, and the area of the region is left. (An exact proof uses Green's theorem.)
2. $L^2 = \int_0^1|z'|^2$, because $|z'| = L$ everywhere. The shares of $z'$ are $2\pi inc_n$. So the integral is $\sum4\pi^2n^2|c_n|^2$.
3. $\int_0^1z'\bar z = \sum2\pi inc_n\overline{c_n} = 2\pi i\sum n|c_n|^2$. Half of the imaginary part is $\pi\sum n|c_n|^2$.
:::

Each circular motion of radius $r = |c_n|$ contributes to the area what it encloses, $\pi r^2$, and this $n$ times, because it goes round $n$ times. All that remains is to compare.

:::pause
Compare $L^2$ with $4\pi A$. When are they equal?
+++
$$L^2 - 4\pi A = 4\pi^2\sum_n(n^2 - n)|c_n|^2 .$$

For every whole number $n^2 \ge n$, so this is at least $0$. It is $0$ only if $c_n = 0$ for all $n$ with $n^2 > n$. The numbers with $n^2 = n$ are $0$ and $1$. So $z = c_0 + c_1e_1$. This is a circle, run through once counterclockwise, or a single point.
:::

:::atom ana.fourier.isoperimetric | The isoperimetric inequality
Let $z \colon \mathbb R \to \mathbb C$ have period $1$, a continuous derivative and constant speed $|z'(x)| = L$. So $z$ describes a closed curve of length $L$. Let $A = \frac12\int_0^1\operatorname{Im}(\bar zz')\,dx$. Then

$$4\pi A \le L^2 .$$

If $L > 0$, equality holds if and only if $z(x) = c + re^{2\pi ix}$ with $|r| = \frac L{2\pi}$: a circle that is run through once counterclockwise.

For a curve without crossings that runs counterclockwise around a region, $A$ is the area of the region.
:::

A circle encloses more than any other curve of the same length, *because $n^2 \ge n$ for whole numbers*. For numbers between $0$ and $1$ this is false. So it matters that the curve closes up after one round, for that is why only whole numbers occur.

:::note
*What about crossings?* If a curve crosses itself, $A$ counts each part of the plane as often as the curve winds round it, with a sign. The theorem holds all the same. The circle that is run through twice is the motion $re_2$. It has $L = 4\pi r$ and $A = 2\pi r^2$, so $L^2$ is $16\pi^2r^2$, and $4\pi A$ is only half of this.
:::

And the improvement of the beginning? No curve was improved here. The formula says at once, for each curve, how far it is from the best: every motion except $n = 0$ and $n = 1$ costs $4\pi^2(n^2 - n)|c_n|^2$. Let $D = L^2 - 4\pi A$. All these other motions together move a point by [at most $\frac{\sqrt{2D}}{2\pi}$][^near]. So if $D$ is small compared with $L^2$, the curve is nearly a circle.

[^near]: By the inequality of Cauchy and Schwarz the square of $\sum|c_n|$, without $n = 0$ and $n = 1$, is at most $\sum(n^2 - n)|c_n|^2 = \frac D{4\pi^2}$ times $\sum\frac1{n^2 - n}$. The last sum is $2$, for $\frac1{n^2 - n} = \frac1{n - 1} - \frac1n$.

::live ana-fourier/circles

::drills motions

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that everything else can be improved is not enough. There might be no best one.
- If one can name a candidate, and show that the difference to every other one is never negative, the candidate is a best one. Then one need not ask if a best one exists.
- With waves, an inequality between a function and its slope is an inequality between whole numbers, one for each frequency. Equality holds where the numbers are equal.
- A closed curve is a sum of circular motions. The one with frequency $n$ gives $4\pi^2n^2|c_n|^2$ to the mean square of the speed and $\pi n|c_n|^2$ to the area. At constant speed the mean square of the speed is $L^2$.
:::

The waves have turned a question of geometry into one about whole numbers. They do the same with heat: [What happens if each wave fades at its own rate?](/read/dev.ana.fourier.heat.fine-pattern-gone)

## Problems

:::write string proof | A string with fixed ends
Let $f$ be a real function on the interval from $0$ to $1$ with a continuous derivative and $f(0) = f(1) = 0$. Think of a stretched string. Show that

$$\int_0^1f'(x)^2\,dx \ge \pi^2\int_0^1f(x)^2\,dx ,$$

and find out when equality holds. Why is the factor not $4\pi^2$?
+++ hint
Continue $f$ to the interval from $-1$ to $1$ by $f(-x) = -f(x)$.
+++
Continue $f$ by $f(-x) = -f(x)$, and then with the period $2$. As $f(0) = f(1) = 0$, the new function $g$ is continuous. Its slope is continuous, too: at $0$ and at $1$ the slopes from both sides agree. The average of $g$ is $0$.

Now $h(x) = g(2x)$ has the period $1$. Wirtinger's inequality for $h$ says that the mean square of $h'$ is at least $4\pi^2$ times that of $h$. But $h'(x) = 2g'(2x)$, so the mean square of $h'$ is $4$ times that of $g'$. So the mean square of $g'$ is at least $\pi^2$ times that of $g$. The mean squares of $g$ and $g'$ over $[-1, 1]$ are those of $f$ and $f'$ over $[0, 1]$, by the symmetry.

Equality holds if $h = ae_1 + be_{-1}$. As $h(-x) = -h(x)$, this is a multiple of $\sin2\pi x$. So $f(x) = c\sin\pi x$.

The factor is smaller, because half a wave fits into the interval. On the circle a wave must close up. On the string it need only be $0$ at both ends.
:::

:::write polygon proof | The best polygon
Let $n \ge 3$, and let $z_0, z_1, \dots, z_{n - 1}$ be the corners of a polygon, as complex numbers, with $z_n = z_0$. Let $A = \frac12\sum_{j = 0}^{n - 1}\operatorname{Im}(\overline{z_j}z_{j + 1})$. This is the area, if the polygon has no crossings and the corners run counterclockwise. We show

$$\sum_{j = 0}^{n - 1}|z_{j + 1} - z_j|^2 \ge 4\tan\frac\pi n \cdot A .$$

1. Now there are only finitely many waves, $w_k(j) = e^{2\pi ikj/n}$ for $k = 0, \dots, n - 1$. Show that they are perpendicular for the product $\sum_ju(j)\overline{v(j)}$, and that $z_j = \sum_kc_kw_k(j)$ with suitable $c_k$.
2. Let $\theta = \frac\pi n$. Show that the left side is $4n\sum_k|c_k|^2\sin^2k\theta$ and that $A = n\sum_k|c_k|^2\sin k\theta\cos k\theta$.
3. Prove the inequality. When does equality hold?
4. Conclude: among all polygons with $n$ sides of the same length, the regular one has the largest area.
+++ hint
In part 3 use $\sin k\theta\cos\theta - \cos k\theta\sin\theta = \sin(k - 1)\theta$.
+++
1. $\sum_jw_k(j)\overline{w_l(j)}$ is the sum of the powers $1, q, \dots, q^{n - 1}$ of $q = e^{2\pi i(k - l)/n}$. For $k \ne l$ we have $q \ne 1$ and $q^n = 1$, so the sum is $0$. For $k = l$ it is $n$. So the $n$ waves are perpendicular to each other and none is $0$. The space of all lists of $n$ numbers has the dimension $n$, so they are a basis.
2. The step $z_{j + 1} - z_j$ has the coefficients $c_k(e^{2ik\theta} - 1)$, and $|e^{2ik\theta} - 1| = 2|\sin k\theta|$. By Pythagoras the left side is $n\sum|c_k|^2 \cdot 4\sin^2k\theta$. In the same way $\sum_j\overline{z_j}z_{j + 1} = n\sum|c_k|^2e^{2ik\theta}$, and half of the imaginary part of $e^{2ik\theta}$ is $\sin k\theta\cos k\theta$.
3. The left side minus the right side is

  $$\frac{4n}{\cos\theta}\sum_k|c_k|^2\sin k\theta\,\sin(k - 1)\theta .$$

  Here $\cos\theta > 0$, as $n \ge 3$. For $k = 0$ and $k = 1$ the term is $0$. For $2 \le k \le n - 1$ both angles lie between $0$ and $\pi$, so both sines are positive. So the difference is at least $0$, and it is $0$ exactly if $z_j = c_0 + c_1w_1(j)$. For $c_1 \ne 0$ this is a regular polygon, run through once counterclockwise.

4. If all sides have the length $\ell$, the left side is $n\ell^2$. So $A \le \frac{n\ell^2}{4\tan\theta}$, with equality only for the regular polygon.
:::
