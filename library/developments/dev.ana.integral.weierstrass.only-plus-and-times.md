---
id: dev.ana.integral.weierstrass.only-plus-and-times
title: Can polynomials imitate every function?
status: draft
commission: the reading "can-polynomials-imitate-every-function" of the inquiry "function-limits" in docs/proposals/levels
checks: dev.ana.integral.weierstrass.only-plus-and-times/checks/
mathematics: dev.ana.integral.weierstrass.only-plus-and-times/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A machine knows only plus and times. You may store a few numbers in it, then you give it a number $x$, and it calculates. Whatever it does, the result is a polynomial in $x$, such as $3 - 2x + 5x^3$.

Now draw a curve over the interval from $0$ to $1$ without lifting the pen. It may have corners, steep places, small tremors where your hand shook. Can the machine imitate it so well that nobody sees a difference?

:::write guess line
Do you think that it can, for every curve? What could stand in the way? Guess, in one or two sentences.
:::

## Through more and more points

The first idea is to make the machine hit the curve. Through two points there is a line, through three points a parabola or a line, and through any $m$ points of the curve there is exactly one polynomial of degree less than $m$. So one takes many points in equal steps. Between two of them there is hardly any room left to go wrong.

Pull the seven points, so that the curve is yours, and then let the polynomial go through more and more points of it.

::live ana-functions/own-curve way=points

With a gentle curve all may go well for a while. With a corner, or a lonely peak, the polynomial begins to swing near the ends, and for many numbers of points it swings far beyond the curve. Try several, since it does not become worse with each new point. This is not a fault of the drawing, and it does not need corners. Even [a smooth hill](/atom/ana.approx.runge) does it, the curve $\frac1{1 + 25x^2}$ over the interval from $-1$ to $1$. With thirty points in equal steps the polynomial hits all of them, and [near the ends][^runge] it is wrong by more than three hundred times the height of the hill.

[^runge]: ![runge]
  The hill $\frac1{1 + 25x^2}$ and the polynomial through $14$ of its points. In the middle they stay close together.

A polynomial of so small a degree has no local freedom. If one of the points is moved, the polynomial changes everywhere, except at the other points.

:::pause
Perhaps equal steps are the mistake. Could one place the points more cleverly, closer together near the ends?
+++
For the hill, and for many other functions, this helps. But it does not help for all. However one fixes the points in advance, for each number of points, [there is a continuous function](/atom/ana.approx.false-interpolation) for which the polynomials through its points do not come close to it everywhere. For every single function there are points that suit it. But one would have to know them.
:::

## Ask for less

To hit the curve in many points was our own demand. Nobody had asked for it. We want to come close everywhere, and it does not matter whether the curve is hit anywhere. Then there is a much gentler way, by an average.

Take a coin that shows heads with the chance $x$. Toss it $n$ times, count the heads, and let $k$ be their number. For this you are paid $f(\frac kn)$, the height of the curve over the share of heads. What do you get on average?

If $n$ is large, the share of heads will most likely be close to $x$. As $f$ is continuous, the payment will most likely be close to $f(x)$. And the average is a sum over all possible $k$. The chance for exactly $k$ heads is $\binom nk x^k(1 - x)^{n - k}$, so the average payment is

$$p_n(x) = \sum_{k=0}^n f\bigl(\tfrac kn\bigr)\binom nk x^k(1 - x)^{n-k} .$$

This is a polynomial in $x$. Chance has made plus and times out of *close to*.

:::pause
Calculate $p_1$ and $p_2$ for $f(x) = x^2$. By how much do they miss?
+++
One toss pays $1$ for heads and $0$ for tails, so $p_1(x) = x$. For two tosses the payments are $0$, $\frac14$, $1$, and

$$p_2(x) = \tfrac14\cdot2x(1 - x) + x^2 = x^2 + \tfrac12x(1 - x) .$$

They are too large by $x(1 - x)$ and by $\frac12x(1 - x)$. We shall see at once that for $n$ tosses it is $\frac1n x(1 - x)$.
:::

How far is the share from $x$? Only [one number][^hills] is needed, the average of the *square* of the distance between $\frac kn$ and $x$. On average there are $nx$ heads. There are $n(n - 1)$ ordered pairs of two different tosses, and each of them consists of two heads with the chance $x^2$. So $k(k - 1)$, the number of ordered pairs of heads, is $n(n - 1)x^2$ on average, and $k^2$ is $n(n - 1)x^2 + nx$. Hence the average of $\bigl(\frac kn - x\bigr)^2 = \frac{k^2}{n^2} - 2x\frac kn + x^2$ is

$$\frac{n(n-1)x^2 + nx}{n^2} - 2x^2 + x^2 = \frac{x(1 - x)}n \;\le\; \frac1{4n} .$$

The last step holds for all $x$ at once, because $x(1 - x) = \frac14 - (x - \frac12)^2$. One bound for all points: this is what we shall need.

[^hills]: ![hills]
  The chances for the share of heads if $x = \frac3{10}$, for $10$, $40$ and $160$ tosses. The three hills are drawn equally high. Four times as many tosses make the hill half as wide.

:::atom ana.integral.weierstrass | Weierstrass's theorem
Let $f$ be continuous on a closed bounded interval, and let $\varepsilon > 0$. Then there is a polynomial $p$ with $|f(x) - p(x)| \le \varepsilon$ for all $x$ in the interval.
:::

For the interval from $0$ to $1$ one can now write the proof down. A different interval becomes this one by stretching and shifting, and this turns polynomials into polynomials.

On a closed bounded interval $f$ is bounded, say $|f| \le M$, and [one tolerance serves for all points](/read/dev.ana.cont.extreme.fastest-kilometre): there is $\delta > 0$ such that $|f(x) - f(y)| \le \frac\varepsilon2$ whenever $|x - y| < \delta$. The mistake $|f(x) - p_n(x)|$ is at most the average of $|f(x) - f(\frac kn)|$. The results with $|\frac kn - x| < \delta$ contribute at most $\frac\varepsilon2$. For all others $|f(x) - f(\frac kn)| \le 2M$, and also $1 \le \frac1{\delta^2}\bigl(\frac kn - x\bigr)^2$. So they contribute at most

$$\frac{2M}{\delta^2}\cdot\text{the average of }\bigl(\tfrac kn - x\bigr)^2 \;\le\; \frac{2M}{4n\,\delta^2} .$$

If $n$ is large enough, this is at most $\frac\varepsilon2$, for all $x$ together. $\blacksquare$

Here is your curve again. This time the machine calculates the average payment.

::live ana-functions/own-curve way=tosses

Averages never overshoot. The polynomial stays between the least and the greatest height of the curve, for every $n$. For this it is slow. Take the corner $|x - \frac12|$. At $\frac12$ it is $0$, and the average payment there is the average distance of the share from one half: $\frac14$ for two tosses, $\frac3{16}$ for four, and still about $0.04$ for a hundred. To bring it below one hundredth takes about $1600$ tosses. [A better polynomial](/read/dev.ana.approx.equioscillation.room-for-one-line) of degree $14$ does it, too.

::drills tosses

## One corner is enough

There is a second way, and it uses no chance at all. It begins with a single function that has a corner. On the interval from $-1$ to $1$ the polynomials given by $r_0 = 0$ and $r_{n+1} = r_n + \frac12(x^2 - r_n^2)$ [climb to $|x|$ uniformly](/read/dev.ana.contract.sup-norm.right-for-every-weight). So the machine can imitate one corner. It can move it, too: if $c$ lies between $0$ and $1$, then $r_n(x - c)$ comes close to $|x - c|$ for all $x$ from $0$ to $1$.

Now look at a polygon, a curve made of finitely many straight pieces, as you have pulled one above. *Every polygon is [a straight line and a sum of multiples][^corners] of such corners.* Let its corners inside the interval be at $c_1, \dots, c_m$. At $c_i$ the slope changes by some number $s_i$. The slope of $|x - c_i|$ changes by $2$ there, from $-1$ to $1$, and nowhere else. So subtract $\frac{s_i}2|x - c_i|$ from the polygon for each $i$. What is left has no corner any more, so it is a line.

[^corners]: ![corners]
  A polygon with two corners. Below it a line and the two corners that add up to it, one of them turned upside down.

Each of the finitely many corners can be approached by polynomials, and so can their sum with the line. And polygons come close to every continuous curve: divide the interval into pieces so short that $f$ changes by at most $\frac\varepsilon4$ on each of them, and join the points of the curve over the ends of the pieces. On each piece the polygon lies between two values of $f$ from this piece, so it is at most $\frac\varepsilon4$ away from $f$. Then approach the polygon to within $\frac\varepsilon2$. This proves Weierstrass's theorem a second time.

::proofs averages-or-corners

The first proof gives a formula. One reads off $n + 1$ heights and has the polynomial, and it is as well-behaved as an average. The second tells less about the polynomial, but it shows how little is needed. Only that one can add and multiply, and one corner.

## What was used of the polynomials?

Let $A$ be any collection of continuous real functions on a closed bounded interval that contains with two functions also their sum and their product, and that contains all constant functions. For example the sums of the form $a_0 + a_1e^x + a_2e^{2x} + \cdots + a_ne^{nx}$ make such a collection. When do the functions of $A$ come close to every continuous function?

There is one obvious obstacle. If two points $x \ne y$ give the same value for every function of $A$, then this remains so in the limit, and no function with $f(x) \ne f(y)$ can be reached. This is the only obstacle.

:::atom top.compact.stone-weierstrass | The theorem of Stone and Weierstrass
Let $A$ be as described, and suppose that for any two different points $x$ and $y$ there is a function in $A$ that has different values at $x$ and $y$. Then for every continuous real function $f$ and every $\varepsilon > 0$ there is $g$ in $A$ with $|f - g| \le \varepsilon$ everywhere. The same holds on every compact space.
:::

*Corners again.* Let us call a function *reachable* if functions of $A$ come as close to it as one likes, everywhere at once. If $g$ is reachable, so is $|g|$. For $g$ has its values between $-c$ and $c$ for some $c > 0$, and there is a polynomial $p$ close to $|t|$ for all $t$ from $-c$ to $c$. So $p(g)$ is close to $|g|$. And $p(g)$ is reachable, because sums and products of reachable functions are: if $g_1$ and $h_1$ in $A$ are close to $g$ and $h$, then $g_1h_1$ is close to $gh$, since all these functions are bounded. What is close to reachable functions is reachable. Therefore the larger and the smaller of two reachable functions are reachable as well, because

$$\begin{aligned}\max(g, h) &= \tfrac12\bigl(g + h + |g - h|\bigr), \\ \min(g, h) &= \tfrac12\bigl(g + h - |g - h|\bigr) .\end{aligned}$$

*Two points.* Take $x \ne y$. Some $k$ in $A$ has $k(x) \ne k(y)$. A suitable multiple of $k$ plus a constant has the value $f(x)$ at $x$ and $f(y)$ at $y$. So two values can always be hit, and for $x = y$ a constant will do. Nothing is said about the other points.

*Good from below.* Keep $x$ fixed. For each $y$ take such a function $h_y$ in $A$ with the right values at $x$ and at $y$. By continuity $h_y > f - \varepsilon$ not only at $y$, but in a whole neighbourhood of $y$. [Finitely many of these neighbourhoods cover the interval](/read/dev.ana.line.equivalent-forms.six-promises). [The largest of the finitely many $h_y$][^glue] is a function $g_x$ that is above $f - \varepsilon$ *everywhere*, and at $x$ it still has the value $f(x)$.

*Good from above.* Now let $x$ vary. Near $x$ we have $g_x < f + \varepsilon$. Again finitely many of these neighbourhoods cover everything. The smallest of the finitely many $g_x$ is below $f + \varepsilon$ everywhere, and it is still above $f - \varepsilon$. It is reachable, and so $f$ is. $\blacksquare$

[^glue]: ![glue]
  Straight lines, each of which hits the curve at two points. The largest of three lines through the same point is above the lower edge of the band from end to end.

The interval was used only through the finite coverings. This is why the theorem holds on every compact space, on a square, a sphere or a circle.

:::pause
Do the polynomials in $x^2$, the functions $a_0 + a_1x^2 + a_2x^4 + \cdots + a_nx^{2n}$, come close to every continuous function on $[-1, 1]$? And on $[0, 1]$?
+++
On $[-1, 1]$ no. They cannot tell $x$ from $-x$, so they never come close to the function $x$: at $1$ and $-1$ the same number cannot be close to both $1$ and $-1$.

On $[0, 1]$ yes. There different points have different squares, constants are among the functions, and one may add and multiply. So even $x$ is a uniform limit of polynomials in $x^2$, and no odd power is needed.
:::

:::note
*Real values matter.* On the circle of the complex numbers with $|z| = 1$ the polynomials in $z$ tell all points apart. But the function $\overline z$ cannot be approached. The average of $z\,p(z)$ over the circle is $0$ for every polynomial $p$, since the average of each power $z, z^2, z^3, \dots$ is $0$. The average of $z\,\overline z = 1$ is $1$. So the greatest distance between $p$ and $\overline z$ is at least $1$. For complex functions it is enough to ask in addition that with each $g$ also $\overline g$ belongs to $A$. Then real and imaginary parts are in reach, and the theorem holds.
:::

::drills families

## Nothing hides from all powers

Suppose that a continuous function $f$ on $[0, 1]$ is unknown, and that one can measure only its *moments*, the numbers

$$\int_0^1f(x)\,dx, \qquad \int_0^1x\,f(x)\,dx, \qquad \int_0^1x^2f(x)\,dx, \qquad \dots$$

Do they determine $f$? If two continuous functions have the same moments, their difference has only moments that are $0$. So the question is whether a function other than $0$ can hide from all the powers.

:::atom ana.integral.moments | A continuous function is determined by its moments
Let $f$ be continuous on $[0, 1]$, with $\int_0^1x^nf(x)\,dx = 0$ for all $n = 0, 1, 2, \dots$ Then $f = 0$.
:::

:::pause
Try to prove it. If all these integrals are $0$, then $\int_0^1p(x)f(x)\,dx = 0$ for every polynomial $p$. Which polynomial would you choose?
+++
One that is close to $f$ itself. Let $|f| \le M$ and $|f - p| \le \varepsilon$. Then

$$\int_0^1f^2 = \int_0^1f\,(f - p) + \int_0^1f\,p = \int_0^1f\,(f - p) \le M\varepsilon .$$

This holds for every $\varepsilon > 0$, so $\int_0^1f^2 = 0$. A continuous function whose square is positive at one point has a square that is positive on a whole interval around it, and then the integral would be positive. So $f = 0$.
:::

Finitely many moments would never be enough. The moments $0$ to $10$ of a polynomial $a_0 + a_1x + \cdots + a_{11}x^{11}$ are eleven linear expressions in its twelve coefficients. So there is [a choice of coefficients, not all $0$](/read/dev.lin.systems.how-many-solutions), for which all eleven are $0$.

In the same way [no continuous periodic function except $0$ hides from all waves](/read/dev.ana.fourier.unique.invisible-to-powers).

:::recall guess
This was your guess about the machine and the curve.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a closed bounded interval polynomials come as close as one likes to every continuous function.
- Do not ask them to hit it. An average over tosses comes close without hitting.
- One corner makes all polygons, and polygons come close to everything continuous.
- It is enough to have plus, times, constants, and to tell points apart. For complex functions add the conjugates.
- To show that $f$ is $0$, it is enough that $\int fp = 0$ for functions $p$ that come close to $f$.
:::

## Problems

:::write whole-line proof | On the whole line
Suppose that polynomials $p_1, p_2, \dots$ converge uniformly on all of $\mathbb R$ to a function $f$. Prove that $f$ is a polynomial. Where does the proof of Weierstrass's theorem break down for a function like $\sin x$ on $\mathbb R$?
+++ hint
How far apart are $p_n$ and $p_m$ if both are close to $f$? Which polynomials are bounded on the whole line?
+++
There is $N$ with $|p_n(x) - f(x)| \le 1$ for all $n \ge N$ and all $x$. So $|p_n - p_N| \le 2$ on all of $\mathbb R$. A polynomial of positive degree is not bounded on $\mathbb R$. So $p_n - p_N$ is a constant $c_n$ for each $n \ge N$. At $x = 0$ we see that $c_n = p_n(0) - p_N(0) \to f(0) - p_N(0)$. Call this limit $c$. Then $f = p_N + c$.

The function $\sin x$ is bounded and has one tolerance for all points. But the average over tosses knows only an interval of finite length: stretched to longer and longer intervals, it needs more and more tosses, and there is no last one.
:::

:::write also-hit proof | Close everywhere, and exact at some points
Let $f$ be continuous on $[0, 1]$, let $t_1, \dots, t_m$ be different points of the interval, and let $\varepsilon > 0$. Prove that there is a polynomial $p$ with $|f - p| \le \varepsilon$ on $[0, 1]$ and $p(t_i) = f(t_i)$ for all $i$. Why does this not contradict what happened to the hill?
+++ hint
Take a polynomial that is very close and repair it. The repair is a polynomial through $m$ small values.
+++
For each $i$ let $L_i$ be the polynomial of degree less than $m$ that is $1$ at $t_i$ and $0$ at the other $t_j$. Let $C$ be the sum of the greatest values of the $|L_i|$ on $[0, 1]$. By Weierstrass's theorem there is a polynomial $q$ with $|f - q| \le \frac\varepsilon{1 + C}$. Put

$$p = q + \sum_{i=1}^m\bigl(f(t_i) - q(t_i)\bigr)L_i .$$

At $t_i$ this is $f(t_i)$. And $|f - p| \le |f - q| + \sum_i|f(t_i) - q(t_i)|\,|L_i| \le \frac\varepsilon{1 + C}(1 + C) = \varepsilon$.

The hill was hit by the polynomial of the *smallest* possible degree. Here the degree of $p$ may be much larger than $m$, and this freedom is used to stay close between the points.
:::

:::write even-moments proof | Every second moment
Let $f$ be continuous on $[0, 1]$, and let $\int_0^1x^{2n}f(x)\,dx = 0$ for $n = 0, 1, 2, \dots$ Must $f$ be $0$? What if the interval is $[-1, 1]$, with integrals from $-1$ to $1$?
+++ hint
Which functions can be approached by polynomials in $x^2$?
+++
On $[0, 1]$ yes. The polynomials in $x^2$ contain the constants, can be added and multiplied, and tell the points of $[0, 1]$ apart. So by the theorem of Stone and Weierstrass there is such a polynomial $p$ with $|f - p| \le \varepsilon$, and $\int_0^1f^2 = \int_0^1f(f - p) \le M\varepsilon$ as before, where $|f| \le M$.

On $[-1, 1]$ no. For $f(x) = x$ all integrals $\int_{-1}^1x^{2n}\,x\,dx$ are $0$, because the two halves cancel. The same holds for every odd function, and one can show with even and odd parts that it holds for no other continuous function.
:::
