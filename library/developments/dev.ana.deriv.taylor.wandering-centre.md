---
id: dev.ana.deriv.taylor.wandering-centre
title: How well does a polynomial follow a function?
status: draft
commission: the reading "how-well-polynomial-follow-function" of the inquiry "derivative-first" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.deriv.taylor.wandering-centre/checks/
mathematics: dev.ana.deriv.taylor.wandering-centre/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Press the key for the sine on a calculator, with the angle $0.1$. (The angle is a length on the circle of radius $1$.) It shows $0.0998334166$. But at bottom a processor can do only simple arithmetic. It has never seen a circle. Where does it get the number from?

Try this, with pencil and paper:

$$0.1 - \frac{0.001}6 + \frac{0.00001}{120} = 0.09983341666\dots$$

The first ten digits after the point are the same, if one stops there and does not round! What have $6$ and $120$ to do with a circle?

:::write guess line
For the angle $1$ the same three terms, $1 - \frac16 + \frac1{120}$, give $0.841666\dots$ Do you think that this is too large or too small? And how many digits after the point agree with the true value? Can one know this without knowing the sine?
:::

## What one point knows

We stand at the point $0$, and see the sine only there. What do we see? Its value $0$. Its [slope][^slopes] $\cos 0 = 1$. The slope of the slope, $-\sin 0 = 0$. The slope of that, $-\cos 0 = -1$, and so on. We write $f^{(k)}$ for the function after $k$ steps, the $k$-th *derivative*, and $f^{(0)} = f$.

[^slopes]: [How does one calculate with slopes?](/read/dev.ana.deriv.mean-value.two-cameras)

Now we look for a polynomial of degree at most $n$ that looks the same from there: the same value, the same slope, the same slope of the slope, up to the step $n$.

:::pause
Let $p(x) = c_0 + c_1x + c_2x^2 + c_3x^3$. Calculate $p(0)$, $p'(0)$, $p''(0)$ and $p'''(0)$. Where does the $6$ come from?
+++
They are $c_0$, $c_1$, $2c_2$ and $6c_3$. Each step brings the exponent down as a factor, and $3 \cdot 2 \cdot 1 = 6$. All terms with a higher power still contain an $x$ and vanish at $0$, and all with a lower power are gone. So $c_3$ must be $\frac{f'''(0)}6$. For the sine this is $-\frac16$. The $120$ is $5 \cdot 4 \cdot 3 \cdot 2 \cdot 1$.
:::

So [there is no choice][^elsewhere]. In general, with any point $a$ as the centre, the coefficient of $(x - a)^k$ must be $\frac{f^{(k)}(a)}{k!}$. The polynomial with these coefficients up to $k = n$ is called the [*Taylor polynomial*][^picture] $T_n$ of $f$ at $a$.

[^elsewhere]: If $f$ is a polynomial, these first terms are simply its remainder on division by $(x - a)^{n + 1}$. A value at a point is a remainder too, on division by $x - a$. [How many theorems is the theorem on remainders?](/read/dev.ring.interpolation.crt.three-theorems)

[^picture]: ![sine]
  The sine, in red, and its polynomials of the degrees $1$, $3$, $5$ and $7$ at $0$. Each follows it a little farther.

::drills coefficients

## The centre goes for a walk

How large is the error $f(x) - T_n(x)$? We know $f$ at the point $a$, and we want to know something at $x$. One tends to keep $a$ and to move $x$. But there is a better idea: **keep $x$, and let the centre walk.**

At every point $t$ between $a$ and $x$ we put up a new polynomial with the centre $t$, and let it guess $f(x)$. How large is its error?

$$\begin{aligned}E(t) = f(x) &- f(t) - f'(t)(x - t) \\ &- \frac{f''(t)}2(x - t)^2 - \cdots \\ &- \frac{f^{(n)}(t)}{n!}(x - t)^n\end{aligned}$$

At the beginning, $t = a$, this is the error that we want to know. At the end, $t = x$, the polynomial [stands where it should guess][^walk], and the error is $0$.

[^walk]: ![walk]
  Three tangents of one curve, with the centres $a$, $t$ and nearer to $x$. Each guesses the height over $x$. The red pieces, drawn beside $x$, are the three errors.

:::pause
How does the error change? Find the slope of $E$, first for $n = 1$, where $E(t) = f(x) - f(t) - f'(t)(x - t)$. Then for $n = 2$.
+++
For $n = 1$ the product rule gives $E'(t) = -f'(t) - f''(t)(x - t) + f'(t)$. Two terms cancel, and $-f''(t)(x - t)$ remains.

For $n = 2$ there is one term more, $-\frac{f''(t)}2(x - t)^2$. Its slope is $-\frac{f'''(t)}2(x - t)^2 + f''(t)(x - t)$. The second part cancels what was left before. So $-\frac{f'''(t)}2(x - t)^2$ remains.
:::

It goes on like this. Every term cancels what the one before has left, and in the end there is only one term:

$$E'(t) = -\frac{f^{(n + 1)}(t)}{n!}\,(x - t)^n .$$

This one line contains everything. We know how fast the error changes at each moment, and that it ends at $0$. So we know how large it was at the beginning.

::live ana-deriv/centre

:::write two proof | Two ways to say it
Let $n \ge 0$, and let $f$ have $n + 1$ derivatives on an interval that contains $a$ and $x \ne a$.

1. Let $f^{(n + 1)}$ be continuous. Write $E(a)$ as an integral.
2. Now without this condition. Compare $E(t)$ with the function $G(t) = (x - t)^{n + 1}$, which also ends at $0$. [The mean value theorem for two functions][^two] says something about $\frac{E(a)}{G(a)}$. What?
+++ hint
$E(a) = -(E(x) - E(a))$, and this is a change.
+++
1. The change of $E$ is the area under its slope. So $0 - E(a) = \int_a^x E'(t)\,dt$, that is,
$$E(a) = \int_a^x\frac{(x - t)^n}{n!}\,f^{(n + 1)}(t)\,dt .$$
2. Both functions end at $0$. So $\frac{E(a)}{G(a)}$ is the quotient of their changes, and for some $\xi$ strictly between $a$ and $x$ it is the quotient of their slopes at $\xi$. Here $G'(\xi) = -(n + 1)(x - \xi)^n$ is not $0$. The powers cancel, and
$$\frac{E(a)}{(x - a)^{n + 1}} = \frac{f^{(n + 1)}(\xi)}{(n + 1)!} .$$
:::

[^two]: If $E$ and $G$ are continuous from $a$ to $x$ and have slopes in between, there is a $\xi$ strictly in between with $(E(x) - E(a))\,G'(\xi) = (G(x) - G(a))\,E'(\xi)$. [Two cameras](/read/dev.ana.deriv.mean-value.two-cameras)

:::atom ana.deriv.taylor | Taylor's theorem
Let $f$ have $n + 1$ derivatives on an open interval, and let $a$ and $x$ be different points of it. There is a $\xi$ strictly between $a$ and $x$ with

$$f(x) = T_n(x) + \frac{f^{(n + 1)}(\xi)}{(n + 1)!}(x - a)^{n + 1} .$$
:::

:::atom ana.integral.taylor | The error as an integral
Let $f$ have $n + 1$ derivatives on an interval that contains $a$ and $x$, and let $f^{(n + 1)}$ be continuous there. Then

$$f(x) = T_n(x) + \int_a^x\frac{(x - t)^n}{n!}f^{(n + 1)}(t)\,dt .$$
:::

The first form is easy to remember: the error looks like the next term, but with the derivative taken [at some point in between][^between]. The second form asks for a little more, and says more: it does not hide anything behind an unknown point. It also holds if the values of $f$ are complex numbers.

[^between]: For $n = 0$ it says $f(x) = f(a) + f'(\xi)(x - a)$. This is the mean value theorem itself.

::proofs walk

:::pause
Which digits of the sine of $1$ are sure? The sum $1 - \frac16 + \frac1{120}$ is the value at $x = 1$ of a Taylor polynomial of the sine with the centre $0$. Of which degree?
+++
It is $T_5(1)$. But the sixth derivative of the sine is $0$ at $0$, so it is also $T_6(1)$, and this is better. The seventh derivative is $-\cos$. So the error is $-\frac{\cos\xi}{5040}$ with $0 < \xi < 1$. Here $\cos\xi$ is positive and less than $1$. So the error is negative, and its size is less than $0.0002$. So the sine of $1$ lies between $0.84146$ and $0.84167$. So its digits begin with $0.841$: three digits after the point are sure. And the guess is too large.
:::

This is how one gets a number *with a guarantee*. A calculator needs more: it first [folds a large angle back][^fold] into a small one.

[^fold]: The sine repeats after $2\pi$. Mirrors then reduce the task to the sine or the cosine of an angle between $0$ and $\frac\pi4$, up to a sign that depends on the quadrant. Many programs use polynomials that divide the error more evenly over the interval. Many pocket calculators use another method, with rotations by fixed angles.

:::recall guess
Too large, by less than $\frac1{5040}$. The true value is $0.841470\dots$
:::

::drills errors

## When the polynomials never arrive

For a fixed $x$ take more and more terms. For the sine and for $e^x$ the error goes to $0$ for every $x$. The reason: between $0$ and $x$ the size of all their derivatives stays below one bound, and $n!$ wins against [every power][^wins]. So the function is the sum of an infinite series:

$$\sin x = x - \frac{x^3}{3!} + \frac{x^5}{5!} - \cdots$$

[^wins]: From $\frac{|x|^n}{n!}$ to the next one the factor is $\frac{|x|}{n + 1}$, and from some step on it is less than $\frac12$. [How can one see whether an infinite sum has a value?](/read/dev.ana.series.blocks.over-the-edge)

The series with the terms $\frac{f^{(k)}(a)}{k!}(x - a)^k$ for $k = 0, 1, 2, \dots$ is called the *Taylor series* of $f$ at $a$.

So the sine at the single point $0$ knows the sine everywhere! Is it always like this?

:::atom ana.deriv.false-taylor | Does one point know all?
Let $f$ have derivatives of every order on the whole line, and let its Taylor series at $0$ converge for every $x$. Then its sum is $f(x)$ for all $x$ near $0$.
:::

:::pause
Look at [the function][^flat] $f(x) = e^{-1/x^2}$ with $f(0) = 0$. For $x = 0.1$ it has $43$ zeros after the point before the first other digit. What is its slope at $0$? Compare $f(x)$ with a power of $x$.
+++
$e^y$ grows faster than every power of $y$. With $y = \frac1{x^2}$ this says that $\frac{f(x)}{x^k}$ goes to $0$ for every $k$. For $k = 1$ this is the slope at $0$, and it is $0$.

For $x \ne 0$ every derivative of $f$ is a sum of terms $\frac c{x^k}\,e^{-1/x^2}$, by the product and the chain rule. Divided by $x$ they still go to $0$. So, step by step, *all* derivatives at $0$ are $0$. All Taylor polynomials at $0$ are $0$. They never arrive.
:::

[^flat]: ![flat]
  $e^{-1/x^2}$. Near $0$ it is so flat that no Taylor polynomial at $0$ notices that it rises.

The claim is false. At $0$ this function has the same derivatives as the function $0$, and it is a different function. One can even glue the two together there, and all derivatives still exist. This is [not a defect but a tool][^glue].

::live ana-deriv/arrival

[^glue]: With such functions one builds a function with derivatives of all orders that is $0$ outside of an interval and positive inside, and with these one cuts large problems into small ones. For functions on a connected open region of the complex plane that have [a derivative at every point](/atom/ana.complex.identity) nothing like this can happen: there one small piece decides everything.

## Signs are enough

When does the series give the function back? We could ask for bounds on all derivatives. In [1914](https://eudml.org/doc/158674) Bernstein found a condition that asks for no bound at all.

:::atom ana.second-proofs.bernstein | No derivative is ever negative
Let $f$ have derivatives of all orders on the numbers between $a$ and $b$, and let *none of them be negative at any point*, $f$ itself included. Let $c$ be between $a$ and $b$. Then for all $x$ between $a$ and $b$ with $|x - c| < b - c$

$$f(x) = f(c) + f'(c)(x - c) + \frac{f''(c)}2(x - c)^2 + \cdots$$
:::

How can signs force numbers to go to $0$? Look at the error as an integral, for $c < x$.

:::write signs proof | Why the signs are enough
Let $c < x < y < b$, and let $R_n(x)$ be the error of $T_n$ at $x$, with the centre $c$.

1. Why is $0 \le R_n(y) \le f(y)$, for every $n$?
2. Put $t = c + u(x - c)$ into the integral for $R_n(x)$. What can you say about $\frac{R_n(x)}{(x - c)^{n + 1}}$ if $x$ is replaced by $y$?
3. Why does $R_n(x)$ go to $0$?
+++ hint
$f^{(n + 1)}$ never falls. Why?
+++
1. In the integral nothing is negative, so $R_n(y) \ge 0$. And $f(y) = T_n(y) + R_n(y)$, where all terms of $T_n(y)$ are not negative.
2. The quotient becomes $\int_0^1\frac{(1 - u)^n}{n!}f^{(n + 1)}(c + u(x - c))\,du$. The derivative after $f^{(n + 1)}$ is not negative, so $f^{(n + 1)}$ never falls. And $c + u(y - c)$ lies farther to the right than $c + u(x - c)$, or at the same place. So the integral does not get smaller if $x$ is replaced by $y$.
3. By 2 and 1
$$0 \le R_n(x) \le \Bigl(\frac{x - c}{y - c}\Bigr)^{n + 1}R_n(y) \le \Bigl(\frac{x - c}{y - c}\Bigr)^{n + 1}f(y) .$$
The fraction is less than $1$, and $f(y)$ does not depend on $n$. So the right side goes to $0$.
:::

The error at $x$ is only a part of the error at a point farther out, and this part goes to $0$ as $n$ grows. And the error farther out cannot be larger than the function. To the left of $c$ [one more small step][^left] is needed.

[^left]: There the powers change their signs, but there the derivatives are at most as large as at $c$, and a point $y$ on the right that is farther from $c$ than $x$ bounds the ones at $c$. [The whole proof](/atom/ana.second-proofs.bernstein.proof)

:::pause
And $f(x) = e^{-1/x^2}$? Look only at the numbers between $0$ and some $b > 0$. There $f$ is positive, and it rises. Can all its derivatives be positive or $0$ there?
+++
No. Glue: let $F$ be $f$ to the right of $0$, and $0$ elsewhere. $F$ has derivatives of all orders, and at $0$ they are all $0$. If no derivative of $f$ were negative between $0$ and $b$, then none of $F$ would be negative between $-b$ and $b$. By the theorem $F$ would be the sum of its series at $0$, that is, $0$. But $f$ is positive. So however small $b$ is, some derivative of $f$ is negative somewhere before $b$.
:::

::drills series

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The polynomial of degree at most $n$ that agrees with $f$ at $a$ in the value and the first $n$ derivatives has the coefficients $\frac{f^{(k)}(a)}{k!}$.
- Keep $x$ and let the centre walk from $a$ to $x$. The slope of the error has only one term. This gives the error as an integral, and also with a point in between.
- If one can bound the next derivative, one has a value with a guarantee.
- All derivatives at one point together need not determine the function near this point: $e^{-1/x^2}$. If neither $f$ nor any of its derivatives is negative anywhere on an interval around the point, the series gives $f$ back near the point.
:::

## Problems

:::write irrational proof | Is e a fraction?
We know $e = 1 + 1 + \frac1{2!} + \cdots + \frac1{n!} + \frac{e^\xi}{(n + 1)!}$ with $0 < \xi < 1$, and $e < 3$, for $\frac1{2!} + \frac1{3!} + \cdots$ is less than $\frac12 + \frac14 + \cdots = 1$.

1. Suppose that $e = \frac pq$ with whole numbers $p$ and $q > 0$. Multiply by $n!$ with an $n \ge q$, $n \ge 2$. Which terms are whole numbers?
2. Finish the proof that $e$ is no fraction.
3. For the sum $1 + \frac12 + \frac14 + \frac18 + \cdots$ multiply by $2^n$ in the place of $n!$. Why is there no contradiction?
+++ hint
How large is $n!\,\frac{e^\xi}{(n + 1)!}$?
+++
1. All except perhaps the last: $n!\,\frac pq$, because $q$ is one of the factors of $n!$, and $\frac{n!}{k!}$ for $k \le n$.
2. So the last one, $\frac{e^\xi}{n + 1}$, is a whole number, too. But it is positive and less than $\frac3{n + 1} \le 1$. There is no such whole number.
3. If one multiplies by $2^n$, all terms up to $\frac1{2^n}$ become whole numbers. What is left is $2^n\bigl(\frac1{2^{n + 1}} + \cdots\bigr) = 1$, and this is a whole number. The sum is $2$. For $e$ two things come together: the error is small even after the multiplication, and $n!$ in the end contains every possible $q$ as a factor.
:::

:::write extrema proof | Peak, valley or neither?
Let $f$ have derivatives of all orders, and $f'(0) = 0$. A *valley* at $0$ means that $f(x) > f(0)$ for all $x \ne 0$ near $0$, and a *peak* that $f(x) < f(0)$ for all these $x$.

1. Suppose that $f^{(k)}(0) \ne 0$ for some $k \ge 1$, and let $m$ be the smallest such $k$. When does $f$ have a peak at $0$, when a valley, and when neither?
2. What does this rule say about $e^{-1/x^2}$? Has it a valley at $0$?
+++ hint
$f(x) = f(0) + \frac{f^{(m)}(\xi)}{m!}x^m$. Which sign has $f^{(m)}(\xi)$ if $x$ is small?
+++
1. $T_{m - 1}$ is only the number $f(0)$. So $f(x) - f(0) = \frac{f^{(m)}(\xi)}{m!}x^m$. Near $0$ the derivative $f^{(m)}$ has the same sign as at $0$, because it has a slope and so is continuous. If $m$ is even, $x^m > 0$: a valley if $f^{(m)}(0) > 0$, and a peak if $f^{(m)}(0) < 0$. If $m$ is odd, $x^m$ changes its sign, and there is neither.
2. Nothing, for no derivative at $0$ is different from $0$. And yet there is a valley, for $e^{-1/x^2} > 0$ for $x \ne 0$. So the derivatives at the point cannot always decide: $-e^{-1/x^2}$ has the same list and a peak.
:::
