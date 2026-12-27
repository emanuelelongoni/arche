---
id: dev.ana.laplace.unique.price-of-promises
title: What does a weighted sum over all times remember?
status: draft
commission: the reading "what-transform-remembers" of the inquiry "to-algebra" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.laplace.unique.price-of-promises/checks/
mathematics: dev.ana.laplace.unique.price-of-promises/mathematics.yaml
assumes: []
---

Somebody promises you payments that go on for ever. They do not say how large the payments will be. You may only go to a bank and ask what the promise is worth *today*.

The bank has a question in return: at which rate of interest? At a high rate the far future counts for little, at a low rate it counts for much. So you ask for the price at one per cent, at two per cent, at three per cent and so on, without end.

:::write guess line
Can you find out from this list of prices when how much will be paid? Would the first ten prices be enough?
:::

## What a promise is worth

Let interest be added at every moment, at the rate $p$ per year. Then one unit today grows to $e^{pt}$ in $t$ years. So one unit that is paid after $t$ years is worth $e^{-pt}$ [today][^weights].

[^weights]: ![weights]
  What one unit after $t$ years is worth today, at the rates $0.02$, $0.05$ and $0.2$.

Let the payments flow without a pause, $f(t)$ per year at the time $t$. We call $f$ a *stream*. Its price at the rate $p$ is the sum of all payments with their weights:

$$F(p) = \int_0^\infty e^{-pt}f(t)\,dt .$$

:::aloud
$e^{-pt}$ | e to the minus p t
$F(p)$ | F of p
$\int_0^\infty e^{-pt}f(t)\,dt$ | the integral from zero to infinity of e to the minus p t times f of t, d t
:::

Mathematicians call $F$ the *Laplace transform* of $f$. It turns [a function of time][^class] into a function of the rate.

[^class]: On this page a stream is a continuous function on $(0, \infty)$ whose integral from $0$ to $1$ is absolutely finite, and which later grows at most like $C\,e^{at}$ for some $a \ge 0$. The price exists for $p > a$. Payments may be negative.

:::pause
Find the price of the steady stream $f = 1$. Then the price of $f(t) = t$, and that of $f(t) = e^{-bt}$ with $b \ge 0$.
+++
$\int_0^\infty e^{-pt}dt = \frac1p$. By parts, $\int_0^\infty t\,e^{-pt}dt = \frac1p\int_0^\infty e^{-pt}dt = \frac1{p^2}$. And $e^{-pt}e^{-bt} = e^{-(p + b)t}$, so the third price is $\frac1{p + b}$.
:::

At five per cent, one unit a year for ever costs $\frac1{0.05} = 20$ units. Now somebody else offers you $\frac t{20}$ per year: nothing in the beginning, and more and more later. Its price is $\frac1{20p^2}$, and at five per cent this is $20$ as well. So [one price is not enough][^two].

[^two]: ![two]
  The prices of the steady stream and of the growing one (dotted). They agree at $p = 0.05$ and nowhere else.

:::pause
Are two prices enough? Find numbers $b$ and $c$ such that $1 + b\,e^{-t} + c\,e^{-2t}$ has the price $0$ at $p = 1$ and at $p = 2$.
+++
The price is $\frac1p + \frac b{p + 1} + \frac c{p + 2}$. At $p = 1$ this gives $6 + 3b + 2c = 0$, at $p = 2$ it gives $6 + 4b + 3c = 0$. So $b = -6$ and $c = 6$. Add this stream to any other one, and the two prices do not change.
:::

With ten prices it is the same. Take $1, e^{-t}, \ldots, e^{-10t}$ and ask for ten prices to be $0$. These are ten linear equations for eleven unknown numbers, and they always have a solution that is not zero. [No finite list of prices is enough.][^independent]

[^independent]: The solution gives a stream that is not $0$, because the functions $1, e^{-t}, \ldots, e^{-10t}$ are linearly independent: with $x = e^{-t}$ a combination of them is a polynomial, and it has only finitely many zeros.

::drills prices

## What prices are good for

Before we ask about all prices, let us see why anybody would want to describe a stream by its prices.

:::pause
Let $f$ have the price $F$. What is the price of its rate of change $f'$? Integrate by parts.
+++
$\int_0^\infty e^{-pt}f'(t)\,dt = \left[e^{-pt}f(t)\right]_0^\infty + p\int_0^\infty e^{-pt}f(t)\,dt = p\,F(p) - f(0)$.
:::

A derivative becomes a multiplication by $p$. What remains of the calculus is one number, [the value at the start][^start].

[^start]: At the upper end $e^{-pt}f(t)$ tends to $0$, since $p$ is larger than the exponent with which $f$ grows. The exact conditions are in [the rules of the transform](/atom/ana.laplace.rules).

So take an equation for a rate of change, for example

$$x' + 2x = e^{-t}, \qquad x(0) = 3 .$$

Ask for the price of both sides. With $X$ for the price of $x$ this says $pX - 3 + 2X = \frac1{p + 1}$. No derivative is left. Solve for $X$:

$$X = \frac3{p + 2} + \frac1{(p + 1)(p + 2)} .$$

:::pause
Which stream has this price? Write the last fraction as a difference of two simpler ones.
+++
$\frac1{(p + 1)(p + 2)} = \frac1{p + 1} - \frac1{p + 2}$. So $X = \frac1{p + 1} + \frac2{p + 2}$, and this is the price of $x(t) = e^{-t} + 2e^{-2t}$. Put it into the equation: $x' + 2x = e^{-t}$, and $x(0) = 3$.
:::

One divides, and one looks up. Take a swing that is pushed in its own rhythm, from rest:

$$x'' + x = \sin t, \qquad x(0) = x'(0) = 0 .$$

Two derivatives are a factor $p^2$. The price of $\sin t$ is $\frac1{p^2 + 1}$. So $X = \frac1{(p^2 + 1)^2}$. The denominator is $0$ at $p = i$ and $p = -i$, and *twice* at each. What does "twice" mean for the motion?

:::pause
The price of $t\,f(t)$ is $-F'(p)$: differentiate under the integral. Use this for $t\cos t$. The price of $\cos t$ is $\frac p{p^2 + 1}$.
+++
$-\left(\frac p{p^2 + 1}\right)' = \frac{p^2 - 1}{(p^2 + 1)^2}$. The price of $\sin t$ is $\frac{p^2 + 1}{(p^2 + 1)^2}$. The difference of the two is $\frac2{(p^2 + 1)^2}$. So $x(t) = \frac12(\sin t - t\cos t)$.
:::

The swing goes higher and higher, by the same amount in each round. The factor $t$ comes from the double zero. [One can see it in the denominator][^denominator] before one knows the solution.

[^denominator]: The denominator of the price of a solution does here what the denominator of [the series of a sequence](/read/dev.comb.genfun.solutions.recurrence-knows) does there.

::drills solve

## Can one go back?

In both examples we found a stream *with* the right price, and we said that it is *the* solution. There we could check it in the equation. But the method needs more. If two different streams had the same price at every rate, prices would be of little use.

:::atom ana.laplace.unique | Prices without end are enough
Let two streams have the same price at the rates $q + h, q + 2h, q + 3h, \ldots$, where $h > 0$ and both prices exist at $q$. Then the two streams are equal.
:::

So the list from the beginning is enough: one per cent, two per cent, and so on. In between and beyond nothing new can be learned.

Take the difference $f$ of the two streams. Its price is $0$ at all these rates, and we want to show that $f = 0$. To keep the formulas short, let $h = 1$ and $q = 0$, and let $f$ be a stream with $\int_0^\infty|f|$ finite. So

$$\int_0^\infty e^{-nt}f(t)\,dt = 0 \qquad\text{for } n = 1, 2, 3, \ldots$$

:::pause
All times from $0$ to $\infty$ should fit into a short interval. Which substitution makes the weights $e^{-nt}$ as simple as possible?
+++
Put $x = e^{-t}$. Then $e^{-nt} = x^n$. The time $0$ becomes [the point][^squeeze] $1$, and the far future comes close to $0$.
:::

[^squeeze]: ![squeeze]
  The times $0, 1, 2, 3, 4$ above, and below the points $x = e^{-t}$ that belong to them. The whole future after $t = 4$ has little room.

So the prices are integrals of a function on $(0, 1]$ against the powers $x^n$. But this function may be wild at both ends. We therefore [integrate once first][^once]. Let $g(t) = \int_0^tf$ be the amount that is paid up to the time $t$. It is continuous, it begins with $g(0) = 0$, and it tends to a limit. By parts,

$$0 = \int_0^\infty e^{-nt}g'(t)\,dt = n\int_0^\infty e^{-nt}g(t)\,dt .$$

[^once]: One may integrate because $g$ is bounded and $g(0) = 0$. In general one puts $e^{-qs}f(s)$ in the place of $f(s)$ and $x = e^{-ht}$. The proof is written out [here](/atom/ana.laplace.unique.proof).

Now put $x = e^{-t}$, and let $G(x)$ be the value of $g$ at the time that belongs to $x$. Then $G$ is continuous on $[0, 1]$, if we take the limit of $g$ as its value at $0$. As $dt = -\frac{dx}x$, we get

$$\int_0^1x^{n - 1}G(x)\,dx = 0 \qquad\text{for } n = 1, 2, 3, \ldots$$

So the integral of $G$ against $1$, against $x$, against $x^2$ is $0$, and therefore against *every polynomial*.

:::pause
Every continuous function on $[0, 1]$ is [as close as you like to a polynomial][^weierstrass]. Choose the polynomial that helps you most, and show that $G = 0$.
+++
Take a polynomial $P$ close to $G$ itself, $|G - P| \le \varepsilon$. Then $\int G^2 = \int G(G - P) + \int GP$. The last integral is $0$, and the first is at most $\varepsilon\max|G|$. As $\varepsilon$ is arbitrary, $\int G^2 = 0$. A continuous function whose square has the integral $0$ is $0$ everywhere.
:::

[^weierstrass]: This is [Weierstrass's theorem](/atom/ana.integral.weierstrass). We use it without a proof.

So $g = 0$: at no time has anything been paid. Hence $f = g' = 0$. $\blacksquare$

:::recall guess
The first ten prices are not enough, nor the first million. All of them together are.
:::

## Two streams that no bank can tell apart

The theorem speaks of prices that are *equal*. A bank gives prices up to a cent.

Let one stream pay $1000$ a year, evenly. Another one pays $1000(1 + \sin kt)$ a year, where $k$ is so large that the payments go up to $2000$ and down to $0$ once a day. Then $k = 2\pi\cdot365$, about $2293$.

:::pause
By how much do the prices differ? The price of $\sin kt$ is $\frac k{p^2 + k^2}$.
+++
By $\frac{1000\,k}{p^2 + k^2}$. This is less than $\frac{1000}k$, which is less than $0.44$, at every rate. The price itself is $20\,000$ at five per cent.
:::

With payments that go up and down once a minute, the difference is far below a cent, for every rate at once.

:::atom ana.laplace.false-near | Not true
*If the prices of bounded streams $f_1, f_2, \ldots$ tend to $0$, evenly for all rates, then the payments $f_n(t)$ tend to $0$ at every moment $t$.*
:::

[The streams $\sin nt$][^ripple] show it. So prices with an error, however small, say nothing about the payment at one moment. This does not contradict the theorem. That $f$ is determined by $F$ is one thing. That $f$ changes little if $F$ changes little is another, and it is false. If you want to go back from measured prices, you have to know something else about the stream, for example that it does not change fast.

[^ripple]: ![ripple]
  What $1 + \sin kt$ has paid up to the time $t$, and what the steady stream has paid (dotted). For larger $k$ the two are even closer. *Amounts* can be found from nearly right prices, as [the remark here](/atom/ana.laplace.false-near.witness) proves.

We have met this before. [The temperatures of a rod](/read/dev.ana.spread.recover.two-rods) at one moment know everything about a bounded start, and no thermometer can read it off. There as here, an integral with smooth weights presses down everything that swings fast.

::drills back

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A stream has a price for each rate, $F(p) = \int_0^\infty e^{-pt}f(t)\,dt$.
- The price of $f'$ is $p\,F(p) - f(0)$. So a linear equation with constant coefficients becomes an equation that one solves by dividing.
- Prices at equally spaced rates without end decide the stream. The time fits into $(0, 1]$, the weights become powers, and polynomials come close to everything. Finitely many prices never decide it.
- This holds for exact prices only. Fast ripples hardly change a price.
:::

:::write proof proof | From memory
Let $G$ be continuous on $[0, 1]$ with $\int_0^1x^nG(x)\,dx = 0$ for $n = 0, 1, 2, \ldots$ Show that $G = 0$. You may use that every continuous function on $[0, 1]$ is close to a polynomial.
+++ hint
Which polynomial would you like to have in the integral?
+++
Let $G$ be real, and $|G| \le M$. For $\varepsilon > 0$ choose a polynomial $P$ with $|G - P| \le \varepsilon$ on $[0, 1]$. By the assumption $\int GP = 0$. So $\int G^2 = \int G(G - P) \le M\varepsilon$. This holds for every $\varepsilon$, so $\int G^2 = 0$. If $G(c) \ne 0$, then by continuity $G^2 \ge \frac12G(c)^2$ on a short interval around $c$, and the integral would be positive.
:::

## Problems

::problem x.ana.laplace.zero-product

:::write late short | A promise that begins later
Let $f$ be a bounded stream with the price $F$, and let $d > 0$. The same payments are made, but each of them $d$ years later, and nothing before. Find the price. Then find the price of a stream that pays $1$ per year in the first year, nothing in the second, $1$ in the third, nothing in the fourth, and so on for ever. (It jumps, but the integral makes sense.) To which steady stream is its price close if the rate is very small?
+++ hint
Let $F$ be the price of the second stream. After two years it begins again.
+++
The price of the late stream is $\int_d^\infty e^{-pt}f(t - d)\,dt = e^{-pd}F(p)$. For the second one, the first year is worth $\int_0^1e^{-pt}dt = \frac{1 - e^{-p}}p$, and the rest is the whole stream two years later. So $F = \frac{1 - e^{-p}}p + e^{-2p}F$, and $F(p) = \frac{1 - e^{-p}}{p\,(1 - e^{-2p})} = \frac1{p\,(1 + e^{-p})}$. For small $p$ this is about $\frac1{2p}$, the price of a steady $\frac12$ per year. In fact the quotient of the two tends to $1$ for $p \to 0$.
:::
