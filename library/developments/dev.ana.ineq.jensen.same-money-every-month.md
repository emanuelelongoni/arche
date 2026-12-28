---
id: dev.ana.ineq.jensen.same-money-every-month
title: What does convexity give for nothing?
status: draft
commission: the reading "what-convexity-give-for-nothing" of the inquiry "inequalities-ana" in docs/proposals/levels
checks: dev.ana.ineq.jensen.same-money-every-month/checks/
mathematics: dev.ana.ineq.jensen.same-money-every-month/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Anna and Ben drink the same coffee. Anna buys one kilogram every month. Ben spends the same amount of money every month, and takes home whatever it buys. In March a kilogram costs $10$, and in April it costs $20$.

Anna has paid $30$ for two kilograms, so $15$ for each. Ben spends $60$ each time. In March he gets six kilograms and in April three. That makes nine kilograms for $120$, so about $13.33$ for each. [He has paid less for a kilogram than Anna][^less].

Was it luck? Let the prices be anything you like, for as many months as you like. Can Ben ever pay more for a kilogram than Anna?

[^less]: For a kilogram, and not less altogether. They do not take home the same amount. So the comparison doesn't tell either of them what to do. It is about the two averages.

:::write guess line
Guess: can it happen? And what is it about the prices that decides how large the difference is? One or two sentences.
:::

## Beads on a curve

At the price $p$ one unit of money buys $\frac1p$ kilograms. Draw this curve, and put a bead on it for each month, above the price of that month. All beads have the same weight. Where is [their centre of mass][^beads]?

[^beads]: ![beads]
  March and April as two beads. Their centre of mass lies on the chord between them, so it is above the curve.

It lies above the average price, $15$, because this is the average of the beads in the horizontal direction. And its height is the average of $\frac1{10}$ and $\frac1{20}$, that is $\frac3{40}$. This is how many kilograms a unit of Ben's money buys on average, so he pays $\frac{40}3 = 13.33\ldots$ for one kilogram. If the price had been $15$ all the time, a unit of money would have bought $\frac1{15}$. That is the height of the *curve* above $15$. Ben does better than this exactly because the centre of mass is higher than the curve.

So everything is in one property of the curve. A function on an interval is called *convex* if every chord of its graph lies nowhere below the graph:

$$f\bigl((1 - t)x + ty\bigr) \le (1 - t)f(x) + tf(y)$$

for all points $x$ and $y$ of the interval and all $t$ from $0$ to $1$.

A chord is where two beads can have their centre of mass, with any two weights. The curve $\frac1p$ is convex for $p > 0$, since its second derivative $\frac2{p^3}$ [is never negative](/read/dev.ana.deriv.sign.under-your-feet). What about three beads, or a hundred?

:::pause
You know where the centre of mass of two beads is. How do you find it for three?
+++
Join two of them into one, at their centre of mass and with both weights together. Then there are two beads. The joined bead need not lie on the curve, but it lies on a chord, so it is on the curve or above. To raise a bead can only raise the centre of mass.
:::

:::atom ana.ineq.jensen | Jensen's inequality
Let $f$ be convex on an interval, let $x_1, \dots, x_n$ be points of the interval, and let $w_1, \dots, w_n \ge 0$ be weights with $w_1 + \cdots + w_n = 1$. Then
$$f\Bigl(\sum_i w_ix_i\Bigr) \le \sum_i w_if(x_i) .$$
:::

*Join the beads one at a time.* For one bead nothing is claimed. Suppose that the inequality holds for $n$ beads, and take $n + 1$. Let $w$ be the weight of the last one. If $w = 1$, all others have the weight $0$, and both sides are $f(x_{n+1})$. Otherwise the others have the weight $1 - w$ together, and their centre of mass is above $y = \sum_{i \le n}\frac{w_i}{1 - w}x_i$. This $y$ lies between the smallest and the largest of the points, so in the interval. By assumption its height is at least $f(y)$. So the height of the whole is at least $(1 - w)f(y) + wf(x_{n+1})$. This is a point of the chord from $y$ to $x_{n+1}$, and it lies above the point $(1 - w)y + wx_{n+1}$, the average of all $x_i$. So it is not below the curve. $\blacksquare$

Ben can never pay more for a kilogram than Anna. Here are five months. Pull the prices.

::live ana-inequalities/own-prices

::drills beads

## One line instead of many chords

There is another way to see it, and it needs only one line. Let $m = \sum w_ix_i$ be the average of the points, and suppose first that it is not an end of the interval. Through the point of the graph over $m$ there goes a line that is [nowhere above the graph][^touch]: for a differentiable $f$ it is the tangent. Let its slope be $s$, so that

$$f(x) \ge f(m) + s\,(x - m) \qquad\text{for all } x \text{ in the interval.}$$

Now take the average over the points $x_i$. On the right the average of $x_i - m$ is $0$, and only $f(m)$ is left. On the left stands the average of the $f(x_i)$. That is all.

[^touch]: ![touch]
  The line touches the curve above the average. All the beads are on the line or above it, so their centre of mass is, too.

If $f$ has no derivative at $m$, one still finds such a line. All chords that end at $m$ from the left have slopes that are at most those of the chords that begin at $m$ to the right, because the graph over $m$ is not above any chord that passes over it. So [some number $s$](/read/dev.ana.line.supremum.the-missing-border) lies between the two kinds. And if $m$ is an end of the interval, then all points with a positive weight are at $m$, and both sides are $f(m)$.

::proofs joined-or-touched

The first proof uses nothing but the definition. The second tells more. It shows [when both sides are equal][^strict]. Call $f$ *strictly* convex if each chord between two different points lies above the graph, except at its two ends. Then the touching line meets the graph only over $m$. For if it met the graph a second time, the chord between the two places would be a piece of the line, and between them the graph would be below the line. So if some $x_i$ with a positive weight is not $m$, the left side is larger. *For a strictly convex function there is equality in Jensen's inequality exactly if all points with a positive weight coincide.*

[^strict]: The curve $\frac1p$ is strictly convex. So Ben and Anna pay the same for a kilogram only if the price has not changed at all.

Three things have been free to choose: the points, the weights and the curve. For each choice one gets an inequality for nothing.

## Growth has its own average

A sum of money grows by $50$ per cent in one year and shrinks by $40$ per cent in the next. On average that is $5$ per cent more each year. Is it?

:::pause
How much is left of $100$ after the two years?
+++
After the first year there are $150$, and $40$ per cent of this is $60$. So $90$ are left. One has lost a tenth, although the average of $+50$ and $-40$ is $+5$.
:::

Growth multiplies. The constant factor that has the same effect in two years is not the average of $1.5$ and $0.6$, but $\sqrt{1.5\cdot0.6} = \sqrt{0.9}$, about $0.949$. For positive numbers $a_1, \dots, a_n$ the root $\sqrt[n]{a_1a_2\cdots a_n}$ is their *geometric mean*. It is never larger than the usual, the arithmetic mean.

:::atom ana.ineq.amgm | The geometric and the arithmetic mean
For real numbers $a_1, \dots, a_n \ge 0$ with $n \ge 1$
$$\sqrt[n]{a_1a_2\cdots a_n} \;\le\; \frac{a_1 + a_2 + \cdots + a_n}n ,$$
with equality if and only if all the numbers are equal.
:::

For this take the curve $e^u$. It is strictly convex. Suppose that all $a_i$ are positive, and put the points at $u_i = \ln a_i$, all with the weight $\frac1n$. The average of the values $e^{u_i}$ is the arithmetic mean. And the value at the average is $e^{(u_1 + \cdots + u_n)/n}$, the geometric mean. Equality needs equal $u_i$, so equal $a_i$. If some $a_i$ is $0$, the left side is $0$, and there is equality only if all are $0$.

With other weights one gets $a_1^{w_1}a_2^{w_2}\cdots a_n^{w_n} \le w_1a_1 + \cdots + w_na_n$ in the same way. There are also [proofs without any curve](/atom/ana.ineq.amgm.comparison). One of them moves two numbers towards their mean and watches the product grow. For two numbers this is a picture that everybody can remember: [$\bigl(\frac{a + b}2\bigr)^2 - ab = \bigl(\frac{a - b}2\bigr)^2$][^square].

[^square]: ![square]
  A rectangle with the sides $a$ and $b$, and the square with the same perimeter. Move the pale strip, and the small square in the corner is what is missing.

## A ladder of means

Now there are three means for the prices. Anna pays the arithmetic one. Ben pays the *harmonic* mean, one divided by the average of the $\frac1{p_i}$. The geometric one lies between them, as we shall see. They are steps of one ladder. For positive numbers $x_1, \dots, x_n$ and positive weights with the sum $1$ let

$$M_r = \Bigl(\sum_i w_ix_i^r\Bigr)^{1/r} \quad (r \ne 0), \qquad M_0 = x_1^{w_1}x_2^{w_2}\cdots x_n^{w_n} .$$

Here $r$ may be any real number. With equal weights $M_{-1}$ is Ben's price, $M_1$ is Anna's, and $M_2$ is the root of the average square. For the numbers $1$ and $4$ with equal weights the steps $M_{-1}, M_0, M_1, M_2$ are $1.6$, $2$, $2.5$ and about $2.92$.

:::atom ana.inequalities-two.power-means | The means go up with their exponent
If $r < s$, then $M_r \le M_s$, with equality if and only if all the numbers $x_i$ are equal. For $r \to 0$ the means tend to $M_0$, for $r \to \infty$ to the largest of the numbers, and for $r \to -\infty$ to the smallest.
:::

For $0 < r < s$ this is Jensen's inequality for the curve $t^{s/r}$ and the points $x_i^r$. For the step from $0$ to a positive $r$ it is the inequality of the last part, for the numbers $x_i^r$. Negative exponents turn everything round, since the mean $M_{-r}$ of the $x_i$ is one divided by the mean $M_r$ of the $\frac1{x_i}$. The limits are in [the proof](/atom/ana.inequalities-two.power-means).

These are your five prices again. Go up and down the ladder.

::live ana-inequalities/ladder

:::pause
You ride up a mountain at $10$ kilometres an hour and come down the same way at $30$. What was your average speed? Which mean is it?
+++
The harmonic one, $15$ kilometres an hour. For a way of $30$ kilometres up and $30$ down one needs three hours and one hour, so $60$ kilometres take four hours. As with Ben, something is the same in both parts, here the way, and one divides by the changing number. If you ride for an hour at each speed, you get the arithmetic mean, $20$.
:::

::drills means

## How large is the difference?

If the prices hardly change, Anna and Ben pay nearly the same for a kilogram. A number that says how far apart the points are is the average of the squares of their distances from the mean,

$$V = \sum_i w_i(x_i - m)^2 .$$

For the function $x^2$ the difference of the two sides of Jensen's inequality is exactly $V$, as one sees by multiplying out. Every other function can be compared with this one.

:::atom ana.inequalities-two.jensen-gap | The gap lies between two multiples of the spread
Let $f$ be twice differentiable on an open interval, with $c \le f'' \le C$ there for two numbers $c$ and $C$. Then for all points $x_i$ of the interval and all weights
$$\tfrac c2\,V \;\le\; \sum_i w_if(x_i) - f(m) \;\le\; \tfrac C2\,V .$$
:::

The proof takes away a parabola. The function $f(x) - \frac c2x^2$ has a second derivative that is never negative, so it is convex. Its gap is at least $0$, and it is the gap of $f$ less $\frac c2V$. For the other side look at $\frac C2x^2 - f(x)$ in the same way.

:::pause
Take $f(p) = \frac1p$ and the prices $10$ and $20$ again. What do the bounds say, and what is the gap really? Between the two prices $f''$ lies between $\frac2{20^3}$ and $\frac2{10^3}$.
+++
The mean is $15$, and $V = 25$. So the gap lies between $\frac{25}2\cdot0.00025 = 0.003125$ and $\frac{25}2\cdot0.002 = 0.025$. Really it is $\frac3{40} - \frac1{15} = \frac1{120}$, about $0.0083$. (The theorem asks for an open interval. Take a slightly larger one, and let it shrink.)
:::

So for prices that lie close together the difference shrinks like the *square* of the distances. If they all move only half as far away from the same mean, about a quarter of it is left. (Far apart this can be quite wrong, because $f''$ then changes a lot between the points.) In calm times it hardly matters which of the two one imitates.

## What one product knows

Let $p > 1$ and $q > 1$ be two numbers with $\frac1p + \frac1q = 1$. They can serve as weights. Take two points $s$ and $t$ on the curve $e^u$, with the weights $\frac1p$ and $\frac1q$:

$$e^{s/p + t/q} \le \tfrac1pe^s + \tfrac1qe^t .$$

Every $x > 0$ can be written as $e^{s/p}$, and every $y > 0$ as $e^{t/q}$. Then $e^s = x^p$ and $e^t = y^q$.

:::atom ana.ineq.young | Young's inequality
Let $p, q > 1$ with $\frac1p + \frac1q = 1$, and let $x, y \ge 0$. Then
$$xy \;\le\; \frac{x^p}p + \frac{y^q}q .$$
:::

For $x = 0$ or $y = 0$ the left side is $0$. There is equality exactly for $x^p = y^q$, since then the two points coincide. For $p = q = 2$ the inequality only says that $(x - y)^2 \ge 0$.

A product has become a sum of two parts, and each part knows only one of the factors. If there are many products to be added, this is worth a great deal: one can add up the parts separately. This is how [a sum of products](/read/dev.ana.ineq.rearrangement.wet-receipt) can be bounded.

:::recall guess
This was your guess about Anna and Ben.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Beads on a convex curve have their centre of mass on the curve or above it.
- One line that touches the curve at the mean proves the same, and for a strictly convex curve it shows that equality needs equal points.
- With the curve $e^u$ this compares the geometric and the arithmetic mean, and with powers a whole ladder of means.
- Ask what stays the same while the other number changes. That decides which mean is meant.
- If the second derivative lies between $c$ and $C$, the gap lies between $\frac c2$ and $\frac C2$ times the average squared distance from the mean.
:::

## Problems

:::write box proof | The box that holds most
A closed box with the edges $x, y, z > 0$ has the surface $S = 2(xy + yz + zx)$. For a given $S$, which box has the largest volume?
+++ hint
What is the product of $xy$, $yz$ and $zx$?
+++
The product of the three areas is $(xyz)^2$, the square of the volume $V$. Their arithmetic mean is $\frac S6$. So

$$V^2 = (xy)(yz)(zx) \le \Bigl(\frac S6\Bigr)^3 ,$$

with equality exactly if $xy = yz = zx$. As all edges are positive, this means $x = y = z$. So the cube with the edge $\sqrt{\frac S6}$ has the largest volume, and no other box reaches it.
:::

:::write two-prices short | Exactly, for two prices
In two months the prices are $a$ and $b$, both positive. Let $m = \frac{a + b}2$ be the price that Anna pays on average, and $V = \bigl(\frac{a - b}2\bigr)^2$. Show that Ben pays exactly $\frac Vm$ less for each kilogram. Check it for $10$ and $20$.
+++ hint
$ab = m^2 - V$.
+++
Ben pays $\frac2{\frac1a + \frac1b} = \frac{2ab}{a + b} = \frac{ab}m$. And $ab = \bigl(\frac{a + b}2\bigr)^2 - \bigl(\frac{a - b}2\bigr)^2 = m^2 - V$. So he pays $\frac{m^2 - V}m = m - \frac Vm$.

For $10$ and $20$ we have $m = 15$ and $V = 25$, and $\frac{25}{15} = 1.67$ rounded, which is $15 - 13.33$.
:::

:::write rope short | Cutting a rope
A rope of $10$ metres is cut into some pieces, and the lengths of the pieces in metres are multiplied. How large can the product be, if you may choose the number of pieces and all the lengths?
+++ hint
First keep the number of pieces fixed.
+++
For $n$ pieces with the sum $10$ the product is at most $\bigl(\frac{10}n\bigr)^n$, with equality for equal pieces. So one has to compare $10$, $5^2 = 25$, $\bigl(\frac{10}3\bigr)^3 = 37.04$ rounded, $\bigl(\frac{10}4\bigr)^4 = 39.0625$, $2^5 = 32$, and so on.

From $5$ pieces on it only goes down. To pass from $n$ to $n + 1$ pieces multiplies $\bigl(\frac{10}n\bigr)^n$ by $\frac{10}{n + 1}\bigl(\frac n{n + 1}\bigr)^n$. For $n \ge 5$ the first factor is less than $2$, and the second is at most $\frac12$, because $\bigl(1 + \frac1n\bigr)^n \ge 2$. So the largest product is $39.0625$, for four pieces of $2.5$ metres.
:::
