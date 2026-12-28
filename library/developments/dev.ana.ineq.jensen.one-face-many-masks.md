---
id: dev.ana.ineq.jensen.one-face-many-masks
title: How many inequalities are Jensen's in disguise?
status: draft
commission: the reading "how-many-inequalities-jensen-s" of the inquiry "inequalities-ana" in docs/proposals/levels
checks: dev.ana.ineq.jensen.one-face-many-masks/checks/
mathematics: dev.ana.ineq.jensen.one-face-many-masks/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Here are three questions that seem to have nothing to do with each other.

Seven positive numbers have the sum $21$. How large can their product be?

A polygon has seven corners, and all of them lie on a circle of radius $1$. How large can its area be?

A weather service has to state every evening the chances of sun, clouds and rain for the next day. It is paid according to what then happens: if it had given this weather the chance $q$, it gets a fixed sum plus $\ln q$. The people there have their own opinion about the chances. Should they say what they believe, or is there something cleverer?

:::write guess line
Guess the three answers. What do they have in common?
:::

## Where, how heavy, on which curve?

The first question is an old acquaintance. [The geometric mean is at most the arithmetic mean](/read/dev.ana.ineq.jensen.same-money-every-month), so the product is at most $3^7 = 2187$, and only seven times the number $3$ gives as much. Behind this stood Jensen's inequality: beads on a convex curve have their centre of mass on the curve or above it.

$$f\Bigl(\sum_i w_ix_i\Bigr) \le \sum_i w_if(x_i) \qquad \Bigl(w_i \ge 0,\ \sum_i w_i = 1\Bigr) .$$

If the curve arches upwards, as the logarithm does, the inequality is turned round. Such a function is called *concave*. For the product one takes the seven numbers as points, with the same weight $\frac17$ each, and the curve $\ln$. Then the average of the logarithms is at most the logarithm of the average, which is $\ln3$.

So there are three things to be found: *Where are the beads? How heavy are they? On which curve do they lie?* Whoever can answer these for a new inequality has unmasked it.

Let us try it on the polygon. Join its corners to the centre. The angles there are $\theta_1, \dots, \theta_7$, with the sum $2\pi$, and a triangle with the angle $\theta$ has the area $\frac12\sin\theta$. So the area is $\frac12\sum\sin\theta_i$. The beads are the angles, all with the same weight, [on the curve of the sine][^arch].

[^arch]: ![arch]
  Seven angles as beads on the sine curve. The line touches the curve at the average.

Between $0$ and $\pi$ this curve is concave, and the average angle is $\frac{2\pi}7$. So the area is at most $\frac72\sin\frac{2\pi}7$, about $2.74$, and the regular polygon has it. Or is this too quick?

:::pause
What if one of the angles is larger than $\pi$?
+++
Then the centre lies outside the polygon, and this angle is a bead where the curve is no longer concave. (The formula for the area is still right. The sine is negative there, and the triangle is taken away.) Jensen's inequality cannot be used in this form.

But one of its proofs can. It used only a line that touches the curve at the average and stays on one side of it. At $\frac{2\pi}7$ the sine rises, so its tangent rises as well. Up to $\pi$ the tangent is above the curve, because the curve is concave there. From $\pi$ to $2\pi$ the tangent is even higher, and the sine is at most $0$. So all beads are on the line or below it, wherever they are. The regular polygon wins after all.
:::

::live ana-inequalities/own-polygon

The same argument works for every number of corners from four on. (For four the tangent is level, at the height $1$, and that is enough.) For three corners the tangent falls, and in the end it does get below the sine. But [a triangle that doesn't contain the centre is small anyway][^half].

[^half]: It lies in a half of the disc. So no side is longer than $2$, and the height over the longest side is at most $1$. The area is at most $1$, and the triangle with equal sides has $\frac{3\sqrt3}4$, about $1.30$.

## The honest forecast

Now the weather. There are $n$ possible kinds of weather. The service believes in the chances $p_1, \dots, p_n$, and states the chances $q_1, \dots, q_n$. On average, according to its own belief, it gets the fixed sum plus $\sum p_i\ln q_i$. If it is honest, it gets $\sum p_i\ln p_i$ instead. The difference is

$$\sum_i p_i\ln q_i - \sum_i p_i\ln p_i = \sum_i p_i\ln\frac{q_i}{p_i} .$$

Here the mask is thin. The weights are the $p_i$, for they are at least $0$ and have the sum $1$. The curve is the logarithm. And the beads are at the places $\frac{q_i}{p_i}$. Their average is $\sum p_i\cdot\frac{q_i}{p_i} = \sum q_i = 1$, and $\ln1 = 0$. So the difference is at most $0$.

:::atom prob.codes.divergence | Nothing is better than the truth
Let $p_1, \dots, p_n \ge 0$ have the sum $1$, let $q_1, \dots, q_n \ge 0$ have a sum of at most $1$, and let $q_i > 0$ whenever $p_i > 0$. Then
$$\sum_{p_i > 0}p_i\ln\frac{p_i}{q_i} \ge 0 ,$$
with equality only if $q_i = p_i$ for all $i$.
:::

There are small things to see to. If $p_i = 0$, the service doesn't expect this weather, and the term is left out. So the average of the beads is the sum of the remaining $q_i$, which is at most $1$. (And if $q_i = 0$ for a weather with $p_i > 0$, the average payment is $-\infty$, which is certainly not better.) For equality all beads must be at one place, since the logarithm is *strictly* concave. So $q_i = c\,p_i$ for all $i$ with $p_i > 0$, and $\ln c = 0$. Then these $q_i$ already have the sum $1$, and nothing is left for the others.

So honesty pays, and [nothing else pays as much][^payment].

[^payment]: This comes from the way of paying. One of the problems is about a service that is paid $q$ itself. There it often pays to exaggerate.

The honest service gets $\sum p_i\ln p_i$ on top of the fixed sum, a number that is at most $0$. Without the sign, $H = \sum p_i\ln\frac1{p_i}$ says how much it loses because the weather is uncertain. When is it largest?

:::pause
Find beads, weights and a curve for $\sum p_i\ln\frac1{p_i}$, where $n$ chances $p_i > 0$ have the sum $1$. What does Jensen's inequality say?
+++
The weights are the $p_i$ again, the curve is $\ln$, and the beads are at $\frac1{p_i}$. Their average is $\sum p_i\cdot\frac1{p_i} = n$. So $H \le \ln n$. There is equality only if all $\frac1{p_i}$ are equal, that is, if all kinds of weather are equally likely.
:::

This number is called the [*entropy*](/atom/prob.finite.entropy) of the chances. (Often one takes the logarithm to the base $2$. That only multiplies all entropies by the same number.) That it is largest for equal chances is the same fact as for the seven numbers and for the polygon. In all three cases the dullest answer is the best.

## Unmasking an old acquaintance

For the inequality of Cauchy and Schwarz we had [a proof of its own](/read/dev.ana.ineq.rearrangement.wet-receipt), with sizes and scaling. Is it also Jensen's? It speaks about two lists:

$$\Bigl(\sum_i a_ib_i\Bigr)^2 \le \Bigl(\sum_i a_i^2\Bigr)\Bigl(\sum_i b_i^2\Bigr) .$$

The curve will be the square, since nothing else is in sight. For the beads there is a hint that nearly always helps. *Ask when there is equality.* Then all beads are at one place, if the curve is strictly convex. Here there is equality if the lists are proportional, so if all quotients $\frac{a_i}{b_i}$ are the same number. Let these be the places of the beads.

:::pause
The beads are at $\frac{a_i}{b_i}$, on the curve $x^2$. Suppose that no $b_i$ is $0$. Which weights make $\sum a_ib_i$ out of the average of the beads?
+++
From $\frac{a_i}{b_i}$ one gets $a_ib_i$ by multiplying with $b_i^2$. The weights must have the sum $1$, so take $w_i = \frac{b_i^2}B$ with $B = \sum b_i^2$. Then the average is $\frac1B\sum a_ib_i$, and the average of the squares is $\frac1B\sum a_i^2$. So

$$\Bigl(\frac1B\sum_i a_ib_i\Bigr)^2 \le \frac1B\sum_i a_i^2 .$$

Multiply by $B^2$. If some $b_i$ are $0$, leave these $i$ out. On the left nothing changes, and on the right $\sum a_i^2$ only becomes smaller. If all are $0$, both sides are $0$.
:::

Hölder's inequality wears nearly the same mask. Let $p, q > 1$ with $\frac1p + \frac1q = 1$, and take only numbers $a_i \ge 0$ and $b_i > 0$. The curve is $x^p$ on $[0, \infty)$, the weights are $\frac{b_i^q}B$ with $B = \sum b_i^q$, and the beads are at $a_ib_i^{1 - q}$. The average of the beads is $\frac1B\sum a_ib_i$. And since $q + p(1 - q) = 0$, the average of their $p$-th powers is $\frac1B\sum a_i^p$. So

$$\frac1B\sum_i a_ib_i \le \Bigl(\frac1B\sum_i a_i^p\Bigr)^{1/p} , \qquad \sum_i a_ib_i \le \Bigl(\sum_i a_i^p\Bigr)^{1/p}B^{1/q} ,$$

because $1 - \frac1p = \frac1q$.

Here are three masks, and behind each one the same picture. Pull the beads.

::live ana-inequalities/masks

::drills masks

## Not everything is a mask

The hint can also be used the other way round. Look at this inequality, which belongs to Issai Schur.

:::atom ana.ineq.schur | Schur's inequality
For all $x, y, z \ge 0$ and each whole number $t \ge 1$
$$\begin{aligned}
x^t(x - y)(x - z) &+ y^t(y - z)(y - x) \\
&+ z^t(z - x)(z - y) \ge 0 .
\end{aligned}$$
:::

There is equality if all three numbers are equal. But there is also equality for $1, 1, 0$: each of the three terms is $0$. Now suppose somebody says that this is Jensen's inequality for some strictly convex curve, with three beads at the places $x$, $y$, $z$ and with positive weights. Then there would be equality only for $x = y = z$. So this mask doesn't exist, [and one need not look for it][^careful].

[^careful]: It says no more than this. A proof may use Jensen's inequality several times, or at other places, or for a curve that is straight in some part.

The proof is of another kind. The sum does not change if the numbers are exchanged, so let $x \ge y \ge z$. The first two terms together are $(x - y)\bigl(x^t(x - z) - y^t(y - z)\bigr)$. In the bracket both factors of the first product are at least as large as those of the second. So this is not negative, and the last term $z^t(x - z)(y - z)$ is not either. $\blacksquare$

It is a matter of order, not of averages.

## Taking from one and giving to another

Up to now one side of the inequality had all beads at one place. Can one also compare two lists that are both spread out? Three people have $7$, $4$ and $1$ coins. Three others have $5$, $5$ and $2$. For *which* convex functions $f$ is

$$f(5) + f(5) + f(2) \le f(7) + f(4) + f(1) \,?$$

Go from the first group to the second by moving coins. The one with $7$ gives $1$ to the one with $4$, and we have $6, 5, 1$. Then the one with $6$ gives $1$ to the one with $1$. Now they have $5, 5, 2$. Each time somebody richer has given to somebody poorer, and at most the difference of the two. Call this a *transfer*.

A transfer from $u$ to $v < u$ leads to two numbers between $v$ and $u$ with the same sum. If the part $s$ of the difference is given, $0 \le s \le 1$, they are $(1 - s)u + sv$ and $su + (1 - s)v$. Both are averages of $u$ and $v$. So use Jensen's inequality twice:

$$\begin{aligned}
f\bigl((1 - s)u + sv\bigr) &\le (1 - s)f(u) + sf(v) , \\
f\bigl(su + (1 - s)v\bigr) &\le sf(u) + (1 - s)f(v) .
\end{aligned}$$

Add these, and on the right there is $f(u) + f(v)$. So a transfer never makes the sum of the $f(x_i)$ larger, for any convex $f$ at all. The answer to the question is: for all of them.

Not every pair of lists can be compared like this. How does one see whether there is a way by transfers, without looking for it? Count the coins of the richest one, then of the two richest, then of the three richest. For $7, 4, 1$ this gives $7, 11, 12$, and for $5, 5, 2$ it gives [$5, 10, 12$][^stairs]. No number of the second list is above that of the first, and the last ones are equal.

[^stairs]: ![stairs]
  The coins of the richest one, of the two richest, and of all three. The lower line belongs to $5, 5, 2$.

:::atom lin.inequalities.majorisation | When one list is spread less than another
For two lists $x$ and $y$ of $n$ real numbers these three statements are equivalent.

- For each $k < n$ the $k$ largest numbers of $x$ have at most the sum of the $k$ largest numbers of $y$, and both lists have the same sum.
- One gets from $y$ to $x$ by transfers, up to the order of the numbers.
- $\sum_i f(x_i) \le \sum_i f(y_i)$ for every convex function $f$ on $\mathbb R$.
:::

We have seen that the third follows from the second. Why does the first follow from the third? The functions $f(u) = u$ and $f(u) = -u$ are both convex, and so the sums are equal. For the $k$ largest take $f(u) = \max(u - c, 0)$, where $c$ is the $k$-th largest number of $y$. This curve counts [only what lies above $c$][^above].

[^above]: For $y$ this is exactly the sum of the $k$ largest numbers less $kc$. For $x$ it is at least the sum of its $k$ largest numbers less $kc$, since no term is negative and each is at least $u - c$.

And from the first statement one finds the transfers [one after the other](/atom/lin.inequalities.majorisation.proof). Write both lists with the largest number first. Take the last place where the number of $y$ is too large, and the first place after it where it is too small. Move so much that one of the two becomes right. After at most $n - 1$ steps all of them are.

Try it. A coin goes from the first column that you choose to the second.

::live ana-inequalities/transfers

:::pause yes
Can the lists $5, 5, 2$ and $6, 3, 3$ be compared in this way, one or the other way round?
+++
No. The richest ones have $5$ and $6$, but the two richest together have $10$ and $9$. So neither list is spread less than the other. For some convex functions the first sum is larger, for others the second. For the square, by the way, the two sums are equal: $54$ and $54$.
:::

The entropy can now say more. The function $u\ln\frac1u$ is concave on $(0, 1]$, and it stays so if one gives it the value $0$ at $0$. So each transfer of chances, from a likelier kind of weather to a less likely one, never lowers the uncertainty. At the end of all transfers, when nothing is left to be moved, all chances are equal.

::drills spread

:::recall guess
This was your guess about the three answers.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To unmask an inequality, find the beads, the weights and the curve. If the curve is strictly convex and all weights are positive, equality means that the beads are together, and this tells where they are.
- What counts is a line that touches the curve at the average. The curve may even bend the other way far from there, if it stays on its side of the line.
- With a logarithm as payment nobody does better than by saying what they believe. Uncertainty is largest for equal chances.
- The inequalities of Cauchy and Schwarz and of Hölder are Jensen's, with weights made from one of the lists.
- Two lists can be compared for all convex curves at once exactly if transfers lead from one to the other. The sums of the largest numbers decide.
:::

## Problems

:::write shares proof | Shares
Let $n \ge 2$, and let $x_1, \dots, x_n > 0$ have the sum $1$. Show that
$$\sum_i\frac{x_i}{1 - x_i} \ge \frac n{n - 1} .$$
What does this say about $\frac a{b + c} + \frac b{c + a} + \frac c{a + b}$ for $a, b, c > 0$?
+++ hint
$\frac x{1 - x} = \frac1{1 - x} - 1$.
+++
All $x_i$ lie in $(0, 1)$. On this interval $f(x) = \frac x{1 - x} = \frac1{1 - x} - 1$ has the second derivative $\frac2{(1 - x)^3} > 0$, so it is strictly convex. The beads are at the $x_i$, with equal weights, and the average is $\frac1n$. So

$$\frac1n\sum_i\frac{x_i}{1 - x_i} \ge \frac{\frac1n}{1 - \frac1n} = \frac1{n - 1} .$$

For three numbers $a, b, c$ divide each by $a + b + c$. The fractions don't change, the sum becomes $1$, and $b + c$ becomes $1 - a$. So the three fractions have a sum of at least $\frac32$, with equality exactly for $a = b = c$.
:::

:::write roots proof | From the sides of a triangle
Let $a, b, c$ be the sides of a triangle. Show that
$$\sqrt{a + b - c} + \sqrt{b + c - a} + \sqrt{c + a - b} \le \sqrt a + \sqrt b + \sqrt c .$$
When is there equality?
+++ hint
The average of $a + b - c$ and $c + a - b$ is $a$.
+++
Let $u = b + c - a$, $v = c + a - b$ and $w = a + b - c$. They are positive, because each side is shorter than the other two together. Moreover $a = \frac{v + w}2$, $b = \frac{w + u}2$ and $c = \frac{u + v}2$. The root is strictly concave, so

$$\sqrt a \ge \frac{\sqrt v + \sqrt w}2, \quad \sqrt b \ge \frac{\sqrt w + \sqrt u}2, \quad \sqrt c \ge \frac{\sqrt u + \sqrt v}2 .$$

Add the three. Equality needs $u = v = w$, and this means $a = b = c$. In this case there is equality.
:::

:::write other-payment proof | Two other ways to pay
A weather service believes in the chances $p_1, \dots, p_n$ and states $q_1, \dots, q_n \ge 0$ with the sum $1$. Weather $i$ comes.

First let the payment be $q_i$ itself. What should the service state to get as much as possible on average? Then let the payment be $2q_i - (q_1^2 + \cdots + q_n^2)$. Show that now only honesty gives the best average.
+++ hint
In the second case compare with $\sum(q_i - p_i)^2$.
+++
In the first case the average payment is $\sum p_iq_i$. This is an average of the $p_i$ with the weights $q_i$, so it is at most the largest $p_i$. One gets as much by giving the likeliest weather the chance $1$. Honesty uses the weights $q_i = p_i$. So it pays less as soon as two chances that are not $0$ are different, for then a smaller one has a positive weight.

In the second case the average payment is

$$2\sum_i p_iq_i - \sum_i q_i^2 = \sum_i p_i^2 - \sum_i(p_i - q_i)^2 .$$

The first sum does not depend on what is stated. The second is $0$ exactly for $q_i = p_i$ for all $i$, and positive otherwise.
:::

:::write rain-known short | One chance is known
Of $n \ge 3$ kinds of weather the first has the chance $\frac12$. The other chances are not known. How large can the entropy $\sum p_i\ln\frac1{p_i}$ be at most?
+++ hint
A transfer between two of the others.
+++
The first term is $\frac12\ln2$. The others have the sum $\frac12$. The terms $p\ln\frac1p$ belong to a concave function on $[0, 1]$, with the value $0$ at $0$. So by Jensen's inequality the $n - 1$ other terms have at most the sum that they have for equal chances $\frac1{2(n - 1)}$. That is $\frac12\ln\bigl(2(n - 1)\bigr)$. Together

$$\tfrac12\ln2 + \tfrac12\ln2 + \tfrac12\ln(n - 1) = \ln2 + \tfrac12\ln(n - 1) .$$

It is reached if the others are equally likely.
:::
