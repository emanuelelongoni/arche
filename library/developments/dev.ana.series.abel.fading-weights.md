---
id: dev.ana.series.abel.fading-weights
title: What does a power series do at its border?
status: draft
commission: the reading "what-power-series-at-border" of the inquiry "series" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.series.abel.fading-weights/checks/
mathematics: dev.ana.series.abel.fading-weights/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Switch a lamp on. After half a minute switch it off, after another quarter of a minute on, after another eighth off, and so on. After one minute you have pressed the switch endlessly often. Is the lamp on or off?

Write $1$ for on and $0$ for off. To switch it on is $+1$, to switch it off is $-1$. So we ask for the value of

$$1 - 1 + 1 - 1 + 1 - 1 + \cdots$$

The value of a sum without end is the limit of its partial sums. Here they jump, and so there is none. But more than three hundred years ago the monk [Guido Grandi](https://archive.org/details/bub_gb_GmwxdGm37REC) thought about this sum. With brackets around each pair one gets a sum of nothings, and so $0$. With the brackets one place later one gets $1$. And he found $\frac12$. Where does it come from? For every $x$ between $0$ and $1$ we have a geometric sum,

$$1 - x + x^2 - x^3 + \cdots = \frac1{1 + x} .$$

Let $x$ come closer and closer to $1$. On the left every term goes to the term of Grandi's sum. The value, as one sees on the right, goes to $\frac12$.

:::write guess line
The partial sums are $1, 0, 1, 0, \dots$, and none of them is $\frac12$. What could the $\frac12$ still tell us about them? Guess in one line.
:::

The lamp is not half on. The rule for the switch says what happens before the minute is over, and nothing about the lamp after it. But the $\frac12$ is no accident either. To see what it means we go to the place where it appears: to the border of a power series.

## The circle

A *power series* is a sum $c_0 + c_1z + c_2z^2 + c_3z^3 + \cdots$ in which $z$ may still be chosen. The $c_n$ are fixed numbers. For which $z$ does it have a value?

Suppose that there is one $r > 0$ for which the terms $c_nr^n$ at least stay bounded, $|c_n|r^n \le M$ for all $n$. We do not ask for more. Now go inwards a little, to a $z$ with $|z| < r$.

:::pause
Compare the terms at $z$ with those at $r$. What follows?
+++
$|c_nz^n| = |c_n|r^n \cdot \left(\frac{|z|}r\right)^n \le M \cdot \left(\frac{|z|}r\right)^n$. This is a term of a geometric sum with a factor less than $1$. So the power series [converges absolutely][^compare] at $z$.
:::

[^compare]: *Absolutely* means that the sizes $|c_nz^n|$ have a finite sum too. This follows [by comparison](/read/dev.ana.series.blocks.over-the-edge). Everything here holds for complex numbers $z$ and $c_n$ too, with $|z|$ as the distance from $0$.

*Bounded* at one distance from $0$ gives *absolutely convergent* everywhere further in. So let $R$ be the least upper bound of all $r \ge 0$ for which the terms $c_nr^n$ are bounded. ($r = 0$ is always one of them. If there is no upper bound, $R$ is infinite.) If $|z| < R$, one of these $r$ is larger than $|z|$, and we are further in. If $|z| > R$, then $|z|$ is not one of them.

:::atom ana.series.radius | The circle of convergence
The power series converges absolutely if $|z| < R$. If $|z| > R$, its terms are not even bounded, and it has no value. (Here $R$ may be $0$, or infinite.)
:::

If $R$ is neither $0$ nor infinite, the points with $|z| = R$ form a circle around $0$ in the plane of the complex numbers, and $R$ is its *radius*. Inside, the series converges absolutely. Outside, it has no value. And on the circle? There our comparison says nothing, for it needs an $r$ larger than $|z|$. Look at three series with the radius $1$ (the terms are bounded for $r = 1$, and for no larger $r$):

$$\sum_{n \ge 1} z^n, \qquad \sum_{n \ge 1} \frac{z^n}n, \qquad \sum_{n \ge 1} \frac{z^n}{n^2} .$$

[^circles]: ![circles]
  The borders of the three series, with their $c_n$ for $n \ge 1$ written underneath. A dark border: the series has a value there. A light border, or the hole at $z = 1$: it has none.

:::pause
What do they do for $|z| = 1$? Begin with $z = 1$ and $z = -1$.
+++
In the first all terms have the size $1$. They do not go to $0$, so it has no value at any point of the circle. In the third the sizes are $\frac1{n^2}$, so it converges absolutely at every point.

At $z = 1$ the partial sums of the second pass every bound, and at $z = -1$ it has a value, because the signs change and the sizes fall to $0$. And everywhere else on the circle it has a value as well: the sums $z + z^2 + \cdots + z^n$ [stay bounded][^rhythm], and the $\frac1n$ fall to $0$.
:::

[^rhythm]: They are $\frac{z - z^{n + 1}}{1 - z}$, so their size is at most $\frac2{|1 - z|}$, for all $n$. (The closer $z$ is to $1$, the larger is this bound.) That this is enough was [an exercise on signs in any rhythm](/read/dev.ana.series.rearrangement.the-head-start). The proof there also works for [complex numbers](/atom/ana.series.dirichlet-test).

So [every border][^circles] is a case of its own. But *if* the series has a value at a point of the border, this value is tied to the values on the radius that leads there. This is what we want to see.

::drills circle

::live ana-series/border-walk

## Averages forgive

Back to the lamp. Its partial sums are $1, 0, 1, 0, \dots$ Take their averages: the first alone, the first two, the first three, and so on.

$$1, \quad \frac12, \quad \frac23, \quad \frac12, \quad \frac35, \quad \frac12, \quad \cdots$$

They go to $\frac12$. So this is one thing that $\frac12$ can mean: *in the long run the lamp is on in half of the steps*. (We count steps, not time. The steps get shorter, and in the first minute the lamp is on for $\frac12 + \frac18 + \frac1{32} + \cdots = \frac23$ of the time.)

Can averages also do harm? If a sequence has a limit already, do its averages find the same one?

:::atom ana.series.cesaro | Averages find the limit
If $a_1, a_2, a_3, \dots$ go to $a$, then the averages $\dfrac{a_1 + a_2 + \cdots + a_n}n$ go to $a$ too.
:::

:::pause
Why? The first million terms may be wild. What happens to them in the average of the first $n$, if $n$ is very large?
+++
Let $\varepsilon > 0$. From some place $N$ on all terms are closer than $\varepsilon$ to $a$. The terms before this place are finitely many. The sizes of their errors add up to some amount $C$, and in the average this counts as at most $\frac Cn$. This goes to $0$. The others are together wrong by less than $n\varepsilon$, and in the average by less than $\varepsilon$. So for large $n$ the average is wrong by less than $2\varepsilon$.
:::

We look once more at what was used, because we shall need it three times. An average gives every term a *weight*. Here the first $n$ terms have the weight $\frac1n$ and the others $0$. We used three things:

- [no weight is negative][^between],
- the weights add up to $1$,
- every single place *loses its weight* in the course of time: for each fixed $k$ the weight of $a_k$ goes to $0$.

[^between]: With finitely many points of the plane, weights that are not negative and add up to $1$ give exactly the points that [lie between them](/read/dev.geo.between.hull.the-dog-is-home). So an average of points of a disc is again a point of the disc.

Let us call such weights *fading*. The proof asks for nothing else. The early terms are finitely many, and each loses its weight, so their share of the error goes to $0$. The late ones are all close to the limit. It does not even matter if *all* the infinitely many places have a weight. The $a_k$ are bounded, $|a_k| \le B$ for all $k$, so the sizes in the average add up to at most $B$, and the average still has a value.

:::atom ana.tauberian.toeplitz | Fading weights
Let $w_{n,k} \ge 0$ be the weight of the term number $k$ in the average number $n$, with $\sum_k w_{n,k} = 1$ for every $n$, and for every $k$ let $w_{n,k} \to 0$ if $n$ grows. If $a_1, a_2, a_3, \dots$ go to $a$, the weighted averages $\sum_k w_{n,k}\,a_k$ go to $a$ too.
:::

In general there is no way back. With equal weights $1, 0, 1, 0, \dots$ has averages with a limit, and it has no limit itself. [Averages forgive][^false], and whoever forgives does not remember everything.

[^false]: So it is false that [a sequence converges if its averages do](/atom/ana.series.false-cesaro).

::drills weights

:::write quarter proof | A wilder sum
Take $1 - 2 + 3 - 4 + 5 - \cdots$

1. What are the partial sums? Do their averages have a limit?
2. Take the averages of the averages. To which number do they go?
3. For $0 \le x < 1$ find the value of $1 - 2x + 3x^2 - 4x^3 + \cdots$, and let $x$ go to $1$. What do you notice?
+++ hint
For the third part multiply the geometric sum $1 - x + x^2 - \cdots$ [by itself](/read/dev.ana.series.rearrangement.the-head-start).
+++
1. The partial sums are $1, -1, 2, -2, 3, -3, \dots$ After an even number of them the average is $0$. After $2m - 1$ of them ($m = 1, 2, 3, \dots$) it is $\frac m{2m - 1}$, and this goes to $\frac12$. So the averages have no limit.
2. Every second average is $0$. The others go to $\frac12$, so their own averages do too. Among the first $n$ averages the share of these others goes to $\frac12$. So the average of the first $n$ averages goes to $\frac12 \cdot \frac12 = \frac14$.
3. The sum $1 - x + x^2 - \cdots$ converges absolutely, so we may multiply. In its product with itself $x^n$ comes $n + 1$ times, always with the sign $(-1)^n$. So the value is $\frac1{(1 + x)^2}$, and this goes to $\frac14$. It is the same number. The power series finds at once what the averages find only at the second attempt.
:::

## A power series is an average

Now we go to the border. Let $a_0 + a_1 + a_2 + \cdots$ be a sum with the value $s$, and let $s_n$ be its partial sums. We put a power series over it,

$$f(x) = a_0 + a_1x + a_2x^2 + \cdots \qquad (0 \le x < 1) .$$

It has a value. For the $a_n = s_n - s_{n - 1}$ go to $0$, so they are bounded. Does $f(x)$ go to $s$ if $x$ goes to $1$? In every term we may put $x = 1$. But [a limit in every term](/read/dev.ana.exchange.double-sum.coins-and-debts) may lose something, if there is no ceiling: numbers $M_n$ with a finite sum and $|a_nx^n| \le M_n$ for all $x$. And if $a_0 + a_1 + \cdots$ converges only by its signs, there is none. For if $x$ goes to $1$, we get $|a_n| \le M_n$, and the $|a_n|$ have no finite sum.

So let us not look at the terms, but at the partial sums. We have $a_n = s_n - s_{n - 1}$ for $n \ge 1$, and $a_0 = s_0$.

:::pause
Express $f(x)$ by the $s_n$. Then look at the numbers with which they are multiplied.
+++
The $s_n$ have a limit, so they are bounded, and $s_0 + s_1x + s_2x^2 + \cdots$ converges absolutely. So we may split and sort:
$$\begin{aligned} f(x) &= s_0 + (s_1 - s_0)x + (s_2 - s_1)x^2 + \cdots \\ &= s_0(1 - x) + s_1(x - x^2) + s_2(x^2 - x^3) + \cdots \\ &= (1 - x)\left(s_0 + s_1x + s_2x^2 + \cdots\right) . \end{aligned}$$
The number $s_n$ has the weight $(1 - x)x^n$. No weight is negative. They add up to $(1 - x) \cdot \frac1{1 - x} = 1$. And if $x$ goes to $1$, every single one goes to $0$. They are fading weights!
:::

[^weights]: ![weights]
  Weights for the numbers $s_0, s_1, s_2, \dots$ from left to right. In light green equal weights for the first ten. The lines join the first thirty weights $(1 - x)x^n$ for three values of $x$. The closer $x$ is to $1$, the lower they begin and the more slowly they fall. The places from number $K$ on have together the weight $x^K$, and for $x \to 1$ this goes to $1$.

So for $0 \le x < 1$ [the value of the power series is an average of all the partial sums][^weights]. The proof is already done.

:::atom ana.series.abel | Abel's theorem
Let $a_0 + a_1 + a_2 + \cdots$ have the value $s$. Then $a_0 + a_1x + a_2x^2 + \cdots$ goes to $s$ if $x$ goes to $1$ from below.
:::

(In the statement on fading weights the averages were numbered. But if it holds for every sequence of numbers $x$ with $0 \le x < 1$ that goes to $1$, it holds for $x \to 1$ from below.)

If the series has a value at another point $z$ of the border, the theorem says the same for the way along the radius: put $c_nz^n$ in the place of $a_n$. About other ways to $z$ it says nothing.

And now we know what the $\frac12$ of the lamp means. Its partial sums have no limit, but they are bounded, and for our calculation this was enough. So the power series is an average of $1, 0, 1, 0, \dots$, and $\frac12$ is the limit of these averages $\frac1{1 + x}$. The equal weights and the weights of the power series agree on it. (Other fading weights need not. Give the same weight $\frac1{n + 1}$ to $s_0, s_2, \dots, s_{2n}$, and $0$ to the others. These weights fade too, and every average is $1$.)

::live ana-series/rhythm

## What the border gets from inside

Inside the circle everything converges absolutely. So one may move terms and multiply sums there. Abel's theorem carries the results to the border, wherever the sums on the border have values. Here is an old debt that it pays.

One can multiply [two sums without end][^product], $a_0 + a_1 + \cdots$ with the value $A$ and $b_0 + b_1 + \cdots$ with the value $B$, by going along the diagonals: $c_n = a_0b_n + a_1b_{n - 1} + \cdots + a_nb_0$. If one of the two converges absolutely, the $c_n$ have the sum $AB$. If neither does, the $c_n$ may have no sum. But suppose that they have one. Could it be another number than $AB$?

[^product]: [May the terms of an infinite sum be moved?](/read/dev.ana.series.rearrangement.the-head-start) There $1 - \frac1{\sqrt2} + \frac1{\sqrt3} - \cdots$, multiplied by itself, gave a sum without a value.

:::pause
Let all three sums have values, $A$, $B$ and $C$. Show that $C = AB$.
+++
Multiply the terms number $n$ by $x^n$, for $0 \le x < 1$. Let $a(x)$, $b(x)$ and $c(x)$ be the three power series. All three converge absolutely, because $a_n$, $b_n$ and $c_n$ are bounded. So $c(x) = a(x) \cdot b(x)$. Now let $x$ go to $1$. By Abel's theorem, used three times, the left side goes to $C$, and the right side to $AB$.
:::

Nobody has moved a term on the border. We have gone inside, multiplied there, and come out again. In the same way one finds values. For example $x - \frac{x^2}2 + \frac{x^3}3 - \cdots$ is the logarithm $\ln(1 + x)$ for $0 \le x < 1$. (We only quote this.) At $x = 1$ the series has a value, because the signs change and the sizes fall to $0$. By Abel's theorem it is the limit of $\ln(1 + x)$, and so $\ln 2$.

## The way back

If the sum has a value, the function goes to it. The reverse is false, as the lamp shows: $\frac1{1 + x}$ goes to $\frac12$, and $1 - 1 + 1 - \cdots$ has no value. But the terms of this sum do not even go to $0$. What if they are small?

:::atom ana.tauberian.tauber | Tauber's theorem
Let $f(x) = a_0 + a_1x + a_2x^2 + \cdots$ go to $s$ if $x$ goes to $1$ from below, and let $n\,a_n$ go to $0$. Then $a_0 + a_1 + a_2 + \cdots$ has the value $s$.
:::

*Proof.* We compare the partial sum $s_N$ with $f(x)$ at a well chosen place: $x = 1 - \frac1N$, for $N \ge 1$. (The $a_n$ are bounded, so $f(x)$ converges absolutely.) Then

$$|s_N - f(x)| \le \sum_{n = 1}^N |a_n|(1 - x^n) + \sum_{n > N} |a_n|x^n .$$

In the first sum we use $1 - x^n \le n(1 - x) = \frac nN$. So [it is at most][^bern] $\frac1N \sum_{n = 1}^N n|a_n|$. Look closely: this is the average of the numbers $n|a_n|$. They go to $0$, and so their averages do.

[^bern]: $x^n \ge 1 - n(1 - x)$ is the [inequality of Bernoulli](/atom/ana.ineq.bernoulli).

In the second sum let $N$ be so large that $n|a_n| < \varepsilon$ for all $n > N$. Then $|a_n| < \frac\varepsilon n < \frac\varepsilon N$, and the powers $x^n$ add up to at most $\frac1{1 - x} = N$. So this sum is at most $\varepsilon$.

So $s_N - f\left(1 - \frac1N\right)$ goes to $0$, and $s_N$ goes to $s$. $\blacksquare$

[^littlewood]: This is a theorem of [Littlewood](/atom/ana.tauberian.littlewood), and much harder. Such ways back, from an average to the thing itself, are called *Tauberian*. One of them, together with some knowledge about the zeta function, leads to the theorem that says about how many primes there are up to a large number.

If $f(x)$ goes to $s$, it is even enough that the numbers $n\,a_n$ [stay bounded][^littlewood].

::proofs fading

::drills back

:::recall guess
It is the limit of averages of the partial sums. Whether one takes the first $n$ with equal weights or all of them with the weights $(1 - x)x^n$, in the limit the ones have half of the weight, and the zeros the other half.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Inside its circle a power series converges absolutely, outside its terms are not bounded. On the circle it may have a value at all points, at some, or at none.
- Weights that are not negative, add up to $1$ and fade at every single place find every limit that is already there.
- If the partial sums are bounded and $0 \le x < 1$, the number $a_0 + a_1x + a_2x^2 + \cdots$ is an average of them, with the weights $(1 - x)x^n$.
- So if a sum has a value, the power series goes to it. This is Abel's theorem.
- Averages also give numbers to some sums without a value. To come back one needs a further reason. If the power series goes to $s$ and $n\,a_n$ goes to $0$, the sum has the value $s$.
:::

## Problems

:::write slow-lamp proof | Another rhythm for the lamp
Somebody pauses. The lamp is on for one step and off for two, again and again. As a sum: $1 - 1 + 0 + 1 - 1 + 0 + \cdots$

1. What do the averages of the partial sums say now? And the power series $1 - x + x^3 - x^4 + x^6 - \cdots$?
2. We have only put zeros into the sum of Grandi. May one put zeros into a sum that has a value? Why does it matter here?
3. Find a rhythm for which the averages go to $\frac57$.
4. Find a rhythm for which the averages have no limit.
+++ hint
For the last part let the lamp stay on, then off, then on, and so on, each time twice as long as the time before.
+++
1. The partial sums are $1, 0, 0, 1, 0, 0, \dots$, and their averages go to $\frac13$. The power series is $(1 - x)(1 + x^3 + x^6 + \cdots) = \frac{1 - x}{1 - x^3} = \frac1{1 + x + x^2}$. It goes to $\frac13$ too.
2. In a sum with a value one may (if there are only finitely many zeros between two terms). The partial sums are the same, some of them are only repeated, and perhaps there are some zeros at the beginning. So their limit does not change. But an average counts how *often* each partial sum comes. Here every $0$ comes twice and every $1$ once, so in the long run the zeros have two thirds of the weight. So the $\frac12$ belongs to the sum of Grandi together with its places, and not to the lamp.
3. On for five steps, off for two, again and again. The partial sums are $1, 1, 1, 1, 1, 0, 0$ and so on.
4. For example, let the lamp be on at the steps from $4^j$ to $2 \cdot 4^j - 1$ for $j = 0, 1, 2, \dots$, and off at the others. After the step $2 \cdot 4^j - 1$ it was on for $1 + 4 + \cdots + 4^j \ge 4^j$ of $2 \cdot 4^j - 1$ steps, so the average is more than $\frac12$. After the step $4^{j + 1} - 1$ it was on for as many steps, $\frac{4^{j + 1} - 1}3$, and the average is exactly $\frac13$. So there is no limit.
:::

:::write roots proof | A sum that grows like a root
We want to know how large $1 + \frac1{\sqrt2} + \frac1{\sqrt3} + \cdots + \frac1{\sqrt n}$ is for a large $n$.

1. Let $0 = b_0 < b_1 < b_2 < \cdots$ pass every bound. Show that for $n \ge 1$ the numbers $w_{n,k} = \frac{b_k - b_{k - 1}}{b_n}$ for $1 \le k \le n$, and $0$ for $k > n$, are fading weights.
2. Let $a_0 = 0$, and let $\frac{a_k - a_{k - 1}}{b_k - b_{k - 1}}$ go to $L$. What does the theorem on fading weights say about $\frac{a_n}{b_n}$ for $n \ge 1$?
3. Compare the sum above with $\sqrt n$.
+++ hint
$\sqrt k - \sqrt{k - 1} = \frac1{\sqrt k + \sqrt{k - 1}}$.
+++
1. They are not negative. In their sum everything cancels but $\frac{b_n - b_0}{b_n} = 1$. And if $k$ stays the same, the numerator does too, while $b_n$ passes every bound.
2. The weighted average of the quotients is $\sum_{k = 1}^n \frac{b_k - b_{k - 1}}{b_n} \cdot \frac{a_k - a_{k - 1}}{b_k - b_{k - 1}} = \sum_{k = 1}^n \frac{a_k - a_{k - 1}}{b_n} = \frac{a_n}{b_n}$. So $\frac{a_n}{b_n}$ goes to $L$. This is the [theorem of Stolz and Cesàro](/atom/ana.series.stolz). (There the sequences may begin with any numbers.)
3. Let $a_n = 1 + \frac1{\sqrt2} + \cdots + \frac1{\sqrt n}$ and $a_0 = 0$, and $b_n = \sqrt n$. Then $\frac{a_k - a_{k - 1}}{b_k - b_{k - 1}} = \frac{\sqrt k + \sqrt{k - 1}}{\sqrt k} = 1 + \sqrt{1 - \frac1k}$, and this goes to $2$. So the sum, divided by $\sqrt n$, goes to $2$. For $n = 10\,000$ this suggests about $200$, and a computer finds $198.5\dots$
:::
