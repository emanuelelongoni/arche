---
id: dev.ana.tauberian.methods.doubling-for-ever
title: How far can a divergent series be summed?
status: draft
commission: the reading "how-far-can-divergent-series" of the inquiry "series" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.tauberian.methods.doubling-for-ever/checks/
mathematics: dev.ana.tauberian.methods.doubling-for-ever/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

What is $1 + 2 + 4 + 8 + 16 + \cdots$?

Call it $s$. Twice as much is $2 + 4 + 8 + 16 + \cdots$, and this is the same sum without its first term. So $2s = s - 1$, and

$$1 + 2 + 4 + 8 + 16 + \cdots = -1 .$$

This is nonsense, of course. We add nothing but positive numbers, and they grow. And yet, ask a computer. Let it keep a whole number in eight binary digits. If all eight are $1$, one has $1 + 2 + 4 + \cdots + 128$. And if whole numbers with a sign are stored, the usual machine reads these eight ones as [the number][^complement] $-1$.

[^complement]: Add $1$ to $11111111$. Every digit becomes $0$, and the $1$ that is carried over falls out on the left. What gives $0$ if one adds $1$ to it deserves the name $-1$.

:::write guess line
Which step in the calculation of $s$ would you forbid? Name one, in one line.
:::

::live ana-tauberian/eight-digits

## What did we use?

The calculation is short. It uses three things:

1. The sum *has a value*, a number $s$.
2. If one multiplies all terms by a number, the value is multiplied by it. And if one adds two sums term by term, the values are added.
3. One may take away the first term, or put a new one in front: the value of $a_0 + a_1 + a_2 + \cdots$ is $a_0$ plus the value of $a_1 + a_2 + a_3 + \cdots$

If "value" means the limit of the partial sums, then $2$ and $3$ are true, and $1$ is false. But we could also turn this round. Suppose that somebody invents another *method* that gives some series a number. It need not be a limit of partial sums. We only ask that it follows the rules $2$ and $3$. (If it gives a number to some series, then also to those that one makes from them by these rules.) Then the calculation tells us, without knowing the method, *which* number $1 + 2 + 4 + \cdots$ must get, if it gets one.

:::pause
Which number must such a method give to $1 - 1 + 1 - 1 + \cdots$, if it gives any? And to $1 - 2 + 3 - 4 + \cdots$?
+++
Let $g$ be the first. Without the first term it is $-1 + 1 - 1 + \cdots$, which is $-g$. So $g = 1 - g$, and $g = \frac12$.

Let $h$ be the second. Without the first term it is $-2 + 3 - 4 + \cdots$ Add this to the whole sum, term by term: $1 - 2, -2 + 3, 3 - 4, \dots$ This is $-1 + 1 - 1 + \cdots$, which is $-g$. So $h + (h - 1) = -\frac12$, and $h = \frac14$.
:::

[We know these two numbers][^lamp]. Averages gave the first one and power series gave both. Now we see that they had no choice.

[^lamp]: [What does a power series do at its border?](/read/dev.ana.series.abel.fading-weights) There $\frac12$ was the share of the steps at which a lamp is on, if the switch is pressed once at every step.

And some series get no number from any method that follows the rules.

:::pause
Try it with $1 + 1 + 1 + \cdots$ What does the third rule say?
+++
Without the first term it is the same series. So $s = 1 + s$, and there is no such number.
:::

[Then no such method helps $1 + 2 + 3 + 4 + \cdots$ either][^twelfth]. Put a $0$ in front of it and subtract, term by term: $1 - 0, 2 - 1, 3 - 2, \dots$ What remains is $1 + 1 + 1 + \cdots$

[^twelfth]: Perhaps you have read that this sum is $-\frac1{12}$. There is a good reason to connect this number with it, but it comes in another way, from a function that is continued to a place where its series has no value. That way must break one of our two rules.

::drills rules

:::write forced proof | What the rules decide
Let a method follow the two rules, and let it give a number to the series in question. Which number must it be?

1. $1 + z + z^2 + z^3 + \cdots$ for a number $z \ne 1$.
2. $1 + 0 - 1 + 1 + 0 - 1 + \cdots$, where the three terms $1, 0, -1$ come again and again. Is it the same as for $1 - 1 + 1 - 1 + \cdots$?
3. $1 + 1 + 2 + 3 + 5 + 8 + \cdots$, where every term from the third on is the sum of the two before it.
+++ hint
In the second part take away one term, then two. Add the three series that you have.
+++
1. Without the first term it is $z$ times the whole series. So $s = 1 + zs$, and $s = \frac1{1 - z}$.
2. Let $a$ be the number. Without one term it is $b = a - 1$, without two $c = b - 0$. Term by term the three add up to $1 + 0 - 1$, then $0 - 1 + 1$, then $-1 + 1 + 0$, so always to $0$. Hence $a + b + c = 0$, that is $a + 2(a - 1) = 0$, and $a = \frac23$. It is not $\frac12$. Zeros that are put in again and again, without end, can change the number.
3. Let $s$ be the number. Without the first two terms we have $s - 2$. These terms are the sums of two neighbours: the series without its first term, which is $s - 1$, plus the series itself. So $s - 2 = (s - 1) + s$, and $s = -1$.
:::

## Weights that keep every limit

The rules say which number is possible. But they do not give us a method. And one rule is still missing: a method should not do harm. *A series that has a value already should keep it.*

We know methods of this kind. Take the partial sums $s_0, s_1, s_2, \dots$, and do not ask for their limit, but for the limit of their averages, with weights that fade. For [fading weights][^fading] everything is in order: if the $s_k$ have a limit, the averages find it.

[^fading]: They are not negative, they add up to $1$, and the weight of each single place goes to $0$. [Three proofs in one](/read/dev.ana.series.abel.fading-weights) rested on this.

Do the weights have to be positive? Suppose that a table of numbers $w_{n,k}$ is given, and that we make from a sequence $x_0, x_1, x_2, \dots$ the new sequence $y_n = \sum_k w_{n,k}x_k$.

:::atom ana.tauberian.toeplitz | Which tables keep every limit
A table of numbers $w_{n,k}$ turns every convergent sequence into a convergent sequence with the same limit if and only if

- for every $k$ the $w_{n,k}$ go to $0$ if $n$ grows,
- the sums $\sum_k w_{n,k}$ go to $1$,
- there is a number $M$ with $\sum_k |w_{n,k}| \le M$ for every $n$.
:::

:::aloud
$\sum_k |w_{n,k}| \le M$ | the sum over all k of the size of w n k is at most M
:::

That these three are enough we can see as before. The early places lose their weight. The late $x_k$ are closer than $\varepsilon$ to the limit $x$, and all their weights together, *with their sizes*, make at most $M\varepsilon$ of this error. And $x$ itself is counted $\sum_k w_{n,k}$ times, which goes to once.

The first two conditions are needed. Try $0, \dots, 0, 1, 0, 0, \dots$ and $1, 1, 1, \dots$ And that *every* table without such an $M$ spoils some limit we only quote. Here is one such table.

:::pause
Let $y_n = n\,x_n - (n - 1)\,x_{n + 1}$. Every place fades, and the weights add up to $1$. Find a sequence with the limit $0$ which this table spoils.
+++
Take $x_n = \frac{(-1)^n}{\sqrt n}$ for $n \ge 1$. The two parts of $y_n$ have the same sign, so the size of $y_n$ is at least $n \cdot \frac1{\sqrt n} = \sqrt n$. The two weights $n$ and $-(n - 1)$ add up to $1$, but their sizes to $2n - 1$.
:::

::drills tables

## Averages and powers

So we have two methods. *Averages:* the limit of $\frac{s_0 + s_1 + \cdots + s_{n - 1}}n$. *Powers:* the limit of $a_0 + a_1x + a_2x^2 + \cdots$ for $x \to 1$ from below, if these series converge for $0 \le x < 1$. Both follow the two rules. For the third line of our list: if a series gets a number, then without its first term $a_0$ the averages, or the power series, become smaller by something that goes to $a_0$. And both keep old values. Which one reaches farther?

The series $1 - 2 + 3 - 4 + \cdots$ speaks for the powers. Every second average is $0$, and the others go to $\frac12$. But its power series $\frac1{(1 + x)^2}$ goes to $\frac14$.

:::atom ana.tauberian.false-converse | Do averages reach as far?
Every series of real numbers to which the powers give a number gets one from the averages, too.
:::

This claim is false, as we have just seen. And the other way round? Could averages find something that the powers miss?

:::pause
A power series is an average of the partial sums, with $f(x) = (1 - x)(s_0 + s_1x + s_2x^2 + \cdots)$. Do the same step once more: let $\sigma_n$ be the average of $s_0, \dots, s_n$, and write $f(x)$ with the $\sigma_n$. What follows if they have a limit?
+++
The sums $s_0 + s_1 + \cdots + s_n = (n + 1)\sigma_n$ are the partial sums of the $s_n$. So the same calculation gives $s_0 + s_1x + s_2x^2 + \cdots = (1 - x)\left(\sigma_0 + 2\sigma_1x + 3\sigma_2x^2 + \cdots\right)$, and

$$f(x) = (1 - x)^2\left(\sigma_0 + 2\sigma_1x + 3\sigma_2x^2 + \cdots\right) .$$

Now $\sigma_n$ has the weight $(1 - x)^2(n + 1)x^n$. These weights are not negative, they add up to $1$, because $1 + 2x + 3x^2 + \cdots = \frac1{(1 - x)^2}$, and each goes to $0$ if $x$ goes to $1$. They fade. So if the $\sigma_n$ have a limit, $f(x)$ finds it.

Do all these series have a value? If the $\sigma_n$ have a limit, they are bounded, and then the last series converges for $0 \le x < 1$. As $s_n = (n + 1)\sigma_n - n\,\sigma_{n - 1}$ and $a_n = s_n - s_{n - 1}$, the other two converge as well.
:::

:::atom ana.tauberian.cesaro | Powers find what averages find
If the averages of the partial sums go to $s$, then $a_0 + a_1x + a_2x^2 + \cdots$ converges for $0 \le x < 1$ and goes to $s$ for $x \to 1$ from below.
:::

So [the methods lie inside each other][^reach]. Every step forgives more, and none changes what was decided before.

[^reach]: ![reach]
  Inside: the series that have a value. Around them those that averages reach, and around these those that powers reach. For each ring one series that is not reached before.

## To the other side

The series $1 - 2 + 4 - 8 + \cdots$ lies outside of all this. Its power series has no value for $x \ge \frac12$, so $x$ cannot go to $1$. The rules want $\frac1{1 - (-2)} = \frac13$. Is there a method that finds it?

Its partial sums are $1, -1, 3, -5, 11, -21, \dots$ They swing to both sides, wider and wider. An average that is very smooth could perhaps make them cancel. The weights $(1 - x)x^n$ always prefer the beginning. Let us take a hump that walks away. For a number $t > 0$ let [the weight of][^hump] $s_n$ be

$$e^{-t}\,\frac{t^n}{n!} .$$

[^hump]: ![hump]
  The weights $e^{-t}\frac{t^n}{n!}$ for $t = 4$, $12$ and $24$, for the places $n = 0, 1, 2, \dots$ from left to right. Only the whole $n$ have a weight. The lines join them.

:::aloud
$e^{-t}\,\frac{t^n}{n!}$ | e to the minus t, times t to the n over n factorial
:::

They are positive. They add up to $1$, because [$1 + t + \frac{t^2}2 + \frac{t^3}6 + \cdots = e^t$](/read/dev.ana.series.e.the-generous-bank). And each goes to $0$ if $t$ grows. So these are fading weights, too, and they do no harm.

:::pause
By the geometric sum the partial sums are $s_n = \frac{1 + 2 \cdot (-2)^n}3$. Check this for $n = 0, 1, 2$. Then calculate their average with these weights.
+++
$\frac{1 + 2}3 = 1$, $\frac{1 - 4}3 = -1$, $\frac{1 + 8}3 = 3$. The average is

$$e^{-t}\sum_n \frac{1 + 2(-2)^n}3 \cdot \frac{t^n}{n!} = \frac{e^{-t}}3\left(e^t + 2e^{-2t}\right) = \frac13 + \frac23e^{-3t} .$$

If $t$ grows, this goes to $\frac13$. And very fast.
:::

This is in essence [the method of Borel][^borel]. The same calculation for $1 + z + z^2 + \cdots$ gives $\frac{1 - z\,e^{(z - 1)t}}{1 - z}$. For real $z$ this goes to $\frac1{1 - z}$ if and only if $z < 1$. So $1 - 10 + 100 - \cdots$ is reached, and all the others with a negative $z$.

But this method is not the next ring around the other two. It misses some series that averages reach. And sometimes it gives a number to a series, but none to the same series without its first term.

[^borel]: Mostly it is written [with an integral](/atom/ana.tauberian.borel). For complex $z$ the condition is that the real part of $z$ is less than $1$. So a circle becomes half a plane. For the series $1 + z + z^2 + \cdots$ the two forms agree, but not for every series.

And $1 + 2 + 4 + 8 + \cdots$?

:::pause
Can *any* method with fading weights give $-1$ to it?
+++
No. All the partial sums $1, 3, 7, 15, \dots$ are at least $1$. An average with weights that are not negative and add up to $1$ is then at least $1$ as well. In fact, the weights fade, and so these averages, where they are finite at all, pass every bound.
:::

With a negative weight there is a way. The table $y_n = 2s_n - s_{n + 1}$ keeps every limit, and here it gives $2 - 3$, $6 - 7$, $14 - 15$, always $-1$. But it is made to measure for this one series.

::live ana-tauberian/made-to-measure

There is a deeper thought. One can leave the partial sums as they are, and change the meaning of *near*. If [two whole numbers are close when their difference can be halved very often][^two] and stays a whole number, then $1, 3, 7, 15, \dots$ simply converge to $-1$. For $-1 - (2^n - 1) = -2^n$. In this world $1 + 2 + 4 + \cdots$ is not divergent at all, and the computer with its eight digits has a first glance into it.

[^two]: [What can be said with distances alone?](/read/dev.ana.near.limits.distances-alone) began with exactly this sum.

::drills reach

::live ana-tauberian/three-methods

## Back again

Each method forgives something. So a number that it gives does not tell us that the series has a value. When does it have one? We know [one way back][^tauber]: if $n\,a_n$ goes to $0$. We only quote another one, which looks quite different.

[^tauber]: Tauber's theorem, [at the end of the page on the border](/read/dev.ana.series.abel.fading-weights).

:::atom ana.tauberian.gaps | Far apart
Let $q > 1$, and let the terms that are not $0$ stand only at places $n_1 < n_2 < n_3 < \cdots$ with $n_{j + 1} \ge q\,n_j$. If the averages of the partial sums have a limit, the series has this value.
:::

If the terms stand so far apart, each partial sum stays the same for a long time, so long that no average can overlook it. That is why [a lamp whose times on and off grow like the powers of $4$](/read/dev.ana.series.abel.fading-weights) had averages without a limit.

:::recall guess
The first step. The series has no value in the usual sense. But whoever gives it one, and keeps to the other rules, must write $-1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sum without a value can be *given* a number by a method. The rules of calculation often leave only one possible number, and sometimes none.
- A good method keeps every value that is already there. A table of weights does so if its places fade, the sums of its rows go to $1$, and the sizes in all rows have one common bound.
- Powers reach farther than averages, and find the same number wherever averages find one.
- With weights that walk away one reaches $1 - 2 + 4 - 8 + \cdots$ But no average whose weights are not negative gives $-1$ to $1 + 2 + 4 + 8 + \cdots$ With another distance this series simply converges to $-1$.
- To come back from a method to the value itself, one must know more about the terms.
:::

## Problems

:::write endless-nines proof | Endless to the left
Write numbers with endlessly many digits to the left, and add and multiply them as at school, from the right to the left.

1. Calculate $\dots9999 + 1$. Which name does $\dots9999$ deserve?
2. Calculate $\dots1111 \cdot 9 + 1$. Which name does $\dots1111$ deserve?
3. As sums these are $9 + 90 + 900 + \cdots$ and $1 + 10 + 100 + \cdots$ Which numbers do the rules of the first section give?
4. Say what "near" could mean, so that $1, 11, 111, 1111, \dots$ converge.
+++ hint
In the last part look at $-\frac19 - 111$ and at $-\frac19 - 1111$.
+++
1. Every digit becomes $0$, and one always carries a $1$. The result is $\dots0000$. So $\dots9999$ should be called $-1$.
2. $\dots1111 \cdot 9 = \dots9999$, and with $1$ added this is $0$. So $\dots1111$ should be called $-\frac19$.
3. $s = 1 + 10s$ gives $s = -\frac19$, and $9$ times as much is $-1$. They are the same names.
4. $-\frac19 - 111 = -\frac{1000}9$, and $-\frac19 - 1111 = -\frac{10\,000}9$. The differences are $\frac19$ times higher and higher powers of $10$. So two numbers could be called near if their difference contains a high power of $10$ as a factor. A high power of $2$ alone would do as well, or of $5$. (Here fractions like $\frac19$, whose denominator has no factor $2$ or $5$, are allowed.)
:::

:::write too-large proof | What averages can never reach
Let the averages $\sigma_n = \frac{s_0 + s_1 + \cdots + s_n}{n + 1}$ of the partial sums go to a number $s$.

1. Show that $\frac{s_n}{n + 1}$ goes to $0$.
2. Show that $\frac{a_n}{n + 1}$ goes to $0$.
3. What follows for $1 - 2 + 3 - 4 + \cdots$? And is the condition of the second part enough?
+++ hint
For $n \ge 1$ we have $s_n = (n + 1)\sigma_n - n\,\sigma_{n - 1}$.
+++
1. For $n \ge 1$ we have $\frac{s_n}{n + 1} = \sigma_n - \frac n{n + 1}\sigma_{n - 1}$, and both parts go to $s$.
2. For $n \ge 1$ we have $\frac{a_n}{n + 1} = \frac{s_n}{n + 1} - \frac n{n + 1} \cdot \frac{s_{n - 1}}n$, and both parts go to $0$.
3. There $a_n = (-1)^n(n + 1)$, so $\frac{a_n}{n + 1}$ is $1$ or $-1$ and does not go to $0$. The averages can have no limit. The condition is not enough: for $1 + 1 + 1 + \cdots$ it holds, and the averages pass every bound.
:::
