---
id: dev.nt.places.approximation.who-pays
title: How many ways are there to say how large a fraction is?
status: draft
commission: the reading "what-p-adic-number" of the inquiry "hasse" in docs/proposals/levels, asked for in issue 1582
checks: dev.nt.places.approximation.who-pays/checks/
mathematics: dev.nt.places.approximation.who-pays/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: nt.digits.units, capability: apply}
  - {atom: nt.padic.ultrametric, capability: apply}
---

We are looking for a fraction and have two wishes. It is to be close to $1$, nearer than one thousandth. And it is to be divisible by $2$ many times. The fraction $\frac{1024}{1025}$ fulfils both. It misses $1$ by $\frac1{1025}$, and $2$ divides its numerator ten times. We always cancel first, so that numerator and denominator have no common factor.

Whoever [counts from the right](/read/dev.nt.digits.expansion.digits-to-the-left) calls a number small if it is divisible many times by a prime. In this sense, for the prime $2$, our fraction is close to $0$. So the two wishes were: *close to $1$ in the usual sense, and close to $0$ in the sense of $2$.*

Now a third wish: the fraction is also to be close to $1$ in the sense of $5$. That is, its distance from $1$ is to be a fraction whose numerator is divisible by $5$, best of all many times. With $\frac{1024}{1025}$ we have no luck. Its distance from $1$ is $\frac1{1025}$, and here $25$ divides the *denominator*. In the sense of $5$ that is far away.

:::write guess line
Is there a fraction that fulfils all three wishes? And what if somebody comes with a hundred wishes, for a hundred primes?
:::

## The size at a prime

Let $p$ be a prime. Every fraction $x \ne 0$ can be written as $p^v \frac ab$ with integers $a$ and $b$ that $p$ does not divide. The integer $v$ may be negative, and it is determined by $x$. We put
$$|x|_p = p^{-v}, \qquad |0|_p = 0 .$$
This is the *size of $x$ at $p$*. For integers it is the size that we know from the digits: in base $p$, each zero at the right end makes a number smaller by the factor $p$. New is only that a $p$ in the denominator, once the fraction is in lowest terms, makes it *large*. For example $\left|\frac{1024}{1025}\right|_2 = \frac1{1024}$ and $\left|\frac{1024}{1025}\right|_5 = 25$. The usual size is now written $|x|_\infty$.

:::note
*The sign $\infty$.* It is only a name for the usual size, next to the names $2, 3, 5, \dots$ of the others. Nothing here is infinite. The primes and the sign $\infty$ are called *places*.
:::

What do all these sizes have in common, so that we may call them by one name?

:::atom nt.padic.absolute-value | What a size has to satisfy
An *absolute value* on the field $\mathbb{Q}$ of the fractions gives each fraction $x$ a real number $|x| \ge 0$, such that $|x| = 0$ exactly for $x = 0$, and for all $x$ and $y$
$$|xy| = |x|\,|y| \quad\text{and}\quad |x + y| \le |x| + |y| .$$
The usual size is an absolute value, and so is $|x|_p$ for each prime $p$. For $|x|_p$ even the *strong inequality* $|x + y|_p \le \max(|x|_p, |y|_p)$ holds. Then the absolute value is called *nonarchimedean*.
:::

The strong inequality says that a sum is divisible by $p$ at least as often as the term that is divisible less often. In $4 + 2 = 6$ this is the $2$. As always, the distance of $x$ and $y$ is $|x - y|$. So for each prime we have a distance between fractions, and in addition the usual one.

::drills sizes

## Three wishes at once

We want a fraction that is close to $1$ in the usual sense and at $5$, and close to $0$ at $2$. Here is a trick. Take the number $c = \frac{16}5$. It is large in the usual sense, since $|c|_\infty = 3.2$. It is large at $5$, since $|c|_5 = 5$. And at $2$ it is small, $|c|_2 = \frac1{16}$. Now look, for $n \ge 1$, at
$$x = \frac{c^n}{1 + c^n} = \frac{16^n}{16^n + 5^n} .$$

:::pause
What becomes of $x$ in each of the three senses, if $n$ grows? *Hint:* look at $x$ where $c$ is small, and at $1 - x$ where $c$ is large.
+++
At $2$ the numerator is divisible by $2$ exactly $4n$ times, and the denominator is odd. So $|x|_2 = 2^{-4n}$, and $x$ is close to $0$.

We have $1 - x = \frac{5^n}{16^n + 5^n}$. At $5$ the numerator is divisible by $5$ exactly $n$ times, and the denominator not at all. So $|1 - x|_5 = 5^{-n}$. In the usual sense $1 - x$ is less than $\left(\frac5{16}\right)^n$. So $x$ is close to $1$ in both senses.

For $n = 6$ all three wishes are fulfilled, and $1 - x$ is less than $\frac1{1000}$.
:::

[Fractions with smaller numbers][^small] do it too. But the trick works always. It needs only a number $c > 0$ whose size is larger than $1$ where $x$ is to be close to $1$, and less than $1$ where $x$ is to be close to $0$.

If finitely many places are given, it is easy to find a number that is large at one of them and small at the others. For $\infty$ take twice the product of the given primes. For a prime $p$ take the product of the other given primes, divided by a high power of $p$.

[^small]: For example $\frac{32768}{32793}$. The numerator is $2^{15}$, and the denominator is greater by $25$. So the distance from $1$ is $\frac{25}{32793}$.

::drills levers

::live nt-places/lever

:::atom nt.places.approximation | Finitely many wishes
Let finitely many primes be given, and for each of them a fraction $x_p$. Let $x_\infty$ be one more fraction and $\varepsilon > 0$. Then there is one fraction $x$ with
$$|x - x_\infty|_\infty < \varepsilon \quad\text{and}\quad |x - x_p|_p < \varepsilon$$
for all the given primes $p$.
:::

The trick is the heart of the proof. You will write it down at the end of the page.

:::note
*A theorem that you know.* To be close to an integer $x_p$ at $p$ means to have the same remainder modulo a high power of $p$. So for integers this is the [Chinese remainder theorem](/read/dev.nt.division.linear-congruence.what-remainders-keep): remainders modulo powers of different primes can be prescribed. But an integer cannot, in general, be close to a prescribed number in the usual sense too. A fraction can.
:::

## Who pays?

So a hundred wishes are no problem. What if somebody has a wish for every prime? A modest one: a fraction other than $0$ whose size is less than $1$ everywhere, in the usual sense and at each prime.

Look at the sizes of $\frac{1024}{1025}$. The denominator is $5^2 \cdot 41$.

| at | $\infty$ | $2$ | $5$ | $41$ | all other primes |
|---|---|---|---|---|---|
| size | $\frac{1024}{1025}$ | $\frac1{1024}$ | $25$ | $41$ | $1$ |

:::pause
Multiply all these sizes. Then do the same with a fraction of your own that is not $0$. Take all primes in its numerator and denominator. Why does this happen?
+++
The product is $1$. A fraction $x \ne 0$ is, up to its sign, a product of powers $p^v$ of primes. The size of $x$ at $p$ is $p^{-v}$. So the product of the sizes at all primes is one divided by the usual size.
:::

:::atom nt.padic.product-formula | The balance of all sizes
Let $x \ne 0$ be a fraction. Then $|x|_p = 1$ for all primes $p$ but finitely many, and
$$|x|_\infty \cdot \prod_p |x|_p = 1 .$$
:::

So the modest wish cannot be fulfilled. If a fraction other than $0$ is small at some place, it is [large at another][^balance]. When we asked for two sizes, the primes $5$ and $41$ paid, and nobody had asked them.

[^balance]: ![balance]
  The sizes of $\frac{1024}{1025}$. The bars show their logarithms. What goes down at $2$ and at $\infty$ together comes up at $5$ and at $41$. At $\infty$ the bar is too short to be seen.

:::note
*A likeness.* The logarithms of all sizes of a fraction other than $0$ add up to $0$, as the climbs on [a round trip](/read/dev.comb.heights.loops.which-sign-is-wrong) do. But here is no landscape in which one walks, and we know of no theorem that makes the one a case of the other.
:::

::drills balance

::live nt-places/balance

This also contains something very old. Let $x \ne 0$ be an *integer*. At each prime its size is at most $1$. So its usual size is at least $1$. That there is no integer between $0$ and $1$ follows from the balance.

## Are there other sizes?

We have one size for each prime, and the usual one. Can one think of others? Some powers of an absolute value are absolute values again. You will test a few below. They call the same sequences convergent, so there is nothing new in them. Two absolute values are called *equivalent* if one of them is a power of the other, with a positive exponent. And there is a *trivial* one, which gives the size $1$ to every fraction except $0$.

:::atom nt.padic.ostrowski | There are no others
Every absolute value on $\mathbb{Q}$ that is not trivial is equivalent to the usual one, or to $|x|_p$ for exactly one prime $p$.
:::

This is a theorem of Ostrowski. The proof looks at the sizes of the integers. [Either all of them are at most $1$][^rays], or one of them is larger.

[^rays]: ![rays]
  Sizes of the numbers from $1$ to $16$, both axes with logarithms. Above, a power of the usual size: all points lie on one ray. Below, the size at $2$: no point lies above the axis.

Take an absolute value that is not trivial. From $|1|^2 = |1|$ and $|{-1}|^2 = |1|$ we get $|1| = |{-1}| = 1$. Suppose first that $|n| \le 1$ for all integers $n$. Then [one can show][^strong] that $|x + y| \le \max(|x|, |y|)$. If every prime had the size $1$, then so would every fraction except $0$, and the absolute value would be trivial. So some prime $p$ has a size less than $1$.

[^strong]: Expand $(x + y)^m$ by the binomial theorem. The coefficients are integers, so their sizes are at most $1$. There are $m + 1$ terms, and each is at most $\max(|x|, |y|)^m$. So $|x + y| \le \sqrt[m]{m + 1}\, \max(|x|, |y|)$, and for large $m$ the root tends to $1$.

:::pause
Could two different primes $p$ and $q$ both have a size less than $1$? *Hint:* there are integers $r$ and $s$ with $rp + sq = 1$.
+++
Then $|rp| \le |p| < 1$ and $|sq| \le |q| < 1$. So $1 = |rp + sq| \le \max(|rp|, |sq|) < 1$, which is impossible.

So $p$ is the only prime whose size is not $1$. Write $|p| = p^{-t}$ with $t > 0$. For $x = p^v \frac ab$ as above we get $|x| = |p|^v = |x|_p^t$, with the same $t$ for all $x$.
:::

Now suppose that some integer has a size larger than $1$. Why must the usual size be behind it?

:::pause
Let $a$ and $b$ be integers greater than $1$. Write the powers $b^k$ with digits in the base $a$. Can you bound $|b|$ by a power of $\max(1, |a|)$?
+++
Let $L = \frac{\log b}{\log a}$. The number $b^k$ has at most $1 + kL$ digits in the base $a$. Each digit is less than $a$, and so is its size, since $|1 + 1 + \dots + 1| \le 1 + 1 + \dots + 1$. So $|b|^k$ is at most the number of the digits, times $a$, times the highest power of $\max(1, |a|)$ that occurs:
$$|b|^k \le (1 + kL)\, a\, \max(1, |a|)^{kL} .$$
Take the $k$-th root and let $k$ grow. The first two factors disappear, and
$$|b| \le \max(1, |a|)^L .$$
If $|b| > 1$ for a single $b$, then $|a| > 1$ for every $a > 1$. So $|b|^{1 / \log b} \le |a|^{1 / \log a}$ for any two, and by symmetry both are equal. Call this number $e^s$. Then $|a| = a^s$ for all integers $a > 1$, and $|x| = |x|_\infty^s$ for all fractions.
:::

::drills candidates

In general $|x|_\infty^s$ is an absolute value for $0 < s \le 1$, and $|x|_p^s$ is one for every $s > 0$.

## A world for each size

The fraction $\frac{1024}{1025}$ from the beginning is one of the fractions $\frac{2^n}{1 + 2^n}$, for $n = 10$. Let $n$ grow. In the usual sense they converge to $1$. In the sense of $2$ they converge to $0$. So one cannot say what a sequence converges to, without saying in which sense.

The real numbers [fill the gaps](/read/dev.ana.line.supremum.the-missing-border) that the usual size sees between the fractions. The size at $p$ sees other gaps, and they are filled in the same way.

:::atom nt.padic.numbers | The p-adic numbers
Let $p$ be a prime. A sequence of fractions is a *Cauchy sequence* for the size at $p$ if for each $\varepsilon > 0$ all its terms from some term on have distances less than $\varepsilon$ from each other. The *$p$-adic numbers* are the classes of such sequences, where two sequences are in the same class if their difference tends to $0$. They are added and multiplied term by term, and form a field $\mathbb{Q}_p$. The size at $p$ extends to it, and in it every Cauchy sequence converges.
:::

Is this really a field, and is nothing missing in it any more? Let $(x_n)$ and $(y_n)$ be Cauchy sequences. From some term on all $x_n$ have distances less than $1$ from each other, so their sizes stay below some bound. The same holds for the $y_n$. From
$$\begin{aligned} & x_n y_n - x_m y_m \\ &\ = x_n (y_n - y_m) + (x_n - x_m)\, y_m \end{aligned}$$
we see that the products form a Cauchy sequence again. The sums do so too. In the same way, if one replaces a sequence by another one in its class, the products and sums change only by something that tends to $0$. So the class of the result depends only on the two classes, and the laws of calculation hold because they hold for each term.

The sizes $|x_n|_p$ converge, since $\bigl||x_n|_p - |x_m|_p\bigr| \le |x_n - x_m|_p$. If $(y_n)$ is in the same class, then $\bigl||x_n|_p - |y_n|_p\bigr| \le |x_n - y_n|_p$ tends to $0$, so it has the same limit. This limit is the size of the class. It is $0$ only for the class of $0$. The rule for products and the strong inequality hold for each term, and so for the limits.

:::pause
Let $(x_n)$ be a Cauchy sequence that does not tend to $0$. Why does its class have an inverse? *Hint:* the sizes $|x_n|_p$ do not change any more from some term on.
+++
Let $c > 0$ be the limit of the sizes. From some term on we have $|x_n|_p > \frac c2$ and $|x_n - x_m|_p < \frac c2$. By the strong inequality $|x_m|_p \le \max(|x_n|_p, |x_m - x_n|_p) = |x_n|_p$. We may exchange $n$ and $m$, so all these sizes are equal, and they are $c$.

Put $y_n = \frac1{x_n}$ for these $n$, and $y_n = 0$ for the finitely many earlier ones. Then from this term on
$$|y_n - y_m|_p = \frac{|x_m - x_n|_p}{|x_n|_p\,|x_m|_p} = \frac{|x_n - x_m|_p}{c^2} .$$
So $(y_n)$ is a Cauchy sequence, and $x_n y_n = 1$ from this term on. Its class is the inverse.
:::

A fraction $r$ is the class of the sequence $r, r, r, \dots$, and keeps its size. If $x$ is the class of $(x_n)$, then $x - x_n$ is the class of the sequence $x_1 - x_n,\ x_2 - x_n, \dots$. If $n$ is large, all its terms from the $n$-th on have a size below a given $\varepsilon$. So $|x - x_n|_p \le \varepsilon$, and $|x - x_n|_p$ tends to $0$: *every $p$-adic number is a limit of fractions.*

:::pause
Let $z_1, z_2, \dots$ be a Cauchy sequence of $p$-adic numbers. Why does it converge? *Hint:* replace each $z_k$ by a fraction.
+++
For each $k$ choose a fraction $r_k$ with $|z_k - r_k|_p < \frac1k$. By the strong inequality
$$|r_k - r_l|_p \le \max\left(\tfrac1k,\ |z_k - z_l|_p,\ \tfrac1l\right) .$$
So $(r_k)$ is a Cauchy sequence of fractions. Let $z$ be its class. Then $|z - r_k|_p$ tends to $0$, and so does $|z - z_k|_p \le \max(|z - r_k|_p, |r_k - z_k|_p)$. So the sequence converges to $z$.
:::

With the usual size the same construction gives the real numbers. For the $p$-adic numbers there is a way to write them, and it is nearly the one that you know.

:::atom nt.padic.expansion | Digits on both sides
Every $p$-adic number $x \ne 0$ can be written in exactly one way as
$$x = a_m p^m + a_{m+1} p^{m+1} + a_{m+2} p^{m+2} + \cdots$$
with digits $a_n$ from $0$ to $p - 1$, an integer $m$ and $a_m \ne 0$. Then $|x|_p = p^{-m}$. The digits repeat periodically from some term on if and only if $x$ is a fraction.
:::

So a $p$-adic number has digits without an end to the left, and at most finitely many to the right of the point. Those with none to the right are [the $p$-adic integers](/read/dev.nt.digits.expansion.digits-to-the-left), the numbers with $|x|_p \le 1$.

:::pause
In base $5$ let $x = \dots 1313132$. Why is it a fraction, and which one?
+++
The digits $1$ and $3$ alternate from the second digit on. So $x = 2 + 5y$ with $y = \dots 131313$. The two last digits of $y$ are worth $1 \cdot 5 + 3 = 8$, and so $y = 8 \cdot (1 + 25 + 25^2 + \cdots)$. In the sense of $5$ the sum $s$ in the brackets converges, and it satisfies $s = 1 + 25 s$, so $s = -\frac1{24}$. This gives $y = -\frac13$ and $x = 2 - \frac53 = \frac13$.
:::

In the same way every number with repeating digits is a fraction. For the converse one divides by hand, from the right. Multiply $x$ by a power of $p$ first, so that $p$ does not divide the denominator. This only moves the digits. If $x$ now has the denominator $b$, all remainders of the division have this denominator, and [their numerators stay bounded](/atom/nt.padic.expansion.proof). So sooner or later a remainder comes back, and from there on everything repeats.

::drills repeating

## Places

To each place $v$ belongs a field $\mathbb{Q}_v$ that contains the fractions, with $\mathbb{Q}_\infty = \mathbb{R}$. By the theorem of Ostrowski no absolute value on the fractions gives another one, except the trivial one. The fractions live in all these worlds at the same time.

This gives a way to ask about equations. Suppose that a polynomial equation with fractions as coefficients has a solution in fractions. Then it has a solution in each $\mathbb{Q}_v$, namely the same one. So if we find a single place where there is no solution, there is none in fractions. And if there is a solution at *every* place? Each number in $\mathbb{Q}_v$ is a limit of fractions. So by our theorem we can find, for each unknown, one fraction that is close to its values at finitely many places. But close is not equal, and there are infinitely many places. Whether solutions everywhere make a solution in fractions is a serious question.

:::recall guess
Did you think that a hundred wishes could be fulfilled? Who had to pay?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "Close" alone says too little. One has to add at which place. The same fractions can converge to $1$ at one place and to $0$ at another.
- To be close to $1$ at some places and to $0$ at others, take a positive number that is large at the first and small at the others, and form $\frac{c^n}{1 + c^n}$.
- At finitely many places a fraction can be as close as one likes to whatever is prescribed there. But over all places together the sizes of a fraction other than $0$ balance.
- To find all structures of a kind, look at what they do to the simplest elements. Here these were the integers.
:::

:::write whole-proof proof | One fraction for finitely many wishes
Let $S$ be a finite set of places, let a fraction $x_v$ be given for each $v$ in $S$, and let $\varepsilon > 0$. Show that there is a fraction $x$ with $|x - x_v|_v < \varepsilon$ for all $v$ in $S$. You may use this: for each $v$ in $S$ there is a fraction $c_v > 0$ with $|c_v|_v > 1$ and $|c_v|_w < 1$ for all other $w$ in $S$.
+++ hint
Look at $e_v = \frac{c_v^n}{1 + c_v^n}$ for large $n$. To what is it close at $v$, and at the other places of $S$?
+++ hint
Try $x = \sum_v x_v e_v$. At a place $w$ only one of the terms should matter.
+++
Let $e_v = \frac{c_v^n}{1 + c_v^n}$. The denominator is positive, so it is not $0$. At $v$ we have $1 - e_v = \frac1{1 + c_v^n}$ and $|1 + c_v^n|_v \ge |c_v|_v^n - 1$, which grows without bound. So $|1 - e_v|_v$ tends to $0$ for $n \to \infty$. At another place $w$ in $S$ we have $|1 + c_v^n|_w \ge 1 - |c_v|_w^n$, so $|e_v|_w \le \frac{|c_v|_w^n}{1 - |c_v|_w^n}$ tends to $0$ too.

Let $x = \sum_{v \in S} x_v e_v$. For each $w$ in $S$
$$\begin{aligned} |x - x_w|_w \le {}& |x_w|_w\, |e_w - 1|_w \\ & + \sum_{v \ne w} |x_v|_w\, |e_v|_w . \end{aligned}$$
On the right there are finitely many terms, and each tends to $0$ for $n \to \infty$. There are also only finitely many $w$. So for some large $n$ the right side is less than $\varepsilon$ for all $w$ in $S$.
:::

## Problems

:::write harmonic proof | A sum that is never whole
Show that $1 + \frac12 + \frac13 + \cdots + \frac1n$ is not an integer for any $n \ge 2$.
+++ hint
Which of the terms are largest at the place $2$? How many of them are there?
+++
Let $2^k$ be the largest power of $2$ with $2^k \le n$. Then $k \ge 1$. The term $\frac1{2^k}$ has the size $2^k$ at $2$. Any other term $\frac1m$ with $m \le n$ has a smaller size there. For if $2^k$ divides $m$ and $m \ne 2^k$, then $m \ge 2 \cdot 2^k > n$.

So the sum of all other terms has a size less than $2^k$, by the strong inequality. If $|x|_2 > |y|_2$, then $|x + y|_2 = |x|_2$. For $|x + y|_2$ is at most $|x|_2$, and from $x = (x + y) - y$ we get $|x|_2 \le \max(|x + y|_2, |y|_2)$. So the whole sum has the size $2^k \ge 2$ at $2$. An integer has at most the size $1$.
:::

:::write all-wishes proof | Infinitely many wishes, one after the other
Show that there is a sequence of fractions $x_1, x_2, \dots$ that converges to $1$ in the usual sense and to $0$ at *every* prime. From some term on these fractions are not $0$, and so for each of them the product of all its sizes is $1$. How does this fit together?
+++ hint
For $x_n$ make wishes only for the first $n$ primes.
+++ hint
Let $S$ be any finite set of primes. What can you say about the sizes of $x_n$ outside $S$, if $n$ is large?
+++
By the theorem there is a fraction $x_n$ with $|x_n - 1|_\infty < \frac1n$ and $|x_n|_p < \frac1n$ for the first $n$ primes $p$. The sequence converges to $1$ in the usual sense. Each prime $p$ is among the first $n$ primes for all large $n$. So $|x_n|_p < \frac1n$ for all large $n$, and the sequence converges to $0$ at $p$.

Now let $S$ be a finite set of primes. For large $n$ all sizes of $x_n$ at the primes in $S$ are less than $\frac12$, and the usual size is less than $\frac32$. If $S$ is not empty, their product is less than $1$. Since the product of all sizes is $1$, there must be a prime outside $S$ at which $x_n$ has a size larger than $1$. If $S$ is empty, take $\{2\}$ instead: a prime outside $\{2\}$ will do. This holds for every $S$, as large as one likes. So there is always somebody who pays, but no prime has to pay for ever. The debt moves on to larger and larger primes.

One can even write down such fractions without the theorem. Let $x_n = \frac{n!}{n! + 1}$. Here the primes that pay divide $n! + 1$, and so they are larger than $n$.
:::
