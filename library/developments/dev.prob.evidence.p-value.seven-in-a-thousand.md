---
id: dev.prob.evidence.p-value.seven-in-a-thousand
title: When does evidence count against a hypothesis?
status: draft
commission: the reading "when-evidence-count-against-hypothesis" of the inquiry "statistics" in docs/proposals/levels (issue 1645)
checks: dev.prob.evidence.p-value.seven-in-a-thousand/checks/
mathematics: dev.prob.evidence.p-value.seven-in-a-thousand/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

A box is said to hold tickets with the numbers from $1$ to $100$, one of each. You draw four at random, without putting any back. The largest of them is $30$. If the box is as they say, a largest number of $30$ or less [comes up][^seven] in about seven of a thousand draws.

[^seven]: All four tickets must be among the first $30$. The chance is $\binom{30}{4} : \binom{100}{4} = \frac{27405}{3921225} \approx 0.007$.

So the box is as they say with the chance $0.007$. Or is it?

:::write guess line | What does the number say?
Do you agree with the last sentence? If not, what is $0.007$ the chance of?
:::

## A chance read backwards

The number $0.007$ is the chance that the largest of the four tickets is at most $30$, *if the statement about the box is true*. The sentence turns it round, and speaks of the chance of the statement, given the draw. These are two different things. Most people who are over a hundred years old are women, but few women are over a hundred years old.

How different can they be? Suppose that somebody tests a thousand hypotheses, and that $990$ of them are true. The method rejects a true hypothesis with the chance $0.05$ and a false one with the chance $0.8$.

:::pause
How many hypotheses will be rejected on average? And if one of the thousand is picked at random, and it is rejected, how likely is it to be true?
+++
| | rejected | not rejected | together |
|---|---|---|---|
| true | $49.5$ | $940.5$ | $990$ |
| false | $8$ | $2$ | $10$ |

On average $57.5$ are rejected, and $49.5$ of them are true. If one picks one of the thousand at random and it is rejected, then it is true with the chance $\frac{49.5}{57.5} \approx 0.86$, and not with the chance $0.05$.
:::

To turn the chance round, one must know how many hypotheses were true from the start, and how often a false one is rejected. The number $0.05$ contains neither.

## Rare is not enough

Here is a second trap. The draw $1, 2, 3, 30$ has the chance $\frac{1}{3921225}$ if the box holds $100$ tickets. That is much rarer than seven in a thousand. Does this alone speak against the box?

:::pause no
Is there any draw of four tickets that would *not* be so rare?
+++
No. All sets of four tickets have the same chance $\frac{1}{3921225}$, and one of them must come. That something very rare has happened is no evidence by itself. Here it happens at every draw.
:::

So for a single draw one asks how likely it is *if something else is true*. If the box holds only $40$ tickets, then the chance of the draw $1, 2, 3, 30$ is $\frac{1}{91390}$. This is about $43$ times as large. A draw counts against a hypothesis if a rival explains it much better. (There is also a way with one law only: one fixes beforehand which results count as extreme. It comes below.)

Let us make this precise. There are two laws, $p_0$ for the hypothesis and $p_1$ for its rival. A *test* names the results for which we reject the hypothesis. It can fail in two ways, and so it has two numbers. Its *size* is the chance to reject if $p_0$ is true. Its *power* is the chance to reject if $p_1$ is true. We want a small size and a large power.

## Shopping with a small purse

A device gives one of five readings. For a healthy person and for a sick one they have these chances, in per cent:

| reading | $a$ | $b$ | $c$ | $d$ | $e$ |
|---|---|---|---|---|---|
| healthy, $p_0$ | $1$ | $4$ | $5$ | $20$ | $70$ |
| sick, $p_1$ | $10$ | $20$ | $20$ | $30$ | $20$ |

A healthy person may be frightened with a chance of at most $5$ per cent. For which readings do we say "sick"?

Think of it [as shopping][^purse]. Each reading has a price, namely its chance under $p_0$, and a worth, its chance under $p_1$. The purse holds $5$. What do you buy? You buy first what gives the most worth *for its price*. The quotients are $10$, $5$, $4$, $1.5$ and $\frac27$. So take $a$ and $b$. They cost $5$ and have the worth $30$. The reading $c$ alone also costs $5$, and is worth only $20$.

[^purse]: ![purse]
  Each step to the right is a price, each step up a worth. The steepest pieces come first. No other order lies higher at any place. To stop inside a piece, one lets a coin decide whether to say "sick" there.

:::pause
Prove that this is the best way: let $A$ be a set of readings, and $k \ge 0$ a number such that $p_1 \ge k\,p_0$ on $A$ and $p_1 \le k\,p_0$ outside. Let $B$ be another set that costs at most as much. Then $B$ is worth at most as much.
+++
What is in both sets may be left out. A reading that is only in $A$ has $p_1 - k\,p_0 \ge 0$, and one that is only in $B$ has $p_1 - k\,p_0 \le 0$. So the sum of $p_1 - k\,p_0$ over $A$ is at least as large as the sum over $B$. That is
$$\begin{aligned}
&\text{worth}(A) - \text{worth}(B) \\
&\quad\ge k\left(\text{price}(A) - \text{price}(B)\right) \ge 0 .
\end{aligned}$$
:::

:::atom prob.statistics.neyman-pearson | The best test between two laws
Let $p_0$ and $p_1$ be the chances of two laws, or their densities with respect to the same measure. Let a (measurable) test reject $p_0$ where $p_1 > k\,p_0$, and not reject it where $p_1 < k\,p_0$, with a number $k \ge 0$. Then no test of the same or a smaller size has more power.
:::

The points with $p_1 = k\,p_0$ may be treated in any way. One can even let a coin decide there. This makes the size exactly the one that is allowed, if $k$ is chosen well: the points with $p_1 > k\,p_0$ must not cost too much, and together with the points on the border they must cost enough.

::live prob-evidence/own-test

Now go back to the box, and test $100$ tickets against $40$. If the largest ticket is above $40$, the rival is impossible. Otherwise the quotient is always the same, about $43$. So reject if [the largest ticket is at most $40$][^forty].

[^forty]: The size is $\binom{40}{4} : \binom{100}{4} \approx 0.023$, and the power is $1$. It is rare that a test is so good. An edge that moves is easy to see.

::drills best

## With only one law

Often there is no single rival. One has a hypothesis $P$ and a number $T$ that tends to be large if something is wrong. Then one asks: how likely would a result at least as extreme as this one be, if $P$ were true? This chance is called the *p-value*. If $x$ is the observed result, it is

$$p(x) = P\left(T(X) \ge T(x)\right) .$$

In the opening "extreme" meant a small largest ticket, and the p-value was $0.007$. In what sense is a small p-value rare?

:::atom prob.evidence.p-value | How a p-value is made
Let $X$ have the law $P$, and let $T$ be a real (measurable) function of the observation. For the number $p(x) = P(T(X) \ge T(x))$ and all $u$ from $0$ to $1$
$$P\left(p(X) \le u\right) \le u .$$
Equality holds for all $u$ if the distribution function of $T(X)$ is continuous.
:::

:::pause
Prove the inequality in the case that $T$ takes only finitely many values.
+++
If there is no value $t$ of $T$ with $P(T(X) \ge t) \le u$, then the chance on the left is $0$. Otherwise let $c$ be the smallest such value. A larger value has a tail that is not larger. So $p(x) \le u$ holds exactly if $T(x) \ge c$. The chance of this is $P(T(X) \ge c)$, and this is at most $u$ by the choice of $c$.
:::

So if one rejects whenever the p-value is at most $0.05$, one rejects a true hypothesis with at most this chance. That is all that a p-value promises. It does not say that the hypothesis is false with the chance $0.95$. It does not say that the difference is large or important: with very many data a tiny difference can give a tiny p-value. And it does not say how likely the same result is to come again. The number $0.05$ itself is a habit, and not a law of nature.

## May one look again?

You test whether a coin is fair. The tosses are independent, and "extreme" means that the number of heads is far from one half of the tosses. After $100$ tosses there are $59$ heads, and the p-value is about $0.089$. You toss a hundred times more, calculate the p-value of all $200$ tosses, and go on in this way until it is below $0.05$. Then you stop and publish.

:::write peeking line | A patient researcher
The coin is fair. How likely is it that this researcher will publish some day, if nothing limits the number of tosses?
:::

It is certain, up to the chance $0$. Suppose that one adds up independent errors, all with the same law, the mean $0$ and the variance $1$. For a single large $n$ the sum $S_n$ is beyond $\pm1.96\sqrt n$ with a chance of about $0.05$. But [the sum gets new chances again and again][^walk], and with the chance $1$ it is beyond these borders infinitely often. For standard normal errors that are looked at after each step, one can calculate the chance that it has crossed them at least once. A computer gives about $0.19$ for $10$ steps, and about $0.37$ for $100$ steps.

[^walk]: ![walk]
  A sum of random errors, and the borders $\pm1.96\sqrt n$. The sum wanders on the scale $\sqrt n$, just like the borders. With the chance $1$ it goes beyond them again and again.

Why does this happen, for borders $\pm c\sqrt n$ with any number $c > 0$? By the [central limit theorem](/atom/prob.limits.clt) the chance that $S_n \ge (c + 1)\sqrt n$ goes to a positive number $q$. So for each $m$ the chance that this happens at some step after $m$ is at least $q$, and therefore "infinitely often" has at least the chance $q$ too. Then the upper limit of $\frac{S_n}{\sqrt n}$ is at least $c + 1$. Now exchange finitely many of the errors. This changes all later sums by one and the same number, which is small beside $\sqrt n$ in the end, so the upper limit stays the same. An event that no finite number of the errors can influence has, by [a law of Andrei Kolmogorov](/atom/prob.limits.zero-one), either the chance $0$ or the chance $1$. So here it is $1$. And if the upper limit is at least $c + 1$, the sum is beyond $c\sqrt n$ infinitely often. The details are in [this proof](/atom/prob.evidence.looking.proof).

Now the coin. Write $1$ for heads and $-1$ for tails, add up each hundred tosses, and divide by $10$. These are independent errors with the mean $0$ and the variance $1$. Take $c = 3$. Then infinitely often the sum is beyond $\pm 3\sqrt n$, and for large $n$ such a sum has a p-value of about $0.003$ or less. This has the chance $1$, so it remains true for those who began with $59$ heads.

*A p-value keeps its promise only if its calculation takes into account how you choose what to report, when you look, and when you stop.*

There is a kind of evidence for which looking does no harm. Bet against the hypothesis. Start with $1$, and after each observation $x$ multiply your fortune by $\frac{p_1(x)}{p_0(x)}$, where $p_1$ is a rival that you have chosen before the first observation. After $n$ independent observations the fortune is

$$R_n = \frac{p_1(x_1) \cdots p_1(x_n)}{p_0(x_1) \cdots p_0(x_n)} .$$

This fraction is meant if the denominator is positive. Otherwise let $R_n = 0$. If the hypothesis is true, the denominator is $0$ only with the chance $0$.

*If the hypothesis is true, the chance that $R_n$ ever reaches $20$ is at most $\frac{1}{20}$*, however long one plays and whenever one looks.

:::pause
Let $E_n$ be the set of the lists $(x_1, \dots, x_n)$ for which $R_n \ge 20$ happens for the first time at the step $n$. Compare the chances of $E_n$ under the two laws, if there are finitely many results. Then add over all $n$.
+++
On $E_n$ the chance of each list under $p_0$ is at most $\frac{1}{20}$ of its chance under $p_1$. So the same is true for the whole set $E_n$. For different $n$ the events exclude each other, because "for the first time" happens only once. So the chances under $p_1$ add up to at most $1$, and those under $p_0$ to at most $\frac{1}{20}$. (With densities one integrates over $E_n$ instead of adding over its lists.)
:::

:::atom prob.evidence.looking | Looking again and again
(a) Let $X_1, X_2, \dots$ be independent with the same law, the mean $0$ and the variance $1$, and let $S_n = X_1 + \dots + X_n$. Then for every $c > 0$, with the chance $1$, $|S_n| \ge c\sqrt n$ for infinitely many $n$.

(b) Let the rival $p_1$ be fixed, let $X_1, X_2, \dots$ be independent with the law $p_0$, and let $0 < \alpha \le 1$. The chance that $R_n \ge \frac1\alpha$ for some $n$ is at most $\alpha$.
:::

The proof did not use that the rival is true. It has only to be fixed before the first observation. A bad rival can make you poor, but it does not make the promise false. Under the hypothesis the bet is fair at best: the mean of $\frac{p_1(X)}{p_0(X)}$ is at most $1$. It is hard to become rich in such a game, and so *a fortune is evidence that the game was not as they said*.

::live prob-evidence/looking

::drills promises

:::write whole-proof proof | A test against two rivals
The laws $p_0, p_1, p_2$ give chances to finitely many results, and all these chances are positive. Let $A$ be the set of the results with $p_1 \ge k\,p_0$, for a number $k > 0$. Suppose that $\frac{p_2(x)}{p_0(x)}$ is larger wherever $\frac{p_1(x)}{p_0(x)}$ is larger, and equal wherever it is equal. Prove without looking back:

(a) No set $B$ with $p_0(B) \le p_0(A)$ has $p_1(B) > p_1(A)$.

(b) The same is true for $p_2$ in place of $p_1$.

(c) If $A$ is not empty, the size of the test $A$ is at most $\frac1k$.
+++ hint
For (b) find a number $k'$ such that $A$ consists of the results with $p_2 \ge k'p_0$.
+++
(a) The number $p_1(x) - k\,p_0(x)$ is at least $0$ on $A$ and negative outside. So its sum over $A$ is at least its sum over $B$: leave out the common part, then only terms $\ge 0$ remain for $A$ and only negative ones for $B$. Hence $p_1(A) - p_1(B) \ge k\left(p_0(A) - p_0(B)\right) \ge 0$.

(b) If $A$ is empty, then $p_0(B) = 0$, so $B$ is empty too. Otherwise let $k'$ be the smallest value of $\frac{p_2}{p_0}$ on $A$. A result outside $A$ has a smaller quotient $\frac{p_1}{p_0}$ than every result in $A$, so by the assumption a smaller quotient $\frac{p_2}{p_0}$, and this is below $k'$. So $A$ is the set with $p_2 \ge k'p_0$, and (a) can be used for $p_2$. *One test is the best against both rivals at once.*

(c) On $A$ we have $p_0 \le \frac1k p_1$. Add: $p_0(A) \le \frac1k p_1(A) \le \frac1k$.
:::

:::recall guess
This was your answer at the beginning:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The chance of the data under a hypothesis is not the chance of the hypothesis given the data.
- That something rare has happened is not yet evidence. It counts against a hypothesis if a rival explains it much better, or if it belongs to the results that were called extreme beforehand, and these together are rare.
- With finitely many results the best test first takes what costs nothing. Then it buys the results with the largest quotient $\frac{p_1}{p_0}$ first, until the purse is empty. For the last one a coin may have to decide. With densities, and a size strictly between $0$ and $1$, one chooses $k$ so that one rejects wherever $p_1 > k\,p_0$, and where $p_1 = k\,p_0$ a coin may decide.
- A p-value promises how rarely a true hypothesis is rejected, if its calculation took into account how you choose what to report, when you look, and when you stop. The quotient of chances for a rival that was fixed before may be watched at any time.
:::

## Problems

:::write twenty-questions proof | Twenty questions at once
Somebody asks $k$ questions about the same data and gets a p-value $p_1, \dots, p_k$ for each of $k$ hypotheses. All the hypotheses are true.

(a) Suppose that the p-values are independent and spread evenly from $0$ to $1$. How likely is it that at least one of them is at most $0.05$, for $k = 20$?

(b) Show that the chance of $p_i \le \frac{0.05}{k}$ for at least one $i$ is at most $0.05$, without assuming that the p-values are independent.

(c) Only the smallest p-value was published, and it is $0.01$. Which question would you ask?
+++ hint
(a) What is the chance that all of them are larger? (b) The chance of a union is at most the sum of the chances.
+++
(a) All twenty are larger than $0.05$ with the chance $0.95^{20} \approx 0.36$. So the answer is about $0.64$.

(b) For each $i$ the chance is at most $\frac{0.05}{k}$. The sum of the $k$ chances is at most $0.05$.

(c) How many questions were asked? If there were twenty, then by (b) one compares the smallest p-value with $\frac{0.05}{20} = 0.0025$, and $0.01$ does not pass.
:::

:::write bet-on-a-coin proof | Bet on the coin
The tosses of a coin are independent. The hypothesis is that the coin is fair. The rival says that heads has the chance $\frac35$.

(a) By which factor does the fortune $R_n$ change after heads, and after tails?

(b) What is the mean of this factor for a fair coin, and for the rival's coin?

(c) In truth heads has the chance $\frac35$. Does $R_n$ grow without bound? Use the logarithm and the law of large numbers.

(d) In truth heads has the chance $\frac45$, and you bet with the rival $\frac35$. Would another rival have been better? What do you conclude for the choice of a rival?
+++ hint
The logarithm turns the product into a sum of independent numbers. Calculate the mean of one of them.
+++
(a) After heads by $\frac{3/5}{1/2} = \frac65$, after tails by $\frac{2/5}{1/2} = \frac45$.

(b) For a fair coin $\frac12\left(\frac65 + \frac45\right) = 1$. For the rival's coin $\frac35 \cdot \frac65 + \frac25 \cdot \frac45 = \frac{26}{25}$.

(c) The mean of the logarithm of the factor is $\frac35\ln\frac65 + \frac25\ln\frac45 \approx 0.1094 - 0.0893 = 0.0201$. It is positive. By the law of large numbers $\frac1n\ln R_n$ converges to it with the chance $1$, so $R_n$ grows beyond every bound.

(d) With $q = 0$ the first head takes the whole fortune, and with $q = 1$ the first tail does. One of these comes sooner or later, with the chance $1$. So let $0 < q < 1$. With such a rival $q$ the mean of the logarithm is $\frac45\ln 2q + \frac15\ln 2(1-q)$. Its derivative $\frac{4}{5q} - \frac{1}{5(1-q)}$ is $0$ for $q = \frac45$, and there is the maximum, since the function is concave. So the best rival is the truth. The promise holds for each rival, but in the long run, with the chance $1$, the logarithm of the fortune grows fastest if the rival is right.
:::

:::write polygon-of-tests proof | The polygon of all tests
Two laws $p_0, p_1$ give chances to $n$ results. A test may use a coin: for each result $x$ it rejects with a chance $\varphi(x)$ from $0$ to $1$. To each test belongs the point $\left(\sum p_0(x)\varphi(x), \sum p_1(x)\varphi(x)\right)$ in the plane, its size and its power.

(a) Show that the set $K$ of all these points is convex, and that it is symmetric about the point $\left(\frac12, \frac12\right)$.

(b) To each result belongs the vector $v_x = (p_0(x), p_1(x))$. Describe $K$ by these vectors. Draw it for the device with the five readings.

(c) What does the theorem on the best test say about the upper border of $K$? In which order do the vectors come there?

(d) When does $K$ have no interior?
+++ hint
$K$ is the set of all sums $\sum \varphi(x)v_x$ with $0 \le \varphi(x) \le 1$.
+++
(a) If $\varphi$ and $\psi$ are tests and $0 \le s \le 1$, then $s\varphi + (1-s)\psi$ is a test too, and its point divides the segment in the same way. With $\varphi$ also $1 - \varphi$ is a test. Its point is $(1, 1)$ minus the point of $\varphi$, which is the reflection at $\left(\frac12, \frac12\right)$.

(b) $K = \left\{\sum \varphi(x)v_x : 0 \le \varphi(x) \le 1\right\}$, the sum of the segments from $0$ to $v_x$. It is a polygon whose sides are parallel to the vectors $v_x$, or only a segment if all of them are parallel. For the device it has ten corners, since the five vectors have different directions, and each direction occurs twice.

(c) Leave out the results with $p_0(x) = p_1(x) = 0$. The upper border starts at $(0, 0)$ and puts the vectors one after the other, the steepest first, until it arrives at $(1, 1)$. If $p_0(x) > 0$, the slope of $v_x$ is $\frac{p_1(x)}{p_0(x)}$. If $p_0(x) = 0$, then $v_x$ is vertical and comes first, and the best test of the size $0$ is at the top of this first piece. The corners belong to the tests that reject for the results with the largest quotients. One gets the points of a side if a coin decides for the results with one and the same quotient, or, on the vertical piece, for the results with $p_0(x) = 0$.

(d) Exactly if all vectors $v_x$ are parallel. As both kinds of coordinates have the sum $1$, this means $p_0 = p_1$. Then no test has more power than size. *Two laws are easy to tell apart if the polygon is fat.*
:::
