---
id: dev.ana.near.limits.distances-alone
title: What can be said with distances alone?
status: draft
commission: the reading "what-distances-say" of the inquiry "nearness" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.near.limits.distances-alone/checks/
mathematics: dev.ana.near.limits.distances-alone/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Let us call two whole numbers *close* if their difference can be halved many times before it becomes odd. The difference of $3$ and $4$ is $1$, which cannot be halved even once. These two are as far apart as numbers can be. The difference of $3$ and $1027$ is $1024$, which can be halved ten times. These two are very close.

Now add up $1 + 2 + 4 + 8 + \cdots$, term by term. The sums are $1, 3, 7, 15, 31, \dots$ How far are they from $-1$? [The differences are $2, 4, 8, 16, 32$][^sums], and so on. The first can be halved once, the second twice, the third three times. So the sums come as close to $-1$ as you like, and in this sense

$$1 + 2 + 4 + 8 + \cdots = -1 .$$

[^sums]: ![sums]
  The more often a difference can be halved, the shorter its bar.

Is this a joke? [Your computer lives by it][^computer]. We only decided what *close* should mean, and then used the words "as close as you like" as everybody does. But surely we cannot call just anything close. What must a notion of nearness obey, before one may speak of limits? And how much of what is true about limits do we then get for nothing?

[^computer]: A counter with eight binary digits starts at $0$. After $1 + 2 + 4 + \cdots + 128 = 255$ steps it shows $11111111$, and after one more it shows $00000000$ again. So on this counter $255$ behaves as $-1$ should. Computers use this: in the usual way of writing whole numbers with a sign (*two's complement*), $11111111$ stands for $-1$.

::drills halvings

:::note
*Before the rules are given.* A definition is easier to remember when one has tried to find it.
:::

:::write guess line
Suppose somebody else tells us what *close* shall mean. Which rules should it obey, so that no sequence can have two different limits? Guess in one line.
:::

## Only one limit

First let us turn closeness into a number. If the difference of $m$ and $n$ can be halved exactly $v$ times, say that their distance is $\tfrac1{2^v}$. It is $1$ if the difference is odd, $\tfrac12$ if it is even but not divisible by $4$, and so on. The number $0$ can be halved for ever, so a number has the distance $0$ from itself. Call this [the *halving distance*][^why-powers].

[^why-powers]: Why powers of $\tfrac12$? With other positive numbers that sink to $0$ as $v$ grows, the same sequences would have the same limits. (Not all of them obey the laws that we shall find. If one halving counts $3$ and all others are as here, then from $0$ to $2$ it is $3$, but by way of $1$ only $1 + 1$.) But halvings of a product add up: $12$ can be halved twice, $10$ once, and $120$ three times. So with powers of $\tfrac12$ the distance of a product from $0$ is the product of the distances from $0$. (Powers of $\tfrac13$ would do this too. That it is $\tfrac12$ is a choice.)

The words "closer and closer" are not enough for a limit. The numbers $1, \tfrac12, \tfrac13, \dots$ come closer and closer to $-1$, in the ordinary sense. What we mean is that the distance falls below every positive number, and stays below it.

:::atom top.baire.sequences | Convergence
Let $d(x, y)$ be the distance of $x$ and $y$. The sequence $x_1, x_2, x_3, \dots$ *converges* to $p$ if for every $\varepsilon > 0$ there is an $N$ such that $d(x_n, p) < \varepsilon$ for all $n \ge N$. One writes $x_n \to p$ and calls $p$ a *limit* of the sequence.
:::

So the sums converge to $-1$. We would like to say that $-1$ is *the* limit. But could they converge to $5$ as well?

Suppose that some sequence converges to $p$ and also to $q$. Take a term $x$ far out. It is close to $p$, and it is close to $q$. Then [$p$ and $q$ ought to be close to each other][^third]. If distances deserve their name, a detour is never shorter:

$$d(p, q) \le d(p, x) + d(x, q) .$$

We know $d(x, p)$, and here stands $d(p, x)$. They had better be the same. Now the right side can be made smaller than any positive number, by taking $x$ far enough out. The left side does not depend on $x$, and a distance is never negative. So $d(p, q) = 0$. And from this we want to conclude that $p = q$.

[^third]: ![third]
  A term of the sequence, close to both, holds the two together.

The argument made three demands, one at each step. We take them as the definition, and add what we took for granted: distances are not negative, and every point has the distance $0$ from itself.

:::atom top.base.metric | Distance
A *metric* on a set $X$ gives every two points $x$ and $y$ a real number $d(x, y) \ge 0$, their distance, so that for all points

- $d(x, y) = 0$ exactly when $x = y$;
- $d(x, y) = d(y, x)$;
- $d(x, y) \le d(x, a) + d(a, y)$, the *triangle inequality*.

A set with a metric is a *metric space*.
:::

And in every metric space a sequence has at most one limit, for that is what we have just proved. The points may be numbers, or places in a town, or curves.

::drills laws

:::recall guess
This was your guess. Which of the three laws does it contain? Does it ask for something that the argument did not need?
:::

## What the halving distance is like

Does the halving distance obey the laws? The first two are clear. For the third, go from $m$ to $n$ by way of $k$:

$$m - n = (m - k) + (k - n) .$$

If both numbers on the right can be halved $v$ times, then so can their sum. So the distance of $m$ and $n$ is at most the *larger* of the other two distances. The law only asked for their sum.

:::note
![tree]
The numbers from $0$ to $15$, sorted by their last binary digit, then by the one before it. Two numbers are close if their paths part late. The sums $1, 3, 7, 15$ keep to the right for longer and longer.
:::

This makes the space look strange. For $r > 0$ the *ball* $B(p, r)$ consists of all points whose distance from $p$ is less than $r$. On the line it is an interval, with $p$ in the middle. What is $B(5, \tfrac14)$ for the halving distance? The distance must be $\tfrac18$ or less, so [the difference from $5$ must be a multiple of $8$][^ball]:

$$\dots, -11, -3, 5, 13, 21, \dots$$

[^ball]: ![ball]
  Above, the integers with a halving distance below $\tfrac14$ from $5$. Below, those with a usual distance below $4$ from $5$.

Look at this ball from $13$ and not from $5$, and nothing changes: the same numbers differ from $13$ by a multiple of $8$. For the halving distance *every point of a ball is its centre*. For let $q$ be in $B(p, r)$. If $x$ is in $B(p, r)$ too, then its distance from $q$ is at most the larger of $d(x, p)$ and $d(p, q)$, so it is less than $r$, and $x$ is in $B(q, r)$. The other way round it is the same. So two balls with the same radius are equal, or they have no point in common.

::live ana-near/balls

:::note
*Two subjects, one fact.* If you know groups: the ball around $0$ consists of the multiples of $8$ and is a subgroup, and the ball around $5$ is one of its cosets. That each of its points is a centre says that [a coset can be named by any of its elements](/read/dev.grp.cosets.lagrange.equal-cosets).
:::

::drills ball

## To settle, and to arrive

Leave out every second power of two, and add up $1 + 4 + 16 + 64 + \cdots$, term by term. The sums $s_1, s_2, s_3, \dots$ are $1, 5, 21, 85, \dots$ Where do they go, for the halving distance?

From the $n$th sum on, any two of them differ by a multiple of $4^n$, because only powers from $4^n$ on are added. So they come close to *each other*. To say this, nobody had to name a limit.

A sequence $x_1, x_2, \dots$ in a metric space is a *Cauchy sequence* if for every $\varepsilon > 0$ there is an $N$ such that $d(x_m, x_n) < \varepsilon$ for all $m, n \ge N$. It settles among its own members.

Is there an integer $s$ to which our sums converge? Multiply and add: $3s_n + 1 = 4^n$. On the right we see that $3s_n + 1 \to 0$. But if $s_n \to s$, then $3s_n + 1 \to 3s + 1$, for the difference $3(s_n - s)$ can be halved at least as often as $s_n - s$. There is only one limit, so $3s + 1 = 0$. [No integer does this][^third-of-minus-one]. The sums settle, and there is nothing where they settle.

::live ana-near/own-walk

[^third-of-minus-one]: A fraction does: $-\tfrac13$. If the denominator is odd, count how often one can halve before the numerator becomes odd. That is as often as for the numerator alone. In this sense $s_n - \left(-\tfrac13\right) = \tfrac{4^n}3$ is as small as $4^n$. More about [such sizes of fractions](/atom/nt.padic.absolute-value).

A metric space is [*complete*](/atom/top.baire.complete) if every Cauchy sequence in it converges to a point of it. The integers with the halving distance are not complete. With the usual distance they are, though for a dull reason: two integers that are closer than $1$ are equal, so a Cauchy sequence stands still from some place on.

The other way round there is no trouble. If $x_n \to p$, then late terms are close to $p$, hence close to each other. For $\varepsilon > 0$ take $N$ so that $d(x_n, p) < \tfrac\varepsilon2$ for $n \ge N$. Then for $m, n \ge N$

$$d(x_m, x_n) \le d(x_m, p) + d(p, x_n) < \varepsilon .$$

:::pause yes
Let $x_1, x_2, \dots$ be a Cauchy sequence. Suppose you know only that some *subsequence* converges to $p$: infinitely many of the terms, in their order, such as $x_2, x_4, x_8, x_{16}, \dots$ Must the whole sequence converge to $p$?
+++
It must. Let $\varepsilon > 0$. From some $N$ on, any two terms are closer than $\tfrac\varepsilon2$. In the subsequence there is a term, $x_m$ with $m \ge N$, that is closer to $p$ than $\tfrac\varepsilon2$. For each $n \ge N$ go from $x_n$ to $p$ by way of $x_m$: the two parts are shorter than $\tfrac\varepsilon2$ each.
:::

:::atom ana.near.limits | What every metric space gives
In a metric space

- a sequence has at most one limit;
- every sequence that converges is a Cauchy sequence;
- if some subsequence of a Cauchy sequence converges to $p$, then the whole sequence converges to $p$.
:::

:::note
*One trick, three times.* To compare two points, find a third one that is close to both. If the whole way is to be shorter than $\varepsilon$, spend half of it on each part.
:::

::drills settle

## What must a map promise?

Now let $f$ be a map from one metric space to another. We write $d$ for both distances. If $x_n \to p$, we would like to have $f(x_n) \to f(p)$. What must $f$ promise for that?

Somebody names an $\varepsilon > 0$ and wants $f(x_n)$ to be closer to $f(p)$ than $\varepsilon$, for all late $n$. All we know is that $x_n$ is as close to $p$ as we like. So $f$ has to tell us how close is close enough: a $\delta > 0$ such that $d(x, p) < \delta$ implies $d(f(x), f(p)) < \varepsilon$. If it has such an answer for every $\varepsilon$, it is *continuous at* $p$.

Next, let $x_1, x_2, \dots$ be only a Cauchy sequence. We would like $f(x_1), f(x_2), \dots$ to be one too. But now no $p$ is given at which to ask for $\delta$. We must compare $f(x_m)$ with $f(x_n)$, and both points move.

Take $f(x) = \tfrac1x$ for the numbers with $0 < x \le 1$. It is continuous at every $p$. For if $|x - p| < \tfrac p2$, then $x > \tfrac p2$, and so

$$\left|\frac1x - \frac1p\right| = \frac{|x - p|}{xp} \le \frac2{p^2}\,|x - p| .$$

The smaller of $\tfrac p2$ and $\tfrac{p^2}2\varepsilon$ will do for $\delta$. But [near $0$ this $\delta$ becomes tiny][^reciprocal], and no other choice would help: $\tfrac1n$ and $\tfrac1{n+1}$ come as close to each other as you like, and their images differ by $1$. The sequence $1, \tfrac12, \tfrac13, \dots$ is a Cauchy sequence, for from the $N$th term on all terms lie between $0$ and $\tfrac1N$. Its images $1, 2, 3, \dots$ march off.

[^reciprocal]: ![reciprocal]
  Two strips of the same height. In red, the parts of the axis that $\tfrac1x$ sends into them. The part that belongs to the upper one is much narrower.

:::atom ana.near.false-cauchy-kept | Does a continuous map keep Cauchy sequences?
Let $f$ be a continuous map between metric spaces, and $x_1, x_2, \dots$ a Cauchy sequence. Then $f(x_1), f(x_2), \dots$ is a Cauchy sequence.
:::

This is false, then. What helps is a $\delta$ that does not depend on the point. If one $\delta$ serves for all pairs of points, then it serves for $x_m$ and $x_n$, wherever they are.

Sometimes one wants still more. Whoever computes $f(x)$ from a measured $x$ does not want to hear that a small error does little harm. They want to know *how much* harm: the error is multiplied by at most $5$, say.

:::atom ana.near.maps | Three promises
Let $f$ be a map from a metric space to a metric space.

- $f$ is *continuous at* $p$ if for every $\varepsilon > 0$ there is a $\delta > 0$ such that $d(x, p) < \delta$ implies $d(f(x), f(p)) < \varepsilon$. It is *continuous* if it is continuous at every point.
- $f$ is *uniformly continuous* if for every $\varepsilon > 0$ there is one $\delta > 0$ such that $d(x, x') < \delta$ implies $d(f(x), f(x')) < \varepsilon$, for all $x$ and $x'$.
- $f$ is a *Lipschitz map* with the constant $L \ge 0$ if $d(f(x), f(x')) \le L\,d(x, x')$ for all $x$ and $x'$.
:::

Each is more than the one before. If $f$ has the constant $L$, then $\delta = \frac{\varepsilon}{L + 1}$ serves everywhere. And a $\delta$ that serves everywhere serves at each point.

The distance itself makes the third promise. Fix a point $a$, and let $f(x) = d(x, a)$. By the triangle inequality $d(x, a) \le d(x, x') + d(x', a)$, and the same holds with $x$ and $x'$ exchanged. So $|f(x) - f(x')| \le d(x, x')$, and $L = 1$ will do.

:::pause no
The square root, on the numbers from $0$ to $1$, is uniformly continuous. For if $x \ge y$, then $(\sqrt x - \sqrt y)^2 \le (\sqrt x - \sqrt y)(\sqrt x + \sqrt y) = x - y$, and $\delta = \varepsilon^2$ serves for all pairs. Is it a Lipschitz map?
+++
It is not, and [the trouble is at $0$][^root]. For $x > 0$

$$\sqrt x - \sqrt0 = \frac1{\sqrt x}\,(x - 0) ,$$

and $\frac1{\sqrt x}$ exceeds every $L$ when $x$ is small enough. For $x = \tfrac1{10000}$ the root multiplies the distance from $0$ by $100$.
:::

[^root]: ![root]
  From $0$ to the points of the graph the lines become as steep as you like.

:::note
*The same map, two worlds.* Whether a map stretches or shrinks is not a property of its formula.
:::

How a map changes distances depends on what distance means. Take $f(x) = 1 + 2x$ on the integers. For the usual distance it doubles every distance. For the halving distance, it *halves* every distance, because for $x \ne y$ the difference $2(x - y)$ can be halved once more than $x - y$. Start at $0$ and apply $f$ again and again: you get $1, 3, 7, 15, \dots$, our sums from the beginning. And $-1$ is the number that $f$ leaves alone. Is this an accident? If a map sends a space into itself and multiplies all distances by at most one common factor below $1$, and the space is complete and not empty, then [such a walk always leads to the solution of $x = f(x)$](/read/dev.ana.contract.banach.repeating-a-step). Our space is not complete, and we were lucky. With $1 + 4x$ the same walk gives $1, 5, 21, 85, \dots$, and we know that it arrives nowhere.

::live ana-near/own-walk show=pair

::drills promises

## A row of witnesses

A continuous map respects limits: this is how we found the definition. Does it also hold the other way round? Suppose that $f(x_n) \to f(p)$ for *every* sequence with $x_n \to p$. Must $f$ be continuous at $p$?

If one tries to find a $\delta$, there is nothing to begin with. So suppose that $f$ is *not* continuous at $p$, and say exactly what that means: there is an $\varepsilon > 0$ for which no $\delta$ is good enough. So $1$ is not good enough. Nor is $\tfrac12$, nor $\tfrac13$. And each time there is a witness, a point $x_n$ with

$$d(x_n, p) < \tfrac1n \quad\text{and}\quad d(f(x_n), f(p)) \ge \varepsilon .$$

[Put the witnesses in a row][^witnesses]. They converge to $p$, and their images do not converge to $f(p)$. This is what we had excluded. So $f$ is continuous at $p$.

[^witnesses]: ![witnesses]
  Left, the witnesses come to $p$. Right, their images all stay outside the ball of radius $\varepsilon$ around $f(p)$.

If a map is not *uniformly* continuous, there is again one $\varepsilon$ for which no $\delta$ is good enough. But now each failure has two witnesses, $x_n$ and $y_n$, that are closer than $\tfrac1n$ and whose images are not closer than $\varepsilon$. So here one needs two sequences.

:::atom ana.near.sequences | What sequences see of a map
Let $f : X \to Y$ be a map between metric spaces.

- $f$ is continuous at $p$ exactly when $f(x_n) \to f(p)$ for every sequence with $x_n \to p$.
- $f$ is uniformly continuous exactly when $d(f(x_n), f(y_n)) \to 0$ for all sequences with $d(x_n, y_n) \to 0$.
- If $f$ is uniformly continuous, it sends Cauchy sequences to Cauchy sequences.
:::

So one sequence is enough to refute continuity, and one pair of sequences to refute uniform continuity. The third promise is not seen in this way: the square root on the numbers from $0$ to $1$ passes both tests. And the last line of the theorem cannot be turned round. On the real line [$x^2$ sends Cauchy sequences to Cauchy sequences][^squares], and we are about to see that it is not uniformly continuous.

[^squares]: A Cauchy sequence is bounded: from some place on, all terms are within $1$ of one of them, and only finitely many come before. If $|x_n| \le M$ for all $n$, then $|x_m^2 - x_n^2| = |x_m + x_n|\,|x_m - x_n| \le 2M\,|x_m - x_n|$.

::drills tests

## Two distances with the same limits

Two people measure the same set, one with the distance $d$ and the other with $d'$. When do they agree about all limits, so that $x_n \to p$ for the one exactly when $x_n \to p$ for the other? Write $B(p, r)$ for the set of all points with $d(x, p) < r$, and $B'(p, r)$ for the same with $d'$.

It is enough that each ball $B(p, r)$ contains some ball $B'(p, s)$ around the same point, and the other way round. For to converge to $p$ is to be in each ball around $p$ from some place on.

:::pause
It is also necessary. Suppose that some $B(p, r)$ contains none of the balls $B'(p, s)$. Find a sequence about which the two people disagree. You have seen this argument before.
+++
It is the row of witnesses. $B'(p, 1)$ is not contained in $B(p, r)$, nor is $B'(p, \tfrac12)$, nor $B'(p, \tfrac13)$. Choose $x_n$ in $B'(p, \tfrac1n)$ outside $B(p, r)$. Then $x_n \to p$ for $d'$, but $d(x_n, p) \ge r$ for all $n$. (If one radius $s$ serves for $B(p, r)$ and another for $B'(p, r)$, the smaller one serves for both.)
:::

:::atom ana.near.same-limits | When two distances have the same limits
Two distances $d$ and $d'$ on a set have the same convergent sequences, with the same limits, exactly when for every point $p$ and every $r > 0$ there is an $s > 0$ with

$$B'(p, s) \subseteq B(p, r), \quad B(p, s) \subseteq B'(p, r) .$$
:::

Take the integers, and say that two of them have the distance $0$ if they are equal, and $1$ otherwise. For this distance and for the usual one, $B(p, 1)$ contains $p$ alone. So they have the same limits: a sequence converges exactly when it stands still from some place on. The halving distance disagrees with both. No ball around $0$ contains $0$ alone, and $2, 4, 8, 16, \dots$ converges to $0$.

So limits do not need the numbers $d(x, y)$. They need only to know which sets contain a ball around a point. One can [throw the distance away and keep this](/read/dev.top.limits.continuity.open-sets-only), and that is where topology begins.

::drills same

:::note
*Nothing in front of you.* Begin with the sentence that says what it means that $f$ is not continuous at $p$. When you have it, half of the proof is done.
:::

:::write whole-proof proof | Sequences and continuity, with nothing in front of you
Let $f : X \to Y$ be a map between metric spaces, and let $p$ be a point of $X$. Prove that $f$ is continuous at $p$ if and only if $f(x_n) \to f(p)$ for every sequence with $x_n \to p$.
+++ hint
One direction puts the sequence into the promise. For the other, suppose that the promise fails.
+++ hint
If no $\delta$ is good enough, then in particular $\tfrac1n$ is not.
+++
Let $f$ be continuous at $p$ and $x_n \to p$. Let $\varepsilon > 0$, and let $\delta$ belong to it. From some $N$ on, $d(x_n, p) < \delta$, and so $d(f(x_n), f(p)) < \varepsilon$. So $f(x_n) \to f(p)$.

Let $f$ not be continuous at $p$. Then there is an $\varepsilon > 0$ such that for every $\delta > 0$ some $x$ has $d(x, p) < \delta$ and $d(f(x), f(p)) \ge \varepsilon$. For each $n \ge 1$ choose such a point $x_n$ for $\delta = \tfrac1n$. Then $x_n \to p$, but $f(x_n)$ does not converge to $f(p)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find a definition, write down the proof you would like to have, and see what it asks for.
- To compare two points, look for a third that is close to both.
- "It settles" and "it arrives" are two statements. Only the second needs a point to arrive at.
- Ask of a $\delta$ what it may depend on. If the points move, look for one that serves for all of them.
- If something fails for every $\delta$, let it fail for $1, \tfrac12, \tfrac13, \dots$, and put the witnesses in a row.
- Whether a sum has a value, or a map shrinks, depends on what *close* means.
:::

## Problems

The third uses the usual distance on the real numbers beside the halving distance. The last is harder than the others.

:::write two-equal short | No triangle with three different sides
Show that among the three halving distances between three integers $a$, $b$, $c$ the largest occurs at least twice.
+++ hint
Each of the three is at most the larger of the other two.
+++
Let $d(a, b)$ be a largest one of the three; if it is another one, exchange the names. It is at most the larger of $d(a, c)$ and $d(c, b)$. That one is therefore at least as large as $d(a, b)$. It is not larger, because $d(a, b)$ is a largest one. So the two are equal.
:::

:::write runaway proof | The walk that runs away
Double a number and subtract $2$, again and again. From $3$ you get $4, 6, 10, 18, \dots$, and in the usual sense you run away from $2$, the only number that this step leaves alone. Show that for the halving distance the walk converges to $2$ from every integer.
+++ hint
How is the difference from $2$ changed by one step?
+++
$2x - 2$ differs from $2$ by $2x - 4 = 2(x - 2)$. So each step doubles the difference from $2$. After $n$ steps from $x$ the difference is $2^n(x - 2)$, which can be halved at least $n$ times. So the distance from $2$ is at most $\tfrac1{2^n}$, and this falls below every $\varepsilon > 0$.
:::

:::write additive proof | Sums and limits together
Let $f$ be a map from the integers, with the halving distance, to the real numbers, with the usual distance. Suppose that $f$ is continuous and that $f(m + n) = f(m) + f(n)$ for all $m$ and $n$. Show that $f(n) = 0$ for all $n$.
+++ hint
What is $f(2^n)$, if you know $f(1)$? And where does $2^n$ go?
+++
$f(0) = f(0) + f(0)$, so $f(0) = 0$. Let $c = f(1)$. Adding $1$ to itself, we get $f(n) = nc$ for $n \ge 1$, and in particular $f(2^n) = 2^nc$. Now $2^n \to 0$ for the halving distance, and $f$ is continuous, so $2^nc \to f(0) = 0$ in the usual sense. But $|2^nc| \ge |c|$ for all $n$. So $c = 0$, and $f(n) = 0$ for $n \ge 1$. Finally $f(-n) + f(n) = f(0) = 0$, so $f(-n) = 0$ too.
:::

:::write tens proof | Numbers that end like their squares
Now call two integers close if their difference ends in many zeros: if it ends in exactly $v$ zeros, let the distance be $\tfrac1{10^v}$, and let every number have the distance $0$ from itself. The laws hold for the same reason as before. Start with $5$ and square again and again: $5, 25, 625, 390625, \dots$ Show that this is a Cauchy sequence, and that it converges to no integer.
+++ hint
Compare a number $x$ of the sequence with the next one. Their difference is $x(x - 1)$. How often can it be divided by $5$, and how often by $2$?
+++ hint
If the sequence converged to $s$, what would the sequence of the squares converge to?
+++
Let $x_0 = 5$ and $x_{n+1} = x_n^2$. The number $x_n$ is a product of $2^n$ fives, and $2^n \ge n + 1$, so $x_n$ is divisible by $5^{n+1}$. And $x_n - 1$ is divisible by $2^{n+1}$: this holds for $x_0 - 1 = 4$, and $x_{n+1} - 1 = (x_n - 1)(x_n + 1)$, where the second factor is even. So $x_{n+1} - x_n = x_n(x_n - 1)$ is divisible by $10^{n+1}$. Any two terms from $x_n$ on differ by a sum of such differences, so they too differ by a multiple of $10^{n+1}$. Hence the sequence is a Cauchy sequence.

Suppose $x_n \to s$ for an integer $s$. Since $x_n^2 - s^2 = (x_n - s)(x_n + s)$ ends in at least as many zeros as $x_n - s$, we get $x_n^2 \to s^2$. But the $x_n^2$ are the same sequence without its first term, so they converge to $s$. There is only one limit, so $s^2 = s$, and $s$ is $0$ or $1$. But every $x_n$ ends in $5$. So $x_n - 0$ and $x_n - 1$ do not end in $0$, and the distance of $x_n$ from $0$ and from $1$ is always $1$.

What is missing is a "number" that equals its own square and is neither $0$ nor $1$. In a ring where $xy = yx$ always holds, an element of this kind [cuts the ring into two](/read/dev.ring.splitting.idempotent.one-element).
:::
