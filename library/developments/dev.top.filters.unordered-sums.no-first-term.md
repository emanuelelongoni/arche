---
id: dev.top.filters.unordered-sums.no-first-term
title: What is a sum without an order?
status: draft
commission: the reading "what-is-a-sum-without-order" of the inquiry "convergence" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.filters.unordered-sums.no-first-term/checks/
mathematics: dev.top.filters.unordered-sums.no-first-term/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Give a positive number to every real number $t$. Make them as small as you like. I shall then pick finitely many of your numbers and add them up. Can you arrange it so that, whatever I pick, my sum never exceeds $1000$?

With a number for each $n = 1, 2, 3, \dots$ this is easy: take $\frac 12, \frac 14, \frac 18, \dots$ With a number for each real $t$ one would like to do the same, only with much smaller numbers. Try it, before you read on.

:::pause no
How many of your numbers can be at least $1$? How many can be at least $\frac 1n$? So can you arrange it?
+++
For my sums to stay below $1000$, at most $1000$ numbers can be at least $1$, for otherwise I pick $1001$ of them. In the same way at most $1000\,n$ of them can be at least $\frac 1n$. But every positive number is at least $\frac 1n$ for some $n$. So all your numbers together are a union of countably many finite sets. [Then there are only countably many][^countable], and you were to give one to each real number.

So it cannot be done, neither with $1000$ nor with any other bound.
:::

[^countable]: *Countable* means that it can be put on a finite or infinite list, so finite sets count too. Countably many finite sets can be put on one list, one set after the other. The [real numbers cannot be listed](/atom/top.trace.interval-uncountable).

We have proved something about a sum with a term for each real number, and we have never said what such a sum is. There is no first term and no second one, so there are no [partial sums][^series]. What did we use instead? The finite sums, all of them, in no order.

[^series]: A *series* $a_1 + a_2 + a_3 + \cdots$ has the sum $s$ if the partial sums $a_1$, $a_1 + a_2$, $a_1 + a_2 + a_3, \dots$ converge to $s$. [Infinite series](/atom/ana.series.sum)

## All finite sums at once

Let a real number $a_i$ be given for each element $i$ of a set $I$. For a finite subset $E$ of $I$ let $s_E$ be the sum of all $a_i$ with $i$ in $E$. The sum of no numbers is $0$.

What should it mean that these sums tend to $s$? If I have added up the terms in $E$ and you those in $E'$, neither of us need be ahead of the other. But if we put our terms together, we have $E \cup E'$, and [this is at least as far as both][^net]. So the finite sets are *stages*, and a larger set is a later stage.

[^net]: A set of stages in which any two have a common later one is called *directed*, and a family of points with such stages is a *net*. [How does one converge without counting?](/read/dev.top.filters.nets-suffice.many-early-stages)

:::atom top.filters.unordered-sums | Sums without an order
A number $s$ is the *unordered sum* of the family $(a_i)$ if for every $\varepsilon > 0$ there is a finite set $E \subseteq I$ such that $\lvert s_F - s \rvert < \varepsilon$ for *every* finite set $F$ with $E \subseteq F \subseteq I$.
:::

There is at most one such number, since a net of real numbers has at most one limit. We write $s = \sum_{i \in I} a_i$.

:::aloud
$\sum_{i \in I} a_i$ | the sum of the a i over all i in I
$s_E$ | s sub E, or simply s E
$E \subseteq F$ | E is contained in F
:::

In words: for each $\varepsilon$, finitely many terms bring the sum nearer than $\varepsilon$ to $s$. After them you may add whatever other terms you like, few or many, and it stays there. A series asks for less. It lets you go on [in one way only][^paths], by the next term.

[^paths]: ![paths]
  The sets of indices from $1$ to $4$; for instance $12$ stands for $\lbrace 1, 2 \rbrace$. A larger set stands higher. A series takes the one thick way through them.

:::pause
The series $1 - \frac 12 + \frac 13 - \frac 14 + \cdots$ [converges][^alternating]. Has the family of its terms an unordered sum?
+++
No. Let somebody name a finite set $E$, and let $2k$ be larger than all its elements. I add further terms, and only positive ones: $\frac 1{2k + 1} + \frac 1{2k + 3} + \cdots$, as many as I like. They are larger than the same number of terms of $\frac 1{2k + 2} + \frac 1{2k + 4} + \cdots$, and these are the halves of $\frac 1{k + 1}, \frac 1{k + 2}, \dots$ [Such sums grow beyond every bound][^harmonic]. So after each stage there are stages with sums as large as I like, and the finite sums do not settle down.

The series has a sum only because the negative terms come in time. Put them later, and [the series can get another sum](/atom/ana.series.false-rearrangement.witness).
:::

::live top-filters/own-sum

[^alternating]: The partial sums go up and down by smaller and smaller steps, which tend to $0$. So they close in on one number between $\frac 12$ and $1$.

[^harmonic]: Already $\frac 1{m + 1} + \cdots + \frac 1{2m}$ is at least $\frac 12$, and after it such a block begins anew. [The harmonic series diverges](/atom/ana.series.harmonic)

So convergence of the series is not enough. What is enough?

## Which families have a sum?

If no term is negative, then a later stage has a larger sum, or the same. The sums $s_E$ rise, and a rising net has a limit as soon as it is bounded: it is the least number $s$ that is not smaller than any $s_E$. For $s - \varepsilon$ is smaller than $s$, so $s - \varepsilon < s_E$ for some $E$. Then $s - \varepsilon < s_E \le s_F \le s$ for all $F \supseteq E$. Conversely let there be a limit $s$. From some stage $E$ on all sums are less than $s + 1$. Then every finite set $D$ has $s_D \le s_{D \cup E} < s + 1$, so the sums are bounded.

Now let the terms have any sign. If positive and negative terms can only help each other by their order, and there is no order, then there should be no help at all.

:::atom top.filters.unordered-sums | When a sum needs no order
Let $(a_i)$ be a family of real numbers.

1. It has an unordered sum if and only if the finite sums of the absolute values $\lvert a_i \rvert$ are bounded.
2. If it has one, then $a_i \ne 0$ for at most countably many $i$.
3. A family $a_1, a_2, a_3, \dots$ has the unordered sum $s$ if and only if the series $a_1 + a_2 + \cdots$ [converges absolutely][^absolute] and has the sum $s$.
:::

[^absolute]: The series of the absolute values $\lvert a_n \rvert$ converges too. Since none of its terms is negative, this means that its partial sums are bounded.

*If the absolute values have bounded sums.* Split each term into its positive and its negative part: $a_i = a_i^+ - a_i^-$, where one of the two numbers $a_i^+, a_i^- \ge 0$ is $\lvert a_i \rvert$ and the other is $0$. Neither part is larger than $\lvert a_i \rvert$. So both families have bounded finite sums, and both have an unordered sum. The [difference][^difference] of these two sums is the unordered sum of the $a_i$.

[^difference]: From some stage on both nets are nearer than $\frac \varepsilon 2$ to their limits. This uses only that two stages have a common later one.

*If there is an unordered sum $s$.* There is a finite $E$ such that all $s_F$ with $F \supseteq E$ are nearer than $1$ to $s$. So [what is still to come is small][^tail]: if $D$ is finite and has no element in common with $E$, then $s_D = s_{E \cup D} - s_E$ lies between $-2$ and $2$. This holds for *every* such $D$. So I may take from $D$ only the terms that are not negative, or only the negative ones. Their sums lie between $-2$ and $2$ as well. So the sum of $\lvert a_i \rvert$ over $D$ is less than $4$. With the finitely many terms in $E$ we get a bound for all finite sums.

[^tail]: Here a series would fail. For the alternating series, what is still to come is small *in the given order*. But the positive terms alone are not small.

*Countably many.* Now the opening applies to the absolute values that are not $0$: if their sums are at most $M$, at most $nM$ of them are at least $\frac 1n$. So the terms that are not $0$ form a union of countably many finite sets.

*Sequences.* Let $s$ be the unordered sum of $a_1, a_2, \dots$ We have just seen that the absolute values have bounded sums. For $\varepsilon > 0$ take $E$ as in the definition. All sets $\lbrace 1, \dots, n \rbrace$ with $n$ large enough contain $E$. So the partial sums converge to $s$. Conversely let the series converge absolutely with the sum $s$. Every finite set of indices lies in some $\lbrace 1, \dots, n \rbrace$. So the finite sums of the absolute values are bounded, like the partial sums. By the first statement there is an unordered sum, and as we have just seen it is the sum of the series.

:::pause
Why may an absolutely convergent series be rearranged?
+++
The finite subsets of $\lbrace 1, 2, 3, \dots \rbrace$ do not know in which order the numbers come. A rearranged series is another way through the same stages, and it too contains every finite $E$ from some place on. Every way that finally contains each finite set leads to the unordered sum. So this theorem needs no calculation with rearrangements.
:::

::drills sums

A sum with a term for each real number is thus always a countable sum in disguise. Still it is good to have it without a list. The points of the plane with whole coordinates, the positive fractions and the finite subsets of the natural numbers can be listed, but no list is the natural one. Now a sum over them has a meaning before we have chosen a list.

## The integral is a limit of the same kind

What do we do when we find an area? We cut the interval into pieces, take in each piece a value of the function, multiply it by the length of the piece, and add up. Then we cut again. Who cuts first? Nobody. You cut where you like, and I where I like, and then we cut at all these places. We have stages again.

Let $a < b$, and let $f$ be a bounded real function on the interval from $a$ to $b$. A *tagged partition* consists of points $a = x_0 < x_1 < \dots < x_n = b$ and a *tag* $t_k$ in each piece, $x_{k - 1} \le t_k \le x_k$. Its *Riemann sum* is
$$f(t_1)(x_1 - x_0) + \dots + f(t_n)(x_n - x_{n - 1}).$$
Let one tagged partition be later than another if it has all the cutting points of the other, and perhaps more. *The tags do not count.*

:::atom top.filters.riemann-sums | The integral is the limit of a net
The tagged partitions form a directed set. A number $J$ is the [integral][^integral] of $f$ from $a$ to $b$ if and only if the net of the Riemann sums converges to $J$. The function is integrable if and only if this net converges.
:::

[^integral]: In each piece take the greatest lower bound $m_k$ and the least upper bound $M_k$ of the values of $f$. Enclose the area between the *lower sum* with the $m_k$ and the *upper sum* with the $M_k$. The function is integrable, with the integral $J$, if $J$ is the only number that lies between all lower and all upper sums. [The Riemann integral](/atom/ana.integral.riemann)

Two stages have a common later one: take all the cutting points of both, with any tags. If two tagged partitions have the same cutting points and different tags, then [each is later than the other][^tags]. That seems strange, but it is just what we want. From some stage on the sum is to be near $J$, *whatever the tags*.

[^tags]: ![tags]
  Strokes are cutting points, dots are tags. Each of these two stages is later than the other.

First a fact about lower and upper sums. A further cutting point can only raise the lower sum and only diminish the upper sum, or leave them. So if we take the cutting points of two partitions together, we see that *every* lower sum is at most *every* upper sum.

*If $f$ is integrable with the integral $J$.* Only one number lies between all lower and all upper sums. So some lower sum and some upper sum differ by less than $\varepsilon$. Take the cutting points of both. For this partition, and for each later stage, the Riemann sum lies between these two numbers, and so does $J$. So it is nearer than $\varepsilon$ to $J$.

*If the net converges to $J$.* Take a stage from which on all sums are nearer than $\varepsilon$ to $J$. Keep the cutting points and change the tags. We are still at a later stage. Choose the tags such that $f(t_k)$ comes as near to $M_k$ as we like. So the upper sum is at most $J + \varepsilon$. With other tags we see that the lower sum is at least $J - \varepsilon$. So a number that lies between all lower and all upper sums is at most $\varepsilon$ away from $J$. This holds for every $\varepsilon > 0$, so it can only be $J$. And there is such a number, for instance the least upper bound of all lower sums.

:::pause
Let $f(t) = 1$ if $t$ is rational, and $f(t) = 0$ if not. Cut the interval from $0$ to $1$ into $n$ equal pieces, and take the right end of each piece as its tag. To which number do these sums tend? Is it the integral?
+++
All the tags are rational, so each sum is $1$, and the sums tend to $1$. But there is no integral. With the same cutting points and irrational tags the sum is $0$. So after each stage there are stages with the sum $1$ and stages with the sum $0$, and the net does not converge.

It is a mistake like the one with the alternating series. We have looked at some of the stages only. Here it is even worse, for none of our stages is later than one with an irrational cutting point. That their sums have a limit does not show that the net has one.
:::

::drills cuts

:::write whole-proof proof | No help without an order
Let $(a_i)_{i \in I}$ be a family of real numbers that has an unordered sum. Without looking back, show that the finite sums of the absolute values are bounded, and that $a_i \ne 0$ for at most countably many $i$.
+++ hint
Start with a finite set $E$ after which all sums are nearer than $1$ to the unordered sum. What can you say of finite sets that have nothing in common with $E$?
+++ hint
In such a finite set, look at the terms that are not negative and at the negative ones separately.
+++
Let $s$ be the unordered sum. There is a finite $E \subseteq I$ with $\lvert s_F - s \rvert < 1$ for all finite $F \supseteq E$. Let $D \subseteq I$ be finite with $D \cap E = \varnothing$. Then $s_D = s_{E \cup D} - s_E$, and both numbers on the right are nearer than $1$ to $s$. So $\lvert s_D \rvert < 2$.

Let $D^+$ be the set of those $i$ in $D$ with $a_i \ge 0$, and $D^-$ the rest. Both are finite and have nothing in common with $E$. So what we have shown for $D$ holds for them too. The sum of the $\lvert a_i \rvert$ over $D^+$ is $s_{D^+} < 2$, and over $D^-$ it is $-s_{D^-} < 2$. So over $D$ it is less than $4$.

Let $C$ be the sum of the $\lvert a_i \rvert$ with $i \in E$. Every finite set consists of a part of $E$ and a set $D$ as above. So the sums of absolute values are less than $M = C + 4$.

For $n = 1, 2, 3, \dots$ there are at most $nM$ indices $i$ with $\lvert a_i \rvert \ge \frac 1n$, since the sum of more than $nM$ such absolute values would be greater than $M$. If $a_i \ne 0$, then $\lvert a_i \rvert \ge \frac 1n$ for some $n$. So the set of all $i$ with $a_i \ne 0$ is a union of countably many finite sets, and it is countable.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sum without an order is the limit of all finite sums, and a larger finite set is a later stage.
- Real numbers have an unordered sum if and only if the finite sums of their absolute values are bounded.
- Then all but countably many of the numbers are zero.
- A series is one way through the finite sets. If the sums have a limit on one way, the net need not have one.
- The integral is a limit of a net as well. Its stages are tagged partitions, and the tags do not count when stages are compared.
:::

## Problems

:::write columns proof | Adding by columns
Let $a_{ik} \ge 0$ for all $i$ in a set $I$ and all $k$ in a set $K$. We say that $k$ numbers the columns and $i$ the rows. Suppose that for each $k$ the family of the $a_{ik}$ with $i$ in $I$ has the unordered sum $c_k$, and that the family of the $c_k$ has the unordered sum $s$.

1. Show that the family of *all* $a_{ik}$ has the unordered sum $s$.
2. Find the unordered sum of the numbers $\frac 1{k^i}$ for all pairs of whole numbers $i, k \ge 2$.
3. Take $a_{ik} = 1$ if $k = i$, $a_{ik} = -1$ if $k = i + 1$, and $0$ otherwise, for $i, k = 1, 2, 3, \dots$ Find the sum of each column, and add up these sums. Then do the same with the rows in place of the columns. What does this say about the first part?
+++ hint
For the first part, why are all finite sums at most $s$? And why do they come as near to $s$ as one likes?
+++ hint
For the second part, first keep $k$ fixed. Then use $\frac 1{k(k - 1)} = \frac 1{k - 1} - \frac 1k$.
+++
*First part.* A finite set of pairs lies in finitely many columns. In each column $k$ its terms have a sum of at most $c_k$, so all together have a sum of at most $s$, since no $c_k$ is negative. Let $\varepsilon > 0$. There is a finite set $E$ of columns, not empty unless $K$ is empty, with the sum of the $c_k$ over $E$ greater than $s - \frac \varepsilon 2$. If $E$ has $m$ columns, choose in each finitely many terms whose sum is greater than $c_k - \frac \varepsilon{2m}$. All these terms together have a sum greater than $s - \varepsilon$. So $s$ is the least number that is not smaller than any finite sum, and this is the unordered sum. (If $K$ is empty, all sums are $0$.)

*Second part.* For fixed $k$ the sum over $i = 2, 3, \dots$ is a geometric series, $\frac 1{k^2} \cdot \frac 1{1 - \frac 1k} = \frac 1{k(k - 1)}$. The sum of $\frac 1{k - 1} - \frac 1k$ for $k = 2, \dots, N$ is $1 - \frac 1N$. So by the first part the unordered sum is $1$.

*Third part.* The column $k = 1$ has the sum $1$, and every other column the sum $1 - 1 = 0$. So the columns give $1$. Every row has the sum $1 - 1 = 0$, so the rows give $0$. Without the condition $a_{ik} \ge 0$ the first part can fail. Indeed the finite sums of the absolute values are not bounded here, and there is no unordered sum.
:::

:::write jumps proof | How often can a rising function jump?
Let $f$ be a real function on the line with $f(s) \le f(t)$ whenever $s \le t$. For each $t$ let $j(t)$ be the greatest lower bound of all $f(v)$ with $v > t$, minus the least upper bound of all $f(u)$ with $u < t$. This is the height of the jump at $t$.

1. Show that $j(t) \ge 0$, and that $f$ is continuous at $t$ if $j(t) = 0$.
2. Let $a < b$. Show that the jumps at finitely many points between $a$ and $b$ have together at most the height $f(b) - f(a)$.
3. Show that $f$ is continuous at all but countably many points.
+++ hint
For the second part choose points between the jumps.
+++
*First part.* If $u < t < v$, then $f(u) \le f(t) \le f(v)$. So the least upper bound $l$ of the $f(u)$ and the greatest lower bound $r$ of the $f(v)$ satisfy $l \le f(t) \le r$, and $j(t) = r - l \ge 0$. If $j(t) = 0$, both are $f(t)$. For $\varepsilon > 0$ there are $u < t$ with $f(u) > f(t) - \varepsilon$ and $v > t$ with $f(v) < f(t) + \varepsilon$. Between $u$ and $v$ all values lie between $f(u)$ and $f(v)$, so they are nearer than $\varepsilon$ to $f(t)$.

*Second part.* Let $a < t_1 < \dots < t_m < b$. Choose $c_0 = a$, $c_m = b$, and for $k = 1, \dots, m - 1$ a point $c_k$ between $t_k$ and $t_{k + 1}$. Since $c_{k - 1} < t_k < c_k$, we have $j(t_k) \le f(c_k) - f(c_{k - 1})$. The sum of the right sides is $f(b) - f(a)$.

*Third part.* By the second part the finite sums of the numbers $j(t)$ with $-n < t < n$ are bounded, for each $n = 1, 2, 3, \dots$ So they have an unordered sum, and at most countably many of them are not $0$. A union of countably many countable sets is countable. So $j(t) = 0$ for all but countably many $t$, and there $f$ is continuous.
:::

:::write every-order proof | If every order works
Let $a_1, a_2, a_3, \dots$ be real numbers without an unordered sum. Show that one can put them into an order in which the partial sums are not bounded. What does this say about series that converge in every order?
+++ hint
The finite sums of the $\lvert a_n \rvert$ are not bounded. What does this say about the positive terms alone, or the negative ones alone?
+++ hint
Suppose that the positive terms alone have finite sums as large as one likes. When may the other terms come?
+++
The finite sums of the $\lvert a_n \rvert$ are not bounded. So the finite sums of the positive terms are not bounded, or those of the negative ones are not. Suppose the first; in the other case change all signs.

If one takes finitely many positive terms away, the finite sums of the remaining ones are still not bounded. So we can do this. Take positive terms, each time the first that has not been used, until the partial sum is greater than $1$. Then take the first term that is not positive and has not been used, if there is one. Take again positive terms until the partial sum is greater than $2$, then again one term that is not positive, and so on. In each round the first unused positive term is taken, if we agree to take at least one, and the first unused of the others. So every term comes in the end, exactly once. The partial sums exceed $1, 2, 3, \dots$, so they are not bounded.

So a series that converges in every order has terms with an unordered sum. It converges absolutely, and by what we know it has the same sum in every order. We did not assume that the sums agree. It follows as soon as each order gives *some* sum.
:::
