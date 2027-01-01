---
id: dev.top.mapping.ascoli.notes-in-a-grid
title: When must some functions of a sequence crowd together?
status: draft
commission: the reading "when-must-sequence-functions-have" of the inquiry "function-spaces" in docs/proposals/levels
mathematics: dev.top.mapping.ascoli.notes-in-a-grid/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Describe a function from $[0, 1]$ to $[0, 1]$ by a list of numbers, so well that two functions with the same list differ by less than $\frac15$ everywhere. How many different lists do you need?

Take only functions that are nowhere steeper than $1$, so that $|f(x) - f(y)| \le |x - y|$. Write down the first digit after the point of $f(0), f(\frac1{10}), \dots, f(1)$, and $10$ for the value $1$. The first number has eleven possibilities. Each later one differs from the one before by at most $1$. So there are at most $11 \cdot 3^{10} = 649539$ lists.

::live top-mapping/notes

This is a large number, and still it is finite. *Infinitely many functions, and finitely many lists.* Now give up the condition on the steepness. Look at the functions $\frac12 \bigl( 1 + \sin(2^j \pi x) \bigr)$ with $j = 0, 1, 2, \dots$ For any $i < j$ take $x = \frac1{2^{i+1}}$. There the sine with the number $i$ is $1$, and the one with the number $j$ is $0$. So any two of these functions differ by $\frac12$ somewhere, and no finite number of lists is enough.

:::write guess line | Who must crowd together?
Let an endless sequence of continuous functions from $[0, 1]$ to $[0, 1]$ be given. Which common property would force some of them to crowd together, that is, force a subsequence to converge uniformly?
:::

## Why the list is good enough

Return to two functions $f$ and $g$ that are nowhere steeper than $1$, and let them have the same list. At each of the eleven places they differ by less than $\frac1{10}$. Each $x$ is at most $\frac1{20}$ away from one of the eleven places, and on this short way neither function can move by more than $\frac1{20}$. So they differ at $x$ by less than $\frac1{20} + \frac1{10} + \frac1{20} = \frac15$.

Remember the [three terms][^three]: *from $x$ to a chosen place, from one function to the other at this place, and back to $x$.* The middle term needs finitely many places. The outer ones need something that all the functions have in common.

[^three]: ![three]
  From the value $f(x)$ along $f$ to a noted place $p$, across to $g$, and along $g$ back to $x$.

## A subsequence that converges at many places

Let $f_1, f_2, \dots$ be continuous functions from $[0, 1]$ to $[0, 1]$. At a single place $p$ the values are a sequence in $[0, 1]$, so some subsequence of the functions converges at $p$. A part of this subsequence converges at a second place, a part of this part at a third place, and so on. Take the first function of the first subsequence, the second one of the second, the third of the third. [This diagonal sequence][^diagonal] converges at all chosen places, and they may be *infinitely many*, as long as they can be written in a list.

[^diagonal]: From its $i$th member on, it is a part of the $i$th subsequence. Hence it converges at the $i$th place.

So choose all numbers $\frac m{2^i}$ between $0$ and $1$. They come as near to each $x$ as one likes.

:::pause no
Are we done? Try it with $\frac12 \bigl( 1 + \sin(2^j \pi x) \bigr)$ for $j = 0, 1, 2, \dots$ At which of the numbers $\frac m{2^i}$ does this sequence converge, without any choice? And at $\frac13$?
+++
No, we are not done. The sequence converges at all numbers $\frac m{2^i}$. For $j \ge i$ the number $2^j \cdot \frac m{2^i}$ is whole, so the sine is $0$ and the value is $\frac12$. But at $\frac13$ the values from $j = 1$ on are alternately $\frac12 + \frac{\sqrt3}4$ and $\frac12 - \frac{\sqrt3}4$, about $0.933$ and $0.067$. *The step from the chosen places to their neighbours fails.* Each single function is continuous. But as near to $\frac13$ as one likes there is a number $\frac m{2^i}$, where all late functions are $\frac12$, and at $\frac13$ itself all of them from $j = 1$ on are more than $0.4$ away from $\frac12$.
:::

So the diagonal is right, and one hypothesis is missing. It is the one that the outer terms need.

## One margin for all functions

Let $K$ be a space of places, $Y$ a space with a distance $d$, and $F$ a set of maps from $K$ to $Y$. A *common margin* at the place $x$ for the error $\varepsilon > 0$ is an open set $U$ around $x$ such that

$$d(f(y), f(x)) < \varepsilon \quad \text{for all } y \in U \text{ and all } f \in F.$$

The set $U$ may depend on $x$ and on $\varepsilon$, but not on $f$. If there is a common margin at each place for each error, the set $F$ is called *equicontinuous*.

If a map is [uniformly continuous](/read/dev.top.finite.induction.one-margin-for-all), one radius serves for this map and all *places*, for a given error. So the balls around all places can be taken with the same radius. Here the place is fixed, and one neighbourhood serves for all *maps*.

::live top-mapping/margin

:::pause
Suppose that all functions of $F$ are differentiable on $[0, 1]$, with derivatives between $-7$ and $7$. Find a common margin. Is a bound for the derivatives necessary?
+++
By the mean value theorem $|f(y) - f(x)| \le 7 |y - x|$, so all $y$ with $|y - x| < \frac\varepsilon7$ will do. It is not necessary. The functions $\sqrt{x + \frac1k}$ have derivatives as large as one likes near $0$, and still $|f(y) - f(x)| \le \sqrt{|y - x|}$ for all of them.
:::

Now let $K$ be a nonempty compact *metric* space, let the values lie in $\mathbb R^n$, and let the functions have a common margin at each place. Then for each $\varepsilon$ there is even one $\delta$ that serves for all places. The proof is [the one for a single function](/read/dev.top.finite.induction.one-margin-for-all), with the common margins in the place of its own ones. So if the places $x$ and $y$ have a distance less than $\delta$, then $|f(x) - f(y)| < \varepsilon$ for all $f$ in $F$. Take finitely many places such that each $x$ is closer than $\delta$ to one of them. Do this for $\varepsilon = 1, \frac12, \frac13, \dots$ and write all these places in one list. If the values at each place are bounded, the diagonal gives a subsequence $g_1, g_2, \dots$ that converges at each place of the list. Let $\varepsilon$ be one of these errors. At the finitely many places that belong to it we have $|g_k(p) - g_m(p)| < \varepsilon$ for all large $k$ and $m$. For any $x$ take such a $p$ near it. *Here are the three terms again:*

$$\begin{aligned} |g_k(x) - g_m(x)| &\le |g_k(x) - g_k(p)| + |g_k(p) - g_m(p)| \\ &\quad + |g_m(p) - g_m(x)| < 3 \varepsilon. \end{aligned}$$

So the $g_k$ come close to each other uniformly, and [they have a continuous limit](/read/dev.ana.contract.picard.one-future).

:::atom ana.contract.arzela-ascoli | Arzelà and Ascoli
Let $K$ be a nonempty compact metric space, and let $f_1, f_2, \dots$ be functions from $K$ to $\mathbb R^n$. Suppose that all their values lie in one ball, and that for each $\varepsilon > 0$ there is a $\delta > 0$ such that $|f_k(x) - f_k(y)| \le \varepsilon$ for all $k$ and all $x, y$ with $d(x, y) < \delta$. Then a subsequence converges uniformly to a continuous function.
:::

:::recall guess
That the functions are continuous and stay between $0$ and $1$ is not enough, as the sines show. It is enough that they hesitate *together*: one margin at each place and for each error that serves for all of them. A single sequence can have a uniformly convergent subsequence without this. For example, let every second function be $0$, and let the others be $x, x^2, x^3, \dots$ The zeros converge, but there is no common margin at $1$: all powers are $1$ there, and at each $y < 1$ the late ones are less than $\frac12$. But if *every* sequence chosen from a set of functions is to have one, the common margins are necessary, as we shall see now.
:::

::drills common-margin

## Is it necessary?

A common margin is a strong demand. Perhaps there are sets without it in which *each* sequence has a uniformly convergent subsequence? There are none.

Let $K$ be a nonempty compact space and $Y$ a metric space. As the distance of two maps in $C(K, Y)$ take the greatest distance $d(f(x), g(x))$ of their values. Let $F$ be a set of such maps in which each sequence has a subsequence that converges uniformly. Its limit is continuous, but it may lie outside $F$. So let $\Phi$ be the closure of $F$ in $C(K, Y)$.

*This closure is compact.* For a sequence $g_1, g_2, \dots$ in $\Phi$ choose $f_n$ in $F$ at a distance less than $\frac1n$ from $g_n$. Some subsequence of the $f_n$ converges, and the $g_n$ with the same numbers have the same limit, which lies in $\Phi$. A metric space in which each sequence has a convergent subsequence is compact.

Now let $x$ be a place. We look for a neighbourhood of $x$ that serves for all $f \in \Phi$. If a [picture changes continuously](/read/dev.top.mapping.compact-films.bright-ridge), each time has a neighbourhood that serves for all places. *Here is the same argument with the roles exchanged.* The maps are now the parameters, and there is a compact set of them. The value $f(y)$ is continuous in $y$ and $f$ together. So the set of all pairs $(y, f)$ with $d(f(y), f(x)) < \varepsilon$ is open, and it contains $\lbrace x \rbrace \times \Phi$. By [the tube lemma](/read/dev.top.tube.projection.light-from-above) it contains $U \times \Phi$ for an open set $U$ around $x$. That is a common margin for $\Phi$, and so for $F$.

:::pause
What does compactness of $\Phi$ say about the values $f(x)$ at one place $x$?
+++
The map $f \mapsto f(x)$ is continuous, so these values form a compact subset of $Y$. In $\mathbb R^n$ this means closed and bounded.
:::

:::atom top.mapping.ascoli | Which sets of maps have a compact closure?
Let $K$ be a nonempty compact space and $Y$ a metric space, let $C(K, Y)$ have the greatest distance, and let $F$ be a subset of it. The closure of $F$ in $C(K, Y)$ is compact if and only if the following two conditions hold.

- At each place of $K$ and for each error the maps of $F$ have a common margin.
- For each place $x$ the values $f(x)$ with $f \in F$ lie in a compact subset of $Y$.

Then each sequence in $F$ has a subsequence that converges uniformly to a continuous map.
:::

## Without choosing one after the other

In this theorem $K$ need not have a distance. The diagonal still works. For each of the errors $1, \frac12, \frac13, \dots$ finitely many common margins cover $K$, and we write their places in one list. At each of them the values lie in a compact set, so the diagonal converges there. The three terms show again that its members come close to each other uniformly. Only the last step is new, since $Y$ may have gaps. At each place $x$ the values lie in a compact set, and so they converge to a point of it. The limit is approached uniformly, hence it is continuous. But there is also a proof that chooses nothing one after the other.

For each place $x$ let $C_x$ be a compact set in $Y$ that contains all values $f(x)$ with $f \in F$. Regard a map as the collection of all its values. Then $F$ lies in the product of all the sets $C_x$, and [this product is compact](/read/dev.top.compact.tychonoff.shoes-and-socks). Let $G$ be the closure of $F$ *in the product*. It is compact, but for a poor topology, in which one sees finitely many places at a time.

*The common margin makes this topology a good one.* Let $U$ be a common margin of $F$ at $x$ for the error $\varepsilon$. For each fixed $y \in U$ the distance $d(g(y), g(x))$ depends continuously on the point $g$ of the product. For the values $g(x)$ and $g(y)$ are two coordinates of $g$, and coordinates are continuous. And by the triangle inequality a distance depends continuously on its two points. So the condition $d(g(y), g(x)) \le \varepsilon$ describes a closed set, and it passes from $F$ to its closure $G$. *It matters that $\le$ stands here, for $<$ can be lost in the limit.* If one starts with the error $\frac\varepsilon2$, one gets a common margin of $G$ for $\varepsilon$ with $<$. In particular the maps in $G$ are continuous. Now let $x_1, \dots, x_m$ be places whose margins for the error $\varepsilon$ cover $K$. If two maps of $G$ differ by less than $\varepsilon$ at these $m$ places, they differ by less than $3 \varepsilon$ everywhere. *The reason is once more the three terms.* So maps of $G$ that are near each other at suitable finitely many places are near for the greatest distance. The converse is clear. So on $G$ the poor topology and the one of the greatest distance are the same. Hence $G$ is compact for the greatest distance, and it contains the closure of $F$.

::proofs two-proofs

## What is each condition for?

*The values.* The constant functions $1, 2, 3, \dots$ have the best common margin one can wish for, and no subsequence converges.

*The places.* On the whole line let $f_k$ be a tent of height $1$ over the interval from $k - 1$ to $k + 1$. All of them are between $0$ and $1$ and nowhere steeper than $1$. But no subsequence converges uniformly, for $f_k$ and $f_m$ differ by $1$ somewhere if $k \ne m$. The line is not compact. The tents do converge uniformly on each bounded interval.

:::pause yes
Let $f_1, f_2, \dots$ be functions on the whole line with values between $0$ and $1$ and a common margin at each place. Is there always a subsequence that converges uniformly on each interval $[-r, r]$?
+++
Yes. Take a subsequence that converges uniformly on $[-1, 1]$, a part of it that does so on $[-2, 2]$, and so on, and then the diagonal. This is convergence in [the right topology on $C(\mathbb R, \mathbb R)$](/read/dev.top.mapping.wishes.turning-line).
:::

*Closed and bounded is not enough.* In $\mathbb R^n$ a set is compact if it is closed and bounded. In $C([0, 1], \mathbb R)$ the functions with $|f| \le 1$ form a closed bounded set, and the sines $\sin(2^j \pi x)$ lie in it. Any two of them have at least the distance $1$, by the places $\frac1{2^{i+1}}$ from the beginning. So no subsequence converges uniformly. *What is missing is not a bound, but a common margin.*

And what is a convergent subsequence good for? With it one can prove that something exists without first finding a formula for it, for example [a solution of a law of change](/read/dev.top.mapping.attempts.two-buckets).

::drills which-sets-crowd

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a compact space, functions with a common margin are nearly determined by their values at finitely many places. The reason is an estimate with three terms.
- If the values at each place stay in a compact set, the diagonal gives a subsequence that converges at a whole list of places. Take for this list the places of finitely many common margins that cover the space, for each of the errors $1, \frac12, \frac13, \dots$ Then the three terms carry the convergence to all places, uniformly.
- Let $K$ be nonempty and compact and $Y$ metric. A set of *continuous* maps has a compact closure in $C(K, Y)$ for the greatest distance exactly if at each place there is a common margin for each error and the values stay in a compact subset of $Y$.
- That the common margin is necessary follows from the tube lemma, with the maps as parameters.
- A closed and bounded set of functions need not be compact.
:::

## Problems

:::write memory proof | From memory
Let $f_1, f_2, \dots$ be functions from $[0, 1]$ to $[0, 1]$ with $|f_k(x) - f_k(y)| \le |x - y|$ for all $k$, $x$, $y$. Prove that a subsequence converges uniformly.
+++ hint
First at the numbers $\frac m{2^i}$. Then use three terms.
+++
Write all numbers $\frac m{2^i}$ in $[0, 1]$ in a list $p_1, p_2, \dots$ Bounded sequences of real numbers have convergent subsequences. So there is a subsequence that converges at $p_1$, a part of it that converges at $p_2$, and so on. Let $g_k$ be the $k$th member of the $k$th subsequence. From the $i$th member on, $g_1, g_2, \dots$ is a part of the $i$th subsequence. So it converges at each $p_i$.

Let $\varepsilon > 0$, and choose $i$ with $2^{-i} < \varepsilon$. There is $N$ with $|g_k(p) - g_m(p)| < \varepsilon$ for all $k, m \ge N$ and the finitely many $p = 0, \frac1{2^i}, \frac2{2^i}, \dots, 1$. For $x \in [0, 1]$ take such a $p$ with $|x - p| < \varepsilon$. Then
$$|g_k(x) - g_m(x)| \le |x - p| + |g_k(p) - g_m(p)| + |p - x| < 3 \varepsilon.$$
So for each $x$ the values $g_k(x)$ are a Cauchy sequence with a limit $g(x)$. For $m \to \infty$ we get $|g_k(x) - g(x)| \le 3 \varepsilon$ for all $x$ and all $k \ge N$. This is uniform convergence.
:::

:::write sines proof | Not even at every place
Let $h_j(x) = \sin(2^j \pi x)$ on $[0, 1]$. Show that no subsequence of $h_0, h_1, \dots$ converges at every point of $[0, 1]$. So here even convergence place by place cannot be had by choosing.
+++ hint
You may leave out more members. Then each function oscillates much faster than the one before.
+++ hint
Look for intervals $I_1 \supseteq I_2 \supseteq \dots$ on which the chosen functions are alternately at least $\frac12$ and at most $-\frac12$.
+++
If a subsequence converged at every point, each part of it would too. So we may assume that the members have the numbers $j_1 < j_2 < \dots$ with $j_1 \ge 1$ and $j_{i+1} \ge j_i + 3$. The function $h_j$ repeats itself after the length $2^{1-j}$. Let $T$ be this length, and look at a period $[mT, (m + 1)T]$ with a whole number $m$. There $h_j$ is at least $\frac12$ from $mT + \frac T{12}$ to $mT + \frac{5T}{12}$, and at most $-\frac12$ from $mT + \frac{7T}{12}$ to $mT + \frac{11T}{12}$. Each of these intervals has a third of the length $T$.

Let $I_1$ be a closed interval in $[0, 1]$ of the length $\frac13 \cdot 2^{1 - j_1}$ with $h_{j_1} \ge \frac12$. Suppose that $I_i$ is chosen, with the length $\frac13 \cdot 2^{1 - j_i}$. The period of the next function is at most $\frac18 \cdot 2^{1 - j_i}$. Two such periods are shorter than $I_i$, so $I_i$ contains a whole period of this kind. In it choose $I_{i+1}$ of a third of the period, such that $h_{j_{i+1}}$ is at least $\frac12$ there if $i + 1$ is odd, and at most $-\frac12$ if it is even.

Some $x$ lies in all the intervals. The values $h_{j_i}(x)$ are alternately at least $\frac12$ and at most $-\frac12$, so they do not converge.
:::

:::write integrals proof | An integral makes functions hesitate
Let $k$ be a continuous real function on the square $[0, 1] \times [0, 1]$. For a continuous $g$ on $[0, 1]$ let
$$(Tg)(x) = \int_0^1 k(x, s) \, g(s) \, ds.$$

(a) Let $g_1, g_2, \dots$ be continuous functions with $|g_i| \le 1$. They may oscillate as wildly as they like. Show that a subsequence of $Tg_1, Tg_2, \dots$ converges uniformly.

(b) Show that $T$ cannot be the identity, whatever $k$ is.

(c) Show the same as in (a) for $\int_0^x g_i(s) \, ds$ in the place of $Tg_i$.
+++ hint
The common margin has to come from $k$, for each $g_i$ is continuous, but the only estimate that holds for all of them is $|g_i| \le 1$. Use that $k$ is uniformly continuous.
+++
(a) The function $k$ is continuous on a compact square, so $|k| \le M$ for some $M$, and $k$ is uniformly continuous. Let $\varepsilon > 0$. There is $\delta > 0$ with $|k(x, s) - k(y, s)| \le \frac\varepsilon2$ for all $s$ if $|x - y| < \delta$. Then
$$|(Tg_i)(x) - (Tg_i)(y)| \le \int_0^1 |k(x, s) - k(y, s)| \, |g_i(s)| \, ds \le \frac\varepsilon2 < \varepsilon.$$
This margin does not depend on $i$. Moreover $|Tg_i| \le M$. The theorem of Arzelà and Ascoli gives the subsequence.

(b) If $T$ were the identity, each sequence of continuous functions with $|g_i| \le 1$ would have a uniformly convergent subsequence. The sines $\sin(2^i \pi x)$ have none, for any two of them differ by $1$ somewhere: for $i < j$ take $x = \frac1{2^{i+1}}$.

(c) Here $\left| \int_y^x g_i(s) \, ds \right| \le |x - y|$, and the absolute values are at most $1$. Use the theorem again.
:::
