---
id: dev.ana.operators.quotient.free-rides
title: What is the length of a vector if a subspace counts as zero?
status: draft
commission: the reading "what-if-subspace-counts-as-zero" of the inquiry "operators" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.operators.quotient.free-rides/checks/
mathematics: dev.ana.operators.quotient.free-rides/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

In a town trams run through every street that goes from south-west to north-east, more exactly in the direction $(2, 1)$, both ways. They cost nothing, and only walking is tiring. How far is it from the market at $(0, 0)$ to your house at $(1, 3)$?

On the map it is $\sqrt{10}$. But nobody walks this way. You take the tram to $(2, 1)$, and from there [you walk][^walk]. That is $\sqrt5$. Or can it be done with less? And how far is it if you may walk only along the grid, north, south, east and west?

[^walk]: ![walk]
  The dark line is the tram through the market. The pale lines are other trams. Round the house (green) a circle grows until it touches the line, and there you get off (ring). Below the same for walks along the grid: all points on the edge of the slanted square cost the same.

:::write guess line
And now suppose that the town has not two dimensions but infinitely many, and that very many rides are free. Can it happen that no ride leads from one place to another, and that still you get there with as little walking as you like? Guess in one line.
:::

Two places that are joined by a tram are the same place, if one counts only the walking. So we do what [the quotient of a vector space][^quotient] does: we count a subspace $U$, here the line of the tram, as zero. The town becomes a set of parallel lines, and these can be added and stretched. New is only the question of this page. *How long is such a line?*

[^quotient]: [The quotient](/read/dev.lin.spaces.quotient.make-it-zero) $V/U$. Its elements are the sets $x + U$ of all $x + u$ with $u$ in $U$, called *cosets* or *classes*. One calculates with representatives.

## The cheapest walk

We have a [vector space with a length][^norm] and a subspace $U$. To go from $0$ to the class of $x$, use all free rides that help. What remains to be walked is a vector $x - u$ with $u$ in $U$. So the length of the class ought to be the length of the shortest of these vectors:

$$\|x + U\| = \inf_{u \in U}\ \|x - u\| .$$

[^norm]: [A norm](/read/dev.ana.near.unit-ball.no-dents) $\|x\|$, and the distance $\|x - y\|$.

:::aloud
$x + U$ | x plus U
$\inf_{u \in U}\ \|x - u\|$ | the infimum, over all u in U, of the norm of x minus u
$V/U$ | V modulo U
:::

This is the distance of $x$ from $U$. We write *inf*, the greatest lower bound, because we do not know whether there is a shortest vector. That will matter.

For the house at $(1, 3)$ it depends on how one walks. Straight across, the shortest walk is $\sqrt5$. Along the grid the length of $(a, b)$ is $|a| + |b|$, and here it is best to get off at $(1, \tfrac12)$ and to go straight north, by $\tfrac52$. If one could walk in both directions at the same time, with the larger of $|a|$ and $|b|$ as length, $\tfrac53$ would be enough. (You can check all three in *One equation* below.)

::drills tram

::live ana-operators/tram

Is this a length for the classes? Let us look at the three laws.

If one stretches a class by a factor $t \ne 0$, all its vectors become $|t|$ times as long, and so does the shortest length. For $t = 0$ we get the class of $0$, with the length $0$. That is easy. Now the triangle inequality. Let two classes be given. We would like to take the shortest vector of each and add them. But perhaps there is no shortest one.

:::pause
Prove the triangle inequality anyway.
+++
Take vectors that are *nearly* as short as possible. Let $\varepsilon > 0$, and choose $x'$ in $x + U$ and $y'$ in $y + U$ with $\|x'\| < \|x + U\| + \varepsilon$ and $\|y'\| < \|y + U\| + \varepsilon$. The vector $x' + y'$ lies in the class of $x + y$, and
$$\begin{aligned}\|x + y + U\| &\le \|x' + y'\| \le \|x'\| + \|y'\| \\ &< \|x + U\| + \|y + U\| + 2\varepsilon .\end{aligned}$$
This holds for every $\varepsilon > 0$. So $\|x + y + U\| \le \|x + U\| + \|y + U\|$.
:::

There remains the law that nobody ever thinks of: only zero has the length $0$. Suppose that $\|x + U\| = 0$. Then there are $u_1, u_2, u_3, \dots$ in $U$ with $\|x - u_n\| \to 0$. So $x$ is a limit of points of $U$. For the tram this means that $x$ lies on the line. But in general?

We know [a subspace that comes close to every point][^flat]. Let $V$ be the polynomials, with the largest value of $|p(x)|$ for $0 \le x \le 1$ as length, and let $U$ be the ones that end flat, with the slope $0$ at $1$. To every polynomial there is one in $U$ within a hair's breadth. So *every* class has the length $0$. The rides from $0$ reach only the places in $U$. But from every other place you can walk to one of them, and there is no shortest walk: whatever you allow yourself, less will do.

[^flat]: [We found it](/read/dev.ana.operators.bounded.hairs-breadth) as the set of solutions of one linear equation, with a linear map that is not continuous.

So the third law asks for something: whatever is a limit of points of $U$ must lie in $U$. That is, $U$ must be [closed][^closed]. And if it is not? Then whoever wants to count $U$ as zero must count all its limits as zero as well.

[^closed]: [Closed](/read/dev.ana.near.nested.nowhere-to-meet) means that limits of points of the set belong to it.

## When the beginning does not matter

Two people compare endless lists of measurements, $x_1, x_2, x_3, \dots$ They agree that finitely many errors do not matter. When are two lists far apart for them?

Let $V$ be the space of all bounded lists of numbers, and let the length of a list be the least upper bound of the $|x_n|$. Let $U$ consist of the *finite* lists, those that have only $0$ from some place on. This is counted as zero.

:::pause
Take the list $1, \tfrac12, \tfrac13, \tfrac14, \dots$ How long is its class? And is the list counted as zero?
+++
The class has the length $0$. Subtract the finite list that agrees with it in the first $n$ places. What remains is $0, \dots, 0, \tfrac1{n + 1}, \tfrac1{n + 2}, \dots$, with the length $\tfrac1{n + 1}$. But it is not a finite list, and so its class is not the zero of $V/U$. So $U$ is not closed.
:::

The two must agree to more. If finitely many errors do not matter, then neither do errors that fade away. The class of every list with $x_n \to 0$ has the length $0$. And no others: if a finite list has a distance less than $\varepsilon$ from $x$, then $|x_n| < \varepsilon$ from some place on.

:::atom ana.operators.eg-null-sequences | Finite lists, and lists that fade away
In the space of all bounded lists, with the least upper bound of the $|x_n|$ as length, the lists with $x_n \to 0$ form a closed subspace. It is complete. The finite lists are dense in it, but they are not closed.
:::

So let now $U$ be the space of all lists with $x_n \to 0$. What is the length of a class? The first million entries say nothing, for they can be changed for nothing. A single large entry says nothing. What remains is [the greatest height][^fade] to which the sizes $|x_n|$ come back again and again, as closely as one likes. (It is called the *upper limit* of the $|x_n|$. You can prove this in the problem *What remains of a list*.)

::live ana-operators/tail

[^fade]: ![fade]
  A list with a wild beginning. The strip reaches equally far up and down from $0$, and this is the length of the class. The dots come back to its edges again and again.

If the list converges to a number $a$, its difference to $a, a, a, \dots$ fades away. So its class is the class of $a, a, a, \dots$, and the length is $|a|$. All that is left of the list is one number. *The limit is what remains of a convergent list if one counts as zero whatever fades away.*

::drills lists

## An old friend

Have we not done this before? When we [added the missing points][^wish] to a space, we first took the sequences that settle (the Cauchy sequences), and counted two of them as one point if the distance of their $n$th terms goes to $0$. If the space $V$ is a vector space with a length, this is a quotient. We divide the space of all sequences in $V$ that settle by the subspace of those that go to $0$. Such sequences are bounded, so let the length of a sequence be the least upper bound of the $\|x_n\|$. Then the length of a class is $\lim \|x_n\|$, for the same reason as with the lists: the beginning can be changed for nothing. And this is exactly how far the new point was from $0$.

[^wish]: [Let the wish be the point.](/read/dev.ana.near.completion.the-horizon) Every sequence that settles became a new point, and two of them could stand for the same one.

So the completion of a normed space is a quotient. And the real numbers? Take the fractions, and their sequences that settle, and count as zero those that go to $0$. Once more a quotient, this time [of a ring][^ring].

[^ring]: Sequences of fractions that settle can also be multiplied, and the product settles. If one of the two goes to $0$, so does the product. And sums of sequences that go to $0$ go to $0$. So what is counted as zero is an *ideal*, as [in every quotient of a ring](/read/dev.ring.quotient.kill.maps-out).

## Whoever does not see the difference

A linear map $T$ out of $V$ that sends all of $U$ to $0$ cannot tell apart the vectors of one class. So [it is a map on the classes][^maps], $\bar T(x + U) = T(x)$. Is it continuous, if $T$ is? And how large is its factor?

[^maps]: This is known [from the quotient without lengths](/read/dev.lin.spaces.quotient.make-it-zero). There is exactly one such map, and it is linear.

Let $C$ be a [factor][^factor] for $T$, so $\|T(x)\| \le C\,\|x\|$ for all $x$. The value $T(x)$ is the same for all vectors of the class. So we may use the bound for the shortest of them, or for one that is nearly the shortest. Hence $\|\bar T(x + U)\| \le C\,\|x + U\|$. The same factor will do.

[^factor]: [A linear map is continuous](/read/dev.ana.operators.bounded.hairs-breadth) exactly if there is such a number $C \ge 0$. The least one is the norm $\|T\|$.

:::atom ana.operators.quotient | A length for the quotient
Let $V$ and $W$ be normed spaces and $U$ a *closed* subspace of $V$.

- $\|x + U\| = \inf_{u \in U} \|x - u\|$ is a norm on $V/U$. The map $x \mapsto x + U$ does not make any vector longer.
- Let $T : V \to W$ be linear and bounded, with $T(u) = 0$ for all $u$ in $U$. There is exactly one linear map $\bar T : V/U \to W$ with $\bar T(x + U) = T(x)$ for all $x$. It is bounded, and $\|\bar T\| = \|T\|$.
- If $V$ is complete, so is $V/U$.
:::

:::pause
We have seen that $\bar T$ needs no larger factor than $T$. Why can it not do with a smaller one?
+++
If $C$ is a factor for $\bar T$, then $\|T(x)\| = \|\bar T(x + U)\| \le C\,\|x + U\| \le C\,\|x\|$. The class is not longer than $x$, because $x$ itself is one of its vectors. So $C$ is a factor for $T$ too.
:::

The third part is left. Sequences of classes that settle are hard to hold, because each class offers so many vectors. But we know [a better test][^test]. A space is complete if every series converges whose *lengths* have a finite sum. So let $\xi_1, \xi_2, \xi_3, \dots$ be classes with $\|\xi_1\| + \|\xi_2\| + \cdots$ finite. In each class $\xi_n$ choose a vector $x_n$ that is nearly as short as the class, longer by $\tfrac1{2^n}$ at most. Then the sum of the $\|x_n\|$ is finite too. The space $V$ is complete, so $x_1 + x_2 + x_3 + \cdots$ converges, say to $x$. And the map to the classes is linear and continuous. So $\xi_1 + \xi_2 + \xi_3 + \cdots$ converges to the class of $x$.

[^test]: [Short steps arrive.](/read/dev.ana.near.nested.nowhere-to-meet) In a complete space every series with $\|x_1\| + \|x_2\| + \cdots$ finite converges, and this happens only in complete spaces.

::proofs good-vectors

Three times the same step: we do not know whether a class has a shortest vector, so we take one that is nearly the shortest. An error of $\varepsilon$ costs nothing if it may be as small as we like. And if there are infinitely many errors, we give them $\tfrac12, \tfrac14, \tfrac18, \dots$ to share.

::drills classes

:::recall guess
Yes, if $U$ is not closed. Then $x$ is a limit of points of $U$ and does not lie in $U$. There are walks from $x$ to $U$ as short as you like, but none of the length $0$.
:::

:::write formula proof | One equation
Let $f$ be a linear map from $V$ to the real numbers, continuous and not $0$, and let $U$ be the set of the solutions of $f(x) = 0$.

1. Show that $\|x + U\| = \dfrac{|f(x)|}{\|f\|}$.
2. The tram line consists of the solutions of $a - 2b = 0$. Calculate the norm of $f(a, b) = a - 2b$ for the three ways of walking, and check the three lengths for the house at $(1, 3)$.
3. Let $f(x) \ne 0$. Show that the class of $x$ has a shortest vector if and only if there is a vector $y$ of length $1$ with $|f(y)| = \|f\|$.
+++ hint
All vectors $x - u$ of the class have the same value $f(x)$. How short can a vector with this value be?
+++
1. For $u$ in $U$ we have $|f(x)| = |f(x - u)| \le \|f\|\,\|x - u\|$. So no vector of the class is shorter than $\frac{|f(x)|}{\|f\|}$. Now let $\varepsilon > 0$ be smaller than $\|f\|$. There is a $y$ of length at most $1$ with $|f(y)| > \|f\| - \varepsilon$. The vector $\frac{f(x)}{f(y)}\,y$ has the value $f(x)$, so it lies in the class of $x$. It is not longer than $\frac{|f(x)|}{\|f\| - \varepsilon}$. With $\varepsilon \to 0$ we get the claim.
2. $|a - 2b|$ is at most $\sqrt5\,\sqrt{a^2 + b^2}$, with equality for $(1, -2)$. It is at most $2\,(|a| + |b|)$, with equality for $(0, 1)$. And it is at most $3$ times the larger of $|a|$ and $|b|$, with equality for $(1, -1)$. So the norms are $\sqrt5$, $2$ and $3$. At $(1, 3)$ the value is $-5$. This gives $\sqrt5$, $\tfrac52$ and $\tfrac53$.
3. If $x'$ is a shortest vector of the class, its length is $\frac{|f(x)|}{\|f\|}$, and $f(x') = f(x)$. So $y = \frac{x'}{\|x'\|}$ has the length $1$ and $|f(y)| = \|f\|$. Conversely, if there is such a $y$, then $\frac{f(x)}{f(y)}\,y$ lies in the class and has the least possible length.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The length of a class is the distance of its vectors from the subspace.
- This is a length only if the subspace is closed. Whoever wants a length must count the limits of $U$ as zero too.
- A class need not have a shortest vector. One that is nearly the shortest is enough.
- The limit is what remains of a convergent list if whatever fades away counts as zero.
- A map that does not see $U$ passes to the quotient, with the same factor.
:::

## Problems

:::write remains proof | What remains of a list
Let $V$ be the space of the bounded lists of real numbers, with the least upper bound of the $|x_n|$ as length, and let $U$ be the lists with $x_n \to 0$. Let $s_N$ be the least upper bound of $|x_{N+1}|, |x_{N+2}|, \dots$

1. Why do the numbers $s_1, s_2, s_3, \dots$ converge? Let $L$ be the limit. Show that $\|x + U\| = L$.
2. Show that the class of $x$ has a shortest vector.
3. Let $K$ be the space of all lists that converge. Show that $K/U$ is the real line: $x + U \mapsto \lim x_n$ matches its elements with the numbers one to one, respects sums and multiples, and keeps lengths.
+++ hint
For the second part cut off every entry that is too far from $0$.
+++
1. If $N$ grows, fewer numbers are looked at, so the $s_N$ do not rise. And they are at least $0$. Let $u$ be in $U$ and $\varepsilon > 0$. From some place on $|u_n| < \varepsilon$. So $\|x - u\| \ge s_N - \varepsilon \ge L - \varepsilon$ for a large $N$. Hence $\|x + U\| \ge L$. Conversely let $u$ agree with $x$ in the first $N$ places, and be $0$ after that. It lies in $U$, and $\|x - u\| = s_N$. This goes to $L$.
2. Let $y_n = x_n$ if $|x_n| \le L$, let $y_n = L$ if $x_n > L$, and $y_n = -L$ if $x_n < -L$. Then $|x_n - y_n|$ is $0$ or $|x_n| - L$. From some place on $|x_n| < L + \varepsilon$. So $x_n - y_n \to 0$, and $y$ lies in the class of $x$. Its length is at most $L$, and so it is $L$.
3. Two lists of $K$ have the same limit exactly if their difference goes to $0$. So the map is well defined and one to one. Every number $a$ is the limit of $a, a, a, \dots$ Limits respect sums and multiples. And if $x_n \to a$, then $|x_n| \to |a|$, so $L = |a|$.

([This solution, with more details](/atom/x.ana.operators.far-from-zero).)
:::

:::write shortest proof | A class without a shortest vector
Let $V$ be the space of the lists of real numbers with $x_n \to 0$. The length is the largest $|x_n|$. Let
$$f(x) = \frac{x_1}2 + \frac{x_2}4 + \frac{x_3}8 + \cdots .$$

1. Show that $f$ has the norm $1$, and that $|f(y)| < 1$ for every $y$ of length $1$.
2. Let $U$ be the solutions of $f(x) = 0$. How long is the class of $(1, 0, 0, \dots)$? Give a vector of this class that is longer than the class by less than $\tfrac1{1000}$.
3. Why can this not happen in the plane, whatever the length?
+++ hint
Use *One equation*. Which list of length $1$ would have $f(y) = 1$, and why is it not in $V$?
+++
1. $|f(x)| \le \left(\frac12 + \frac14 + \frac18 + \cdots\right)\|x\| = \|x\|$. The list with $N$ entries $1$ and then only $0$ has the length $1$ and the value $1 - \frac1{2^N}$. So the norm is $1$. If $y$ has the length $1$, then some entry $y_m$ has $|y_m| \le \tfrac12$, because $y_n \to 0$. So $|f(y)| \le 1 - \frac1{2^m} + \frac12 \cdot \frac1{2^m} < 1$.
2. The value is $\tfrac12$, so the class has the length $\tfrac12$. No vector of it is that short, by the first part and *One equation*. Take $N$ entries $c$ and then only $0$. The value is $c\left(1 - \frac1{2^N}\right)$, and it is $\tfrac12$ for $c = \frac{2^{N - 1}}{2^N - 1}$. For $N = 10$ this is $\frac{512}{1023}$, longer than $\tfrac12$ by $\frac1{2046}$.
3. In the plane a class is one point, a line or the whole plane. Take a sequence of vectors of the class whose lengths go to the greatest lower bound. It is bounded, so [a part of it converges][^plane]. In finite dimension every subspace is closed, and so is every class. So the limit belongs to the class. Its length is the limit of the lengths, so it is a shortest vector. (There may be several.)
:::

[^plane]: In finite dimension every bounded sequence [has a part that converges](/read/dev.ana.near.unit-ball.no-dents), for each length.
