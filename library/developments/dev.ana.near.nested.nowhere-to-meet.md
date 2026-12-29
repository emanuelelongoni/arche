---
id: dev.ana.near.nested.nowhere-to-meet
title: What if points come closer and closer, and there is nothing where they should meet?
status: draft
commission: the reading "what-is-complete" of the inquiry "nearness" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.near.nested.nowhere-to-meet/checks/
mathematics: dev.ana.near.nested.nowhere-to-meet/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You have a lamp with a dimmer. On the first evening you begin to turn at eight, and after half an hour the lamp is fully bright. On the second evening you also begin at eight, but you need only a third of an hour. Then a quarter, then a fifth, and so on. Each evening the light grows evenly from $0$ to $1$, and then it stays.

[Draw the curves][^ramps], from half past seven to half past eight. How different are two evenings? Take [the area between their curves][^area]. On the $m$th and the $n$th of them, with $m \ge n$, the light is the same except in the first $\tfrac1{n + 1}$ of an hour after eight. There the curves are at most $1$ apart. So the area is at most $\tfrac1{n + 1}$. The evenings become more and more alike.

[^ramps]: ![ramps]
  The brightness on the evenings $1$, $2$, $4$ and $11$. Shaded, the area between the first two.

[^area]: For continuous curves the area obeys the laws of a distance. It is never negative, and it is the same from $f$ to $g$ as from $g$ to $f$. At each moment $|f - g| \le |f - h| + |h - g|$, and so the areas obey the triangle inequality. And if the area is $0$, the curves are the same: where a continuous curve $|f - g|$ is positive, it is larger than some positive number for a little while, and there it encloses an area.

So where do they lead? There ought to be a last evening, which all the others approach.

:::write guess line
What does the curve of that evening look like? And could you turn a dimmer like that? Guess in one line.
:::

It is an evening with a *switch*: dark before eight, and bright [from then on][^at-eight]. But a dimmer has no switch. Its curves are *continuous*, and the curve of a switch is not. Among the curves that a dimmer can draw, the evenings come closer and closer to each other, and there is nothing where they should meet.

[^at-eight]: And at eight itself? Each evening is still dark at this moment. But the area does not notice a single moment, so for the area it makes no difference what we say. (Between the $n$th evening and the switch lies a triangle with the area $\tfrac1{2(n + 1)}$ of an hour. This goes to $0$.) If one allows curves with jumps, one has to count two curves as equal if they enclose no area.

Let us be careful, for perhaps some other continuous curve would do, one that we have not thought of. Suppose that the evenings converge to a continuous curve $f$. Before eight they are all dark, so the area between them and $f$ is at least the area under $|f|$ before eight. This area does not depend on the evening, and the whole area between the evenings and $f$ goes to $0$. So it is $0$. A continuous curve that encloses no area with the axis for half an hour lies on it all this time, so $f = 0$ before eight, and also *at* eight.

:::pause
And after eight? Finish the argument.
+++
Take a moment a little after eight, but before half past eight, say $a$, and look at the time from $a$ to half past eight. From some evening on, the lamp is fully bright all this time. So the area between $f$ and the height $1$ there is $0$, and $f = 1$ from $a$ to half past eight. This holds for every such $a$, as close to eight as we like. So $f$ is $0$ at eight and $1$ at every later moment. It jumps, and it is not continuous.
:::

::live ana-near/evening

## What ought to have a limit

A sequence whose terms come as close to each other as we like, [from some place on][^cauchy], is a *Cauchy sequence*. For short we say that it *settles*. It has done all that a sequence can do in order to converge. If it still does not converge, this is not the fault of the sequence. Something is missing in the space.

[^cauchy]: For each $\varepsilon > 0$ there is an $N$ such that $d(x_m, x_n) < \varepsilon$ for all $m, n \ge N$. [Whatever converges is a Cauchy sequence](/read/dev.ana.near.limits.distances-alone). The question is about the other direction.

:::atom top.baire.complete | Nothing is missing
A metric space $X$ is *complete* if every Cauchy sequence in $X$ converges to a point of $X$.
:::

You have already met three spaces with something missing.

| Space | A sequence that settles | What is missing |
|---|---|---|
| fractions, usual distance | [$1, \tfrac43, \tfrac75, \tfrac{24}{17}, \dots$][^root] | $\sqrt2$ |
| whole numbers, halving distance | $1,\ 1 + 4,\ 1 + 4 + 16,\ \dots$ | $-\tfrac13$ |
| continuous curves, area | the evenings | the switch |

[^root]: These are lower ends of the intervals on the page [What is missing between the fractions?](/read/dev.ana.line.supremum.the-missing-border). Each one comes from the one before: after $r$ comes $\tfrac{2r + 2}{r + 2}$. The square of the new number differs from $2$ by $\tfrac{2}{(r + 2)^2}$ times as much as $r^2$ does, which is less than half as much. So the squares go to $2$.

(For the second line: two whole numbers are close if [their difference can be halved many times][^halving].)

[^halving]: As on the page [What can be said with distances alone?](/read/dev.ana.near.limits.distances-alone) There we saw that three times such a sum, plus $1$, is a power of $4$. The fractions have this distance too, and $3$ cannot be halved. So the distance of the sum from $-\tfrac13$ is that of the power of $4$ from $0$, and it goes to $0$. The limit is $-\tfrac13$, and this is not a whole number.

But [the real line is complete](/read/dev.ana.line.equivalent-forms.six-promises). From it many other spaces will get their completeness.

::drills missing

## Three ways to tell somebody where it is

How do you lead somebody to a point that you cannot name? There are at least three ways.

- *Footprints.* You give them points, one after the other, and from some place on all of them are as close to each other as you like.
- *Fences.* You say: it is inside this fence. And inside this one, which lies in the first. And so on, and the fences become as small as you like. (The fence itself belongs to what it encloses.)
- *Steps.* You say: from here go so far in this direction, then so far in that one, and so on. All the steps together have a finite length.

For each of them one can ask whether there is always something at the place. We shall see that the three tests ask the same of a space. (For the third we take a space of vectors, where steps can be added.)

**Fences.** The *diameter* of a set is the least upper bound of the distances between its points, or $\infty$ if they have no bound. For the empty set we take $0$. A set is [closed][^closed] if it contains the limit of every sequence of its points that converges in the space.

[^closed]: This is the same as to say that every point outside has a ball around it that does not meet the set. For if every ball around $p$ meets the set, choose a point of the set closer to $p$ than $\tfrac1n$, for each $n$. These points converge to $p$. And a sequence that converges to $p$ comes into every ball around $p$.

:::atom ana.near.nested | A point inside all fences
A metric space $X$ is complete exactly if this holds: whenever $A_1 \supseteq A_2 \supseteq A_3 \supseteq \cdots$ are closed subsets of $X$, none of them empty, and their diameters go to $0$, some point lies in all of them.
:::

*From footprints to fences.* Let $X$ be complete, and let such sets be given. Leave a footprint inside each fence: choose $x_n$ in $A_n$. From the $N$th on all footprints are inside $A_N$, so they are no farther apart than its diameter. So they settle, and they converge to some $p$. And since $A_N$ is closed and contains all but finitely many of them, it contains $p$. This holds for each $N$.

*From fences to footprints.* Let the test with the fences be passed, and let $x_1, x_2, x_3, \dots$ be a Cauchy sequence. We must [put up fences][^tails].

:::pause
Which sets would you take, so that a point in all of them is the limit of the sequence?
+++
Let $A_n$ consist of $x_n, x_{n + 1}, x_{n + 2}, \dots$ and of all limits of sequences of these points. (This set is closed. For let every ball around $p$ contain a point of $A_n$. In the ball of half the radius there is a point $q$ of $A_n$, and within half the radius of $q$ there is one of the terms. So every ball around $p$ contains a term from the $n$th on, and $p$ is a limit of such terms.) Each $A_n$ lies in the one before, and none is empty. If the distances between the terms from the $n$th on are at most $\varepsilon$, then so are the distances in $A_n$: if $u_k \to u$ and $v_k \to v$, then $d(u_k, v_k) \to d(u, v)$. So the diameters go to $0$. If $p$ is in all $A_n$, then $x_n$ is no farther from $p$ than the diameter of $A_n$. So $x_n \to p$.
:::

[^tails]: ![tails]
  A sequence that has a limit, the light point. Each fence goes round all terms from some place on, and round the limit. In general we do not know yet whether there is a limit, and we look for a point inside all fences.

On the line we did not need the condition that the fences become small. *Any* intervals with both their ends that lie inside each other have a common point. Can the condition be spared in general, if the diameters are at least finite?

:::atom ana.near.false-nested | Is it enough that the sets are closed and bounded?
Let $X$ be a complete metric space, and let $A_1 \supseteq A_2 \supseteq A_3 \supseteq \cdots$ be closed subsets of $X$, none of them empty, each with a finite diameter. Then some point lies in all of them.
:::

No. Take infinitely many points $1, 2, 3, \dots$ and say that any two different ones have the distance $1$. This is a complete space: from some place on, the terms of a Cauchy sequence are less than $1$ apart, so they are all the same point. For the same reason every set is closed. Let $A_n$ consist of $n$ and all later points. Each $A_n$ has the diameter $1$. But the point $5$ is not in $A_6$, and in the same way each point is left out by some fence.

::drills fences

**Steps.** Now the points are vectors with [a length][^norm]. There a step can be made from any place, and it has the same length everywhere. A series $v_1 + v_2 + v_3 + \cdots$ converges to $s$ if its partial sums do.

[^norm]: A vector space with a [norm](/read/dev.ana.near.unit-ball.no-dents) $\|v\|$. The distance of $v$ and $w$ is $\|v - w\|$.

:::atom ana.near.absolute-series | Short steps arrive
A normed space is complete exactly if this holds: whenever the lengths $\|v_1\| + \|v_2\| + \|v_3\| + \cdots$ have a finite sum, the series $v_1 + v_2 + v_3 + \cdots$ converges.
:::

If the space is complete, look at the partial sums. For $m \ge n$ the distance from the $n$th to the $m$th is at most the sum of the lengths of the steps between them, $\|v_{n + 1}\| + \cdots + \|v_m\|$. If the lengths have a finite sum, this is as small as we like for large $n$, whatever $m$ is. So the partial sums settle, and they converge.

Now suppose that short steps always arrive, and let $x_1, x_2, x_3, \dots$ be a Cauchy sequence. Its steps $x_{n + 1} - x_n$ go to $0$. But their lengths need not have a finite sum. The sequence may walk to and fro, by $1, \tfrac12, \tfrac13, \tfrac14, \dots$, and [come to rest nevertheless][^hesitate].

[^hesitate]: ![hesitate]
  To the right by $1$, back by $\tfrac12$, to the right by $\tfrac13$, and so on. All steps together are infinitely long, for the steps from the $3$rd to the $4$th, from the $5$th to the $8$th, from the $9$th to the $16$th and so on have together at least the length $\tfrac12$ each time. But the places after an odd number of steps move only to the left, those after an even number only to the right, and their distance goes to $0$. So the walk comes to rest between them, at the upright line.

:::pause
What can one do so that the lengths of the steps have a finite sum?
+++
*Skip.* Choose a place $n_1$ from which on all terms are closer than $\tfrac12$ to each other. Then a later place $n_2$ from which on they are closer than $\tfrac14$, then $n_3$ with $\tfrac18$, and so on. The steps from $x_{n_1}$ to $x_{n_2}$, to $x_{n_3}$ and so on are shorter than $\tfrac12, \tfrac14, \tfrac18, \dots$ All together they are not longer than $1$. So the series of these steps converges. Add $x_{n_1}$ to its partial sums. This gives $x_{n_2}, x_{n_3}, \dots$, and so this sequence converges too. And [if a subsequence of a Cauchy sequence converges, all of it does](/read/dev.ana.near.limits.distances-alone).
:::

This is why one likes this test: to prove that a space is complete, it is enough to look at sequences that hurry, that is, whose steps have a finite total length.

::drills steps

## Complete or closed?

A subset of a space is a space itself, with the same distances. When is it complete?

Whether a sequence settles can be seen from the distances between its terms. Nobody has to look at the space around them. Only the limit may lie outside. So for a subset $A$ of a complete space the question is only whether limits can escape from $A$.

:::atom ana.near.closed | Complete inside, closed from outside
Let $A$ be a subset of a metric space $X$. If $A$ is complete, then $A$ is closed in $X$. If $X$ is complete and $A$ is closed in $X$, then $A$ is complete.
:::

For the first sentence $X$ need not be complete. If points of $A$ converge in $X$ to a point $p$, they settle, so they have a limit in $A$. There is only one limit, so $p$ is in $A$. For the second one take a sequence in $A$ that settles. It has a limit in $X$, because $X$ is complete, and the limit is in $A$, because $A$ is closed.

The two words are not the same. *Closed* is a relation: a set is closed *in* something. Every space is closed in itself, the fractions too. *Complete* is a property that a space has on its own, with its distances. A complete space is closed in every larger one that has the same distances between its points.

::drills inside

## No gap in the wall

[We have seen][^pile] that all lengths on $\mathbb R^n$ agree about limits. The heart of the matter was one inequality. If $b_1, \dots, b_n$ is a basis, then there is a $c > 0$ with

$$c\,(|t_1| + \cdots + |t_n|) \le \|t_1b_1 + \cdots + t_nb_n\| .$$

A short vector has small coordinates. The proof took vectors whose coordinates have the absolute sum $1$ and let them pile up somewhere. Here is another proof. It lets nothing pile up. It uses only that the numbers are complete, and it *shows* what the size of the coordinate $t_i$ is.

[^pile]: On the page [When does a distance come from a length?](/read/dev.ana.near.unit-ball.no-dents), for all vector spaces over the real numbers with a finite basis.

Think of a room. How far is a point from the floor, that is, how small can its distances from the points of the floor become? [The height tells it][^wall]. The third basis vector $b_3$ has some distance $\delta$ from the floor, which is spanned by $b_1$ and $b_2$. The point $t_1b_1 + t_2b_2 + t_3b_3$ is $|t_3|$ times as far. A shift along the floor changes nothing. If $t_3 = 0$, the point lies on the floor. Otherwise multiply everything by $t_3$. The floor stays the floor, and all distances become $|t_3|$ times as large. The length of the vector is at least its distance from the floor, because the floor contains $0$. So

$$|t_3|\,\delta \le \|t_1b_1 + t_2b_2 + t_3b_3\| .$$

[^wall]: ![wall]
  In the plane: the lines parallel to $b_1$, at the coordinates $t_2 = 1, 2, 3$. The distance from the line through $b_1$ is $|t_2|\,\delta$.

This works for every length, not only for the usual one. But it helps only if *$\delta$ is not $0$.* The vector $b_3$ does not lie on the floor. But could there be points of the floor as close to it as we like?

:::pause
What must we know about the floor, so that this is impossible? And how can we know it?
+++
We must know that the floor is *closed*. Then there is a ball around $b_3$ that does not meet the floor, and $\delta$ is at least its radius. And the floor is closed if it is *complete*. It has one basis vector less than the room. So we can go up from dimension to dimension: first show that a line is complete, then a plane, then a room.
:::

And here is the way up. Suppose that all spaces with $n - 1$ basis vectors are complete, for every norm. In a space with $n \ge 1$ basis vectors each $b_i$ has a wall opposite to it, spanned by the others. The wall is complete, so it is closed. So $b_i$ has a distance $\delta_i > 0$ from it, and $|t_i| \le \tfrac1{\delta_i}\|v\|$ for all $v = t_1b_1 + \cdots + t_nb_n$. Add these $n$ inequalities. This gives the inequality above, with $\tfrac1c = \tfrac1{\delta_1} + \cdots + \tfrac1{\delta_n}$. If vectors settle, use it for the differences of late ones: each of the coordinates settles too. These are numbers, so they converge. And if the coordinates of a vector are small, so is the vector, for $\|v\| \le |t_1|\,\|b_1\| + \cdots + |t_n|\,\|b_n\|$. Use this for the difference to the vector whose coordinates are the limits. So the vectors converge too, and the space with $n$ basis vectors is complete. (The beginning is the space with no basis vector. It has one point.)

:::atom ana.near.finite-dimension | In finite dimension nothing is missing
Let $V$ be a real vector space with a finite basis and a norm. Then $V$ is complete. And a sequence in $V$ converges exactly if each of its coordinates converges.
:::

::proofs two-ways

Both proofs carry the same roof on the same pillar, the inequality. But they stand on different ground. The first needs that every bounded sequence of numbers has a convergent subsequence, that is, that bounded numbers pile up. The second needs only that numbers which settle converge. For the real numbers [both are true][^both]. There are [other systems of numbers][^cp] with a size, for which the first fails and the second holds, and there only the second proof works.

[^cp]: One of them begins with [another size of fractions](/atom/nt.padic.absolute-value), the one for $p = 2$. There $\tfrac{4^n}3$ has the size $\tfrac1{4^n}$, as for the halving distance. Add what is missing, then all roots of polynomials, to which the size can be extended, and then again what is missing. We only mention this. In the result there is for each $k \ge 1$ a number $z_k$ for which $3^k$ is the first power that gives $1$. All these $z_k$ have the size $1$, and any two of them have the distance $1$ from each other. (For let $a \ne 1$ be the quotient of two of them. It has the size $1$, and $a^q = 1$ for a power $q$ of $3$. Then $1 + a + \cdots + a^{q - 1} = 0$, so $-q$ is the sum of all $a^i - 1$. Each of these is a multiple of $a - 1$ and has at most the size of $a - 1$, and a sum is never larger than its largest term. But $q$ is odd and has the size $1$.) So no subsequence settles, and they do not pile up.

[^both]: In an ordered field without infinitely large numbers, with the usual absolute value, each follows from the other. They are two of [the six promises](/read/dev.ana.line.equivalent-forms.six-promises).

With infinitely many basis vectors the way up never comes to an end. The continuous functions on an hour, with real numbers as values and with the area under $|f|$ as the length of $f$, show what can happen. There the evenings settle without a limit. So this space has no finite basis.

::drills walls

## Same limits, other gaps

Completeness speaks of limits. So one may think: if two distances agree about all limits, then both spaces are complete, or neither.

:::atom ana.near.false-same-limits | Do the limits decide?
Let $d$ and $d'$ be two distances on a set $X$ for which the same sequences converge to the same points. If $X$ is complete for $d$, then $X$ is complete for $d'$.
:::

[Draw the whole line on a finite strip][^squeeze]: put the number $x$ at the place $h(x) = \frac x{1 + |x|}$, between $-1$ and $1$. The number $1$ stands at $\tfrac12$, the number $9$ at $\tfrac9{10}$, the number $-99$ at $-\tfrac{99}{100}$. Larger numbers stand farther to the right, for $h$ is strictly increasing. So different numbers have different places, and we can measure on the strip: let $d'(x, y) = |h(x) - h(y)|$.

[^squeeze]: ![squeeze]
  The whole line on a strip, with the numbers $0$, $\pm1$, $\pm2$ and so on. Both ends of the strip are empty.

:::pause
Which sequences converge for $d'$ and not for the usual distance? Which settle for $d'$ and not for the usual distance?
+++
None converges for one and not for the other. The map $h$ and the way back, $u \mapsto \frac u{1 - |u|}$, are both continuous, so $x_n \to x$ holds exactly if $h(x_n) \to h(x)$.

But $1, 2, 3, \dots$ settles for $d'$. On the strip these numbers crowd at the right end, and no number stands there. The new ones are exactly the sequences that run off to one end, beyond every number. If a sequence does this, the numbers $h(x_n)$ go to $1$ or to $-1$, so it settles for $d'$. But it has no bound, so it does not settle as usual. Conversely, if $x_1, x_2, \dots$ settles for $d'$, then the numbers $h(x_n)$ have a limit $u$ on the line, from $-1$ to $1$. If $u$ lies strictly between, the way back shows that the $x_n$ converge as usual. If $u = 1$, then for each number $M$ we have $h(x_n) > h(M)$ from some place on, and so $x_n > M$. It is the same at the other end. (The sequence $-1, 2, -3, 4, \dots$ leaves every bounded part of the line, but it does not settle for $d'$.)
:::

So the limits do not tell which sequences *ought* to have a limit. The distance tells it. A space is complete or not *for a distance*.

::drills strip

And the evenings? They settle if you measure the area. If you measure the *largest gap* between two curves, they do not settle at all. For take the moment of some evening at which the light has grown to $\tfrac12$. On all evenings that are at least twice as quick, it is $1$ at that moment. So the gap is at least $\tfrac12$. And for the largest gap nothing is missing among the continuous curves. (You can prove this in the first problem.)

::live ana-near/evening show=gap

:::recall guess
Is the curve that you guessed a limit of the evenings if one measures the largest gap (or the least upper bound of the gaps, if none is the largest)? And if one measures the area and may use curves with jumps?
:::

With completeness one can *make* something by approximation, without having it beforehand: whatever settles has a limit. In a complete space with at least one point, a map of the space into itself that shortens all distances at least by one common factor below $1$ [leads to its fixed point](/read/dev.ana.contract.banach.repeating-a-step) in this way, from wherever one begins, and many laws of change [lead to their solution](/read/dev.ana.contract.picard.one-future).

:::note
*From memory.* First the proof, without looking back. Then take away one condition after the other, and see what breaks.
:::

:::write whole-proof proof | A point inside all fences
Let $X$ be a complete metric space, and let $A_1 \supseteq A_2 \supseteq A_3 \supseteq \cdots$ be closed subsets, none of them empty, whose diameters go to $0$. Prove that exactly one point lies in all $A_n$. Then show that no condition can be spared: for each of the five, find sets for which only this one fails, and no point lies in all of them.
+++ hint
The conditions: the space is complete, the sets lie inside each other, they are closed, they are not empty, and their diameters go to $0$.
+++
Choose $x_n$ in $A_n$. This is possible because the sets are *not empty*. Let $\varepsilon > 0$. Since the *diameters go to $0$*, there is an $N$ such that the diameter of $A_N$ is less than $\varepsilon$. For $m, n \ge N$ the points $x_m$ and $x_n$ are in $A_N$, because the sets lie *inside each other*. So $d(x_m, x_n) < \varepsilon$. The sequence settles, and since $X$ is *complete*, it converges to a point $p$.

For each $N$ all $x_n$ with $n \ge N$ are in $A_N$. Since $A_N$ is *closed*, $p$ is in $A_N$.

If $q$ is also in all $A_n$, then $d(p, q)$ is at most the diameter of each $A_n$. These go to $0$, so $d(p, q) = 0$ and $p = q$.

Now the examples. Without *complete*: among the fractions, those with $|x - \sqrt2| \le \tfrac1n$. The others are on the real line. Without *inside each other*: $A_n = \{n\}$. The diameters are $0$. Without *closed*: the $x$ with $0 < x < \tfrac1n$. Sequences in them can go to $0$, and $0$ is in none of them. And each $x > 0$ is left out by some $A_n$. Without *not empty*: all $A_n$ empty. The empty set is closed and has the diameter $0$. Without *diameters go to $0$*: the $x$ with $x \ge n$. The diameters are infinite, and each number is left out by some $A_n$. The sets of fractions are closed among the fractions, because the condition $|x - \sqrt2| \le \tfrac1n$ passes to limits, and their diameters are at most $\tfrac2n$. A common point $x$ would have $|x - \sqrt2| \le \tfrac1n$ for all $n$, so it would be $\sqrt2$. None of these sets is empty, since there are fractions as close to $\sqrt2$ as we like.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a sequence settles and does not converge, the space has a gap, and the sequence points at it.
- Footprints, fences, steps: three ways to point at a place. If one of them always finds something, so do the others (we have seen it for steps in a space of vectors).
- To see that a space is complete, look at sequences that hurry. In a Cauchy sequence one can always skip until it does.
- Complete is what a space is by itself. Closed is how it lies in another one.
- The size of a coordinate says how far one is from a wall. It is under control because the wall is closed. And the wall is closed because it is complete, as every space over the real numbers with a finite basis.
- Always say for which distance.
:::

What if something is missing? Can one add it, as the switch to the dimmers, and is there only one way to do so? This is the next question.

## Problems

:::write height proof | Measured by the largest gap
Let the distance of two continuous functions $f$ and $g$ with real values, for $0 \le x \le 1$, be the largest value of $|f(x) - g(x)|$. (There is one, because this is a continuous function on an interval with both its ends. And this is a distance: the triangle inequality holds at each single $x$, and so for the largest values.) Show that this space is complete.
+++ hint
First find the limit at each single $x$.
+++ hint
To see that the limit is continuous at $p$, compare $f(x)$ with $f(p)$ by way of $f_n(x)$ and $f_n(p)$.
+++
Let $f_1, f_2, \dots$ be a Cauchy sequence. For each $x$ the numbers $f_n(x)$ settle, because $|f_m(x) - f_n(x)|$ is at most the distance of $f_m$ and $f_n$. The real line is complete, so they converge to a number $f(x)$.

Let $\varepsilon > 0$, and let $N$ be such that $|f_m(x) - f_n(x)| < \varepsilon$ for all $m, n \ge N$ and all $x$. Let $m$ grow. Then $|f(x) - f_n(x)| \le \varepsilon$ for all $n \ge N$ and *all* $x$.

Is $f$ continuous at $p$? Since $f_N$ is, $|f_N(x) - f_N(p)| < \varepsilon$ for all $x$ near enough to $p$. For these

$$\begin{aligned}|f(x) - f(p)| \le{}& |f(x) - f_N(x)| + |f_N(x) - f_N(p)| \\ &+ |f_N(p) - f(p)| < 3\varepsilon .\end{aligned}$$

So $f$ is a point of the space, and the distance of $f_n$ from $f$ is at most $\varepsilon$ for $n \ge N$. Since $\varepsilon$ and $3\varepsilon$ can be made as small as one likes, this is all we need. ([The step for the continuity, told for itself](/atom/ana.exchange.continuous).)
:::

:::write balls proof | Balls that do not shrink
In a real vector space $V$ with a norm and with at least one vector $v \ne 0$ let $B[a, r]$ be the set of all $x$ with $\|x - a\| \le r$, for $r > 0$.

1. Show: if $B[b, s]$ lies in $B[a, r]$, then $\|b - a\| \le r - s$.
2. Let $V$ be complete, and let $B[a_1, r_1] \supseteq B[a_2, r_2] \supseteq \cdots$. The radii need not go to $0$. Show that some point lies in all these balls.
3. Where does your argument for the first part fail in the metric space that has only the points $0$ and $1$, with the distance $1$ from each other?
+++ hint
Which point of the small ball is farthest from $a$?
+++
1. If $b \ne a$, let $u$ be the vector of length $1$ in the direction of $b - a$. If $b = a$, let $u$ be any vector of length $1$. The point $b + su$ is in the small ball, so also in the large one. Its distance from $a$ is $\|b - a\| + s$. So $\|b - a\| + s \le r$.
2. By the first part $r_1 \ge r_2 \ge \cdots > 0$. So the radii converge, and hence they settle. For $m \ge n$ we have $\|a_m - a_n\| \le r_n - r_m$. So the centres settle too. Let $a$ be their limit. From $\|a_m - a_n\| \le r_n$ for all $m \ge n$ we get $\|a - a_n\| \le r_n$. So $a$ is in all the balls.
3. There one cannot walk on from $b$, away from $a$. The ball round $0$ of radius $5$ and the ball round $0$ of radius $1$ are the same set. So the first lies in the second, but $0$ is not at most $1 - 5$. ([The same balls, with more explanations](/atom/x.ana.near.nested-balls).)
:::

:::write no-ends proof | A complete interval without ends
Let $I$ be the interval of all $u$ with $-1 < u < 1$. With the usual distance it is not complete. Find another distance on $I$, for which the same sequences converge to the same points, and for which $I$ is complete.
+++ hint
You have seen the line on a strip. Go back.
+++
Let $k(u) = \frac u{1 - |u|}$. This map takes $I$ to the whole line, one to one, and it is continuous, as is the way back, $h$. Let $d'(u, w) = |k(u) - k(w)|$. This is a distance: it is the usual distance of the images, and different points have different images.

It has the same limits: $u_n \to u$ in the usual sense exactly if $k(u_n) \to k(u)$.

If $u_1, u_2, \dots$ settles for $d'$, then the numbers $k(u_n)$ settle on the line. The line is complete, so they converge to some $x$. Then $u_n \to h(x)$ for $d'$. So nothing is missing. The two ends are still not there. But now the distance from $0$, which is $\tfrac{|u|}{1 - |u|}$, grows beyond every bound when $u$ comes near an end.
:::
