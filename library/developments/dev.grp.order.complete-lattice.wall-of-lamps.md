---
id: dev.grp.order.complete-lattice.wall-of-lamps
title: When does every set have a best bound?
status: draft
commission: the reading "best-bounds" of the inquiry "two-orders" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.grp.order.complete-lattice.wall-of-lamps/checks/
mathematics: dev.grp.order.complete-lattice.wall-of-lamps/mathematics.yaml
raised: 2026-12-27
assumes: []
---

On a wall there are infinitely many lamps, with the numbers $1, 2, 3, \dots$ Lamp $n$ flashes every $n$ seconds. At time $0$ all of them flash.

Switch on only lamp $4$ and lamp $6$. They flash together at the seconds $0, 12, 24, \dots$ [This is what lamp $12$ does][^flash] all alone.

Now switch on the lamps $1, 4, 9, 16, 25, \dots$, all the squares. When do they flash together again?

Never. At any second $t > 0$ there are squares larger than $t$, and the lamps with these numbers have not flashed since the beginning. No lamp on the wall does this. But let us add one, lamp $0$, which flashes at time $0$ and then never again.

[^flash]: ![flash]
  Lamp $4$, lamp $6$, and the moments at which both flash.

:::write guess line
Switch on any set of lamps you like, finitely or infinitely many. Is there always *one* lamp, from $0, 1, 2, 3, \dots$, that flashes exactly when they all flash? And what if you switch on no lamp at all? Guess.
:::

## Bounds

The flashes of lamp $b$ are among those of lamp $a$ exactly when $b$ is a multiple of $a$. So let us order the numbers $\mathbb{N} = \{0, 1, 2, \dots\}$ in this way: $a \le b$ shall mean that $a$ divides $b$. It is an [order][^order]. Here $1$ stands at the bottom, for it divides everything. And $0$ stands at the top, for $0 = a \cdot 0$ is a multiple of every $a$.

[^order]: In an *order* $x \le x$ always holds, from $x \le y$ and $y \le x$ follows $x = y$, and from $x \le y$ and $y \le z$ follows $x \le z$. Two elements need not be comparable: neither of $4$ and $6$ divides the other. An algebraist's word is *poset*, for partially ordered set.

:::atom grp.order.supremum | Best bounds
Let $S$ be a set of elements of an ordered set $P$. An element $u$ of $P$ is an *upper bound* of $S$ if $s \le u$ for every $s$ in $S$. If one of the upper bounds lies below all the others, it is the *supremum* of $S$, written $\bigvee S$.

A *lower bound* and the *infimum* $\bigwedge S$ are defined in the same way, with the order turned round.
:::

:::aloud
$\bigvee S$ | the supremum of S
$\bigwedge S$ | the infimum of S
:::

There is at most one supremum. For of two best upper bounds each would lie below the other, and then they are equal.

:::pause
Order the [divisors of $12$][^twelve] by divisibility. Which upper bounds has the set $\{2, 3\}$, and which lower bounds has $\{4, 6\}$? Find the supremum of the first and the infimum of the second.
+++
The upper bounds of $\{2, 3\}$ are $6$ and $12$, and $6$ divides $12$. So the supremum is $6$, the least common multiple. The lower bounds of $\{4, 6\}$ are $1$ and $2$, and the infimum is $2$, the greatest common divisor. "Best" does not speak about size here. It means that all the other common divisors divide it.
:::

[^twelve]: ![twelve]
  The divisors of $12$. A line leads up from a number to a multiple, with no other divisor of $12$ between them.

An upper bound of a set $S$ of lamps is a lamp that flashes only when all lamps of $S$ flash. The supremum is the busiest one among these. And it misses no common moment. If all lamps of $S$ flash at second $t$, then every number in $S$ divides $t$, so lamp $t$ itself is an upper bound. The supremum divides $t$, and so it flashes at $t$ too. *The lamp we look for is the supremum.*

::drills bounds

## No lamps at all

And if no lamp is on? This deserves a minute.

"All lamps that are on flash now." If no lamp is on, this is true at every second, for there is no lamp that could spoil it. So the lamp we look for is the one that flashes always, lamp $1$.

In general: *every* element $u$ is an upper bound of the empty set. For one would have to find an $s$ in $\varnothing$ with $s \not\le u$, and there is none. So the supremum of $\varnothing$ is the least of all elements, if there is one.

:::pause
And what is the infimum of $\varnothing$? What is the greatest common divisor of no numbers?
+++
Every element is a lower bound of $\varnothing$ as well. The infimum is the greatest of all elements, if there is one. In our order it is $0$.
:::

So in our order the infimum of the empty set lies *above* its supremum. This is not a mistake. The more elements a set has, the harder it is to be a bound. So with more elements the supremum can only move up or stay, and the infimum can only move down or stay. With no elements each stands at the opposite end.

::live grp-order/own-lamps

## One side is enough

:::atom grp.order.complete-lattice | Complete lattices
An ordered set $P$ is a *complete lattice* if every subset has a supremum and an infimum. The empty subset and the infinite ones are included.

If every subset of $P$ has an infimum, then $P$ is already a complete lattice.
:::

This is surprising. Somebody only promises best bounds from below, and one gets the best bounds from above for nothing. How? Let $S$ be a set. [Look at all its upper bounds][^above], and take the *infimum* of these.

[^above]: ![above]
  Below the set $S$, above the set $U$ of all its upper bounds. The lowest point of $U$ is the infimum of $U$.

:::pause
Let $U$ be the set of upper bounds of $S$, and let $m = \bigwedge U$. Show that $m$ is the supremum of $S$. The point is that $m$ itself is an upper bound of $S$.
+++
Let $s$ be in $S$. Each $u$ in $U$ satisfies $s \le u$. So $s$ is a *lower* bound of $U$. But $m$ is the greatest lower bound of $U$, and so $s \le m$. This holds for each $s$ in $S$, so $m$ is an upper bound of $S$. And $m$ lies below each $u$ in $U$, since it is a lower bound of $U$. So it is the best.
:::

What if $S$ has no upper bound at all? Then $U$ is empty. But we have promised an infimum for *every* subset, so for $\varnothing$ too, and this is the greatest element of $P$. It is an upper bound of $S$. So $U$ was not empty.

Now for the lamps. Every set $S$ of numbers has a greatest common divisor in the sense of our order. For the integers that one can reach from $0$ by adding and subtracting numbers in $S$ are [the multiples of one number $d \ge 0$](/read/dev.grp.foundations.subgroups-of-z.least-element). A number divides everything in $S$ exactly when it divides everything that can be reached, and so exactly when it divides $d$. So $d$ is the infimum of $S$. Hence $\mathbb{N}$ with divisibility is a complete lattice, and every set of lamps has a supremum.

:::recall guess
Your guess, and now also the case with no lamps.
:::

## What happens without lamp zero?

Take lamp $0$ away again. The positive integers with divisibility are not a complete lattice: the squares have no common multiple. But for greatest common divisors there seems to be no difficulty. Whatever numbers one takes, they have one.

:::pause
Is this not against the theorem? Every subset has an infimum, and yet some suprema are missing.
+++
Not *every* subset. The empty set has none, since among the positive integers there is no greatest one for divisibility. This one missing infimum is enough. The upper bounds of the squares form the empty set, and this is the set whose infimum we need.
:::

So whoever forgets the empty set will find something false. Here one new element repaired everything. It is not always so easy.

:::atom grp.order.false-bounded-lattice-is-complete | Too much to hope for
*"If any two elements have a supremum and an infimum, and if there are a least and a greatest element, then every subset has a supremum."*

The fractions $q$ with $0 \le q \le 1$, in their usual order, refute this. The set of those $q$ with $q^2 < \frac12$ has no supremum among them.
:::

Of two fractions one is the larger. But for the infinite set there is only a [gap](/read/dev.ana.line.supremum.the-missing-border), and nothing in it. A fraction below the gap is no upper bound, for there is a larger one still below the gap. And above the gap there is always a smaller upper bound. One could say that the real numbers were made to fill in such suprema.

If there are only finitely many elements, all is well: with pairs one can reach every finite set, step by step, and the empty set is served by the least element.

::drills complete

## Where one needs it

Why should one look at only one side? Because often one side is easy and the other is not.

Take the subspaces of a vector space, ordered by inclusion. The largest subspace inside all subspaces of a family is simply what they have in common, and this is a subspace: if $v$ and $w$ lie in all of them, so do $v + w$ and $r v$, and $0$ does too. So each family has an infimum, and the empty family has the whole space. Now the theorem gives the supremum for nothing: a smallest subspace that contains them all, [the span of their union](/read/dev.lin.spaces.span.what-is-reached). The union itself would not do, for the union of two subspaces is a subspace only if one of them contains the other.

The theorem gives suprema in the same way for the subgroups of a group, and for the convex sets in the plane, those that contain with any two points the segment between them. For both intersecting is easy, and the supremum is something new, which one would have had to invent.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The supremum of $S$ is the least element among all upper bounds. There is at most one, and there may be none.
- Every element is a bound of the empty set. So its supremum is the least element, and its infimum the greatest one, if they exist.
- If every subset has an infimum, then every subset has a supremum: it is the infimum of the upper bounds.
- This becomes false if one leaves out the empty set.
- That any two elements have a best bound says nothing about infinite sets.
:::

:::write whole-proof proof | One side is enough, from memory
Let every subset of an ordered set $P$ have an infimum. Prove that every subset has a supremum. Say at which place you use the infimum of the empty set.
+++ hint
Take all upper bounds. In which direction is an element of $S$ a bound for them?
+++
Let $S$ be a subset, and let $U$ be the set of its upper bounds. By assumption $m = \bigwedge U$ exists. If $s$ is in $S$, then $s \le u$ for all $u$ in $U$, so $s$ is a lower bound of $U$, and $s \le m$. So $m$ is an upper bound of $S$. And if $u$ is any upper bound of $S$, then $u$ is in $U$, and $m \le u$. So $m$ is the supremum.

The infimum of the empty set is used if $S$ has no upper bound. The proof then shows that $m$ is one, so in the end this case does not occur. But we do not know this beforehand, and if $\bigwedge \varnothing$ is not promised, it can occur, as with the squares among the positive integers.
:::

## Problems

:::write fixed-point proof | A point that must stand still
Let $P$ be a complete lattice, and let $f : P \to P$ respect the order: from $x \le y$ follows $f(x) \le f(y)$. Nothing else is known about $f$.

1. Show that there is an $x$ with $f(x) = x$.
2. Take any complete lattice with more than one element. Find such an $f$ with exactly one fixed point, and another one that fixes every element.
3. The fractions $q$ with $0 \le q \le 1$ are not a complete lattice. Find a map that respects their order and has no fixed point.
+++ hint
Consider all $x$ with $f(x) \le x$. There is at least one. Let $m$ be the infimum of all of them.
+++ hint
For the third part let $f$ move everything a little towards the gap at $\frac{1}{\sqrt 2}$, but never beyond.
+++
1. Let $D$ be the set of all $x$ with $f(x) \le x$, and $m = \bigwedge D$. For $x$ in $D$ we have $m \le x$, so $f(m) \le f(x) \le x$. So $f(m)$ is a lower bound of $D$, and $f(m) \le m$. Now apply $f$ once more: $f(f(m)) \le f(m)$. So $f(m)$ belongs to $D$, and $m \le f(m)$. Together $f(m) = m$.
2. For the first kind let $f$ send everything to one element. For the second kind take the identity.
3. For $q$ with $0 \le q \le 1$ let $f(q) = \frac{2q + 1}{2q + 2}$. This is $1 - \frac{1}{2q + 2}$. It is a fraction between $\frac12$ and $\frac34$, and it grows with $q$. From $f(q) = q$ would follow $2q + 1 = 2q^2 + 2q$, so $q^2 = \frac12$, and there is no such fraction.
:::

:::write two-injections proof | Two one-way roads
Let $f : X \to Y$ and $g : Y \to X$ be injective maps between sets. Then there is a bijection between $X$ and $Y$. Prove it with a fixed point: for a subset $A$ of $X$ let
$$h(A) = X \setminus g\big(Y \setminus f(A)\big) .$$
+++ hint
Show that $h$ respects inclusion. In which complete lattice do you work? Then use the first part of the last problem.
+++ hint
If $h(A) = A$, use $f$ on $A$. What can you do on the rest of $X$?
+++
All subsets of $X$, ordered by inclusion, form a complete lattice, for the intersection of a family is its infimum, and $X$ is the infimum of the empty family. If $A \subseteq B$, then $f(A) \subseteq f(B)$. So $Y \setminus f(A) \supseteq Y \setminus f(B)$. The same holds for the images under $g$, and taking the complement in $X$ turns the inclusion round once more: $h(A) \subseteq h(B)$.

By the last problem there is a set $A$ with $h(A) = A$. This says $X \setminus A = g(Y \setminus f(A))$. So $f$ is a bijection from $A$ to $f(A)$, and $g$ is a bijection from $Y \setminus f(A)$ to $X \setminus A$. Use $f$ on $A$ and the inverse of $g$ on $X \setminus A$. Together they are a bijection from $X$ to $Y$.
:::
