---
id: dev.ana.line.equivalent-forms.six-promises
title: In how many ways can one say that the line has no gaps?
status: draft
commission: the reading "how-many-ways-can-one" of the inquiry "line-gaps" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.line.equivalent-forms.six-promises/checks/
mathematics: dev.ana.line.equivalent-forms.six-promises/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

On [the page before](/read/dev.ana.line.supremum.the-missing-border) we looked for a sheet of paper that keeps its shape when it is halved. From a sheet that is a little too short we made a better one, again and again: the ratio $r$ was replaced by $\frac{2r + 2}{r + 2}$. Here are the ratios, and below each the ratio of its half, which is a little too long:

$$\begin{array}{ccccc} 1 & \frac43 & \frac75 & \frac{24}{17} & \cdots \\[1ex] 2 & \frac32 & \frac{10}7 & \frac{17}{12} & \cdots \end{array}$$

The upper row rises, the lower row falls, and they come as close to each other as we like. The squares come as close to $2$ as we like, from below and from above. Now forget all numbers that are not fractions. Then [six things go wrong][^broken]. Each breaks a promise that one would like to rely on.

1. *Border.* The upper row has upper bounds, but no least one.
2. *Rise.* It rises under an upper bound, and it has no limit.
3. *Nest.* The intervals from $1$ to $2$, from $\frac43$ to $\frac32$ and so on lie inside each other, and nothing lies in all of them.
4. *Settle.* However close we ask, from some place on all the numbers of the upper row are that close to each other. They have settled, and among the fractions there is no number to which they come.
5. *Select.* The row stays between $1$ and $2$. But you cannot select infinitely many of its numbers that converge.
6. *Cover.* Take the ray of everything below $1$, the ray of everything below $\frac43$, and so on, and the ray of everything above $2$, of everything above $\frac32$, and so on. [Together they cover][^rays] all fractions from $1$ to $2$. But no finite number of them does.

[^broken]: A fraction in all the intervals would have the square $2$, and there is none. If the upper row had a least upper bound, it would lie in all of them, for every number of the lower row is an upper bound. A limit of the row, or of a selected part, would do so too. For from the $n$th place on all the numbers lie in the $n$th interval, and a limit cannot leave it.

[^rays]: ![rays]
  Some of the rays. The square of a fraction between $1$ and $2$ is below $2$ or above $2$. If it is below, some number of the upper row has a larger square, and its ray reaches the fraction. If it is above, some number of the lower row has a smaller square. But if you take only finitely many rays, then the last end on the left is itself not covered (or $1$, if you take none from the left), because the ends on the right are all larger.

:::write guess line
Are these six faults, or is it one fault that is seen six times? Suppose that a system of numbers keeps one of the promises, for all its sets or sequences. Does it have to keep the others? (Two of the promises will need a small addition.) Guess in one line.
:::

## The six promises

Let $K$ be a system of numbers in which one can calculate and compare as usual, that is, [an ordered field][^field]. The fractions are one, and the real numbers are another. For $K$ to keep the promises means:

[^field]: One can add, subtract, multiply, and divide by everything except $0$. Of any two different elements one is the smaller, and one may add the same on both sides of $x < y$, or multiply both by the same positive element. The distance of $x$ and $y$ is the larger one of $x - y$ and $y - x$. *Converges* is meant in $K$: for each $\varepsilon > 0$ in $K$ all terms from some place on are closer than $\varepsilon$ to the limit, and the limit is in $K$.

| | In $K$ it is always true that |
|---|---|
| **Border** | a set that is not empty and has an upper bound has a least one |
| **Rise** | a rising sequence with an upper bound converges (*rising:* no term is smaller than the one before) |
| **Nest** | the intervals of a sequence of closed intervals, each inside the one before, have a common point |
| **Settle** | a sequence converges if, however close you ask, from some place on any two of its terms are that close to each other |
| **Select** | from a sequence between two bounds one can select a convergent sequence |
| **Cover** | if [open sets][^open] cover a closed interval, finitely many of them cover it |

[^open]: A set is *open* if with each of its points $x$ it contains all points closer to $x$ than some $\varepsilon > 0$. A ray without its end is open, and so is an interval without its ends: for $\varepsilon$ take the distance from $x$ to the nearest end. *Closed interval* means here all $x$ with $a \le x \le b$, where $a \le b$. So it has both its ends.

To *select* means to take infinitely many terms and to keep their order. What one gets is called a *subsequence*. A sequence that settles in the sense of the fourth promise is called a [Cauchy sequence](/read/dev.ana.near.limits.distances-alone).

Two of the promises have a companion. To *Nest* and to *Settle* we add: *nobody is infinitely large*, that is, each element of $K$ is below some natural number. [Without it][^companion] they are too weak. With it, the six say the same.

[^companion]: There are ordered fields with infinitely large elements that keep both *Nest* and *Settle*, but not *Border*. [An example is described here](/atom/ana.line.equivalent-forms.proof), at the end. Below you will see where the companion is used.

::proofs once-round

## Once round

We go from *Border* round to *Border* again, in five steps. Whoever keeps one of the five promises on this way, with its companion if it has one, must then keep them all.

**From Border to Rise.** This was done [on the page before][^rise]. The limit is the least upper bound.

[^rise]: If $s$ is the least upper bound, then $s - \varepsilon$ is not an upper bound. So some term is above $s - \varepsilon$, and so are all later ones.

**From Rise to Nest.** The left ends of the intervals rise, and every right end is an upper bound of them, for of two of the intervals one lies in the other. So they converge to some $s$. Could $s$ be to the left of some left end? No, for the later left ends would be at least as far away from $s$ as this one. Could $s$ be to the right of some right end? No, for all left ends would be at least as far away from $s$ as this right end.

And why is nobody infinitely large? Otherwise $1, 2, 3, \dots$ would have an upper bound and converge to some $s$. Then $2, 3, 4, \dots$ converges to $s + 1$. But this is the same sequence without its first term, so it converges to $s$. A sequence has only one limit, so $s = s + 1$, which is impossible.

**From Nest to Select.** Let all the terms of a sequence lie between $a$ and $b$. *Halve the interval.* One of the halves contains infinitely many terms, that is, $x_n$ for infinitely many $n$. (Perhaps both do.) Take it and halve it again, and [so on][^halving]. By *Nest* all these intervals have a common point $s$. Now select a term from the first half that you have kept, then a later term from the second one, then a still later one from the third. This is always possible, because infinitely many are available. The $k$th selected term is at most $\frac{b - a}{2^k}$ away from $s$. Here we need the companion: some natural number $k$ is above $\frac{b-a}\varepsilon$, and $2^k > k$. So $\frac{b-a}{2^k}$ becomes smaller than every $\varepsilon > 0$.

[^halving]: ![halving]
  The marks are some terms of a sequence. In each step a half is kept that contains infinitely many terms of the whole sequence.

::live ana-line/halves

**From Select to Settle.** Let a sequence be given whose terms settle among themselves. All but finitely many of them are closer than $1$ to one of them, so the sequence stays between two bounds. By *Select*, a subsequence converges to some $s$.

:::pause
Why do *all* the terms converge to this $s$?
+++
Let $\varepsilon > 0$. From some place on all terms are closer than $\frac\varepsilon2$ to each other. Among them is a selected term that is closer than $\frac\varepsilon2$ to $s$. So all terms from this place on are closer than $\varepsilon$ to $s$. *The selected terms find the place, and the others are drawn along.*
:::

The companion is easy here. If $1, 2, 3, \dots$ had an upper bound, one could select a convergent sequence from it. Late terms of it would be closer than $1$ to each other. But any two different numbers of the row are at least $1$ apart.

**From Settle to Border.** Let $S$ be a set that is not empty, with an upper bound $b$. Let $a$ be some number that is *not* an upper bound, for instance an element of $S$ minus $1$. Look at the middle between $a$ and $b$. If it is an upper bound, put it in the place of $b$, and otherwise in the place of $a$. So we have *halved the interval* once more, and again the left end is not an upper bound, and the right end is one. Go on.

The left ends settle among themselves, since from the $k$th step on they all lie in an interval of the length $\frac{b - a}{2^k}$. (Here the companion is needed again, so that this becomes smaller than every $\varepsilon > 0$.) So they converge to some $s$. The right ends converge to the same $s$, for the distance between the left and the right end becomes as small as we like. No element of $S$ is above any right end, so none is above $s$. And whoever is smaller than $s$ is smaller than some left end, which is not an upper bound. So $s$ is the least upper bound of $S$.

We are back where we began.

:::atom ana.line.equivalent-forms | The first four promises
For an ordered field $K$ these are equivalent:

- *Border.*
- *Rise.*
- *Nest*, and nobody is infinitely large.
- *Settle*, and nobody is infinitely large.
:::

Our way has added *Select* between the third and the fourth. The real numbers are, for us, an ordered field that keeps *Border*. So they keep all the others. Two of them are famous under other names:

:::atom ana.line.bolzano-weierstrass | What is bounded piles up
Let $x_1, x_2, x_3, \dots$ be real numbers between $a$ and $b$. Then there are places $n_1 < n_2 < n_3 < \cdots$ such that $x_{n_1}, x_{n_2}, x_{n_3}, \dots$ converges, and the limit lies between $a$ and $b$, ends included.
:::

:::atom ana.line.cauchy | Cauchy's criterion
A sequence of real numbers converges exactly if for each $\varepsilon > 0$ all its terms from some place on are closer than $\varepsilon$ to each other.
:::

(One direction is *Settle*. The other holds wherever there are distances: what is closer than $\frac\varepsilon2$ to the limit is closer than $\varepsilon$ to each other.)

We have halved twice, and it was the same trick. *Find a property that at least one half inherits.* Then the halves lead you to a point, and as close to it as you like there are intervals with the property. The first time the property was "it contains infinitely many terms". The second time it was "on the left is no upper bound, and on the right is one".

::drills circle

## There and back

*Cover* sounds different. It speaks of no sequence and of no limit. But from *Border* to it, and back, it is one step each.

:::atom ana.line.heine-borel | Finitely many are enough
Let $a \le b$ be real numbers, and let open sets be given such that each number from $a$ to $b$, ends included, lies in at least one of them. Then finitely many of these sets contain all numbers from $a$ to $b$.
:::

**From Border to Cover.** *Creep* from the left. Let $S$ be the set of the points $x$ from $a$ to $b$ such that finitely many of the sets cover everything from $a$ to $x$. The point $a$ is in $S$, and $b$ is an upper bound. Let $s$ be the least upper bound. One of the open sets contains $s$, and with $s$ a little on both sides. A little to the left of $s$, or at $s$ itself, there is a point of $S$. Take the finitely many sets that lead to it, and add this one. [Together they cover everything up to $s$][^creep], so $s$ is in $S$. And if $s$ were not the end $b$, some point beyond $s$ would be in $S$ too. But nothing in $S$ is above $s$. So $s = b$, and since $s$ is in $S$, we have arrived.

[^creep]: ![creep]
  What would happen if $s$ were not the end $b$. Finitely many sets lead to a point just before $s$ or to $s$ itself. The set that contains $s$ would carry us on.

**From Cover to Border.** Let $S$ have an element $a$ and an upper bound $b$, and *suppose that there is no least one*. As with the sheets of paper, take rays: for each $y$ in $S$ everything below $y$, and for each upper bound $u$ everything above $u$.

:::pause
Show that the rays cover everything from $a$ to $b$, and that no finite number of them does.
+++
Take a point $x$. If $x$ is not an upper bound, some $y$ in $S$ is above it, and $x$ is in the ray below $y$. If $x$ is an upper bound, it is not the least one. So there is a smaller upper bound $u$, and $x$ is in the ray above $u$.

Now choose finitely many rays. Let $m$ be the largest of $a$ and of the chosen $y$. This is an element of $S$ between $a$ and $b$. It is not below any chosen $y$. And it is not above any upper bound. So none of the chosen rays covers $m$.
:::

So *Cover* cannot hold if a border is missing. There is one fault, and we have seen it six times.

:::recall guess
Any one of the six repairs all the others, but *Nest* and *Settle* only with their companion.
:::

Why, then, six words for one thing? Because they speak of different things. Each can be asked in other places than the line, and some of them can go [where others cannot][^elsewhere].

| Promise | To ask for it one needs |
|---|---|
| *Border* | an order |
| *Settle* | distances |
| *Select*, for all sequences | a notion of limit |
| *Cover*, for the whole space | open sets |

[^elsewhere]: And there they part. If *Select* is asked of all sequences, without bounds, then even the line does not keep it: from $1, 2, 3, \dots$ nothing convergent can be selected. But every sequence that settles converges there. In the plane with its distances one cannot speak of *Border*, for distances alone say nothing about an order. But from a sequence in a bounded part of the plane one can still select a convergent one.

## Does anybody get wet?

The fractions from $0$ to $1$ can be [written in a list][^list]. Let the line from $0$ to $1$ be one metre long, and open an umbrella over each fraction. The first umbrella is $1$ millimetre wide, the second half as wide, the third half as wide as the second, and so on. An umbrella does not keep its own edge dry. Now it rains.

[^list]: ![umbrellas]
  The first umbrellas, not to scale. The fractions are written in lowest terms and listed by the size of the denominator, and for each denominator by size: $0,\ 1,\ \tfrac12,\ \tfrac13,\ \tfrac23,\ \tfrac14,\ \tfrac34,\ \tfrac15$ and so on.

:::pause
There are fractions everywhere. Between any two points there is one, with its umbrella. Does anybody get wet?
+++
Add up all the widths: $1 + \tfrac12 + \tfrac14 + \cdots = 2$ millimetres, since after each step the sum lacks as much as the last umbrella is wide. (Where umbrellas overlap, a place is even counted more than once.) Can they cover a metre? It seems impossible. But are you sure? If there were only fractions, the umbrellas *would* cover everything. The next statement decides.
:::

:::atom ana.line.length-cover | Together they are longer
Let $a < b$ be real numbers, and let finitely many open intervals, or a list of them, be given that together contain all numbers from $a$ to $b$, ends included. Then the sum of their lengths is larger than $b - a$ (or infinite).
:::

*Proof.* By *Cover*, finitely many of the intervals are enough. Now one can count. One of them, from $u$ to $v$, contains the right end $b$. If $u < a$, this one alone is longer than $b - a$. If there is only one interval, this is the case. If not, [take it away][^last]. The others must cover everything from $a$ to $u$, and there is one fewer of them. If they are together longer than $u - a$, then all of them are together longer than $(u - a) + (v - u) = v - a$, and $v > b$. So go back from interval to interval, until one of them reaches beyond $a$.

[^last]: ![last]
  The interval from $u$ to $v$ covers the end. The others must cover the rest, from $a$ to $u$, with the point $u$. If the rest is only the point $a = u$, the counting is the same: whoever covers it is longer than $0$.

::live ana-line/umbrellas

So yes, somebody gets wet. In every piece that is $2$ millimetres long, with its two ends, there is a point under no umbrella. And no fraction from $0$ to $1$ gets wet. Among the fractions the proof breaks at its first word: finitely many are [*not* enough][^doubled].

[^doubled]: Suppose that finitely many of the umbrellas covered all the fractions of the metre. Make each of these umbrellas twice as wide. Every real number of the metre has fractions as close to it as we like, and infinitely many of them are under the same one of the old umbrellas. So it lies under this umbrella or on its edge, and the wider one covers it. But the wider umbrellas are together at most $4$ millimetres wide.

There was nothing special about the fractions. Whoever gives us any list of numbers, we can open the same umbrellas over it. They do not cover the metre. So the list was not complete. (For the numbers between $a$ and $b$ choose $c < d$ between them, and let the widths have the sum $d - c$. Then some point from $c$ to $d$ stays uncovered.)

:::atom top.trace.interval-uncountable | No list contains them all
Let $a < b$ be real numbers. No list $x_1, x_2, x_3, \dots$ contains all the real numbers between $a$ and $b$.
:::

The fractions fit into a list, and the real numbers do not. In this sense much more was missing than was there.

::drills cover

## Only one

You and I each make our own real numbers. You take infinite decimals, where $0.999\dots$ and $1.000\dots$ count as the same number, and I take something else. Suppose that both systems are ordered fields and keep the promise *Border*. Did we make the same thing?

The fractions are in both, since [one can count and divide][^fractions] in every ordered field. And [a number is known by the fractions below it][^known]. So take a number $x$ of yours. Look at the fractions below it. They have a least upper bound among my numbers. Let this be the partner of $x$.

[^fractions]: $1 + 1 + \cdots + 1$ is never $0$, because it is positive. So $\tfrac mn$ has a meaning for all whole $m$ and $n \ge 1$, and one calculates and compares as usual.

[^known]: *From the page before.* Between any two different numbers there is a fraction. The proof with the ruler works in every ordered field in which nobody is infinitely large, and *Border* promises this.

My number has the same fractions below it as yours. For if a fraction is below $x$, there is another one between it and $x$. And a fraction that is not below $x$ is an upper bound of all those that are. So if we go back from my number in the same way, we come to $x$ again. No partner is missing and none is used twice. And sums fit: a fraction is below $x + y$ exactly if it is the sum of a fraction below $x$ and a fraction below $y$. (If $r$ is below $x + y$, take a fraction $s$ between $r - y$ and $x$. Then $r = s + (r - s)$.) This is a statement about fractions, and so it says the same in both systems. And for positive $x$ and $y$, a *positive* fraction is below $xy$ exactly if it is the product of positive fractions below $x$ and below $y$. (Take $s$ between $\frac ry$ and $x$. Then $r = s \cdot \frac rs$.) Since sums fit, $0$ has the partner $0$, and the partner of $-x$ is minus the partner of $x$. So products fit for the other signs too.

:::atom ana.line.unique | There is only one
Let $K$ and $L$ be ordered fields in which every set that is not empty and has an upper bound has a least one. Then there is exactly one way to match the elements of $K$ with the elements of $L$ that respects sums and products. It also respects the order.
:::

Why *exactly one*? The order cannot be cheated. A number $x \ne 0$ is positive exactly if it is a square, $x = z^2$, because *Border* gives roots: the proof on [the page before](/atom/ana.line.square-root.proof) works in both fields. A matching that respects sums takes $0$ to $0$, and so it takes no other number to $0$. If it respects products, it takes squares to squares, and so positive numbers to positive ones. Then the order is respected too, for $x < y$ says that $y - x$ is positive. The partner $e$ of $1$ satisfies $e \cdot e = e$ and is not $0$, so $e = 1$. And then each fraction goes to itself. So the partner of $x$ has the same fractions below it as $x$, and there is no choice left.

The real numbers are known by what they do, up to one matching that nobody has to choose. [Products are known in the same way][^product]. So it does not matter how the real numbers are made, if only [somebody makes them](/atom/set.numbers.reals-work). What matters is that they keep the promise.

[^product]: [The product of two objects](/read/dev.cat.products.comparison.known-by-arrows) comes with two arrows, one to each of them. For any two products of the same two objects exactly one matching respects these arrows.

::drills only

:::note
*A third time.* Which property does at least one half inherit? Find it first, and the proof writes itself.
:::

:::write whole-proof proof | Cover, by halving
Let $a \le b$, and let open sets cover all real numbers from $a$ to $b$, ends included. Prove by halving that finitely many of them are enough. You may use *Nest*, and that $\frac{b - a}{2^k}$ becomes smaller than every $\varepsilon > 0$.
+++ hint
Call an interval *bad* if no finite number of the sets covers it. Suppose that the whole interval is bad.
+++ hint
Halve again and again, and keep a bad half each time. The intervals that you keep have a common point. In which set does it lie?
+++
Suppose that the interval $I_0$ from $a$ to $b$ is bad. If both halves of an interval are covered by finitely many sets, so is the whole. So a bad interval has a bad half. We get bad closed intervals $I_0, I_1, I_2, \dots$, each half of the one before.

By *Nest* they have a common point $s$. It lies in one of the open sets, $U$, and $U$ contains all points closer to $s$ than some $\varepsilon > 0$. Choose $k$ with $\frac{b - a}{2^k} < \varepsilon$. Each point of $I_k$ is at most $\frac{b - a}{2^k}$ away from $s$. So $I_k$ lies in $U$. One set covers it, and it is not bad. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One fault can be seen in many ways. To show that they are one, go round in a circle.
- *Halving:* find a property that at least one half inherits. On the real line the halves close in on a point, and you can look around there.
- *Creeping:* go as far as you can, and see that nothing can stop you before the end.
- Among the real numbers you can see *that* a sequence converges by looking only at its own terms.
- What is everywhere may still take up very little room.
- The real numbers are known by what they promise, up to one matching.
:::

The promise *Settle* needs nothing but distances. So it can be asked of every space with a distance, and also of functions and of pictures, once one has said how far apart two of them are. What happens there if something is missing is the question of [completeness](/atom/top.baire.complete).

## Problems

:::write peaks proof | Who sees the sea?
The terms $x_1, x_2, x_3, \dots$ are the heights of hills in a row, and the sea is far away to the right, behind all of them. From the $n$th hill one can see the sea if no later hill is higher. Show that each sequence has a subsequence that always rises or a subsequence that always falls (where equal neighbours are allowed). How does one get from *Rise* to *Select* with this, without halving?
+++ hint
There are infinitely many hills with a view of the sea, or only finitely many.
+++
If infinitely many hills have the view, then the heights of these hills fall, or stay equal: no later one is higher.

If only finitely many have it, begin behind the last of them (or with the first hill, if there is none). From this hill one cannot see the sea, so there is a higher one later. From that one neither, so there is a still higher one later, and so on. These heights rise.

If the sequence stays between two bounds, the selected part is rising with an upper bound, or falling with a lower one. By *Rise* it converges. (For a falling sequence, put a minus sign before all terms. Then it rises and has an upper bound. If the new sequence converges to $t$, the old one converges to $-t$, since the distances are the same.)
:::

:::write wet proof | The wet points
Look at the points between $0$ and $1$ metre that get wet, under the umbrellas of the text. Show that they contain no interval of positive length, however short, and that nevertheless no list contains them all.
+++ hint
Suppose that you had a list of the wet points. What would you do, if it rained again?
+++
Between any two points there is a fraction, and it is dry. So no interval of positive length consists of wet points only.

Suppose that there were a list of all the wet points. Then open a second set of umbrellas, over the points of this list, again $1$ millimetre, $\tfrac12$ millimetre and so on. Now every point is covered: the dry ones by the first set, the wet ones by the second. Put both sets into one list, one from the first and one from the second in turn. All the widths together are only $4$ millimetres. This is less than a metre, and so it is impossible.
:::

:::write rigid proof | No other way to look at it
Let $f$ be a map from the real numbers to themselves with $f(x + y) = f(x) + f(y)$ and $f(xy) = f(x)f(y)$ for all $x$ and $y$, and suppose that $f$ is not $0$ everywhere. Show that $f(x) = x$ for all $x$.
+++ hint
What is $f(1)$? What is $f$ of a fraction?
+++ hint
Suppose $f(x) < x$, and put a fraction $r$ between them. The number $x - r$ is a square.
+++
We have $f(1)f(1) = f(1)$, so $f(1)$ is $0$ or $1$. If it were $0$, then $f(x) = f(x)f(1) = 0$ for all $x$. So $f(1) = 1$. Adding gives $f(n) = n$ for the natural numbers. Moreover $f(0) = 0$, because $f(0) = f(0) + f(0)$, and $f(-x) = -f(x)$, because $f(x) + f(-x) = f(0)$. For whole $m$ and $n \ge 1$, from $n \cdot f\left(\tfrac mn\right) = f(m) = m$ we get $f(r) = r$ for every fraction $r$.

If $y \ge 0$, then $y = z^2$ for some $z$, and $f(y) = f(z)^2 \ge 0$.

Suppose $f(x) < x$ for some $x$. Choose a fraction $r$ with $f(x) < r < x$. Then $x - r \ge 0$, so $f(x) - r = f(x - r) \ge 0$, a contradiction. If $f(x) > x$, choose $r$ with $x < r < f(x)$. Then $r - f(x) = f(r - x) \ge 0$, again a contradiction.

(The complex numbers are different. There the map that takes every $a + bi$ to $a - bi$ respects sums and products too.)
:::
