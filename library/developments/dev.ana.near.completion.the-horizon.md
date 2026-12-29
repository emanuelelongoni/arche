---
id: dev.ana.near.completion.the-horizon
title: Can what is missing be added?
status: draft
commission: the reading "how-gaps-are-filled" of the inquiry "nearness" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.near.completion.the-horizon/checks/
mathematics: dev.ana.near.completion.the-horizon/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A straight road runs across a plain without end, and beside it stand lamps of equal height in one line, each one step further than the one before. You draw what you see. The lamps become smaller and smaller, and their feet climb towards the horizon. With [the right measures][^road] the foot of the first lamp is $1$ below the horizon, the foot of the second $\tfrac12$, of the third $\tfrac13$, and so on.

[^road]: ![road]
  The ground is level, and your eye is as high above it as the step from lamp to lamp. This height is our unit. The sheet stands upright, square to the road, $1$ in front of your eye, and the first lamp is $1$ further along the road than you, to one side. So lamp $n$ is $n$ further along, always equally far to the side. The foot of the $n$th lamp then appears $\tfrac1n$ below the height of your eye, by similar triangles, and at this height you draw the horizon.

On the sheet the lamps crowd at a point on the horizon. No lamp stands there. It has no number, and nobody ever comes to it along the road. But every painter puts the pencil on this point first.

Forget the sheet, and keep only the lamps $1, 2, 3, \dots$ As the distance of two lamps we take how much higher one foot stands than the other on the drawing, $d(m, n) = \left|\tfrac1m - \tfrac1n\right|$. This is a metric space, for it is the usual distance of the numbers $\tfrac1m$ and $\tfrac1n$, and different lamps have different numbers. And it is [not complete][^complete]. The sequence $1, 2, 3, \dots$ settles, since from the lamp $N$ on all distances are less than $\tfrac1N$. But it converges to no lamp, since the distance from the lamp $m$ goes to $\tfrac1m$, and not to $0$.

[^complete]: [Complete](/read/dev.ana.near.nested.nowhere-to-meet) means that every sequence that settles converges to a point of the space. A sequence *settles* (it is a Cauchy sequence) if for each $\varepsilon > 0$ all its terms from some place on are closer than $\varepsilon$ to each other.

:::write guess line
Somebody has only the table of these distances, and has never seen the drawing. Can they find out that a limit is missing, and how far it would be from each lamp? Could two such points be missing? Guess in one line.
:::

## The point is known before it is there

Suppose that we add a point $p$ to which the lamps converge, and all distances of the lamps stay what they are. How far is it from the lamp $5$? We have no choice. The distance from $p$ to the lamp $5$ is close to the distance from the lamp $n$ to the lamp $5$ if $n$ is large. So it must be

$$\lim_{n \to \infty}\left|\tfrac1n - \tfrac15\right| = \tfrac15 .$$

All the lamps together have decided how far each of them would be from their limit, and there is no such lamp.

Nothing here depends on lamps. Let $X$ be a metric space, and let $x_1, x_2, x_3, \dots$ be a sequence in it that settles. For every point $y$ of $X$ [the distances][^reverse] $d(x_1, y), d(x_2, y), d(x_3, y), \dots$ settle too. They are numbers, and the real line is complete. So they have a limit. If there is a point $p$ with $x_n \to p$, in $X$ or in a larger space that keeps the distances of $X$, this limit is its distance from $y$.

[^reverse]: For $|d(x_m, y) - d(x_n, y)| \le d(x_m, x_n)$, by the triangle inequality.

:::pause
Could we add *two* different points $p$ and $q$, to both of which the same sequence converges?
+++
No. $d(p, q) \le d(p, x_n) + d(x_n, q)$, and both go to $0$. So $d(p, q) = 0$. This is only the old fact that a sequence has at most one limit.
:::

So let us call a sequence that settles a *wish*. It wishes for a limit, and it brings with it the full list of the distances of this limit from the points of $X$. Can all wishes be granted at once? Two people answer.

- The first says: *let the wish itself be the point.*
- The second says: *let the list of the distances be the point.*

Both are right.

## Let the wish be the point

As a point we take, to begin with, the sequence $x_1, x_2, x_3, \dots$ itself. This is less strange than it sounds. When we write $1.4142\dots$ for $\sqrt2$, we also mean a sequence, that of the decimals cut off after more and more digits, and call it a number.

But [two sequences can wish for the same place][^same]. The lamps $1, 2, 3, \dots$ and the lamps $2, 4, 6, \dots$ do. We can see this without the place: the distance between their $n$th terms goes to $0$. In this case let us count them [as one point][^one]. And the distance of two of these points, given by $x_1, x_2, \dots$ and $y_1, y_2, \dots$, is to be [the limit of $d(x_n, y_n)$][^moving].

[^same]: ![same]
  Another example, in the plane with one point taken out: two sequences that go to the empty place from two sides.

[^one]: This is consistent. If the distances between the $n$th terms of a first and a second sequence go to $0$, and those of the second and a third, then so do those of the first and the third, by the triangle inequality.

[^moving]: It exists, for $|d(x_m, y_m) - d(x_n, y_n)| \le d(x_m, x_n) + d(y_m, y_n)$, so these numbers settle. If $x_1', x_2', \dots$ wishes for the same place as $x_1, x_2, \dots$, then $d(x_n, y_n)$ and $d(x_n', y_n)$ differ by at most $d(x_n, x_n')$, which goes to $0$. So the limit is the same, and in the same way one may exchange $y_1, y_2, \dots$ And the triangle inequality holds for each $n$, so it holds in the limit. The distance is $0$ only if the two sequences wish for the same place, and then we count them as one point.

Where are the old points? The point $x$ is the wish $x, x, x, \dots$, which has been granted already, and so has every sequence that converges to $x$. The distances of old points stay what they were. The points that are really new are the wishes that no old point grants.

::live ana-near/wishes

And now the question on which everything depends. We have added points for the sequences of *old* points. But now there may be new points, and sequences in which new points occur. Have we made new gaps?

:::pause
Let $\xi_1, \xi_2, \xi_3, \dots$ be a sequence that settles, of points of the larger space, old or new. Find a point of this space to which it converges. (How close to each point can you find an old one?)
+++
If $\xi$ is given by $x_1, x_2, x_3, \dots$, then the old points $x_n$ come as close to $\xi$ as we like. For the distance of $x_m$ and $\xi$ is the limit of $d(x_m, x_n)$ for growing $n$. If from the place $N$ on all terms are closer than $\varepsilon$ to each other, this limit is at most $\varepsilon$ for all $m \ge N$.

So [beside each $\xi_k$ there is an old point][^beside] $a_k$ that is closer to it than $\tfrac1k$. Since the $\xi_k$ settle, the $a_k$ settle too: from $a_k$ to $a_m$ one can go by way of $\xi_k$ and $\xi_m$, and this way is at most $\tfrac1k + d(\xi_k, \xi_m) + \tfrac1m$ long. So $a_1, a_2, a_3, \dots$ is a wish. It is a point $\alpha$ of the larger space, new or old. The $a_k$ converge to it, and with them the $\xi_k$, since $\xi_k$ is at most $\tfrac1k$ farther from $\alpha$ than $a_k$ is.
:::

[^beside]: ![beside]
  Large, points $\xi_k$ of the larger space. Small, an old point beside each. Both sequences go to the same place.

One round is enough, for two reasons. There are old points as close as we like to every point, and every wish of old points has been granted. Let us give the first a name. A subset of a metric space is *dense* if every point of the space is the limit of a sequence of points of the subset. (The same point may occur again and again in the sequence.)

:::atom top.compact.completion | Every metric space can be completed
For every metric space $X$ there are a complete metric space $Y$ and a map $i : X \to Y$ that keeps all distances and has a dense image. Such a pair is called a *completion* of $X$.
:::

:::note
*All that is needed, and no more.* Complete says that nothing is missing. Dense says that nothing is superfluous: no smaller part that contains all the old points is complete. For a complete part is closed, so it contains all limits of old points.
:::

## Let the distances be the point

Now the second answer. A point is to be the list of its distances, apart from a small change that we make in a moment. So look at an old point $x$ as a function: to each $y$ it gives the number $d(x, y)$. [Two points are two functions][^tents]. How far apart are they, if we measure the largest gap between them?

[^tents]: ![tents]
  On the line, the distances from $x$ and from $x'$. The gap is nowhere larger than the distance from $x$ to $x'$, and at $x'$ it is just as large.

By the triangle inequality $|d(x, y) - d(x', y)| \le d(x, x')$ for each $y$. And at $y = x'$ the gap is $d(x, x')$. So the largest gap *is* the distance of the points. The space $X$ sits among the functions, with all its distances as they were.

One thing must be mended. We need a space of functions in which *any* two have a distance. If $X$ is unbounded, our functions are unbounded too, and between two arbitrary unbounded functions the gaps may grow beyond every bound. So we want bounded functions. Only differences count. So [choose a point $a$][^empty] once and for all, and take $d(x, y) - d(a, y)$ in the place of $d(x, y)$. This lies between $-d(x, a)$ and $d(x, a)$, and all the gaps are the same as before. (The list itself comes back if one adds $d(a, y)$ again.)

[^empty]: If $X$ has no point at all, it is complete, and there is nothing to add.

And the bounded functions with real values are a complete space, if the distance of $f$ and $g$ is [the least upper bound of all gaps][^sup] $|f(y) - g(y)|$. For if such functions settle, then at each $y$ their values settle, and the real line provides a limit there. Let $f$ be the function of these limits, and let all gaps between $f_n$ and $f_m$ be at most $\varepsilon$ for $m, n \ge N$. Let $m$ grow. Then all gaps between $f_n$ and $f$ are at most $\varepsilon$ for $n \ge N$, with the same $N$ for every $y$. So $f$ is bounded, since $f_N$ is, and the $f_n$ converge to $f$.

[^sup]: A bounded function with real values, on a set that is not empty, need not have a largest value, but its values have a least upper bound. [That the space is complete](/atom/ana.exchange.bounded-functions) is shown much as for [continuous functions with the largest gap](/read/dev.ana.near.nested.nowhere-to-meet).

So the limits that we miss are there, among the functions. We need not invent them. We take the set $Y$ of all limits of sequences of our points, for the distance of the functions. It is [closed][^closed] in a complete space, so it is complete, and our points are dense in it. (For a new point $p$ too, one gets the list of its distances from the old points by adding $d(a, y)$ again. For the functions converge to $p$ at each $y$, and so do the lists.)

[^closed]: A limit of such limits is again a limit of our points: beside the $k$th of them take one of our points that is closer to it than $\tfrac1k$. These have the same limit. And [closed parts of a complete space are complete](/atom/ana.near.closed).

::proofs two-answers

The first proof makes the missing points out of sequences in the space. The second finds them in a larger space that was complete already. Both take their strength from the same ground: in the end some *numbers* settle, and the real line catches them. So neither of them, as it stands, can be used [to make the real line][^reals].

[^reals]: The idea of the first can. Take the sequences of fractions that settle as the points, and say what it means that they settle, and that two of them come close to each other, with fractions $\varepsilon$ only. The distance of two such points is then no real number that we have already. It is itself one of the new points, the one that belongs to the sequence $|x_n - y_n|$, and one has to show that it does not depend on the sequences by which the two points are given. One must also say how to add, multiply and compare them, and show again that nothing is missing. We do not do this here.

::drills added

## What colour is the horizon?

We have added a point to the lamps. Now let each lamp have a colour, or a brightness: to each lamp $n$ belongs a number $f(n)$. What does the horizon get?

A brightness fits if with it the function is continuous at the horizon too. If there is one, it must be the limit of $f(1), f(2), f(3), \dots$ But let the lamps be bright and dark in turn. Then nothing fits.

:::pause
Is this $f$ continuous on the space of the lamps, with $d(m, n) = \left|\tfrac1m - \tfrac1n\right|$?
+++
Yes, every $f$ is. The lamp $n$ has a positive distance from all others, at least $\tfrac1n - \tfrac1{n + 1}$. (The later lamps are at least so far away, and the earlier ones, if there are any, at least $\tfrac1{n - 1} - \tfrac1n$, which is more.) So if a point is closer to it than that, it is the lamp itself, and $f$ does not change at all.
:::

Each lamp is an island. Continuity is asked at each lamp separately, and there everything is in order. But it says nothing about the way to the horizon, because the horizon is not a point of the space.

:::atom ana.near.false-extends | Is it enough to be bounded?
Let $i : X \to Y$ be a completion of a metric space, and let $f$ be a bounded continuous function from $X$ to the real numbers. Then there is a continuous function $F$ on $Y$ with $F(i(x)) = f(x)$ for all $x$ in $X$.
:::

No. The lamps that are bright and dark in turn refute it. What helps is a promise with *one* $\delta$ for each $\varepsilon$, everywhere the same: that $f$ is [uniformly continuous][^uniform]. Then a sequence that settles is taken to a sequence that settles. If the values lie in a complete space, they converge there, and this is the value at the missing point.

::live ana-near/horizon

[^uniform]: For each $\varepsilon > 0$ there is a $\delta > 0$ such that $d(f(x), f(x')) < \varepsilon$ for *all* $x$ and $x'$ with $d(x, x') < \delta$. [We met this promise](/read/dev.ana.near.limits.distances-alone) when we asked which maps keep Cauchy sequences. (It is more than one needs. On the fractions, with real values, $x^2$ is not uniformly continuous: $n$ and $n + \tfrac1n$ are $\tfrac1n$ apart, and their squares more than $2$. And it can be continued to all real numbers.)

:::atom top.compact.extension | What is known on a dense part is known
Let $D$ be a dense subset of a metric space $X$, and let $f : D \to Z$ be a uniformly continuous map into a complete metric space. There is exactly one continuous map $F : X \to Z$ that agrees with $f$ on $D$. It is uniformly continuous. If $f$ keeps distances, so does $F$.
:::

*Proof.* Let $x$ be a point of $X$, and let $a_1, a_2, \dots$ in $D$ converge to $x$. A continuous $F$ must have the value $\lim f(a_n)$ at $x$. So there is at most one. Now take this as the definition of $F(x)$. The limit exists, as we have just seen. If $b_1, b_2, \dots$ in $D$ converges to $x$ as well, then $d(a_n, b_n)$ goes to $0$, and so does $d(f(a_n), f(b_n))$. So both give the same value. For $x$ in $D$ we may take the sequence $x, x, x, \dots$, so $F(x) = f(x)$.

Finally, for $\varepsilon > 0$ take the $\delta$ that belongs to $\tfrac\varepsilon2$ for $f$. If $x$ and $x'$ are closer than $\delta$, then so are $a_n$ and $a_n'$ for large $n$, if these converge to $x$ and $x'$. So their images are closer than $\tfrac\varepsilon2$, and in the limit $d(F(x), F(x')) \le \tfrac\varepsilon2 < \varepsilon$. And if $f$ keeps distances, then $d(f(a_n), f(a_n')) = d(a_n, a_n')$ for all $n$, and this passes to the limit. $\blacksquare$

::drills extend

## Two builders, one house

The first builder has made a completion $Y$ out of sequences, and the second a completion $Y'$ out of functions. Their points look quite different. Is it the same space?

Both contain $X$, by maps $i$ and $i'$. On $X$ we know which point of $Y$ belongs to which point of $Y'$: to $i(x)$ belongs $i'(x)$. This keeps distances. And $i(X)$ is dense in $Y$, and $Y'$ is complete. So the theorem gives exactly one continuous map $\varphi : Y \to Y'$ that continues this, and it keeps distances. In the same way there is a map $\psi : Y' \to Y$ back.

:::pause
Why does one arrive at the same point if one goes to $Y'$ by $\varphi$ and back by $\psi$?
+++
The map $\psi \circ \varphi$ from $Y$ to itself is continuous, and it leaves all points $i(x)$ alone. The identity does this too. But by the theorem there is only *one* continuous map from $Y$ to $Y$ that does so. So $\psi \circ \varphi$ is the identity. The other way round it is the same.
:::

:::atom top.compact.completion-unique | The same but for a matching
Let $i : X \to Y$ and $i' : X \to Y'$ be completions of a metric space $X$. There is exactly one continuous map $\varphi : Y \to Y'$ with $\varphi(i(x)) = i'(x)$ for all $x$ in $X$. It matches the points of $Y$ and $Y'$ one to one, and it keeps distances.
:::

So one may speak of *the* completion. There may be other maps from $Y$ to $Y'$ that keep distances, but only one that takes each $i(x)$ to $i'(x)$. Nobody needs to remember how it was made. What did we use about $Y$ and $Y'$? That they are complete, that $i$ and $i'$ keep distances, and that a map out of $X$ has exactly one continuous continuation to $Y$, and to $Y'$, if it promises one $\delta$ for all and goes into a complete space. (And if they keep distances, so do the continued maps.) This was no accident:

:::atom ana.near.completion-arrows | Known by the maps out of it
Let $X$ be a metric space, $Y$ a complete metric space, and let $i : X \to Y$ keep distances.

- If $i(X)$ is dense in $Y$, then for every uniformly continuous map $f$ from $X$ to a complete metric space $Z$ there is exactly one continuous map $F : Y \to Z$ with $F \circ i = f$.
- Conversely, suppose that for every complete $Z$ and every $f : X \to Z$ that keeps distances there is exactly one continuous $F : Y \to Z$ with $F \circ i = f$. Then $i(X)$ is dense in $Y$.
:::

The first part is the theorem on dense parts, told for $Y$. The second is the surprise. Suppose somebody never shows us the points of $Y$, and tells us only that $Y$ is complete, that $i$ keeps distances, and that every map that keeps distances, from $X$ into a complete space, continues in *exactly one* way to a continuous map on $Y$. Then $Y$ is the completion. For if $i(X)$ were not dense, there would be [two different maps][^free] from $Y$ to $Y$ that continue $i$.

[^free]: Look at the set $Y_0$ of all limits of points of $i(X)$. It is closed in $Y$, so it is complete. By what we were told, used for the map $x \mapsto i(x)$ from $X$ to $Y_0$, there is a continuous map $r : Y \to Y_0$ that leaves $i(X)$ alone. Seen as a map into $Y$, it does the same as the identity on $i(X)$. We were also told that there is only one such map, so $r$ *is* the identity. Hence $Y = Y_0$.

So the completion [is known by the maps out of it][^others]. And look again at the proof that any two completions are matched. It has three lines: a map there, a map back, and only one continuous map leaves all $i(x)$ alone, the identity. No line asks what the points of $Y$ are.

[^others]: Other things are known in this way too: [the quotient of a ring](/read/dev.ring.quotient.kill.maps-out), and a module [with a given basis](/read/dev.mod.free.basis.exactly-one-way). [A product](/read/dev.cat.products.comparison.known-by-arrows) is known by the maps *into* it. There the allowed maps are not the continuous ones, but those that respect sums and products, or sums and multiples, or whatever counts in each case. The same three lines show each time that there is only one, up to a matching by allowed maps, and that only one such matching respects what is given: the map onto the quotient, the basis with its labels, the maps from the product to its factors.

::drills arrows

## The laws move in

The dimmers of [the page before](/read/dev.ana.near.nested.nowhere-to-meet) were continuous curves, and the area was their distance. The switch was missing. Now we can add it, and everything else that is missing. Take all continuous functions on the hour, with any real values, and not only brightnesses from $0$ to $1$. (The switch is missing among these too. A continuous function with no area between it and the switch would be $0$ before eight and $1$ after it.) They can also be added and multiplied by numbers. Can the new points?

Let $V$ be [a vector space with a length][^norm], and $Y$ its completion. We look at $V$ as a part of $Y$. If $v_n \to y$ and $w_n \to z$, then $y + z$ can only be the limit of $v_n + w_n$. This limit exists, for if two sequences settle, so do their sums: $\|(v_m + w_m) - (v_n + w_n)\| \le \|v_m - v_n\| + \|w_m - w_n\|$. Other sequences with the limits $y$ and $z$ give the same, by the same inequality, and it shows too that the sum is continuous. For a fixed number $t$ the multiples $tv_n$ settle too, since $\|tv_m - tv_n\| = |t|\,\|v_m - v_n\|$, and $ty$ is their limit. The length of $y$ is its distance from $0$. And the laws? Take $y + z = z + y$. It holds for the $v_n$ and $w_n$. Both sides converge, and so it holds for $y$ and $z$. The other laws for sums and multiples pass in the same way, with the old $0$ and with $(-1)y$ as the negative of $y$. And so do $\|ty\| = |t|\,\|y\|$ and $\|y + z\| \le \|y\| + \|z\|$, and that the distance of $y$ and $z$ is $\|y - z\|$. That only $0$ has the length $0$ does not pass by itself. It holds because the length of $y$ is its distance from $0$, and in $Y$ different points have a positive distance.

[^norm]: A [norm](/read/dev.ana.near.unit-ball.no-dents) $\|v\|$, with the distance $\|v - w\|$.

:::atom ana.near.completion-normed | Sums and multiples move in too
Let $V$ be a normed space over the real numbers and $i : V \to Y$ its completion. There is exactly one way to add the points of $Y$ and to multiply them by numbers such that $Y$ is a normed space with the given distance and $i$ respects sums and multiples.
:::

A complete normed space is called a *Banach space*. So every normed space lies densely in a Banach space.

The other laws have passed for a general reason. If two maps into a metric space are continuous *on the whole space* and equal on a dense part, they are equal everywhere, since a sequence has at most one limit. The same holds for $\le$ between continuous functions with real values, since a limit of numbers $\ge 0$ is $\ge 0$. Other statements need not pass.

::drills laws

When a space with gaps is completed, something new comes into the world. The fractions with their usual distance become the real numbers. With [the halving distance][^halving] they become another space, and there too one can add and multiply (we do not show this). For this distance $1 + 4 + 16 + \cdots = -\tfrac13$. And the continuous functions with the area become a space in which one can speak of switches and much worse. (What a switch does at the one moment of the jump makes no difference there.) What its points are, one can say more exactly, but that is another story.

[^halving]: [We met it for whole numbers.](/read/dev.ana.near.limits.distances-alone) For [two different fractions](/atom/nt.padic.absolute-value) write the difference as $2^v \cdot \tfrac ab$ with odd $a$ and $b$, by taking out all factors $2$ above and below. The distance is $\tfrac1{2^v}$, and $v$ may be negative. The first $n$ terms of $1 + 4 + 16 + \cdots$ have the sum $\tfrac{4^n - 1}3$. Its difference from $-\tfrac13$ is $\tfrac{4^n}3$, so the distance is $\tfrac1{4^n}$, and it goes to $0$.

:::recall guess
The table is enough. The horizon is one point, and its distance from the lamp $n$ is $\tfrac1n$. No second point is missing: every sequence of lamps that settles and converges to no lamp goes to the horizon. (You can prove this in the first problem.)
:::

:::note
*Three lines.* There, back, and among the allowed maps only the identity respects what is given. You can use them wherever a thing is known by its maps.
:::

:::write whole-proof proof | Maps move along
Let $i : X \to Y$ and $i' : X' \to Y'$ be completions, and let $f : X \to X'$ be uniformly continuous.

1. Show that there is exactly one continuous map $\hat f : Y \to Y'$ with $\hat f(i(x)) = i'(f(x))$ for all $x$ in $X$.
2. Let $g : X' \to X''$ be uniformly continuous too, and $i'' : X'' \to Y''$ a completion. Show that the map that belongs to $g \circ f$ is $\hat g \circ \hat f$.
3. Suppose that $f$ is one to one and onto, and that the way back is uniformly continuous too. What can you say about $\hat f$? What if the way back is only continuous?
+++ hint
For the second part you need not calculate anything. Which maps agree with $\hat g \circ \hat f$ on the points $i(x)$?
+++
1. The map $i' \circ f$ from $X$ to $Y'$ is uniformly continuous, for $i'$ keeps distances. And $Y'$ is complete. So it continues in exactly one way to a continuous map on $Y$.
2. The map $\hat g \circ \hat f$ is continuous, and it takes $i(x)$ to $\hat g(i'(f(x))) = i''(g(f(x)))$. The map that belongs to $g \circ f$ does so too, and there is only one.
3. Let $g$ be the way back. By the second part $\hat g \circ \hat f$ belongs to the identity of $X$. The identity of $Y$ belongs to it too, so they are equal. The same holds on the other side. So $\hat f$ is one to one and onto, and its way back is $\hat g$. Both are uniformly continuous, by the theorem on dense parts. (They need not keep distances, since $f$ need not.) If $g$ is only continuous, $\hat f$ is still uniformly continuous, but it need not be onto. Take for $f$ the map $h(x) = \frac x{1 + |x|}$ from the line onto the numbers between $-1$ and $1$. Its way back $u \mapsto \frac u{1 - |u|}$ is continuous. And $h$ does not increase distances. If $x$ and $y$ are on the same side of $0$, then $|h(x) - h(y)| = \frac{|x - y|}{(1 + |x|)(1 + |y|)}$, and otherwise $|h(x) - h(y)| \le |x| + |y| = |x - y|$. But the way back promises no single $\delta$ for $\varepsilon = 1$: the images of $n$ and $n + 1$ are only $\frac1{(n + 1)(n + 2)}$ apart. The line is complete already, and the completion of the numbers between $-1$ and $1$ has the two ends as well. The map $\hat f$ is $h$ again, so it does not reach the ends, and it is not onto. And $\hat f$ need not be one to one. Take the numbers from $-2$ to $-1$ and from $1$ to $2$, all without the ends, and move the first ones by $1$ to the right and the others by $1$ to the left. This does not increase distances, and the way back is continuous, since $0$ does not occur. But in the completion both $-1$ and $1$ go to $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sequence that settles decides the distances of its limit before there is one.
- To add it, let the wish be the point, where wishes for the same place count as one. Or let the list of its distances be the point, less the list of one fixed point.
- What a continuous map does on a dense part decides the map. And a map on the dense part can be continued if it promises one $\delta$ for all and its values lie in a complete space.
- Between two things that solve the same task of maps there is exactly one allowed map that respects what is given, and it matches them: there, back, identity.
- Equations and $\le$ between continuous expressions pass from a dense part to the whole space. A $<$ may become an equality.
:::

## Problems

:::write lamps proof | One lamp more
Let $X = \{1, 2, 3, \dots\}$ with $d(m, n) = \left|\tfrac1m - \tfrac1n\right|$.

1. Which sequences settle in $X$ and do not converge in $X$?
2. Show that the numbers $1, \tfrac12, \tfrac13, \dots$ together with $0$, and the map $n \mapsto \tfrac1n$, are a completion.
3. Which functions $f$ from $X$ to the real numbers can be continued to a continuous function on the completion?
+++ hint
There are two cases. For every bound, all terms are larger from some place on. Or some number comes again and again.
+++
1. Exactly those in which, for every $N$, all terms from some place on are larger than $N$. If $x_n$ is such a sequence, then $\tfrac1{x_n} \to 0$. So it settles, and it converges to no $m$, because its distance from $m$ goes to $\tfrac1m$. If a sequence settles and is not of this kind, then infinitely many terms lie below some bound, so some $m$ occurs infinitely often. A subsequence converges to $m$, and hence the whole sequence.
2. The map keeps distances. The set is closed on the line. A number $y$ outside with $0 < y < 1$ lies between two neighbours, $\tfrac1{m + 1} < y < \tfrac1m$, and the smaller of its distances from these two is its distance from the set. Every other number outside is less than $0$ or greater than $1$, and the set lies between $0$ and $1$. So the set is complete. And $0$ is the limit of $\tfrac1n$, so the image is dense.
3. Those for which $f(1), f(2), f(3), \dots$ converges. If $F$ is a continuation, then $f(n) = F\left(\tfrac1n\right) \to F(0)$. If $f(n) \to c$, put $F(0) = c$. This is continuous at $0$: if $f(n)$ is closer than $\varepsilon$ to $c$ for all $n \ge M$, with $M \ge 1$, then $\delta = \tfrac1M$ serves. And at each $\tfrac1n$ there is nothing to show, since this point has a positive distance from all others.

([The same lamps, with more details](/atom/x.ana.near.one-point).)
:::

:::write horizons proof | How many ends has a line?
Look at the real line with three distances: the usual one, the distance on a strip, $d'(x, y) = |h(x) - h(y)|$ with $h(x) = \frac x{1 + |x|}$, and the distance on the circle,
$$d''(x, y) = \frac{|x - y|}{\sqrt{1 + x^2}\,\sqrt{1 + y^2}} .$$
All three have the same convergent sequences with the same limits. How many points does the completion add in each case?
+++ hint
Put $x$ at the point $c(x) = \left(\frac x{1 + x^2},\, \frac{x^2}{1 + x^2}\right)$ of the plane. Where do these points lie, and how far is $c(x)$ from $c(y)$?
+++
None, two, and one.

The line with the usual distance is complete.

On the strip the line becomes all $u$ with $-1 < u < 1$. This set is dense in the set with the two ends, which is closed on the line and so complete. The map $h$ is continuous and one to one, and so is the way back $u \mapsto \frac u{1 - |u|}$. So $x_n \to x$ holds for $d'$ exactly if it holds in the usual sense.

The points $c(x)$ lie on the circle with the centre $\left(0, \tfrac12\right)$ and the radius $\tfrac12$, for if $(u, v) = c(x)$, then $u^2 + v^2 = \frac{x^2 + x^4}{(1 + x^2)^2} = \frac{x^2}{1 + x^2} = v$. Every point of the circle except $N = (0, 1)$ is $c(x)$ for exactly one $x$, namely $x = \frac u{1 - v}$. For if $v \ne 1$ and $u^2 = v(1 - v)$, then $1 + x^2 = \frac1{1 - v}$, and this gives $c(x) = (u, v)$. Both $c$ and this way back are continuous, so $d''$ too has the usual limits. The square of the distance of two points $p$ and $q$ of the plane is $|p|^2 + |q|^2 - 2(p_1q_1 + p_2q_2)$. Here $|c(x)|^2 = \frac{x^2}{1 + x^2}$. So the square of the distance of $c(x)$ and $c(y)$ is
$$\frac{x^2(1 + y^2) + y^2(1 + x^2) - 2xy - 2x^2y^2}{(1 + x^2)(1 + y^2)} = \frac{(x - y)^2}{(1 + x^2)(1 + y^2)} .$$
So $c$ keeps the distance $d''$. The circle is closed in the plane, so it is complete, and $N$ is a limit of the other points: the distance of $c(x)$ from $N$ is $\frac1{\sqrt{1 + x^2}}$, and it goes to $0$ at both ends of the line. So one point is added. On the circle [one leaves on the right and comes back from the left][^ends].
:::

[^ends]: ![ends]
  The line on a strip, with two ends, and on a circle, with one. The small marks are whole numbers, on the strip all from $-12$ to $12$, on the circle only $0, \pm1, \pm2, \pm3, \pm5, \pm8$. The point $x$ of the line goes to the point of the circle, other than $N$, on the straight line through $N$ and $x$. Drawn for $x = 1.2$.

:::write nothing proof | Nothing to add
Let $X$ be complete, and let $i : X \to Y$ be a completion of $X$. Show that $i(X) = Y$. What happens if one completes a completion?
+++ hint
Is $i(X)$ closed in $Y$?
+++
Let $y$ be a point of $Y$. Since $i(X)$ is dense, there are $x_n$ in $X$ with $i(x_n) \to y$. The $i(x_n)$ settle, and $i$ keeps distances, so the $x_n$ settle too. Since $X$ is complete, $x_n \to x$ for some $x$. Then $i(x_n) \to i(x)$. A sequence that converges has only one limit, so $y = i(x)$.

So a completion of a completion adds nothing: its map keeps distances and is onto. To complete twice is the same as to complete once.
:::
