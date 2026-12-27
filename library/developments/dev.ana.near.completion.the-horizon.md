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

A straight road runs across a plain without end, and beside it stand lamps, all at the same distance from each other. You draw what you see. The lamps become smaller and smaller, and their feet [climb towards the horizon][^road]. If you do it with care, the foot of the first lamp is $1$ below the horizon, the foot of the second $\tfrac12$, of the third $\tfrac13$, and so on.

[^road]: ![road]
  Your eye is as high above the ground as the lamps are apart. This height is our unit. The sheet stands upright at the distance $1$ in front of you, and the first lamp is at the distance $1$ too. The foot of the $n$th lamp then appears $\tfrac1n$ below the horizon, by similar triangles.

On the sheet the lamps crowd at a point on the horizon. No lamp stands there. It has no number, and nobody ever comes to it along the road. But every painter puts the pencil on this point first.

Forget the sheet, and keep only the lamps $1, 2, 3, \dots$ As the distance of two lamps we take how much higher one foot stands than the other on the drawing, $d(m, n) = \left|\tfrac1m - \tfrac1n\right|$. This is a metric space, and it is [not complete][^complete]: the sequence $1, 2, 3, \dots$ settles, and it converges to no lamp.

[^complete]: [Complete](/read/dev.ana.near.nested.nowhere-to-meet) means that every sequence that settles converges to a point of the space. A sequence *settles* (it is a Cauchy sequence) if for each $\varepsilon > 0$ all its terms from some place on are closer than $\varepsilon$ to each other.

:::write guess line
Somebody has only the table of these distances, and has never seen the drawing. Can they find out that a point is missing, and how far it is from each lamp? Could there be two such points? Guess in one line.
:::

## The point is known before it is there

Suppose that we add a point $p$ to which the lamps converge. How far is it from the lamp $5$? We have no choice. The distance from $p$ to the lamp $5$ is close to the distance from the lamp $n$ to the lamp $5$ if $n$ is large. So it must be

$$\lim_{n \to \infty}\left|\tfrac1n - \tfrac15\right| = \tfrac15 .$$

:::aloud
$\lim_{n \to \infty}\left|\tfrac1n - \tfrac15\right|$ | the limit, as n tends to infinity, of the absolute value of one over n minus one fifth
:::

All the lamps together have decided how far each of them is from a point that does not exist.

Nothing here depends on lamps. Let $X$ be a metric space, and let $x_1, x_2, x_3, \dots$ be a sequence in it that settles. For every point $y$ of $X$ [the distances][^reverse] $d(x_1, y), d(x_2, y), d(x_3, y), \dots$ settle too. They are numbers, and the real line is complete. So they have a limit. If there were a point $p$ with $x_n \to p$, this limit would be its distance from $y$.

[^reverse]: For $|d(x_m, y) - d(x_n, y)| \le d(x_m, x_n)$, by the triangle inequality.

:::pause
Could we add *two* different points $p$ and $q$, to both of which the same sequence converges?
+++
No. $d(p, q) \le d(p, x_n) + d(x_n, q)$, and both go to $0$. So $d(p, q) = 0$. This is only the old fact that a sequence has at most one limit.
:::

So let us call a sequence that settles a *wish*. It wishes for a point, and it brings with it the full list of the distances of this point. Can all wishes be granted at once? Two people answer.

- The first says: *let the wish itself be the point.*
- The second says: *let the list of the distances be the point.*

Both are right.

## Let the wish be the point

As a new point we take the sequence $x_1, x_2, x_3, \dots$ itself. This is less strange than it sounds. When we write $1.4142\dots$, we also write down a sequence, and call it a number.

But [two sequences can wish for the same place][^same]. The lamps $1, 2, 3, \dots$ and the lamps $2, 4, 6, \dots$ do. We can see this without the place: the distance between their $n$th terms goes to $0$. In this case let us count them as one point. And the distance of two new points, given by $x_1, x_2, \dots$ and $y_1, y_2, \dots$, is to be [the limit of $d(x_n, y_n)$][^moving].

[^same]: ![same]
  Two sequences that settle at the same empty place.

[^moving]: It exists, for $|d(x_m, y_m) - d(x_n, y_n)| \le d(x_m, x_n) + d(y_m, y_n)$, so these numbers settle. If $x_1', x_2', \dots$ wishes for the same place as $x_1, x_2, \dots$, then $d(x_n, y_n)$ and $d(x_n', y_n)$ differ by at most $d(x_n, x_n')$, which goes to $0$. So the limit is the same, and in the same way one may exchange $y_1, y_2, \dots$ And the triangle inequality holds for each $n$, so it holds in the limit.

Where are the old points? The point $x$ is the wish $x, x, x, \dots$, which has been granted already. The distances of old points stay what they were.

::live ana-near/wishes

And now the question on which everything depends. We have added points for the sequences of *old* points. But now there are new points, and sequences of new points. Have we made new gaps?

:::pause
Let $\xi_1, \xi_2, \xi_3, \dots$ be a sequence of new points that settles. Find a new point to which it converges. (How close to a new point can you find an old one?)
+++
If $\xi$ is given by $x_1, x_2, x_3, \dots$, then the old points $x_n$ come as close to $\xi$ as we like. For the distance of $x_m$ and $\xi$ is the limit of $d(x_m, x_n)$ for growing $n$, and this is small if $m$ is large.

So [beside each $\xi_k$ there is an old point][^beside] $a_k$ that is closer to it than $\tfrac1k$. Since the $\xi_k$ settle, the $a_k$ settle too: from $a_k$ to $a_m$ one can go by way of $\xi_k$ and $\xi_m$. So $a_1, a_2, a_3, \dots$ is a wish. It is a new point $\alpha$, the $a_k$ converge to it, and with them the $\xi_k$.
:::

[^beside]: ![beside]
  Large, new points. Small, an old point beside each. The old ones wish for the empty place that the new ones need.

One round is enough, because the old points are everywhere among the new ones. Let us give this a name. A subset of a metric space is *dense* if every point of the space is a limit of points of the subset.

:::atom top.compact.completion | Every metric space can be completed
For every metric space $X$ there are a complete metric space $Y$ and a map $i : X \to Y$ that keeps all distances and has a dense image. Such a pair is called a *completion* of $X$.
:::

:::note
*All that is needed, and no more.* Complete says that nothing is missing. Dense says that nothing is superfluous.
:::

## Let the distances be the point

Now the second answer. A point is to be the list of its distances. So look at an old point $x$ as a function: to each $y$ it gives the number $d(x, y)$. [Two points are two functions][^tents]. How far apart are they, if we measure the largest gap between them?

[^tents]: ![tents]
  On the line, the distances from $x$ and from $x'$. The gap is nowhere larger than the distance from $x$ to $x'$, and at $x'$ it is just as large.

By the triangle inequality $|d(x, y) - d(x', y)| \le d(x, x')$ for each $y$. And at $y = x'$ the gap is $d(x, x')$. So the largest gap *is* the distance of the points. The space $X$ sits among the functions, with all its distances as they were.

One thing must be mended. We need a space of functions in which *any* two have a distance. If $X$ is unbounded, our functions are unbounded too, and between two arbitrary unbounded functions the gaps may grow beyond every bound. So we want bounded functions. Only differences count. So [choose a point $a$][^empty], and take $d(x, y) - d(a, y)$ in the place of $d(x, y)$. This lies between $-d(x, a)$ and $d(x, a)$, and all the gaps are the same as before.

[^empty]: If $X$ has no point at all, there is nothing to add.

And the bounded functions are a complete space, if the distance of $f$ and $g$ is [the least upper bound of all gaps][^sup] $|f(y) - g(y)|$. For if such functions settle, then at each $y$ their values settle, and the real line provides a limit there. One checks that these limits together are a bounded function, and that the gaps to it go to $0$ everywhere at once.

[^sup]: A bounded function need not have a largest value, but it has a least upper bound. [That the space is complete](/atom/ana.exchange.bounded-functions) is shown much as for [continuous functions with the largest gap](/read/dev.ana.near.nested.nowhere-to-meet).

So the limits that we miss are there, among the functions. We need not invent them. We take the set $Y$ of all limits of sequences of our points. It is [closed][^closed] in a complete space, so it is complete, and our points are dense in it.

[^closed]: A limit of such limits is again a limit of our points: beside each of them there is one of our points, as close as we like. And [closed parts of a complete space are complete](/atom/ana.near.closed).

::proofs two-answers

The first proof makes the missing points out of nothing but the space. The second finds them in a larger space that was complete already. Both take their strength from the same ground: in the end some *numbers* settle, and the real line catches them. So neither of them, as it stands, can be used [to make the real line][^reals].

[^reals]: The first can be changed so that it can. It is one of the ways to make [the real numbers](/read/dev.ana.line.equivalent-forms.six-promises) from the fractions. One must then say what it means that two sequences come close to each other, with fractions $\varepsilon$ only.

::drills added

## What colour is the horizon?

We have added a point to the lamps. Now let each lamp have a colour, or a brightness: to each lamp $n$ belongs a number $f(n)$. What does the horizon get?

If there is a brightness that fits, it must be the limit of $f(1), f(2), f(3), \dots$ But let the lamps be bright and dark in turn. Then nothing fits.

:::pause
Is this $f$ continuous on the space of the lamps, with $d(m, n) = \left|\tfrac1m - \tfrac1n\right|$?
+++
Yes, every $f$ is. The lamp $n$ has a positive distance from all others, at least $\tfrac1n - \tfrac1{n + 1}$. So if a point is closer to it than that, it is the lamp itself, and $f$ does not change at all.
:::

Each lamp is an island. Continuity is asked at each lamp separately, and there everything is in order. But it says nothing about the way to the horizon, because the horizon is not a point of the space.

:::atom ana.near.false-extends | Is it enough to be bounded?
Let $i : X \to Y$ be a completion of a metric space, and let $f$ be a bounded continuous function from $X$ to the real numbers. Then there is a continuous function $F$ on $Y$ with $F(i(x)) = f(x)$ for all $x$ in $X$.
:::

No. The lamps that are bright and dark in turn refute it. What helps is a promise with *one* $\delta$ for each $\varepsilon$, everywhere the same: that $f$ is [uniformly continuous][^uniform]. Then a sequence that settles is taken to a sequence that settles. If the values lie in a complete space, they converge there, and this is the value at the missing point.

::live ana-near/horizon

[^uniform]: For each $\varepsilon > 0$ there is a $\delta > 0$ such that $d(f(x), f(x')) < \varepsilon$ for *all* $x$ and $x'$ with $d(x, x') < \delta$. [We met this promise](/read/dev.ana.near.limits.distances-alone) when we asked which maps keep Cauchy sequences. (It is more than one needs. On the fractions $x^2$ is not uniformly continuous, and it can be continued to all real numbers.)

:::atom top.compact.extension | What is known on a dense part is known
Let $D$ be a dense subset of a metric space $X$, and let $f : D \to Z$ be a uniformly continuous map into a complete metric space. There is exactly one continuous map $F : X \to Z$ that agrees with $f$ on $D$. It is uniformly continuous. If $f$ keeps distances, so does $F$.
:::

*Proof.* Let $x$ be a point of $X$, and let $a_1, a_2, \dots$ in $D$ converge to $x$. A continuous $F$ must have the value $\lim f(a_n)$ at $x$. So there is at most one. Now take this as the definition of $F(x)$. The limit exists, as we have just seen. If $b_1, b_2, \dots$ in $D$ converges to $x$ as well, then $d(a_n, b_n)$ goes to $0$, and so does $d(f(a_n), f(b_n))$. So both give the same value. For $x$ in $D$ we may take the sequence $x, x, x, \dots$, so $F(x) = f(x)$.

Finally, let $\delta$ belong to $\varepsilon$ for $f$. If $x$ and $x'$ are closer than $\delta$, then so are $a_n$ and $a_n'$ for large $n$, if these converge to $x$ and $x'$. So their images are closer than $\varepsilon$, and in the limit $d(F(x), F(x')) \le \varepsilon$. And if $f$ keeps distances, then $d(f(a_n), f(a_n')) = d(a_n, a_n')$ for all $n$, and this passes to the limit. $\blacksquare$

::drills extend

## Two builders, one house

The first builder has made a completion $Y$ out of sequences, and the second a completion $Y'$ out of functions. Their points look quite different. Is it the same space?

Both contain $X$, by maps $i$ and $i'$. On $X$ we know which point of $Y$ belongs to which point of $Y'$: to $i(x)$ belongs $i'(x)$. This keeps distances. And $X$ is dense in $Y$, and $Y'$ is complete. So the theorem gives exactly one continuous map $\varphi : Y \to Y'$ that continues this. In the same way there is a map $\psi : Y' \to Y$ back.

:::aloud
$\varphi : Y \to Y'$ | phi, from Y to Y prime
$\psi \circ \varphi$ | psi after phi
:::

:::pause
Why does one arrive at the same point if one goes to $Y'$ by $\varphi$ and back by $\psi$?
+++
The map $\psi \circ \varphi$ from $Y$ to itself is continuous, and it leaves all points $i(x)$ alone. The identity does this too. But by the theorem there is only *one* continuous map from $Y$ to $Y$ that does so. So $\psi \circ \varphi$ is the identity. The other way round it is the same.
:::

:::atom top.compact.completion-unique | There is only one completion
Let $i : X \to Y$ and $i' : X \to Y'$ be completions of a metric space $X$. There is exactly one continuous map $\varphi : Y \to Y'$ with $\varphi(i(x)) = i'(x)$ for all $x$ in $X$. It matches the points of $Y$ and $Y'$ one to one, and it keeps distances.
:::

So one may speak of *the* completion. Nobody needs to remember how it was made. What did we use about $Y$ and $Y'$? Only that they are complete, that $i$ and $i'$ keep distances, and that maps out of $X$ can be continued to $Y$ and to $Y'$ in exactly one way, if they promise one $\delta$ for all and go into a complete space. This was no accident:

:::atom ana.near.completion-arrows | Known by the maps out of it
Let $X$ be a metric space, $Y$ a complete metric space, and let $i : X \to Y$ keep distances.

- If $i(X)$ is dense in $Y$, then for every uniformly continuous map $f$ from $X$ to a complete metric space $Z$ there is exactly one continuous map $F : Y \to Z$ with $F \circ i = f$.
- Conversely, suppose that for every complete $Z$ and every $f : X \to Z$ that keeps distances there is exactly one continuous $F : Y \to Z$ with $F \circ i = f$. Then $i(X)$ is dense in $Y$.
:::

The first part is the theorem on dense parts, told for $Y$. The second is the surprise. Suppose somebody never shows us the points of $Y$, and tells us only that $Y$ is complete, that $i$ keeps distances, and that every map that keeps distances, from $X$ into a complete space, continues in *exactly one* way to a continuous map on $Y$. Then $Y$ is the completion. If there were a point far from all of $X$, the maps [would be free there][^free], and there would be more than one way.

[^free]: This is only the idea. The proof looks at the set $Y_0$ of all limits of points of $i(X)$. It is complete. So there is a continuous map $r : Y \to Y_0$ that leaves $i(X)$ alone. Seen as a map into $Y$, it does the same as the identity on $i(X)$, so it *is* the identity. Hence $Y = Y_0$.

So the completion [is known by the maps out of it][^others]. And look again at the proof that there is only one. It has three lines: a map there, a map back, and nothing else can do what the identity does. No line asks what the points of $Y$ are.

[^others]: Other things are known in this way too: [the quotient of a ring](/read/dev.ring.quotient.kill.maps-out), and a module [with a given basis](/read/dev.mod.free.basis.exactly-one-way). [A product](/read/dev.cat.products.comparison.known-by-arrows) is known by the maps *into* it. The same three lines show each time that there is only one.

::drills arrows

## The laws move in

The dimmers of [the page before](/read/dev.ana.near.nested.nowhere-to-meet) were continuous curves, and the area was their distance. The switch was missing. Now we can add it, and everything else that is missing. But curves can also be added and multiplied by numbers. Can the new points?

Let $V$ be [a vector space with a length][^norm], and $Y$ its completion. If $v_n \to y$ and $w_n \to z$, then $y + z$ can only be the limit of $v_n + w_n$. This limit exists, for if two sequences settle, so do their sums. Other sequences with the limits $y$ and $z$ give the same, for the sums differ by as little as we like. With multiples it is the same. The length of $y$ is its distance from $0$. And the laws? Take $y + z = z + y$. It holds for the $v_n$ and $w_n$. Both sides converge, and so it holds for $y$ and $z$. The laws $\|ty\| = |t|\,\|y\|$ and $\|y + z\| \le \|y\| + \|z\|$ pass in the same way. That only $0$ has the length $0$ does not pass by itself. It holds because the length of $y$ is its distance from $0$, and in $Y$ different points have a positive distance.

[^norm]: A [norm](/read/dev.ana.near.unit-ball.no-dents) $\|v\|$, with the distance $\|v - w\|$.

:::atom ana.near.completion-normed | Sums and multiples move in too
Let $V$ be a normed space over the real numbers and $i : V \to Y$ its completion. There is exactly one way to add the points of $Y$ and to multiply them by numbers such that $Y$ is a normed space with the given distance and $i$ respects sums and multiples.
:::

A complete normed space is called a *Banach space*. So every normed space lies densely in a Banach space.

The other laws have passed for a general reason. If two expressions are continuous *on the whole space* and equal on a dense part, they are equal everywhere. The same holds for $\le$ between numbers. Other statements need not pass.

::drills laws

When a space with gaps is completed, something new comes into the world. The fractions with their usual distance become the real numbers. With [the halving distance][^halving] they become another system of numbers, in which $1 + 4 + 16 + \cdots = -\tfrac13$. And the continuous curves with the area become a space in which one can speak of switches and much worse. What its points are, one can say more exactly, but that is another story.

[^halving]: [We met it for whole numbers.](/read/dev.ana.near.limits.distances-alone) For [two different fractions](/atom/nt.padic.absolute-value) write the difference as $2^v \cdot \tfrac ab$ with odd $a$ and $b$. The distance is $\tfrac1{2^v}$, and $v$ may be negative.

:::recall guess
The table is enough. The horizon is one point, and its distance from the lamp $n$ is $\tfrac1n$.
:::

:::note
*Three lines.* There, back, and only one map can do what the identity does. You can use them wherever a thing is known by its maps.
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
3. Let $g$ be the way back. By the second part $\hat g \circ \hat f$ belongs to the identity of $X$. The identity of $Y$ belongs to it too, so they are equal. The same holds on the other side. So $\hat f$ is one to one and onto. If $g$ is only continuous, this may fail. Take for $f$ the map $h(x) = \frac x{1 + |x|}$ from the line to the numbers between $-1$ and $1$. It does not increase distances. The line is complete already, and the completion of the numbers between $-1$ and $1$ has two more points. So $\hat f$ is not onto.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A missing point has all its distances before it exists.
- To add it, let the wish be the point, or let the list of distances be the point.
- What happens on a dense part decides everything, if a map promises one $\delta$ for all and its values lie in a complete space.
- Two things that solve the same task of maps are matched in exactly one way: there, back, identity.
- Equations between continuous expressions pass to the limit. A $<$ may become an equality.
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
2. The map keeps distances. The set is closed on the line: each number outside has a positive distance from it. So it is complete. And $0$ is the limit of $\tfrac1n$, so the image is dense.
3. Those for which $f(1), f(2), f(3), \dots$ converges. If $F$ is a continuation, then $f(n) = F\left(\tfrac1n\right) \to F(0)$. If $f(n) \to c$, put $F(0) = c$. This is continuous at $0$, and at each $\tfrac1n$ there is nothing to show, since this point has a positive distance from all others.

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

On the strip the line becomes all $u$ with $-1 < u < 1$. This set is dense in the set with the two ends, which is closed on the line and so complete.

The points $c(x)$ lie on the circle with the centre $\left(0, \tfrac12\right)$ and the radius $\tfrac12$, for if $(u, v) = c(x)$, then $u^2 + v^2 = \frac{x^2 + x^4}{(1 + x^2)^2} = \frac{x^2}{1 + x^2} = v$. Every point of the circle except $N = (0, 1)$ is $c(x)$ for exactly one $x$, namely $x = \frac u{1 - v}$. The square of the distance of two points $p$ and $q$ of the plane is $|p|^2 + |q|^2 - 2(p_1q_1 + p_2q_2)$. Here $|c(x)|^2 = \frac{x^2}{1 + x^2}$. So the square of the distance of $c(x)$ and $c(y)$ is
$$\frac{x^2(1 + y^2) + y^2(1 + x^2) - 2xy - 2x^2y^2}{(1 + x^2)(1 + y^2)} = \frac{(x - y)^2}{(1 + x^2)(1 + y^2)} .$$
So $c$ keeps the distance $d''$. The circle is closed in the plane, so it is complete, and $N$ is a limit of the other points. So one point is added. On the circle [one leaves on the right and comes back from the left][^ends].
:::

[^ends]: ![ends]
  The line on a strip, with two ends, and on a circle, with one. The marks are whole numbers, on the strip all from $-12$ to $12$, on the circle only $0, \pm1, \pm2, \pm3, \pm5, \pm8$. The point $x$ of the line goes to the point of the circle on the straight line from $N$ to $x$.

:::write nothing proof | Nothing to add
Let $X$ be complete, and let $i : X \to Y$ be a completion of $X$. Show that $i(X) = Y$. What happens if one completes a completion?
+++ hint
Is $i(X)$ closed in $Y$?
+++
Let $y$ be a point of $Y$. Since $i(X)$ is dense, there are $x_n$ in $X$ with $i(x_n) \to y$. The $i(x_n)$ settle, and $i$ keeps distances, so the $x_n$ settle too. Since $X$ is complete, $x_n \to x$ for some $x$. Then $i(x_n) \to i(x)$. A sequence has only one limit, so $y = i(x)$.

So a completion of a completion adds nothing. To complete twice is the same as to complete once.
:::
