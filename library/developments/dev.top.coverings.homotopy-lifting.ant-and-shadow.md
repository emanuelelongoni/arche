---
id: dev.top.coverings.homotopy-lifting.ant-and-shadow
title: What can be lifted?
status: draft
commission: the reading "what-can-lifted" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.coverings.homotopy-lifting.ant-and-shadow/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

A wire rises above a ring like a spiral stair and makes two rounds. Its two ends do not belong to it. An ant sits on the wire, and its shadow falls straight down on the ring. You move the shadow along the ring, and the ant has to [stay above it][^ant], without jumping.

[^ant]: ![ant]
  The wire with two rounds and without its ends. The shadow is a point of the ring, and the ant is above it.

Can the ant always do so?

Now take a wire without ends, which winds around for ever upwards and downwards. *Near each point of the wire the two cases look exactly alike.*

:::write guess line | What makes the difference?
For which of the two wires can the ant always follow? And what would you ask about a wire, if looking near each of its points does not help?
:::

## Look from below

Describe the first wire by the numbers $t$ with $0 < t < 2$. The ant at height $t$ has the shadow $p(t) = e(t)$, where $e(t) = \cos 2 \pi t + i \sin 2 \pi t$. Let the ant sit at $\frac12$, and move the shadow *backwards* by half a round. The ant would have to go down to $0$, and $0$ does not belong to the wire. It falls off.

::live top-coverings/ant

Where is the bad place? Not on the wire. Near each of its points the wire lies over the ring like a straight copy. *The bad place is below.* Over the point $1$ of the ring there is one point of the wire, $t = 1$. Over every other point there are two. And over a small arc around $1$ one sees one whole copy of the arc, and two halves that end in the air.

:::atom top.coverings.covering | Evenly covered
Let $p$ be a continuous map from $E$ to $X$. An open set $U$ in $X$ is *evenly covered* if the part of $E$ over $U$ consists of disjoint open sets, the *sheets*, and $p$ maps each sheet homeomorphically onto $U$. The map $p$ is a *covering* if every point of $X$ lies in an evenly covered open set.

A *lift* of a continuous map $f$ from $Y$ to $X$ is a continuous map $\tilde f$ from $Y$ to $E$ with $p \circ \tilde f = f$. The points over $x$ are the *fibre* over $x$.
:::

For the wire without ends, $p(t) = e(t)$ for all real $t$, each open arc that is not the whole ring [is evenly covered][^endless]. Over it lie infinitely many copies, one in each storey.

[^endless]: ![endless]
  Over a short arc lie separate copies of it. Above a path in the ring there is one path from each copy of its beginning.

:::atom top.coverings.false-local-homeomorphism | Is it true?
"If a continuous map onto $X$ looks near each point of $E$ like a homeomorphism onto an open set, it is a covering."
:::

A map that looks like this near each point is called a *local homeomorphism*.

::drills evenly-covered

## Two ants that meet once

First we ask how many ways there are to follow a shadow. Here $p$ is a covering, from $E$ to $X$. Let $Y$ be a connected space, for example the time from $0$ to $1$, and let $g$ and $h$ be two lifts of the same map. Suppose that $g(y) = h(y)$ for one $y$.

*Paint a point of $Y$ green if $g$ and $h$ agree there, and red if they do not.* Take any point $y$, and an evenly covered set $U$ around its shadow. Near $y$ the lift $g$ stays in one sheet over $U$, and $h$ in one sheet. If it is the same sheet, both lifts agree near $y$, since a sheet has only one point over each point of $U$. If they are two different sheets, the lifts disagree near $y$, since sheets are disjoint. So no point lies at a border between green and red. [A connected space cannot be painted like this](/read/dev.top.connected.intervals.nobody-at-a-border) with both colours. One point is green, so all are.

:::atom top.coverings.unique-lift | Lifts are determined by one point
Let $p$ from $E$ to $X$ be a covering and $Y$ connected. If two lifts $g$ and $h$ of the same map from $Y$ to $X$ agree at one point of $Y$, then $g = h$.
:::

:::pause
Now count the points over each point of $X$. Choose a point $x$, and paint a point of $X$ green if as many points lie over it as over $x$, and red if not. What do you get if $X$ is connected?
+++
Over an evenly covered set there is one point in each sheet over every place. So the number of points does not change near any place. Again there is no border. *So over every point of $X$ there are equally many points.*
:::

:::atom top.coverings.sheets | The number of sheets
Let $p$ from $E$ to $X$ be a covering, and let $X$ be connected. Then all fibres have equally many points, finitely or infinitely many. This is the *number of sheets*.
:::

So counting alone shows that the wire with two rounds is not a covering.

## The ant can always follow

Let $p$ be a covering, and let a path run below, beginning under the ant. The time from $0$ to $1$ can be cut into finitely many pieces such that during each piece the shadow stays in one evenly covered set. For each time has a small interval around it during which the shadow stays in one evenly covered set. These intervals cover the time from $0$ to $1$, so there is [one margin for all of them](/read/dev.top.finite.induction.one-margin-for-all): every piece that is short enough lies in one of the intervals. No distance in $X$ is needed. *One step now means one sheet.* During each piece the ant stays in the sheet in which it is, and there it knows exactly where to go.

If the path is deformed, cut the square of the deformation, by the same argument, into small squares, each of which goes into one evenly covered set. Go through them row by row, from left to right. The first square is lifted into the sheet of the given point above its corner. Where a new square meets those that are done, along one side or two sides with a common corner, the lift is known already. This part is in one piece, so it lies in one sheet, and the new square is lifted into the same sheet. *That is why the pieces fit.*

:::atom top.coverings.homotopy-lifting | Paths and deformations can be lifted
Let $p$ from $E$ to $X$ be a covering.

(a) For each path $\gamma$ in $X$ and each point $e$ over its beginning there is exactly one lift of $\gamma$ that begins at $e$.

(b) If two paths in $X$ are homotopic with fixed ends, their lifts that begin at the same point also end at the same point, and they are homotopic with fixed ends.

(c) More generally let $F$ be a continuous map from $Y \times [0, 1]$ to $X$, for any space $Y$. A lift that is given at the time $0$ extends in exactly one way to a lift of $F$.
:::

Part (c) is called the *homotopy lifting property*. For its proof take a point $y$ of $Y$. For each time $t$ there are an open set $N_t$ around $y$ and an open interval $I_t$ around $t$ such that $F$ sends $N_t \times I_t$ into one evenly covered set. Finitely many of the intervals cover the time from $0$ to $1$. Let $N$ be the part that their sets $N_t$ have in common, and cut the time into pieces so short that each lies in one of these intervals. So during each piece $F$ sends $N$ into one evenly covered set. Now $Y$ need not be in one piece. Instead, before each piece of time make the open set around $y$ smaller, until the lift that is known so far lies in one sheet at this moment. This happens only finitely many times. Over each single point $y$ the lift is the lift of a path, and there is only one. So where two pieces of $Y$ overlap, the lifts agree.

:::pause
Why does the lift of the deformation in (b) not move the end?
+++
During the deformation the end below stands still. Above it the end of the lift moves continuously, always over the same point. The path that stands still at the point above is a lift of the path that stands still below. From this beginning there is only one lift, so the end does not move.
:::

:::recall guess
On the wire without ends the ant can always follow, and on the wire with two rounds it cannot. The question to ask is about a small neighbourhood *below*, and about everything that lies over it.
:::

## When is it enough to look from above?

One would like to save the first idea. Perhaps one has to require in addition that equally many points lie over every place? *For infinitely many this does not help.* Take a wire that begins at the height $0$, without its end, and winds upwards for ever. Over each place there are infinitely many points, and still an ant can fall off below.

For the same finite number, at least one, over every place it helps, if the space $E$ *above* is a Hausdorff space.

:::atom top.sheets.finite-fibres | Two cases in which it suffices
Let $E$ be a Hausdorff space and $p$ a continuous map from $E$ to $X$. Let every point of $E$ have an open neighbourhood that $p$ maps homeomorphically onto an open set in $X$.

(a) If all fibres have the same finite number $n \ge 1$ of points, $p$ is a covering.

(b) If $E$ is compact and $X$ is a Hausdorff space, $p$ is a covering, and its fibres are finite.
:::

:::pause
In (a) let $e_1, \dots, e_n$ be the points over $x$. How do you find an evenly covered set around $x$?
+++
Take disjoint open neighbourhoods $V_1, \dots, V_n$ of these points that $p$ maps homeomorphically onto open sets. Let $U$ be the part that all the images have in common. Over each point of $U$ there is a point in each $V_i$. *These are already $n$ points, so there are no others.* So over $U$ lie exactly the $n$ copies in the sets $V_i$.
:::

## Polynomials

This gives many examples, for with polynomials *one only has to count roots*. Let $f(z) = z^3 - 3z$. Over a complex number $w$ lie the solutions of $z^3 - 3z = w$. [A polynomial of degree $n \ge 1$ has a root](/read/dev.top.turns.zero-inside.five-rounds). Divide by the factor that belongs to it, and go on. So $f(z) - w$ is a product of $n$ factors $z - c_i$ and a number, here with $n = 3$. If the $c_i$ are different, there are three solutions. There are fewer exactly if there is a double root, and a double root is a zero of the derivative $3 z^2 - 3$: from $f(z) - w = (z - c) \, q(z)$ one gets $f'(c) = q(c)$, so $c$ is a root of $q$ too exactly if $f'(c) = 0$. So this happens [only for two values][^graph], $w = f(1) = -2$ and $w = f(-1) = 2$.

[^graph]: ![graph]
  The real graph of $z^3 - 3z$. Over a real $w$ between $-2$ and $2$ lie three real points. At the two marked heights two of them meet. Beyond them two of the three points have left the real line.

:::atom top.sheets.polynomials | Away from finitely many values
Let $f$ be a complex polynomial of degree $n \ge 1$. Let $S$ be the finite set of all values $f(c)$ with $f'(c) = 0$. Over the plane without $S$, the map $f$ is a covering with $n$ sheets. For $n \ge 2$ the map $f$ of the whole plane to itself is not a covering.
:::

Near a point where $f'(z) \ne 0$ the map is [a homeomorphism between open sets](/read/dev.ana.contract.banach.one-proof-many-spaces). Over each $w$ outside $S$ lie exactly $n$ points, by the same count. So the case of finite fibres with equally many points applies. If $n \ge 2$, the derivative has a root $c$, and over $f(c)$ lie fewer than $n$ points. The whole plane is connected, so there $f$ is not a covering.

::drills follow-the-path

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A map is a covering if every place below has a neighbourhood over which there lie only separate copies of it. This is a question about places below.
- Let two lifts of the same map through a covering be defined on a connected space. If they agree at one point, they agree everywhere.
- Through a covering, a path can be lifted from each point over its beginning, in exactly one way. A deformation can be lifted in exactly one way, if a lift is given at the time $0$.
- A map that looks right near each point above may still lose a path. If all fibres have the same finite number of points, at least one, and the space above is a Hausdorff space, this cannot happen.
- A polynomial is a covering away from the finitely many values at which roots meet.
:::

## Problems

:::write falls-off proof | Two roots that end in the air
Let $f(z) = z^3 - 3z$, and let $E$ be the plane without $1$ and $-1$. The map $f$ from $E$ to the whole plane is surjective, and near each point of $E$ it is a homeomorphism onto an open set.

(a) Show that this map is not a covering.

(b) Let $w(s) = 4s$ for $0 \le s \le 1$. Over $w(0) = 0$ lie the points $0$, $\sqrt3$ and $-\sqrt3$. From which of them does a lift of $w$ to $E$ begin?

(c) A path from $0$ to $4$ avoids the points $2$ and $-2$. Show that it has a lift to $E$ from each of the three points.
+++ hint
For (a), count.
+++ hint
For (b), draw the graph of $f$ over the real line. Which roots meet for $w = 2$?
+++
(a) Over $0$ lie three points of $E$. Over $2$ there is only one, for $z^3 - 3z - 2 = (z + 1)^2 (z - 2)$, and $-1$ has been taken out. The plane is connected, so in a covering all fibres would have equally many points.

(b) *Only from $\sqrt3$.* On the real numbers $z \ge 1$ the function $f$ is strictly increasing from $-2$ to infinity. Its inverse is continuous and gives a lift from $\sqrt3$. All its values are greater than $1$, since $w(s) > -2$. For $s < \frac12$ there is a real solution of $f(z) = w(s)$ between $-1$ and $1$, which begins at $0$, and one below $-1$, which begins at $-\sqrt3$. Both depend continuously on $s$ and tend to $-1$ for $s \to \frac12$. Suppose that a lift to $E$ begins at one of these points. For $s < \frac12$ the path $w$ stays in the plane without $2$ and $-2$, and there $f$ is a covering. So the lift agrees with the real solution for $s < \frac12$. By continuity its value at $\frac12$ is $-1$. But $-1$ is not in $E$.

(c) Over the plane without $2$ and $-2$ the map $f$ is a covering, and the space above is a part of $E$ that contains the three points. There the path can be lifted from each of them.
:::

:::write memory proof | From memory
Let $p$ from $E$ to $X$ be a covering, let $Y$ be connected, and let $g$ and $h$ be continuous maps from $Y$ to $E$ with $p \circ g = p \circ h$. Prove that $g = h$ if they agree at one point. Then give an example with a space $Y$ that is not connected.
+++ hint
Show that the set where they agree is open, and that its complement is open.
+++
Let $A$ be the set of all $y$ with $g(y) = h(y)$. Let $y$ be any point of $Y$. Let $U$ be an evenly covered open set that contains $p(g(y))$, and let $V$ and $V'$ be the sheets over $U$ that contain $g(y)$ and $h(y)$. The set $N = g^{-1}(V) \cap h^{-1}(V')$ is open and contains $y$.

If $y \in A$, then $V = V'$, for sheets are disjoint. On $N$ both $g$ and $h$ have values in $V$, with the same images under $p$, and $p$ is injective on $V$. So $g = h$ on $N$, and $N \subseteq A$.

If $y \notin A$, then $V \ne V'$, since $g(y)$ and $h(y)$ lie over the same point and $p$ is injective on each sheet. So $V$ and $V'$ are disjoint, and $g$ and $h$ agree nowhere on $N$.

So $A$ and its complement are open. As $Y$ is connected and $A$ is not empty, $A = Y$.

For the example let $Y$ consist of two separate points $1$ and $2$, let $p(t) = e(t)$ on the real line, let $g$ be $0$ at both points, and $h(1) = 0$, $h(2) = 1$. Both are lifts of the same map, they agree at one point, and they are different.
:::

:::write above-and-below proof | What goes up, and what comes down?
Let $p$ from $E$ to $X$ be a covering, and let $p$ be surjective.

(a) Show that $E$ is a Hausdorff space if $X$ is one.

(b) Show that $E$ is compact if $X$ is compact and all fibres are finite. You may assume that $X$ is a Hausdorff space.

(c) Show that all fibres are finite if $E$ is compact and $X$ is a Hausdorff space.
+++ hint
For (a), two points may lie over the same place or over different places.
+++ hint
For (b), each point $x$ has an evenly covered neighbourhood $U$, and inside it a smaller neighbourhood whose closure is compact and lies in $U$.
+++
(a) Let $e \ne e'$. If $p(e) \ne p(e')$, take disjoint open sets around these two points of $X$. Their inverse images are open and disjoint. If $p(e) = p(e')$, both lie over one evenly covered set, in two different sheets, and sheets are open and disjoint.

(b) Let $x \in X$, and let $U$ be an evenly covered open set that contains $x$. The sheets over $U$ correspond to the points over $x$, so there are finitely many. The set $X \setminus U$ is closed, so it is compact. In a Hausdorff space [a point and a compact set that does not contain it can be separated](/atom/top.sep.compact) by disjoint open sets $W$ and $V$, with $x \in W$ and $X \setminus U \subseteq V$. The closure $K$ of $W$ lies in $X \setminus V$, and so in $U$. The set $K$ is compact. In each sheet the part over $K$ is homeomorphic to $K$, so it is compact. So $p^{-1}(K)$ is a union of finitely many compact sets, and it is compact. Finitely many of the sets $W$ cover $X$. So $E$ is a union of finitely many compact sets.

(c) The fibre over $x$ is the inverse image of a closed point, so it is closed in $E$ and compact. Each of its points has a neighbourhood that contains no other point of the fibre, namely its sheet over an evenly covered set. Finitely many of these sheets cover the fibre, so it is finite.
:::
