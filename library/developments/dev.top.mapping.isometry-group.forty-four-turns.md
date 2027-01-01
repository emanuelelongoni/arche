---
id: dev.top.mapping.isometry-group.forty-four-turns
title: Can the symmetries of a compact space run away?
status: draft
commission: the reading "can-symmetries-run-away" of the inquiry "function-spaces" in docs/proposals/levels
mathematics: dev.top.mapping.isometry-group.forty-four-turns/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Turn a disc by the angle $1$, about $57.3$ degrees, again and again. It never comes back exactly, because $\pi$ is irrational. But after $44$ turns it is [off by only about one degree][^marks], for $44$ is nearly $14 \pi \approx 43.982$.

[^marks]: ![marks]
  The mark after $0, 1, 2, \dots, 44$ turns by the angle $1$. The last one stands beside the start.

This is not a special gift of the number $\pi$. Take any angle. Cut the circle into $360$ arcs of one degree, each with one of its ends, and look where the mark on the disc stands after $0, 1, 2, \dots, 360$ turns. These are $361$ positions, so two of them lie in the same arc, say after $i$ and after $j$ turns with $i < j$. Take back the first $i$ turns. *Then the mark is less than one degree from its start after $j - i$ turns.*

::live top-mapping/turns

So the number $360$ serves for every angle, and it was known before the angle was named.

Now take a space without an axis and without angles. Its points are all endless lists of the digits $0$ and $1$. Two different lists have the distance $\frac1{2^n}$ if the first place at which they differ is the $n$th. A *symmetry* is a map of the space to itself that keeps all distances.

:::write guess line | Who comes back?
Repeat a symmetry of this space again and again. Is there a number $N$ such that every symmetry, after at most $N$ repetitions, has brought *all* lists back nearly to their places at once?
:::

## Waiting for everybody

One would like to argue like this. Each single point comes back near its place at some time. So one only has to wait for all of them.

But there are infinitely many points, and a time that is good for one point may be bad for another. For example, change the second digit of exactly those lists that begin with $1$. This is a symmetry. After one step all lists that begin with $0$ are at home, and all others are $\frac14$ away. In the disc this did no harm, since all points turn together. *We need one time that is good for all points*, and then we should not look at the points at all.

:::pause
Try it with the lists. If two lists agree at the first $n$ places, what can you say about their images under a symmetry $f$? What does $f$ do with the $2^n$ possible beginnings of length $n$?
+++
Two different lists agree at the first $n$ places exactly if their distance is at most $\frac1{2^{n+1}}$. The symmetry keeps the distance, so their images agree at the first $n$ places too. Hence the beginning of $f(x)$ of length $n$ depends only on that of $x$, and different beginnings go to different ones. *The symmetry permutes the $2^n$ beginnings.* A permutation of finitely many things comes back.
:::

How long does it take? Suppose that $g$, some repetition of $f$, leaves all beginnings of length $n - 1$ as they are. Then on the beginnings of length $n$ it can only change the last digit, and doing this twice changes nothing. So if $2^{n-1}$ repetitions of $f$ fix all beginnings of length $n - 1$, then $2^n$ repetitions fix all beginnings of length $n$. *After $2^n$ repetitions of any symmetry, each list agrees with its start at the first $n$ places.* One number serves for all lists and for all symmetries.

::drills nearly-back

## The symmetries as points

Is this an accident of the lists? Let $X$ be any compact metric space that is not empty, with the distance $d$. Its symmetries, also called *isometries*, are maps from $X$ to $X$. So they are points of the space $C(X, X)$ with the greatest distance

$$D(f, g) = \max_{x \in X} d(f(x), g(x)).$$

"All points of $X$ are nearly back after $n$ repetitions" is now a sentence about two points of this space. It says that $D(f^n, \mathrm{id})$ is small, where $\mathrm{id}$ is the map that moves nothing.

How large is the set of all symmetries? Look for [a common margin](/read/dev.top.mapping.ascoli.notes-in-a-grid). If $d(x, y) < \varepsilon$, then $d(f(x), f(y)) < \varepsilon$ for *every* symmetry $f$. So for the error $\varepsilon$ the ball of radius $\varepsilon$ is a common margin for all symmetries. The values lie in the compact space $X$. So the closure of the set of symmetries is compact. And the set is closed, for the condition $d(f(x), f(y)) = d(x, y)$ is kept in a limit.

:::atom top.mapping.isometry-group | The symmetries of a compact metric space
Let $X$ be a nonempty compact metric space, and let $\operatorname{Iso}(X)$ be the set of all maps of $X$ to itself that keep all distances, with the distance $D$.

(a) $\operatorname{Iso}(X)$ is a group and a compact space, and composing and inverting are continuous.

(b) For each $\varepsilon > 0$ there is a number $N$ such that for each $f$ in $\operatorname{Iso}(X)$ there is an $n$ with $1 \le n \le N$ and
$$d(f^n(x), x) < \varepsilon \quad \text{for all } x \in X.$$
:::

That it is a group needs a word. A map that keeps distances never sends two points to one. That it reaches every point is true because $X$ is compact, and it has been [a problem elsewhere](/read/dev.top.compact.three-forms.one-more-axis). In $\operatorname{Iso}(X)$ one can move whole pairs of maps without changing their distance:

$$D(h \circ f, \, h \circ g) = D(f, g) = D(f \circ h, \, g \circ h).$$

The first equation holds because $h$ keeps distances. The second holds because $h$ reaches every point, so that the same places are looked at in another order. From this it follows easily that composing and inverting are continuous.

## Two in the same drawer

Now the argument of the circle can be repeated, with small sets of maps in the place of the arcs.

:::pause
Let $\varepsilon > 0$. Prove (b). Which sets take the place of the $360$ arcs, and why are finitely many enough?
+++
Since $\operatorname{Iso}(X)$ is compact, finitely many balls with the radius $\frac\varepsilon2$ cover it, say $N$ of them. Let $f$ be any symmetry. The $N + 1$ maps $\mathrm{id}, f, f^2, \dots, f^N$ lie in these $N$ balls. So two of them, $f^i$ and $f^j$ with $i < j$, lie in the same ball, and $D(f^i, f^j) < \varepsilon$. Take back $f^i$. For $n = j - i$ we get
$$D(\mathrm{id}, f^n) = D(f^i, \, f^i \circ f^n) = D(f^i, f^j) < \varepsilon.$$
:::

*The number $N$ is found before the symmetry is named.* It is the number of small balls that cover the group. It does not depend on $f$, and it counts nothing that has to do with repeating.

:::recall guess
Yes, there is such a number. For the lists it can even be written down, $2^n$ for an agreement at the first $n$ places. For every compact metric space it is there because its symmetries form a compact set, and infinitely many powers cannot all stay away from each other in it.
:::

:::pause
To take a symmetry back one needs its inverse. Show that instead one can simply go on: some power $f^m$ with $m \ge 1$ is as near to $f^{-1}$ as you like.
+++
Apply (b) to the symmetry $f^2$. This gives $k \ge 1$ with $D(f^{2k}, \mathrm{id}) < \varepsilon$. Let $m = 2k - 1$, so $m \ge 1$. Apply $f^{-1}$ to both maps. The distance stays the same, so $D(f^m, f^{-1}) = D(f^{2k}, \mathrm{id}) < \varepsilon$. With $f$ in the place of $f^2$ one might get the power $1$, and then $m$ would be $0$.
:::

## Who does run away?

*On a space that is not compact* symmetries can run away. The shift $x \mapsto x + 1$ of the line keeps all distances, and no point ever comes back.

*On a compact space a map that does not keep distances* can run away as well. Let $h(x) = x^2$ on $[0, 1]$. It is a homeomorphism, but its repetitions drag every point except $1$ towards $0$. The powers $h^n$ have no common margin at $1$. One might suspect that only the distance was chosen badly, and that $h$ keeps some other distance that gives the same open sets. One of the problems decides this.

::drills who-runs-away

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To say that all points are nearly back at once, regard the map as one point of a space of maps.
- Maps that keep distances have a common margin for nothing: for the error $\varepsilon$ take all points closer than $\varepsilon$. So the symmetries of a compact metric space form a compact group.
- Finitely many small sets cover this group. Two of the first powers lie in the same set, and because distances are kept one can take the common part back.
- For each error $\varepsilon$ there is one bound $N$ for all symmetries. Each symmetry has its own number $n$ between $1$ and $N$, after which all points are closer than $\varepsilon$ to their starts.
:::

## Problems

:::write memory proof | From memory
Let $X$ be a nonempty compact metric space, and suppose that the set $G$ of its symmetries is compact for the distance $D$. Prove that for each $\varepsilon > 0$ there is a number $N$ such that every $f \in G$ has a power $f^n$ with $1 \le n \le N$ and $D(f^n, \mathrm{id}) < \varepsilon$. Mark the place at which you use that $f$ keeps distances.
+++ hint
Cover $G$ first, and name $f$ afterwards.
+++
Finitely many balls of radius $\frac\varepsilon2$ cover the compact set $G$. Let $N$ be their number. Now let $f \in G$. Two of the $N + 1$ maps $\mathrm{id}, f, \dots, f^N$ lie in the same ball, say $f^i$ and $f^j$ with $0 \le i < j \le N$. So $d(f^i(x), f^j(x)) < \varepsilon$ for all $x$. Let $n = j - i$. Since $f^i$ *keeps distances*,
$$d(x, f^n(x)) = d \bigl( f^i(x), f^i(f^n(x)) \bigr) = d(f^i(x), f^j(x)) < \varepsilon$$
for all $x$. And $1 \le n \le N$.
:::

:::write clocks proof | Several clocks at once
Let $\alpha_1, \dots, \alpha_m$ be real numbers, and let $q \ge 1$ be a whole number.

(a) Show that there is a whole number $n$ with $1 \le n \le q^m$ such that each of the numbers $n \alpha_1, \dots, n \alpha_m$ differs from an integer by less than $\frac1q$.

(b) A room has three clocks, each with one hand. Each hand turns with a constant speed, and they go round in $1$ hour, in $\sqrt2$ hours and in $\sqrt3$ hours. All hands stand at the top. Show that within the next $10000$ hours there is a time, at least one hour later, at which all three are less than $\frac1{100}$ of a round away from the top again.
+++ hint
Cut the cube of all lists of $m$ numbers from $0$ up to but without $1$ into $q^m$ small cubes.
+++ hint
In (b) look only at the full hours.
+++
(a) For $j = 0, 1, \dots, q^m$ let $p_j$ be the list of the numbers $j \alpha_i - \lfloor j \alpha_i \rfloor$, where $\lfloor y \rfloor$ is the greatest integer that is at most $y$. Cut the cube of all lists with $0 \le y_i < 1$ into $q^m$ cubes with the side $\frac1q$. Two of the $q^m + 1$ lists lie in the same small cube, say $p_j$ and $p_k$ with $j < k$. For each $i$ the numbers $j \alpha_i$ and $k \alpha_i$ then differ by an integer up to an error less than $\frac1q$. So $n = k - j$ is as required.

(b) After $n$ full hours the first hand is exactly at the top. The others have made $\frac n{\sqrt2}$ and $\frac n{\sqrt3}$ rounds. By (a) with $m = 2$ and $q = 100$ there is such an $n$ with $1 \le n \le 10000$.

That such an $n$ exists is a theorem of Dirichlet. The space behind it is a product of $m$ circles, and the symmetry turns each of them by its own angle.
:::

:::write hidden proof | A hidden distance
Let $X$ be a nonempty compact metric space with the distance $d$, and let $G$ be a group of homeomorphisms from $X$ to $X$.

(a) Suppose that $G$ has a common margin at each point for each error. Show that $d'(x, y) = \sup_{g \in G} d(g(x), g(y))$ is a distance that gives the same open sets, and that every $g \in G$ keeps it.

(b) Suppose conversely that some distance $d'$ gives the same open sets and is kept by every $g \in G$. Show that $G$ has a common margin at each point for each error, measured by $d$.

(c) Is there a distance on $[0, 1]$ that gives the usual open sets and is kept by $x \mapsto x^2$?
+++ hint
For (b), the identity from $X$ with $d'$ to $X$ with $d$ is uniformly continuous. Why?
+++
(a) A compact space is bounded, so $d'(x, y)$ is a real number. It is symmetric and satisfies the triangle inequality, since each $d(g(x), g(y))$ does. The identity belongs to $G$, so $d' \ge d$. Hence $d'(x, y) = 0$ only for $x = y$, and each set that is open for $d$ is open for $d'$. Conversely let $x$ and $\varepsilon > 0$ be given, and let $U$ be a common margin at $x$ for $\frac\varepsilon2$. For $y \in U$ we get $d'(x, y) \le \frac\varepsilon2 < \varepsilon$. So each set that is open for $d'$ is open for $d$. For $h \in G$ the maps $g \circ h$ with $g \in G$ are again all the maps of $G$. So $d'(h(x), h(y)) = d'(x, y)$.

(b) The identity from $X$ with $d'$ to $X$ with $d$ is continuous, and $X$ is compact. So it is uniformly continuous. For $\varepsilon > 0$ there is $\delta > 0$ such that $d'(x, y) < \delta$ implies $d(x, y) < \varepsilon$. Let $U$ be the set of all $y$ with $d'(x, y) < \delta$. It is open. For $y \in U$ and $g \in G$ we have $d'(g(x), g(y)) = d'(x, y) < \delta$, so $d(g(x), g(y)) < \varepsilon$.

(c) No. Let $h(x) = x^2$. Whoever keeps a distance keeps it also when repeated and when inverted. So the group of all powers of $h$ would keep it, and by (b) this group would have a common margin at $1$ for the error $\frac12$. But $h^n(1) = 1$, and for each $y < 1$ we have $h^n(y) = y^{2^n} \to 0$.
:::
