---
id: dev.top.filters.filters-suffice.close-enough
title: What does a limit remember of a family?
status: draft
commission: the reading "what-a-filter-remembers" of the inquiry "convergence" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.filters.filters-suffice.close-enough/checks/
mathematics: dev.top.filters.filters-suffice.close-enough/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Calculus is full of limits, and each kind comes with its own definition. There is one for $n \to \infty$, one for $t \to \infty$, one for $t \to 0$, and one for $t \to 0$ from the right. Each time there is a new game with $N$, with $r$ or with $\delta$. How many definitions does one have to learn?

One is enough. Read these lines slowly.

- $a_n \to y$: for every open set $V$ around $y$ there is an $N$ such that $a_n$ lies in $V$ for all $n$ in $\lbrace N, N + 1, \dots \rbrace$.
- $f(t) \to y$ for $t \to \infty$: for every open set $V$ around $y$ there is an $r$ such that $f(t)$ lies in $V$ for all $t$ in $(r, \infty)$.
- $f(t) \to y$ for $t \to 0$ from the right: for every open set $V$ around $y$ there is an $r > 0$ such that $f(t)$ lies in $V$ for all $t$ in $(0, r)$.

It is the same sentence three times: *for every open set $V$ around $y$ there is a set $B$ in a certain family, such that $f$ sends all of $B$ into $V$.* What changes is only [the family][^families]. It says what "far enough" or "close enough" means.

[^families]: ![families]
  Four families, with three sets of each. In each of them the sets shrink. In the first the dots are the natural numbers from some place on. In the others hollow circles are left out, and in the last two the full dot is $0$.

:::pause
Why does the last family in the picture belong to the ordinary limit $f(t) \to y$ for $t \to 0$? Then invent a family for a limit that you have never seen in a book.
+++
The sets are $(-r, r)$ without the point $0$, for all $r > 0$. So $f(t)$ is to lie in $V$ for all $t \ne 0$ that are nearer than $r$ to $0$. The value at $0$ itself does not count.

There are many answers to the second question. One may take the sets of all $(s, t)$ in the plane with $s > r$ and $t > r$. This is the limit of $f(s, t)$ when both numbers tend to infinity, with no rule which goes first. Or take, for each $k$, the set of all positive whole numbers that are divisible by each of $1, 2, \dots, k$. Then the sequence $a_n$ is asked only at places that become more and more divisible.
:::

## Which families are allowed?

May the family be anything? Let us see what we want to do with it. The first theorem on limits says that a real function has at most one. Suppose that $f$ tends to $y$ and also to $z$, and that there are open sets $V$ around $y$ and $W$ around $z$ without a common point. Then $f$ sends some set $B$ of the family into $V$ and some set $B'$ into $W$. A point that lies in both $B$ and $B'$ would be sent into both, and that cannot be. So we need that $B$ and $B'$ always have a common point.

If we want to add two limits, we need still more: a whole set of the family inside both $B$ and $B'$. Then what is true on $B$ and what is true on $B'$ is true together, on this set.

:::atom top.filters.base | Families that say "close enough"
A *filter base* on a set $X$ is a family $\mathcal B$ of subsets of $X$, not empty, such that

- no member of $\mathcal B$ is empty;
- if $B$ and $B'$ belong to $\mathcal B$, then some member of $\mathcal B$ lies in $B \cap B'$.
:::

In all our examples the second rule is clear, for of any two sets of the family one lies in the other.

Two families can say the same. For $t \to \infty$ one may take all $(r, \infty)$, or only $(1, \infty), (2, \infty), (3, \infty), \dots$ The second family contains far fewer sets. But if $f$ sends some $(r, \infty)$ into $V$, then it also sends some $(n, \infty)$ into $V$. To see that they say the same, let us collect not only the sets of the family but [everything that is large enough to contain one][^generated].

[^generated]: Such a set $S$ contains all $t$ that are "close enough". One could say: from some moment on we are in $S$.

:::atom top.net.filter | Filters
A *filter* on $X$ is a family $\mathcal F$ of subsets of $X$, not empty, such that

- if $S$ belongs to $\mathcal F$, then so does every set between $S$ and $X$;
- if $S$ and $T$ belong to $\mathcal F$, then so does $S \cap T$.

It is *proper* if $\varnothing$ does not belong to it.
:::

You may have [met filters before][^record], as records. Here they come from another side.

[^record]: A net is a family of points whose steps need not form a sequence. Its record consists of all sets in which it finally stays, and this is a filter. [What replaces sequences when sequences are not enough?](/read/dev.top.net.recover.stages)

The sets that contain a member of a filter base $\mathcal B$ form a proper filter. For if $S$ contains $B$ and $T$ contains $B'$, then $S \cap T$ contains a member inside $B \cap B'$. And the empty set contains no member. We say that $\mathcal B$ *generates* it. Both families for $t \to \infty$ generate the same filter: all sets of real numbers that contain everything beyond some point. This is what the phrase "$t \to \infty$" means, once we have freed it from the accident of a chosen family.

So the first example gives all sets of natural numbers that miss only finitely many of them. And the open sets around a point $x$ generate the filter $\mathcal N(x)$ of all [neighbourhoods][^neighbourhoods] of $x$.

[^neighbourhoods]: A set $N$ is a neighbourhood of $x$ if some open set contains $x$ and lies in $N$. [Which sets lie all around a point?](/read/dev.top.nearness.axioms.all-around)

::drills families

## One definition of a limit

A filter lives on the set where $f$ is defined. The limit lives in the target. So we have to carry the filter over. Which sets $V$ of the target shall belong to the new filter? Those for which $f(t)$ lies in $V$ for all $t$ in some set of the old one.

:::atom top.filters.base | The image of a filter
Let $f : X \to Y$ be a function and $\mathcal F$ a filter on $X$. The *image* $f_* \mathcal F$ consists of all subsets $V$ of $Y$ for which the set $f^{-1}(V)$ belongs to $\mathcal F$. It is a filter on $Y$. It contains $Y$, since $f^{-1}(Y) = X$. If $V \subseteq W$, then $f^{-1}(V) \subseteq f^{-1}(W)$. And $f^{-1}(V \cap W) = f^{-1}(V) \cap f^{-1}(W)$.
:::

:::aloud
$f_* \mathcal F$ | the image of the filter F under f
$f^{-1}(V)$ | f inverse of V
$\mathcal N(x)$ | N of x, the neighbourhoods of x
:::

:::atom top.net.limits | Convergence
A filter $\mathcal G$ on a space $Y$ *converges* to a point $y$ if every open set around $y$ belongs to $\mathcal G$.
:::

And here is the one definition. *The function $f$ has the limit $y$ along the filter $\mathcal F$ if $f_* \mathcal F$ converges to $y$.* If $\mathcal F$ is generated by one of our families, this says the same as the sentence from the beginning: for every open $V$ around $y$ the set $f^{-1}(V)$ contains a member $B$ of the family, and this means that $f$ sends all of $B$ into $V$.


::live top-filters/own-limit
There is a case that many books on calculus do not count among the limits. Take the filter $\mathcal N(x)$ of all neighbourhoods of $x$, with $x$ itself. Then $f$ has the limit $f(x)$ along $\mathcal N(x)$ if and only if [$f$ is continuous at $x$][^continuous].

[^continuous]: For every open set $V$ around $f(x)$ the set $f^{-1}(V)$ is to be a neighbourhood of $x$. This is the definition of continuity at a point.

:::pause
If a filter base $\mathcal B$ generates $\mathcal F$, one would like to take the sets $f(B)$ as a base of the image. Why is that allowed? And why did we not define the image as the family of all $f(S)$ with $S$ in $\mathcal F$?
+++
The set $f(B)$ lies in $V$ if and only if $B$ lies in $f^{-1}(V)$. So the sets $V$ that contain some $f(B)$ are the sets for which $f^{-1}(V)$ contains some $B$, that is, belongs to $\mathcal F$. No $f(B)$ is empty, since $B$ is not. And if $B''$ lies in $B \cap B'$, then $f(B'')$ lies in $f(B) \cap f(B')$.

The sets $f(S)$ alone need not form a filter. If $f$ does not reach all of $Y$, then the whole of $Y$ is not among them.
:::

::drills limits

## Filters see everything

On the last page a lamp stood for every real number. The picture $u$ with all lamps on touched the set $A$ of all pictures with countably many lamps on, but no sequence in $A$ [led to it][^lamps]. What does a filter say?

[^lamps]: In each picture of $A$ only countably many lamps are on. So a sequence in $A$ collects only countably many lamps. [What can sequences see?](/read/dev.top.filters.first-countable.a-lamp-for-every-number)

For every finite set $E$ of lamps let $B_E$ be the set of all pictures in $A$ in which the lamps of $E$ are on. No $B_E$ is empty, and $B_E \cap B_{E'}$ is $B_{E \cup E'}$. So we have a filter base on the set of all pictures, with one member for each finite set of lamps. The filter that it generates contains $A$. It converges to $u$, because an open set around $u$ contains, for some finite $E$, all pictures in which the lamps of $E$ are on, and so it contains $B_E$. Nobody had to choose a picture, and nothing had to be put on a list.

This works in every space.

:::atom top.filters.filters-suffice | Filters see the whole topology
Let $X$ and $Y$ be spaces.

1. A point $x$ lies in the closure of a set $A$ if and only if some proper filter that contains $A$ converges to $x$.
2. A function $f : X \to Y$ is continuous at $x$ if and only if $f_* \mathcal F$ converges to $f(x)$ for every proper filter $\mathcal F$ that converges to $x$.
3. $X$ is a Hausdorff space if and only if no proper filter converges to two different points.
:::

Put the proofs next to those for sequences. There one had to choose a point from each set of a list. Here [we take the sets themselves][^sets].

[^sets]: ![sets]
  A line in which the point $0$ has been replaced by two points $x$ and $y$. The open set $U$ consists of the shaded pieces and $x$, and $V$ of the shaded pieces and $y$. Each open set around $x$ meets each open set around $y$. The common parts form a filter base, and its filter converges to both.

*Closure.* If $x$ touches $A$, then no set $N \cap A$ with a neighbourhood $N$ of $x$ is empty. These sets form a filter base, and its filter contains $A$ and all neighbourhoods of $x$. Conversely let a proper filter contain $A$ and converge to $x$. For every open $U$ around $x$ it contains $U \cap A$. So $U \cap A$ is not empty.

*Continuity.* Let $f$ be continuous at $x$, and let $\mathcal F$ converge to $x$. If $V$ is an open set around $f(x)$, then $f^{-1}(V)$ contains an open set around $x$. This set belongs to $\mathcal F$, so $f^{-1}(V)$ does too, and $V$ belongs to $f_* \mathcal F$. Conversely try only one filter, $\mathcal N(x)$ itself. It is proper, and it converges to $x$. If $f_* \mathcal N(x)$ converges to $f(x)$, then $f$ is continuous at $x$, as we have seen.

*One limit only.* If open sets $U$ around $x$ and $V$ around $y$ have no common point, then no proper filter contains both. If there are no such sets, then all $U \cap V$ form a filter base, and its filter converges to $x$ and to $y$.

The limits of a filter in a space with [instruments][^instruments] can be read off the instruments, as one would hope.

:::atom top.filters.filters-suffice | Limits by coordinates
Let $X$ have the coarsest topology for which given functions $f_i : X \to Y_i$ are continuous. Its open sets are open in every other topology with this property. A filter $\mathcal F$ on $X$ converges to $x$ if and only if $(f_i)_* \mathcal F$ converges to $f_i(x)$ for every $i$. In particular a filter on a product converges to $x$ if and only if its image in each factor converges to the coordinate of $x$.
:::

[^instruments]: Functions out of a set that decide its topology, such as the coordinates of a product. [What topology does a construction deserve?](/read/dev.top.built.initial.every-open-set-has-a-price)

One direction is the first half of the proof on continuity, which has not used that $\mathcal F$ is proper. For the other, an open set around $x$ contains the intersection of finitely many sets $f_i^{-1}(V_i)$, with $V_i$ an open set around $f_i(x)$. Each of these sets belongs to $\mathcal F$, because $V_i$ belongs to $(f_i)_* \mathcal F$. So their intersection does too.

::drills count

## Which demands can be met together?

A filter is a collection of demands: close to $x$, in $A$, beyond every bound. Sometimes one starts with a list of wishes and asks whether *any* proper filter grants them all. If finitely many of the wishes contradict each other, then none does. Surprisingly, nothing else can go wrong.

:::atom top.filters.bases | Wishes without contradiction
Let $X$ be a non-empty set, and $\mathcal S$ a family of subsets of $X$. Some proper filter on $X$ contains all members of $\mathcal S$ if and only if any finitely many members of $\mathcal S$ have a common point.
:::

If a proper filter contains them, it contains the intersection of any finitely many of them, and this is not empty. Conversely the intersections of finitely many members form a filter base, together with $X$ itself.

All members together need not have a common point. The sets $(r, \infty)$ have none. And yet there is a proper filter that contains them all, and it leads to a place that does not exist among the numbers. This is the strength of filters. They speak of points that are not there, as long as nobody finds a contradiction in finitely many steps.

:::note
*The other way up.* The complements of the sets of a filter are "small" sets. A part of a small set is small, and two small sets together are small. This looks like [an ideal in a ring](/read/dev.ring.quotient.kill.maps-out), and it is one, in the ring of all subsets of $X$. (There $S + T$ consists of the points that lie in exactly one of the two sets, and the product is $S \cap T$.) Two sets are equal modulo the ideal if they agree on some member of the filter.
:::

::drills wishes

:::write whole-proof proof | Touching and filters
Let $A$ be a subset of a space $X$. Without looking back, prove that $x$ lies in the closure of $A$ if and only if some proper filter that contains $A$ converges to $x$. Then use this to prove: if $f : X \to Y$ is continuous and $x$ lies in the closure of $A$, then $f(x)$ lies in the closure of $f(A)$.
+++ hint
Which sets should the filter contain? Do they form a filter base?
+++ hint
For the second part take the image of the filter.
+++
Let $x$ lie in the closure of $A$. For each neighbourhood $N$ of $x$ the set $N \cap A$ is not empty. The sets $N \cap A$ form a filter base, because $(N \cap A) \cap (N' \cap A) = (N \cap N') \cap A$, and $N \cap N'$ is a neighbourhood of $x$. The filter that they generate is proper. It contains $A$, since $X$ is a neighbourhood of $x$, and it contains every open set around $x$. So it converges to $x$.

Conversely let $\mathcal F$ be a proper filter that contains $A$ and converges to $x$. If $U$ is an open set around $x$, then $U$ and $A$ belong to $\mathcal F$, so $U \cap A$ does too, and it is not empty. So $x$ lies in the closure of $A$.

Now let $f$ be continuous. Take a proper filter $\mathcal F$ that contains $A$ and converges to $x$. Its image converges to $f(x)$, because $f$ is continuous at $x$. The image is proper, because $f^{-1}(\varnothing) = \varnothing$ does not belong to $\mathcal F$. And it contains $f(A)$, because $f^{-1}(f(A))$ contains $A$. By the first part $f(x)$ lies in the closure of $f(A)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The limits of calculus at a point, from one side and at infinity are one definition. What changes is the family of sets that says "close enough".
- A proper filter is such a family, freed from the accident of how one describes it.
- A function has a limit along a filter if the image of the filter converges.
- Filters find the closure of every set, test every function for continuity, and tell whether limits are unique, in every space.
- Take the neighbourhoods themselves, and no point has to be chosen.
- Wishes can be granted by a proper filter if no finitely many of them contradict each other.
:::

## Problems

:::write one-proof proof | One proof for all limits
Let $\mathcal F$ be a proper filter on a set $X$, and let $f$ and $g$ be real functions on $X$ with the limits $a$ and $b$ along $\mathcal F$. Show that $f + g$ has the limit $a + b$ along $\mathcal F$. How many theorems of calculus have you proved?
+++ hint
For $\varepsilon > 0$, which set belongs to $\mathcal F$ because of $f$, and which because of $g$?
+++
Let $V$ be an open set around $a + b$. There is $\varepsilon > 0$ such that $V$ contains all numbers that are nearer than $\varepsilon$ to $a + b$. The set $S$ of all $t$ with $|f(t) - a| < \frac \varepsilon 2$ belongs to $\mathcal F$, because $f$ has the limit $a$. The set $T$ of all $t$ with $|g(t) - b| < \frac \varepsilon 2$ belongs to $\mathcal F$, because $g$ has the limit $b$. So $S \cap T$ belongs to $\mathcal F$. For $t$ in $S \cap T$ the number $f(t) + g(t)$ is nearer than $\varepsilon$ to $a + b$. So the set of all $t$ with $f(t) + g(t)$ in $V$ contains $S \cap T$, and it belongs to $\mathcal F$.

With the filters of this page this is the theorem on the sum of limits for sequences, for $t \to \infty$, for $t \to x$, for $t \to x$ from the right, for two variables that tend to infinity, and the theorem that the sum of two continuous functions is continuous.
:::

:::write density proof | Almost always
A set $S$ of natural numbers $1, 2, 3, \dots$ has *density one* if the proportion of the numbers $1, \dots, n$ that lie in $S$ tends to $1$ for $n \to \infty$: the number of elements of $S$ up to $n$, divided by $n$, converges to $1$. Show that the sets of density one form a proper filter. Give a sequence that converges along this filter and not in the usual sense.
+++ hint
For two such sets $S$ and $T$, count the numbers up to $n$ that are missing from $S$, and those that are missing from $T$.
+++ hint
How many squares are there up to $n$?
+++
Let $m_S(n)$ be the number of the elements of $1, \dots, n$ that are *not* in $S$. Then $S$ has density one if and only if $\frac{m_S(n)}n \to 0$. For the set of all natural numbers it is $0$, so the family is not empty. If $S$ has density one and $S \subseteq T$, then $m_T(n) \le m_S(n)$, so $T$ has density one. If $S$ and $T$ have density one, then a number that is missing from $S \cap T$ is missing from $S$ or from $T$. So $m_{S \cap T}(n) \le m_S(n) + m_T(n)$, and $S \cap T$ has density one. For the empty set the quotient is always $1$, so the filter is proper.

Let $a_n = 1$ if $n$ is a square, and $a_n = 0$ if not. Up to $n$ there are at most $\sqrt n$ squares, and $\frac{\sqrt n}n \to 0$. So the set of all $n$ that are not squares has density one, and on it $a_n$ is $0$. For every open set $V$ around $0$ the set of all $n$ with $a_n$ in $V$ contains this set. So $a_n$ converges to $0$ along the filter. In the usual sense it does not converge, since $a_n = 1$ for infinitely many $n$ and $a_n = 0$ for infinitely many $n$.
:::

:::write two-topologies proof | Can convergence tell two topologies apart?
Let $\sigma$ and $\tau$ be two topologies on a set $X$.

1. Suppose that, for every proper filter and every point, the filter converges to the point for $\sigma$ if and only if it does for $\tau$. Show that $\sigma = \tau$.
2. Suppose the same for sequences in place of filters. Must $\sigma = \tau$?
3. Suppose the same for sequences, and that both topologies come from distances. Must $\sigma = \tau$?
+++ hint
For the first part look at the neighbourhoods of a point for $\tau$.
+++ hint
For the second part take the real numbers, and call a set open if it is empty or if only countably many numbers are missing from it. Which sequences converge?
+++
*First part.* Let $U$ be open for $\sigma$ and $x$ in $U$. The neighbourhoods of $x$ for $\tau$ form a proper filter that converges to $x$ for $\tau$. By assumption it converges to $x$ for $\sigma$. So it contains $U$, and $U$ is a neighbourhood of $x$ for $\tau$. This holds for all $x$ in $U$, so $U$ is open for $\tau$. In the same way every set that is open for $\tau$ is open for $\sigma$.

*Second part.* No. Let $\sigma$ be the topology of the hint, and for $\tau$ let every set be open. If $x_n \to x$ for $\sigma$, take away from the real numbers all $x_n$ that are different from $x$. What remains is an open set around $x$. So it contains $x_n$ from some place on, and then $x_n = x$. So the sequence is constant from some place on. Such a sequence converges to $x$ in every topology. For $\tau$ exactly the same sequences converge, since $\lbrace x \rbrace$ is open. But $\lbrace 0 \rbrace$ is open for $\tau$ only, since more than countably many numbers are missing from it.

*Third part.* Yes. In a space with a distance the balls with the radii $1, \frac 12, \frac 13, \dots$ form a countable local base at each point. So [sequences suffice](/atom/top.filters.first-countable): a set is closed if and only if it contains all limits of sequences of its points. This is the same condition for $\sigma$ and for $\tau$. So both have the same closed sets, and the same open ones.
:::
