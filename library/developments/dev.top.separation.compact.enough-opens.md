---
id: dev.top.separation.compact.enough-opens
title: When are there enough opens to tell points apart?
status: draft
commission: the reading "when-there-enough-opens-tell" of the inquiry "opens" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.separation.compact.enough-opens/checks/
mathematics: dev.top.separation.compact.enough-opens/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A railway runs along the real line, and at $0$ there is a station with two platforms, $A$ and $B$. [The rails lead to both][^platforms]. A train passes the points $1, \tfrac12, \tfrac13, \tfrac14, \dots$ At which platform does it arrive?

[^platforms]: ![platforms]
  The real numbers, with two points in the place of $0$. To the left and to the right the two tracks are one.

Let us make this precise. The points of the space $P$ are all real numbers except $0$, and in addition $A$ and $B$. A set is open if it contains, with each number $x$, all numbers near $x$, and if with $A$, and likewise with $B$, it contains all numbers near $0$. So an open set that contains $A$ also contains all numbers $x \ne 0$ with $|x| < r$, for some $r > 0$. It need not contain $B$.

Now, a sequence *converges* to a point if every open set around the point contains all its terms from some place on. An open set around $A$ contains all $\tfrac1n$ that are less than some $r$. So the train arrives at $A$. For the same reason it arrives at $B$.

Near each of its points this space looks like a piece of the line. And yet the train has two destinations. What is it that the open sets of the line can do, and those of $P$ cannot?

::drills station

:::write guess line
What could we ask of the open sets, to be sure that no sequence has two limits? Guess in one line.
:::

## Three ways to tell two points apart

Let $x$ and $y$ be two different points of a [space][^space]. We try to tell them apart by open sets. How well can this be done?

[^space]: A set in which certain subsets are called *open*, so that the empty set and the whole are open, and with them every union of open sets and the intersection of any two. [Where this comes from](/read/dev.top.limits.continuity.open-sets-only).

The least one can ask is one open set that contains one of the points and not the other. Even this may be too much: if only $\varnothing$ and the whole are open, the open sets do not notice that there are two points at all.

In the space $S = \lbrace 0, 1 \rbrace$ with the open sets $\varnothing$, $\lbrace 1 \rbrace$ and $S$ there is such an open set, namely $\lbrace 1 \rbrace$. But it helps only one of the points. No open set contains $0$ and not $1$.

On the railway each of the platforms has an open set that avoids the other. Take everything except $B$, or everything except $A$. But [these two sets overlap][^ladder], and so do any two open sets around $A$ and around $B$, since both contain all numbers near $0$.

[^ladder]: ![ladder]
  One set for one of the points; a set for each; two sets with nothing in common.

And on the line itself one can take two intervals that have nothing in common.

:::atom top.sep.pairs | Three conditions
Let $X$ be a space. The conditions are about every pair of different points $x$ and $y$ of $X$.

- $X$ is $T_0$ if some open set contains exactly one of the two points.
- $X$ is $T_1$ if some open set contains $x$ and not $y$, and some open set contains $y$ and not $x$.
- $X$ is *Hausdorff*, or $T_2$, if there are open sets $U$ and $V$ with $x \in U$, $y \in V$ and $U \cap V = \varnothing$.
:::

:::aloud
$T_0,\ T_1,\ T_2$ | T zero, T one, T two
$U \cap V = \varnothing$ | the intersection of U and V is empty
$U_y$ | U sub y, or simply U y
:::

Each condition implies the one before, like the steps of a ladder. And the examples show that they are really three: $S$ is $T_0$ and not $T_1$. In $P$ the set of all points except one is always open, so $P$ is $T_1$, but it is not Hausdorff. Every space whose open sets come from a distance is Hausdorff: around two points at the distance $r > 0$, the balls of radius $\tfrac r2$ have no common point, by the triangle inequality.

::drills ladder

:::note
*The middle condition in other words.* A space is $T_1$ if and only if every set with a single point is *closed*, which means that its complement is open. For the complement of $\lbrace x \rbrace$ is a union of open sets if each $y \ne x$ has one that avoids $x$. Conversely, the complement of $\lbrace y \rbrace$ is then an open set that contains $x$ and not $y$.
:::

:::pause
Let a *finite* space be $T_1$. Which sets are open?
+++
All of them. The complement of a single point is open. The set $\lbrace x \rbrace$ is the intersection of the complements of all the other points, and these are finitely many. So $\lbrace x \rbrace$ is open, and every set is a union of such sets. In particular [a finite $T_1$ space is Hausdorff](/atom/top.sep.finite). The difference between $T_1$ and Hausdorff can be seen only in infinite spaces.
:::

## What disjoint sets buy

In a Hausdorff space the train has one destination at most. For if a sequence converged to two points, we could take open sets around them that have nothing in common. From some place on all its terms would lie in both.

Something stronger comes at the same price. [Two continuous functions from the line to the line][^dense] that agree on all fractions agree everywhere. Which spaces may stand in the place of the real numbers, as the space of values?

[^dense]: This was shown in [What do countable lists buy?](/read/dev.top.base.construct.countable-lists). A set is *dense* if every non-empty open set contains a point of it. A map is *continuous* if the points that it sends into an open set always form an open set.

> Let $f$ and $g$ be continuous maps from $X$ to a Hausdorff space $Y$. If they agree on a dense set of points of $X$, then they agree everywhere.

Suppose that $f(x) \ne g(x)$. Take open sets $U$ around $f(x)$ and $V$ around $g(x)$ without a common point. [The points that $f$ sends into $U$ and $g$ into $V$][^apart] form an open set. It contains $x$, so it is not empty, and it contains some $d$ from the dense set. There $f(d)$ lies in $U$ and $g(d)$ in $V$, so $f(d) \ne g(d)$. But the two maps agree at $d$.

[^apart]: ![apart]
  The values at $x$ lie in disjoint strips, and near $x$ the two curves stay there.

The railway shows that something was needed. Send the line into $P$ in two ways: each number $x \ne 0$ goes to itself, and $0$ goes to $A$ in the first map and to $B$ in the second. Both maps are continuous, since an open set that contains one of the platforms contains all numbers near $0$. They agree at every point but one.

::drills agree

## From a point to a set

So far we have separated points from points. Now let $K$ be a whole set in a Hausdorff space, and $x$ a point outside it. Can $x$ and $K$ be separated, by an open set around $x$ and an open set that contains $K$, with nothing in common?

Let us simply try. For each $y$ in $K$ there are an open set $U_y$ around $x$ and an open set $V_y$ around $y$ without a common point. Take the union $V$ of all $V_y$. It is open and contains $K$. And take the intersection $U$ of all $U_y$. It contains $x$, and it has no point in common with any $V_y$, so none with $V$.

That was easy. Too easy: we could take $x = 0$ on the line, and for $K$ all positive numbers. But every interval around $0$ contains positive numbers. So [something is wrong][^shrink].

[^shrink]: ![shrink]
  To each $y > 0$ belongs the interval from $-\tfrac y2$ to $\tfrac y2$. The nearer $y$ is to $0$, the less remains.

:::pause
Which of the claims about $U$ and $V$ may fail?
+++
That $U$ is open. An intersection of finitely many open sets is open. An intersection of infinitely many need not be. With the intervals of the picture it shrinks to the single point $0$. And for any choice it contains $0$ and no positive number, so it is not open.
:::

The attempt succeeds if finitely many of the pairs are enough. Then $U$ is an intersection of finitely many open sets. And they are enough if the sets $V_y$ that belong to them still cover $K$, which means that $K$ lies in their union. So this is what we should ask of $K$.

:::atom top.compact.sequential | Compact sets
A subset $K$ of a space is *compact* if the following holds: whenever $K$ is contained in the union of a family of open sets, it is already contained in the union of [finitely many of them][^interval].
:::

[^interval]: Every interval with both its ends is compact, for example all $x$ with $0 \le x \le 1$. That is [the theorem of Heine and Borel](/atom/ana.line.heine-borel), which we quote. The positive numbers are not compact: they are the union of the intervals between $\tfrac1n$ and $n$, and finitely many of these are not enough.

:::atom top.sep.compact | A point and a compact set
Let $X$ be a Hausdorff space, $K$ a compact subset and $x$ a point outside $K$. Then there are open sets $U$ and $V$ with $x \in U$, $K \subseteq V$ and $U \cap V = \varnothing$.
:::

The proof is our first attempt, repaired. Choose $U_y$ and $V_y$ for each $y$ in $K$. The sets $V_y$ cover $K$, so [finitely many of them][^finitely], say for $y_1, \dots, y_n$, cover $K$ as well. Let $V$ be the union of these, and $U$ the intersection of $U_{y_1}, \dots, U_{y_n}$. Now $U$ is open. (If $K$ is empty, no pair is needed, and $U$ is the whole space.)

::live top-separation/own-cover

[^finitely]: ![finitely]
  Three pairs are enough. A circle around $x$ has to avoid only its partner on the right. What lies in all three avoids them all.

It follows that [a compact set in a Hausdorff space is closed](/atom/top.sep.closed): each point outside has an open set around it that avoids $K$, and the complement of $K$ is the union of these.

::drills room

:::pause no
Is every compact set in the space $P$ with the two platforms closed?
+++
Let $K$ consist of $A$ and all numbers $x \ne 0$ with $-1 \le x \le 1$. With $A$ in the place of $0$ this is a copy of an interval with both its ends, so it is compact. But it is not closed: every open set around $B$ contains numbers near $0$, and these are in $K$. The proof breaks at the first step, for the points $x = B$ and $y = A$.
:::

## The same step once more

We went from two points to a point and a set. The step can be repeated. Let $K$ and $L$ be two compact sets without a common point in a Hausdorff space. For each $x$ in $L$ we now have an open set $U_x$ around $x$ and an open set $V_x$ that contains all of $K$, with nothing in common. The $U_x$ cover $L$, so finitely many of them do, since $L$ is compact. Their union and the intersection of the corresponding $V_x$ [separate $L$ from $K$][^teams].

[^teams]: ![teams]
  First the point was held fixed and $K$ was covered. Now $K$ is held fixed and $L$ is covered. The outlines are the two open sets.

If the whole space $X$ is compact, then each closed subset $F$ of it is compact. For if a family of open sets covers $F$, then together with the complement of $F$ it covers $X$. Finitely many of these cover $X$, and those from the family cover $F$.

:::atom top.sep.zones-result | Closed sets in a compact Hausdorff space
Let $X$ be a compact Hausdorff space, and let $F$ and $G$ be closed subsets without a common point. Then there are open sets $U$ and $V$ with $F \subseteq U$, $G \subseteq V$ and $U \cap V = \varnothing$.
:::

For $F$ and $G$ are compact, and we have just separated compact sets. A space in which any two closed sets without a common point can be separated in this way is called *normal*. So a compact Hausdorff space is normal: compactness has led us from two points to two closed sets.

:::note
*From places to the whole.* At each point something can be done, and one wants to do it for all points at once. Compactness is the tool: it allows only finitely many of the choices to matter. One will meet this step again and again.
:::

:::recall guess
This was your guess at the beginning. Is it one of the three conditions, or something else?
:::

:::write whole-proof proof | A point and a compact set, with nothing in front of you
Let $X$ be a Hausdorff space, $K$ a compact subset, and $x$ a point outside $K$. Prove that there are open sets $U$ around $x$ and $V$ containing $K$ with $U \cap V = \varnothing$. Mark the place where finiteness is used.
+++ hint
What does the space give you for a single point $y$ of $K$?
+++ hint
Which sets cover $K$? Which finite intersection belongs to them?
+++
For each $y \in K$ we have $y \ne x$, so there are open sets $U_y \ni x$ and $V_y \ni y$ with $U_y \cap V_y = \varnothing$. The sets $V_y$ cover $K$. Since $K$ is compact, there are $y_1, \dots, y_n$ in $K$ such that $K$ lies in $V = V_{y_1} \cup \dots \cup V_{y_n}$. Let $U = U_{y_1} \cap \dots \cap U_{y_n}$, and let $U = X$ if $n = 0$. Then $x \in U$, and **$U$ is open because it is an intersection of finitely many open sets**. The set $V$ is open as a union of open sets. If a point were in $U$ and in $V$, it would lie in some $V_{y_i}$, and also in $U_{y_i}$, which is impossible.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask not only whether two things can be told apart, but how well: by one test, by one test for each, or by two tests that exclude each other.
- If two limits trouble you, look at two points without disjoint open sets.
- Try the simple construction first. Where it fails tells you which condition to impose.
- "For each point there is" becomes "for the set there is" if finitely many choices are enough.
- A space can look like the line near each of its points, and still fail to be Hausdorff.
:::

## Problems

:::write one-limit proof | Is one limit enough?
Let $X$ be a space in which every sequence has at most one limit. Suppose also that for each point $p$ there is a list of open sets $V_1(p), V_2(p), \dots$ around $p$ such that every open set around $p$ contains one of them. Show that $X$ is Hausdorff.
+++ hint
Suppose that $x$ and $y$ cannot be separated. Replace the lists by lists of smaller and smaller sets.
+++ hint
Now $V_1(x) \cap \dots \cap V_n(x)$ and $V_1(y) \cap \dots \cap V_n(y)$ have a common point, for each $n$.
+++
Suppose that $x \ne y$ and that any open set around $x$ meets any open set around $y$. Let $U_n = V_1(x) \cap \dots \cap V_n(x)$ and $W_n = V_1(y) \cap \dots \cap V_n(y)$. These are open, so there is a point $z_n$ in $U_n \cap W_n$. An open set around $x$ contains some $V_k(x)$, and so it contains $z_n$ for all $n \ge k$. Hence $z_n$ converges to $x$. In the same way it converges to $y$. This contradicts the assumption.

Without the lists the statement is false. Call a set of real numbers open if it is empty or if one can list the numbers that are missing from it, in a finite or infinite sequence. This is a topology: a union of non-empty sets of this kind leaves out no more than each of them, the intersection of two leaves out what is on one of two lists, and two lists make one if one takes their terms by turns. Let a sequence converge to $x$. Take away from the line all its terms that are different from $x$. What remains is an open set around $x$, so from some place on all terms are $x$. Hence there is only one limit. But two non-empty open sets always have a common point, for otherwise every real number would be missing from one of them, and the real numbers could be listed.
:::

:::write polynomials proof | What polynomials can see
Call a set of real numbers *closed* if it is the set of all zeros of some polynomial $f$ with real coefficients, where $f = 0$ is allowed. Which sets are these? Show that their complements are the open sets of a space, that this space is $T_1$, and that it is not Hausdorff. Then show that every polynomial, as a map from this space to itself, is continuous.
+++ hint
How many zeros has a polynomial that is not $0$?
+++ hint
For the last part, what are the points that $f$ sends to $c$?
+++
A polynomial $f \ne 0$ has at most as many zeros as its degree, so finitely many. Every finite set is the set of zeros of a product of factors $x - a$, and the empty set belongs to $f = 1$. So the closed sets are the finite sets and the whole line, and the open sets are $\varnothing$ and the sets that leave out finitely many numbers.

A union of non-empty sets of this kind leaves out no more than each of them, and the intersection of two leaves out only what one of the two leaves out. So this is a topology. It is $T_1$, since a single point is closed. Two non-empty open sets leave out only finitely many numbers together, so they have a common point, and the space is not Hausdorff.

Let $f$ be a polynomial. If it is constant, it is continuous. If not, then for each $c$ the numbers that $f$ sends to $c$ are the zeros of $f - c$, so there are finitely many. Hence the points that $f$ sends into an open set $V$ that is not empty are all but finitely many. They form an open set.
:::

:::write homeomorphism-test proof | A gift of compactness
Let $X$ be a compact space, $Y$ a Hausdorff space, and $f : X \to Y$ a continuous map that is one to one and onto. Show that the inverse map is continuous too. Then find a continuous map, one to one and onto, from the interval $0 \le t < 1$ to a circle, both with the usual distance, whose inverse is not continuous. Which hypothesis fails?
+++ hint
It is enough to show that $f$ sends closed sets to closed sets. What does $f$ do to a compact set?
+++
A map is continuous if the points that it sends into a closed set always form a closed set, since one may pass to complements. For the inverse map this says that $f(F)$ is closed for each closed $F$ in $X$.

Let $F$ be closed in $X$. Then $F$ is compact. So is $f(F)$: if open sets $V_i$ cover it, let $W_i$ be the open set of all points that $f$ sends into $V_i$. The $W_i$ cover $F$, finitely many of them do, and the $V_i$ that belong to them cover $f(F)$. A compact set in a Hausdorff space is closed.

Let $f(t) = (\cos 2\pi t, \sin 2\pi t)$. It goes round the circle once. The points $f(1 - \tfrac1n)$ converge to $(1, 0) = f(0)$, but the numbers $1 - \tfrac1n$ do not converge to $0$. If a sequence converges to $p$, a continuous map sends it to a sequence that converges to the value at $p$. So a continuous inverse would make the numbers $1 - \tfrac1n$ converge to $0$, and the inverse is not continuous. The circle is Hausdorff. What fails is that the interval without its end $1$ is not compact: it is covered by the sets of all $t < 1 - \tfrac1n$, which are open in it, and not by finitely many of them.
:::
