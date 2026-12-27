---
id: dev.top.built.patching.cut-and-join
title: What does a part of a space inherit?
status: draft
commission: the reading "what-a-part-inherits" of the inquiry "gluing-spaces" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.built.patching.cut-and-join/checks/
mathematics: dev.top.built.patching.cut-and-join/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take a function on the real line, as wild as you like. Cut the line into single points. On each piece the function is continuous, for on one point there is nothing that could jump. Every piece is fine, and the whole is wild.

Now cut the line only once, at $0$, and let both pieces keep the point $0$. If a function is continuous on each of these two pieces, then [it is continuous][^cut]. That is how one sees that $|x|$ is continuous: it is $-x$ on the left and $x$ on the right.

[^cut]: ![cut]
  Above, the function $|x|$ on two pieces that both contain $0$, drawn slightly apart. Below, two pieces that share no point: the left one has lost its end. Each half is continuous, and the whole jumps.

So some cuts are harmless, and others hide everything. Where is the border between them? To find it we first have to say what "continuous on a piece" means.

## Seen from inside

Imagine somebody who lives in the interval $[0, 2]$ and knows no other numbers. We ask them for all points whose distance from $0$ is less than $1$. They answer with $[0, 1)$, and they are right: they have left out no point that they know. For them $[0, 1)$ is an open interval around $0$. We see [the same set from outside][^trace] and object that the numbers below $0$ are missing.

[^trace]: ![trace]
  An open interval around $0$ in the line, and its trace in the part $[0, 2]$.

:::atom top.built.subspace | The topology of a part
Let $A$ be a subset of a space $X$. A set $V \subseteq A$ is *open in $A$* if there is an open set $U$ of $X$ with $V = U \cap A$. With these open sets $A$ is called a *subspace* of $X$.
:::

We call $U \cap A$ the *trace* of $U$ in $A$. Traces of unions are unions of traces, and the same holds for intersections. So the traces of the open sets [are a topology][^space] on $A$.

:::aloud
$U \cap A$ | the intersection of U and A
$V \subseteq A$ | V is contained in A
$[0, 1)$ | the interval from zero to one, with zero and without one
:::

[^space]: The empty set and the whole are open, and with them all unions of open sets and the intersection of any two. $\varnothing$ and $A$ are the traces of $\varnothing$ and $X$. [Which sets lie all around a point?](/read/dev.top.nearness.axioms.all-around)

If there is a distance on $X$, nothing new happens. One restricts the distance to the points of $A$, and gets the same open sets. For a ball in $A$ is the trace of a ball in $X$. And if $a$ lies in $U \cap A$, then a ball around $a$ lies in $U$, and its trace lies in $U \cap A$. A part of a part is nothing new either: if $B \subseteq A$, the trace in $B$ of the trace $U \cap A$ is $U \cap B$.

The word "open" now needs an addition: open in what? The answer may surprise. Take the rational numbers as a part of the line, and in it the set $V$ of all rational numbers $x$ with $x^2 < 2$.

:::pause
Is $V$ open in the space of the rational numbers? Is its complement open there?
+++
Both. $V$ is the trace of the open interval from $-\sqrt 2$ to $\sqrt 2$. Since $\sqrt 2$ and $-\sqrt 2$ are not rational, the complement of $V$ is the trace of the set of all $x$ with $x < -\sqrt 2$ or $x > \sqrt 2$, and this is open too. Somebody who knows only rational numbers can leave $V$ by small jumps and never notice a border.
:::

What about [closed sets][^closed]? The complement of $U \cap A$ in $A$ is the trace of the complement of $U$. So the closed sets of $A$ are the traces of the closed sets of $X$. It follows for a subset $B$ of $A$: the points of $A$ that touch $B$ are the same, whether we ask in $A$ or in $X$.

[^closed]: A set is *closed* if its complement is open. A point *touches* $B$ if every open set around it contains a point of $B$. The points that touch $B$ form the smallest closed set that contains $B$. [Which points does a set touch?](/read/dev.top.nearness.touching.from-outside)

In two cases the question "in what?" can be dropped, once for "open" and once for "closed".

- If $A$ is itself open in $X$, then a subset of $A$ is open in $A$ if and only if it is open in $X$. For $U \cap A$ is then the intersection of two open sets of $X$. And a subset of $A$ that is open in $X$ is its own trace.
- If $A$ is closed in $X$, the same holds with "closed" in place of "open", for the same reasons.

Keep these two lines in mind. They will decide which cuts are good.

::drills traces

## Maps into a part

A map is [continuous][^continuous] if the points that it sends into an open set always form an open set. Now we can say what "continuous on a piece" means. A function on $X$ is continuous on the part $A$ if its restriction to $A$ is continuous, where $A$ carries the topology of the traces.

[^continuous]: For distances this says the same as the definition with $\varepsilon$ and $\delta$ at every point. [What is left of distance when only the open sets are kept?](/read/dev.top.limits.continuity.open-sets-only)

A map $f : W \to A$ can also be seen as a map into the whole of $X$. Does it matter for continuity? For an open set $U$ of $X$ the points that $f$ sends into $U \cap A$ are the points that it sends into $U$, since all values lie in $A$. So nothing changes.

:::atom top.built.subspace-map | Maps into a part are tested in the whole
Let $A$ be a subspace of $X$. A map $f : W \to A$ is continuous if and only if it is continuous as a map from $W$ to $X$.
:::

This sounds harmless, but it is what we want from the topology of a part. A continuous motion on the circle is a continuous motion in the plane that never leaves the circle. One can calculate in the plane and forget the circle.

For maps *out of* a part it is different. If $f$ is continuous on $X$, then its restriction to $A$ is continuous: the points of $A$ that $f$ sends into an open set are the trace of an open set. But a continuous function on $A$ need not come from one on $X$. On the numbers $x > 0$ the function $\frac 1x$ is continuous, and no value at $0$ makes it a continuous function on the numbers $x \ge 0$.

## Which cuts are good?

Let a space $X$ be the union of some parts $A_j$, finitely or infinitely many. We call this a *cut* of $X$, although the parts may overlap. The cut is *good* if every function on $X$ whose restriction to each part is continuous is itself continuous. Let $f$ be such a function.

Let $V$ be an open set of the target, and look at the points that $f$ sends into $V$. We write $f^{-1}(V)$ for this set. In each part $A_j$ we see a piece of it, namely $f^{-1}(V) \cap A_j$. This piece is open in $A_j$. If only it were open in $X$, we should be done, for $f^{-1}(V)$ is the union of the pieces.

But we know when this is so: when $A_j$ is open in $X$. So if all parts are open, the cut is good.

With closed parts the same thought works half way. Let $C$ be a closed set of the target. Then the set $f^{-1}(C)$ [is what we look at][^closedtest]. Its piece in $A_j$ is closed in $A_j$, and so it is closed in $X$, if $A_j$ is. Now we need the union of the pieces to be closed. For finitely many pieces it is. For infinitely many it need not be, and there the single points come back: the line is a union of closed points, and this cut is worthless.

[^closedtest]: A map is continuous if and only if $f^{-1}(C)$ is closed for every closed set $C$ of the target. For $f^{-1}$ of the complement of $C$ is the complement of $f^{-1}(C)$.

:::atom top.built.patching | Continuous pieces give a continuous map
Let a space $X$ be the union of parts $A_j$. Suppose that all parts are open in $X$, or that there are only finitely many and all are closed in $X$. Then a function on $X$ is continuous if and only if its restriction to each part is continuous.

Moreover, if on each part a continuous map into the same space $Y$ is given, and if any two of these maps agree where their parts overlap, then all of them together are one continuous map from $X$ to $Y$.
:::

The last sentence adds only one thing: the value at a point does not depend on the part in which we look, so there is a function on $X$, and only one.

::live top-built/own-joint

:::pause
The parts $(-\infty, 0)$ and $[0, \infty)$ cover the line, and they do not even overlap. Why does the theorem say nothing about them?
+++
The first part is open and not closed, the second is closed and not open. So neither case applies. And indeed the function that is $0$ on the first part and $1$ on the second is continuous on each and not continuous.
:::

::drills patching

## How close to the border?

Are infinitely many closed parts always bad? Cut the line at all integers, into the intervals $[n, n + 1]$. These are infinitely many closed pieces. But near any point one sees only one or two of them, and there the theorem applies. So this cut is good.

Now cut $[0, 1]$ at the points $\frac 12, \frac 13, \frac 14, \dots$ into the pieces $\lbrack \frac 12, 1 \rbrack$, $\lbrack \frac 13, \frac 12 \rbrack$, $\lbrack \frac 14, \frac 13 \rbrack, \dots$ and the single point $0$. Again all pieces are closed, and neighbours share an end. Let $f$ go [up and down between $0$ and $1$][^zigzag], once on each piece.

[^zigzag]: ![zigzag]
  A function that is continuous on each of infinitely many closed pieces. The pieces crowd together at $0$, with infinitely many teeth, and no value at $0$ makes the function continuous.

:::pause
Whatever value one gives to $f$ at $0$, it is not continuous there. Why?
+++
There are points as near to $0$ as one likes where $f$ is $0$, and others where it is $1$. If $f$ were continuous at $0$, then all values near $0$ would be near $f(0)$. But no number has a distance less than $\frac 12$ from both $0$ and $1$.
:::

So the number of pieces was not the point. Closed pieces can do harm only where infinitely many of them crowd together *at some point*. The first problem below makes a theorem of this.

:::note
*Local to global.* Being continuous is a local matter. To know it at a point, one has to see only the points near by. That is why open parts work so well: each point has a part that contains everything near it. Many questions are not of this kind. Whether a function has a largest value, for instance, cannot be read from small pieces.
:::

## Two walks make one

Here is what we gain. A [walk][^walk] in a space from $q$ to $r$ is a continuous map from $[0, 1]$ that begins at $q$ and ends at $r$. Suppose that we have a walk $u$ from $q$ to $r$ and a walk $v$ from $r$ to $s$. We want to do them one after the other, in the same time. So we walk [at double speed][^double]:

$$w(t) = u(2t) \text{ for } t \le \tfrac 12, \qquad w(t) = v(2t - 1) \text{ for } t \ge \tfrac 12 .$$

[^walk]: On the page linked here walks show that the line and the plane are different spaces. One walks there along two segments, one after the other. [When are two spaces the same?](/read/dev.top.nearness.homeomorphism-tests.the-same-space)

[^double]: ![double]
  The time from $0$ to $1$ is cut at $\frac 12$. The first half is used for the walk $u$, the second for $v$. At $\frac 12$ both say $r$.

At $t = \frac 12$ both formulas say $r$. Each is continuous, and the two halves of $[0, 1]$ are closed. So $w$ is a walk from $q$ to $s$, whatever the space is.

So the points of any space fall into classes, by the relation "one can walk from $q$ to $r$". One can stand still, one can walk back, and one can do two walks after each other. These are the three laws of [an equivalence relation][^equivalence], and the last of them was the only one that needed a theorem.

[^equivalence]: Each point is related to itself; if $q$ is related to $r$, then $r$ to $q$; and if $q$ is related to $r$ and $r$ to $s$, then $q$ to $s$. An equivalence relation cuts a set into classes that do not overlap. If you know group actions: orbits are such classes too. [What is an arbitrary action made of?](/read/dev.grp.actions.decomposition-into-orbits.pieces)

::drills joining

:::write whole-proof proof | Two closed halves
Write out in full what was said above for closed parts. Let a space $X$ be the union of two closed subsets $A$ and $B$. Let $f : X \to Y$ be a map whose restrictions to $A$ and to $B$ are continuous. Prove that $f$ is continuous. Use only the definition of the topology of a part, and that a map is continuous if and only if $f^{-1}(C)$ is closed for each closed $C$.
+++ hint
What does it mean that $f^{-1}(C) \cap A$ is closed in $A$?
+++
Let $C$ be a closed set of $Y$. The set $f^{-1}(C) \cap A$ consists of the points of $A$ that $f$ sends into $C$. Since the restriction to $A$ is continuous, it is closed in $A$. So its complement in $A$ is $U \cap A$ for some open set $U$ of $X$. Let $F$ be the complement of $U$ in $X$. It is closed in $X$, and $f^{-1}(C) \cap A = F \cap A$. This is the intersection of two closed sets of $X$, so it is closed in $X$.

In the same way $f^{-1}(C) \cap B$ is closed in $X$. Since $X = A \cup B$, the set $f^{-1}(C)$ is the union of these two sets. So it is closed in $X$, and $f$ is continuous.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The open sets of a part are the traces of the open sets of the whole. "Open" and "closed" need the addition: in what?
- To test a map into a part, look at it as a map into the whole.
- To build a map from pieces, let the pieces be open, or closed and finite in number, and let the maps on them agree where the pieces overlap.
- When a theorem has a condition, look for the first example beyond it. It tells what the condition is really about.
:::

## Problems

:::write few-at-a-time proof | Infinitely many closed pieces, few at a time
Let a space $X$ be the union of closed parts $A_j$, finitely or infinitely many. Suppose that each point $x$ lies in some open set $U$ that meets only finitely many of the parts. Let $f$ be a function on $X$ that is continuous on each part. Show that $f$ is continuous. Which of these cuts of the line are covered by this: at $0$, with two closed halves; at all integers, with closed intervals; into single points; into $(-\infty, 0)$ and $[0, \infty)$?
+++ hint
The open sets $U$ cover $X$ too, and they are open.
+++
For each $x$ choose such an open set $U_x$. These sets cover $X$, and they are open. So by the theorem it is enough to show that $f$ is continuous on each $U_x$.

The space $U_x$ is the union of those sets $U_x \cap A_j$ that are not empty. These are finitely many, and they are closed in $U_x$, as traces of closed sets. The restriction of $f$ to $U_x \cap A_j$ is continuous, since it is a restriction of a continuous function on $A_j$. So by the second case of the theorem $f$ is continuous on $U_x$.

The cut at the integers is covered: the open interval from $x - \frac 12$ to $x + \frac 12$ meets at most two of the intervals $[n, n + 1]$. So is the cut at $0$ with two closed halves. The cut into single points is not covered, since every open set that is not empty contains infinitely many points. The cut into $(-\infty, 0)$ and $[0, \infty)$ is not covered either, because the first part is not closed.
:::

:::write continuing proof | Can a function be continued?
Let $A$ be the space of the rational numbers, and let $f(x) = 0$ for $x < \sqrt 2$ and $f(x) = 1$ for $x > \sqrt 2$. Show that $f$ is continuous on $A$, and that no continuous real function on the line agrees with $f$ on $A$. Show also: if a real function on $A$ can be continued to a continuous real function on the line, then in only one way.
+++ hint
The two sets on which $f$ is constant are open in $A$.
+++ hint
Each real number is a limit of rational numbers, and a continuous function on the line carries limits to limits.
+++
The sets of all rational $x$ with $x < \sqrt 2$ and with $x > \sqrt 2$ are open in $A$, and together they are $A$, since $\sqrt 2$ is not rational. On each of them $f$ is constant, so continuous. By the theorem for open parts $f$ is continuous.

There are rational numbers below $\sqrt 2$ that converge to $\sqrt 2$, and others above it. A continuous function $g$ on the line that agrees with $f$ would have the values $0$ at the first and $1$ at the second. So $g(\sqrt 2)$ would be $0$ and also $1$.

Let $g$ and $h$ be two continuous functions on the line that agree on all rational numbers. For a real number $x$ take rational numbers $x_n$ that converge to $x$. Then $g(x_n) = h(x_n)$ converges to $g(x)$ and also to $h(x)$. So $g(x) = h(x)$.
:::

:::write classes proof | How many classes?
Two points belong to the same class if one can walk from one to the other. How many classes have these parts of the line or the plane: all numbers except $0$; the integers; the rational numbers; the plane without the origin; the plane without a line?
+++ hint
In the line, a walk from $q$ to $r$ passes through every number between them.
+++
In a part $A$ of the line a walk from $q$ to $r$ takes every value between $q$ and $r$, by the intermediate value theorem. So if a number between $q$ and $r$ is missing in $A$, there is no walk in $A$ from $q$ to $r$. And if none is missing, one can walk straight.

The numbers without $0$ have two classes, the positive and the negative numbers. Between two integers there are numbers that are not integers, so each integer is a class of its own, and there are infinitely many. Between two rational numbers there are irrational ones, so each rational number is a class of its own too, and there are infinitely many classes.

In the plane without the origin there is one class. If the segment between two points does not contain the origin, walk along it. If it does, walk by a point beside the line through the two points. Then neither of the two segments contains the origin. The plane without a line has two classes. We may choose coordinates in which the line is the first axis. A walk from a point with positive second coordinate to one with negative second coordinate would have a second coordinate that is $0$ at some time. On each side one can walk straight.
:::
