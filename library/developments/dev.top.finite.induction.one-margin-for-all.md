---
id: dev.top.finite.induction.one-margin-for-all
title: Is there one margin for all points?
status: draft
commission: the reading "how-local-facts-become-finite" of the inquiry "compact" in docs/proposals/levels
mathematics: dev.top.finite.induction.one-margin-for-all/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Every number $x$ with $0 < x \le 1$ gets a set of its own: all numbers of $[0, 1]$ between $0$ and $2x$. The number $0$ gets all numbers of $[0, 1]$ that are less than $\frac1{10}$.

How much room has a number in its own set? The number $\frac1{1000}$ has room for $\frac1{1000}$ to each side, and not more, for then $0$ would have to belong to the set. The number $\frac1{1000000}$ has room for $\frac1{1000000}$. So there seems to be no margin above zero that all numbers have.

But choose any number you like, say $\frac1{1000}$, and take everything in $[0, 1]$ that is closer to it than $\frac1{20}$. It all lies in *one* of the given sets, namely [in the set of $0$][^rescue]. Something like this works for every number $y$ of $[0, 1]$. If $y \le \frac1{20}$, everything closer to $y$ than $\frac1{20}$ lies in the set of $0$. If $y \ge \frac1{20}$, it lies in the set of $1$, which contains everything but $0$. The number $0$ with its small interval has rescued all small numbers.

[^rescue]: ![triangle]
  Each horizontal line is the set of one number. The short thick line at the bottom belongs to $0$. A stretch of length $\frac1{10}$ without its ends, wherever one puts it, lies above some line.

:::write guess line | Was this luck?
Somebody covers $[0, 1]$ by open sets of any kind. Is there always one margin that is good for all points? Guess, and say in one line what makes you think so.
:::

## Two attempts

Let a space with a distance be covered by a family of open sets. We say that the point $x$ has the *margin* $r > 0$ if the ball $B(x, r)$ lies in some set of the family. Every point has some margin, because it lies in one of the sets, and this set is open. We look for one number that is a margin for all points.

*First attempt.* Choose one margin for each point, and take the least of the chosen numbers. In a space with finitely many points, but at least one, this works. (In the empty space every positive number is a margin for all points.) But infinitely many positive numbers need not have a least one. In the opening the margin $x$ that each $x > 0$ has in its own set comes as near to $0$ as one likes.

*Second attempt.* The interval $[0, 1]$ is compact. This means:

:::atom top.compact.sequential | Compact
A space is *compact* if every family of open sets that covers it has finitely many members that already cover it.
:::

That $[0, 1]$ has this property is [the theorem of Heine and Borel](/atom/ana.line.heine-borel). Here is the idea. Go from $0$ to the right as long as finitely many sets are enough, and let $s$ be the least upper bound of the numbers that one reaches. Some set of the family contains $s$ and a small interval around it. So with this one set more one gets to $s$, and beyond it if $s < 1$. But beyond it is impossible, since $s$ was an upper bound. So $s = 1$, and $1$ itself is reached.

So keep finitely many sets. In the opening two are enough, the set $[0, \frac1{10})$ of the number $0$ and the set of the number $1$, which contains everything but $0$. In them $0$ has the margin $\frac1{10}$ and $1$ has the margin $1$. The smaller of these two numbers is $\frac1{10}$. Is this a margin for all?

:::pause no
Is $\frac1{10}$ a margin for the number $\frac1{20}$?
+++
No. Everything closer to $\frac1{20}$ than $\frac1{10}$ contains $0$, so only the set of $0$ could contain it. But it also contains $\frac{12}{100}$, and this number is not in the set of $0$.
:::

The point $\frac1{20}$ is covered, but it lies near the end of the set that covers it. *Whoever is covered has some room, but not always as much as one wants.* A number that is a margin for a few points need not be a margin for the points in between.

## Half the room

Let us see what a single point can do for its neighbours. Suppose that $B(x, 2r)$ lies in a set $U$ of the family. The points near the rim of this ball may have hardly any room in $U$. But a point $y$ of the smaller ball $B(x, r)$ [has the margin $r$][^half]. For if $z$ is closer to $y$ than $r$, then it is closer to $x$ than $r + r$, so it lies in $U$.

[^half]: ![half]
  Who uses only half of their room can give the other half to all neighbours.

So around every point there is an open set all of whose points have a common margin. Let us call a subset $A$ of the space *good* if there is one number that is a margin for all points of $A$. We know now:

- Every point lies in a good open set.
- The empty set is good, and every subset of a good set is good.
- If $A$ and $B$ are good, so is $A \cup B$. Take the smaller of the two margins.

Suppose now that the space is compact. Choose for each point a good open set around it. Finitely many of these sets cover the space. Unite them one after another, and at every step the smaller of two numbers remains. So the whole space is good.

:::atom top.compact.lebesgue-number | One margin for all
Let a compact space with a distance be covered by a family of open sets. Then there is a number $\delta > 0$ such that for every point $x$ the ball $B(x, \delta)$ lies in some set of the family.
:::

Such a number is called a *Lebesgue number* of the covering.

:::recall guess
For $[0, 1]$ there always is one. If your reason was that every point has some margin, it is not enough yet: this holds for the numbers strictly between $0$ and $1$ too, and there the open sets $\frac x2 < y < 2x$ have no common margin, because every margin of $y$ is less than $y$.
:::

In the tool you can examine the points up to $0.4$ and, in a second view, those up to $0.04$. In the space without $0$ the marked point can be pulled down to $0.002$ in the first view and to $0.0002$ in the second. The height of the curve above a point is the least upper bound of all its margins, for all sets of the family. Where the curve leaves the window, the words below still tell this number.

::live top-compact/margins

:::pause
Take $0$ away from the space, and with it the set of $0$. Then the space $(0, 1]$ is no longer compact. Does the family of the opening still have a common margin?
+++
Yes, every number up to $1$ and beyond is one, for the set of the number $1$ is now the whole space. Without compactness a common margin is not forbidden. It is only no longer promised. With the thinner sets, for $x$ all numbers between $\frac x2$ and $2x$, [there is none][^thin].
:::

[^thin]: Everything closer to $y$ than $y$ comes as near to $0$ as one likes, and the set of $x$ contains nothing below $\frac x2$. So every margin of $y$ is less than $y$. More exactly, let $y$ lie in the set of $x$. If $x > \frac12$, this set goes as far as $1$, and $y$ has the room $y - \frac x2$, which is less than $y - \frac14$. If $x \le \frac12$, it has the smaller of the two rooms $y - \frac x2$ to the left and $2x - y$ to the right. This is at most $\frac35 y$, as one sees from the second number for $x \le \frac45 y$ and from the first for $x > \frac45 y$. For $y \le \frac58$ the choice $x = \frac45 y$ gives exactly $\frac35 y$, and $y - \frac14$ is not more. So this is the best. For $y > \frac58$ a set with $x \le \frac12$ gives at most $1 - y$, which is less than $y - \frac14$, and the sets with $x > \frac12$ come as near to $y - \frac14$ as one likes. Now add $0$ and its set. For $y < \frac1{10}$ it gives the room $\frac1{10} - y$. The numbers $\frac35 y$ and $\frac1{10} - y$ are equal at $y = \frac1{16}$, and there the room is least, $\frac3{80}$. For $y > \frac58$ it is more than $\frac38$.

::drills margins

## An induction

Look back at the proof. What did it use about margins? Only the three points in the list. So it proves much more.

> Suppose that the empty set is good, that subsets of good sets are good, and that the union of two good sets is good. If every point of a compact space lies in a good open set, then the whole space is good.

"Good" may be anything that one can say about subsets. This is like a proof by induction. There one shows that a thing holds for $1$, and that it passes from $n$ to $n + 1$. Here one shows that it holds for the empty set and [near every point][^near], and that it passes to subsets and to unions of two sets.

[^near]: Mind the word *open*. It is not enough that every point lies in some good set. The set $\lbrace x \rbrace$ contains $x$, and usually it is good for trivial reasons.

A family of subsets that contains the empty set, all subsets of its members, and the union of any two members, is called [an *ideal* of subsets][^ideal].

[^ideal]: The name comes from algebra. The subsets of a set form a ring, with the symmetric difference as sum and the intersection as product. To see this, replace each subset by the function that is $1$ on it and $0$ elsewhere, and calculate modulo $2$. Then sum and product are those of the values. Each subset is its own negative, since $1 + 1 = 0$. The ideals of this ring are exactly these families. For an ideal of the ring contains with $A$ every product $A \cap B$, so every subset of $A$. With $A$ and $B$ it contains $A \cup B$, which is the sum of $A$, $B$ and $A \cap B$. Conversely, if a family has the three properties, it contains with $A$ and $B$ their symmetric difference, a subset of $A \cup B$, and with $A$ every $A \cap C$.

:::pause
One often thinks of the members of an ideal as the small sets. Does one of the three rules say that they are small? And may the whole space be a member?
+++
None of them does. The second comes nearest: if a set is a member, so is everything inside it. But the whole space may be a member, and then all subsets are. The induction says that this must happen if the space is compact and every point has an open member around it.
:::

Does this induction hold in other spaces too? Suppose that a space has it, and let a family of open sets cover the space. Call a subset good if *finitely many sets of the family cover it*. The empty set is good, for it needs none. Subsets of good sets are good. If finitely many sets cover $A$ and finitely many cover $B$, together they cover $A \cup B$. And each point lies in a set of the family, which is covered by one, namely itself. So the whole space is good. That is, finitely many sets of the family cover it, and the space is compact.

:::atom top.finite.induction | Induction on a compact space
A space $X$ is compact if and only if the following holds. Every ideal of subsets of $X$ that contains an open set around each point contains $X$.
:::

So compact spaces are *exactly* those in which this induction is allowed: what is true for the empty set and near each point, and passes to subsets and to unions of two sets, is true for the whole. No distance is needed for this.

:::pause
Let $f$ be a real function on a compact space, not necessarily continuous. Suppose that every point has an open set around it on which $f$ is bounded. Is $f$ bounded?
+++
Yes. Call a set good if $f$ is bounded on it. The three rules hold: on a union of two sets the larger of the two bounds serves. So the whole space is good. For a continuous function the assumption is always satisfied. Near $x$ the values lie between $f(x) - 1$ and $f(x) + 1$.
:::

::drills ideals

## One $\delta$ for all points

A function $f$ is continuous at $x$ if for each $\varepsilon > 0$ there is a $\delta > 0$ such that all points closer to $x$ than $\delta$ have values closer to $f(x)$ than $\varepsilon$. The number $\delta$ may depend on $x$. For $f(x) = \frac1x$ on the numbers $x > 0$ it has to. For a given $\varepsilon$ the numbers $\delta$ that serve at $x$ [are all less than $\varepsilon x^2$][^steep], so they come near to $0$ with $x$.

[^steep]: ![steep]
  Two pairs of points with the same distance. On the left the values lie far apart. If $\delta$ serves at $x$, then it is at most the distance from $x$ to the point on the left where the value is $\frac1x + \varepsilon$. This point is $\frac{x}{1 + \varepsilon x}$, and the distance is $\frac{\varepsilon x^2}{1 + \varepsilon x}$.

When can one take the same $\delta$ for all $x$? This is a question on margins. Let $f$ be a continuous map from one space with a distance to another, and let $\varepsilon > 0$ be given. Take all open sets on which any two values of $f$ have a distance less than $\varepsilon$. They cover the space. For the points whose values are closer to $f(x)$ than $\frac\varepsilon2$ form an open set around $x$, because $f$ is continuous. If the space is compact, there is a common margin $\delta$. If now $d(x, x') < \delta$, then $x$ and $x'$ lie in the same set of the covering, so their values have a distance less than $\varepsilon$. That is all.

:::atom top.compact.heine-cantor | Continuous means uniformly continuous
Let $f$ be a continuous map from a compact metric space $X$ to a metric space $Y$. Then for every $\varepsilon > 0$ there is a $\delta > 0$ such that $d(f(x), f(x')) < \varepsilon$ for *all* $x, x' \in X$ with $d(x, x') < \delta$.
:::

This is the theorem of Heine and Cantor. One says that $f$ is *uniformly* continuous. This small gain is used all the time. For instance, one wants to find the area under the curve of a continuous function on $[0, 1]$ by thin strips. Cut $[0, 1]$ into strips narrower than $\delta$, and give each strip the height that $f$ has at some point of it. If $f$ varies by less than $\varepsilon$ in *every* such strip, then [the error is less than $\varepsilon$](/read/dev.ana.integral.fundamental-one.broken-milometer), whatever the function looks like.

:::pause
The function $\sqrt x$ on $[0, 1]$ has at $0$ a vertical tangent. It gets steeper and steeper there. Is it uniformly continuous?
+++
Yes, for it is continuous, and $[0, 1]$ is compact. How steep it is does not matter. Here one can even name a $\delta$, namely $\varepsilon^2$. If $x' \ge x$, then $(\sqrt{x'} - \sqrt x)^2 \le (\sqrt{x'} - \sqrt x)(\sqrt{x'} + \sqrt x) = x' - x$.
:::

Sometimes the theorem helps although the space is not compact. Let $f$ be continuous on the numbers with $0 < x \le 1$, and let it have a limit at $0$. Give $f$ this limit as its value at $0$. Now it is continuous on $[0, 1]$, so it is uniformly continuous, and it remains so if one takes the $0$ away again.

::drills uniform

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If open sets cover a compact space with a distance, one margin is good for all points. A margin that serves for a few points need not be such a one.
- Use only half of the room that a point has. Then its neighbours have the other half.
- On a compact space one can argue by induction: true for the empty set, for subsets, for unions of two sets, and near each point. Then it is true for the whole. Only compact spaces have this.
- A continuous map on a compact metric space is uniformly continuous.
- Without compactness one margin may exist, but nobody promises it.
:::

## Problems

:::write memory proof | From memory
Prove that every covering of a compact metric space by open sets has a common margin. Then point to the place where you used that the sets are open, the place where you used the distance, and the place where you used that the space is compact.
+++ hint
Which subsets of the space do you want to call good?
+++
Call a set $A$ good if some $\delta > 0$ is such that for each $x \in A$ the ball $B(x, \delta)$ lies in a set of the covering. The empty set and subsets of good sets are good. If $\delta$ serves for $A$ and $\delta'$ for $A'$, the smaller one serves for $A \cup A'$. Let $x$ be a point. It lies in a set $U$ of the covering, and since $U$ is *open*, some ball $B(x, 2r)$ lies in $U$. For $y \in B(x, r)$ the ball $B(y, r)$ lies in $B(x, 2r)$, by the *triangle inequality*. So $B(x, r)$ is good. Since the space is *compact*, finitely many of these good balls cover it, and so it is good.
:::

:::write crowded proof | Infinitely many points crowd somewhere
Let $X$ be a compact space and $S$ an infinite subset. Show that there is a point $x$ in $X$ such that every open set around $x$ contains infinitely many points of $S$. Must $x$ belong to $S$? What goes wrong in the space $(0, 1)$?
+++ hint
Suppose that there is no such point. Then every point has an open set around it with ... Which property of sets is this?
+++
Suppose that there is none. Then every point has an open set around it that contains only finitely many points of $S$. Call $A$ good if $A \cap S$ is finite. The empty set is good, subsets of good sets are good, and unions of two good sets are good. So by induction $X$ is good. Then $S$ is finite, a contradiction.

The point need not belong to $S$. In $[0, 1]$ the numbers $1, \frac12, \frac13, \dots$ crowd only at $0$. The space $(0, 1)$ contains the numbers $\frac12, \frac13, \dots$ and no point at which they crowd. It is not compact.
:::

:::write best proof | The best margin
Let a compact metric space with at least one point be covered by open sets, none of which is the whole space. Let $m(x)$ be the least upper bound of all margins of $x$. Show that $m(x) \le m(y) + d(x, y)$ for all points $x$ and $y$. Conclude that $m$ is continuous and has a smallest value, and that this value is greater than $0$. You may use that a continuous real function on a compact space with at least one point has a smallest value. This gives a second proof of the theorem on margins, for in the cases that we left out every positive number is a margin for all points. Compare it with the first.
+++ hint
If $B(x, r) \subseteq U$ and $s = d(x, y) < r$, which ball around $y$ lies in $U$?
+++
First, $m(x)$ is a number: the space is covered by finitely many balls of radius $1$, so its points have distances below some bound $R$, and no margin is greater than $R$, for then a set of the family would be the whole space.

Let $r$ be a margin of $x$, so $B(x, r) \subseteq U$ for some $U$, and let $s = d(x, y)$. If $r > s$, then $B(y, r - s) \subseteq B(x, r) \subseteq U$, so $r - s$ is a margin of $y$ and $r \le m(y) + s$. If $r \le s$, this holds too. So $m(x) \le m(y) + d(x, y)$. The same is true with $x$ and $y$ exchanged. So $|m(x) - m(y)| \le d(x, y)$, and $m$ is continuous. It has a smallest value $m(x_0)$, and $m(x_0) > 0$, since $x_0$ has some margin. Every $\delta$ with $0 < \delta < m(x_0)$ is a margin for all points.

Here compactness is used twice, for the finitely many balls of radius $1$ and in the theorem on smallest values. The proof tells more: how the room changes from point to point. The first proof needs no function and shows what was used.
:::

:::write separate proof | A point outside
In a space $X$ any two different points lie in two disjoint open sets. Let $K$ be a compact subset and $x$ a point outside $K$. Prove by induction that there are disjoint open sets $U$ and $V$ with $K \subseteq U$ and $x \in V$. Then find a space and a set $K$ that is not compact for which this fails.
+++ hint
Call $A$ good if it lies in an open set that is disjoint from some open set around $x$.
+++
Call a subset $A$ of $K$ good if there are disjoint open sets $U \supseteq A$ and $V \ni x$. The empty set is good, with $U = \varnothing$ and $V = X$. Subsets of good sets are good. If $U, V$ serve for $A$ and $U', V'$ for $A'$, then $U \cup U'$ and $V \cap V'$ serve for $A \cup A'$. They are open and disjoint. Each point $y$ of $K$ is different from $x$, so there are disjoint open sets $U \ni y$ and $V \ni x$, and $U \cap K$ is a good set that is open in $K$. Since $K$ is compact, $K$ is good.

On the line let $K$ be the set of all numbers $x > 0$, and let the point be $0$. Every open set around $0$ meets $K$.
:::
