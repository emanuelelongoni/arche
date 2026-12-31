---
id: dev.top.functions.countable-distance.half-of-the-half
title: When does a topology come from a distance?
status: draft
commission: the reading "when-topology-come-from-distance" of the inquiry "functions-enough" in docs/proposals/levels
mathematics: dev.top.functions.countable-distance.half-of-the-half/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Take two endless lists of the digits $0$ and $1$. Go through them place by place, and add $\frac1{2^n}$ for each place $n$ at which they differ. This is a distance. Lists that agree at the first three places and differ at all later ones have the distance $\frac1{16} + \frac1{32} + \dots = \frac18$.

Now take a digit not for every place $1, 2, 3, \dots$, but for *every real number*. Such a list is nothing but a set of real numbers, with $1$ for yes and $0$ for no. Call a family of lists open if for each list $x$ in it there are finitely many places such that all lists that agree with $x$ at these places belong to the family. This space is [compact](/read/dev.top.compact.tychonoff.shoes-and-socks). Two different lists differ at some place. The lists with $0$ at this place and those with $1$ there are two disjoint open sets. So it is a Hausdorff space.

:::write guess line | A distance?
Is there a distance on these lists that has exactly these open sets? What do you believe, and what speaks for it?
:::

## Add up the differences

We begin with a compact Hausdorff space $X$ and a list of continuous functions $f_1, f_2, f_3, \dots$ from $X$ to $[0, 1]$. Suppose that they tell any two points apart. Each function measures one kind of difference. Now add up all of them, the first with the weight $\frac12$, the next with $\frac14$, and [so on][^dials]:
$$d(x, y) = \sum_{n \ge 1} \frac{|f_n(x) - f_n(y)|}{2^n}.$$

[^dials]: ![dials]
  A row of dials, one for each function. Each counts half as much as the one before. The far ones change the sum only very little.

::live top-functions/weights

In the second row of weights the sum of all $\frac1{n^2}$ is [known to be $\frac{\pi^2}6$](/atom/ana.series.basel). Take away the first ten weights, and you have what the later places can add at most.

*This is a distance.* It is $0$ only if all functions agree, so only for $x = y$. And for each single term one has $|f_n(x) - f_n(z)| \le |f_n(x) - f_n(y)| + |f_n(y) - f_n(z)|$.

*It has the right open sets.* Fix $x$. As a function of $y$, the sum $d(x, y)$ is [a uniformly convergent series of continuous functions][^uniform], so it is continuous on $X$. So each ball around $x$ is open in $X$. This says that the map from $X$ to the metric space $(X, d)$ that leaves every point where it is, is continuous. It is a bijection from a compact space to a Hausdorff space. *So it is a homeomorphism.* We had to check only that balls are open in $X$. That every open set of $X$ is open for the distance comes from compactness.

[^uniform]: The terms after the $N$-th together are at most $2^{-N}$, for all $y$ at once. This is what the weights are for.

:::atom top.functions.countable-distance | Countably many functions
The topology of a compact Hausdorff space comes from a distance if and only if there is a list of continuous functions $f_1, f_2, \dots$ from $X$ to $[0, 1]$ that tell any two points apart.
:::

A space whose open sets come from a distance is called *metrisable*.

For the other direction let a distance be given. If the space is empty, any list of functions will do. Now let it have at least one point. For each $k$ [finitely many balls of radius $\frac1k$](/read/dev.top.compact.three-forms.one-more-axis) cover $X$. Let $q_1, q_2, \dots$ be a list of all their centres, for all $k$. The functions $f_n(x) = \min(1, d(x, q_n))$ tell points apart: if $x \ne y$, some centre $q_n$ is nearer to $x$ than $\frac12 d(x, y)$ and nearer than $1$, and it is farther from $y$ than from $x$.

:::pause
Why did we need weights? What happens to $\sum |f_n(x) - f_n(y)|$ for lists of digits?
+++
Two lists may differ at infinitely many places, and the sum is infinite. Even if one takes the largest difference in place of the sum, something is wrong. Two different lists then always have the distance $1$, and every list would be an open set by itself. Then the space would not be compact.
:::

::drills distances-from-lists

## Too many digits

Now the lists with a digit for every real number. The first idea is to use the same formula. Every place gets a weight, a positive number, and one adds the weights of the places at which two lists differ. Compare the list with only zeros and the list with only ones. *All* weights are added up.

But [uncountably many positive numbers have no finite sum][^pigeon]. So this formula fails, with any weights.

[^pigeon]: Each weight is greater than $\frac1n$ for some $n$. If for each $n$ there were only finitely many weights greater than $\frac1n$, all of them could be put in a list. So for some $n$ infinitely many weights are greater than $\frac1n$. For every bound $M$ one can take more than $nM$ of these, and their sum is greater than $M$.

*This excludes one formula. It does not exclude every distance.* Somebody might have a better idea. To exclude them all we need a property that every distance has, and that nothing on this space can have.

For a fixed point $x$, the distance from $x$ is a continuous function that is $0$ *only* at $x$. Is there such a function on our space?

Let $f$ be any continuous real function on it, and let $x$ be a list. Continuous means this: for each $n$ there are finitely many places such that $f(y)$ differs from $f(x)$ by less than $\frac1n$ if $y$ agrees with $x$ at these places. Take these finitely many places for $n = 1$, for $n = 2$, and so on. Together they are only [countably many places][^countable]. If $y$ agrees with $x$ at all of them, $f(y) = f(x)$.

[^countable]: ![places]
  Finitely many places for $1$, for $\frac12$, for $\frac13$ and so on. All together form a list, and most real numbers are not in it.

*But there are more real numbers than a list can hold.* So there is a place at which $x$ can be changed without $f$ noticing. Change the digit of $x$ there. The new list $y$ is different from $x$, and $f(y) = f(x)$. So no continuous function is $0$ only at one point.

:::atom top.functions.big-cube | No distance
Let $J$ be an uncountable set. The space of all lists of digits $0$ and $1$ with one place for each element of $J$ is a compact Hausdorff space, and its topology does not come from any distance.
:::

:::pause
The points of the space can still be told apart by functions, for each digit is a continuous function. Where is the contradiction to the theorem on countably many functions?
+++
There is none. Here one needs uncountably many functions. Let a list of continuous real functions be given, and a point $x$. For each of them there are countably many places that decide its value near $x$ in the way just described. All together these are still countably many. Change $x$ at another place, and none of the functions notices it.
:::

:::recall guess
There is no such distance. That one formula fails would not be enough. The proof speaks about all distances at once.
:::

## Without compactness

In a Hausdorff space that is not compact, countably many functions that tell points apart need not be enough. It is enough if there are *countably many* continuous functions to $[0, 1]$ that [tell points from closed sets](/read/dev.top.metrisation.completely-regular.all-the-values). When are there such functions?

Suppose that $X$ is a Hausdorff space with two properties.

- *There is a countable base:* a list of open sets, such that every open set is a union of some of them.
- *It is regular:* around every point $x$ of an open set $V$ there is an open $U$ whose closure lies in $V$.

:::atom top.compact.metrisation | Urysohn's theorem
Then the topology of $X$ comes from a distance.
:::

Such a space is [normal][^fold], so there is a function between any two disjoint closed sets. For each pair $U, V$ of sets of the base with $\overline U \subseteq V$ choose a continuous $f$ from $X$ to $[0, 1]$ that is $1$ on $\overline U$ and $0$ outside $V$. *There are only countably many pairs*, so this is a list $f_1, f_2, \dots$ If there are only finitely many functions, or none, fill the list with the function that is $0$ everywhere.

[^fold]: Let $A$ and $B$ be closed and disjoint. Let $U_1, U_2, \dots$ be a list of the sets of the base whose closures do not meet $B$, and $V_1, V_2, \dots$ one of those whose closures do not meet $A$. If there are too few, fill the list with empty sets. The $U_n$ cover $A$: as the space is regular, each point of $A$ has an open set around it whose closure does not meet $B$, and this contains a set of the base around the point. In the same way the $V_n$ cover $B$. From $U_n$ take away the closures of $V_1, \dots, V_n$, and from $V_n$ those of $U_1, \dots, U_n$. The new sets are open. All new $U_n$ together still cover $A$, all new $V_n$ together cover $B$, and no new $U_m$ meets a new $V_n$. So the two unions separate $A$ and $B$.

These functions tell points from closed sets. Let $O$ be open and $x \in O$. Some $V$ of the base lies in $O$ and contains $x$. As $X$ is regular, some $U$ of the base contains $x$ and has its closure in $V$. The function of this pair is $1$ at $x$ and $0$ outside $O$.

Now take the same sum $d(x, y)$ as before. It is a distance, and balls are open. Conversely let $O$ be open around $x$, and let $f_n$ be $1$ at $x$ and $0$ outside $O$. If $d(x, y) < \frac1{2^n}$, then $f_n(y) > 0$, so $y$ lies in $O$. *The ball with this radius lies in $O$.*

This is not yet the full answer. An uncountable set in which every point is open by itself has a distance, with $1$ between any two different points and $0$ from each point to itself, and it has no countable base. The full answer is a theorem of Nagata and Smirnov, which we only state. Call a family of sets *locally finite* if each point has an open set around it that meets only finitely many of them.

:::atom top.metrisation.nagata-smirnov | The full answer
The topology of a space comes from a distance if and only if its points are closed, the space is regular, and it has a base that is the union of countably many locally finite families of open sets.
:::

:::note
*A list of points is not enough.* On the line let the intervals that contain their left end but not their right end be the base. The fractions are dense in this space, and it is normal, but [its topology does not come from a distance](/atom/top.characterisations.sorgenfrey).
:::

::drills distance-or-none

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If countably many continuous functions from a compact space to $[0, 1]$ tell its points apart, the sum of the absolute differences $|f_n(x) - f_n(y)|$ with the weights $\frac12, \frac14, \frac18, \dots$ is a distance that gives the topology.
- The topology of a compact Hausdorff space comes from a distance exactly if countably many *continuous* functions to $[0, 1]$ tell its points apart.
- To show that there is no distance at all, find a property of every distance. The distance from $x$ is continuous and $0$ only at $x$. On lists with uncountably many places no continuous function is $0$ at only one point.
- A regular Hausdorff space with a countable base has a distance.
:::

## Problems

:::write distance-or-not proof | Has it a distance?
Decide for each space whether its topology comes from a distance, and prove your answer.

(a) The product of countably many compact spaces with distances.

(b) An uncountable set $D$ with one more point $\infty$. A set is open if it does not contain $\infty$, or if only finitely many points are missing in it.

(c) A Hausdorff space $Y$ that is the image of a compact space $X$ with a distance under a continuous map $p$.
+++ hint
For (b) let $f$ be a continuous real function on the space. At how many points of $D$ can its value differ from $f(\infty)$?
+++ hint
For (c) find a countable base of $Y$. Begin with a countable base of $X$, and take all unions of finitely many of its sets. Which points $y$ have all their preimages in such a union?
+++
(a) Yes. The product is a compact Hausdorff space. On each factor there is, by the theorem, a list of continuous functions to $[0, 1]$ that tell its points apart. Apply them to the coordinates. All together these are countably many continuous functions on the product. If they are finitely many, or none, add the function that is $0$ everywhere again and again, so that they form a list. Two different points differ in some coordinate, so one of the functions tells them apart.

(b) No. The space is compact, for an open set around $\infty$ leaves only finitely many points to be covered. It is a Hausdorff space, since $\lbrace x \rbrace$ and its complement are open for $x \in D$. Let $f$ be a continuous real function. For each $n$ the set where $|f(x) - f(\infty)| < \frac1n$ is open and contains $\infty$, so only finitely many points are outside. Hence $f(x) = f(\infty)$ for all but countably many $x$. For a list of continuous real functions the exceptional points of all of them together are still only countably many. As $D$ is uncountable, there is a point $x$ in $D$ that no function of the list tells from $\infty$.

(c) Yes. $Y$ is compact as the image of a compact space, and so it is regular. It is enough to find a countable base. For each $n$ finitely many balls of radius $\frac1n$ cover $X$, and all these balls together are a countable base of $X$. For let $x$ lie in an open set $O$, and let the ball of radius $r$ around $x$ lie in $O$. Choose $n$ with $\frac2n < r$. One of the balls of radius $\frac1n$ contains $x$, and all its points are nearer to $x$ than $\frac2n$, so it lies in $O$. Let $\mathcal B$ be the family of all unions of finitely many of them. It is countable. For $B$ in $\mathcal B$ let $W_B$ be the set of all $y$ such that all points $x$ with $p(x) = y$ lie in $B$. The other points of $Y$ form the image of the closed set $X \setminus B$. This image is compact, so it is closed, and $W_B$ is open. Now let $V$ be open in $Y$ and $y \in V$. The points $x$ with $p(x) = y$ form a compact set inside the open set $p^{-1}(V)$. So finitely many balls of the base inside $p^{-1}(V)$ cover it. Let $B$ be their union. Then $y \in W_B$. If $y' \in W_B$, then $y' = p(x)$ for some $x$, for $p$ reaches every point, and $x \in B$, so $y' \in V$. So $W_B \subseteq V$. The countably many sets $W_B$ are a base.
:::

:::write memory proof | From memory
Prove that no distance gives the topology of the space of all functions from an uncountable set $J$ to $\lbrace 0, 1 \rbrace$, with the following open sets. A set is open if for each function $x$ in it there are finitely many places such that every function that agrees with $x$ at these places belongs to the set.
+++ hint
Suppose there were a distance $d$. Look at the continuous function $y \mapsto d(x, y)$.
+++
Let $d$ be such a distance, and let $x$ be a point. The function $f(y) = d(x, y)$ is continuous. For each $n$ the set of all $y$ with $f(y) < \frac1n$ is open and contains $x$. So there is a finite set $S_n$ of places such that $f(y) < \frac1n$ for each $y$ that agrees with $x$ on $S_n$. The union $S$ of the sets $S_n$ is countable. As $J$ is not countable, there is a place $j$ outside $S$. Let $y$ differ from $x$ at the place $j$ and nowhere else. It agrees with $x$ on every $S_n$, so $f(y) < \frac1n$ for all $n$, and $d(x, y) = 0$. But $y \ne x$. This is a contradiction.
:::

:::write one-cube proof | One cube for all
Let $Q$ be the space of all endless lists $(t_1, t_2, \dots)$ of numbers from $0$ to $1$, as a product of intervals.

(a) Show that every compact space with a distance is homeomorphic to a closed part of $Q$.

(b) Show that a compact Hausdorff space has a distance if and only if it is homeomorphic to a closed part of $Q$.

(c) Conclude that a compact space with a distance has at most as many points as there are real numbers.
+++ hint
The functions of the list are the coordinates.
+++
(a) The empty space is the empty part of $Q$. Otherwise the theorem gives continuous functions $f_1, f_2, \dots$ from $X$ to $[0, 1]$ that tell any two points apart. The map $x \mapsto (f_1(x), f_2(x), \dots)$ is continuous and one to one, from a compact space to the Hausdorff space $Q$. So it is a homeomorphism to its image, and the image is compact and therefore closed.

(b) One direction is (a). Conversely, $Q$ has a distance, for its coordinates are countably many continuous functions that tell points apart, and $Q$ is a compact Hausdorff space. So each part of $Q$ has one.

(c) A point of $Q$ is a list of real numbers. For each number from $0$ to $1$ choose one way to write it in base two as $0.b_1 b_2 b_3 \dots$ (for $1$ take only ones). Write each number of the list in this way, and arrange all digits of all the numbers in one single list. Different points give different lists, for from the single list one gets back all the numbers. So there are at most as many points as lists of the digits $0$ and $1$. And there are at most as many of these as real numbers: read such a list in base *three*. If two lists differ for the first time in the place $k$, this place makes a difference of $3^{-k}$, and all later places together make at most half of this. So different lists give different numbers.
:::
