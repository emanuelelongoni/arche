---
id: top.functions.normal-tests
status: draft
reading:
- id: dev.top.functions.normal-tests.contour-lines
  says: How a continuous function is made from open sets, line by line, and why neighbouring lines must not touch.
- id: dev.top.compact.tietze.two-thirds
  says: 'The last of the four tests: functions on closed sets can be continued.'
- id: dev.top.metrisation.completely-regular.all-the-values
  says: What becomes possible if functions tell points from closed sets, and why telling points from points is not enough.
says: |-
  A topological space $X$ is **normal** if any two closed sets without a common point have open sets around them without a common point. The following say the same:

  (a) $X$ is normal.

  (b) If a closed set $A$ lies in an open set $U$, there is an open $V$ with $A \subseteq V$ and $\overline V \subseteq U$.

  (c) For any two disjoint closed sets there is a continuous function from $X$ to $[0, 1]$ that is $0$ on the one and $1$ on the other.

  (d) Every continuous real function on a closed set of $X$ is the restriction of one on $X$.

  That (a) gives (c) is *Urysohn's lemma*.
needs: '[Open and closed sets, and continuous maps](/atom/top.limits.continuity). Nothing about distances is assumed.'
techniques:
- atom: top.functions.normal-tests
  name: Put something in between, again and again
  says: Condition (b) gives an open set between any two that are given. Do this for all fractions with the denominators $2,
    4, 8, \dots$ and read off a height.
- atom: top.compact.urysohn-metric
  name: Compare two distances
  says: In a space with a distance no induction is needed. The function $\frac{d(x, A)}{d(x, A) + d(x, B)}$ does everything
    at once, if neither set is empty.
- atom: top.compact.metrisation
  name: Leave out the closures step by step
  says: If each of the sets is covered by a list of open sets whose closures stay away from the other, take from the $n$-th
    of the one list the closures of the first $n$ of the other list.
neighbours:
  weaker:
    items:
    - atom: top.compact.urysohn-metric
      name: Spaces with a distance
      says: All of them are normal.
    - atom: top.sep.zones-result
      name: Compact Hausdorff spaces
      says: First separate a point from a closed set by finitely many open sets, and then two closed sets.
    - atom: top.compact.metrisation
      name: Regular spaces with a countable base
      says: They are normal, and moreover their topology comes from a distance if their points are closed.
  stronger:
    items:
    - atom: top.metrisation.completely-regular
      name: Completely regular spaces
      says: Functions tell each *point* from each closed set. If the points are closed, normal spaces have this property.
        It passes to all subspaces and products.
  elsewhere:
    items:
    - name: Smooth functions
      how: the same with derivatives
      says: On $\mathbb R^n$ the function in (c) can be chosen with derivatives of every order. One adds up small smooth hats.
    - name: Orders
      how: the same construction, by filling gaps
      says: Between any two fractions there is another one. The contour lines carry this order into the space, with $\overline
        U \subseteq V$ in the place of $<$.
  confused:
    items:
    - name: Hausdorff spaces
      says: There only two *points* have disjoint open sets around them. A Hausdorff space need not be normal.
    - name: Normal subgroups, normal operators
      says: The word has nothing to do with these.
    - atom: top.metrisation.false-product
      name: Products of normal spaces
      says: They need not be normal, not even for two factors.
  next:
    items:
    - atom: top.compact.tietze
      name: Tietze's theorem
      says: The step from (c) to (d), with a rough guess that is corrected for ever.
    - atom: top.functions.partition
      name: Weights with the sum one
      says: With functions between closed sets one can average local choices.
    - atom: top.compact.metrisation
      name: Urysohn's theorem on distances
      says: Countably many functions, added up, give a distance.
---

## A first use

Two countries on a map have no common border and do not touch. Both are closed sets in the plane. One wants a smooth passage of colour from red on the one to blue on the other, with every mixture in between. In a space with a distance one can write it down:
$$f(x) = \frac{d(x, A)}{d(x, A) + d(x, B)}.$$
The denominator is $0$ only at a point that has the distance $0$ from both. Such a point would lie in both sets, because they are closed. *So this formula contains the whole reason*, and it shows what one has to replace if there is no distance.

:::pause
The curves $y = 0$ and $y = \frac1x$ for $x > 0$ are closed in the plane and disjoint, but their distance is $0$. Does the formula still give a continuous function that is $0$ on the first and $1$ on the second?
+++
Yes. At each single point at least one of the two distances is positive. That there are points with both distances small does not matter. The function only becomes steeper and steeper far away on the right.
:::

## Four ways to use the same property

| Given | wanted | test |
| --- | --- | --- |
| two disjoint closed sets | disjoint open sets around them | (a) |
| a closed set in an open one | room between the two | (b) |
| two disjoint closed sets | a continuous passage from $0$ to $1$ | (c) |
| a function on a closed set | a function on the whole space | (d) |

To *prove* that a space is normal, one takes (a) or (b), for they speak only about single open sets. To *use* that it is normal, one takes (c) or (d). The work lies between the two halves of the table.

::drills which-spaces-are-normal

## How it can be proved

- *(a) gives (b).* Separate $A$ from the outside of $U$.
- *(b) gives (c).* Choose an open $U(0)$ around $A$ whose closure stays inside $U(1)$, the outside of $B$. Then choose $U(\frac12)$ between them, then $U(\frac14)$ and $U(\frac34)$, and so on. Whenever $r < s$, the closure of $U(r)$ lies in $U(s)$. Let $f(x)$ be the greatest lower bound of all $r$ with $x \in U(r)$, and $1$ if there is none.
- *(c) gives (d).* [Guess roughly and correct the error](/atom/top.compact.tietze).
- *(d) gives (c) and (a).* On the closed set $A \cup B$ the function with the value $0$ on $A$ and $1$ on $B$ is continuous. Extend it and cut it off at $0$ and $1$. The sets where it is less than $\frac12$ and greater than $\frac12$ separate $A$ and $B$.

The closures in the second step are essential. If only $U(r) \subseteq U(s)$ holds, [the function may jump](/atom/top.functions.false-nested).

## What it does not say

*Nothing about the points outside $A \cup B$.* The function in (c) may be $0$ at some of them. For a closed set $A$ in a space with a distance there is a function that is $0$ exactly on $A$, namely the distance from $A$ (and the constant $1$ if $A$ is empty). In a general normal space there need not be one. It exists exactly if $A$ is an intersection of countably many open sets.

*Nothing about points, unless they are closed.* On a set with at least two points in which only the empty set and the whole set are open there are no two nonempty disjoint closed sets. So this space is normal, and all continuous real functions on it are constant. For this reason one often asks in addition that points are closed.

*Nothing about subspaces.* A closed part of a normal space is normal, for its closed sets are closed in the whole space. For other parts this may fail.

::drills functions-between

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write zero-exactly proof | Zero exactly there
Let $A$ be a closed set in a normal space $X$. Show that there is a continuous function $f$ from $X$ to $[0, 1]$ that is $0$ exactly on $A$, if and only if $A$ is the intersection of countably many open sets.
+++ hint
One direction: where is $f < \frac1n$?
+++ hint
For the other direction take one function for each of the open sets, and add them up with weights.
+++
If $f$ is $0$ exactly on $A$, then $A$ is the intersection of the open sets where $f < \frac1n$.

Conversely let $A$ be the intersection of the open sets $U_1, U_2, \dots$ For each $n$ the closed set $A$ and the outside of $U_n$ are disjoint. So there is a continuous $f_n$ from $X$ to $[0, 1]$ that is $0$ on $A$ and $1$ outside $U_n$. Let $f = \sum 2^{-n} f_n$. The series converges uniformly, so $f$ is continuous, and its values lie between $0$ and $1$. On $A$ it is $0$. A point outside $A$ lies outside some $U_n$, and there $f \ge 2^{-n} > 0$.
:::

:::write compact-is-normal proof | Compact Hausdorff spaces are normal
Let $X$ be a compact Hausdorff space.

(a) Let $B$ be closed and $x$ a point outside $B$. Find disjoint open sets around $x$ and $B$.

(b) Let $A$ and $B$ be closed and disjoint. Find disjoint open sets around them.
+++ hint
In (a), separate $x$ from every single point of $B$, and then use that $B$ is compact.
+++
(a) For each $y \in B$ there are disjoint open sets $U_y$ around $x$ and $V_y$ around $y$. A closed subset of a compact space is compact, so finitely many $V_{y_1}, \dots, V_{y_n}$ cover $B$. Their union is an open set around $B$. The intersection of $U_{y_1}, \dots, U_{y_n}$ is an open set around $x$, since there are only finitely many. It does not meet the union. (If $B$ is empty, take $X$ and the empty set.)

(b) By (a) there are for each $x \in A$ disjoint open sets $U_x$ around $x$ and $V_x$ around $B$. Finitely many of the $U_x$ cover $A$. Their union and the intersection of the corresponding $V_x$ are disjoint open sets around $A$ and $B$. (If $A$ is empty, take the empty set and $X$.)
:::
