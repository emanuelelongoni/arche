---
id: top.functions.partition
status: draft
reading:
- id: dev.top.functions.partition.hats
  says: Why weights must end before the border, how one makes them, and how they turn local choices into one choice.
says: |-
  Let open sets $U_i$, $i \in I$, cover a space $X$ with a distance. A **partition of unity** for this covering is a family of continuous functions $\rho_i$ from $X$ to $[0, 1]$ such that

  - the closure of the set where $\rho_i \ne 0$ lies in $U_i$,
  - each point has an open set around it on which all but finitely many $\rho_i$ are $0$,
  - $\sum_i \rho_i(x) = 1$ for every $x$.

  For every open covering of a space with a distance there is one.
needs: '[Continuous functions](/atom/top.limits.continuity) and the distance of a point from a set. For infinitely many sets
  that no finite part can replace also that [spaces with a distance are paracompact](/atom/top.metrisation.paracompact).'
techniques:
- atom: top.functions.convex-choice
  name: Average local solutions
  says: Solve the problem near each point, and take the average with the weights $\rho_i$. This works if the task prescribes
    at each point a convex set of allowed values. A condition on derivatives is not of this kind.
- atom: top.functions.partition
  name: Cut a global object into small ones
  says: Write $f = \sum \rho_i f$. Each term lives in one $U_i$, where one may have coordinates. Prove or define something
    for each term, and add up.
- atom: top.functions.partition
  name: Cut off below half of the greatest
  says: Replace positive functions $a_i$ by $\max(0, a_i - \frac12 \max_j a_j)$. At each point one survives, and each ends
    before the border of its set.
neighbours:
  stronger:
    items:
    - atom: top.metrisation.paracompact
      name: Paracompact Hausdorff spaces
      says: For a Hausdorff space such weights exist for every open covering exactly if the space is paracompact. This is
        quoted here without a proof. Every space with a distance is paracompact.
  weaker:
    items:
    - atom: top.functions.normal-tests
      name: Two sets
      says: If $U$ and $V$ cover $X$, the outsides of $U$ and of $V$ are disjoint closed sets. A function between them, cut
        off near both ends, gives $\rho$ and $1 - \rho$.
  elsewhere:
    items:
    - name: Smooth weights
      how: the same with derivatives
      says: On $\mathbb R^n$ and on manifolds the functions can be chosen with derivatives of every order. In this way one
        defines integrals over a manifold.
    - atom: ring.points.continuous
      name: The equation $1 = \sum a_i f_i$
      how: the same equation in a ring
      says: If functions of a ring have no common zero, one looks for coefficients like this in the ring itself. Then the
        zeros of the $f_i$ take the place of the outsides of the $U_i$.
  confused:
    items:
    - name: A partition of a set
      says: There each point belongs to exactly one part. Here it belongs to several, with shares that add up to $1$.
    - name: Analytic functions
      says: On a connected space an analytic function that is $0$ on a nonempty open set is $0$ everywhere. So analytic weights
        exist only in trivial cases. For complex analytic functions, passing from local to global is a real question.
  next:
    items:
    - atom: top.functions.convex-choice
      name: Choices from convex sets
      says: The most useful consequence, in one sentence.
    - atom: top.compact.tietze
      name: Tietze's theorem
      says: It also produces functions on a whole space, from one closed set.
---

## A first use

On a round table lies a cloth. From above it is covered by the light of three lamps, each with its own sharp circle. Each lamp should become weaker towards its border and go out before it, and *at every point of the cloth the brightness should be exactly $1$*. So where only one lamp shines, it has its full strength, and where two overlap, they share.

For the line and the sets $x < 1$ and $x > 0$ one can write down such lamps. Let $\rho_1$ be $1$ for $x \le \frac13$ and $0$ for $x \ge \frac23$, with a straight line between, and let $\rho_2 = 1 - \rho_1$. The closure of the set where $\rho_1 \ne 0$ consists of all $x \le \frac23$, and it lies in the first set.

:::pause
Suppose that near each point of the line somebody has found a positive continuous function with some property. The property says only that at each point $x$ the value lies in a certain convex set $C_x$. How do you get one function on the whole line?
+++
Cover the line by the intervals on which there is a function $s_i$, take weights $\rho_i$, and let $s = \sum \rho_i s_i$, where a term is $0$ outside its interval. Near each point this is a finite sum. At each $x$ the value $s(x)$ is an average of points of $C_x$, so it lies in $C_x$.
:::

## What one does with it

| Given near each point | allowed at each point | on the whole space |
| --- | --- | --- |
| a bound for $g$ from above | all numbers $\ge g(x)$ | a continuous function above $g$ |
| a scalar product on tangent vectors | all scalar products | a way to measure lengths everywhere |
| a solution of linear equations that depend on $x$ | all solutions | a solution that depends continuously on $x$ |
| a function on a small piece, to be integrated | its integral | the integral over the whole |

In the first three rows the allowed objects form a convex set. *In the last row it is not a choice but a sum:* write $f = \sum \rho_i f$ and integrate each term where one has coordinates. One then has to check that the result does not depend on the weights.

::drills are-they-weights

## How one makes them

1. Replace the covering by one of which only finitely many sets come near each point. For a finite covering there is nothing to do. For a compact space take finitely many sets. In general this step is a theorem.
2. Let $a_i(x)$ be the distance of $x$ from the outside of $U_i$, but at most $1$. It is positive exactly on $U_i$.
3. Let $a = \max a_i$ and $b_i = \max(0, a_i - \frac12 a)$. This function ends before the border of $U_i$, for where it is not $0$, one has $a_i \ge \frac12 a > 0$, and this is a closed condition.
4. Divide by the sum: $\rho_i = \frac{b_i}{\sum_j b_j}$.

:::pause
Why is the third step not superfluous? The functions $\frac{a_i}{\sum_j a_j}$ are continuous too, and their sum is $1$.
+++
They are $0$ outside $U_i$, but not before the border. If $s_i$ grows without a bound near the border, the product with the weight may jump there. With the third step the product is $0$ near all points outside $U_i$, whatever $s_i$ does.
:::

## Where it cannot help

The weights exist always, *but the allowed values at each point must form a convex set*. It is not enough that averages with constant weights are solutions. On the circle the task "the derivative with respect to the angle is $1$" has solutions near each point, and their averages with constant weights are solutions. But with weights that change, the derivatives of the weights come in. And there is no solution on the whole circle, for it would have grown by $2 \pi$ after one round.

The square root is another example. On the circle there is near each point a continuous square root, and [no continuous square root on the whole circle](/atom/top.functions.false-local-choice). The mean of two square roots is not one. In such a case the obstruction itself becomes interesting. It is counted by winding numbers and coverings, and later by cohomology.

::drills what-to-average

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write two-sets proof | Two sets and a function between them
Let $X$ be a normal space, covered by two open sets $U$ and $V$. Show, without a distance, that there are continuous functions $\rho, \sigma \ge 0$ with $\rho + \sigma = 1$ such that the closure of the set where $\rho \ne 0$ lies in $U$, and that of the set where $\sigma \ne 0$ lies in $V$.
+++ hint
Take a function $f$ between the outside of $U$ and the outside of $V$, and let $\rho$ be $0$ already where $f \le \frac13$.
+++
The outsides of $U$ and of $V$ are closed, and disjoint because $U$ and $V$ cover $X$. So there is a continuous $f$ from $X$ to $[0, 1]$ that is $0$ outside $U$ and $1$ outside $V$. Let $\rho$ be $0$ where $f \le \frac13$, $1$ where $f \ge \frac23$, and $3f - 1$ between. This is continuous, for $\rho = \min(1, \max(0, 3f - 1))$. Let $\sigma = 1 - \rho$. Where $\rho \ne 0$ we have $f > \frac13$. The closure of this set lies in the closed set where $f \ge \frac13$, and so in $U$. Where $\sigma \ne 0$ we have $f < \frac23$. The closure lies in the set where $f \le \frac23$, and so in $V$.
:::

:::write room-around proof | How much room is there?
Let $U$ be an open set in a space $X$ with a distance, and let $K$ be a closed set with $K \subseteq U$.

(a) Show that there is a continuous function $\varepsilon$ on $X$ with only positive values such that for each $x \in K$ every point at a distance less than $\varepsilon(x)$ from $x$ lies in $U$.

(b) When can one take a constant for $\varepsilon$? Give a condition on $K$ and an example in the plane where it is impossible.
+++ hint
In (a) a positive number is allowed at $x$ if it is small enough. Do the allowed numbers form a convex set?
+++
(a) For $x \in K$ let $C_x$ be the set of all numbers $\varepsilon > 0$ such that the points at a distance less than $\varepsilon$ from $x$ lie in $U$. For $x \notin K$ let $C_x$ be the set of all positive numbers. With a number each smaller positive number is allowed, so $C_x$ is convex. Around each point there is a constant choice. If $x \in K$, let the ball of radius $2r$ around $x$ lie in $U$. Then $r$ is allowed for all points at a distance less than $r$ from $x$. If $x \notin K$, there is an open set around $x$ that does not meet $K$, and on it $1$ is allowed. So by averaging one gets a continuous choice.

(b) If $K$ is compact, the continuous function $\varepsilon$ has a positive minimum on $K$ (if $K$ is not empty), and this constant will do. In the plane let $K$ be the line $y = 0$, and let $U$ consist of all points with $|y| < \frac1{1 + x^2}$. For a constant $\varepsilon > 0$ the point $(x, \frac\varepsilon2)$ is not in $U$ if $|x|$ is large.
:::
