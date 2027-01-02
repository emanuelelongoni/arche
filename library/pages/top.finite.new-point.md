---
id: top.finite.new-point
status: draft
reading:
- id: dev.top.finite.new-point.over-the-top
  says: How the open sets around the new point are forced, and how one recognises the new space.
- id: dev.top.finite.standing-still.every-question-answered
  says: What happens if one adds more than one point, and why one new point is the least that is possible.
says: |-
  Let $X$ be a space in which any two points have disjoint open sets around them (a *Hausdorff* space). Add one new point $\infty$. Let the open sets of $X^* = X \cup \lbrace \infty \rbrace$ be

  - the open sets of $X$, and
  - the sets $X^* \setminus K$, where $K$ is a compact subset of $X$.

  Then $X^*$ is a compact space, and $X$ is an open part of it with its old topology. It is called the **one-point compactification** of $X$.

  It is a Hausdorff space if and only if $X$ is *locally compact*: each point of $X$ has a compact set around it that contains an open set around the point. In this case it is the only compact Hausdorff space that becomes $X$ when one point is removed.
needs: What a [compact](/atom/top.compact.sequential) space is, and that in a Hausdorff space [compact sets are closed](/atom/top.sep.compact).
techniques:
- atom: top.infinity.bijection
  name: Find the new space, do not build it
  says: Look for a known compact Hausdorff space $Z$ with a point $p$ such that $Z$ without $p$ is $X$. Then $Z$ is $X^*$.
    No open set has to be compared.
- name: Two regions
  says: To prove something at infinity, cut the space into a compact set $K$, where you use compactness, and its outside,
    where everything is near $\infty$. A function with a limit at infinity is almost constant outside some $K$.
- name: Continue the map by infinity
  says: If the preimage of each compact set is compact, a continuous map $X \to Y$ extends to $X^* \to Y^*$ with $\infty \mapsto
    \infty$. Then theorems on compact spaces apply to it.
neighbours:
  weaker:
    items:
    - name: A sequence and its limit
      says: The numbers $1, 2, 3, \dots$, each open by itself, with one new point. A continuous function on this space is
        a convergent sequence together with its limit.
    - atom: geo.inversion.stereographic
      name: The circle and the sphere
      says: $\mathbb R^n$ with one new point is a sphere of dimension $n$, by projection from a pole.
  stronger:
    items:
    - atom: top.finite.least-most
      name: Any compact space around $X$
      says: One may add more points. For a discrete space all possibilities lie between the space with one new point and the
        space of all ultrafilters.
  elsewhere:
    items:
    - name: The projective line
      how: the same for the line, and different in higher dimensions
      says: The points are the directions through the origin of the plane. Each direction has a slope, a real number, except
        the vertical one. So $\mathbb R$ with one new point is the space of all directions. In dimension $n \ge 2$ projective
        space adds a whole hyperplane at infinity, and not one point.
  confused:
    items:
    - name: The line with $-\infty$ and $+\infty$
      says: Here two points are added, and one gets a closed interval. A function such as $\arctan$ can be continued to these
        two points, and not to a single one.
    - atom: top.infinity.restless
      name: A sequence without a limit
      says: Such a sequence need not tend to $\infty$. The sequence $0, 1, 0, 3, 0, 5, \dots$ returns to $0$ again and again.
    - atom: top.compact.completion
      name: The completion of a metric space
      says: Completing adds limits for the Cauchy sequences, and nothing else. The line is complete already. The open interval
        $(0, 1)$ gets two points, and not one.
  next:
    items:
    - atom: top.metrisation.stone-cech
      name: All functions decide
      says: The largest compact Hausdorff space around $X$, to which every bounded continuous function extends.
---

## A first use

A function $f$ on the line is continuous, and it has the same limit $L$ for $x \to \infty$ and for $x \to -\infty$. Is $f$ bounded? Has it a largest value? One can prove this by hand, with an interval $[-R, R]$ and two ends. Here is another way.

Add one point to the line, and give $f$ the value $L$ there. The new function is continuous, because outside some compact set the values of $f$ are as near to $L$ as one likes. The line with the new point is compact. Its values form a compact set of real numbers, because the image of a compact space is compact. Such a set is closed and bounded, so the new function has a largest and a smallest value, and $f$ is bounded. If some value of $f$ is greater than $L$, then the largest value is taken at an old point.

*Nothing in this needs the line.* It is true on every locally compact Hausdorff space, for every continuous real function with a limit at infinity.

:::pause
Has $f(x) = -\frac1{1 + x^2}$ a largest value on the line? And on the line with its new point?
+++
On the line it has none, for $f(x) < 0$ comes as near to $0$ as one likes. On the line with the new point the largest value is $0$, and it is taken at $\infty$. The smallest value $-1$ is taken at $0$.
:::

## The same space in many places

| $X$ | near $\infty$ means | $X^*$ |
| --- | --- | --- |
| the numbers $1, 2, 3, \dots$, each open by itself | beyond every number | a sequence with its limit |
| the line | outside every bounded interval | a circle |
| the plane | outside every disc around the origin | a sphere |
| an open disc | near the edge, anywhere | a sphere |
| $n$ separate lines | outside a bounded part of each | $n$ circles with one common point |
| a compact space | nothing is near | $X$ and one separate point |
| the fractions | nothing separates $\infty$ from any fraction | compact, but no Hausdorff space |

The fourth row shows that "near infinity" does not depend on the distance. It depends only on which sets are compact.

::drills near-infinity

## Why it is forced

Suppose that $Z$ is a compact Hausdorff space, that $p$ is a point of $Z$, and that $X$ is $Z$ without $p$. Let $V$ be open in $Z$ with $p \in V$. The complement of $V$ is closed in a compact space, so it is compact, and it lies in $X$. Conversely, the complement of a compact subset of $X$ is open in $Z$, because in a Hausdorff space compact sets are closed. So the open sets around $p$ are what the definition says. There was no freedom.

And why must each point of $X$ have a compact neighbourhood? Separate it from $p$ by disjoint open sets $U$ and $V$. Then the complement of $V$ is compact and contains $U$.

:::note
*Not every space can be made compact by one point*, if one insists on separated points. For the fractions, and for the space of all sequences with a finite sum of squares, one needs many new points.
:::

## The move it allows

*Treat infinity as a point like the others.* The map $z \mapsto \frac1z$ is defined on the complex plane without $0$. On the sphere $\mathbb C^* = \mathbb C \cup \lbrace \infty \rbrace$ let it send $0$ to $\infty$ and $\infty$ to $0$. Now it is a homeomorphism of the sphere. It is a rotation through a half turn. So what happens near $\infty$ can be carried to $0$ and looked at there.

For example, how does $f(z) = \frac{z^2 + 1}{2z^2 - z}$ behave near infinity? Put $z = \frac1w$ and get $\frac{1 + w^2}{2 - w}$. For $w = 0$ this is $\frac12$, and nothing special happens there.

::drills treat-as-point

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write proper proof | Which maps go to infinity?
Let $X$ and $Y$ be locally compact Hausdorff spaces, and let $f : X \to Y$ be continuous. Let $f^* : X^* \to Y^*$ agree with $f$ on $X$ and send $\infty$ to $\infty$.

(a) Show that $f^*$ is continuous if and only if the preimage of every compact subset of $Y$ is compact.

(b) Show that in this case $f$ sends closed subsets of $X$ to closed subsets of $Y$.

(c) Which of the functions $x^3 - x$, $e^x$ and $x \sin x$ on the line have the property in (a)?
+++ hint
For (a) look at the preimage of an open set around $\infty$.
+++ hint
For (b), add the point $\infty$ to the closed set.
+++
(a) The preimage of an open $V \subseteq Y$ under $f^*$ is $f^{-1}(V)$, which is open. The preimage of $Y^* \setminus K$ is $X^* \setminus f^{-1}(K)$. This contains $\infty$, so it is open if and only if $f^{-1}(K)$ is a compact subset of $X$.

(b) Let $C$ be closed in $X$. Then $C \cup \lbrace \infty \rbrace$ is closed in $X^*$, for its complement $X \setminus C$ is open. So it is compact, and its image $f(C) \cup \lbrace \infty \rbrace$ is compact and closed in the Hausdorff space $Y^*$. The part of it in $Y$ is $f(C)$, and it is closed in $Y$.

(c) Only $x^3 - x$. The preimage of a closed bounded set is closed. For $x^3 - x$ it is bounded, because $|x^3 - x|$ tends to infinity. For $e^x$ the preimage of $[0, 1]$ consists of all $x \le 0$. For $x \sin x$ the preimage of $\lbrace 0 \rbrace$ contains all multiples of $\pi$.
:::

:::write open-part proof | Open parts of compact spaces
Show that a space is a locally compact Hausdorff space if and only if it is homeomorphic to an open part of a compact Hausdorff space.
+++ hint
One direction is the theorem. For the other, separate the point from the complement of the open part.
+++
If $X$ is a locally compact Hausdorff space, it is an open part of the compact Hausdorff space $X^*$.

Conversely let $X$ be open in a compact Hausdorff space $Z$. Any two points of $X$ have disjoint open sets around them in $Z$, and their parts in $X$ separate the points in $X$. Let $x \in X$. The set $Z \setminus X$ is closed, so it is compact. So there are disjoint open sets $U$ around $x$ and $V$ that contains $Z \setminus X$. Then $K = Z \setminus V$ is closed in $Z$, hence compact. It lies in $X$ and contains the open set $U$ around $x$. So $x$ has a compact neighbourhood in $X$.
:::
