---
id: top.loops.degree
status: draft
reading:
- id: dev.top.loops.degree-homotopy.four-bearings
  says: How one counts turns from single directions, when this is allowed, and why the number does not change.
- id: dev.top.turns.zero-inside.dog-at-the-tree
  says: 'What follows if the number is not 0: roots, fixed points, points of rest.'
says: |-
  Write $e(t) = \cos 2 \pi t + i \sin 2 \pi t$. Let $\alpha$ be a loop on the circle $S^1$, a continuous map from $[0, 1]$ to $S^1$ with $\alpha(0) = \alpha(1)$. There is a continuous real function $\tilde \alpha$ with $e(\tilde\alpha(s)) = \alpha(s)$ for all $s$. The **degree** of $\alpha$, or its *number of turns*, is
  $$\deg \alpha = \tilde\alpha(1) - \tilde\alpha(0).$$
  It is a whole number, and it does not depend on the choice of $\tilde\alpha$. For a continuous map $f$ of the circle to itself, $\deg f$ is the degree of the loop $s \mapsto f(e(s))$.
needs: '[A continuous angle](/atom/top.loops.path-lifting) exists along every path on the circle, and it is determined by
  its first value.'
techniques:
- atom: top.turns.notes
  name: Take short steps
  says: Cut the path so finely that the direction never gets opposite to the last noted one. Then the short angles from note
    to note add up to the angle.
- atom: top.loops.degree-homotopy
  name: Deform to something known
  says: The degree does not change while the loop is deformed on the circle. So replace the map by a power, or by a constant.
- atom: top.turns.zero-inside
  name: Look at the rim
  says: If a map of the disc to the plane is never $0$, its direction on the rim has the degree $0$. So a degree that is not
    $0$ proves that there is a zero inside.
neighbours:
  same:
    items:
    - atom: top.turns.circle-integers
      name: The fundamental group of the circle
      says: Two loops on the circle with the same base point are homotopic exactly if they have the same degree. So the group
        is that of the whole numbers.
  weaker:
    items:
    - name: Passing one point
      says: For a smooth loop and most points $q$ of the circle one can count how often the loop passes $q$ forwards, and
        subtract how often backwards. This gives the degree.
  elsewhere:
    items:
    - atom: top.loops.winding
      name: An integral
      how: the same number, computed
      says: For a loop in the complex plane without $0$ that is differentiable with a continuous derivative, the number of
        turns is $\frac1{2 \pi i} \int \frac{dz}z$.
    - name: The degree on spheres
      how: the same idea with more dimensions
      says: Maps of the sphere $S^n$ to itself have a degree too. It is defined with homology or by counting preimages with
        signs.
  confused:
    items:
    - name: The number of preimages
      says: 'The map $z \mapsto z^2$ has degree $2$, and each point has two preimages. But a map of degree $0$ may still reach
        every point: go once around and back.'
    - name: The degree of a polynomial
      says: For $z^n + \dots$ on a very large circle both numbers agree. On a small circle the number of turns is often smaller.
    - atom: top.turns.false-zero-winding
      name: Turns around several points
      says: In the plane without two points the numbers of turns do not tell whether a loop can be pulled to a point.
  next:
    items:
    - atom: top.loops.degree-homotopy
      name: No deformation changes it
      says: The most important property.
    - atom: top.loops.brouwer
      name: Brouwer's fixed point theorem
      says: The best known consequence.
    - atom: top.loops.borsuk-ulam
      name: Opposite points
      says: If $f(-z) = -f(z)$ for all $z$, the degree is odd. This leads to two equally warm places.
---

## A first use

Wrap a ribbon around a cylinder and glue its ends. You may pull it, press it into folds and let it run back for a while. *How often it goes around does not change*, unless you cut it or lift it over an end. The degree is this number.

It is easy to compute for the powers. The map $z \mapsto z^n$ sends $e(s)$ to $e(ns)$. The angle $ns$ grows from $0$ to $n$. So the degree is $n$, also for negative $n$ and for $n = 0$.

:::pause
What is the degree of $f(z) = z^3 \, \overline z$ on the circle, and that of $g(z) = \frac{2z + 1}{|2z + 1|}$?
+++
On the circle $\overline z = z^{-1}$. So $f(z) = z^2$ has degree $2$. For $g$ replace $2z + 1$ by $2z + t$ and let $t$ go from $1$ down to $0$. It is never $0$, since $|2z| = 2$. So $g$ can be deformed into the identity, and its degree is $1$.
:::

## How to compute with it

| Change | what happens to the degree |
| --- | --- |
| deform $f$ through maps to the circle | nothing |
| multiply, $f(z) g(z)$ | $\deg f + \deg g$ |
| follow one by the other, $f(g(z))$ | $\deg f \cdot \deg g$ |
| take the complex conjugate | the opposite number |
| extend $f$ to a map from the disc to the circle | possible only if $\deg f = 0$ |

*The last line is the source of most applications.* The extension would be a deformation: shrink the circle to the centre of the disc, and look at the images.

:::pause
Two continuous maps $f$ and $g$ from the circle to itself have different degrees. Must there be a point $z$ with $f(z) = g(z)$? And one with $f(z) = -g(z)$?
+++
Yes, both. If $f(z) \ne -g(z)$ for all $z$, the segment between $f(z)$ and $g(z)$ does not contain $0$. Move along it, and push the points out to the circle. This deforms $f$ into $g$, so the degrees agree. For the first question replace $g$ by $-g$, which has the same degree as $g$, because one can turn it by half a round.
:::

::drills compute-a-degree

## Why it is a whole number, and why it does not depend on the angle chosen

At the end the loop is back. So $e(\tilde\alpha(1)) = e(\tilde\alpha(0))$, and two numbers with the same value of $e$ differ by a whole number. If $\hat\alpha$ is another continuous angle for the same loop, $\hat\alpha - \tilde\alpha$ is continuous and has only whole values. On an interval such a function is constant. So the constant drops out.

*Why it does not change:* during a deformation the number depends continuously on the time, and it is whole. For this one follows the angle on a whole square at once.

## Techniques

::techniques

::drills what-the-number-proves

## Its neighbours

::neighbours

## Problems

:::write followed-maps proof | One map after the other
Let $f$ and $g$ be continuous maps of the circle to itself. Show that $\deg (f \circ g) = \deg f \cdot \deg g$. Conclude that a homeomorphism of the circle has the degree $1$ or $-1$.
+++ hint
Let $F$ be a continuous angle for $s \mapsto f(e(s))$. How does it continue beyond $[0, 1]$?
+++
Let $m = \deg f$ and $n = \deg g$. There is a continuous real function $F$ on the whole line with $e(F(s)) = f(e(s))$. On $[0, 1]$ it is a continuous angle, and it continues by $F(s + 1) = F(s) + m$, for $F(1) = F(0) + m$. Let $G$ be a continuous angle for $s \mapsto g(e(s))$ on $[0, 1]$, so that $G(1) = G(0) + n$. Then $e(F(G(s))) = f(e(G(s))) = f(g(e(s)))$. So $F \circ G$ is a continuous angle for $f \circ g$. Its growth is $F(G(0) + n) - F(G(0)) = mn$.

If $f$ is a homeomorphism with the inverse $g$, then $\deg f \cdot \deg g = \deg (z \mapsto z) = 1$. Two whole numbers with the product $1$ are both $1$ or both $-1$.
:::

:::write many-solutions proof | How many solutions at least?
Let $f$ be a continuous map of the circle to itself with $\deg f = n$. Show that $f(z) = z$ has at least $|n - 1|$ solutions. Find for $n = 0$, $n = 1$ and $n = 3$ maps with exactly this number.
+++ hint
Divide $f(z)$ by $z$.
+++
The map $h(z) = \frac{f(z)}z$ has degree $n - 1$, and $f(z) = z$ means $h(z) = 1$. Let $H$ be a continuous angle for $s \mapsto h(e(s))$ on $[0, 1]$, so that $H(1) = H(0) + n - 1$. If $n > 1$, by the intermediate value theorem $H$ takes each value $y$ with $H(0) \le y < H(1)$ at some $s < 1$. Among these are exactly $n - 1$ whole numbers, for this is a half open interval of length $n - 1$. At each such $s$ we have $h(e(s)) = 1$, and different values belong to different $s$ in $[0, 1)$, so to different points. If $n < 1$, argue in the same way with $-H$. For $n = 1$ nothing is claimed.

For $n = 0$ a constant map has one solution. For $n = 1$ the rotation by a quarter turn has none. For $n = 3$ the equation $z^3 = z$ has the two solutions $1$ and $-1$ on the circle.
:::
