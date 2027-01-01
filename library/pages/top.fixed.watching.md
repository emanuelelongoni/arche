---
id: top.fixed.watching
status: draft
reading:
  - id: dev.top.fixed.watching.water-in-a-bowl
    says: How the picture of a bowl leads to the proof, and how a look once a second helps the pendulum.
  - id: dev.top.orbits.watched-quantity.kept-and-falling
    says: What a falling quantity says about the end of an orbit, also far from a resting point.
says: |-
  (Lyapunov, for steps) Let $T$ be a continuous map of a space with a distance to itself, and $T(p) = p$. Let $K$ be a compact set that contains a ball around $p$. Let $V$ be a *height*: a continuous function on $K$ with $V(p) = 0$ and $V(x) > 0$ for all other points of $K$.

  (a) **If no step inside $K$ raises the height, $p$ holds what is near.** One needs $V(T(x)) \le V(x)$ whenever $x$ and $T(x)$ are in $K$.

  (b) **If each such step from a point other than $p$ lowers the height, everything near also tends to $p$.**
needs: 'A continuous function on a compact set that is not empty has a least value. In a compact space each sequence has a convergent subsequence.'
techniques:
  - name: One number for the whole orbit
    says: 'Look for a quantity that a step can only lower. Then you need not know where the point is, only how high.'
  - name: The least height on the rim
    says: 'To show that one stays inside, take the least height on the border. Whoever starts lower can never be there.'
  - name: Several steps at once
    says: 'If the height stands still for some steps, look at $T^m$ instead of $T$. It is enough that the height falls in every $m$ steps.'
neighbours:
  same:
    items:
      - atom: ana.plane-flows.lyapunov
        name: The height along a flow
        says: 'For $x'' = f(x)$ one calculates $\dot V = \langle\nabla V, f\rangle$ at each point. If it is negative except at $p$, everything near comes in.'
  stronger:
    items:
      - atom: top.orbits.watched-quantity
        name: Falling, seen from afar
        says: 'Without a resting point given: on the limit set of an orbit a quantity that never rises is constant.'
  elsewhere:
    items:
      - atom: top.fixed.fitting-norm
        name: The ruler that fits a matrix
        how: a case of this
        says: 'If all eigenvalues lie inside the unit circle, the length in this ruler is a height, and each step lowers it by a fixed factor.'
  confused:
    items:
      - name: A height that never rises brings the point to rest
        says: 'The quarter turn $(x, y) \mapsto (-y, x)$ keeps $x^2 + y^2$, and nothing except the origin comes to rest.'
      - name: My height rises somewhere, so the point is not stable
        says: 'It was only the wrong height. The theorem says nothing if $V$ fails.'
  next:
    items:
      - atom: top.fixed.common-time
        name: One time for all
        says: 'If a small ball is compact and $p$ holds and attracts, all near starts are home after one common time.'
---

## A height that one has to look for

:::note
![bowl]
*Under water.* The least height on the rim is $m$. Whoever starts lower never gets to the rim.
:::

Repeat the step
$$T(x, y) = \bigl(y,\ -x + x^3\bigr)$$
near $(0, 0)$. The matrix there is a quarter turn, with the eigenvalues $\pm i$. They say nothing. Is $x^2 + y^2$ a height that falls?
$$\bigl(y^2 + x^2(1 - x^2)^2\bigr) - \bigl(x^2 + y^2\bigr) = -x^4(2 - x^2) .$$
For $|x| \le 1$ it never rises. So the origin holds what is near. But for $x = 0$ it stands still, on a whole line. So (b) does not apply.

Now look at *two* steps. The point $(0, y)$ goes to $(y, 0)$, and the next step does lower the height, unless $y = 0$. So in two steps the height falls from each point except the origin. Hence $T^2$ satisfies (b), and the origin attracts under $T^2$. As $T$ is continuous, [it attracts under $T$ as well](/atom/x.top.fixed.every-second-step).

*The height was not the wrong one. We had only looked too soon.*

::drills heights

## The move it allows

**Prove something about all orbits near $p$ by looking at one step.** One has to check an inequality at each point, and no orbit is calculated. The price is that somebody must find the height. There is no general method. It pays to try distances, energies, and sums of squares with weights.

## The proof, line by line

This is the argument for part (a). Let $\varepsilon > 0$ be given, so small that all points closer than $\varepsilon$ to $p$ lie in $K$. Take a condition away, and say which line falls first.

::bench top.fixed.watching

:::pause
Where would the proof be simpler for a motion without steps?
+++
Lines 1 and 5 would not be needed. A continuous motion cannot get from the inside to the outside without meeting the rim. A step can jump, and so the rim has to be broad.
:::

## What it does not say

- *It gives no speed.* In (b) the orbit tends to $p$, perhaps very slowly, like $\frac1{\sqrt n}$.
- *It works in one direction.* A height proves stability. If you find none, nothing follows.
- *It needs all points of $K$.* That the height falls along the orbits that you have tried is no proof.

::drills use

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write minimum proof | Going downhill
Let $g$ be a function on the plane with continuous second derivatives and a strict minimum at $p$: $g(x) > g(p)$ for all other $x$ near $p$. Suppose that the gradient of $g$ is $0$ only at $p$, near $p$. Show that for small $t > 0$ the point $p$ is asymptotically stable for the step $T(x) = x - t\,\nabla g(x)$.
+++ hint
Take $V = g - g(p)$. By how much does $g$ change in one step? Use a bound $M$ for the second derivatives on a disc.
+++
Take a closed disc $K$ around $p$ on which $p$ is the only point with $\nabla g = 0$ and $V = g - g(p)$ is positive except at $p$. Let $M > 0$ be such that $g(x + v) \le g(x) + \langle\nabla g(x), v\rangle + \frac M2|v|^2$ whenever $x$ and $x + v$ are in $K$. This follows from Taylor's formula along the segment. With $v = -t\,\nabla g(x)$
$$V(T(x)) \le V(x) - t\bigl(1 - \tfrac{Mt}2\bigr)|\nabla g(x)|^2 .$$
For $0 < t < \frac2M$ this is less than $V(x)$ for each $x \ne p$ in $K$ with $T(x) \in K$. And $T(p) = p$. So (b) applies.
:::

:::write other-side proof | Every stable point has nearly a height
Let $p$ be a stable fixed point of a continuous map $T$ of $\mathbb R^n$, and let $V(x) = \sup_{k \ge 0}|T^k(x) - p|$, which may be infinite far away. Show that $V$ is never raised by a step, that $V(p) = 0$ and $V(x) > 0$ for $x \ne p$, and that $V$ is continuous at $p$.
+++ hint
Which points belong to the orbit of $T(x)$?
+++
The orbit of $T(x)$ is the orbit of $x$ without its first point. A supremum over fewer numbers is not larger, so $V(T(x)) \le V(x)$. The orbit of $p$ is $p$ alone, so $V(p) = 0$. For $k = 0$ we get $V(x) \ge |x - p| > 0$ for $x \ne p$.

Let $\varepsilon > 0$. By stability there is $\delta > 0$ such that $|x - p| < \delta$ implies $|T^k(x) - p| < \varepsilon$ for all $k$. So $V(x) \le \varepsilon$ there. This is continuity at $p$.

(Elsewhere $V$ need not be continuous. So this is not quite a height in the sense of the theorem.)
:::

::problem x.top.fixed.two-that-swap
