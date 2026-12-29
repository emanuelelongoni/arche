---
id: ana.contract.lagrange
status: draft
reading:
  - id: dev.ana.contract.lagrange.path-touches-the-line
    says: How one finds the condition on a map, what the multiplier costs, and what becomes of it for fences.
says: |-
  Let $f$ and $g$ be real functions with continuous derivatives on an open set of $\mathbb R^n$. Let $a$ be a point with $g(a) = 0$ and $Dg(a) \ne 0$. Suppose that $f(a)$ is the largest, or the least, value of $f$ among all points with $g = 0$.

  Then the derivative of $f$ at $a$ is a **multiple** of that of $g$: there is a number $\lambda$ with
  $$Df(a) = \lambda\,Dg(a) .$$
needs: 'The [derivative](/atom/ana.contract.total-derivative) of a function of several variables. For a real function its matrix is the row of the partial derivatives.'
techniques:
  - name: Write down the suspects
    says: 'Solve $Df = \lambda\,Dg$ together with $g = 0$. Add all points with $g = 0$ and $Dg = 0$. If a best point exists, it is on this list, and it is found by comparing the values.'
  - name: Turn an estimate into a best point
    says: 'You want to show that $f \le c$ whenever $g = 0$. If the condition describes a closed bounded set, look for the point where $f$ is largest. The multiplier often says that all coordinates there are alike, and then $f$ is easy to calculate.'
  - name: Show existence with a multiplier
    says: 'You look for a vector $x$ with $Ax = \lambda x$, or for another equation that contains an unknown factor. Find a function and a condition whose multiplier equation it is. A best point then gives a solution.'
neighbours:
  stronger:
    items:
      - atom: ana.contract.lagrange-several
        name: Several conditions
        says: 'If the derivatives of the conditions are linearly independent at the best point, then $Df(a)$ is a sum of multiples of them, one multiplier for each condition.'
      - atom: ana.variations.euler-lagrange
        name: Best curves
        says: 'The unknown is a whole function. The condition for the best one is then a differential equation.'
  weaker:
    items:
      - name: No condition at all
        says: 'At a largest or least value on an open set the derivative is $0$. This is what one gets for $\lambda = 0$.'
      - atom: ana.contract.eg-lagrange
        name: A circle and a cusp
        says: 'The largest value of $x + 2y$ on a circle, and a curve on which the method misses the best point.'
  elsewhere:
    items:
      - atom: ana.optimisation.kkt
        name: Conditions with inequalities
        how: 'the same, with a sign'
        says: 'For $g_i \le 0$ the multipliers have a fixed sign, and they are $0$ where the condition is not used up. For convex functions the conditions are also enough.'
      - atom: lin.spectral.real-spectral
        name: Eigenvectors of a symmetric matrix
        how: a case of this
        says: 'The largest value of $\langle Ax, x\rangle$ on the unit sphere is taken at an eigenvector, and the multiplier is the eigenvalue.'
      - atom: ana.contract.inverse-function
        name: The inverse function theorem
        how: what the proof rests on
        says: 'It says when the values of $n$ functions can be prescribed near a point.'
  confused:
    items:
      - name: Every solution is a best point
        says: 'It is only a suspect. It can be the worst point, or neither the one nor the other.'
      - name: A best point exists since the equations have a solution
        says: 'On $xy = 1$ the sum $x + y$ has two suspects, and no largest or least value.'
---

## Two maps on one sheet

:::note
![touch]
*The path and the lines.* The path crosses the lower contour lines. The highest one that it meets it only touches.
:::

A path leads across a mountain. Where on it are you highest? As long as the path crosses contour lines, it goes up or down. At the highest point it only touches a line.

The path itself can be seen as a contour line, of another function $g$. Then two contour lines touch. In a small step along the path neither $f$ nor $g$ changes, up to very little. So the derivatives $Df(a)$ and $Dg(a)$ are $0$ for the same steps, and one is a multiple of the other.

For instance, let the sum of $x$ and $y$ be $10$, and let their product be as large as possible. The derivatives of $xy$ and of $x + y - 10$ are $(y, x)$ and $(1, 1)$. So $y = \lambda = x$, and both are $5$.

| Look for | under the condition | the equation says |
| --- | --- | --- |
| the largest $xy$ | $x + y = 10$ | $x = y$ |
| the point nearest to $p$ | $g = 0$ | the way from $p$ to it is at a right angle to the surface |
| the largest $\langle Ax, x\rangle$, for a symmetric matrix $A$ | $\lvert x\rvert^2 = 1$ | $Ax = \lambda x$ |
| the fastest way from sand into water | the two parts along the shore have a given sum | the law of refraction |
| the most even distribution: the largest $-\sum p_i \ln p_i$ with $p_i > 0$ | $\sum p_i = 1$ | all $p_i$ are equal |

::drills set-up

## Why it is true, line by line

If the value and the condition could be changed independently, one would keep the condition and make the value better. This is the proof on the bench, for a largest value.

::bench ana.contract.lagrange

## What it does not say

:::pause
On the circle $x^2 + y^2 = 2$ look for the largest value of $x^3 + y^3$. Which suspects are there? Are all of them best or worst points?
+++
The derivatives are $(3x^2, 3y^2)$ and $(2x, 2y)$. So $3x^2 = 2\lambda x$ and $3y^2 = 2\lambda y$. Either $x = 0$, or $y = 0$, or $x = y$. The suspects are $(0, \pm\sqrt2)$, $(\pm\sqrt2, 0)$ and $\pm(1, 1)$, with the values $\pm2\sqrt2$, $\pm2\sqrt2$ and $\pm2$. The largest value is $2\sqrt2$, and the least is $-2\sqrt2$. The points $\pm(1, 1)$ are neither.
:::

So the equation is a sieve. It often lets only few points through, and the best one among them, if there is one and if the derivative of the condition is not $0$ there. That a best point exists must be shown in another way, for instance since a continuous function on [a closed bounded set](/atom/ana.contract.compact), if this is not empty, has a largest value.

::drills after

## The multiplier

The number $\lambda$ is more than an aid. Suppose that the condition is changed from $g = 0$ to $g = c$, and that the best point depends differentiably on $c$. Then the best value changes at the speed $\lambda$. In the example with $x + y = 10$ we had $\lambda = 5$. If the sum is $c$, the largest product is $\frac{c^2}4$, and its slope at $10$ is $5$.

So $\lambda$ says how much one more unit is worth. It is a price that nobody has fixed.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write holder proof | An inequality from a best point
Let $a = (a_1, \dots, a_n)$ be a vector with at least one entry that is not $0$. Find the largest value of $a_1x_1 + \cdots + a_nx_n$ under the condition $x_1^4 + \cdots + x_n^4 = 1$. Which inequality for arbitrary vectors does it give?
+++ hint
From the equations one gets each $x_i$ as a multiple of the cube root of $a_i$.
+++
The condition describes a closed and bounded set, which is not empty. So there is a largest value $m$, and $m > 0$, since not all $a_i$ are $0$ and one may choose the sign. The derivative of the condition is $4(x_1^3, \dots, x_n^3)$, which is never $0$ on the set. So at a best point $a_i = 4\lambda x_i^3$ for all $i$. Multiply by $x_i$ and add: $m = 4\lambda$. So $x_i = \sqrt[3]{\tfrac{a_i}m}$. The condition gives $\sum |a_i|^{4/3} = m^{4/3}$, so
$$m = \Bigl(\sum |a_i|^{4/3}\Bigr)^{3/4} .$$

For any $y \ne 0$ let $s = \bigl(\sum y_i^4\bigr)^{1/4}$ and apply this to $\frac ys$. This gives
$$\sum a_iy_i \le \Bigl(\sum |a_i|^{4/3}\Bigr)^{3/4}\Bigl(\sum y_i^4\Bigr)^{1/4} .$$
It is a case of Hölder’s inequality.
:::

:::write two-surfaces proof | Nearest points of two curves
Let $g$ and $h$ be functions of two variables with continuous derivatives. Let $a$ with $g(a) = 0$ and $b$ with $h(b) = 0$ be points whose distance is the least among all such pairs, and let $a \ne b$, $Dg(a) \ne 0$ and $Dh(b) \ne 0$. Show that the segment from $a$ to $b$ is at a right angle to both curves.
+++ hint
Keep $b$ fixed.
+++
Keep $b$ fixed. Among all points with $g = 0$ the point $a$ has the least distance from $b$, so it is a least point of $f(x) = |x - b|^2$ under this condition. Hence $2\langle a - b, v\rangle = \lambda\,Dg(a)v$ for every step $v$. If $v$ points along the curve $g = 0$, that is, $Dg(a)v = 0$, then $a - b$ is at a right angle to $v$. In the same way with $a$ fixed.
:::
