---
id: ana.ends.green
status: draft
reading:
  - id: dev.ana.ends.green.here-and-there
    says: A rope in a stairwell, one push, and why it does not matter which of two places is pushed.
says: |-
  Let $p > 0$ have a continuous derivative on $[a, b]$, let $q$ be continuous, and let $Lu = -(pu')' + qu$. Let there be a condition $\alpha u + \beta u' = 0$ at each end, with real numbers that are not both $0$. Suppose that $u = 0$ is the only function that satisfies both conditions and $Lu = 0$.

  Let $u_1 \ne 0$ with $Lu_1 = 0$ satisfy the condition at $a$, and $u_2 \ne 0$ with $Lu_2 = 0$ the condition at $b$. Then $c = p\,(u_1'u_2 - u_1u_2')$ is a constant other than $0$. **Green’s function** is
  $$G(x, s) = \begin{cases}\frac1c\,u_1(x)\,u_2(s) & x \le s\\[2pt] \frac1c\,u_1(s)\,u_2(x) & s \le x .\end{cases}$$

  (a) For each continuous $f$ there is exactly one $u$ with $Lu = f$ that satisfies both conditions, namely $u(x) = \int_a^bG(x, s)f(s)\,ds$.

  (b) $G(x, s) = G(s, x)$.
needs: '[A problem with two ends](/atom/ana.ends.problem), and that [value and slope at one point](/atom/ana.ends.one-end) fix a solution.'
techniques:
  - name: Fit from both sides
    says: 'Find a solution without a load for each end. The shape for one push at $s$ is made of these two. They meet at $s$, and $pu''$ falls there by $1$.'
  - name: Turn an equation into an integral
    says: 'You want to estimate a solution, or to change the equation a little. Replace $Lu = f$ by $u = \int G f$. Then bounds for $G$ are bounds for $u$.'
  - name: Exchange cause and effect
    says: 'You need the effect of many pushes at one place. Push once at this place, and look at the effects at the others.'
neighbours:
  stronger:
    items:
      - atom: ana.ends.alternative
        name: When a shape stands by itself
        says: 'Then $c = 0$. A load $f$ has an answer only if $\int_a^bfy = 0$ for this shape $y$, and the answer is not unique.'
  weaker:
    items:
      - atom: ana.ode.boundary
        name: The even string
        says: 'For $-u'''' = f$ with held ends $G(x, s) = x(1 - s)$ for $x \le s$.'
  elsewhere:
    items:
      - atom: x.ana.ends.walk
        name: A walker who stops at two places
        how: the same numbers
        says: 'The mean number of visits to $s$ from $x$ is Green’s function of an even string, up to a factor.'
      - atom: ana.ends.trace
        name: The sum over all tones
        how: what the diagonal knows
        says: '$\int G(x, x)\,w\,dx$ is the sum of the reciprocals of all eigenvalues.'
      - atom: ana.hilbert.integral-operators
        name: Integral operators
        how: why there is a basis
        says: 'A symmetric kernel gives a compact operator that is its own adjoint.'
  confused:
    items:
      - atom: ana.ends.false-always
        name: Two conditions for two constants
        says: 'This does not always give a solution. The determinant may be $0$.'
      - name: A push moves the place forwards
        says: 'True for held ends and $q \ge 0$. A rope that turns fast may answer in the opposite direction.'
---

## A table of pushes

:::note
![triangle]
*One push at $s$.* The slope falls by $1$ at the kink.
:::

Push a rope at one place $s$. On the left of $s$ it only knows the left end, and on the right of $s$ only the right end. The two halves meet, and there the push is held by the bend.

So for each rope one needs two shapes and one constant.

| The problem on $[0, 1]$ | $u_1$ | $u_2$ | $c$ |
| --- | --- | --- | --- |
| even string, both ends held | $x$ | $1 - x$ | $1$ |
| even string, right end free | $x$ | $1$ | $1$ |
| pull $\frac17 + x$, both ends held | $\ln(1 + 7x)$ | $\ln8 - \ln(1 + 7x)$ | $\ln8$ |
| $-u'' + k^2u$, a string held by springs | $\sinh kx$ | $\sinh k(1 - x)$ | $k\sinh k$ |
| $-u'' - k^2u$, a rope that turns | $\sin kx$ | $\sin k(1 - x)$ | $k\sin k$ |

In the last row $c = 0$ if $k$ is a multiple of $\pi$. Then the rope can stand out by itself, and the theorem says nothing.

::drills table

## Why it is true, line by line

::bench ana.ends.green

## Adding a spring

Here is a use that needs no calculation of a new Green’s function. Tie a spring to the rope at one place $s$. It pulls back with the force $k\,u(s)$, $k > 0$.

:::pause
Without the spring the load $f$ gives the shape $u_0$. What is the shape $u$ with the spring? (The spring is one more push at $s$. Assume $G(s, s) \ge 0$.)
+++
The spring pushes at $s$ with $-k\,u(s)$. So $u(x) = u_0(x) - k\,u(s)\,G(x, s)$. Put $x = s$: $u(s) = u_0(s) - k\,u(s)\,G(s, s)$, so
$$\begin{aligned}u(s) &= \frac{u_0(s)}{1 + k\,G(s, s)} ,\\[2pt] u(x) &= u_0(x) - \frac{k\,u_0(s)}{1 + k\,G(s, s)}\,G(x, s) .\end{aligned}$$
A very stiff spring, $k \to \infty$, holds the rope at $s$.
:::

::drills spring

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write long proof | A long string held by springs
Consider $-u'' + u = f$ on $[0, \ell]$ with held ends. Find Green’s function $G_\ell$, and its limit for $\ell \to \infty$ with fixed $x$ and $s$. How does the effect of a push depend on the distance, far away from the end $0$?
+++ hint
$\frac{\sinh(\ell - s)}{\sinh\ell}$ has a limit.
+++
With $u_1 = \sinh x$ and $u_2 = \sinh(\ell - x)$ the constant is $c = u_1'(0)\,u_2(0) = \sinh\ell \ne 0$. So $G_\ell(x, s) = \frac{\sinh x\,\sinh(\ell - s)}{\sinh\ell}$ for $x \le s$. As
$$\frac{\sinh(\ell - s)}{\sinh\ell} = \frac{e^{-s} - e^{s - 2\ell}}{1 - e^{-2\ell}} \to e^{-s} ,$$
the limit is $\sinh x \cdot e^{-s} = \frac12\left(e^{-(s - x)} - e^{-(s + x)}\right)$ for $x \le s$. By symmetry it is for all $x$ and $s$
$$\tfrac12\left(e^{-|x - s|} - e^{-(x + s)}\right) .$$
Far away from the end the second term is small. The effect of a push falls by the factor $e$ on each piece of the length $1$. The second term is a push in the opposite direction at the mirror place $-s$, which holds the end at $0$.
:::

:::write read-pull proof | Read the pull from the outside
A rope on $[0, 1]$ with held ends has an unknown pull $p > 0$, and $q = 0$. For each place $s$ one pushes at $s$ with the strength $1$ and measures how far the place $s$ itself gives way, $D(s) = G(s, s)$. One also knows the number $K = \int_0^1\frac{dx}{p(x)}$. Show that $D(s) \le \frac K4$, with equality at exactly one place $s_0$. Then show that $D$ and $K$ determine $p$.
+++ hint
Let $P(x) = \int_0^x\frac1p$. Express $D$ by $P$ and $K$.
+++
Without a load $pu'$ is constant. So $u_1 = P$ and $u_2 = K - P$, and $c = pP'(K - P) + P\,pP' = K$. So
$$D(s) = \frac{P(s)\,(K - P(s))}K = \frac K4 - \frac1K\left(P(s) - \frac K2\right)^2 \le \frac K4 .$$
$P$ increases strictly from $0$ to $K$. So there is exactly one $s_0$ with $P(s_0) = \frac K2$, and there and only there $D = \frac K4$.

If $D$ and $K$ are known, one knows $s_0$. For $s < s_0$ we have $P(s) < \frac K2$, and for $s > s_0$ we have $P(s) > \frac K2$. So
$$P(s) = \frac K2 \mp \sqrt{K\left(\frac K4 - D(s)\right)} ,$$
with minus before $s_0$ and plus after it. So $P$ is known, and $p = \frac1{P'}$.
:::
