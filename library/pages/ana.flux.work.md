---
id: ana.flux.work
status: draft
reading:
  - id: dev.ana.flux.work.wind-owes-nothing
    says: Slope and wind on a way round a lake, how one builds a hill by walking, and what a hole changes.
says: |-
  A *way* is continuous and consists of finitely many pieces with a continuous derivative. Let $U \subseteq \mathbb R^n$ be open and not empty, and let any two points of $U$ be joined by a way in $U$. The **work** of a continuous field $F : U \to \mathbb R^n$ along a way $\gamma : [a, b] \to U$ is
  $$\int_\gamma F = \int_a^b\langle F(\gamma(t)), \gamma'(t)\rangle\,dt .$$
  The following are equivalent.

  (1) $F$ is a **gradient**: $F = \operatorname{grad}f$ for a function $f$ on $U$ with continuous partial derivatives.

  (2) The work is $0$ on every closed way in $U$.

  (3) The work depends only on the first and the last point of the way.

  If they hold, the work from $p$ to $q$ is $f(q) - f(p)$, and $f$ is determined up to a constant.
needs: 'The [derivative](/atom/ana.contract.total-derivative) of a function of several variables and the chain rule. $\langle v, w\rangle$ is the sum of the products of the coordinates.'
techniques:
  - name: Test, then integrate
    says: 'Is a given smooth field a gradient? First check $\frac{\partial F_i}{\partial x_j} = \frac{\partial F_j}{\partial x_i}$. If it fails, stop. If it holds, integrate the first component for the first variable, and find what is missing from the next ones.'
  - name: Show that there is no potential
    says: 'Look for one closed way on which the work is not $0$. Go round a point at which the field is not defined.'
  - name: Define a function by an integral
    says: 'You need a function with given derivatives. Fix a point, and let the value at $x$ be the integral along any way to $x$. The work is to show that the way does not matter.'
neighbours:
  stronger:
    items:
      - atom: ana.forms.poincare
        name: Forms on a region without holes
        says: 'On a region that contains the segments from one centre to all of its points, the test with the derivatives is enough. The same holds for forms of each degree.'
  weaker:
    items:
      - atom: ana.integral.fundamental-one
        name: One variable
        says: 'On a line each continuous function is a derivative. There is only one way, up to going back and forth.'
  elsewhere:
    items:
      - atom: phys.force.energy
        name: Energy
        how: what it means for a force
        says: 'On a line, with the force $-V''$: the sum of the energy of the motion and $V$ does not change.'
      - atom: ana.flux.region
        name: Green’s theorem
        how: how much is missing
        says: 'The field is smooth on the whole plane. Then the work on a closed way without crossings, counterclockwise, is the sum of the curl inside.'
      - atom: ana.forms.winding
        name: One number for a hole
        how: what else there is
        says: 'In the plane without a point each field that passes the test is a gradient plus a multiple of one whirl.'
  confused:
    items:
      - atom: ana.forms.false-exact
        name: The test is enough everywhere
        says: 'It is enough near each point. Round a hole the small hills need not fit together.'
      - name: Two ways with the same work
        says: 'They show nothing. All ways between all points must be compared.'
---

## Money that comes back

:::note
![back]
*Two ways and one closed way.* There on the one way and back on the other.
:::

You change euros into dollars, dollars into yen, and yen into euros again. If the rates fit together, you come back with what you had, apart from the fees. Then one can give each currency a value, and a rate is only the quotient of two values. If you come back with more, there are no such values, and somebody will soon change the rates.

It is the same with a field of forces. If you come back from every round with as much energy as you took along, then each place has a value, its height. The work is a difference of two heights. If one single round brings a gain, there is no height, and one could run a machine on it for ever.

| Setting | the arrows | closed way | the value of a place |
| --- | --- | --- | --- |
| a mountain | the slope | up as much as down | the height |
| a force | the force | no energy is gained | minus the potential energy |
| exchange rates, in logarithms | the rate from one to the other | no gain | the logarithm of the value |
| a clock that is carried round the earth | the change of the local time | *not* $0$: one day is missing | none, and so there is a date line |

::drills recognise

## Why it is true, line by line

That (1) gives (3) and (2) is the chain rule: the integrand is the derivative of $f(\gamma(t))$. The bench shows the other direction, how the balance on closed ways gives the function $f$.

::bench ana.flux.work

## The first use

A force $F$ in space has a potential $V$ with $F = -\operatorname{grad}V$. A body with the mass $m$ moves along $x(t)$ with $m\,x''(t) = F(x(t))$. Then

$$\frac d{dt}\left(\frac m2|x'|^2 + V(x)\right) = \langle m\,x'', x'\rangle + \langle\operatorname{grad}V, x'\rangle = 0 .$$

So the energy does not change. For a force without a potential the body can come back to the same place with more speed than before.

:::pause
The field $F(x, y) = (x + y,\ x - y^2)$ acts on a body in the plane. Which work does it do from $(0, 0)$ to $(3, 3)$?
+++
The test gives $1 = 1$. Integrate: $f = \frac{x^2}2 + xy + g(y)$ with $g'(y) = -y^2$. So $f = \frac{x^2}2 + xy - \frac{y^3}3$, and $f(3, 3) - f(0, 0) = \frac92 + 9 - 9 = \frac92$. The way does not matter, since the field is a gradient on the whole plane.
:::

::drills potential

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write factor proof | A factor that helps
The field $F(x, y) = (2y,\ x)$ on the quarter plane $x, y > 0$ is not a gradient. Find a function $k > 0$ such that $kF$ is one. Then show that along each way with $\langle F(\gamma), \gamma'\rangle = 0$ the number $x^2y$ does not change.
+++ hint
Try $k(x)$ that depends only on $x$.
+++
For $F$ the test gives $1 \ne 2$. For $k(x)F$ it says $(x\,k(x))' = 2k(x)$, so $x\,k' = k$, and $k(x) = x$ is a solution. The field $xF = (2xy, x^2)$ is the gradient of $x^2y$.

Along a way with $\langle F, \gamma'\rangle = 0$ also $\langle xF, \gamma'\rangle = 0$. This is the derivative of $x^2y$ along the way, so $x^2y$ is constant.
:::

:::write bounded proof | Heights do not grow too fast
Let $F$ be a continuous field on the whole of $\mathbb R^n$ with $|F(x)| \le K$ for all $x$. Suppose that the work of $F$ is $0$ on every closed way. Show that $F$ has a potential $f$ with $|f(x) - f(y)| \le K|x - y|$ for all $x$ and $y$. Is this also true on a ring in the plane?
+++ hint
Which way from $x$ to $y$ is the shortest?
+++
By the theorem $F = \operatorname{grad}f$. On the segment from $y$ to $x$, $\gamma(t) = y + t(x - y)$, we get $|f(x) - f(y)| = \left|\int_0^1\langle F(\gamma(t)), x - y\rangle\,dt\right| \le K|x - y|$.

On a ring it is false, because the segment may leave the region. Take the ring $1 < |x| < 1 + \varepsilon$. Let $f$ depend only on the angle $\theta$ between $-\pi$ and $\pi$: let it be $|\theta|$, rounded off a little at $0$ and at $\pm\pi$, such that it is smooth and its slope for $\theta$ is at most $1$. The gradient has at most the length $\frac1{|x|} < 1$, so $K = 1$. At two opposite points, $\theta = 0$ and $\theta = \pi$, the values differ by nearly $\pi$. But the distance of the points can be as close to $2$ as one likes.
:::
