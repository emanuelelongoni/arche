---
id: top.fixed.eigenvalues
status: draft
reading:
  - id: dev.top.fixed.eigenvalues.beyond-a-million
    says: How one finds the ruler that fits a matrix, and why the orbit may first grow a hundredfold.
  - id: dev.top.fixed.equilibrium.standing-pendulum
    says: How the theorem for steps becomes one for differential equations.
  - id: dev.top.hyperbolic-dynamics.stable.who-comes-in
    says: Which points still come in when one eigenvalue lies outside the unit circle.
says: |-
  Let $F : \mathbb R^n \to \mathbb R^n$ have the fixed point $p$ and be differentiable at $p$. Let $A$ be the matrix of the derivative there. Its eigenvalues are taken in the complex numbers.

  (a) **If all eigenvalues are smaller than $1$ in absolute value, everything near comes in.** If they are all smaller than $s < 1$, then $|F^k(x) - p| \le C\,s^k|x - p|$ for all $k$ and all $x$ near $p$, with a constant $C$.

  (b) **If one eigenvalue is larger than $1$ in absolute value, $p$ does not hold what is near.** There is a distance that some orbits reach, however near to $p$ they start.

  (c) If all are larger than $1$ in absolute value, every other near point has to leave.
needs: 'The derivative of a map of space as a matrix, and complex eigenvalues. $F^k$ means $k$ steps.'
techniques:
  - name: Change the ruler, not the map
    says: 'If the usual length does not show what you want, choose another norm. In a space of finite dimension all norms agree about what is near and what tends to $0$.'
  - name: Split by the eigenvalues
    says: 'Take the directions that grow for themselves and the others for themselves. On each part there is a norm that fits.'
  - name: Find a cone
    says: 'To show that something goes away, look for a set of directions that the step does not leave and in which it enlarges.'
neighbours:
  same:
    items:
      - atom: lin.positive.powers-vanish
        name: When the powers of a matrix tend to zero
        says: 'Exactly if all eigenvalues are smaller than $1$ in absolute value. This is the theorem for $F(x) = Ax$, and it is used in the proof.'
  weaker:
    items:
      - atom: top.fixed.multiplier
        name: The multiplier on the line
        says: 'For $n = 1$ the matrix is one number, its own eigenvalue, and no ruler has to be chosen.'
  elsewhere:
    items:
      - atom: top.fixed.equilibrium
        name: A law without steps
        how: carried over by looking once a second
        says: 'For $x'' = f(x)$ one compares the *real parts* of the eigenvalues with $0$. The map after one second has the eigenvalues $e^\mu$.'
      - atom: top.hyperbolic-dynamics.hartman
        name: The linear part under other names
        how: more is assumed, and more follows
        says: 'If the map is continuously differentiable near $p$ and no eigenvalue has the absolute value $0$ or $1$, it is near $p$ its own linear part, up to a continuous change of names.'
  confused:
    items:
      - name: Small eigenvalues shrink every vector
        says: 'The matrix with $\frac12$ twice on the diagonal and $100$ beside it sends $(0, 1)$ to $(100, \frac12)$. Only in the long run everything shrinks.'
      - atom: top.fixed.false-cycle-eigenvalues
        name: Small eigenvalues at each point of a cycle
        says: 'They promise nothing for the cycle. One has to multiply the matrices first.'
  next:
    items:
      - atom: top.fixed.watching
        name: Watch a height
        says: 'If the largest absolute value is exactly $1$, the matrix need not decide. A quantity that never rises can.'
---

## A population with a memory

:::note
![cone]
*Nobody turns back.* In the double cone the part that grows is the larger one. A step keeps the point in the cone and carries it outwards.
:::

A field feeds animals. How many there are next year depends on how many there are now, and on how much was eaten *last* year:
$$u_{k+1} = a\,u_k\,(1 - u_{k-1}) .$$
One number is not enough to go on. The state is a pair, $(x, y) = (u_{k-1}, u_k)$, and the step is $(x, y) \mapsto \bigl(y,\ a\,y\,(1 - x)\bigr)$. For $a = 1.9$ the size $1 - \frac1{1.9} \approx 0.474$ keeps itself. Will the animals find it?

The matrix there is $\begin{pmatrix} 0 & 1 \\ -0.9 & 1 \end{pmatrix}$, with the trace $1$ and the determinant $0.9$. The eigenvalues are not real. They are conjugate, their product is $0.9$, so both have the absolute value $\sqrt{0.9} \approx 0.949$. *So the size comes in, and since the eigenvalues are not real, it does so in waves*: too many animals, too little food, too few animals. On the average over many years the deviation loses about five percent a year. In a single year it may grow.

With $a = 2.1$ the determinant is $1.1$. Now the waves grow. No single year looks alarming. The product of two conjugate numbers has passed $1$, and that is all.

| Trace and determinant of a $2 \times 2$ matrix | Largest absolute value of an eigenvalue |
| --- | --- |
| not real: $T^2 < 4\Delta$ | $\sqrt\Delta$ |
| real: $T^2 \ge 4\Delta$ | $\dfrac{|T| + \sqrt{T^2 - 4\Delta}}2$ |
| both smaller than $1$ exactly if | $|T| < 1 + \Delta$ and $\Delta < 1$ |

::drills triangle

## The move it allows

**Replace a map by its matrix, and the question of stability by the size of some complex numbers.** In the plane one needs only the trace and the determinant. The price is the word *near*, and the case in which the largest absolute value is exactly $1$.

## The proof, line by line

This is the argument for part (a), with $p = 0$. Take a condition away, and say which line falls first.

::bench top.fixed.eigenvalues

## What it does not say

- *Nothing about the first steps.* The constant $C$ can be large. A disturbance may grow a thousandfold before it dies out, and by then it may have left the neighbourhood in which the theorem holds. So a large $C$ makes the region of safe starts small.
- *Nothing about most points in case (b).* One eigenvalue outside is enough for *some* orbits to go away. Others may come in.
- *Nothing if the largest absolute value is $1$.*

::drills limits

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write jury proof | The triangle
Let $T$ and $\Delta$ be the trace and the determinant of a real $2 \times 2$ matrix. Show that both eigenvalues are smaller than $1$ in absolute value exactly if $|T| < 1 + \Delta$ and $\Delta < 1$. Draw this region in the plane of $T$ and $\Delta$.
+++ hint
Let $q(t) = t^2 - Tt + \Delta$. What are $q(1)$ and $q(-1)$?
+++
The conditions say $q(1) = 1 - T + \Delta > 0$, $q(-1) = 1 + T + \Delta > 0$ and $\Delta < 1$.

If the eigenvalues are not real, they are conjugate with the product $\Delta$, so their absolute value is $\sqrt\Delta$. Here $q$ has no real zero and is positive everywhere. So the first two conditions hold by themselves, and the third says what we want.

If they are real, $\mu$ and $\nu$, then $q(1) = (1 - \mu)(1 - \nu)$ and $q(-1) = (1 + \mu)(1 + \nu)$. If both have an absolute value less than $1$, all three conditions hold. Conversely let them hold. By $q(1) > 0$ either both are less than $1$ or both are greater than $1$, and the second is excluded by $\mu\nu < 1$. By $q(-1) > 0$ either both are greater than $-1$ or both are less than $-1$, and the second is excluded in the same way.

The region is the triangle with the corners $(-2, 1)$, $(2, 1)$ and $(0, -1)$, without its border.
:::

:::write perturb proof | Safe under small changes
All eigenvalues of $A$ are smaller than $1$ in absolute value. Show that there is $\varepsilon > 0$ such that the same is true for each matrix $B$ with $|Bx - Ax| \le \varepsilon|x|$ for all $x$. Do not use that eigenvalues depend continuously on the matrix.
+++ hint
In the ruler that fits $A$ there is room between $s$ and $1$.
+++
Let $s < 1$ be larger than all absolute values of eigenvalues of $A$, and let $|\cdot|'$ be a norm with $|Ax|' \le s|x|'$ and $|x| \le |x|' \le C|x|$. Then
$$\begin{aligned} |Bx|' &\le |Ax|' + |Bx - Ax|' \\ &\le s|x|' + C\varepsilon|x| \le (s + C\varepsilon)\,|x|' . \end{aligned}$$
Choose $\varepsilon$ with $s + C\varepsilon < 1$. Then $|B^kx|' \le (s + C\varepsilon)^k|x|' \to 0$ for all $x$. So the powers of $B$ tend to $0$, and hence all eigenvalues of $B$ are smaller than $1$ in absolute value.
:::

::problem x.top.fixed.last-years-food
