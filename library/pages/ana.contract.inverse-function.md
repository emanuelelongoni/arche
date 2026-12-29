---
id: ana.contract.inverse-function
status: draft
reading:
  - id: dev.ana.contract.inverse-function.arm-on-a-table
    says: How one finds the proof, by correcting the position of an arm, and what happens when the arm is stretched.
  - id: dev.ana.contract.implicit-function.where-the-line-crosses
    says: What it gives for equations with more unknowns than equations.
says: |-
  Let $U$ be an open set in $\mathbb R^n$, and let $f : U \to \mathbb R^n$ have a continuous derivative. Let the linear map $Df(a)$ be **invertible** at a point $a$ of $U$.

  Then $f$ has an inverse **near $a$**: there are open sets $W$ around $a$ and $V$ around $f(a)$ such that $f$ maps $W$ one to one onto $V$. The inverse $g : V \to W$ has a continuous derivative, and $Dg(f(x)) = Df(x)^{-1}$ for all $x$ in $W$.
needs: 'The [derivative](/atom/ana.contract.total-derivative) $Df(a)$ of a map of several variables: the linear map with $f(a + h) \approx f(a) + Df(a)h$. A linear map of $\mathbb R^n$ to itself is invertible if its determinant is not $0$.'
techniques:
  - name: Ask the linear map first
    says: 'You want to know whether equations have a solution near a known one, and whether there is only one. Take the derivative there, and ask the same question for the linear equations. If the answer is yes for these, it is yes for yours, near the point.'
  - name: Correct with one matrix
    says: 'To find the solution, repeat $x \mapsto x + A^{-1}(y - f(x))$ with $A = Df(a)$. One need not take the derivative again. Newton’s method does so, and gets there faster.'
  - name: Fill up with trivial equations
    says: 'If there are fewer equations than unknowns, add equations like $x_1 = x_1$ until their number is the same and the derivative is invertible. This works if the derivatives of your equations are linearly independent at the point. So one gets new coordinates in which your equations are the last ones.'
neighbours:
  same:
    items:
      - atom: ana.contract.implicit-function
        name: The implicit function theorem
        says: 'An equation $F(x, y) = 0$ makes $y$ a function of $x$ near a solution, if the derivative in $y$ is invertible. Each of the two theorems follows from the other in a few lines.'
  stronger:
    items:
      - atom: geo.manifolds.local-form
        name: Maps whose derivative is onto, or one to one
        says: 'For a smooth map from $\mathbb R^m$ to $\mathbb R^n$: if $Df(a)$ is onto, the map is $(x_1, \dots, x_m) \mapsto (x_1, \dots, x_n)$ in suitable coordinates near $a$. If $Df(a)$ is one to one, it is $x \mapsto (x, 0)$.'
  weaker:
    items:
      - atom: ana.deriv.inverse
        name: One variable
        says: 'If a function rises on an interval and has a slope different from $0$ at $a$, its inverse has the slope $\frac1{f''(a)}$ at $f(a)$. Here one can use the order of the numbers.'
      - atom: ana.contract.perturbation
        name: Matrices near an invertible one
        says: They are invertible too. This is the theorem for linear maps, and it is used in the proof.
  elsewhere:
    items:
      - atom: ana.contract.banach
        name: The fixed point of a contraction
        how: the engine of the proof
        says: 'The correction $x \mapsto x + A^{-1}(y - f(x))$ brings points near $a$ closer to each other. So it has one fixed point, and this is the solution.'
  confused:
    items:
      - atom: ana.contract.false-global-inverse
        name: One inverse for all
        says: 'False in the plane, even if the derivative is invertible at every point. The map $(e^x \cos y, e^x \sin y)$ takes each of its values infinitely often.'
      - name: No inverse without it
        says: 'The function $x^3$ has the slope $0$ at $0$, and it has an inverse. What fails is that the inverse has a slope there.'
  next:
    items:
      - atom: ana.contract.lagrange
        name: Best points under a condition
        says: 'If two derivatives were independent, one could prescribe the value and the condition at the same time, by this theorem. So at a best point they are not.'
      - atom: ana.contract.implicit-plane
        name: Smooth contour lines
        says: A contour line is a smooth curve near each point at which the ground is not level.
---

## Ask the linear map

:::note
![squares]
*A square of angles.* Above, a small square of positions becomes nearly a parallelogram, and one can go back. Below it is pressed almost flat.
:::

Two equations with two unknowns are given:

$$x + y^2 = 1.02, \qquad y + x^2 = 1.03 .$$

If both right sides were $1$, then $x = 1$, $y = 0$ would be a solution. Now they are a little different. Is there still a solution near $(1, 0)$, and only one?

For linear equations one would look at the determinant. The theorem says: do the same here. The derivative at $(1, 0)$ is $\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$, with the determinant $1$. So near $(1, 0)$ there is exactly one solution, for all right sides near $(1, 1)$. And we know nearly where it is: the right side changed by $(0.02, 0.03)$, and the inverse matrix turns this into $(0.02, -0.01)$. So the solution is about $(1.02, -0.01)$.

Near $(0, 1)$ there is another one, for the same reason. The theorem speaks only of a neighbourhood.

| The map | The derivative at the point | Is there an inverse nearby? |
| --- | --- | --- |
| $(x + y^2,\ y + x^2)$ at $(1, 0)$ | determinant $1$ | yes |
| the same at $\left(\frac12, \frac12\right)$ | determinant $1 - 4xy = 0$ | no: $\left(\frac12 + t, \frac12 - t\right)$ and $\left(\frac12 - t, \frac12 + t\right)$ have the same value |
| $X \mapsto X^2$ for matrices, at the unit matrix | $H \mapsto 2H$ | yes: matrices near $1$ have one square root near $1$ |
| angles of an arm to the place of the hand | determinant $\sin\beta$ | yes, unless the arm is stretched or folded |
| $x^3$ on the line, at $0$ | $0$ | yes, but it has no slope at $0$ |

::drills at-a-point

## Why it is true, line by line

If $x$ is not yet the solution, one sees the error $y - f(x)$. The derivative tells how to remove it. This is the proof on the bench. Take a condition away, and say which line falls first.

::bench ana.contract.inverse-function

The factor $\frac12$ is a choice. Any number below $1$ would serve. And the proof gives more than the theorem says: it tells how to calculate the solution, and in which ball it lies.

::drills which-line

## What it is good for

One rarely wants to write down an inverse. One wants to know that *things can be prescribed*. If $n$ quantities depend on $n$ numbers, and their derivatives at a point are linearly independent, then near this point one can give the $n$ quantities any values near those that they have at the point. So they may be used as **new coordinates**.

:::pause
At a point $a$ of space the derivatives of three functions $u, v, w$ are linearly independent. Describe the set of all points near $a$ at which $w = w(a)$.
+++
Near $a$ the three functions are coordinates: $x \mapsto (u(x), v(x), w(x))$ has an inverse with a continuous derivative. In these coordinates the set is a piece of a plane, where the last coordinate is constant. So the set is a smooth surface near $a$, and $u$ and $v$ are coordinates on it.
:::

In this way one sees what smooth curves and surfaces are: near each of their points they are flat, if one chooses the right coordinates.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write sum-and-product proof | Sum and product
For real numbers $x$ and $y$ let $s = x + y$ and $p = xy$. Near which points $(x, y)$ are $x$ and $y$ differentiable functions of $s$ and $p$? Find their partial derivatives there. What happens at the other points?
+++ hint
The numbers $x$ and $y$ are the roots of a polynomial.
+++
The derivative of $f(x, y) = (x + y, xy)$ has the matrix $\begin{pmatrix} 1 & 1 \\ y & x \end{pmatrix}$ with the determinant $x - y$. So near each point with $x \ne y$ there is a differentiable inverse. Its matrix is
$$\frac1{x - y}\begin{pmatrix} x & -1 \\ -y & 1 \end{pmatrix} .$$
So $x$ has the slopes $\frac x{x - y}$ in $s$ and $-\frac1{x - y}$ in $p$, and $y$ has the slopes $-\frac y{x - y}$ and $\frac1{x - y}$.

At a point with $x = y$ there is no inverse nearby, since $(x + t, x - t)$ and $(x - t, x + t)$ have the same sum and the same product. The two numbers are the roots of $t^2 - st + p$, and where they come together, nobody can say which is which. For $s^2 < 4p$ there are no real $x$ and $y$ at all.
:::

:::write open-map proof | Open sets stay open
Let $f : \mathbb R^n \to \mathbb R^n$ have a continuous derivative that is invertible at each point. Show that $f$ takes open sets to open sets. Suppose in addition that $|f(x)| \to \infty$ for $|x| \to \infty$, and show that $f$ takes every value.
+++ hint
For the second part look for a point $x$ at which $|f(x) - y|$ is least.
+++
Let $O$ be open and $a \in O$. Apply the theorem to $f$ on $O$. It gives an open set $V$ around $f(a)$ that consists of values of $f$ at points of $O$. So with $f(a)$ the image of $O$ contains all points near it.

Let $y \in \mathbb R^n$. The function $|f(x) - y|$ is continuous and grows without bound for $|x| \to \infty$. So it has a least value, at some $a$: outside a large ball it is larger than at $0$, and on the closed ball there is a least value. Suppose that $f(a) \ne y$. By the first part the image of $f$ contains all points near $f(a)$, and among them some that are nearer to $y$. This is a contradiction. So $f(a) = y$.
:::
