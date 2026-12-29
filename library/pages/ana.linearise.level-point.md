---
id: ana.linearise.level-point
status: draft
reading:
  - id: dev.ana.linearise.level-point.every-line-goes-up
    says: Why it is not enough to look along straight lines, and where the common margin comes from.
  - id: dev.ana.linearise.convex-test.one-hollow
    says: When a lowest point nearby is the lowest of all.
  - id: dev.top.morse.heights.seven-summits
    says: What pits, passes and peaks count together.
says: |-
  Let $f$ be a differentiable function on an open set of $\mathbb R^n$. Let $Df(a) = 0$, and let $Df$ be differentiable at $a$. Look at the numbers $q(h) = D^2f(a)(h, h)$.

  - If $q(h) > 0$ for all $h \ne 0$, then $f$ has a **strict local minimum** at $a$.
  - If $q(h) < 0$ for all $h \ne 0$, then $f$ has a **strict local maximum** at $a$.
  - If $q$ takes a positive and a negative value, then $f$ has **neither** at $a$.
needs: 'The [second derivative](/atom/ana.linearise.symmetric) $D^2f(a)$. In the plane $q(h) = f_{xx}h_1^2 + 2f_{xy}h_1h_2 + f_{yy}h_2^2$, with the partial derivatives at $a$.'
techniques:
  - name: Complete the square
    says: 'To see the signs of $ax^2 + 2bxy + cy^2$, write it for $a \ne 0$ as $a\left(x + \frac bay\right)^2 + \frac{ac - b^2}ay^2$. If $a = c = 0$ and $b \ne 0$, it takes both signs. In more variables go on in the same way, or look at the signs of the eigenvalues.'
  - name: Take a margin from the unit sphere
    says: 'Something is positive in each direction, and you need one positive number that serves for all. If it is continuous on the unit sphere of $\mathbb R^n$, take its least value there.'
  - name: Refute with one line, prove with all points
    says: 'To show that a point is no minimum, one line on which the function falls is enough. To show that it is one, an estimate must hold for all points nearby at once.'
neighbours:
  same:
    items:
      - atom: lin.forms.definite-minors
        name: Determinants in place of directions
        says: 'The form of a symmetric matrix is positive for all $h \ne 0$ exactly if the determinants of all its upper left corners are positive.'
  stronger:
    items:
      - atom: top.morse.lemma
        name: The function is a form
        says: 'If $f$ is smooth and the matrix of the second derivatives is invertible, then in suitable coordinates $f$ is a constant plus and minus squares.'
  weaker:
    items:
      - name: One variable
        says: 'If $f''(a) = 0$ and $f''''(a) > 0$, then $f$ has a strict local minimum at $a$. This is the case $n = 1$.'
  elsewhere:
    items:
      - atom: ana.linearise.convex-test
        name: Convex functions
        how: 'nowhere negative, but at every point'
        says: 'If $f$ is defined on an open convex set and $D^2f(x)(h, h) \ge 0$ at all its points $x$, then each point with $Df = 0$ is a lowest point of all.'
      - atom: ana.contract.lagrange
        name: Under a condition
        how: only suspects
        says: 'On the points with $g = 0$ the derivative of $f$ need not be zero at a best point. Where $Dg \ne 0$, it is a multiple of that of $g$.'
  confused:
    items:
      - atom: ana.linearise.false-every-line
        name: A minimum on every line
        says: 'It does not give a minimum in the plane. For $(y - x^2)(y - 2x^2)$ the ground rises on each line through $(0, 0)$, and between the two parabolas it is lower.'
      - name: Both pure second derivatives are positive
        says: 'This does not make a pit. For $x^2 + 4xy + y^2$ the point $(0, 0)$ is a pass.'
      - atom: ana.linearise.false-one-hollow
        name: The only level point is the lowest
        says: 'False for functions of two variables, even if the point is a pit.'
  next:
    items:
      - atom: top.morse.heights
        name: What pits, passes and peaks count
        says: 'On a closed surface made of triangles, with different heights at the corners, the number of pits minus passes plus peaks does not depend on the heights. A pass at which $r$ valleys meet counts $r - 1$ times.'
---

## Three kinds of level ground

:::note
![contours]
*A pit, a pass, a level valley.* In the first the lines go around the point. In the second one line crosses itself.
:::

Where the derivative is $0$, the first thing that one sees of a function is its second derivative. Near $a$

$$f(a + h) - f(a) = \tfrac12q(h) + \text{an error that is small in comparison with } |h|^2 .$$

So the landscape looks like the form $q$, unless $q$ itself is too small in some direction.

| $f$ near $(0, 0)$ | the form $q$ | what it is |
| --- | --- | --- |
| $x^2 + xy + y^2$ | $2x^2 + 2xy + 2y^2$, with $ac - b^2 = 3$ | a pit |
| $\cos x + \cos y$ | $-x^2 - y^2$ | a peak |
| $xy$ | $2xy$, with $ac - b^2 = -1$ | a pass |
| $x^2 + y^2 - 4xy + x^3$ | $2x^2 - 8xy + 2y^2$, with $ac - b^2 = -12$ | a pass |
| $x^2 + y^4$, or $x^2 - y^4$ | $2x^2$, with $ac - b^2 = 0$ | not decided by $q$ |

::drills three-kinds

## Why it is true, line by line

One estimate for the error, one for the form, and the second must win. This is the proof on the bench for a minimum. Take a condition away, and say which line falls first.

::bench ana.linearise.level-point

The proof gives more than the theorem says. Near $a$ the function is at least $f(a) + c|h|^2$ for some $c > 0$: the pit is at least as steep as a bowl.

::drills what-falls

## The silent case

:::pause
At a level point $q$ is nowhere negative, and zero in exactly one direction and its opposite. How could you go on? Try $f(x, y) = x^2 - 2xy^2 + 2y^4$.
+++
In the direction in which $q$ is zero, what is left beyond the second order decides, but not on the straight line alone. Here $q = 2x^2$ is zero in the direction of $y$. Complete the square with functions in place of numbers: $f = (x - y^2)^2 + y^4$. This is positive except at $(0, 0)$, so there is a strict minimum. For $x^2 - 2xy^2 + \frac12y^4 = (x - y^2)^2 - \frac12y^4$ the function is negative on the curve $x = y^2$, and it is positive on each straight line near $(0, 0)$.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write nearest-level proof | A level point near a level point
Let $f$ have continuous second derivatives near $a \in \mathbb R^n$, let $Df(a) = 0$, and let the matrix of the second derivatives at $a$ be invertible. Show that near $a$ there is no other level point. Then show that a small tilt does not destroy the level point: for each small vector $v$ the function $f(x) + \langle v, x\rangle$ has exactly one level point near $a$.
+++ hint
The derivative is a map from $\mathbb R^n$ to $\mathbb R^n$.
+++
Let $F(x)$ be the vector of the partial derivatives of $f$ at $x$. This map has a continuous derivative, namely the matrix of the second derivatives, and it is invertible at $a$. By [the inverse function theorem](/atom/ana.contract.inverse-function) $F$ maps some open set $W$ around $a$ one to one onto an open set $V$ around $F(a) = 0$. So $a$ is the only point of $W$ with $F = 0$.

The level points of $f(x) + \langle v, x\rangle$ are the points with $F(x) = -v$. If $v$ is small, $-v$ lies in $V$, and there is exactly one such point in $W$.
:::

:::write harmonic proof | No pits
Let $u$ be a function on the plane with continuous second derivatives and $u_{xx} + u_{yy} = 0$ everywhere. Show that at a level point where not all second derivatives are $0$ there is a pass. Give an example of such a function, and one with a level point where all second derivatives are $0$.
+++ hint
What is $ac - b^2$ if $c = -a$?
+++
At the point let $a = u_{xx}$, $b = u_{xy}$ and $c = u_{yy} = -a$. Then $ac - b^2 = -a^2 - b^2$. This is negative unless $a = b = 0$, and then $c = 0$ too. So the form takes both signs, and $u$ has neither a minimum nor a maximum there.

Examples: $xy$ has the level point $(0, 0)$ with $b = 1$. For $x^3 - 3xy^2$ we have $u_{xx} = 6x$, $u_{yy} = -6x$ and $u_{xy} = -6y$, all $0$ at $(0, 0)$.
:::
