---
id: geo.projective.five-points
status: draft
reading:
  - id: dev.geo.conics.five.moved-nail
    says: From nails in a board to the proof, and to curves that only look like an ellipse.
says: |-
  *Through five different points of a plane, no four of them on one line, passes exactly one curve of degree two.*

  (The plane is the projective plane over any field. Two lines together count as a curve of degree two.)
needs: 'That fewer homogeneous linear equations than unknowns have a solution other than zero. And that a form of degree two with three zeros on a line is divisible by the equation of the line.'
techniques:
  - name: Make the unknown linear
    says: 'The curve is not linear, but its coefficients enter in a linear way. Each point that is to lie on it is one linear equation for them.'
  - name: Combine two solutions
    says: 'If there were two different solutions, all their combinations would be solutions, too. So one more wish is free. Spend it where it leads to a contradiction.'
  - name: Cut with a line
    says: 'On a line a form of degree two is a polynomial of degree two in one variable. Three zeros are too many.'
neighbours:
  same:
    items:
      - name: Five tangents
        says: 'Five lines, no four through one point, are tangents of at most one conic with an invertible matrix. Points and lines have changed places.'
  stronger:
    items:
      - atom: x.geo.projective.pencil
        name: All conics through four points
        says: 'They are the combinations of two pairs of lines. This is the claim below, for any field.'
  weaker:
    items:
      - name: Four common points
        says: 'Two different conics without a common line have at most four common points.'
  elsewhere:
    items:
      - name: Three points and a circle
        how: a special case in disguise
        says: 'All circles pass through the same two points at infinity, with complex coordinates. So three more points are enough.'
      - name: Polynomials in one variable
        how: the same idea
        says: 'A polynomial of degree at most $n$ is fixed by its values at $n + 1$ places. There is always exactly one, without any exception.'
  confused:
    items:
      - atom: geo.projective.false-conic
        name: Conics always have points
        says: 'If points are given, there is a conic. If a conic is given, there need not be points: $x^2 + y^2 = 3z^2$ has no rational ones.'
      - name: Five points give an ellipse
        says: 'They give *some* curve of degree two. It may be a hyperbola or a pair of lines.'
  next:
    items:
      - atom: geo.projective.pascal
        name: The sixth point
        says: 'Whether a sixth point is on the conic through five can be seen with a ruler.'
---

## Five sightings

:::note
![comet]
*Five places of a comet in the plane of its orbit.* Only one conic passes through them. The sixth place must be on it.
:::

A comet moves in a plane, and its orbit is a conic. This is a law of nature. Suppose that five of its places in this plane are known, and then the sky is cloudy for a year. *Is the whole orbit known?*

Two points fix a line and three points fix a circle. One could guess that four are enough for an ellipse, or six. Let the numbers of points be compared with the numbers of coefficients:

| Curve | Coefficients | Points that fix it | Except if |
|---|---|---|---|
| line $ax + by + c = 0$ | $3$ | $2$ | the points are equal |
| circle $x^2 + y^2 + ax + by + c = 0$ | $3$ | $3$ | the points are on one line |
| conic | $6$ | $5$ | four are on one line |
| curve of degree three | $10$ | $9$ | there are many exceptions |

A common factor of the coefficients does not matter, so one point fewer is enough. (For the circle the first coefficient is already chosen.) *Each point is one linear equation.* For lines, for conics and for curves of degree three the equations are homogeneous. So there always is a solution other than zero, and the question is only whether it is the only one up to a factor. For the circle the first coefficient is fixed, and through three points of a line there is no circle at all. The last column says when something goes wrong.

For the comet: no four points of an orbit are on one line, not even three. So five places are enough.

::drills count

## Why there is only one

**With a free wish.** If two different curves $Q$ and $Q'$ passed through the five points, so would all $\lambda Q + \mu Q'$. Let no three points be on one line. Choose a third point on the line through $p_1$ and $p_2$, and a combination that is zero there, too. It has three zeros on this line, so it is a pair of lines, and the second line must contain $p_3$, $p_4$ and $p_5$. This is impossible.

**By writing it down.** Four of the points give two pairs of lines. All conics through the four points are combinations of these two pairs, and the fifth point decides which one. This proof gives the equation at once.

:::claim four-points | All conics through four points
Let $p_1, p_2, p_3, p_4$ be points of the projective plane over a field, no three on one line, and let $\ell_{ij}$ be a linear form that is zero at $p_i$ and $p_j$. Every form of degree two that is zero at the four points is
$$\lambda\,\ell_{12}\ell_{34} + \mu\,\ell_{13}\ell_{24}$$
with exactly one pair of numbers $\lambda, \mu$. If $p_5$ is a fifth point and no three of the five are on one line, the conic through all five is
$$\ell_{13}\ell_{24}(p_5) \cdot \ell_{12}\ell_{34} \;-\; \ell_{12}\ell_{34}(p_5) \cdot \ell_{13}\ell_{24} = 0 .$$
+++
Let $Q$ be zero at the four points. A line has at least three points, so there is a point $r$ on the line $p_1p_2$ other than $p_1$ and $p_2$. The lines $p_1p_3$ and $p_2p_4$ meet the line $p_1p_2$ only in $p_1$ and in $p_2$. So $\ell_{13}\ell_{24}(r) \ne 0$, and there is a number $\mu$ such that $R = Q - \mu\,\ell_{13}\ell_{24}$ is zero at $r$. Now $R$ is zero at $p_1$, $p_2$ and $r$. So $R = \ell_{12}\,m$ with a linear form $m$, or $R = 0$. As $\ell_{12}$ is not zero at $p_3$ and $p_4$, $m$ is zero there, so $m = \lambda\ell_{34}$.

*Only one pair.* If $\lambda\,\ell_{12}\ell_{34} + \mu\,\ell_{13}\ell_{24} = 0$, look at $r$: the first product is zero there and the second is not. So $\mu = 0$, and then $\lambda = 0$.

*The fifth point.* The form in the claim is zero at $p_5$. Both numbers in front are not zero, since $p_5$ is on none of the four lines. So it is not the zero form. Any other form $\lambda\,\ell_{12}\ell_{34} + \mu\,\ell_{13}\ell_{24}$ that is zero at $p_5$ has the same quotient $\lambda : \mu$.
:::

| | A free wish | Writing it down |
|---|---|---|
| What it uses | three zeros on a line are too many | the same, once for each conic |
| What it gives | that there is only one | the equation, and all conics through four points |
| Three points on one line | needs a case of its own | needs a case of its own |

::proofs one-conic

:::pause
Find the conic through $(0, 0)$, $(1, 0)$, $(0, 1)$, $(2, 2)$ and $(2, 1)$. Take the points in this order.
+++
$\ell_{12} = y$, $\ell_{34} = x - 2y + 2$, $\ell_{13} = x$, $\ell_{24} = 2x - y - 2$. At $(2, 1)$ the first product is $1 \cdot 2 = 2$, and the second is $2 \cdot 1 = 2$. So the conic is
$$\begin{gathered}
y(x - 2y + 2) - x(2x - y - 2) = 0, \\[2pt]
\text{that is} \\[2pt]
x^2 - xy + y^2 = x + y .
\end{gathered}$$
This is an ellipse. Check the point $(2, 1)$: $4 - 2 + 1 = 3$.
:::

## A test for six points

Is a sixth point on the conic through five others? One can ask this without finding the conic.

:::claim six-by-six | One number decides
Let $p_i = (x_i : y_i : z_i)$ for $i = 1, \dots, 6$ be points of the projective plane over a field. There is a form of degree two, not zero, that is zero at all six points, if and only if the matrix with the six rows
$$(x_i^2, \ x_iy_i, \ y_i^2, \ x_iz_i, \ y_iz_i, \ z_i^2)$$
has the determinant zero.
+++
A form $Ax^2 + Bxy + Cy^2 + Dxz + Eyz + Fz^2$ is zero at $p_i$ exactly if the row for $p_i$ times the column of the coefficients is zero. So the forms that we look for are the vectors in the kernel of the matrix. The matrix is square. So it has a kernel other than zero exactly if its determinant is zero.
:::

This is a good test for a computer. For the eye there is a better one: [draw three lines and look where they meet](/atom/geo.projective.pascal).

::drills proofs

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.geo.projective.pencil

:::write nine-points proof | Why nine points are not always enough
A form of degree three in $x, y, z$ has ten coefficients. So through any nine points passes a curve of degree three.

(a) Find nine different points in the real plane, no four on one line, through which more than one curve of degree three passes.

(b) Where does the proof with a free wish break down?
+++ hint
(a) Take three lines, and three more. In how many points do they meet?
+++
(a) Take the nine points $(i, j)$ with $i, j \in \{0, 1, 2\}$. They lie on the curve $x(x - 1)(x - 2) = 0$, which consists of three lines, and on $y(y - 1)(y - 2) = 0$. So they lie on all combinations of the two. No four of the points are on one line, since a line that is not upright meets each of the lines $x = 0, 1, 2$ at most once, and an upright one contains at most three of the points.

(b) Take two curves and a combination with one more zero on some line. For degree three a line has to contain *four* zeros before it splits off. So one needs a line with three of the nine points. If one takes such a line here, for example $x = 0$, and a combination that is zero at a fourth point of it, the line splits off. What is left has degree two and passes through the six other points. For conics this was the contradiction. But these six points *are* on a conic, the pair of lines $x = 1$ and $x = 2$.

*The nine equations for the ten coefficients depend on each other here, and no four points on one line announce it.*
:::

:::write symmetric-points proof | Symmetry for nothing
Five different points of the real plane are given, no four on one line. A reflection of the plane in a line $s$ carries the set of the five points to itself. Show that it carries the conic through them to itself. Conclude: if the conic is an ellipse that is no circle, $s$ is one of its two axes.
+++ hint
How many conics pass through the mirror images of the five points?
+++
Let $K$ be the conic through the five points. A reflection carries equations of degree two to equations of degree two, so the mirror image $K'$ is a conic, too. It passes through the mirror images of the five points, and these are the same five points. There is only one conic through them. So $K' = K$.

Let $K$ be the ellipse $\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1$ with $a > b$. The reflection carries it to itself, so it carries its two points with the greatest distance from each other, $(\pm a, 0)$, to themselves or to each other. (The greatest distance of two points of the ellipse is $2a$, and only these two have it.) So it leaves their middle $0$ in place, and it carries the long axis to itself. So $s$ passes through $0$, and it is the long axis or perpendicular to it.

*Nobody calculated anything. That there is only one solution was enough.*
:::
