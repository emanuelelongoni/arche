---
id: geo.affine.map
status: draft
reading:
  - id: dev.geo.affine.determined.three-points
    says: Why three points and their images are enough to know an affine map of the plane.
  - id: dev.geo.affine.thales.without-a-ruler
    says: What parallel shadows and enlargements keep, and what they do not.
  - id: dev.geo.affine.lines.where-did-it-go
    says: How much of an affine map follows if one only knows that lines go to lines.
says: |-
  Let $X$ and $Y$ be affine spaces over the same field. A map $f : X \to Y$ is *affine* if it treats a shift in the same way wherever the shift begins, and in a linear way: there is a linear map $L$ of the shifts with
  $$f(P + v) = f(P) + L(v)$$
  for all points $P$ of $X$ and all shifts $v$. This $L$ is called the *linear part* of $f$.

  In finite dimension, with coordinates, the affine maps are the maps $x \mapsto Ax + b$, and $L$ is $v \mapsto Av$.
needs: 'Points, as in the plane, and the *shifts* between them: $Q - P$ is the shift that carries $P$ to $Q$, and $P + v$ is the point to which $v$ carries $P$. Shifts are vectors. A set of points with such shifts is an *affine space*.
  What a *linear map* and its matrix are. An *average* of points is $\lambda_1 P_1 + \dots + \lambda_n P_n$ with numbers $\lambda_i$ whose sum is $1$. It does not depend on an origin. The numbers come from a *field*, such as the real numbers. There is also a field with only two elements, $0$ and $1$.'
techniques:
  - name: First the linear part
    says: 'If one map follows another, their linear parts are multiplied. So look at these first. They already show whether the result is a translation, or whether some point must stay.'
  - atom: geo.affine.determined
    name: Give the images of a few points
    says: 'In the plane one may choose the images of three points that are not on one line. Then the whole map is known. So two affine maps that agree at three such points are equal.'
  - name: Carry the picture to a better one
    says: 'If a statement speaks only of lines, parallels, averages and ratios on a line, an invertible affine map may change the picture first. So a statement of this kind about all triangles needs to be shown for one triangle only.'
neighbours:
  same:
    items:
      - atom: geo.affine.map-averages
        name: A map that respects all averages
        says: '$f(\lambda_1 P_1 + \dots + \lambda_n P_n) = \lambda_1 f(P_1) + \dots + \lambda_n f(P_n)$. Here no linear part is mentioned. It comes out.'
      - name: A linear map one floor up
        says: 'Write the point $x$ as $(x, 1)$. Then $x \mapsto Ax + b$ is the linear map with the matrix $\begin{pmatrix} A & b \\ 0 & 1 \end{pmatrix}$, and one map after the other is a product of matrices.'
  weaker:
    items:
      - name: A linear map
        says: 'If points are vectors, these are the affine maps that send $0$ to $0$.'
      - name: A translation
        says: 'An affine map of a space to itself whose linear part changes nothing. Among these only the shift by $0$ leaves a point where it is.'
      - name: A map of the plane that keeps all distances
        says: 'It is affine, although nothing was asked about averages. This is a problem below.'
  elsewhere:
    items:
      - name: A differentiable map
        how: affine only in the limit
        says: 'Near each point it is nearly an affine map. The linear part is the derivative there, and it may change from place to place. If it is the same everywhere on $\mathbb{R}^n$, the map is affine.'
  confused:
    items:
      - name: A map whose graph is a straight line
        says: '$x \mapsto 3x + 2$ is often called linear. It is affine, but it does not respect sums.'
      - name: A photograph taken from close by
        says: 'It carries lines to lines, as far as they can be seen, but in general not midpoints to midpoints. Rails that run away from the camera seem to meet in it.'
  next:
    items:
      - atom: geo.affine.fixed
        name: Points that stay
        says: 'In finite dimension, if $L$ leaves no shift but $0$ unchanged, exactly one point stays where it is.'
      - atom: geo.affine.group
        name: The affine group
        says: 'The affine maps of a space to itself that can be undone form a group, and the translations are a normal subgroup.'
---

## Three copies

:::note
![threecopies]
*Always the same instruction.* Above, one step, beginning with a square and with a disc. Below, the picture after five steps. The small circles are $A$, $B$ and $C$.
:::

Take any picture on a sheet of paper, and three points $A$, $B$, $C$ that are not on one line. Make three copies of the picture. The first is pulled halfway to $A$, the second halfway to $B$, the third halfway to $C$. Put the three copies together: this is the new picture. Now do the same with the new picture, and so on.

Begin with a square, or with a disc, or with a face. After a few steps one can no longer see what one began with. The same lace of triangles appears each time. The picture is not hidden in the beginning. It is in the three maps.

What is it that these maps do? The first sends the point $P$ to $\tfrac12 A + \tfrac12 P$. Take a second point $P + v$. Its image is $\tfrac12 A + \tfrac12 P + \tfrac12 v$. So the shift $v$ has become $\tfrac12 v$, and it does not matter where it began. For this reason a copy looks like the original. A map that shrinks some places more than others would distort the picture.

This is what the definition asks. It allows more than halving: a shift $v$ may become any $L(v)$, as long as $L$ is linear. So a copy may be turned, mirrored, squeezed in one direction, or pressed flat.

:::claim three-copies | The beginning is forgotten
Let $f_A(P) = \tfrac12 A + \tfrac12 P$, and $f_B$ and $f_C$ in the same way. Apply one of the three maps, then again one of them, and so on, $n$ times in all. The result is an affine map with the linear part $v \mapsto 2^{-n} v$. So the images of any two points $P$ and $Q$ have the distance $2^{-n}\, |P - Q|$.
+++
Each map halves every shift. After $n$ maps the shift $Q - P$ has been halved $n$ times.
:::

Follow one copy through ten steps. All its points now lie together, up to a thousandth of the distance that they had at the beginning. Up to this small error, the place of the copy depends only on which maps were used, and in which order.

::drills sense

## How one uses it

| The map | Its linear part | Points that stay |
| --- | --- | --- |
| $P \mapsto P + c$ with $c \ne 0$ | $v \mapsto v$ | none |
| $P \mapsto \tfrac12 A + \tfrac12 P$ | $v \mapsto \tfrac12 v$ | $A$ |
| the half turn about $C$: $P \mapsto C - (P - C)$ | $v \mapsto -v$ | $C$ |
| a mirror in a line of the plane, then a shift $c \ne 0$ along this line | the mirror, for shifts | none |
| parallel rays that meet the floor, from space to the floor | $v$ loses its part along the rays | the points of the floor |
| every point goes to $A$ | $v \mapsto 0$ | $A$ |

Look at the first and the fourth line. In both the linear part leaves some shift other than $0$ unchanged. This is the only case in which it can happen, in a space of finite dimension, that no point stays.

*First the linear part.* Make a half turn about $C$, and then one about $D$. What is this together? The linear parts give $-(-v) = v$. So it is a translation. Which one? The point $C$ stays in the first half turn, and the second carries it to $D - (C - D) = C + 2(D - C)$. So everything is shifted by $2(D - C)$. Nothing else had to be calculated.

:::pause
Go halfway to $A$, and from there halfway to $B$. Do this again and again. Where are you after many rounds?
+++
The two steps together have the linear part $v \mapsto \tfrac14 v$. This leaves only $0$ unchanged, so exactly one point stays. It is $S = \tfrac13 A + \tfrac23 B$: halfway to $A$ is $\tfrac23 A + \tfrac13 B$, and halfway from there to $B$ is $\tfrac13 A + \tfrac23 B$ again. Each round makes the distance to $S$ four times smaller. So wherever you begin, at the end of the rounds you come as near to $S$ as you like. In the middle of a round you are near $\tfrac23 A + \tfrac13 B$.
:::

::drills use

## Why this is the right definition

:::write guess-midpoints line
A map of the plane sends the midpoint of any two points to the midpoint of their images. Must it respect all other averages as well? Guess in one line.
:::

In the definition stands a linear map, and one may ask where it comes from. One can ask for less and get it for free. Over the real numbers, midpoints are enough if the map is continuous, that is, if it does not tear.

:::claim midpoints | Midpoints are enough for a continuous map
Let $f : \mathbb{R}^n \to \mathbb{R}^m$ be continuous, and suppose that $f(\tfrac12 P + \tfrac12 Q) = \tfrac12 f(P) + \tfrac12 f(Q)$ for all $P$ and $Q$. Then $f$ is affine.
+++
Let $g(x) = f(x) - f(0)$. It respects midpoints too, and $g(0) = 0$. With $Q = 0$ we get $g(\tfrac12 x) = \tfrac12 g(x)$. So $g(x + y) = 2\,g(\tfrac12 x + \tfrac12 y) = g(x) + g(y)$.

Therefore $g(kx) = k\,g(x)$ for whole numbers $k$, and then $g(\tfrac{k}{q} x) = \tfrac{k}{q}\, g(x)$, because $q$ times the left side is $g(kx)$. Every real number $r$ is a limit of fractions, and $g$ is continuous. So $g(rx) = r\,g(x)$. So $g$ is linear, and $f(x) = f(0) + g(x)$.
:::

Now change the words of the definition, one at a time.

| If one only asks that … | then |
| --- | --- |
| midpoints go to midpoints, on real spaces, but $f$ need not be continuous | $f$ need not be affine. There are maps $\mathbb{R} \to \mathbb{R}$ that respect sums and are not linear |
| $f(\lambda P + \mu Q) = \lambda f(P) + \mu f(Q)$ for two points, $\lambda + \mu = 1$ | $f$ is affine, if the field has more than two elements. With two elements nothing is asked, because one weight is $0$ |
| $f$ is a map of the real plane to itself that takes each value exactly once and carries lines to lines | $f$ is affine. [This is a deep theorem](/atom/geo.affine.lines). |
| $f(P + v) - f(P)$ is linear in $v$ for *one* point $P$ | it is so for every point |

::drills rules

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write in-the-lace proof | Which points stay in the picture?
Begin the game of the three copies with the full triangle $T$ with the corners $A, B, C$, inside included. After one step it is the union of three smaller triangles. Show that the midpoint of $B$ and $C$ is in the picture after every step, but the average $\tfrac13 A + \tfrac13 B + \tfrac13 C$ is not even there after the first.
+++ hint
Where does $f_C$ send $C$? Where does $f_B$ send $C$?
+++ hint
Write the points of $T$ as averages of $A, B, C$ with weights that are not negative. Which weights do the points of $f_A(T)$ have?
+++
*The midpoint.* $C$ is in $T$, and $f_C(C) = C$. So $C$ is in the picture after every step. The midpoint of $B$ and $C$ is $f_B(C)$. So it is in the picture one step later, and it is in $T$ at the beginning.

*The average.* The points of $T$ are $aA + bB + cC$ with $a, b, c \ge 0$ and $a + b + c = 1$, each with exactly one such list of weights. The map $f_A$ sends this point to $\tfrac{1 + a}{2} A + \tfrac{b}{2} B + \tfrac{c}{2} C$. So in $f_A(T)$ the weight of $A$ is at least $\tfrac12$. In the same way the weight of $B$ is at least $\tfrac12$ in $f_B(T)$, and that of $C$ in $f_C(T)$. The average has the weights $\tfrac13, \tfrac13, \tfrac13$, so it lies in none of the three.
:::

:::write distances proof | Keeping distances is enough
A map $f$ from the plane to itself keeps all distances: $|f(P) - f(Q)| = |P - Q|$ for all $P$ and $Q$. Nothing else is known, not even that every point is reached. Show that $f$ is affine, and that every point is reached.
+++ hint
How can one recognise the midpoint of $P$ and $Q$ by distances alone?
+++ hint
For the second part look at the linear part. Which shifts does it send to $0$?
+++
Let $M$ be the midpoint of $P$ and $Q$, and $d = |P - Q|$. The distance of $M$ from both is $\tfrac{d}{2}$. No other point has this property: if $|P - N| = |N - Q| = \tfrac{d}{2}$, then the way from $P$ over $N$ to $Q$ is as long as the straight way, so $N$ lies on the segment, in its middle. Now $f(M)$ has the distance $\tfrac{d}{2}$ from $f(P)$ and from $f(Q)$, whose distance is $d$. So $f(M)$ is their midpoint.

So $f$ respects midpoints. It is continuous, because it keeps distances. So it is affine.

Its linear part $L$ satisfies $|L(v)| = |v|$. So it sends only $0$ to $0$. A linear map of the plane to itself that is one to one is also onto. So every point is $f(P) + L(v) = f(P + v)$ for some $v$.
:::

::problem x.geo.affine.trapezium
