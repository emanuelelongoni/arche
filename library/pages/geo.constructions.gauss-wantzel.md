---
id: geo.constructions.gauss-wantzel
status: draft
reading:
  - id: dev.geo.constructions.seventeen.which-corners-belong-together
    says: Which corners belong together, and how four circles give seventeen of them.
  - id: dev.fld.reach.quartic-test.two-ladders
    says: Why the field of all roots decides whether a number can be drawn.
  - id: dev.geo.constructions.origami.two-things-at-once
    says: What changes if one may also fold the paper.
says: |-
  Let $n\ge3$. A regular polygon with $n$ corners can be drawn with ruler and compass if and only if
  $$n=2^ap_1p_2\cdots p_r$$
  with $a\ge0$, $r\ge0$ and *different* primes $p_i$ of the form $2^{2^k}+1$.

  Known primes of this form are $3$, $5$, $17$, $257$ and $65537$.
needs: 'A number can be drawn if it lies in a tower of real fields that begins with $\mathbb{Q}$ and in which each step has degree $2$. This is so exactly if the field that all roots of its minimal polynomial generate has a power of $2$ as its degree.
  The number $e^{2\pi i/n}$ is called $\zeta$, and the polygon can be drawn exactly if $\cos\frac{2\pi}n$ can.'
techniques:
  - name: Ask for the degree
    atom: fld.draw.required
    says: 'What can be drawn has a power of $2$ as its degree. For an odd prime $p$ the number $2\cos\frac{2\pi}p$ has the degree $\frac{p-1}2$.'
  - name: Put polygons together
    says: 'If $k$ and $l$ are coprime, then $\frac1{kl}=\frac uk+\frac vl$ with whole numbers $u$ and $v$. So one finds the corner of the large polygon with the help of the two small ones.'
  - name: Halve the symmetries
    atom: geo.constructions.seventeen
    says: 'The symmetries $\zeta\mapsto\zeta^m$ form a cyclic group for a prime number of corners. If its order is a power of $2$, one halves it again and again. Each time costs one square root.'
neighbours:
  same:
    items:
      - atom: fld.galois.polygons
        name: Euler's function
        says: 'The polygon can be drawn exactly if $\varphi(n)$ is a power of $2$.'
  stronger:
    items:
      - atom: fld.reach.galois-criterion
        name: Every algebraic number
        says: 'For every real algebraic number the field of all its conjugates decides. For the cosines of the polygons this field is known.'
  weaker:
    items:
      - atom: geo.constructions.seventeen
        name: Seventeen corners
        says: 'One case, but with the drawing itself: four circles.'
  confused:
    items:
      - name: Products of allowed primes
        says: 'Each odd prime may occur only once. The triangle can be drawn, and the polygon with $9$ corners cannot.'
      - name: Numbers of the form $2^m+1$
        says: '$2^3+1=9$ and $2^5+1=33$ are no primes. $33$ corners cannot be drawn, because $11$ corners cannot.'
      - name: Polygons that look right
        says: 'There are good drawings with $7$ or $9$ corners. They are close, but not exact.'
  next:
    items:
      - atom: fld.reach.fold-polygons
        name: With folds
        says: 'If one may also fold, the condition is $\varphi(n)=2^a3^b$. Then $7$, $9$, $13$ and $19$ corners can be drawn, and $11$ corners cannot.'
---

## Three, four, five, six, and then?

A triangle and a hexagon come from the compass alone. For a square one needs a perpendicular. The pentagon is more difficult, but Euclid could do it. By halving angles one gets $8$, $10$, $12$ and $16$ corners, and from $3$ and $5$ together $15$.

For $7$ and $9$ corners nobody found a drawing. For more than two thousand years nobody knew whether this was a lack of ideas. And nobody expected that the next prime number after $5$ would be $17$.

:::pause
How does one get the polygon with $15$ corners from the triangle and the pentagon?
+++
$\frac1{15}=\frac25-\frac13$. Draw both into the same circle with one common corner. From the second corner of the pentagon to the first corner of the triangle it is $\frac1{15}$ of a turn.
:::

## The list

| $n$ | Can it be drawn? | Why |
| --- | --- | --- |
| $3,4,5,6,8,10,12$ | yes | $2^a$, $2^a\cdot3$, $2^a\cdot5$ |
| $7$ | no | [the cosine has degree $3$][^seven] |
| $9$ | no | $9=3^2$, the prime $3$ occurs twice |
| $11$, $13$ | no | the degrees are $5$ and $6$ |
| $15$ | yes | $3\cdot5$ |
| $17$ | yes | $17=2^4+1$ |
| $360$ | no | it contains $9$ |

[^seven]: $t=2\cos\frac{2\pi}7$ satisfies $t^3+t^2-2t-1=0$, and this equation has no rational solution.

::drills list

## What one can do with it

One can decide for each angle $\frac{2\pi m}n$ with a rational part of the full turn whether it can be drawn: write $\frac mn$ in lowest terms and look at $n$.

:::claim degrees | Angles of whole degrees
The angle of $k°$ with a whole number $k\ge1$ can be drawn if and only if $3$ divides $k$.
+++
Let $\frac k{360}=\frac uv$ in lowest terms. The multiples of the angle contain $\frac{360°}v$, since $u$ has an inverse modulo $v$. So the angle can be drawn if and only if $\frac{360°}v$ can, that is, if $v\le2$ or the polygon with $v$ corners can be drawn. As $v$ divides $360=2^3\cdot3^2\cdot5$, this fails exactly if $9$ divides $v$. And $9$ divides $v$ exactly if $3$ does not divide $k$.
:::

:::pause no
"If the polygons with $m$ and with $n$ corners can be drawn, then so can the one with $mn$ corners." Is this right?
+++
Only if $m$ and $n$ have no odd prime in common. For $m=n=3$ it is wrong. What is always true: the polygon with $\operatorname{lcm}(m,n)$ corners can be drawn, if this number is at least $3$.
:::

::drills angle

## Two ways to prove it

- *One prime at a time.* For $p$ and $p^2$ corners one finds the degree of $\zeta$ with Eisenstein's criterion. Halving angles and putting coprime polygons together gives all others.
- *All at once.* The field of the $n$th roots of unity has the degree $\varphi(n)$. The polygon can be drawn exactly if this is a power of $2$. Then one factors $\varphi(n)$.

::proofs polygons-two-ways

The first way needs less. The second one explains why the condition looks like this: a prime power $p^e$ contributes the factor $p^{e-1}(p-1)$, and this contains $p$ as soon as $e\ge2$.

## Why these conditions?

| What if … | What happens |
| --- | --- |
| an odd prime occurs twice | The degree contains this prime, and it is no power of $2$. |
| $p-1$ contains an odd factor | The degree $\frac{p-1}2$ contains it too, if it is greater than $1$. For $p=7$ it is $3$. |
| $m\ge1$ and $2^m+1$ is a prime, but $m$ is no power of $2$ | This does not happen. For $m=uv$ with $u>1$ odd, $2^v+1$ divides $2^m+1$. |
| one uses other tools | With a fold of paper or a ruler with two marks the heptagon becomes possible. |

Whether there is a sixth prime of the form $2^{2^k}+1$ is not known. So the theorem is complete, and the list is perhaps not.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write in-between proof | Star polygons and sides
Let $n\ge5$, and let the corners $0,1,\dots,n-1$ lie on the unit circle.

(a) Let $m$ be coprime to $n$. Show that the star that joins every $m$-th corner can be drawn if and only if the polygon can.

(b) The side of the polygon has the length $2\sin\frac\pi n$. Show that this length can be drawn if and only if the polygon can.

(c) Let the polygon with $n$ corners be impossible. Can its *area* be drawn?
+++ hint
In (c), the area is $\frac n2\sin\frac{2\pi}n$.
+++
(a) The star has the same corners as the polygon, because $m$ has an inverse modulo $n$. So if one has the one, one has the other.

(b) Let $s=2\sin\frac\pi n$. Then $s^2=2-2\cos\frac{2\pi}n$. So if $s$ can be drawn, then so can $\cos\frac{2\pi}n$, and conversely $s$ is a square root of a number that can be drawn.

(c) No. If the area $\frac n2\sin\frac{2\pi}n$ could be drawn, then so could $\sin\frac{2\pi}n$, and then $\left|\cos\frac{2\pi}n\right|=\sqrt{1-\sin^2\frac{2\pi}n}$. For $n\ge5$ the cosine is positive. So the polygon could be drawn.
:::

::problem x.fld.reach.thirteen
