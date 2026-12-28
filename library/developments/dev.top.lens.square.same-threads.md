---
id: dev.top.lens.square.same-threads
title: Can two spaces have the same loops and still be different?
status: draft
commission: the reading "same-loops" of the inquiry "lens" in docs/proposals/levels
mathematics: dev.top.lens.square.same-threads/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Turn the sphere $S^3$, the pairs $(z, w)$ of complex numbers with $|z|^2 + |w|^2 = 1$, by the map

$$g(z, w) = (\zeta z,\ \zeta^q w), \qquad \zeta = e^{2\pi i/5},$$

and regard five points that are carried to one another as one point. This gives the [lens space](/read/dev.top.lens.two-rings.glued-in-five-ways) $L(5, q)$. With $q = 1$ both coordinates turn equally fast. With $q = 2$ the second one turns twice as fast.

Is this difference still there when the five points have become one? The [loops][^loops] do not see it. In both spaces they form a cyclic group of order $5$. Both are covered five times by the same sphere, and near each point both look like ordinary space.

[^loops]: Loops from a fixed point, where two count as equal if one can be deformed into the other. A loop in $L(5, q)$ becomes a way on the sphere from a point $x$ to $g^j x$, and only $j$ modulo $5$ matters. [The group](/atom/top.lens.group)

:::write guess line
Are $L(5, 1)$ and $L(5, 2)$ the same space? What could be used to tell them apart? Guess in one line.
:::

## Up to the sphere

Suppose that somebody claims to have a homeomorphism $f$ from $L(5, 1)$ to $L(5, 2)$. We do not see it, and we know nothing about it. How can one refute a map that one does not know?

On the sphere we can calculate. So let us [carry the map up][^lift]. A point of the sphere lies over a point of the first space. Follow $f$ to the second space, and choose one of the five points above. If one moves on the sphere, the choice moves along. Could it be that one comes back with another choice? Only if one has gone in a loop that cannot be contracted, and on $S^3$ there is none. So there is a continuous map $F$ of the sphere to itself that lies over $f$.

[^lift]: ![lift]
  Above the sphere, below the two spaces. The way over the top and the way over the bottom lead to the same point. [When a map can be lifted](/atom/top.coverings.criterion)

:::pause
Let $g$ be the turn for the first space and $g^\prime$ the one for the second. If $x$ is turned by $g$, what happens to $F(x)$?
+++
The points $x$ and $gx$ lie over the same point of the first space. So $F(x)$ and $F(gx)$ lie over the same point of the second one. Hence $F(gx) = g^{\prime k} F(x)$ for some $k$.

At first $k$ might depend on $x$. But it cannot jump if $x$ moves a little, since the five points of an orbit are at a distance from one another. So $k$ is the same everywhere, up to multiples of $5$.
:::

So of the unknown map we know two things. It carries one turn into a power of the other, $Fg = g^{\prime k}F$. And it has the [degree][^degree] $1$ or $-1$, for the inverse map can be carried up as well.

[^degree]: The degree counts how many points are sent to a given one, with signs. If two maps are done one after the other, the degrees are multiplied. [The degree of a map of a sphere](/atom/top.degree.sphere)

The first fact is about symmetry and the second about counting. Do they agree with each other?

## Another map with the same symmetry

There is a theorem that ties the two together. [If two maps of $S^3$ carry the turn $g$ into the same turn, their degrees leave the same remainder](/read/dev.top.lens.equivariant.zeros-in-fives) on division by $5$. So it is enough to find a second map with the symmetry of $F$ whose degree we can compute.

The simplest maps are $(z, w) \mapsto (z^k, w^m)$, divided by the length. Such a map $E$ has the degree $km$.

:::pause
Let $g(z, w) = (\zeta z, \zeta^q w)$ and $g^\prime(z, w) = (\zeta z, \zeta^{q^\prime} w)$. For which $m$ does $E(gx) = g^{\prime k}E(x)$ hold?
+++
On the left the first coordinate gets the factor $\zeta^k$ and the second one $\zeta^{qm}$. On the right the factors are $\zeta^k$ and $\zeta^{q^\prime k}$. So the condition is
$$mq \equiv kq^\prime \pmod 5 .$$
Since $q$ has a reciprocal modulo $5$, there is such an $m$.
:::

Now everything is on the table. The degree of $F$ is $\pm 1$, that of $E$ is $km$, and both leave the same remainder. So $\pm 1 \equiv km$. Multiply by $q$ and replace $mq$ by $kq^\prime$:

$$\pm q \equiv k \cdot mq \equiv k \cdot kq^\prime = k^2 q^\prime .$$

*The unknown $k$ occurs twice, once for each coordinate. So it becomes a square.* Whatever the map $f$ may be, there is only a small choice of numbers.

:::pause
Let $q = 2$ and $q^\prime = 1$. Which remainders modulo $5$ are $\pm$ squares? What follows for the claimed homeomorphism?
+++
The squares are $0$, $1$, $4$, $9 = 4$ and $16 = 1$. With both signs one gets $0$, $1$ and $4$. The number $2$ is not among them. So there is no $k$, and the claimed map does not exist.
:::

:::atom top.lens.five | Same loops, different spaces
The lens spaces $L(5, 1)$ and $L(5, 2)$ both have a cyclic group of loops of order $5$. They are not homeomorphic.
:::

::drills lifts

## Even with folding and crushing

We used little about $f$. It was not important that it is a bijection. What we needed was a map back such that going there and back does as much as nothing. One says that two spaces are *homotopy equivalent* if there are continuous maps $f$ and $f^\prime$ in both directions such that $f^\prime f$ and $ff^\prime$ can be [deformed into the identity][^homotopy]. Then things may be stretched, folded and crushed. A disc and a point are the same in this sense.

[^homotopy]: ![homotopy]
  A ring can be deformed into a circle. A continuous family of maps leads from the identity to the map that presses everything onto the middle line.

:::pause
Let $f$ and $f^\prime$ be such maps between two lens spaces, and let $F$ and $F^\prime$ be maps of the sphere that lie over them. Why is the degree of $F$ still $1$ or $-1$?
+++
A deformation of $f^\prime f$ into the identity can be carried up to the sphere. It deforms $F^\prime F$ into a map that lies over the identity. Such a map sends each point to a point of its orbit, so it is a power of $g$. This is a turn, and it has degree $1$. The degree does not change under a deformation. So $\deg F^\prime \cdot \deg F = 1$, and two whole numbers with the product $1$ are both $1$ or both $-1$.
:::

So the argument says much more than we wanted.

:::atom top.lens.square | What a deformation can do to q
Let $q$ and $q^\prime$ have no common divisor with $p$ greater than $1$. If $L(p, q)$ and $L(p, q^\prime)$ are homotopy equivalent, in particular if they are homeomorphic, then there is a whole number $k$ with

$$q \equiv \pm k^2 q^\prime \pmod p .$$
:::

:::atom top.lens.false-group | The loops do not know the space
There are two compact connected spaces that near each point look like the ordinary space of three dimensions, with isomorphic groups of loops, that are not homeomorphic: $L(5, 1)$ and $L(5, 2)$.
:::

:::note
*Without loops.* On $S^3$ each loop can be contracted. Is it the only such space of three dimensions? Among all others that are compact and connected, each would have to have a loop that is caught somewhere. Poincaré asked this in 1904. The lens spaces show that the question can be asked only for the group with one element: for the group of order $5$ the answer is no.
:::

## Where the squares are silent

The theorem has only one direction. If there is no $k$, the spaces are different. If there is one, *it says nothing*.

::live top-lens/clock show=square

:::pause no
Take $p = 7$. What do the squares say about $L(7, 1)$ and $L(7, 2)$?
+++
Nothing. We have $3^2 = 9 \equiv 2$. So $q = 2$, $q^\prime = 1$ and $k = 3$ satisfy the condition.

The movements that we know, twisting, reflecting and exchanging, do not lead from $1$ to $2$ either, for the family of $1$ is $\lbrace 1, 6 \rbrace$. So we have neither a map nor a reason against one.
:::

This is an uncomfortable place, and one should not hurry away from it. That the test is passed is no proof that the spaces are the same. And that we find no map is no proof that they are different. For $p = 7$ something new is needed, a finer quantity or a cleverer map.

For which numbers $p$ does the test see anything at all? With $5$, $8$, $10$ and $12$ it separates everything that the known movements do not join. With $7$ and $11$ it separates [nothing][^clocks].

[^clocks]: ![clocks]
  The numbers $\pm k^2$, filled. For $5$ half of the numbers are left out, for $7$ none.

:::pause
Let $p$ be an odd prime number. When are all remainders except $0$ of the form $\pm k^2$? Think of the number $-1$.
+++
Half of the $p - 1$ remainders except $0$ are squares. If $-1$ is a square, then with $k^2$ also $-k^2$ is a square, and nothing new is gained. Half of them are left out. If $-1$ is not a square, then $-k^2$ is never a square, and the squares and their negatives together are all.

The number $-1$ is a square [exactly if $p$ leaves the remainder $1$ on division by $4$](/atom/nt.reciprocity.minus-one). So the test sees something for $5, 13, 17, 29, \dots$, and nothing for $3, 7, 11, 19, \dots$
:::

Who would have thought that the shape of a space depends on whether $-1$ is a square?

::drills squares

:::recall guess
Your guess about what could tell the two apart. How far was it from squares?
:::

:::write whole-proof proof | Five, from memory
Let $g(z, w) = (\zeta z, \zeta^2 w)$ and $g^\prime(z, w) = (\zeta z, \zeta w)$ on $S^3$, with $\zeta = e^{2\pi i/5}$. Prove that there is no homeomorphism $F$ of $S^3$ with $Fg = g^{\prime k}F$ for some whole number $k$. You may use that a homeomorphism has degree $\pm 1$, that $(z^a, w^b)$ divided by its length has degree $ab$ for $a, b \ge 1$, and that two maps that carry $g$ into the same power of $g^\prime$ have degrees that agree modulo $5$.
+++ hint
Find $a$ and $b$ such that the map with $(z^a, w^b)$ carries $g$ into $g^{\prime k}$.
+++ hint
You may assume $k \ge 1$, since $g^{\prime 5} = 1$.
+++
Since $g^{\prime 5} = 1$, we may assume $k \ge 1$. Choose $b \ge 1$ with $2b \equiv k$ modulo $5$, for example $b = 3k$, since $6k \equiv k$. Let $E(z, w)$ be $(z^k, w^b)$, divided by its length. Then $E(g(z, w))$ has the coordinates of $E(z, w)$ with the factors $\zeta^k$ and $\zeta^{2b} = \zeta^k$. So $Eg = g^{\prime k}E$.

Suppose that there is an $F$ as described. Then $\deg F = \pm 1$ and $\deg E = 3k^2$, so $3k^2 \equiv \pm 1$ modulo $5$. Multiply by $2$. This gives $k^2 \equiv \pm 2$. But the squares modulo $5$ are $0$, $1$ and $4$, and $\pm 2$ are $2$ and $3$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To refute an unknown map, carry it to a place where one can calculate, and ask what it must respect there.
- Find a known map with the same symmetry, and compare the two.
- If an unknown number enters twice, a square appears, and squares are rare.
- A test that is passed proves nothing if the theorem has only one direction. Say where your argument is silent.
:::

## Problems

:::write eight proof | Eight
Into how many families do the numbers $q$ for $p = 8$ fall under $q \sim -q$ and $q \sim 1/q$? Decide whether the spaces of different families are different.
+++ hint
Which numbers have no common divisor with $8$? What are their squares?
+++
The numbers are $1, 3, 5, 7$. Each of them is its own reciprocal, since $1$, $9$, $25$ and $49$ leave the remainder $1$. And $-1 = 7$, $-3 = 5$. So there are two families, $\lbrace 1, 7 \rbrace$ and $\lbrace 3, 5 \rbrace$.

If $L(8, 3)$ and $L(8, 1)$ were homotopy equivalent, then $3 \equiv \pm k^2$ modulo $8$. The squares modulo $8$ are $0$, $1$ and $4$, and with both signs $0, 1, 4, 7$. The number $3$ is not among them. So the spaces are different, and there are exactly two.
:::

::problem x.top.lens.primes
