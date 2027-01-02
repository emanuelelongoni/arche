---
id: dev.grp.linear.su2-covers-so3.half-the-angle
title: Why does a rotation of space have two quaternions?
status: draft
commission: the reading "why-must-full-turn-sometimes" of the inquiry "rotations" in docs/proposals/levels
mathematics: dev.grp.linear.su2-covers-so3.half-the-angle/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Lay a book in front of you. Think of two axes through the middle of the book, one upright and one horizontal, which points towards you. They stay where they are while the book moves. Give the book a half turn about the upright axis, and then a half turn about the horizontal one. Compare with the beginning: the result is a half turn about the third axis, the one from left to right. Now do the two turns in the other order. The result is *the same* half turn.

The quaternions $i$, $j$, $k$ [behave almost like this][^rules]. The product of two different ones is the third, up to a sign. But $ij = k$ and $ji = -k$.

[^rules]: $i^2 = j^2 = k^2 = -1$, $ij = k$, $jk = i$, $ki = j$, and in the other order there is a minus sign. See [Is there a figure whose motions form the quaternion group?](/read/dev.grp.portrait.quaternion-four-dimensions.follow-minus-one)

:::write guess line
The book knows nothing of a sign. Where does it come from? Is it only a blemish of the notation?
:::

## Turn from both sides

On this page all rotations of space have axes through one fixed point, the origin.

A quaternion is $q = t + xi + yj + zk$ with real numbers $t, x, y, z$. If $t = 0$, we call it *pure*, and we read it as the arrow $(x, y, z)$ in space. The *length* of $q$ is $|q| = \sqrt{t^2 + x^2 + y^2 + z^2}$.

:::atom geo.quaternions.algebra | Calculating with quaternions
One multiplies out with the rules for $i, j, k$. Lengths multiply: $|pq| = |p|\,|q|$. For $|q| = 1$ the inverse of $q$ is $\bar q = t - xi - yj - zk$. For pure $u$ and $v$ the product is
$$uv = -\,u \cdot v + u \times v .$$
:::

Can one turn space by a multiplication? Take $q = \cos t + \sin t\, i$, a quaternion of length $1$, and multiply from the left:
$$qj = \cos t\, j + \sin t\, k .$$
This is $j$, turned by the angle $t$ about the axis $i$. And $qk = \cos t\, k - \sin t\, j$ is $k$, turned in the same way. That looks good. But look at the axis.

:::pause
Calculate $qi$. What is wrong with it?
+++
$qi = \cos t\, i - \sin t$. If $\sin t \ne 0$, this is not pure. The axis has left space.
:::

One can repair this by dividing on the other side. $q$ and $i$ commute, so $qiq^{-1} = i$. The axis stays. What becomes of $j$ if one multiplies from the right by $q^{-1} = \cos t - \sin t\, i$?
$$jq^{-1} = \cos t\, j - \sin t\, ji = \cos t\, j + \sin t\, k .$$
*It is turned once more by $t$, in the same direction.* So the whole map $v \mapsto qvq^{-1}$ turns by $2t$. The first factor turns the plane of $j$ and $k$ by half the angle, and it pushes the axis out of space if $\sin t \ne 0$. The second factor brings the axis back and turns the plane by the other half.

Nothing here was special about $i$.

:::write whole-proof proof | Any axis
Let $u$ be pure with $|u| = 1$, and $q = \cos t + \sin t\, u$. Choose $v$ and $w$ of length $1$ so that $u, v, w$ are perpendicular to each other and $u \times v = w$. Show that $x \mapsto qxq^{-1}$ carries every pure quaternion to a pure one, and that it is the turn about $u$ by the angle $2t$.
+++ hint
Find $uv$, $vu$, $uw$ and $wu$ with the formula for $uv$ above.
+++
Since $u, v, w$ are perpendicular and $u \times v = w$, also $w \times u = v$. So the formula gives $uv = w$, $vu = -w$, $wu = v$ and $uw = -v$, and $u^2 = -1$. These are the rules for $i, j, k$ with new names.

$q$ is made of $1$ and $u$, so it commutes with $u$, and $quq^{-1} = u$.

Now $qv = \cos t\, v + \sin t\, w$. With $q^{-1} = \cos t - \sin t\, u$ we get $vq^{-1} = \cos t\, v + \sin t\, w$ and $wq^{-1} = \cos t\, w - \sin t\, v$. So
$$\begin{aligned} qvq^{-1} &= \cos t\,(\cos t\, v + \sin t\, w) + \sin t\,(\cos t\, w - \sin t\, v) \\ &= \cos 2t\, v + \sin 2t\, w . \end{aligned}$$
In the same way $qwq^{-1} = \cos 2t\, w - \sin 2t\, v$. The map $x \mapsto qxq^{-1}$ is linear. It carries $u, v, w$ to pure quaternions, so it carries all pure ones to pure ones. It fixes $u$ and turns the plane of $v$ and $w$ by $2t$.
:::

:::atom geo.quaternions.rotation | Quaternions turn space
Let $|q| = 1$, and let $\rho_q(v) = qvq^{-1}$ for pure $v$. If $q = \cos\frac\theta2 + \sin\frac\theta2\, u$ with a pure $u$ of length $1$, then $\rho_q$ is the turn by $\theta$ about the axis $u$, counterclockwise if one looks from the tip of $u$ towards $0$. Every rotation about $0$ has this form, and $\rho_{pq} = \rho_p\rho_q$.
:::

## Where the sign comes from

A half turn has $\theta = 180°$, so its quaternion is $\cos 90° + \sin 90°\, u = u$. The half turns of the book belong to $i$, $j$, $k$. The two orders of the turns give $k$ and $-k$. And what does $-k$ do with space?

:::pause
Compare $\rho_q$ and $\rho_{-q}$.
+++
$(-q)v(-q)^{-1} = qvq^{-1}$. The two signs cancel. So $q$ and $-q$ give the same rotation.
:::

So the book is right, and so are the quaternions. They only see more. The sign cannot be seen in the result.

Are there other pairs of quaternions with the same rotation? The rule $\rho_{pq} = \rho_p\rho_q$ says that $q \mapsto \rho_q$ is a homomorphism. So we ask for [its kernel](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel).

First, *every* $q$ of length $1$ is $\cos\frac\theta2 + \sin\frac\theta2\, u$ for some angle $\theta$ and some pure $u$ of length $1$. For write $q = a + x$ with a number $a$ and a pure $x$. Then $a^2 + |x|^2 = 1$, so $a = \cos\frac\theta2$ and $|x| = \sin\frac\theta2$ for some $\theta$. If $x \ne 0$, take $u = \frac x{|x|}$. If $x = 0$, any $u$ will do.

A turn by $\theta$ does nothing only if $\theta$ is a multiple of $360°$. Then $\frac\theta2$ is a multiple of $180°$, and $q = \pm1$.

:::atom grp.linear.su2-covers-so3 | Two to one
Let $S^3$ be the group of the quaternions of length $1$. The map $q \mapsto \rho_q$ is a homomorphism from $S^3$ onto the group $SO(3)$ of the rotations of space, with the kernel $\lbrace 1, -1 \rbrace$. So every rotation belongs to exactly two quaternions, $q$ and $-q$.
:::

Follow a turn about one axis, from $\theta = 0°$ to $\theta = 360°$. The rotation is back at the beginning. The quaternion $\cos\frac\theta2 + \sin\frac\theta2\, u$ has gone only from $1$ to $-1$. *It needs two full turns to come home.* One says that $S^3$ is a [*double cover*][^cover] of $SO(3)$. In many books $S^3$ appears as the group $SU(2)$ of matrices. [The circle of quaternions][^twice] is wound twice round the circle of rotations.

[^cover]: The word says a little more than "two to one". Around each rotation there is a region over which $S^3$ consists of two separate copies of this region. To see this, let $U$ be the set of all $p$ in $S^3$ with $|p - q| < 1$. No $p$ lies in $U$ together with $-p$, because $|p - (-p)| = 2$. So $p \mapsto \rho_p$ is injective on $U$. It is continuous. And it carries open sets $W$ to open sets. For what lies in $S^3$ outside $W$ and $-W$ is closed, so it is compact, and its image is closed. This image is exactly what lies in $SO(3)$ outside the image of $W$. So $U$ and $-U$ are two copies of the image of $U$, which is a region around $\rho_q$.

[^twice]: ![twice]
  The double line is the circle of the quaternions $\cos\frac\theta2 + \sin\frac\theta2\,u$. The inner circle is the one of the turns by $\theta$. Over every turn lie two quaternions.

::drills angles

## A calculator for rotations

Do two rotations, one after the other. Which axis has the result, and which angle? With matrices this is work. With quaternions one multiplies once.

A ball gets a quarter turn about the axis $j$, and then one about $i$. Quarter turns have $\frac\theta2 = 45°$, so with $\cos 45° = \sin 45° = \frac1{\sqrt2}$ the product is
$$\frac{1 + i}{\sqrt2} \cdot \frac{1 + j}{\sqrt2} = \frac{1 + i + j + k}2 = \cos 60° + \sin 60° \cdot \frac{i + j + k}{\sqrt3} .$$
So it is a third of a full turn about the axis $(1, 1, 1)$. For another pair of quarter turns [a calculation with matrices](/read/dev.lin.spectral.orthogonal.two-turns) also gives a third of a full turn. There one needs the trace for the angle and a system of equations for the axis.

:::pause
Which rotation do you get in the other order?
+++
Now $ij = k$ becomes $ji = -k$. The product is $\frac{1 + i + j - k}2$. This is a third of a full turn about $(1, 1, -1)$. Here the sign decides where the axis lies.
:::

How does one read the result? *If the real part is negative, change the sign of the whole quaternion.* This does not change the rotation. Now the real part is the cosine of half the angle, for an angle from $0°$ to $180°$. The rest points along the axis, and seen from its tip the turn is counterclockwise. If the rest is $0$, the rotation is the identity, and there is no axis to read.

::live grp-centres/quaternions

::drills products

## Not only an extra sign

Every quaternion of length $1$ is a rotation together with a sign. So perhaps the group $S^3$ is only a product of two things, the rotations on the one side and the signs on the other?

:::atom grp.linear.false-su2-is-so3-times-c2 | Rotations and signs, side by side?
"$S^3$ is a copy of $SO(3) \times \lbrace 1, -1 \rbrace$."

No. In $S^3$ only one element has order $2$, namely $-1$. In the product there are many. Each half turn $h$ gives two, $(h, 1)$ and $(h, -1)$.
:::

:::write one-element proof | Only one
Show that $-1$ is the only quaternion $q \ne 1$ with $q^2 = 1$. Then show: one cannot choose for each rotation one of its two quaternions so that the product of two chosen ones is always a chosen one.
+++ hint
Factor $q^2 - 1$. When is a product of two quaternions zero?
+++
$q^2 = 1$ means $(q - 1)(q + 1) = 0$. Lengths multiply, so $|q - 1|\,|q + 1| = 0$, and one factor is $0$. So $q = 1$ or $q = -1$.

Suppose that such a choice were possible, and let $c(d)$ be the quaternion chosen for the rotation $d$. The chosen quaternions are closed under products, so $c(d)c(d')$ is the chosen one of $dd'$. Hence $c(dd') = c(d)c(d')$. For the identity $e$ we get $c(e) = c(e)c(e)$, so $c(e) = 1$. Now let $d$ be a half turn. Then $c(d)^2 = c(d^2) = c(e) = 1$, so $c(d) = \pm1$. But both of these give the identity and not a half turn.
:::

A quotient of a group [sometimes sits inside the group and sometimes not](/read/dev.grp.products.complements.no-copy-inside). Here it does not. In a copy of $SO(3)$ inside $S^3$ a half turn would have to be an element of order $2$ again. But there is only one, $-1$, and there are many half turns. *The sign cannot be split off.*

This has a consequence for finite groups. Each finite group $K$ of rotations gives a group of $2|K|$ quaternions, all the $q$ with $\rho_q$ in $K$. For the four rotations of a brick with three different edges, laid along the axes $i$, $j$, $k$, these are the eight quaternions $\pm1, \pm i, \pm j, \pm k$. For the cube there are $48$, for the icosahedron $120$.

:::atom grp.linear.finite-subgroups-of-su2 | Finite groups of quaternions
Every finite group of quaternions of length $1$ consists of all quaternions of [a finite group of rotations](/read/dev.grp.linear.pole-counting-equation.two-more), or it is cyclic of odd order.
:::

::drills signs

:::recall guess
The sign is no blemish. A rotation by $\theta$ belongs to half the angle. While the angle in space runs through one full turn, the quaternion runs only through half of its circle, from $1$ to $-1$. The result of a rotation does not show it.
:::

## What to take with you

- $q$ on the left turns the plane perpendicular to the axis by half the angle, and in general it pushes the axis out of space. $q^{-1}$ on the right brings the axis back and turns by the other half.
- $\cos\frac\theta2 + \sin\frac\theta2\, u$ turns by $\theta$ about $u$. One product of quaternions replaces a product of two matrices.
- $q$ and $-q$ are the same rotation, and there are no other coincidences.
- One cannot get rid of the sign. No choice of signs respects all products.

## Problems

:::write camera proof | The camera's shorter way
In a film made with a computer a camera turns from one position to another. The positions are stored as quaternions $a$ and $b$ of length $1$: both are measured from a fixed position of rest, so that $\rho_a$ turns the camera from rest to the position $a$, and $\rho_b$ to the position $b$. Let $a \cdot b$ be the sum of the products of the four coordinates.

(a) Which rotation carries the position $a$ to the position $b$? Show that the real part of its quaternion $b\bar a$ is $a \cdot b$.

(b) Let $\theta$ be the angle of this rotation, with $0° \le \theta \le 180°$. Show that $\cos\frac\theta2 = |a \cdot b|$.

(c) A program lets the quaternion run from $a$ to $b$ on the shorter arc of a great circle in the space of four dimensions. By which angle does the camera turn if $a = 1$ and $b = \cos 150° + \sin 150°\, k$? What does the camera do if the program uses $-b$ instead?

(d) Many programs begin with the line "if $a \cdot b < 0$, replace $b$ by $-b$". Explain it to a colleague who has never heard of quaternions. Then show that the test with $a \cdot b$ does what you say.
+++ hint
For (a): the real part of $pq$ is $tt' - xx' - yy' - zz'$. What does the bar change?
+++
(a) We look for $r$ with $r\rho_a = \rho_b$. So $r = \rho_b\rho_a^{-1} = \rho_{ba^{-1}} = \rho_{b\bar a}$. The real part of a product $pq$ is $tt' - xx' - yy' - zz'$. The bar changes the signs of the last three coordinates of $a$. So the real part of $b\bar a$ is $tt' + xx' + yy' + zz' = a \cdot b$.

(b) The two quaternions of the rotation by $\theta$ about $u$ are $\pm\bigl(\cos\frac\theta2 + \sin\frac\theta2\, u\bigr)$. One of them is $b\bar a$. So $a \cdot b = \pm\cos\frac\theta2$. Since $\frac\theta2$ is at most $90°$, the cosine is not negative, and $\cos\frac\theta2 = |a \cdot b|$.

(c) The arc runs through $\cos s + \sin s\, k$ from $s = 0°$ to $s = 150°$. The camera turns by $2s$, so by $300°$. Now $-b = \cos 330° + \sin 330°\, k = \cos(-30°) + \sin(-30°)\, k$. The arc from $1$ to $-b$ has the length $30°$, and the camera turns by $60°$ in the other direction. In both cases it ends in the same position.

(d) For example: "Every position has two names in our files, and they are opposite to each other. From the start to the one name the way may be long, to the other it is then short. The line takes the name that is nearer, so that the camera never turns by more than half a turn."

Now the test. $a$, $b$ and $-b$ have the length $1$. So $|a - b|^2 = 2 - 2\,a \cdot b$ and $|a + b|^2 = 2 + 2\,a \cdot b$. If $a \cdot b < 0$, then $-b$ is nearer to $a$ than $b$, and the arc to it is shorter. If $a \cdot b = 0$, both are equally far, and one can take either. For the angle let $p$ run on the arc from $a$. Multiplication by $\bar a$ from the right keeps all lengths. It carries the arc to one of the same length that begins at $1$, and $\rho_{p\bar a}$ is the rotation from the position $a$ to the position of $p$. So, as in (c), the camera turns by twice the length of the arc. The arc to the nearer name has at most $90°$.
:::

::problem x.grp.centres.two-diagonals
