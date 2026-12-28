---
id: dev.top.lens.equivariant.zeros-in-fives
title: Why do the zeros come in fives?
status: draft
commission: the reading "zeros-in-fives" of the inquiry "lens" in docs/proposals/levels
mathematics: dev.top.lens.equivariant.zeros-in-fives/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Let $\zeta$ be a fifth of a full turn, and let $F$ be a continuous map of the circle to itself with

$$F(\zeta z) = \zeta F(z) \quad\text{for all } z .$$

Whoever turns first by a fifth and then applies $F$ gets the same as someone who does it in the other order. For example $F(z) = z$ is such a map. If $z$ runs round the circle once, $F(z)$ goes round once too. But $z^2$ goes round twice, and it does *not* have this property, for $(\zeta z)^2 = \zeta^2 z^2$.

:::pause no
Find a map $z \mapsto z^n$ with the property that goes round more than once, and one that goes round backwards.
+++
We need $\zeta^n = \zeta$, so $n - 1$ must be divisible by $5$. For example $z^6$ goes round six times, and $z^{-4}$ four times backwards.
:::

There are many other maps with this property, and most of them have no formula. They may hesitate, turn back and hurry. How often can such a map go round in all?

:::write guess line
Which numbers of rounds are possible? And can you imagine a reason that would work without following the way? Guess in one line.
:::

## Follow the angle

Let $z$ run once round, and call the time $t$, from $0$ to $1$. The image has an angle at each moment. Let us count it in full turns and call it $f(t)$. [Such an angle can be chosen][^lift] so that it does not jump. At the end $F(z)$ is back where it was. So $f(1) - f(0)$ is a whole number, the *degree* of $F$. It says how often the image went round.

[^lift]: In short steps one always takes the nearest angle. This works for each continuous way that avoids the centre. [A theorem](/atom/top.loops.path-lifting)

During the first fifth of the time $z$ comes to $\zeta z$. So the image has to come from $F(z)$ to $\zeta F(z)$, which is a fifth of a turn further on. On the way it may go round completely, once, or several times, or backwards.

::live top-lens/fifths

:::pause
Show that the degree of $F$ is $1$ more than a multiple of $5$.
+++
The property says that $f\bigl(t + \frac15\bigr)$ and $f(t) + \frac15$ are angles of the same direction. So their difference is a whole number $m$. It depends continuously on $t$, so it is always the same one. In every fifth of the time the angle grows by $\frac15 + m$. In all five it grows by $1 + 5m$.
:::

If $F(\zeta z) = \zeta^k F(z)$, one finds in the same way $k + 5m$. The first fifth can be chosen freely, but it decides about the others. *A symmetric map can change its degree only in steps of five.*

This was easy, because an angle is a number that one can follow. But we need the same for the sphere $S^3$, on which $(z, w)$ lives with $|z|^2 + |w|^2 = 1$. There no single angle tells where one is, and there is no way to follow. So we look for a reason that does not need the angle.

::drills degrees

## Between two maps

Take $z$, which goes round once, and $z^6$, which goes round six times. Between them lies

$$H_s(z) = (1 - s)\, z + s\, z^6, \qquad 0 \le s \le 1 .$$

At $s = 0$ it is the first map and at $s = 1$ the second one. The number of rounds about $0$ is whole. How does it come from $1$ to $6$ if everything changes little by little?

::live top-lens/zeros

At a single moment the way of the image passes [through $0$][^cross], and there the number of rounds has no meaning. This is the moment at which the maps have a zero on the circle.

[^cross]: ![cross]
  Before, during and after. If a piece of the way passes over $0$, the number of rounds changes by one.

:::pause
Where are the zeros of $H_s$ in the whole plane? When do they reach the circle $|z| = 1$?
+++
We have $H_s(z) = z\,\bigl((1 - s) + s z^5\bigr)$. So $0$ is always a zero, and for $s > 0$ the others are the five solutions of $z^5 = -\frac{1 - s}{s}$. They lie on five rays with equal angles between them, all at the same distance. For small $s$ they are far away. They come nearer and reach the circle when $\frac{1 - s}{s} = 1$, so at $s = \frac12$, all five at once.
:::

One can see here why the change is $5$, and no angle is needed. All $H_s$ have the symmetry too, $H_s(\zeta z) = \zeta H_s(z)$. So if $H_s(z) = 0$, then $H_s(\zeta z) = 0$. *The zeros come in fives.* Each zero that passes the circle changes the number of rounds by one, up or down. And its four companions do the same at the same moment.

## A ring with five rooms

Now let us make a proof of this that no longer depends on the formula. Let $F_0$ and $F_1$ be two maps of the circle with our symmetry. Look at the [ring][^rooms] of all points with $1 \le |x| \le 2$. On the inner border let $H$ be given by $F_0$, and on the outer one by $F_1$. In between $H$ may have any values in the plane, if only it is continuous and has the symmetry $H(\zeta x) = \zeta H(x)$. Zeros are allowed.

[^rooms]: ![rooms]
  The ring with five rooms. A turn carries each room to the next one. What happens in one of them decides everything.

If one lets the circle grow slowly from the inner border to the outer one, the number of rounds changes only when it passes a zero. So the difference of the degrees is the number of the zeros in the ring. They are counted with a sign, and a zero can count more than once. In this form it is a [theorem in all dimensions][^count].

[^count]: The *degree of a map on a domain* counts the solutions of $H(x) = 0$ with the sign of the determinant of the derivative, after an arbitrarily small change that makes all of them simple. It depends only on the values on the border. [The degree](/atom/top.degree.degree)

Divide the ring by five straight walls into five rooms, so that a turn by $\zeta$ carries each wall to the next one. If no zero lies on a wall, all zeros lie in the rooms. And in each room there are equally many, with the same signs, since $H$ does the same in each of them, only turned. So the difference is $5$ times the number for one room.

:::pause
But perhaps a zero lies on a wall. Then it belongs to no room. How can one choose $H$ from the start so that this does not happen? Remember that $H$ is prescribed only on the two borders.
+++
Begin with a single wall. It is a segment from the inner border to the outer one, and the values at its two ends are given. They are not $0$. In the plane without the point $0$ two points can always be joined by a way. So choose $H$ on this wall as such a way.

On the other walls the symmetry now prescribes $H$, and there are no zeros there either. Then choose $H$ in one room, as one likes but fitting to its border, and copy it into the others by the turn.
:::

So the whole proof is: *first the walls, without zeros. Then one room, however it comes. Then copy.*

## On the sphere

Now to $S^3$, the pairs $(z, w)$ of complex numbers with $|z|^2 + |w|^2 = 1$. A continuous map $F$ from $S^3$ to itself has a [degree][^sphere] too. It tells how many points are sent to a given one, counted with signs. The identity has degree $1$, and a reflection has degree $-1$. If one map is done after another, the degrees are multiplied, and they do not change under a deformation. A homeomorphism has degree $1$ or $-1$.

[^sphere]: Continue the map to the ball, along the rays from the centre, and count the solutions there. [The degree of a map of a sphere](/atom/top.degree.sphere)

In place of $\zeta$ we take the turn $g(z, w) = (\zeta z, \zeta^q w)$ with $\zeta = e^{2\pi i/p}$, where $q$ has no common divisor with $p$ greater than $1$. And let $F$ carry this turn into another one: $F(gx) = hF(x)$, where $h$ is linear, preserves lengths and orientation, and satisfies $h^p = 1$.

:::pause
Let $F_0$ and $F_1$ be two such maps with the same $h$. Translate the proof. What takes the place of the ring, and what are the rooms? Which step will be harder than before?
+++
In place of the ring we have all $x = (z, w)$ with $1 \le |x| \le 2$, a thick shell in four dimensions. A room consists of the points at which the angle of $z$ lies in one of $p$ equal parts. The turn $g$ carries each room to the next one.

The counting in the rooms and the copying are as before. The walls are harder. A wall is no longer a segment but a piece of three dimensions, and all walls meet where $z = 0$.
:::

A wall has three dimensions. We must find values on it that are never $0$, and they are prescribed on its border. This is done [in three steps][^walls], first on segments, then on discs, then on the wall itself, which is a ball. Each time the values on the border are given, and one has to continue them inside without a zero.

[^walls]: ![walls]
  Segment, disc, ball. Each time the border is given, and the inside is to be filled without passing through $0$.

- For a segment there are two given points. In the space of four dimensions without $0$ they can be joined by a way.
- For a disc there is a given loop. In the space without $0$ each loop can be contracted, since it can on $S^3$.
- For a ball there is a given map of an ordinary sphere $S^2$. It too [can be contracted on $S^3$](/atom/top.fibrations.low-spheres).

So there is room enough to go out of the way of $0$. In the next step it would no longer work. On the border of a room of four dimensions the given map is one from a sphere $S^3$ to $S^3$, and whether it can be contracted is decided by its degree. This is the number that we count. So the zeros stay in the rooms, and there they come in packets of $p$.

:::atom top.lens.equivariant | Symmetric maps have degrees that agree modulo p
Let $p \ge 1$, let $q$ have no common divisor with $p$ greater than $1$, and let $g(z, w) = (\zeta z, \zeta^q w)$ with $\zeta = e^{2\pi i/p}$. Let $h$ be a linear map that preserves lengths and has determinant $1$ as a real map, with $h^p = 1$. If $F_0$ and $F_1$ are continuous maps of $S^3$ to itself with $F_0 g = hF_0$ and $F_1 g = hF_1$, then

$$\deg F_0 \equiv \deg F_1 \pmod p .$$
:::

::drills rooms

## One example is enough

The theorem compares two maps. So if one knows the degree of a *single* map with a given symmetry, one knows it for all of them, up to multiples of $p$. And there is a simple one. Send $(z, w)$ to $(z^k, w^m)$, with whole numbers $k, m \ge 1$, and divide by the length so that one is on the sphere again. Call this map $E$.

:::pause
How does $E$ respond to the turn $g$? And what is its degree? Count the solutions of $z^k = \varepsilon$, $w^m = \varepsilon$ for a small $\varepsilon > 0$.
+++
Since $(\zeta z)^k = \zeta^k z^k$ and $(\zeta^q w)^m = \zeta^{qm} w^m$, we have $E(gx) = hE(x)$ with $h(z, w) = (\zeta^k z, \zeta^{qm} w)$.

The first equation has $k$ solutions and the second one $m$, so there are $km$ pairs. All count with the same sign, since raising to a power preserves the orientation of the plane away from $0$. So the degree is $km$.
:::

So *each* map $F$ with $F(gx) = hF(x)$ for this $h$ has a degree that leaves the same remainder as $km$ on division by $p$. In particular it can be a homeomorphism only if $km \equiv \pm 1$ modulo $p$. This is a condition on three numbers. It decides [whether two spaces with the same loops are the same](/read/dev.top.lens.square.same-threads).

:::recall guess
Was there a reason among your ideas that does not follow the way?
:::

:::write whole-proof proof | Steps of five, from memory
Let $F$ be a continuous map of the circle to itself with $F(\zeta z) = \zeta^k F(z)$, where $\zeta = e^{2\pi i/5}$ and $k$ is a whole number. Prove that the degree of $F$ and $k$ leave the same remainder on division by $5$. You may use that the angle of $F(e^{2\pi i t})$ can be written as a continuous function $f(t)$, in full turns and for all real $t$.
+++ hint
Compare $f\bigl(t + \frac15\bigr)$ with $f(t) + \frac k5$.
+++
Let $F(e^{2\pi i t}) = e^{2\pi i f(t)}$ with a continuous $f$. The degree is $f(t + 1) - f(t)$ for any $t$.

The property says $e^{2\pi i f(t + 1/5)} = e^{2\pi i (f(t) + k/5)}$. So $m(t) = f\bigl(t + \frac15\bigr) - f(t) - \frac k5$ is a whole number for each $t$. It depends continuously on $t$, so it is constant, $m(t) = m$. Hence

$$f(1) - f(0) = \sum_{j=0}^{4} \Bigl(f\bigl(\tfrac{j+1}5\bigr) - f\bigl(\tfrac j5\bigr)\Bigr) = 5\Bigl(\frac k5 + m\Bigr) = k + 5m .$$
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something has a symmetry without fixed points, whatever one counts comes in packets.
- To compare two maps, join them, and count what goes wrong on the way.
- Put the exceptions where they do no harm: first the walls, then the rooms.
- One can go out of the way of a point if the dimension leaves enough room. Where it no longer does, there is a number.
- If all things of a kind agree modulo $p$, one of them is enough to know the remainder.
:::

## Problems

:::write odd proof | Odd maps
Let $F$ be a continuous map of $S^3$ to itself with $F(-x) = -F(x)$ for all $x$. Show that its degree is odd. Conclude that $F$ takes every value.
+++ hint
Which $p$, $q$ and $h$ are these? You know a map with the same symmetry.
+++ hint
What is the degree of a map that misses a value?
+++
Let $p = 2$ and $q = 1$. Then $\zeta = -1$ and $g(x) = -x$. Take $h(x) = -x$. It preserves lengths, its determinant in four dimensions is $(-1)^4 = 1$, and $h^2 = 1$. The identity has the same symmetry and the degree $1$. So by the theorem $\deg F \equiv 1$ modulo $2$.

The degree counts the points that are sent to a given value. If $F$ missed a value $y$, there would be none for $y$, and the degree would be $0$. But $0$ is not odd.
:::

:::write not-turned proof | A map that does not see the turn
Let $F$ be a continuous map of $S^3$ to itself with $F(gx) = F(x)$ for all $x$. What can be said about its degree?
+++ hint
Take $h = 1$. Which map is the simplest one with this property?
+++
With $h = 1$ a constant map has the same symmetry, and its degree is $0$. So the degree of $F$ is divisible by $p$.
:::
