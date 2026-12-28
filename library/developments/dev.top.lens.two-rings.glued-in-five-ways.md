---
id: dev.top.lens.two-rings.glued-in-five-ways
title: Which numbers give the same space?
status: draft
commission: the reading "numbers-for-a-space" of the inquiry "lens" in docs/proposals/levels
mathematics: dev.top.lens.two-rings.glued-in-five-ways/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

A full disc, moved once round and closed up, makes a filled ring, like a tyre of solid rubber. Take two of them. The skin of the one shall be glued to the skin of the other, point for point, so that nothing is left over and no skin remains.

In our space there is no room to do it. But one can say which point is glued to which, and that is enough for a new space. [There are many ways][^skins] to match the skins. How many different spaces come out?

[^skins]: ![skins]
  Two filled rings. A rim of the second one (red) is laid along a line on the skin of the first one.

:::write guess line
What does one have to know about the gluing, in order to know the space? Guess in one line.
:::

## One line decides

A filled ring is glued in two steps. Cut a disc out of the second ring, a slice straight across, a little thick. First glue the edge of this slice to the first ring. Then glue the rest.

:::pause
What is the rest of the second ring, when a slice has been taken out? How much freedom is there in gluing it?
+++
A tyre without a slice is a bent cylinder, so it is a ball. Its whole surface must be glued to what is there already.

A ball leaves no freedom. If two ways of gluing it are given, they differ by a map of its surface onto itself. Such a map can be continued into the ball: do the same on every smaller sphere around the centre. So both ways give the same space.
:::

So only the first step counts, and there only [the line][^slice] on the first ring to which the rim of the slice is glued. All the rest follows from it.

[^slice]: ![slice]
  The second ring is a slice and a ball. When the slice sits, the ball has no choice.

A point of a filled ring has two coordinates, a point $u$ of the disc and a direction $v$ along the ring. On the skin $u$ is a direction as well, round the tyre. So the skin can be cut open to a square, and a line on it that goes evenly runs some number of times *along* the ring and some number of times *round* the tyre:

$$\bigl(e^{iq\theta},\, e^{ip\theta}\bigr), \qquad 0 \le \theta \le 2\pi .$$

It goes $p$ times along and $q$ times round. A rim runs once and does not cross itself. For this line it is so exactly if $p$ and $q$ have no common divisor greater than $1$. With $4$ and $2$, for example, everything is over at half time, and the line runs through its places a second time.

:::atom top.lens.two-rings | Two filled rings, glued along a line
Let $p \ge 1$, and let $q$ have no common divisor with $p$ greater than $1$. Glue the skins of two filled rings so that the rim of a disc across the second one comes to the line that goes $p$ times along the first one and $q$ times round it. The space depends only on $p$ and $q$. It is called the *lens space* $L(p, q)$.
:::

:::note
*The name.* One can also make $L(p, q)$ from a single solid body with the shape of a lens. Its upper face is glued to its lower one after a turn by $q/p$ of a full round.
:::

## Three things one can do

Let $p = 5$. The numbers $q = 1, 2, 3, 4, 6, 7, \dots$ are possible, and negative ones too. Are these all different spaces?

::live top-lens/skin

Whoever wants the same space for another number has to move something without tearing it.

*Twist.* Cut the first ring open at a disc, turn one end once round, and close it again. The point $(u, v)$ goes to $(uv, v)$. This is a map of the whole filled ring onto itself, not of the skin only. Each time that the line goes along the ring it now makes one more turn round the tyre. So $q$ becomes $q + p$. Only the remainder of $q$ modulo $p$ matters.

*Look in a mirror.* Send $(u, v)$ to $(\overline u, v)$. Now $q$ becomes $-q$.

*Exchange the rings.* Nobody said which of the two rings is the first. Seen from the other one, the line has other numbers. How often it goes along the ring stays the same. But what becomes of $q$?

To see this, it would be good to have both rings before one's eyes in the same way. There is such a picture, and in it the space suddenly looks quite different.

::drills lines

## A sphere that is turned

Take pairs $(z, w)$ of complex numbers with $|z|^2 + |w|^2 = 1$. They form the sphere $S^3$, the border of a ball in a space of four dimensions. It too consists of [two filled rings][^sphere]. One is the part with $|z| \le |w|$. There $w$ is never $0$, so it has a direction $v = w/|w|$, and $u = z/|w|$ is a point of the disc. The other one is the part with $|z| \ge |w|$, with the roles exchanged.

[^sphere]: ![sphere]
  Each point of the quarter circle stands for a whole surface, on which $z$ and $w$ can still have any direction. Halfway lies the common skin.

Let $\zeta = e^{2\pi i/p}$, a $p$-th of a full turn. Now turn both coordinates at once, the first by one $p$-th and the second by $q$ of them:

$$g(z, w) = (\zeta z,\ \zeta^q w) .$$

After $p$ steps every point is back, and before that none is, because $p$ and $q$ have no common divisor. So the points of the sphere form *orbits* of $p$ points each. Now regard every orbit as a single point.

:::atom top.lens.space | Lens spaces as spaces of orbits
Let $p \ge 1$, and let $q$ have no common divisor with $p$ greater than $1$. If one regards two points of $S^3$ as the same whenever a power of $g(z, w) = (\zeta z, \zeta^q w)$ carries one to the other, one gets the lens space $L(p, q)$.
:::

Why should this be the same as two rings and a line? Each of the two filled rings is carried to itself by $g$. What becomes of it if one identifies the points of each orbit is a filled ring again, only shorter: it is a $p$-th of the old one, whose ends are glued after a turn. So we have two filled rings with a common skin, and we need only follow one rim.

:::pause
In the ring with $|z| \le |w|$ let $s$ be a number with $sq \equiv 1$ modulo $p$. Show that $u v^{-s}$ and $v^p$ do not change under $g$. They are coordinates on the new, shorter ring. Now take the rim $z = \frac{1}{\sqrt2}$, $w = \frac{e^{i\theta}}{\sqrt2}$ of a disc across the other ring. Which line does it make in these coordinates?
+++
Under $g$ the point $u$ becomes $\zeta u$, since $u = z/|w|$, and $v$ becomes $\zeta^q v$. So $u v^{-s}$ becomes $\zeta \cdot \zeta^{-qs} u v^{-s} = u v^{-s}$, and $v^p$ becomes $\zeta^{pq} v^p = v^p$.

On the rim $u = 1$ and $v = e^{i\theta}$. So its points are $(e^{-is\theta}, e^{ip\theta})$. This line goes $p$ times along and $-s$ times round.
:::

So the space of orbits belongs to the line with the numbers $p$ and $-s$, where $s$ is the reciprocal of $q$ modulo $p$. For the names to agree, $q$ and $-s$ must give the same space. This is just the question about the exchange, and now it is easy. The two rings are the parts where $z$ or $w$ is small. To exchange them, *exchange $z$ and $w$*.

:::pause
Let $qr \equiv 1$ modulo $p$. Show that the exchange $(z, w) \mapsto (w, z)$ carries the orbits of $g(z, w) = (\zeta z, \zeta^q w)$ to those of $(z, w) \mapsto (\zeta z, \zeta^r w)$.
+++
The orbits of $g$ are also the orbits of $g^r$, since $r$ has no common divisor with $p$ and so every power of $g$ is a power of $g^r$. Now $g^r(z, w) = (\zeta^r z, \zeta^{qr} w) = (\zeta^r z, \zeta w)$. After the exchange the first coordinate is turned by $\zeta$ and the second one by $\zeta^r$.
:::

:::atom top.lens.same | Different numbers, the same space
If $q^\prime \equiv \pm q$ or $qq^\prime \equiv \pm 1$ modulo $p$, then $L(p, q)$ and $L(p, q^\prime)$ are [homeomorphic][^homeo].
:::

[^homeo]: There is a bijection between them that is continuous in both directions. So as far as nearness is concerned, they are one space.

## Families

For $p = 5$ the reciprocal of $2$ is $3$, for $2 \cdot 3 = 6$, and $-2$ is $3$ as well. So $2$ and $3$ give one space. And $1$ and $4 = -1$ give one space. Out of the infinitely many numbers there are left two [families][^families], $\lbrace 1, 4 \rbrace$ and $\lbrace 2, 3 \rbrace$.

[^families]: ![families]
  Lines join numbers with $q + r = 5$ and $q + r = 7$, dashed ones those with $qr \equiv \pm 1$. For $5$ and for $7$ there are two families.

::live top-lens/clock show=same

For $p = 7$ there are two families, for $p = 8$ too, and for $p = 13$ there are four. A family has at most four members, so with a large prime number $p$ there must be many of them.

::drills families

:::recall guess
Your guess about what one has to know. What would you say now?
:::

## Two families, or two spaces?

Our three movements put $1$ and $2$ into different families for $p = 5$. But perhaps there is a fourth movement that nobody has thought of. To show that two spaces are *different*, it is not enough to have failed with all attempts to make them equal. One needs something that can be computed for each of them and that comes out differently.

The best known quantity of this kind is the [group of the loops][^loops]. Let us try it. A loop in $L(p, q)$ is a way that comes back to its beginning. If one follows it on the sphere above, it goes from a point $x$ to a point of the same orbit, so to $g^j x$ for some $j$. If $j = 0$, it is a loop on the sphere too. And there [each loop can be contracted](/atom/top.loops.sphere).

[^loops]: Loops with a fixed beginning, where two count as equal if one can be deformed into the other. They are multiplied by going round one after the other. It is called the *fundamental group*.

:::atom top.lens.group | The group of the loops
The loops in $L(p, q)$, up to deformation, form a cyclic group with $p$ elements. The number of steps $j$ modulo $p$ tells which one a loop is. The space is compact and connected, and near each point it looks like the ordinary space of three dimensions.
:::

So $p$ can be read off from the space. If $p$ is different, the space is different. But $q$ does not occur. For $q = 1$ and for $q = 2$ the group is the same, and so are the sphere above and the number of points in an orbit. From near by both look like the space in which we live, and going round in loops one cannot tell them apart.

What else could one look at? The answer begins with a [question about zeros](/read/dev.top.lens.equivariant.zeros-in-fives) that seems to have nothing to do with it.

:::write whole-proof proof | Reflect and exchange, from memory
Let $q$ have no common divisor with $p$, and let $qr \equiv -1$ modulo $p$. Prove with the sphere $S^3$ that $L(p, q)$ and $L(p, r)$ are homeomorphic.
+++ hint
If a homeomorphism of the sphere carries the orbits of one turn to the orbits of the other, what does it do with the spaces of orbits?
+++ hint
Do it in two steps. First replace $q$ by $-q$.
+++
Suppose that a homeomorphism $h$ of $S^3$ carries the orbits of $g$ exactly to the orbits of $g^\prime$. Then it gives a bijection of the two spaces of orbits. It is continuous in both directions, because a set of orbits is open exactly if the points in these orbits form an open set, and $h$ and $h^{-1}$ keep open sets.

First let $h(z, w) = (z, \overline w)$. It carries $(\zeta z, \zeta^q w)$ to $(\zeta z, \zeta^{-q} \overline w)$. So it carries the orbits for $q$ to those for $-q$, and $L(p, q)$ and $L(p, -q)$ are homeomorphic.

Now $(-q) r \equiv 1$. Let $g(z, w) = (\zeta z, \zeta^{-q} w)$. Since $r$ has no common divisor with $p$, the orbits of $g$ are those of $g^r(z, w) = (\zeta^r z, \zeta w)$. The map $h(z, w) = (w, z)$ carries them to the orbits of $(z, w) \mapsto (\zeta z, \zeta^r w)$. So $L(p, -q)$ and $L(p, r)$ are homeomorphic, and hence $L(p, q)$ and $L(p, r)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To glue something complicated, do it in steps, and ask at each step how much freedom is left. A ball leaves none.
- If a movement of the skin can be continued into the filled ring, it does not change the space.
- The same space can be seen in two ways, glued from parts and as a space of orbits. What is hard in one picture can be easy in the other.
- That nobody finds a map between two spaces is not a proof that there is none.
:::

## Problems

:::write zero-along proof | Not along at all
Glue the skins of two filled rings so that each rim across the second ring comes to a rim across the first one. So the line goes $0$ times along and once round. Which space is this?
+++ hint
Look at a single direction $v$ along the ring. What lies there?
+++
One may choose the gluing that joins the point $(u, v)$ of the one skin to the point $(u, v)$ of the other, since only the line matters. For each $v$ there are two discs with the same rim, and together they make a sphere. So one gets a sphere for every point of a circle, the product $S^2 \times S^1$.
:::

:::write once-along proof | Once along
Show that $L(1, q)$ is the sphere $S^3$ for every $q$. Then find the numbers of the line on the skin that the two filled rings $|z| \le |w|$ and $|z| \ge |w|$ of $S^3$ have in common.
+++ hint
What does $g$ do if $p = 1$?
+++
For $p = 1$ we have $\zeta = 1$, so $g$ moves nothing, and each orbit is one point.

A disc across the second ring has a fixed $z$-direction, and on its rim $w$ goes once round. In the first ring $w$ gives the direction along the ring, and $z$ the direction round the tyre. So the line goes once along and $0$ times round, $p = 1$ and $q = 0$.
:::
