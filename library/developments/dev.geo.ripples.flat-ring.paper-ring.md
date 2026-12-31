---
id: dev.geo.ripples.flat-ring.paper-ring
title: Can a flat sheet be a ring?
status: draft
commission: the reading "can-sheet-be-ring" of the inquiry "rippled" in docs/proposals/levels
mathematics: dev.geo.ripples.flat-ring.paper-ring/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

In some old video games a ship that leaves the screen on the right comes back on the left, and a ship that leaves at the top comes back at the bottom. The screen is a square, but the ship lives on a ring: glue the right side to the left side, and you have a tube. Glue the two ends of the tube, and you have a tyre.

The pilot never notices a tyre. For the pilot everything is flat. Each triangle has $180^\circ$, and a round trip straight ahead, parallel to a side, always has the length $1$, the side of the square, whether it starts in the middle of the screen or near the edge.

Can this world be built in our space, as a surface on which each path has just the length that it has on the screen?

:::write guess line
What do you think: can the sheet be made into a ring in space without stretching or squeezing it anywhere? Say what stands in the way, or how it could go.
:::

## The tube will not bend

The first half is easy. Paper can be rolled. The tube has the same lengths as the sheet, since a rolled line is as long as it was before.

Now bend the tube until its ends meet. The lines along the tube become circles around the hole. On the sheet all of them have the same length. But [on a round tyre][^tyre] the circle at the outside is longer than the one at the inside.

[^tyre]: ![tyre]
  A tyre from above. If the hole and the tube have their middles at the distance $R$ and the tube has the radius $a$, the outer circle is longer than the inner one by $2\pi(R + a) - 2\pi(R - a) = 4\pi a$.

Perhaps the tyre need not be round. One could press it flat, twist it, or give it any other shape. But as long as the surface is smooth, there is one place that gives it away. Put a large ball around the ring and let it shrink until it touches. At this point the ring lies [inside the ball][^ball] and is bent at least as much as the ball, in every direction. And Gauss found that this kind of bending, the product of the strongest and the weakest, can be [computed from lengths inside the surface](/atom/geo.surfaces.egregium). For lengths as on a flat sheet it is $0$.

[^ball]: ![ball]
  At the farthest point from the middle a closed surface is bent like a ball. [A closed surface bends somewhere like a sphere](/atom/geo.surfaces.compact)

:::atom geo.ripples.no-smooth | No smooth ring is flat
Let a ring in space be given by a map with continuous partial derivatives up to the third order, and let it have no crossings. Then it does not have the lengths of the sheet.
:::

So the answer seems to be no. But look at what the proof needs. To compute how a surface bends one has to differentiate twice, and to compute it from lengths once more. To speak of the *length* of a path one derivative is enough.

:::pause
What does a ring in space look like if only the first derivative is asked for, and it is to be continuous?
+++
At every point it has a tangent plane, and the plane turns without jumps when one walks along. So there are no folds and no corners. But the plane may turn so restlessly that one cannot say how fast.
:::

This is the question that is left. Let $F$ be a map from the plane to space with a continuous derivative, with $F(x + z) = F(x)$ for all pairs $z$ of whole numbers, so that opposite sides of the square come together. Let $F_u$ and $F_v$ be its two partial derivatives. The lengths are right exactly if at every point
$$|F_u| = 1,\qquad |F_v| = 1,\qquad \langle F_u, F_v \rangle = 0.$$

## A wire that is too short

A surface that is too long somewhere is hard to repair. One that is too *short* everywhere is better, for a wire that is too short can be given more length without going anywhere else. Let it ripple.

Take a round wire. It is to become twice as long, and no point may move far. Do not look for the new curve. Look for its velocity. The old velocity is an arrow that turns once around. The new one must be twice as long at every moment. If it pointed in the old direction, the wire would run away. So let it swing, to the left and to the right of the old direction, [so far that its mean is the old arrow][^swing].

[^swing]: ![swing]
  The old velocity, and the outermost positions of the new one, which is twice as long. In the mean the new one does what the old one did.

If the new velocity is $r$ times as long and swings by the angle $\theta = \alpha \cos 2\pi s$, where $s$ grows by $1$ in each swing, then its mean points in the old direction, because left and right cancel. It has the right length if
$$r \int_0^1 \cos(\alpha \cos 2\pi s)\, ds = 1.$$
For $\alpha = 0$ the integral is $1$. While $\alpha$ grows to $180^\circ$, it falls steadily and becomes negative. So for each $r > 1$ there is [exactly one width][^width] $\alpha$ below $180^\circ$ that fits.

[^width]: For $r = 2$ it is about $87^\circ$. The integral is a famous function of $\alpha$, the first of Bessel's. [How far a direction must swing](/atom/geo.ripples.swing)

::live geo-ripples/wire

After each swing the new wire is back where the old one is, up to a small error. So with more ripples it stays nearer. With enough of them nobody could tell the two apart by looking. But the *direction* of the wire does not come nearer to the old one at all. It swings as far as ever, only faster.

:::atom geo.ripples.longer-curve | Ripples make a curve longer
Let $\gamma$ be a smooth closed curve in the plane whose velocity is never $0$, and let $\sigma$ be a smooth speed that is greater than $|\gamma'|$ everywhere and has the same period. As near to $\gamma$ as one likes there is a smooth closed curve $\tilde\gamma$ whose speed differs from $\sigma$ as little as one likes, and
$$|\tilde\gamma' - \gamma'| \le \sqrt 6\,\sqrt{\sigma^2 - |\gamma'|^2} + \varepsilon$$
for any $\varepsilon > 0$ that was chosen before.
:::

The last line bounds the change of the velocity. It has a *root* in it. Apart from $\varepsilon$, a gain of $1$ in the square of the speed costs at most $2.5$ in the velocity, and a gain of $\frac1{100}$ at most a tenth of that. Keep this in mind. It looks like a detail, and the whole construction hangs on it.

::drills swing

## Ripples on a tyre

Now take a small round tyre, so small that it is too short in all directions. In the plane the velocity swung to the left and to the right. On a surface it can swing up and down, in the plane of a tangent direction and the normal.

Choose a pair of whole numbers $p = (p_1, p_2)$ and let the ripples follow one another in the direction $p$: the phase of the swing at the point $x$ of the square is $N\,p \cdot x$, with a large whole number $N$. Lines on which $p \cdot x$ does not change run along the crests, and their lengths hardly change. All others go up and down.

:::pause
Why must $p_1$ and $p_2$ be whole numbers?
+++
The ripples have to [fit together where the sides are glued][^fit]. If one walks once around the hole or once around the tube, $p \cdot x$ grows by $p_1$ or $p_2$. The phase must then have grown by a whole number, and it does so for each $N$ exactly if $p_1$ and $p_2$ are whole.
:::

[^fit]: ![fit]
  Crests for $p = (1, 2)$. What leaves on the right comes in on the left.

:::atom geo.ripples.ripple | One set of ripples on a ring
Let a smooth ring have independent partial derivatives everywhere, let $p \ne 0$ be a pair of whole numbers, and let $\rho$ be a smooth positive function on the square that fits together at the sides. As near to the ring as one likes there is another smooth one, on which the square of the length of a small arrow $w$ has grown by
$$\rho\,(p \cdot w)^2,$$
up to an error as small as one likes. The derivative has changed by at most $3\sqrt\rho\,|p|$, up to such an error.
:::

The root is there again. And there is something new: the ripples act in *one* direction. They lengthen $w$ according to $p \cdot w$, and one can choose at each point how strongly.

::live geo-ripples/ring

## What is missing, and in which directions

At each point of the tyre something is missing. For the arrow $w = (w_1, w_2)$ it is
$$\begin{gathered}|w|^2 - |w_1 F_u + w_2 F_v|^2\\= a\,w_1^2 + 2b\,w_1 w_2 + d\,w_2^2\end{gathered}$$
with three numbers $a, b, d$ that depend on the point. If the tyre is tiny, almost everything is missing, and these numbers are nearly $1, 0, 1$. Ripples can supply $\rho\,(p \cdot w)^2$ with $\rho > 0$. So one has to write what is missing as a sum of such squares.

The first idea is $w_1^2 + w_2^2$, ripples across the two sides. For $1, 0, 1$ this is right. But as soon as $b \ne 0$, one needs a third square, and there is a trap.

:::pause no
Are the three directions $(1, 0)$, $(0, 1)$ and $(1, 1)$ enough for all $a, b, d$ near $1, 0, 1$?
+++
Comparing coefficients gives
$$\begin{gathered}a\,w_1^2 + 2b\,w_1w_2 + d\,w_2^2\\= (a - b)\,w_1^2 + (d - b)\,w_2^2 + b\,(w_1 + w_2)^2.\end{gathered}$$
There is no other way. If $b$ is a little below $0$, the last coefficient is negative. Ripples can only add length, so this is of no use.
:::

One needs three directions for which $w_1^2 + w_2^2$ has three *positive* coefficients. Then there is room on all sides. [These three will do][^three].

[^three]: ![three]
  The crests for $(1, 0)$, $(1, 2)$ and $(1, -2)$.

:::atom geo.ripples.three-directions | Three directions for what is missing
For all real $a, b, d$
$$\begin{aligned}a\,w_1^2 + 2b\,w_1w_2 + d\,w_2^2 ={}&\bigl(a - \tfrac d4\bigr)\,w_1^2\\&+ \bigl(\tfrac d8 + \tfrac b4\bigr)(w_1 + 2w_2)^2\\&+ \bigl(\tfrac d8 - \tfrac b4\bigr)(w_1 - 2w_2)^2.\end{aligned}$$
If $a, b, d$ differ from $1, 0, 1$ by at most $\frac14$ each, the three coefficients are positive.
:::

So three sets of ripples, one after the other and each much finer than the last, give the tyre nearly the lengths of the sheet.

::drills missing

## Never quite enough

Nearly is not enough. After three sets of ripples a small error is left. At some points the ring may now be a little too short, and at others a little too *long*. Then ripples cannot help any more.

So do not ask for everything at once. Give the ring in each round only a fixed share of what is missing, say a tenth, and leave nine tenths open. The error can be made as small as one likes by taking many ripples, so make it tiny compared with what is still missing. Then the ring is still too short everywhere, by nearly the same pattern as before, only nine tenths as much. And the same three directions serve again, round after round.

After $k$ rounds about $q^k$ of the first amount is missing, with $q = \frac9{10}$. This tends to $0$. But do the rings tend to anything? Their points do, since each round may move them as little as one likes. For the lengths one needs the derivatives. In each round the direction swings again, on finer and finer ripples. If it swung each time by the same angle, the derivatives could not converge.

:::pause
How large are the swings in round $k$? Do the derivatives converge?
+++
What is added in round $k$ is at most a constant times $q^k$. So the derivative changes by at most a constant times its root, $q^{k/2}$. These numbers are again [a geometric series][^root], and their sum is finite. So the derivatives converge, at the same pace everywhere, and the limit has a continuous derivative.
:::

[^root]: ![root]
  What is missing after each round, and its root, for $q = \frac12$. The roots fall more slowly, but they fall, and they have a finite sum.

That is why the root matters. The ripples of the late rounds are countless, but they are very low, and even their slopes are small.

Together the changes of the derivative are finite, and the lengths of the limit are the limits of the lengths. Nothing is missing any more, not nearly nothing.

:::pause
The limit has a tangent plane everywhere. Why does the theorem on smooth rings not apply to it?
+++
Finer ripples mean faster turning. The first derivatives change less and less from round to round, but nothing keeps the second ones bounded, and nothing in the construction says that the limit has any. And if the limit had continuous derivatives up to the third order, the theorem would give a contradiction. So it cannot have them.
:::

::drills rounds

## Why it does not cross itself

One more thing could go wrong. A ring that ripples could touch itself, and then it would not be a ring.

Two points that are to meet are either near to each other on the square or far apart. Near points are kept apart by the derivative: if it stretches each arrow by at least a certain factor, and it changes by at most a third of this factor, then between near points there is still a distance. So the rounds must be small, and that can be had. Take a smaller share than a tenth. If the share is $1 - q$, the derivative changes in each round by at most a constant times $\sqrt{1 - q}$. The root again!

Far points had some distance before, and each round moves the points by as little as one likes. In the limit one compares with a late round, after which the derivative and the points change very little in all.

:::atom geo.ripples.no-crossing | Small changes make no crossings
Let $F$ be a ring without crossings whose derivative stretches each arrow at least by the factor $3m > 0$. Then there is $\nu > 0$ such that no ring $G$ has crossings whose derivative differs from that of $F$ by at most $m$, and whose points differ from those of $F$ by at most $\nu$.
:::

:::atom geo.ripples.flat-ring | There is a flat ring in space
In every ball, however small, there is a ring without crossings that has the lengths of the square sheet with side $1$. It has a tangent plane at every point, and the plane turns without jumps.
:::

:::recall guess
This is what you wrote at the beginning. What stood in the way was real, but it stands in the way of smooth surfaces only.
:::

In every ball! The sheet with side $1$ becomes a ring that fits into a thimble. Nothing is folded and nothing is stretched, and [each path on it][^history] is as long as on the screen.

[^history]: John Nash proved in 1954 that lengths can be kept in this way if there are two dimensions to spare, and Nicolaas Kuiper in 1955 that one is enough. In 2012 Vincent Borrelli, Saïd Jabrane, Francis Lazarus and Boris Thibert [computed a picture of such a ring](https://pmc.ncbi.nlm.nih.gov/articles/PMC3358891). For the first four sets they used 12, 80, 500 and 9,000 ripples.

That the wanted lengths are those of a flat sheet was used in one place only, for the choice of the three directions. All else rests on the first ring being too short. So one may prescribe other lengths as well.

:::atom geo.ripples.prescribed | Rings with prescribed lengths
Prescribe at each point of the square the squares of the lengths of the arrows $w$, in the form $a\,w_1^2 + 2b\,w_1w_2 + d\,w_2^2$, positive for $w \ne 0$. Let $a, b, d$ change smoothly and fit together at the sides. If a smooth ring without crossings, with independent partial derivatives, is too short for this everywhere, then as near to it as one likes there is a ring without crossings with a continuous derivative that has exactly the prescribed lengths.
:::

For other lengths these three directions need not suffice, but [finitely many always do](/atom/geo.ripples.many-directions).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Lengths need one derivative, and bending needs two. What is impossible for smooth surfaces can be possible for surfaces that only have a tangent plane.
- To add length without moving, let the direction swing so that its mean stays the same. Finer ripples bring the points nearer to the old ones, but they do not make the swing smaller.
- What can only be added must never be added too much. Give a share, and keep the error small compared with what is left.
- To add an amount to the squares of lengths by ripples, change the derivative by at most a constant times its root. Shares that fall like a geometric series have roots that do the same.
:::

:::write lengths-converge proof | When lengths follow the points
(a) Let $\gamma_1, \gamma_2, \ldots$ be curves $[0, 1] \to \mathbb R^2$ with continuous derivatives, and suppose that $\gamma_n \to \gamma$ and $\gamma_n' \to \delta$, both uniformly. Prove that $\gamma$ has a continuous derivative and that the lengths of the $\gamma_n$ tend to the length of $\gamma$.

(b) Show by an example that uniform convergence $\gamma_n \to \gamma$ alone is not enough, even if $\gamma$ is a circle.
+++ hint
For (a) write $\gamma_n(t) = \gamma_n(0) + \int_0^t \gamma_n'(s)\,ds$.
+++ hint
For (b) use ripples. How long are the rippled circles, and where do they go?
+++
(a) As a uniform limit of continuous functions $\delta$ is continuous. For each $t$
$$\gamma_n(t) = \gamma_n(0) + \int_0^t \gamma_n'(s)\,ds.$$
Let $n \to \infty$. The derivatives converge uniformly, so the integrals converge, and $\gamma(t) = \gamma(0) + \int_0^t \delta(s)\,ds$. Hence $\gamma' = \delta$. The difference of the lengths is
$$\begin{gathered}\Bigl|\int_0^1 |\gamma_n'(s)|\,ds - \int_0^1 |\gamma'(s)|\,ds\Bigr|\\\le \int_0^1 |\gamma_n'(s) - \gamma'(s)|\,ds,\end{gathered}$$
and this is at most the greatest value of $|\gamma_n' - \gamma'|$, which tends to $0$.

(b) Let $\gamma$ be the circle of radius $1$, and let $\gamma_n$ be a rippled circle that has at most the distance $\frac1n$ from it at each time and whose speed differs from $4\pi$ by at most $\frac1n$. There is one, since ripples can bring any greater speed about. Then $\gamma_n \to \gamma$ uniformly, but the lengths tend to $4\pi$, and the circle has the length $2\pi$.
:::

## Problems

::problem x.geo.ripples.twice-as-long

::problem x.geo.ripples.slanted
