---
id: dev.top.turns.moebius-rim.which-strip
title: What does a loop not notice?
status: draft
commission: the reading "what-loops-not-notice" of the inquiry "loops-first" in docs/proposals/levels
mathematics: dev.top.turns.moebius-rim.which-strip/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Two strips of paper are given. One is glued to a ring. The other one is glued [with a half twist][^glue], to a Möbius band. You know that the ring has two rims and the twisted band only one.

[^glue]: ![glue]
  Glue the left side to the right side, so that the arrows fit. The upper rim goes on as the lower one.

Now you are not allowed to look at them. You are told two things about each strip:

- the group of its loops, up to deformation,
- which element of this group a loop is that runs exactly once around one rim, in one of the two directions.

:::write guess line | Which strip is it?
Which of the two pieces of information tells you whether the strip is twisted?
:::

## Pull the space together

First the groups. Must one start again for each new space? One can deform not only a loop, but the *space*.

Take the ring of all complex numbers $z$ with $1 \le |z| \le 2$. Move each point straight inwards until it reaches the circle $|z| = 1$. The points of this circle stay where they are.

:::atom top.homotopy.deformation-retract | Pulling a space to a part
Let $A$ be a part of a space $X$. A *retraction* of $X$ onto $A$ is a continuous map $r$ from $X$ to $A$ with $r(a) = a$ for all $a \in A$. If there is one, $A$ is a *retract* of $X$.

$A$ is a *deformation retract* of $X$ if there is a continuous map $H$ from $X \times [0, 1]$ to $X$ with $H(x, 0) = x$, $H(x, 1) \in A$ and $H(a, t) = a$, for all $x \in X$, $a \in A$ and $t$.
:::

A retraction says only where each point arrives. A deformation says how it gets there, and all points must move together. *The two are not the same.* Let $X$ have two points, each open by itself, and let $A$ be one of them. Sending both to it is a retraction. But the other point cannot move there continuously.

:::atom top.homotopy.false-retract | Not true
"Every retract is a deformation retract."
:::

:::pause
The plane without the point $0$ and the plane without two points. Which of the two can be pulled to a circle around $0$? Which figure would you choose for the other?
+++
The plane without $0$ can be pulled to the circle $|z| = 1$: move each $z$ along its ray, by $(1 - t) z + t \frac z{|z|}$. This is never $0$. The plane without two points can be pulled to a figure eight, with one hole in each half, [and this takes a little more care][^eight]. That it cannot be pulled to a circle we shall see below.
:::

[^eight]: ![eight]
  Let the missing points be $(1, 0)$ and $(-1, 0)$, and the circles of radius $1$ around them. First move each point $(x, y)$ straight up or down to the nearest height between $-h$ and $h$, with $h = \sqrt{2d - d^2}$ and $d = \min(1, |x|)$. Points in the circles and on them stay. The line $x = 0$ goes to the point where the circles touch, and no point crosses a hole. Then move each point radially to the circle on its side.

::drills pull-together

## The loops do not notice

While the space moves, each loop in it moves too. So one expects that the group stays the same. One thing needs care: *the base point may move as well.*

Let $f$ and $g$ be two continuous maps from $X$ to $Y$ and $H$ a homotopy from $f$ to $g$. Take a loop $\alpha$ at $a$ in $X$. Then $H(\alpha(s), t)$ is a map [from a square][^square]. Below is the loop $f \circ \alpha$, and above is $g \circ \alpha$. On the left and on the right the same path $\gamma(t) = H(a, t)$ goes up. In a square one can deform the way "below and then up" into the way "up and then above". So
$$[g \circ \alpha] = [\overline\gamma \cdot (f \circ \alpha) \cdot \gamma].$$

[^square]: ![square]
  Two ways through the square from corner to corner. The images of both are homotopic with fixed ends.

This means that $g_*$ is $f_*$ followed by [the change of the base point](/read/dev.top.loops.group.forget-the-timetable) along $\gamma$. This change is an isomorphism. So $g_*$ is an isomorphism exactly when $f_*$ is one.

:::atom top.homotopy.equivalence | Equal up to deformation
A continuous map $f$ from $X$ to $Y$ is a *homotopy equivalence* if there is a continuous map $g$ from $Y$ to $X$ such that $g \circ f$ can be deformed into the identity of $X$, and $f \circ g$ into the identity of $Y$.
:::

If $A$ is a deformation retract of $X$, the inclusion of $A$ in $X$ is a homotopy equivalence. The retraction is its partner.

:::atom top.turns.homotopy-invariance | The group does not change
If $f$ is a homotopy equivalence from $X$ to $Y$, then $f_*$ is an isomorphism from $\pi_1(X, a)$ to $\pi_1(Y, f(a))$, for each point $a$ of $X$.
:::

Now the plane without two points. For each loop count the turns around the one point and around the other. This gives a homomorphism from the group to $\mathbb Z \times \mathbb Z$. A small circle around the first point, with a way out and back, gives $(1, 0)$, and one around the second gives $(0, 1)$. So every pair occurs. If the space could be pulled to a circle, its group would consist of the multiples of one element, and so would $\mathbb Z \times \mathbb Z$. But the multiples of one pair do not contain both $(1, 0)$ and $(0, 1)$.

:::pause
Let $g$ be the partner of $f$. What do we know about $g_* \circ f_*$, and why is this alone not enough to conclude that $f_*$ is an isomorphism?
+++
$g \circ f$ is homotopic to the identity. So $g_* \circ f_*$ is a change of the base point, and this is bijective. It follows that $f_*$ is injective and $g_*$ is surjective. More does not follow. For example, let $f$ put a single point into the circle, and let $g$ send the whole circle to this point. Then $g \circ f$ is the identity, but $f_*$ does not reach the loops with a number of turns other than $0$. For a homotopy equivalence we also know the other order. So look at $f_* \circ g_*$, with $f_*$ at the point $g(f(a))$. It is bijective too, so $g_*$ is also injective. Then $g_*$ is bijective, and so is the first $f_*$.
:::

## Both strips have the same group

The ring can be pulled to a circle. And the twisted band? Describe it by a rectangle with the points $[x, y]$, where $0 \le x \le 1$ and $-1 \le y \le 1$, and glue $[0, y]$ to $[1, -y]$. Let every point move straight to the middle line, by $[x, y] \mapsto [x, (1 - t) y]$. *This fits with the gluing*, for glued points stay glued. [It is also continuous in the point and the time together.][^glued] The middle line is closed to a circle. So the Möbius band can be pulled to its middle circle.

[^glued]: Let $q$ be the map from the rectangle to the band $M$. The continuous map $(x, y) \mapsto (e^{2 \pi i x}, \, y e^{\pi i x})$ takes equal values exactly at glued points. As the rectangle is compact, $M$ is homeomorphic to its image, a part of $\mathbb C^2$. So $(x, y, t) \mapsto (q(x, y), t)$ is a continuous map from a compact space onto a Hausdorff space. It sends closed sets to closed sets. Hence a map on $M \times [0, 1]$ is continuous if it becomes continuous on the rectangle times $[0, 1]$, and $(x, y, t) \mapsto q(x, (1 - t) y)$ is.

Both groups are isomorphic to the group of the whole numbers. *The loops do not notice the twist.*

:::pause
Does it follow that loops are of no use for telling the two strips apart?
+++
No. We have compared only the groups. We have not asked where a given loop lies in the group.
:::

## Where is the rim?

Run along a rim of the ring. After one round you are back. Pulled to the middle, this loop makes one turn, forwards or backwards. So it is $1$ or $-1$ in the group.

Now run along the rim of the twisted band. After one turn around the middle you are not back. You are across the strip from the place where you began. Only after *two* turns you are home, and have run once around the rim. Pulled to the middle, the loop goes twice around. It is $2$ or $-2$.

::live top-loops/strip

*This tells the strips apart.* The rim generates the group of the ring, and it does not generate the group of the band. For this one need not know which direction counts as positive.

:::atom top.turns.moebius-rim | The rim of the twisted band
The middle circle is a deformation retract of the Möbius band, and the group of the band is that of the whole numbers. The rim is a circle that runs, up to deformation, twice around the middle circle. The rim is not a retract of the band.
:::

The last sentence is new. *Why can the band not be pulled to its rim?* Suppose that $r$ is a retraction. Then follow the rim, which is a circle, by $r$. Nothing happens, so this map of the circle turns once. But in the band the rim can be deformed into the middle circle, run through twice. Follow this by $r$. Whatever $r$ does with the middle circle, say it turns $k$ times, *twice* this is $2k$. A deformation does not change the number of turns. So $1 = 2k$.

*An odd number is not even.* This is the whole proof.

:::note
*Not everything is told.* A strip with three half twists has a rim that also runs twice around. As spaces both are the same. The difference is how they lie in space. Let both be narrow and wound around the same circle. The direction across the strip turns by half a turn for each half twist. So during the two rounds of the rim it makes one full turn in the first strip, and three in the second.
:::

:::recall guess
The group alone does not tell, for both strips have the same. The rim does. Along the ring it goes once around, and along the twisted strip twice.
:::

::drills where-does-it-lie

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a space $X$ can be pulled together to a part $A$, and $r$ says where each point arrives, then $r_*$ is an isomorphism from $\pi_1(X, x)$ to $\pi_1(A, r(x))$, for each point $x$ of $X$.
- During a deformation of the space the base point may move. Then one has to add a change of the base point, and this is an isomorphism.
- Ring and Möbius band have the same group. So the group alone does not see the twist.
- But the rim of the ring is a generator, and the rim of the band is twice a generator. It matters where a loop lies in the group.
- Let a part be a retract. If the class of a loop in the part is $n$ times some class in the whole space, it is also $n$ times some class in the part: follow by the retraction.
:::

## Problems

:::write torus-curves proof | Curves on a tyre
Let $T = S^1 \times S^1$ be the torus, with $S^1$ the circle $|z| = 1$. You may use that loops in a product consist of a loop in each factor, so that the group of $T$ is $\mathbb Z \times \mathbb Z$, the two numbers of turns.

(a) Let $p$ and $q$ be whole numbers without a common divisor greater than $1$. Show that $z \mapsto (z^p, z^q)$ is a homeomorphism from the circle to a part $C$ of $T$, and that $C$ is a retract of $T$.

(b) Let $K$ be a small circle on $T$ that can be pulled together to a point within $T$. Show that $K$ is not a retract of $T$.

(c) Show that $C$ is not a deformation retract of $T$.
+++ hint
There are whole numbers $u$ and $v$ with $up + vq = 1$. What is $x^u y^v$ at the point $(z^p, z^q)$?
+++
(a) Let $w(x, y) = x^u y^v$. This is a continuous map from $T$ to the circle, and $w(z^p, z^q) = z^{up + vq} = z$. So $z \mapsto (z^p, z^q)$ has a continuous inverse on $C$. The map $r(x, y) = (w^p, w^q)$ with $w = w(x, y)$ is continuous with values in $C$. At the point $(z^p, z^q)$ of $C$ one has $w = z$, so $r$ leaves it where it is.

(b) Let $k$ be a homeomorphism from the circle to $K$, and suppose that $r$ is a retraction of $T$ onto $K$. Then $k^{-1} \circ r \circ k$ is the identity of the circle, with degree $1$. In $T$ the map $k$ can be deformed into a constant map. So $k^{-1} \circ r \circ k$ can be deformed into a constant map too, and has degree $0$. This is a contradiction.

(c) Otherwise the groups of $C$ and of $T$ would be isomorphic. The first one is $\mathbb Z$, generated by one element. In $\mathbb Z \times \mathbb Z$ the multiples of one element $(k, l)$ do not contain both $(1, 0)$ and $(0, 1)$. So it is not generated by one element.
:::

:::write memory proof | From memory
The Möbius band $M$ consists of the points $[x, y]$ with $0 \le x \le 1$ and $-1 \le y \le 1$, where $[0, y] = [1, -y]$. Prove that there is no continuous map $r$ from $M$ to its rim that leaves the points of the rim where they are.
+++ hint
Follow the rim by $r$, before and after it is pulled to the middle.
+++
Let $e(s) = \cos 2 \pi s + i \sin 2 \pi s$. The rim is a circle: let $\rho(e(s)) = [2s, 1]$ for $s \le \frac12$ and $\rho(e(s)) = [2s - 1, -1]$ for $s \ge \frac12$. Both formulas agree at $s = \frac12$, for $[1, 1] = [0, -1]$, and at the ends, for $[1, -1] = [0, 1]$. So $\rho$ is a continuous bijection from the circle to the rim, and a homeomorphism.

The maps $[x, y] \mapsto [x, (1 - t) y]$ are well defined. They are continuous in the point and in $t$ together, since $M$ can be seen as a compact part of $\mathbb C^2$ by $[x, y] \mapsto (e^{2 \pi i x}, \, y e^{\pi i x})$, and the rectangle times $[0, 1]$ is compact. So they deform $\rho$ in $M$ into $\rho_1$ with $\rho_1(e(s)) = m(e(2s))$, where $m(e(x)) = [x, 0]$ is the middle circle.

Suppose that $r$ exists. Let $q = \rho^{-1} \circ r$, a continuous map from $M$ to the circle. Then $q \circ \rho$ is the identity, with degree $1$. It is homotopic to $q \circ \rho_1$, and this is $z \mapsto h(z^2)$ with $h = q \circ m$. Its degree is $2 \deg h$. So $1 = 2 \deg h$, and this is impossible for a whole number.
:::

:::write letters proof | The alphabet
Think of the letters A, B, C, D, E, I, O, P, T, X, Y as figures made of thin lines.

(a) Sort them by the group of their loops. You may use that a figure eight has a group that is not commutative.

(b) Two letters with isomorphic groups need not be homeomorphic. Find a pair, and prove that they are not.

(c) Is the ring inside the letter A a retract of A? Is it a deformation retract?
+++ hint
Which strokes can be pulled in?
+++
(a) Strokes with a free end can be pulled in. C, E, I, T, X and Y can be pulled to a point, so the group has one element. A, D, O and P can be pulled to a circle, so the group is that of the whole numbers. The two loops of B may meet in a single point. Then they form a figure eight, and its group is not commutative. If the two loops of your B have a line in common, let $q$ be the map that makes this line a single point. Its values form a figure eight. Send each of the two loops of the figure eight back to B: along the outer line that belongs to it, and home along the common line. Followed by $q$ this is the same loop with a pause at the end, so it is homotopic to the loop. Hence $q_*$ reaches every element of the group of the figure eight. If the group of B were commutative, that of the figure eight would be too.

(b) C and T both have the trivial group. If one takes away the point of T where the three strokes meet, three pieces are left. Taking away a point of C leaves at most two pieces. A homeomorphism would send the one point to a point with the same number of pieces. In the same way O and P are different: every point can be taken out of O and one piece remains, but not of P.

(c) The ring consists of the triangle above the bar. The two legs below can be pulled up to its lower corners, and the triangle stays where it is. So it is a deformation retract, and then also a retract.
:::
