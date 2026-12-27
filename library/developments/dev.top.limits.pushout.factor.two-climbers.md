---
id: dev.top.limits.pushout.factor.two-climbers
title: How do gluing and matching work with spaces?
status: draft
commission: the reading "how-gluing-matching-work-with" of the inquiry "gluing-spaces" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.limits.pushout.factor.two-climbers/checks/
mathematics: dev.top.limits.pushout.factor.two-climbers/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Two climbers stand at the foot of a mountain, one in the west and one in the east. They want to meet on the summit. And they have made a promise: at every moment both are to be [at the same height][^mountain].

[^mountain]: ![mountain]
  The way of the first climber on the left, that of the second on the right. Each way goes down once before it reaches the summit, the hollow dot. The full dots are the two climbers at one moment.

If both ways went only up, this would be easy. But both ways have a dip. When the second climber has to go down into a dip, the first one has to go down too, and so must turn back for a while. Later the first one comes to a dip, and then the second one must turn back. Can they do it at all?

Think about it for a moment before you read on. It is hard to keep both climbers in mind at once.

## One point for two climbers

Let $f(s)$ be the height of the first way at its point $s$, and $g(t)$ the height of the second way at its point $t$. Here $s$ and $t$ run from $0$, the foot, to $3$, the summit. The ways consist of straight pieces, with these heights at the points $0, 1, 2, 3$:

$$f : \; 0, \; 2, \; 1, \; 3 \qquad\qquad g : \; 0, \; \tfrac 32, \; \tfrac 12, \; 3 .$$

The two climbers together are *one* point $(s, t)$ in a square. The promise says that this point never leaves the set

$$P = \lbrace (s, t) : f(s) = g(t) \rbrace .$$

So we do not have to think of two climbers any more. We [draw the set $P$][^pairs] and ask whether there is a walk in it from $(0, 0)$ to $(3, 3)$.

[^pairs]: ![pairs]
  All pairs $(s, t)$ of points at the same height. The place of the first climber is read to the right, that of the second upwards.

And there it is. Follow the long line from the lower left corner. It turns back to the left: there the first climber goes back down, while the second one goes down into the dip. Later it turns downwards: there the second climber goes back, while the first one goes down into the other dip. And then it reaches the upper right corner.

:::pause
How often has each of the two climbers to turn round on this walk?
+++
Twice each. The first one climbs to the height $\frac 32$, goes back down to $\frac 12$, and climbs again. The second one goes forward without turning, through the dip, up to the height $2$, then goes back down to $1$, and then forward again to the summit.
:::

The picture shows something else that one would hardly have guessed. There is an island. At its points too both climbers are at the same height. But two climbers who start at the foot and keep their promise never get there.

It is [a theorem][^theorem] that this always works for ways of finitely many straight pieces, none of them level, if both feet are at the same height, both ways end on the summit, and nowhere on either way one is lower than the foot or higher than the summit. We do not prove it here.

::live top-limits/own-climb

[^theorem]: It is known as the mountain climbing problem. The idea is that $P$ is a net of finitely many roads. From the first point and from the last only one road leads away. At every other crossing the number of roads is even. So a walk that uses no road twice and starts at the first point can only get stuck at the last.

::drills climbers

## The space of matching pairs

What we have done with the climbers works for any two maps into one space.

:::atom top.limits.pullback | The space of matching pairs
Let $f : X \to Z$ and $g : Y \to Z$ be continuous maps. The *space of matching pairs*, or *pullback*, consists of all pairs $(x, y)$ in $X \times Y$ with $f(x) = g(y)$. It is a part of the product, and it has the topology of a part.
:::

:::aloud
$f \circ a = g \circ b$ | f after a equals g after b
$X \times Y$ | X times Y
:::

Two constructions are used, first a product and then a part. For both we know how to test a map that goes *in*. So we know it here too.

:::atom top.limits.pullback.factor | A matching pair of maps is one map
Let $P$ be the space of matching pairs of $f : X \to Z$ and $g : Y \to Z$. Let $a : W \to X$ and $b : W \to Y$ be continuous maps from a space $W$ with $f(a(w)) = g(b(w))$ for all $w$. Then there is exactly one map $u : W \to P$ that has $a$ and $b$ as its coordinates, and $u$ is continuous.
:::

It has to be $u(w) = (a(w), b(w))$. This point lies in $P$, because $a$ and $b$ match. The map to the product is continuous, since both coordinates are, and so it is continuous as a map to the part $P$.

For the climbers let $W$ be an interval of time. Then $a$ and $b$ are the two climbs, the promise is $f \circ a = g \circ b$, and $u$ is the walk in $P$.

You may know this construction from remainders. Which pairs, a remainder of the division by $4$ and one of the division by $6$, [can belong to the same number][^remainders]? Exactly those that match when one divides by $2$.

[^remainders]: These are the pairs $(x, y)$ with $x$ and $y$ both even or both odd. There is one of them for each remainder of the division by $12$. [Which pairs of remainders occur?](/read/dev.ring.crt.pair.which-remainders-occur)

:::note
*A map with itself.* The matching pairs of a map $f$ with itself are the pairs $(x, x')$ with $f(x) = f(x')$. This is an equivalence relation, written as a set of pairs. It says which points one has to glue so that $f$ becomes injective.
:::

::drills matching

## Two discs

So far we had maps into a space. Now we want maps out of one. Take two discs, put one on top of the other, and glue them along their rims. Then blow air into them. You get [a sphere][^discs], with the rim as its equator.

[^discs]: ![discs]
  Above, two discs that are glued along their rims. Below, one disc whose whole rim is being drawn together to a point. Both give the sphere.

Let us check it. Let $D$ be the disc of all $(x, y)$ with $x^2 + y^2 \le 1$. Send the point $(x, y)$ of the first disc to $\bigl(x, y, \sqrt{1 - x^2 - y^2}\bigr)$ and the point $(x, y)$ of the second one to $\bigl(x, y, -\sqrt{1 - x^2 - y^2}\bigr)$. This is a continuous map from the two discs, side by side, to the sphere. It reaches every point. Two different points have the same image if and only if they are the same rim point of the two discs, for only there the root is $0$. Two discs side by side are compact, and points of the sphere can be kept apart. So by [our test for glued spaces][^recognise] the result of the gluing is the sphere.

[^recognise]: Let a continuous map lead from a compact space onto a space in which any two points can be kept apart by open sets. If one glues the points with the same image, one gets the target. [How are points glued?](/read/dev.top.built.quotient-map.the-superfluous-point)

:::pause
Take one disc and glue all points of its rim to a single point, as one closes a purse. Show that the map

$$(x, y) \mapsto \bigl( 2x\sqrt{1 - r^2}, \; 2y\sqrt{1 - r^2}, \; 2r^2 - 1 \bigr)$$

with $r^2 = x^2 + y^2$ maps the disc onto the sphere, and that it glues the rim and nothing else.
+++
The sum of the squares is $4r^2(1 - r^2) + (2r^2 - 1)^2 = 1$. For $r = 1$ we get $(0, 0, 1)$. The last coordinate determines $r$. If $r < 1$, then $1 - r^2 \ne 0$, and the first two coordinates determine $x$ and $y$. So only the points of the rim have the same image. Every point $(a, b, c)$ of the sphere is reached. For $c = 1$ take a point of the rim. For $c < 1$ let $r^2 = \frac{1 + c}2$, and divide $a$ and $b$ by $2\sqrt{1 - r^2}$. This gives $x$ and $y$ with $x^2 + y^2 = \frac{1 - c^2}{4(1 - r^2)} = r^2$.

The map is continuous and the disc is compact. So the glued disc is the sphere.
:::

So there are two ways to give a continuous map *out* of the sphere. One can give two maps on a disc that agree on the rim. Or one can give one map on a disc that is constant on the rim. The sphere is the same, and one chooses what is convenient.

## Gluing along a map

In general the points that are to be glued are named by a third space.

:::atom top.limits.pushout | Two spaces glued along a third
Let $f : Z \to X$ and $g : Z \to Y$ be continuous maps. Put $X$ and $Y$ side by side, and glue $f(z)$ to $g(z)$ for each $z$ in $Z$, and whatever else has to be glued because of this. The result, with the topology of a glued space, is called *$X$ and $Y$ glued along $Z$*, or the *pushout* of $f$ and $g$.
:::

For the two discs $Z$ is the circle, and $f$ and $g$ put it on the rims. For the purse $X$ is a single point, $Y$ is the disc, and $Z$ is again the circle: $f$ sends all of it to the point, and $g$ puts it on the rim.

:::atom top.limits.pushout.factor | Two maps that agree on the seam are one map
Let $Q$ be the result of gluing $X$ and $Y$ along $f : Z \to X$ and $g : Z \to Y$. Let $a : X \to W$ and $b : Y \to W$ be continuous maps to a space $W$ with $a(f(z)) = b(g(z))$ for all $z$. Then there is exactly one map $v : Q \to W$ that agrees with $a$ on $X$ and with $b$ on $Y$, and $v$ is continuous. This means that $v$ sends the class of $x$ to $a(x)$ and the class of $y$ to $b(y)$.
:::

Side by side, $a$ and $b$ are one continuous map on the disjoint union. It takes the same value at $f(z)$ and $g(z)$. "To have the same value" is [an equivalence relation][^whatever], so the map takes the same value also at the points that had to be glued because of these. By the theorem on maps out of a glued space it gives exactly one continuous map on $Q$.

[^whatever]: The points that must be glued are those that can be joined by a chain, each time from $f(z)$ to $g(z)$ or back. Along the chain the value does not change.

Compare this with the climbers. There one has a product and a part, and maps in. Here one has a disjoint union and a quotient, and maps out. All four constructions of this course have been used, two on each side, and the two proofs run side by side with the arrows turned round. Only the last needs one more thought, on the chains.

:::note
*An impossible sewing.* Give a strip half a twist and glue its ends. The edge of this *Möbius band* is one circle, and so is the rim of a disc. Glue the two along the circle. The recipe gives a perfectly good space, though nobody can sew it from cloth: in our space of three dimensions the cloth would have to pass through itself. The space is called the projective plane, and you will meet it as the space of all lines through one point of our space.
:::

::drills gluing

:::write whole-proof proof | Matching and gluing
Without looking back: let $f : X \to Z$ and $g : Y \to Z$ be continuous maps with the space $P$ of matching pairs. Prove that two continuous maps $a : W \to X$ and $b : W \to Y$ with $f \circ a = g \circ b$ come from exactly one map $W \to P$, and that it is continuous. Then let $f : Z \to X$ and $g : Z \to Y$ be continuous maps, and $Q$ the space that one gets by gluing $X$ and $Y$ along $Z$. Turn the arrows round in the statement and in the proof.
+++ hint
In the first part, use the test for maps into a product and into a part.
+++ hint
In the second part, use the test for maps out of a disjoint union and the theorem on maps out of a glued space.
+++
*Matching.* If $u : W \to P$ has the coordinates $a$ and $b$, then $u(w) = (a(w), b(w))$. So there is at most one such map. The formula defines a map to $X \times Y$, and it is continuous because its coordinates are. Its values lie in $P$, since $f(a(w)) = g(b(w))$. So it is continuous as a map to the part $P$.

*Gluing.* Let $a : X \to W$ and $b : Y \to W$ be continuous maps with $a \circ f = b \circ g$. If $v : Q \to W$ agrees with $a$ on $X$ and with $b$ on $Y$, then $v$ is known at each class, since each class contains a point of $X$ or of $Y$. So $v$ is determined. Let $c$ be the map from the disjoint union of $X$ and $Y$ to $W$ that is $a$ on $X$ and $b$ on $Y$. It is continuous because it is on each piece. Call two points of the disjoint union related if $c$ has the same value at them. This is an equivalence relation, and $f(z)$ and $g(z)$ are related for every $z$. The gluing uses the smallest equivalence relation with this property. So $c$ has the same value at glued points, and it gives a continuous map $v$ on $Q$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The pairs on which two maps into one space agree form a space, a part of the product.
- Two maps into the pieces that match are one map into this space.
- To glue two spaces along a third, put them side by side and glue the two images of each point of the third.
- Two maps out of the pieces that agree on the seam are one map out of the glued space.
- Two things that have to agree can often be seen as one point that moves in a new space.
:::

## Problems

:::write inverse-image proof | An old friend
Let $f : X \to Z$ be a continuous map, $A$ a part of $Z$, and $g : A \to Z$ the map that sends each point of $A$ to itself. Show that the space of matching pairs of $f$ and $g$ is homeomorphic to the part $f^{-1}(A)$ of $X$. What is it if $A$ consists of one point?
+++ hint
Give the two maps, and use a test for each of them.
+++
A pair $(x, z)$ with $x$ in $X$ and $z$ in $A$ matches if $f(x) = z$. So the matching pairs are the pairs $(x, f(x))$ with $f(x)$ in $A$.

The map $(x, z) \mapsto x$ from the space of matching pairs to $X$ is continuous, and its values lie in $f^{-1}(A)$. So it is continuous as a map to this part. In the other direction the map $x \mapsto (x, f(x))$ on $f^{-1}(A)$ is continuous, because its coordinates are, and its values are matching pairs. The two maps undo each other. So they are homeomorphisms.

If $A$ consists of one point $z$, we get the part of all $x$ with $f(x) = z$, the *fibre* of $f$ over $z$.
:::

:::write twisted-rims proof | However you turn the rims
Let $S$ be the circle, the rim of the disc $D$, and let $h : S \to S$ be a homeomorphism. Glue two discs, but now each rim point $z$ of the first disc to the rim point $h(z)$ of the second. Show that the result is homeomorphic to the sphere, whatever $h$ is.
+++ hint
Can you extend $h$ to a homeomorphism of the whole disc? Let it do the same on each smaller circle.
+++ hint
Use this homeomorphism on one of the discs only.
+++
Each point of $D$ other than the centre is $r z$ with exactly one $r$ with $0 < r \le 1$ and exactly one $z$ in $S$. Let $H(rz) = r\,h(z)$, and let $H$ send the centre to itself. Then $H$ is a bijection from $D$ to $D$, and it is $h$ on the rim. It is continuous away from the centre, because $r$ and $z$ depend continuously on the point there. It is continuous at the centre, because $H(rz)$ has the distance $r$ from it. The inverse of $H$ comes from $h^{-1}$ in the same way, so it is continuous too.

Let $p(x, y) = \bigl(x, y, \sqrt{1 - x^2 - y^2}\bigr)$ and $m(x, y) = \bigl(x, y, -\sqrt{1 - x^2 - y^2}\bigr)$. Map the first disc to the sphere by $p \circ H$, and the second one by $m$. This is a continuous map from the two discs side by side, and it reaches every point of the sphere, because $H$ is surjective. On each disc it is injective. A point $w$ of the first disc and a point $w'$ of the second have the same image if and only if $H(w) = w'$ and this is a point of the rim, that is, if $w$ lies on the rim and $w' = h(w)$. These are the glued pairs. The two discs are compact, and points of the sphere can be kept apart. So the glued space is homeomorphic to the sphere.
:::

:::write two-parts proof | Is a space glued from its parts?
Let a space $X$ be the union of two parts $A$ and $B$, and let $Q$ be the space that one gets by gluing $A$ and $B$ along $A \cap B$. The map from $Q$ to $X$ that sends the class of each point to this point is well defined. Show that it is always a continuous bijection, and that it is a homeomorphism if $A$ and $B$ are both closed. Give an example where it is not a homeomorphism.
+++ hint
When is a map out of $Q$ continuous? When is a map out of $X$ continuous, if $A$ and $B$ are closed?
+++
Let $a : A \to X$ and $b : B \to X$ send each point to itself. They are continuous and agree on $A \cap B$. So there is a continuous map $v : Q \to X$ that agrees with $a$ on $A$ and with $b$ on $B$. It is surjective, because $X = A \cup B$. A point of $A$ and a point of $B$ have the same image only if they are the same point of $A \cap B$, and then they are glued. Two different points of $A$ have different images, and so have two different points of $B$. So $v$ is injective.

Let $A$ and $B$ be closed. The inverse of $v$ sends each point of $A$ to its class in $Q$. On $A$ this is the map from $A$ to the disjoint union, followed by the map to the classes, so it is continuous on $A$. In the same way it is continuous on $B$. Since $A$ and $B$ are closed and cover $X$, it is continuous on $X$: the points that go into a closed set form a closed part of $A$ and a closed part of $B$, and the union of the two is closed.

For the example let $X$ be the line, $A$ the set of all $x \le 0$ and $B$ the set of all $x > 0$. The two have no common point, so nothing is glued, and $Q$ is the disjoint union. In $Q$ the set $A$ is open. In $X$ it is not. So the inverse of $v$ is not continuous.
:::
