---
id: dev.geo.affine.determined.three-points
title: How much of a map must one know to know all of it?
status: draft
commission: the reading "three-points" of the inquiry "affine" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.affine.determined.three-points/checks/
mathematics: dev.geo.affine.determined.three-points/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Somebody has lost a coin on the floor of a hall. You have [a photograph of the floor][^photo], taken from far away and at an angle, and you can see the coin in it. You also have a plan of the hall. Three corners can be found in both. Can you mark the coin on the plan?

[^photo]: ![photo]
  Left, the photograph with the corners $A'$, $B'$, $C'$ and the coin. Right, the plan. Where is the coin?

The photograph shows no true lengths and no true angles. A right angle on the floor looks sharp in it, and walls of different lengths may look the same. So measuring seems to be useless. And yet the answer is yes. The photograph keeps one thing, and it is enough.

From far away the rays of light that reach the camera are nearly parallel, and we take them to be exactly parallel. Parallel rays send [the middle of a wall to the middle of its picture][^rays], and a third of the way to a third of the way. In short, the photograph respects averages.

[^rays]: ![rays]
  Parallel rays carry the middle to the middle. Rays that meet in one point, as they do close to the camera, need not.

:::write guess line
Three corners were marked in both. Would two have been enough? Would a fourth tell you anything new? Guess in one line.
:::

## The same three weights

A map that respects all averages is called *affine*. [Three points that do not lie on one line][^frame] give each point of the plane a name: there is exactly one way to write it as an average

[^frame]: One can also say that $B - A$ and $C - A$ are a basis of the shifts of the plane. If $P - A = b(B - A) + c(C - A)$, then $P = aA + bB + cC$ with $a = 1 - b - c$. [Points without an origin](/read/dev.grp.actions.torsor.points-without-origin) explains averages and these names.

$$P = aA + bB + cC , \qquad a + b + c = 1 .$$

Now let $f$ be the photograph. It is affine, so $f(P) = a\,f(A) + b\,f(B) + c\,f(C)$. The coin has in the photograph the same three weights as on the floor. In the photograph, too, the three corners are not on one line. So we can read the weights off there, and use them on the plan.

Put coordinates on the photograph, in centimetres. The corners are at $A' = (2, 1)$, $B' = (8, 4)$ and $C' = (4, 5)$, and the coin is at $(5, 4)$. From $A'$ to the coin the shift is $(3, 3)$, and

$$(3, 3) = \tfrac13\,(6, 3) + \tfrac12\,(2, 4) .$$

So $b = \tfrac13$, $c = \tfrac12$, and $a = \tfrac16$. On the plan the corners are $A = (0, 0)$, $B = (6, 0)$ and $C = (0, 4)$, in metres. The coin lies at $\tfrac13 B + \tfrac12 C + \tfrac16 A = (2, 2)$.

::drills photograph

::live geo-affine/own-photo

## Which maps are there?

The three corners told us all about one map. Now turn the question round. Take three points $A$, $B$, $C$ of a plane that are not on one line, and *choose* where they shall go: to any points $A'$, $B'$, $C'$ of some affine space. Is there always an affine map that does this?

There can be at most one, for it must send $aA + bB + cC$ to $aA' + bB' + cC'$. So let us define $f$ in this way. Every point has exactly one name, so $f$ is a map. But does it respect *all* averages, and not only those of the three corners?

[Take an average of two points][^average], say $P = aA + bB + cC$ and $Q = a_1A + b_1B + c_1C$ with the weights $1 - t$ and $t$. Collect what belongs to each corner:

[^average]: With more points, and any weights whose sum is $1$, the calculation is the same.

$$\begin{aligned} (1 - t)P + tQ = {} &\bigl((1 - t)a + ta_1\bigr)A \\ {} + {} &\bigl((1 - t)b + tb_1\bigr)B \\ {} + {} &\bigl((1 - t)c + tc_1\bigr)C . \end{aligned}$$

The new weights have the sum $1$, so they are *the* name of the new point. The name of an average is the average of the names. If one replaces $A$, $B$, $C$ by $A'$, $B'$, $C'$, the same calculation shows that $f\bigl((1 - t)P + tQ\bigr) = (1 - t)f(P) + tf(Q)$. The same holds for averages of more points. So $f$ is affine.

:::atom geo.affine.determined | Three images decide
Let $A$, $B$, $C$ be points of a plane that do not lie on one line, and let $A'$, $B'$, $C'$ be any points of an affine space over the same field. There is exactly one affine map with $A \mapsto A'$, $B \mapsto B'$, $C \mapsto C'$. It keeps the three weights:

$$aA + bB + cC \;\mapsto\; aA' + bB' + cC' .$$

If the second space is a plane too, the map has an inverse exactly when $A'$, $B'$, $C'$ do not lie on one line.
:::

The last sentence is quickly seen. If the three images are not on one line, they give names as well, and one can go back from them. If they are on one line, all images are on this line. In space the same is true with four points that are not in one plane, and in [$n$ dimensions](/atom/geo.affine.independent) with $n + 1$ points.

:::pause
Two marked corners would not have been enough. Which points of the floor would they still have told us, and why no others?
+++
All points on the line through the two corners, since these are the averages of the two. For no other point do we know its image: the third corner may go wherever we like, and a point $P$ with $c \neq 0$ then goes to $aA' + bB' + cC'$, which can be any point of the plane. (If the map is to have an inverse, only the points of the line $A'B'$ are excluded.)
:::

And a fourth corner? It is an average of the other three, so we know where it must be. If the hall is a rectangle, its fourth corner is $B + C - A$. In the photograph it must stand at $B' + C' - A'$, and [the four corners form a parallelogram][^fourth]. If they do not, the rays were not parallel: the picture was taken from too close. A fourth point tells us nothing new about an affine map. But it is a test: it can show that a map is *not* affine.

[^fourth]: ![fourth]
  From far away, a rectangle becomes a parallelogram. From nearby it need not.

::drills images

## Every triangle is every other triangle

Exactly one affine map sends the corners of one triangle, in a given order, to those of another. So for all who look only at averages there is no difference between triangles. Whatever can be said in terms of averages and is true for one triangle is true for all of them.

This saves work. Let the plane be the real one. Do the three lines from the corners of a triangle to the midpoints of the opposite sides pass through one point? Take a triangle with three equal sides, and [flip it about one of these lines][^turn]. It lies on itself again, and the other two lines have changed places. These two meet in one point. This point has not moved, so it lies on the line about which we flipped. This was the nicest of all triangles. But affine maps with an inverse send lines to lines and midpoints to midpoints, and from this triangle they reach every other.

[^turn]: ![nicest]
  Prove it where it is easiest, and carry it over.

:::pause no
The three altitudes of a triangle with equal sides pass through one point, since they are the same three lines. Does this prove, in the same way, that the altitudes of every triangle do?
+++
It does not. An altitude is defined by a right angle, and an affine map need not keep right angles. The photograph shows it. The theorem on the altitudes is true, but it needs a proof that knows what a right angle is.
:::

You have seen something like this before. From any point to any other there is exactly one shift. Now there is, from any ordered triangle to any other, exactly one invertible affine map of the plane. In both cases [a group moves the members of a set][^torsor], and there is exactly one way from each to each.

[^torsor]: ![torsor]
  Shifts move points, and affine maps move triangles. A set that is not empty, on which a group acts in this way, with exactly one way from each member to each, is called a [torsor](/atom/grp.actions.torsor).

:::atom geo.affine.group | Triangles as a torsor
The invertible affine maps of a plane to itself form a group under composition, the *affine group* of the plane. For any two ordered triangles of the plane there is exactly one element of this group that sends the first to the second. The set of ordered triangles is a torsor under the affine group.
:::

So whoever chooses one ordered triangle as a standard gives a name to every map in this group: the triangle to which it sends the standard. That is why one can count these maps by counting triangles.

::drills transport

## Split a map in two

Look now at affine maps of a space to itself. The shifts are such maps. Others keep one point $O$ and move the shifts from $O$ by a linear map: $O + v \mapsto O + L(v)$. Is every affine map made of these two kinds?

It is. [An affine map has a *linear part* $L$][^linear], with $f(P + v) = f(P) + L(v)$ for all $P$ and $v$. Choose a point $O$. First do $O + v \mapsto O + L(v)$, and then shift by $f(O) - O$. The result is $f$.

[^linear]: The linear part tells how $f$ moves the shifts. For the photograph it sends $(6, 0)$ to $(6, 3)$ and $(0, 4)$ to $(2, 4)$. So $f(x, y) = \bigl(2 + x + \tfrac12y,\ 1 + \tfrac12x + y\bigr)$.

The linear part belongs to $f$ alone. The shift in general does not: unless $f$ is itself a shift, it depends on $O$. [Turn the plane by a quarter][^quarter] about a point $C$. Seen from $C$ this is a turn without a shift. Seen from another point $O$, it is a turn about $O$ and then a shift by $f(O) - O$, which is not zero. Both descriptions are right.

[^quarter]: ![quarter]
  The same quarter turn, seen from $C$ and from $O$. The faint flag has only been turned about $O$. The arrow then shifts it.

This gives an idea. If one looks from a point that $f$ does not move, the shift disappears. Is there always such a point?

## Does any point stay?

[Lay the plan of the hall on the floor of the hall][^plan], anywhere and turned in any way. Each point of the plan lies on some point of the floor. Is there a point of the plan that lies exactly on the point that it stands for?

[^plan]: ![plan]
  The plan lies on the floor. The two dots mark the same corner, in the hall and on the plan. The point $P$ lies on its own place.

Let the floor go on as a plane without end. Let $f$ send each point of the floor to its place on the plan, as it lies there. This is an affine map of the floor to itself. We look for a point with $f(P) = P$. Choose any point $O$ and write $P = O + v$. Then $f(P) = f(O) + L(v)$, and this is $O + v$ exactly when

$$v - L(v) = f(O) - O .$$

This is a linear equation for the shift $v$. The plan is much smaller than the hall, so $L$ makes every shift shorter, except $0$. So $v - L(v)$ is $0$ only for $v = 0$. A linear map of a space of finite dimension to itself that sends only $0$ to $0$ [takes every value exactly once][^finite]. So there is exactly one solution $v$, and exactly one point $P$ of the endless floor lies on its own place.

[^finite]: It sends a basis to independent vectors, and as many as the dimension are again a basis. In infinite dimension this fails, as one of the questions below shows.

:::atom geo.affine.fixed | Fixed points
Let $f$ be an affine map of a space of finite dimension to itself, with the linear part $L$.

- If $L$ moves every shift except $0$, then $f$ has exactly one fixed point.
- If $f$ has a fixed point $P$, its fixed points are the points $P + v$ with $L(v) = v$. They form a [flat](/read/dev.geo.affine.meet.when-flats-meet).
:::

The first case covers the plan. If $L$ does keep some shift $v \neq 0$, the equation may have no solution, as for a shift by $v$, or many, as for a mirror.

There is another way to the point $P$. Start anywhere in the hall, go to the place of this point on the plan, from there to *its* place on the plan, and so on. If one [repeats such a step](/read/dev.ana.contract.banach.repeating-a-step), one comes closer and closer to $P$, since each step makes the distance to $P$ shorter by the scale of the plan.

::proofs two-proofs

Each proof tells something that the other does not. The steps lead to $P$. If the whole plan lies in the hall, they never leave the hall. The hall, with its edge, contains the limit $P$, and then $P = f(P)$ is also a point of the plan. The equation, on the other hand, needs distances only to see that no shift except $0$ is kept. So, in finite dimension, it also works for a map that makes every shift except $0$ longer.

::drills fixed

::live geo-affine/stays

:::recall guess
This was your guess about two corners and four. Can you now give the reason in one sentence?
:::

:::write whole-proof proof | Three images, a second proof
Let $A$, $B$, $C$ be three points of a plane that do not lie on one line, and let $A'$, $B'$, $C'$ be any three points of the plane. Above we proved with the three weights that there is exactly one affine map $f$ of the plane to itself with $f(A) = A'$, $f(B) = B'$ and $f(C) = C'$. Prove it now with the linear part. You may use that a linear map is determined by its values on a basis, and that these values can be prescribed.
+++ hint
$B - A$ and $C - A$ are a basis of the shifts. What must the linear part do to them?
+++
*At most one.* Let $f$ be such a map with the linear part $L$. Then $L(B - A) = f(B) - f(A) = B' - A'$ and $L(C - A) = C' - A'$. Since $B - A$ and $C - A$ are a basis of the shifts, this determines $L$. And $f(A + v) = A' + L(v)$ for every shift $v$, so $f$ is determined.

*At least one.* There is a linear map $L$ with $L(B - A) = B' - A'$ and $L(C - A) = C' - A'$. Put $f(A + v) = A' + L(v)$. For $P = A + u$ we get $f(P + v) = A' + L(u + v) = f(P) + L(v)$, so $f$ is affine. And $f(A) = A'$, $f(B) = A' + (B' - A') = B'$, $f(C) = C'$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To know a map, ask what it respects. If it respects all averages, its values at three points of a plane that are not on one line give you all the others.
- Give the points names that the map cannot change. Then read the name on one side and use it on the other.
- One point more than is needed does not tell you more about the map. It can show you that your assumption was wrong.
- Before you prove something for all triangles, ask which maps keep the statement, and prove it for the nicest triangle from which they reach all others.
- To find a point that stays, start anywhere and solve for the shift that leads to it.
:::

## Problems

::problem x.geo.affine.midpoints

:::write four-points proof | A plane with four points
Let the numbers be the remainders $0$ and $1$ modulo $2$. The plane then has only the four points $(0,0)$, $(1,0)$, $(0,1)$, $(1,1)$.

1. Show that no three of them lie on one line, and that the affine group of this plane has $24$ elements.
2. Conclude that every permutation of the four points is an affine map.
3. Now take the remainders modulo $3$. How many affine maps with an inverse has the plane with nine points? Is every permutation of the nine points affine?
+++ hint
How many ordered triangles are there?
+++ hint
How many permutations of four things are there?
+++
1. A line has two points here, $P$ and $P + v$. So three different points are never on one line, and there are $4 \cdot 3 \cdot 2 = 24$ ordered triangles. The affine group has one element for each of them: the one that sends a fixed triangle to it.

2. Four things have $4! = 24$ permutations. The $24$ invertible affine maps are $24$ different permutations of the four points, so they are all of them.

3. For the first corner there are $9$ choices, for the second $8$. The line through both has three points, so for the third corner $6$ are left. This makes $9 \cdot 8 \cdot 6 = 432$ maps. The nine points have $9! = 362880$ permutations, so most of these are not affine. For example, exchange two points and leave the other seven where they are. A line has only three points, so among these seven there are three that do not lie on one line, and the only affine map that keeps these three keeps all points.
:::
