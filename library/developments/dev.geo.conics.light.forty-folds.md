---
id: dev.geo.conics.light.forty-folds
title: Where do rays of light go?
status: draft
commission: the reading "where-rays-light-go" of the inquiry "conics" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.conics.light.forty-folds/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.conics.cone.same-at-both-ends]
---

Cut out a disc of paper with the radius $8$. Mark a point at the distance $2\sqrt7 \approx 5.29$ from its centre. Now fold the edge over so that some point of it lands on the mark, make a sharp crease, and open the paper again. Do this forty times, with forty points spaced equally round the edge.

No one has drawn a curve. *And yet there is one.* No crease enters a certain region in the middle, which is $8$ long and $6$ wide. These forty creases still leave a little more free, with many small corners. (If the points were crowded together at one place, the creases could leave much more.) But think of *all* possible creases. Then exactly this region stays free.

::live geo-conics/own-folds

:::write guess line | Write your guess
Where have you met the numbers $8$, $6$ and $2\sqrt7$ together? Which curve borders the region that all possible creases leave free, and what could folding have to do with it? What happens if the mark lies nearer to the edge, or in the centre?
:::

## One crease

Let $F_2$ be the centre of the disc and $F_1$ the mark. A point $G$ of the edge is laid on $F_1$. What do we know about [the crease][^one]?

[^one]: ![one]
  One crease. The point $G$ of the edge comes to lie on $F_1$. The way from $F_2$ over $P$ to $F_1$ is as long as the radius $F_2G$.

Folding does not change lengths on the paper. A point $X$ of the crease stays where it is, while $G$ goes to $F_1$. So $|X - G| = |X - F_1|$ for every point $X$ of the crease. The crease is the line of all points with the same distance from $F_1$ and $G$.

:::pause
For a point $X$ of the crease, how large is $|X - F_2| + |X - F_1|$ at least? For which $X$ is it as small as possible?
+++
$|X - F_2| + |X - F_1| = |X - F_2| + |X - G| \ge |F_2 - G| = 8$. There is equality only if $X$ lies on the segment from $F_2$ to $G$. The crease separates $F_1$ from $G$. As $F_2$ is nearer to $F_1$ than to $G$, it is on the side of $F_1$. So the segment meets the crease in just one point $P$.
:::

So each crease has *one* point $P$ with the sum of distances $8$, and all its other points have a larger sum. The points with the sum $8$ form [the ellipse with the foci $F_1$ and $F_2$](/read/dev.geo.conics.cone.same-at-both-ends), $8$ long and $6$ wide, since $\sqrt{64 - 28} = 6$. The crease meets it in $P$ and otherwise runs outside.

*A line that has one point in common with an ellipse and otherwise runs outside is the tangent at this point.* [Any other line through $P$ goes into the ellipse and comes out again.][^other] So all creases are tangents, and no derivative was needed.

[^other]: Divide the first coordinate by $a$ and the second by $b$. Then the ellipse becomes the circle of radius $1$, and lines stay lines. A line $U + tv$ through a point $U$ of this circle meets it a second time, unless $v$ is perpendicular to $U$. Between the two points it is inside. Now go back to the plane with the ellipse itself. Why is the sum of the distances from the foci larger than $2a$ outside the ellipse, and smaller inside? On a half line from its centre the sum changes without a jump. It begins with $2c < 2a$, grows beyond all bounds and is $2a$ only once, since the half line meets the ellipse only once. So it is smaller before this point and larger after it.

:::pause
Does every point $X$ on the ellipse or outside it lie on a crease? How large can $|X - G|$ be if $G$ runs round the edge?
+++
Write $r_1 = |X - F_1|$ and $r_2 = |X - F_2|$. The distance $|X - G|$ takes all values from $|r_2 - 8|$ to $r_2 + 8$. The point $X$ is on a crease if one of these values is $r_1$. We have $|r_1 - r_2| \le 2\sqrt7 < 8$. So what is left of the condition is $r_1 + r_2 \ge 8$. This holds on the ellipse and outside. So all creases together leave just the inside of the ellipse free.
:::

:::atom geo.table.folds | Tangents by folding
Let $F_1$, $F_2$ be the foci of an ellipse with the half axes $a > b > 0$, and let $K$ be the circle around $F_2$ with the radius $2a$. For $G \in K$ let $\ell_G$ be the line of all points with the same distance from $F_1$ and $G$.

(a) The line $\ell_G$ is the tangent of the ellipse at the point in which it meets the segment from $F_2$ to $G$.

(b) Every tangent of the ellipse is $\ell_G$ for exactly one $G \in K$.
:::

:::pause
Part (b) is still open. Let a tangent touch the ellipse at $P$. Which point of the edge has to be laid on $F_1$?
+++
Go from $F_2$ through $P$ on to the edge, and let $G$ be the point there. We have $|P - F_2| < 2a$, so $P$ lies between $F_2$ and $G$, and $|P - G| = 2a - |P - F_2| = |P - F_1|$. So $P$ is on the crease $\ell_G$ and on the segment from $F_2$ to $G$, and $\ell_G$ is the tangent at $P$. Another point $G'$ gives another crease, because $G$ is the mirror image of $F_1$ in $\ell_G$.
:::

## A mirror

Now look at $P$ once more. The crease is the line in the middle between the directions to $F_1$ and to $G$: it makes the same angle with both. And the ray from $F_2$ through $P$ runs on towards $G$. The reflection in the crease turns the direction from $P$ to $G$ into the direction from $P$ to $F_1$.

:::atom geo.conics.reflection | From one focus to the other
Let $\ell$ be the tangent of an ellipse at $P$. The segments from $P$ to the two foci make the same angle with $\ell$. So a ray of light from one focus that is reflected by the ellipse at $P$ goes to the other focus.
:::

If one makes a room with walls of this shape, two people at the foci can whisper to each other. Think of the room as flat, and of sound that runs along rays. All sound that goes out from one of them and is reflected once by the wall comes to the other one. It even arrives at the same time, for all these ways have the length $2a$. (The straight way between the two is shorter.)

*Does light take the shortest way?* One hears this as the reason for the law of the mirror. But here all ways from $F_1$ to the wall and on to $F_2$ are equally long. Each of them is a shortest one, and each is a longest one, too.

:::pause
Compare two mirrors that touch our ellipse at the end $(0, 3)$ of the short axis: the straight line $y = 3$, which runs outside, and the circle of radius $3$ around the centre, which runs inside. Compare the ways from $F_1$ over a point $X$ of the mirror to $F_2$. Where does the light from $F_1$ through $(0, 3)$ go in both cases?
+++
For the line all points other than $(0, 3)$ are outside the ellipse. So the way over $(0, 3)$ is the *shortest*. For the circle all points other than $(0, \pm3)$ are inside. So the way over $(0, 3)$ is the *longest* there is, together with the one over $(0, -3)$. Both mirrors have the same tangent at $(0, 3)$, and the light goes to $F_2$ in both cases.
:::

*Only the tangent counts, and the way over the tangent is the shortest.* On the mirror itself the way can be the shortest, the longest, or as long as all the others.

::drills mirror

## Send one focus away

The headlight of a car and the dish of an antenna do not send the light to a second focus. They should make parallel rays. So send $F_2$ far away to the right, and let the edge of the paper keep its distance $h > 0$ from $F_1$ on the left. With $F_1 = (0, 0)$ and $F_2 = (D, 0)$ the circle has the radius $D + h$. Its left side is $x = D - \sqrt{(D + h)^2 - y^2}$. For each $y$ this goes to $-h$ as $D$ grows. So near $F_1$ the edge looks more and more like a straight line.

So fold a straight edge onto a point beside it.

:::atom geo.conics.reflection-parabola | Parallel rays meet in the focus
Let $P$ be a point of the parabola with the focus $F$ and the directrix $d$, and let $G$ be the point of $d$ nearest to $P$. The tangent at $P$ is the line of all points with the same distance from $F$ and $G$. So rays that come in from the open side, parallel to the axis, are reflected towards the focus.
:::

:::pause
Prove it by [folding][^parabola]. Let the crease lay the point $G$ of the line $d$ on $F$, and let $X$ be a point of the crease. Compare its distance from $F$ with its distance from the line $d$.
+++
$|X - F| = |X - G|$, and this is at least the distance from $X$ to $d$. There is equality only if $XG$ is perpendicular to $d$, and there is just one such point $P$ on the crease. (The crease is perpendicular to $FG$. As $F$ is not on $d$, the line $FG$ is not parallel to $d$. So the crease is not perpendicular to $d$, and it meets the perpendicular to $d$ through $G$ once.) So $P$ is on the parabola, and all other points of the crease are nearer to $d$ than to $F$. They lie on the outer side. So the crease is the tangent. It makes equal angles with $PF$ and with $PG$, which is parallel to the axis.
:::

[^parabola]: ![parabola]
  A straight edge, folded onto a point beside it. The creases touch a parabola.

## Again and again

Back to the closed table. A ray that begins in one focus goes to the other one, from there to the first one again, and so on. *Does it run around for ever in some pattern?*

Measure the angle between its line and the long axis. Begin with $90^\circ$ on our table. The next angles are

| reflections | $0$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|---|
| angle with the long axis | $90^\circ$ | $23.0^\circ$ | $4.8^\circ$ | $1.0^\circ$ | $0.2^\circ$ |

[The ray falls into the long axis][^ray], and very fast. After ten reflections nobody can tell it from a ray that runs to and fro on the axis.

[^ray]: ![ray]
  A ray through the foci, perpendicular to the axis at the beginning. The fourth line can hardly be told from the axis.

:::pause
In a triangle let $q$ be a side, $s$ half of the perimeter, and $\theta$, $\varphi$ the angles at the ends of $q$. Then $\tan\frac\theta2 \cdot \tan\frac\varphi2 = \frac{s - q}s$. Use this for the triangle $F_1F_2P$. What happens to the angles of the ray at the two foci?
+++
The side between the foci is $2c$, and the two other sides have the sum $2a$. So $s = a + c$ and $s - q = a - c$, for *every* $P$ that is not on the long axis. (A ray on the long axis stays there. We leave it out.) If $\theta$ is the angle of the triangle at $F_1$ and $\varphi$ that at $F_2$, then
$$\tan\frac\theta2 \cdot \tan\frac\varphi2 = \frac{a - c}{a + c} .$$
Behind $F_2$ the ray runs on. Now it makes the angle $\varphi$ with the direction *away* from $F_1$. So the angle towards $F_1$ in the next triangle is $180^\circ - \varphi$, whose half has the tangent $1 / \tan\frac\varphi2 = \frac{a + c}{a - c}\tan\frac\theta2$.
:::

:::atom geo.table.focal-ray | Into the long axis
A ray begins in a focus and makes the angle $\theta_0$ with the direction to the other focus, $0 < \theta_0 < 180^\circ$. Let $\theta_k$ be the angle with the direction to the other focus after $k$ reflections, measured in the focus it then passes. If $a > b$, then

$$\tan\frac{\theta_k}2 = \left(\frac{a + c}{a - c}\right)^k \tan\frac{\theta_0}2 .$$

So $\theta_k$ goes to $180^\circ$, and the lines of the ray go to the long axis.
:::

On our table the factor is $\frac{4 + \sqrt7}{4 - \sqrt7} \approx 4.9$. The angle towards the other focus grows to $180^\circ$: sooner or later the ray in each focus runs *away* from the other focus.

:::pause
In a circle $c = 0$. What does the factor become, and what does a ray through the centre do?
+++
The factor becomes $1$. This fits, though there is no angle $\theta_k$ any more, since there is no direction to another focus. A ray through the centre meets the circle at a right angle. So it runs to and fro on one diameter for ever.
:::

The formula for the triangle comes from the circle inside it. If $x$, $y$, $z$ are the tangents to this circle from the three corners and $r$ is its radius, then $\tan\frac\theta2 = \frac rx$ and $\tan\frac\varphi2 = \frac ry$ with $q = x + y$ and $s - q = z$. The area is $rs$, and by Heron it is $\sqrt{s\,xyz}$. So $r^2s = xyz$, and $\frac{r^2}{xy} = \frac zs$.

::drills foci

:::write whole-proof proof | The crease is a tangent, from memory
Let $F_1$ and $F_2$ be different points, and let $G$ have a distance $2a$ from $F_2$ that is larger than $|F_1 - F_2|$. Show without looking back:

(a) The line $\ell$ of all points with the same distance from $F_1$ and $G$ has exactly one point $P$ in common with the ellipse $|X - F_1| + |X - F_2| = 2a$, and all its other points lie outside.

(b) The lines $PF_1$ and $PF_2$ make equal angles with $\ell$.
+++ hint
On $\ell$ one may replace $F_1$ by $G$.
+++
(a) For $X \in \ell$ we have $|X - F_1| + |X - F_2| = |X - G| + |X - F_2| \ge |G - F_2| = 2a$, with equality exactly if $X$ is on the segment from $F_2$ to $G$. We have $|F_2 - F_1| < 2a = |F_2 - G|$. So $F_2$ is on the same side of $\ell$ as $F_1$, and $G$ is on the other side. So the segment meets $\ell$ in exactly one point $P$. The other points of $\ell$ have a sum larger than $2a$, and this means that they lie outside.

(b) The reflection in $\ell$ carries $F_1$ to $G$ and leaves $P$ in place. So $PF_1$ and $PG$ make equal angles with $\ell$. The lines $PG$ and $PF_2$ are the same line.
:::

:::recall guess
The creases are tangents of an ellipse with the foci in the mark and in the centre of the disc, and with the thread of length $8$. If the mark is the centre, the ellipse is a circle. This was your guess about the creases:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a way obeys the law of the mirror, it becomes straight if one reflects one of its ends in the tangent at the corner. Here the straight way is a radius.
- The creases that lay a point inside a circle on this circle are the tangents of an ellipse. The creases that lay a point beside a line on this line are the tangents of a parabola.
- For the law of the mirror only the tangent counts. The way over the mirror itself need not be the shortest.
- If something is multiplied by the same factor at each step, look for the right measure of it. Here it is the tangent of half the angle.
:::

## Problems

::problem x.geo.conics.feet

:::write mark-outside proof | The mark beside the disc
Now let the mark $F_1$ lie outside the disc, at the distance $2c$ from the centre $F_2$, while the radius is $2a < 2c$. One can still fold a point $G$ of the edge onto it, on a larger sheet of paper.

(a) Let the line through $F_2$ and $G$ meet the crease in a point $P$. Show that $P$ lies on the hyperbola $\bigl||X - F_1| - |X - F_2|\bigr| = 2a$, and that no other point of the crease does.

(b) For how many points $G$ of the edge is there no such point $P$? What are these creases for the hyperbola?
+++ hint
How large can $\bigl||X - G| - |X - F_2|\bigr|$ be, and when is it as large as possible?
+++ hint
The crease is perpendicular to $F_1G$. When is it parallel to $F_2G$?
+++
(a) For $X$ on the crease $\bigl||X - F_1| - |X - F_2|\bigr| = \bigl||X - G| - |X - F_2|\bigr| \le |G - F_2| = 2a$. There is equality exactly if $X$ lies on the line through $F_2$ and $G$, but not strictly between the two points. So on the crease only $P$ can be on the hyperbola. And $P$ is not strictly between them: $F_2$ is nearer to $G$ than to $F_1$, because $2a < 2c$. So $F_2$ and $G$ lie on the same side of the crease, strictly, and the crease does not meet the segment between them. So $P$ is on the hyperbola.

*Which points lie on no crease?* A point $X$ with the distances $r_1$ from $F_1$ and $r_2$ from $F_2$ is on a crease exactly if $r_1$ lies between $|r_2 - 2a|$ and $r_2 + 2a$, ends included. Now $r_1 + r_2 \ge 2c > 2a$, so what is left is $|r_1 - r_2| \le 2a$. So all creases together leave two regions free, $r_1 - r_2 > 2a$ and $r_2 - r_1 > 2a$. The first contains $F_2$, the second $F_1$. And each is in one piece: if $X$ is in the first one and goes straight to $F_2$ by a way $s$, then $r_2$ becomes smaller by $s$ and $r_1$ by at most $s$. So $r_1 - r_2$ does not become smaller. The other region is the same with exchanged foci.

All other points of the crease have a smaller difference. *The crease touches the hyperbola at $P$ and otherwise runs between its two branches.*

(b) There is no $P$ exactly if the crease is parallel to $F_2G$. (It is not equal to this line, since $G$ is not on it.) The crease is perpendicular to $F_1G$. So the condition is that $F_1G$ and $F_2G$ are perpendicular, which means that $F_1G$ is a tangent of the circle. There are two such points $G$.

*These two creases are the asymptotes.* By symmetry it is enough to look at one of them. It passes through the middle of $F_1$ and $G$ and is parallel to $GF_2$. So it passes through the middle $M$ of $F_1$ and $F_2$, which is the centre of the hyperbola. In the right triangle $F_2GF_1$ the angle at $F_2$ has the cosine $\frac{2a}{2c}$. So the crease makes an angle with the axis whose cosine is $\frac ac$ and whose tangent is $\frac ba$, with $b^2 = c^2 - a^2$. So it is one of the lines $y = \pm\frac bax$, if $M$ is the origin. On the hyperbola $|y| = \frac ba\sqrt{x^2 - a^2}$. So the points of these two lines and of the hyperbola above the same $x$ differ in height by $\frac ba|x| - |y| = \frac{ab}{|x| + \sqrt{x^2 - a^2}}$, and this goes to $0$ for large $|x|$.
:::

:::write two-tangents proof | Two tangents from one point
From a point $T$ outside an ellipse with the foci $F_1 \ne F_2$ the two tangents touch it at $P$ and $Q$. We measure angles between *lines* through $T$, as turns to the left, and do not distinguish angles that differ by $180^\circ$. Show that the angle from $TF_1$ to $TP$ is equal to the angle from $TQ$ to $TF_2$.
+++ hint
Let $G$ and $G'$ be the mirror images of $F_1$ in the two tangents. Which points have the same distance from $G$ and $G'$?
+++ hint
Two reflections in lines through $T$, one after the other, are a turn about $T$ by twice the angle between the lines.
+++
Let $p$ be the angle from $TF_1$ to $TP$ and $q$ the angle from $TF_1$ to $TQ$.

Let $G$ and $G'$ be the mirror images of $F_1$ in $TP$ and $TQ$. Then $|T - G| = |T - F_1| = |T - G'|$. And both have the distance $2a$ from $F_2$. The tangents are different, so $G \ne G'$. So $T$ and $F_2$ lie on the line of the points with equal distance from $G$ and $G'$. (They are different points, since $F_2$ is inside the ellipse.) *So the line $TF_2$ is the mirror line of $G$ and $G'$.*

The half line from $T$ to $G$ arises from the half line to $F_1$ by a turn by $2p$, and the one to $G'$ by a turn by $2q$. The mirror line that exchanges these two half lines has the direction in the middle. So it arises from $TF_1$ by a turn by $p + q$, up to $180^\circ$. So the angle from $TF_1$ to $TF_2$ is $p + q$. The angle from $TQ$ to $TF_2$ is then $(p + q) - q = p$.

So the angle from $TF_1$ to $TP$ is equal to the angle from $TQ$ to $TF_2$. *The two tangents lie symmetrically to the two lines to the foci.*
:::
