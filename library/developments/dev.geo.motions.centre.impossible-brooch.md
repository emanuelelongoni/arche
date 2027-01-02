---
id: dev.geo.motions.centre.impossible-brooch
title: Which groups can a figure in the plane have?
status: draft
commission: the reading "which-figures-have-which-groups" of the inquiry "plane-motions" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.motions.centre.impossible-brooch/checks/
mathematics: dev.geo.motions.centre.impossible-brooch/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A customer writes to a jeweller: "I should like a flat brooch, and it must have two centres. If one turns it by a third of a full turn about the first centre, it looks as before. If one turns it by half a turn about the second centre, it looks as before, too. The two centres are one centimetre apart. Price and shape are up to you."

The jeweller thinks for a minute, and declines. "Your brooch," she writes back, "would be larger than the earth."

:::write guess line
How can she know that, without a single drawing? Guess in one line.
:::

## Four moves

Let us take the customer at their word. Let $r$ be the turn by a third about the point $P$, against the clock, and let $h$ be the half turn about another point $Q$. Both send the brooch to itself. Then so does everything that one can make of them: one after the other, and [backwards][^group].

[^group]: The maps of the plane that keep all distances and send a figure onto itself are its *symmetries*. The map that moves nothing is one of them. They form a [group](/atom/grp.foundations.group).

Do $r$, then $h$, then $r$ backwards, then $h$ backwards. If the two centres were the same, nothing would have happened in the end. But they are not the same.

:::write four-moves proof | The jeweller's minute
Show that after these four moves the plane has not been turned at all: every point has been shifted by the same vector. Find out where $P$ has gone. Why can the brooch not lie on any table?
+++ hint
A turn about any point changes the direction of an arrow by its angle. Add up the four angles.
+++ hint
Follow $P$. The first move leaves it alone. [Draw the other three][^walk].
+++
The four moves turn every arrow by $120°$, by $180°$, by $-120°$ and by $-180°$. Together this is $0°$. So an arrow from $X$ to $Y$ goes to an arrow with the same length and the same direction, and all points move by the same vector $v$.

Now follow $P$. Put $d = Q - P$. The turn $r$ leaves $P$ alone, and $h$ sends it to $P + 2d$. Then $r$ backwards sends $P + 2d$ to $P + 2d'$, where $d'$ is $d$ turned by $-120°$. At last the half turn sends $P + 2d'$ to $2Q - P - 2d' = P + 2d - 2d'$. So $v = 2(d - d')$. The vectors $d$ and $d'$ are equally long and make an angle of $120°$, so $|d - d'| = \sqrt3\,|d|$, and
$$|v| = 2\sqrt3\;|PQ| .$$

This is not $0$. With $|PQ| = 1$ cm each round moves the brooch by almost $3.5$ cm, and after each round it lies exactly where it was. Take any point $X$ of it. Then $X + v$, $X + 2v$, $X + 3v$ and so on are all points of the brooch, and they go beyond every border.
:::

[^walk]: ![walk]
  The way of $P$. It goes to $1$ by the half turn about $Q$, to $2$ by a third of a turn backwards about $P$, and to $3$ by the half turn once more. The arrow shows the result.

*Two turns about different centres, neither by a whole number of full turns, hide a shift by a vector that is not $0$.* The jeweller did not look for a brooch and fail. She found something that every such brooch must do. If one gives the customer what they want, [it goes on without end][^wish].

[^wish]: ![wish]
  A piece of what the customer ordered. The dark dot is the centre $P$ for thirds, the hollow one the centre $Q$ for halves. Look for points about which one can turn it by a sixth.

::drills moves

## Forget the shifts

Why did the angles alone tell us so much? A map of the plane that keeps distances has the form $f(x) = Ax + b$. [The part $A$][^part] is a turn about $0$ or the reflection in a line through $0$, and it says what happens to arrows. If one does $f$ and then $g$, the parts are multiplied, too. So the map that sends $f$ to $A$ is a homomorphism. It forgets every shift, and nothing else.

[^part]: $A$ [keeps lengths and right angles](/read/dev.geo.motions.isometry.seven-trees). So $(1, 0)$ goes to a vector $u$ of length $1$, and $(0, 1)$ to one of the two vectors of length $1$ at a right angle to $u$. One choice gives a turn, the other a reflection.

:::atom grp.linear.translations-normal-in-euclidean-group | The shifts form a normal subgroup
Let $t_v$ be the shift $x \mapsto x + v$ of the plane. If $f$ keeps all distances and has the part $A$, then
$$f \circ t_v \circ f^{-1} = t_{Av} .$$
So the shifts form a normal subgroup of the group of all these maps. It is the kernel of the homomorphism $f \mapsto A$.
:::

In our four moves two parts and their inverses are multiplied. Two turns about $0$ can be exchanged, and so everything cancels. What is left is in the kernel: a shift.

:::pause no
Every $f$ is a shift after its part $A$, in exactly one way. So one could think: such a map is a pair, and its two members have nothing to do with each other. Test this with a sheet of paper. Push it one step to the right, and then turn it by half a turn about a point of the table. Now first turn, and then push it one step to the right. Is it the same?
+++
No. Compare with a sheet that is only turned. In the first case the turn carries the step along, and our sheet lies one step to the left of that one. In the second case it lies one step to the right. So the two results are two steps apart.

This is what the statement says: $A$ acts on the shift, and $t_v$ becomes $t_{Av}$. The two members of the pair are put together [with a twist](/read/dev.grp.products.semidirect.conjugation-twist).
:::

And could another customer be luckier, with other angles?

:::pause
Let $f$ and $g$ be turns about two different points $P$ and $Q$, neither by a whole number of full turns. Show that they never give the same result in both orders. What does this say to the customer?
+++
Suppose that $f \circ g = g \circ f$. Then $f(g(P)) = g(f(P)) = g(P)$, so $f$ leaves $g(P)$ alone. But $f$ leaves only $P$ alone. So $g(P) = P$, and $P$ is the centre of $g$. This contradicts $P \ne Q$.

So the four moves always end with a shift by a vector that is not $0$. No bounded brooch has two centres, whatever the angles are.
:::

::drills parts

::live geo-moves/two-turns

## Four kinds of maps

Which symmetries can a brooch have at all? We go through the maps by their part $A$. If $A$ is a reflection, we say that $f$ *turns the plane over*. Two such maps, one after the other, do not. If $A$ does nothing, then $f$ is a shift. The other two cases are for you.

:::write kinds proof | A turn and a shift
1. Let $A$ be a turn about $0$, not by a whole number of full turns. Show that $f(x) = Ax + b$ leaves exactly one point alone. What kind of map is $f$?
2. Let $A$ be the reflection in a line $\ell$ through $0$. Split $b = u + n$, with $u$ along $\ell$ and $n$ at a right angle to it. Show that $f$ is a reflection in a line that is parallel to $\ell$, followed by the shift by $u$.
+++ hint
We look for $x$ with $x - Ax = b$. The map $x \mapsto x - Ax$ is linear. Which vectors does it send to $0$?
+++ hint
In the second part begin with $x \mapsto Ax + n$. Where does the point $\frac12 n$ go?
+++
1. The only vector that $A$ leaves alone is $0$. So the linear map $x \mapsto x - Ax$ sends only $0$ to $0$, and in the plane it is then bijective. There is exactly one $c$ with $c - Ac = b$, that is, $f(c) = c$. For every $x$ we get $f(x) = f(x) - f(c) + c = c + A(x - c)$. So $f$ is the turn about $c$ by the same angle.
2. We have $An = -n$. The map $x \mapsto Ax + n$ sends $c = \frac12 n$ to $-\frac12 n + n = c$. As before it is $x \mapsto c + A(x - c)$, and this is the reflection in the line through $c$ parallel to $\ell$. Then $f$ is this reflection, followed by the shift by $u$.
:::

If $u = 0$, the second case is a reflection. If $u \ne 0$, it is called a *glide*. A trail of [footprints][^feet] that never begins and never ends has one. A glide leaves no point alone, since every point moves on by $u$ in the direction of the line.

[^feet]: ![feet]
  A piece of the endless trail. Each footprint goes to the next one by a glide: a reflection in the dashed line, followed by a shift along it.

:::atom grp.zoo.euclidean-plane-classification | The four kinds
Every map of the plane that keeps distances and moves at least one point is exactly one of these: a shift, a turn about a point, a reflection in a line, or a glide, that is, a reflection in a line followed by a shift along this line that is not $0$.
:::

| | turns the plane over | leaves alone | done again and again |
|---|---|---|---|
| shift | no | no point | carries each point beyond every border |
| turn | no | one point | keeps each point on a circle |
| reflection | yes | the points of a line | moves nothing the second time |
| glide | yes | no point | is a shift the second time |

*So if a map moves something, one knows its kind from two questions: does it turn the plane over, and does it leave a point alone?* For a bounded brooch with at least one point, no shift by a vector other than $0$ is a symmetry, and so no glide is one either, since a glide done twice is such a shift. Apart from the map that moves nothing, only turns and reflections remain, and all these turns have the same centre.

::drills kinds

::live geo-moves/which-kind

## The middle

And the reflections? Do their lines go through the centre of the turns? One could take them one by one. But there is a way to see everything at once, if the brooch has only finitely many symmetries. Then we can ask them all.

:::write whole-proof proof | The centre of a brooch
Let $g_1, \dots, g_N$ be all the symmetries of a figure. Show that there is a point that all of them leave alone.
+++ hint
Take any point $X$, and look at all the points $g_1(X), \dots, g_N(X)$. What does a symmetry do with this list of $N$ points?
+++ hint
A map that keeps distances is affine. What does it do with an average?
+++
Take any point $X$, and let $c$ be the average of the points $g_1(X), \dots, g_N(X)$, each with the weight $\frac1N$. Let $h$ be a symmetry. As $h$ is affine, it sends $c$ to the average of the points $h(g_1(X)), \dots, h(g_N(X))$. Now $h \circ g_1, \dots, h \circ g_N$ are again all symmetries, each of them once, in another order. So this is the average of the same list in another order, and $h(c) = c$.
:::

The proof has nothing to do with the plane. It works in every dimension, and for every finite group of affine maps.

:::atom geo.plane.finite-group | A finite group leaves a point alone
For a finite group of maps of $\mathbb R^n$ that keep distances there is a point that all of them leave alone.

In the plane such a group consists of the turns by the multiples of $\frac{360°}m$ about this point, for some $m \ge 1$, or of these turns and $m$ reflections in lines through the point.
:::

So here is the short answer to the customer, at least for a brooch with finitely many symmetries: *the third of a turn leaves only $P$ alone, and the half turn only $Q$. There is no point for both.*

::drills middle

## The catalogue

The statement on finite groups also contains a complete catalogue: $m$ turns, alone or with $m$ reflections. Why is nothing missing?

Put the common centre at $0$. Look at the turns first, those with an angle from $0°$ up to but not including $360°$. If there is a turn by more than $0°$, take the smallest such angle $\alpha$. Any other angle $\beta$ is a multiple of $\alpha$: otherwise take away $\alpha$ as often as possible, and what is left is the angle of a turn in the group, smaller than $\alpha$ and not $0°$. For the same reason $360° = m\alpha$ with a whole number $m$. So there are $m$ turns, by $0, \alpha, \dots, (m - 1)\alpha$, and $\alpha = \frac{360°}m$. If there is only the turn by $0°$, then $m = 1$.

:::pause
Suppose now that there is a reflection $s$ among the symmetries. Why are there exactly as many reflections as turns?
+++
Send each turn $t$ to $t \circ s$. This turns the plane over and leaves the centre alone, so it is a reflection. Conversely, if $s'$ is a reflection in the group, then $s' \circ s$ turns the plane over twice. So it is a turn $t$, and $t \circ s = s' \circ s \circ s = s'$. Different turns give different reflections, because $t = (t \circ s) \circ s$. So every reflection is reached exactly once.
:::

:::atom grp.linear.finite-subgroups-of-o2 | Turns, and turns with mirrors
Let $H$ be a finite group of maps of the plane that keep distances and leave $0$ alone, and let $m$ be the number of its turns, the turn by $0°$ included. The turns are generated by the one by $\frac{360°}m$. If there is no reflection in $H$, then $H$ is cyclic of order $m$. If there is one, then $H$ is the *dihedral* group with $2m$ elements, generated by that turn and any one of the reflections. If $s$ is a reflection and $t$ a turn, then $s \circ t \circ s = t^{-1}$. All of these groups occur, also for $m = 1$ and $m = 2$.
:::

[Two figures][^two] with five turns show the difference. For every $m \ge 1$ the jeweller can offer two sorts, one without mirrors and one with $m$ mirrors, and there is no other sort with finitely many symmetries. Here are some of them.

[^two]: ![two]
  On the left a pinwheel: five turns and no mirror. On the right a regular pentagon: five turns and five mirrors, the dashed lines.

| turns | without mirrors | with mirrors |
|---|---|---|
| $1$ | a comma | a heart |
| $2$ | the letter S | the letter H |
| $3$ | three running legs | a triangle with equal sides |
| $4$ | a pinwheel with four wings | a square |
| $5$ | a pinwheel with five wings | a regular pentagon |
| $6$ | a pinwheel with six wings | a snowflake |

In a brooch every number of turns is possible. In a crystal, where the places are the points $k\,p + l\,q$ with whole numbers $k$ and $l$ for two fixed vectors $p$ and $q$ that are not parallel, [most numbers are impossible](/read/dev.geo.motions.right-angle.squared-paper), and five is the first. If the turn by $\frac{360°}m$ about some point, with $m \ge 3$, is a symmetry of the crystal, it carries every place that is not its centre around a regular polygon with $m$ corners, all of them places. The problem at the end of that reading shows that there is no such polygon for $m = 5$ and for $m \ge 7$.

::drills catalogue

::live geo-moves/arrow-brooch

:::recall guess
This was your guess about the jeweller. What would you say now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Do $f$, then $g$, then $f$ backwards, then $g$ backwards. What is left shows how far $f$ and $g$ are from being exchangeable.
- Forget the shifts, and only the part $A$ remains, a turn or a reflection. What is forgotten is a normal subgroup.
- The kind of a map can be seen from what it leaves alone, and from whether it turns the plane over.
- If a finite group of maps keeps averages, it leaves a point alone: the average of all images of any point.
- With finitely many symmetries a figure has $m$ turns and either no reflections or $m$.
:::

## Problems

:::write smallest-circle proof | The smallest box
The jeweller sells every brooch in a round box, and she takes the smallest that fits: the smallest closed disc in which the brooch lies. A brooch is now any bounded set of points of the plane with at least one point. (A single point counts as a disc with the radius $0$.) You may use that there always is [a smallest disc][^smallest].

1. Show that there is only one: if the brooch lies in two different discs of the same radius, then it lies in a smaller one.
2. Show that all symmetries of the brooch leave one point alone, even if there are infinitely many of them.
3. Find a brooch with infinitely many symmetries that does not look the same after half a turn about the centre of its smallest disc.
+++ hint
Let $M$ and $N$ be the centres of the two discs. How far can a point that lies in both be from the midpoint of $M$ and $N$?
+++ hint
For the third part take one point of a circle, and turn it by an angle again and again, forwards and backwards. Choose the angle so that you never return.
+++
1. Let $R$ be the radius, and let $K$ be the midpoint of $M$ and $N$. For a point $X$ put $a = X - M$ and $b = X - N$. Then $X - K = \frac12(a + b)$, and $|a + b|^2 + |a - b|^2 = 2|a|^2 + 2|b|^2$. So $|XK|^2 = \frac12|XM|^2 + \frac12|XN|^2 - \frac14|MN|^2$. For a point in both discs this is at most $R^2 - \frac14|MN|^2$. So the brooch lies in a disc about $K$ with a radius smaller than $R$.
2. Let $g$ be a symmetry, and let $c$ be the centre of the smallest disc. Then $g$ sends this disc to a disc with the same radius and the centre $g(c)$, and the brooch lies in it, too. As there is only one smallest disc, $g(c) = c$.
3. Take the points of the circle with radius $1$ about $0$ at the angles $k\sqrt2$ degrees, for all whole numbers $k$, the negative ones too. The turn by $\sqrt2$ degrees sends this set to itself, and its multiples are all different, because $\sqrt2$ is irrational, and so $k\sqrt2$ is a multiple of $360$ only for $k = 0$. The point at the angle $0°$ is in the set. The point at $180°$ is not, because $k\sqrt2 = 180 + 360\,l$ is impossible for whole numbers $k$ and $l$, for the same reason. By the second part all symmetries leave the centre of the smallest disc alone. The turn leaves only $0$ alone, so this centre is $0$. The half turn about it does not send the set to itself.
:::

[^smallest]: Let $\rho(M)$ be the radius of the smallest disc about $M$ that contains the brooch. If $M$ moves by $s$, then $\rho(M)$ changes by at most $s$. So $\rho$ is continuous. Fix a point $X$ of the brooch. Then $\rho(M) \ge |XM|$, and this is larger than $\rho(X)$ if $M$ lies outside the closed disc about $X$ with the radius $\rho(X)$. On this disc $\rho$ has a smallest value, because the disc is closed and bounded. For an interval this is [the theorem on the smallest value](/atom/ana.cont.extreme), and it holds for a closed disc, too.
