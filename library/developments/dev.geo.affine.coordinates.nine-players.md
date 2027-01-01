---
id: dev.geo.affine.coordinates.nine-players
title: Where do the numbers of a plane come from?
status: draft
commission: the reading "numbers-from-parallels" of the inquiry "affine" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.affine.coordinates.nine-players/checks/
mathematics: dev.geo.affine.coordinates.nine-players/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Nine friends play cards on four evenings, each evening at three tables for three. Any two of them want to sit at one table exactly once. This timetable does it:

| evening | tables |
|---|---|
| Monday | $ABC$, $DEF$, $GHI$ |
| Tuesday | $ADG$, $BEH$, $CFI$ |
| Wednesday | $AEI$, $BFG$, $CDH$ |
| Thursday | $AFH$, $BDI$, $CEG$ |

There is no number in it. And yet this timetable can calculate. It can add and multiply, and it insists that $1 + 1 + 1 = 0$.

:::write guess line
Four other friends play for three evenings, at two tables for two, and again any two of them meet exactly once. What do you think is $1 + 1$ for them? Guess in one line.
:::

## Points and lines, and nothing else

Call the players *points* and the tables *lines*. Call two lines *parallel* if they belong to the same evening. Then the timetable obeys three rules that you know from the plane.

- Two different points lie on exactly one line.
- Through every point outside a line there is [exactly one line][^evening] that has no point in common with it.
- There are three points that are not on one line.

[^evening]: On the evening of the line, the player sits at another table. On any other evening the three players of the old table sit at three different tables, for they have met already. So every table then has one of them.

A set of points with such lines is called an *affine plane*. Two lines in it are parallel if they are equal or have no common point. The usual plane is one, and so is the plane of all pairs $(x, y)$ over any field, with the lines $y = mx + b$ and $x = c$. Our timetable is one, too. Nothing is said about distances, about order, or about numbers. Can one find numbers in it?

::drills timetable

## A shift without vectors

Numbers multiply shifts. So let us first look for shifts. In the usual plane, the shift that takes $A$ to $B$ takes a point $D$ to the [fourth corner of a parallelogram][^corner]. To find it we need only parallels, and the timetable has those.

[^corner]: ![corner]
  Through $D$ the parallel to $AB$, through $B$ the parallel to $AD$. They meet in $E$.

Players $A$ and $B$ meet on Monday. On Monday $D$ sits at the table $DEF$. Players $A$ and $D$ meet on Tuesday. On Tuesday $B$ sits at $BEH$. The two tables have $E$ in common. So $D$ goes to $E$. In the same way $G$ goes to $H$.

And where does $B$ go? It is on the line $AB$ itself, and there is no parallelogram. But now we know that $D$ goes to $E$, and can begin there. $D$ and $B$ meet on Thursday, and on Thursday $E$ sits at $CEG$. On Monday $B$ sits at $ABC$. So $B$ goes to $C$. If you do this for all points, you find

$$\begin{aligned} A &\to B \to C \to A , \\ D &\to E \to F \to D , \\ G &\to H \to I \to G . \end{aligned}$$

Do this shift three times, and everybody is back.

:::atom geo.coordinates.dilatation | Dilatations and translations
A *dilatation* of an affine plane is a bijection of its points that sends every line to a parallel line. A *translation*, or shift, is a dilatation that has no fixed point, or is the identity.
:::

In the usual plane the dilatations are the shifts and [the homotheties](/read/dev.geo.affine.thales.without-a-ruler) with a ratio $\neq 0$. In any affine plane a dilatation is rigid: *if one knows it at two different points, one knows it everywhere*. For if $P$ and $Q$ go to $P'$ and $Q'$, then a third point $R$ goes to the parallel to $PR$ through $P'$, and to the parallel to $QR$ through $Q'$. If $R$ is not on the line $PQ$, these two have one common point. And from there one reaches the points of $PQ$, too.

For a shift even one point is enough. If one point stays where it is, the shift is the identity. Otherwise every point moves, and all of them [move along parallel lines][^traces]. The class of these lines is the *direction* of the shift. So a shift and the way back have the same direction. If we know where $P$ goes, the parallelogram gives the image of every point outside the line on which $P$ moves. For a point on this line we begin elsewhere, as we did for $B$.

[^traces]: Join a point $P$ to its image $P' \neq P$. This line goes to the parallel through $P'$, and that is the line itself. If two of these lines met in one point, this point would not move.

Now do two shifts one after the other, $\tau$ in one direction and $\rho$ in another. From $P$, one first comes to $\tau(P)$ and then goes on along the direction of $\rho$. But $\rho$ also sends the line through $P$ and $\tau(P)$ to the parallel through $\rho(P)$. So one arrives at the corner opposite to $P$ in the parallelogram with the sides from $P$ to $\tau(P)$ and to $\rho(P)$. In the other order one arrives at the same corner. *Shifts in different directions [may be exchanged][^elsewhere].* If there are shifts in more than one direction, then [all may][^same]. From now on we write $\tau + \rho$ for doing one after the other, and $0$ for the identity.

[^elsewhere]: Each shift sends the lines of the other to parallel lines, and no shift except $0$ has both directions. No more is needed, in any group: two normal subgroups that share only the identity commute. [How does one recognise a direct product from inside?](/read/dev.grp.products.direct.normal-complement)

[^same]: If $\tau$ and $\tau'$ have the same direction, take $\rho$ in another one. Then $\tau$ may be exchanged with $\rho$ and with $\rho + \tau'$, and so also with $\tau'$. The result of two shifts is again a shift: [the proof](/atom/geo.coordinates.rigid) uses the same rigidity.

## Were we lucky?

We found a shift from $A$ to $B$. Is there always one? We used $D$ to find where $B$ goes. With $G$ in place of $D$ we might have got another answer. That both ways agree says that [a figure closes][^prism].

[^prism]: ![prism]
  If the two drawn pairs of sides are parallel, is the dashed pair parallel, too? Left with three parallel lines, right with three lines through a point.

:::atom geo.coordinates.desargues | When the figures close
We say that *the theorem of Desargues holds* in an affine plane if the following is true for any three different lines that are parallel to each other, and also for any three different lines through one point $O$. Let $A, A'$ be on the first line, $B, B'$ on the second and $C, C'$ on the third, all different from $O$ in the second case. If $AB \parallel A'B'$ and $AC \parallel A'C'$, then $BC \parallel B'C'$.
:::

In the usual plane this is true, for parallel lines by parallelograms, and for lines through $O$ by [the theorem of Thales](/read/dev.geo.affine.thales.without-a-ruler). In our timetable it is true as well, since it is the plane of all pairs over the field with three elements, as we shall see. But it does not follow from the three rules. Take the usual plane, and break every line with a negative slope where it crosses the vertical axis: to the right of the axis it goes down twice as steeply. With these lines we get [another plane](/atom/geo.projective.moulton) that obeys the three rules. In it these figures [need not close][^moulton].

[^moulton]: Take $A = (-4, 0)$, $B = (-2, 1)$, $C = (-3, 2)$, and move all three by $5$ to the right. The sides $AB$ and $AC$ rise, and stay parallel to their images. But the lines through $B, C$ and through $B', C'$ are not parallel now: to the left of the axis they have the slopes $-1$ and $-\tfrac12$.

:::atom geo.coordinates.translations | Enough shifts
If the figure with three parallel lines always closes, then from any point $P$ to any point $Q$ there is exactly one shift. The shifts form a commutative group.
:::

So the points of such a plane are [a set that the group of shifts moves](/read/dev.grp.actions.torsor.points-without-origin), with exactly one way from each to each. We used to *begin* with this. Now it is a result, and it came out of points and lines.

::drills shifts

::live geo-affine/friends

::live geo-affine/bent-figure

## What is a number?

In the usual plane the number $3$ *does* something. It makes every shift three times as long. It respects sums, $3(\tau + \rho) = 3\tau + 3\rho$, and it never changes a direction. A quarter turn also respects sums, but it changes directions. The map that doubles only the first coordinate respects sums, too, and it changes most directions. The number $-1$ only turns a shift round, and by our definition this is the same direction.

Now turn this round. We do not have numbers, so let us *call* a number whatever behaves like one.

:::atom geo.coordinates.scalars | Numbers from shifts
Let the theorem of Desargues hold in an affine plane, and let $T$ be its group of shifts. A *number* of the plane is a map $\alpha \colon T \to T$ that respects sums, and that sends every shift to a shift in the same direction or to $0$. Numbers are added and multiplied by

$$(\alpha + \beta)(\tau) = \alpha(\tau) + \beta(\tau) , \qquad (\alpha\beta)(\tau) = \alpha(\beta(\tau)) .$$

They form a division ring $K$. Let $\tau \neq 0$. If $\rho$ is $0$ or has the same direction as $\tau$, there is exactly one number $\alpha$ with $\alpha(\tau) = \rho$.
:::

A [division ring][^ring] obeys all the usual rules, with division, except perhaps $\alpha\beta = \beta\alpha$. The number $1$ is the map that leaves every shift as it is. And $1 + 1$ sends $\tau$ to $\tau + \tau$.

[^ring]: A field is a division ring in which also $\alpha\beta = \beta\alpha$.

In the timetable every shift $\neq 0$, done three times, is $0$. We saw this for the shift from $A$ to $B$. The others, too, move every player along a table of three and leave nobody in place, so they go once round each table. So $1 + 1 + 1$ sends every shift to $0$. This is what we meant at the beginning: *in this plane $1 + 1 + 1 = 0$*. How many numbers are there? The line $ABC$ allows only three shifts along it: $0$, the shift $\tau$ from $A$ to $B$, and $\tau + \tau$. A number is known if one knows where it sends $\tau$. So there are three numbers, $0$, $1$ and $2 = 1 + 1$, and the friends calculate with [the remainders modulo $3$](/atom/ring.residues.classes).

Why is a number known from *one* value? It may seem that a map that keeps all directions could still stretch each direction in its own way. But then it would not respect sums. The proof takes a few lines, and it waits for you below.

And why are there *enough* numbers? Fix a point $P$, and write $P + \tau$ for the point to which $\tau$ takes $P$. A number $\alpha \neq 0$ gives a dilatation that fixes $P$: it sends $P + \tau$ to $P + \alpha(\tau)$. A dilatation with a fixed point is called a *homothety*, as in the usual plane. Conversely, let $\tau$ and $\rho$ be $\neq 0$ with the same direction. If a homothety fixes $P$ and sends $P + \tau$ to $P + \rho$, then what it does to the points $P + \sigma$ is a map of the shifts $\sigma$, and this map is the number we want. One builds the homothety with parallels, as we built the shift. That the construction fits together is the second figure, the one with three lines through a point.

::drills numbers

## Names for the players

Now choose a point as origin, and two shifts in different directions. By a parallelogram, every shift is the sum of a shift in the first direction and one in the second. Each of these is a number times the chosen one. So every point has a name, which consists of two numbers.

:::atom geo.coordinates.theorem | Coordinates
Let the theorem of Desargues hold in an affine plane, and let $K$ be its division ring. Then the points can be named by the pairs $(x, y)$ of elements of $K$, so that the lines are exactly the sets $p + Kv$ with $v \neq 0$. Three points that are not on one line can be given the names $(0, 0)$, $(1, 0)$ and $(0, 1)$.
:::

Give $A$, $B$ and $D$ these three names. Then $C = (2, 0)$, $E = (1, 1)$, $F = (2, 1)$, and [the timetable becomes a list of equations][^grid]. Monday's tables are $y = 0$, $y = 1$, $y = 2$. Tuesday has the tables $x = 0$, $1$, $2$. On Wednesday $y = x + b$, and on Thursday $y = 2x + b$, always modulo $3$. Every evening but Tuesday is a slope.

[^grid]: ![grid]
  The nine players at their places $(x, y)$, on the four evenings. Players with the same mark share a table.

:::pause
Five friends play on one evening only, all at one table. Any two of them meet exactly once. Which numbers does this timetable have?
+++
None, for this is not a plane: all points are on one line. The third rule is there to exclude this. On a line alone there is nothing with which to compare two shifts, for parallels need a second direction.
:::

## What a picture says about calculation

We never asked whether $\alpha\beta = \beta\alpha$. Is this true of itself? Look for a figure that says it, in a plane in which the figures of Desargues close. Let $\ell$ and $m$ be two different lines through $O$. Take [points $A, B, C$ on $\ell$ and $A', B', C'$ on $m$][^pappus], none of them $O$. Suppose that $AB'$ is parallel to $BA'$, and $BC'$ to $CB'$.

[^pappus]: ![pappus]
  The two drawn pairs are parallel. Is the dashed pair, $AC'$ and $CA'$, parallel, too?

Let $h$ be the homothety with the centre $O$ that sends $A$ to $B$. It sends the line $AB'$ to the parallel through $B$. This is $BA'$. And it sends the line $m$ to itself, so it sends $B'$ to $A'$. Let $k$ be the homothety that sends $B$ to $C$. In the same way it sends $C'$ to $B'$. Now do both. Going from $A$, first $h$ and then $k$ leads to $C$. So $kh$ sends the line $AC'$ to the parallel through $C$, and $AC'$ is parallel to $CA'$ exactly when

$$kh(C') = A' .$$

But $hk(C') = h(B') = A'$. So the figure closes exactly when $kh$ and $hk$ agree at $C'$. They agree at $O$, too, so then they are equal. Doing homotheties with the same centre one after the other means multiplying their numbers. *So the figure says that two numbers may be exchanged.*

:::atom geo.coordinates.finite | Pappus
Let the theorem of Desargues hold in an affine plane, with the division ring $K$. The figure above closes for all choices of its points exactly when $K$ is a field. If the plane has only finitely many points, then this is always so, and the number of points is $q^2$ for a power $q$ of a prime number.
:::

That a finite division ring is always a field is a theorem of Wedderburn. There are infinite division rings that are not fields, such as [the quaternions](/atom/geo.quaternions.algebra), and over them there is a plane in which the figure of Pappus does not always close. So we can read a dictionary:

| in the plane | for the numbers |
|---|---|
| the figures of Desargues close | the points are the pairs of numbers, with all rules except perhaps $\alpha\beta = \beta\alpha$ |
| the figure of Pappus closes as well | $\alpha\beta = \beta\alpha$ |
| a shift $\neq 0$, done $p$ times, is $0$ | $1 + 1 + \dots + 1 = 0$, with $p$ ones |

The number $q^2$ has a strange consequence. Thirty-six friends who want to meet at tables of six cannot use numbers for their timetable, for $6$ is not a power of a prime. Could they have a timetable that does not come from numbers, in which the figures do not all close? Such timetables exist for some sizes, for example for $81$ friends at tables of nine. But for $36$ [there is none](/atom/comb.designs.false-parameters), and this needs a different proof. Must the number of friends always be $q^2$, with a power $q$ of a prime? This is so in all finite planes that have ever been found, and [nobody knows](/atom/geo.projective.false-order) whether it must be so.

::drills pictures

:::recall guess
This was your guess about the four friends. How would you find out now? The first problem below asks for their numbers.
:::

:::write whole-proof proof | A number is known from one value
Let $T$ be the group of shifts of an affine plane, in which from every point to every other there is a shift. So there are shifts in more than one direction, and $T$ is commutative. Let $\alpha$ and $\beta$ be two maps $T \to T$ that respect sums and send every shift to a shift in the same direction or to $0$. Suppose that $\alpha(\tau) = \beta(\tau)$ for one shift $\tau \neq 0$. Prove that $\alpha = \beta$.
+++ hint
Look at $\gamma = \alpha - \beta$. What does it do to $\tau$?
+++ hint
Add $\tau$ to a shift in another direction. In which direction does the sum go?
+++
Let $\gamma(\rho) = \alpha(\rho) - \beta(\rho)$. This map respects sums, too, for $T$ is commutative. And it sends every shift to one in the same direction or to $0$. We know $\gamma(\tau) = 0$ and must show $\gamma = 0$.

*Other directions.* Let $\rho \neq 0$ have another direction than $\tau$. Then $\rho + \tau$ is not $0$, and it has not the direction of $\rho$, for otherwise $\tau = (\rho + \tau) - \rho$ would have it. Now $\gamma(\rho) = \gamma(\rho) + \gamma(\tau) = \gamma(\rho + \tau)$. A shift $\neq 0$ has only one direction. So $\gamma(\rho) = 0$.

*The direction of $\tau$.* There is a shift $\rho \neq 0$ in another direction, for the points are not all on one line. We have just seen that $\gamma(\rho) = 0$. So we may use $\rho$ in place of $\tau$, and $\gamma$ is $0$ on all shifts that have not the direction of $\rho$. Those with the direction of $\tau$ are among them.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If you need a thing that is not there, ask what it would do, and look for something that does it.
- A map that respects much is known from few values.
- A figure that closes can be a rule of calculation.
- What one began with in one place may be the result in another.
:::

## Problems

In the first problem $\pi$ is a class of parallel lines, and $T_\pi$ is the group of the shifts in this direction, with $0$. The answer tells you whether you guessed well at the beginning.

::problem x.geo.coordinates.four-points

:::write timetable proof | A timetable for sixteen
Now make timetables. There are $q^2$ players, and every evening they sit at $q$ tables for $q$. Any two should meet exactly once.

1. Let $q = 5$. Name the players by the pairs $(x, y)$ of remainders modulo $5$. For which evenings and tables does this give a timetable, and why?
2. Do the same for $q = 4$, with remainders modulo $4$. Find two players who meet twice.
3. What was missing for $q = 4$? What would you need for a timetable with $16$ players? Such a timetable exists.
+++ hint
On the evening with the slope $m$, the tables are $y = mx + b$. There is one more evening.
+++ hint
When do $(x, y)$ and $(x', y')$ meet on the evening $m$? One has to solve an equation for $m$.
+++
1. There are six evenings. On the evening $m$, for $m = 0, 1, 2, 3, 4$, the tables are the five sets $y = mx + b$. On the sixth evening they are $x = c$. Every table has five players, and every player has one table each evening. Let $(x, y)$ and $(x', y')$ be different players. If $x = x'$, they meet on the sixth evening, and on no other, for $y = mx + b$ gives only one $y$ for each $x$. If $x \neq x'$, they meet on the evening $m$ exactly when $y - y' = m(x - x')$. Modulo $5$ one can divide by $x - x' \neq 0$, so there is exactly one such $m$.

2. The players $(0, 0)$ and $(2, 0)$ are both on $y = 0$ and on $y = 2x$, because $2 \cdot 2 = 0$ modulo $4$.

3. One must be able to divide by every number except $0$. The remainders modulo $4$ do not allow this, for $2$ has no inverse. There is another way to calculate with four numbers $0$, $1$, $w$ and $w + 1$. In it $1 + 1 = 0$ and $w \cdot w = w + 1$. Then $w (w + 1) = w + 1 + w = 1$, so one can divide by every number except $0$, and one checks that the other rules of a field hold, too. The first part works with it word for word, and gives five evenings for sixteen players.
:::
