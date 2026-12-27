---
id: dev.geo.affine.meet.when-flats-meet
title: When do two flat pieces of a space meet?
status: draft
commission: the reading "flats" of the inquiry "affine" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.affine.meet.when-flats-meet/checks/
mathematics: dev.geo.affine.meet.when-flats-meet/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The floor of a room meets a wall in a line. Can two planes [meet in a single point][^room]? In a room they cannot. As soon as two different planes have one point in common, they have a whole line in common.

[^room]: ![room]
  Two planes with the common point $S$. They share a line through it.

Now think of two ships on a wide sea, and let the sea be a plane without shores. To say where both ships are takes four numbers, two for each ship. Call this a *state*. The states are the points of a space with four dimensions.

Look at the states in which the first ship is in the harbour. The second ship may be anywhere, so two numbers are free: these states form a plane. The states in which the second ship is at the lighthouse form another plane. [How many states lie in both?][^states]

[^states]: ![states]
  The one plane, the other plane, and what is in both. A dot is a ship that must be there. In a shaded sea the ship may be anywhere.

One. The first ship is in the harbour, and the second is at the lighthouse. So two planes *can* have exactly one common point, and one need not see four dimensions to be sure of it.

What forbids it in a room? And how can one tell, for any two flat pieces of any space, whether they meet, and in what?

::drills ships

:::write guess line
You are told where two flat pieces of a space are, and in which directions they extend. What would you calculate to find out whether they meet? Guess in one line.
:::

## One point, moved along a subspace

First we need a meaning for "flat". [Points can be shifted by vectors][^affine]. A flat piece is what one point runs through when only some of the shifts are allowed.

[^affine]: In an *affine space* the points are moved by the vectors of a space $V$. From a point $P$ to a point $Q$ there is exactly one shift, written $Q - P$, so that $P + (Q - P) = Q$. No point is zero. [Points without an origin](/read/dev.grp.actions.torsor.points-without-origin) begins there.

:::atom geo.affine.flat | Flats
Let $X$ be an affine space, and let $V$ be the space of its shifts. A *flat* is a set of points

$$P + W = \lbrace P + w : w \in W \rbrace ,$$

where $P$ is a point and $W$ is a subspace of $V$. The *direction* of the flat is $W$, and its *dimension* is the dimension of $W$.
:::

A flat of dimension $0$ is a single point, one of dimension $1$ is a *line*, one of dimension $2$ a *plane*. The whole space is a flat too. The numbers may come from any field, and it does no harm to think of the real numbers.

In the definition one point has been singled out, but [it is no better than the others][^names]. If $Q = P + w_0$ is another point of $P + W$, then $Q + W = P + (w_0 + W)$, and $w_0 + W = W$. So a flat can be named by any of its points. The direction needs no choice at all: it consists of the shifts $R - Q$ between any two points of the flat.

[^names]: ![names]
  One line and two of its names. A vector space is a group under addition, and its flats are the cosets of its subspaces. Any element can name [its coset](/read/dev.grp.cosets.lagrange.equal-cosets), for the same reason.

## Recognising a flat

Often a set of points is given in another way, by a condition. The states in which both ships are at the same place are an example. How does one see that such a set is flat, without looking for a point and a direction first?

Averages stay inside a flat. If the points $P + w_i$ get weights $\lambda_i$ with the sum $1$, their average is $P + \sum \lambda_i w_i$, and the sum lies in $W$. The averages of just two different points $A$ and $B$ are the points

$$(1 - t)A + tB = A + t(B - A) ,$$

and they form the line through $A$ and $B$. So a flat contains, with any two points, the whole line through them. Is that enough to recognise it?

Let $F$ be a non-empty set of points that contains the line through any two of its points. Choose $O$ in $F$, and let $W$ be the set of all shifts from $O$ to points of $F$. Then $F = O + W$, and we must show that $W$ is a subspace. A multiple of a shift in $W$ leads to a point on a line through $O$, so it is in $W$. But what about a sum $v + w$? If both are multiples of one vector in $W$, so is $v + w$, and nothing is left to do. Otherwise $O + v + w$ is the fourth corner of a parallelogram, and so far we know no line in $F$ that contains it.

[Go twice as far first.][^twice] The points $O + 2v$ and $O + 2w$ are in $F$, and so is the line through them. In its middle lies $O + v + w$.

[^twice]: ![twice]
  The fourth corner is the midpoint of two points of $F$.

:::atom geo.affine.flat-averages | The test by lines
Let the field of numbers have more than two elements. A non-empty set of points is a flat exactly when it contains, with any two different points, the line through them.
:::

:::pause
We took a midpoint, so we divided by $2$. In some fields $1 + 1 = 0$, and one cannot. Can you repair the proof? And why does the theorem exclude the field with two elements?
+++
Take any number $\mu$ except $0$ and $1$. Go from $O$ to $O + \tfrac1\mu v$ and to $O + \tfrac1{1-\mu} w$. The average of these two points with the weights $\mu$ and $1 - \mu$ is $O + v + w$.

The field with two elements has no such $\mu$. There a line has only two points, so [every set contains the line through any two of its points](/atom/geo.affine.false-two-elements). Three of the four points of a plane pass the test, and they are no flat.
:::

And the two ships at the same place? If they are together in two states, they are together in every average of the two. So these states form a flat.

::drills recognise

## One shift decides

Now let $F = P + U$ and $G = Q + W$ be two flats of one space. A common point can be [reached in two ways][^chain], as $P + u$ with $u$ in $U$, and as $Q + w$ with $w$ in $W$.

So we look for $u$ and $w$ with

$$u - w = Q - P .$$

[^chain]: ![chain]
  Two ways to a common point: $u$ leads there from $P$, and $w$ leads there from $Q$.

With $w$, also $-w$ runs through all of $W$. So the question is whether the shift $Q - P$ can be made of one shift in $U$ and one in $W$. Write $U + W$ for the subspace of all such sums.

:::atom geo.affine.meet | When two flats meet
The flats $P + U$ and $Q + W$ have a common point exactly when $Q - P$ lies in $U + W$. If they do, the common points form a flat with the direction $U \cap W$.
:::

For the second sentence, take a common point $R$. Any point names its flat, so the flats are $R + U$ and $R + W$. A point $R + v$ lies in both exactly when $v$ lies in $U$ and in $W$.

:::pause no
The test used $P$ and $Q$, and these were chosen. Could somebody who chooses other points of the same two flats get another answer?
+++
They could not. If $P' = P + u'$ and $Q' = Q + w'$, then $Q' - P' = (Q - P) + w' - u'$. The two shifts differ by an element of $U + W$, so both lie in $U + W$ or neither does.
:::

In the opening, $U$ consists of the shifts that move only the second ship, and $W$ of those that move only the first. Together they give all shifts, so $U + W = V$, and there must be a common point, wherever the harbour and the lighthouse are. And only the zero shift moves neither ship, so $U \cap W = \lbrace 0 \rbrace$, and there is only one.

:::note
![remainders]
*Nothing was multiplied.* The proof only adds and subtracts, so it holds for whole numbers too. Let $4\mathbb{Z}$ be the multiples of $4$. Then $r + 4\mathbb{Z}$ and $s + 6\mathbb{Z}$ have a common element exactly when $s - r$ lies in $4\mathbb{Z} + 6\mathbb{Z}$, that is, when it is even. So $3 + 4\mathbb{Z}$ meets $1 + 6\mathbb{Z}$, but not $2 + 6\mathbb{Z}$. This is the theorem on [which remainders occur together](/read/dev.ring.crt.pair.which-remainders-occur), and in the same way it holds for two subgroups of any commutative group.
:::

### Two tracks that cross

Two flats are called *parallel* if the direction of one contains the direction of the other. So a line is parallel to itself, and to every plane that contains it. In a plane, two lines that never meet are parallel. It is tempting to believe this of all flats.

Let two ships sail with constant velocities. The first starts at $(0, 0)$ and sails $(1, 1)$ in each hour. The second starts at the same moment at $(6, 0)$ and sails $(-1, 2)$ in each hour. On the chart their tracks cross at $(4, 4)$. Do the ships collide?

The first ship comes to $(4, 4)$ after four hours, but the second was there after two. To see this in one picture, [draw the time as height][^tracks]. Now each voyage is a line in space, through $(0,0,0)$ with the direction $(1, 1, 1)$, and through $(6, 0, 0)$ with the direction $(-1, 2, 1)$.

A collision would be a common point. We would need

$$(6, 0, 0) = a\,(1, 1, 1) + b\,(-1, 2, 1) .$$

The last entry gives $a = -b$. Then the middle one says $b = 0$, so $a = 0$ too, and the first entry is not $6$. The lines have no common point, and they are not parallel. Such lines are called *skew*.

[^tracks]: ![tracks]
  Below, the chart with the two tracks, that of the first ship with dark dots above it, that of the second with light ones. The height is the time. At the crossing one line passes two hours above the other.

In the chart there was no way past each other, and in space there is. What makes the difference?

It is the size of $U + W$. *If $U + W$ is the whole space $V$, the flats have a common point, wherever they lie.* In a plane, two different directions of lines together fill the plane. In a room, the directions of a plane and of a line that is not parallel to it fill the room, and so do those of two planes that are not parallel. But the directions of two lines in a room never do. They leave room in which one can pass the other.

::drills decide

::live geo-affine/voyages

## How much room do two flats need?

Put $F$ and $G$ into one flat that is as small as possible. It needs the shifts in $U$, those in $W$, and the shift $Q - P$ that leads from one to the other. This is enough: the *join* of $F$ and $G$ is the flat through $P$ whose direction is spanned by $U$, $W$ and $Q - P$.

If $F$ and $G$ meet, $Q - P$ already lies in $U + W$, and adds nothing. If they do not meet, it is a new direction. Together with [the dimension of a sum][^sum] this gives the size of the join.

[^sum]: $\dim(U + W) = \dim U + \dim W - \dim(U \cap W)$, if $U$ and $W$ have [finite dimension](/atom/lin.dimension.grassmann). Begin with a basis of $U \cap W$, and extend it to a basis of $U$ and to one of $W$. All these vectors together are a basis of $U + W$. In $\dim U + \dim W$ those in $U \cap W$ are counted twice, so they are subtracted once.

> Let $F$ and $G$ have finite dimension. If they meet, their join has the dimension $\dim F + \dim G - \dim(U \cap W)$. If they do not, it has one dimension more.

This answers the first question. Take two different planes in a room, with a common point. Their join has the dimension $4 - \dim(U \cap W)$, and the room allows only $3$. So $\dim(U \cap W)$ is at least $1$, and the planes share a line. In four dimensions the join has the room it wants, and one point can be enough.

:::pause
Two planes in a room have no common point. What does the formula say about them now?
+++
The join has the dimension $5 - \dim(U \cap W)$, which is at most $3$. So $U \cap W$ has the dimension $2$, and then $U = W$. The planes are parallel. Planes in a room that never meet are parallel, because there is not enough room for anything else.
:::

::drills room

::live geo-affine/flat-table

### Where does the extra one come from?

A formula with two cases asks for an explanation. Why is it one dimension more, and never two? We have seen it by adding a vector. Here is another way, in which both cases follow from one formula.

[Put the space at the height $1$][^height] in a vector space with one dimension more, so that points have the height $1$ and shifts the height $0$. Let $\widehat F$ be the subspace that a flat $F = P + U$ at the height $1$ spans. It consists of the vectors $hP + u$ with a number $h$, which is the height, and a shift $u$ in $U$. We can read three things from this:

- at the height $1$ lies $F$ itself;
- at the height $0$ lies the direction $U$;
- there is one new number, $h$, so $\widehat F$ has one dimension more than $F$.

And the join of $F$ and $G$ spans $\widehat F + \widehat G$. Let $F$ and $G$ have finite dimension. For subspaces there is only one formula, without any cases:

$$\begin{aligned} \dim(\widehat F + \widehat G) = \dim \widehat F &+ \dim \widehat G \\ &- \dim(\widehat F \cap \widehat G) . \end{aligned}$$

[^height]: A point $p$ becomes $(p, 1)$ and a shift $v$ becomes $(v, 0)$. The height of a sum is the sum of the heights. An average of points has the height $1$, and so it is a point.

So the cases must be hidden in $\widehat F \cap \widehat G$. Does this subspace contain a vector with a height other than $0$? Divide such a vector by its height. Now it has the height $1$, so it is a common point of $F$ and $G$. So there are two possibilities:

- $F$ and $G$ meet. Then $\widehat F \cap \widehat G$ is spanned by the flat $F \cap G$, and has one dimension more than $U \cap W$.
- $F$ and $G$ do not meet. Then all of $\widehat F \cap \widehat G$ lies at the height $0$. It is $U \cap W$, and no more.

The join has one dimension less than $\widehat F + \widehat G$. Put the numbers in. In the first case the join has the dimension $\dim F + \dim G - \dim(U \cap W)$. In the second case one dimension less is subtracted, and this is the extra one.

::proofs two-ways

The picture shows something else. Two different parallel lines have no common point, but [their planes through zero have a line in common][^lift], at the height $0$. What they share is their direction. If one counts such a shared direction as a point, a point "at infinity", then two lines in a plane always meet. If one also gives the empty set the dimension $-1$, the formula has [one case only](/atom/geo.infinity.dimension).

[^lift]: ![lift]
  Two different parallel lines at the height $1$, and the planes that join them to $0$. The planes meet in the red line, at the height $0$.

## Every flat has equations

That the first ship is in the harbour is a pair of equations: one for each of its two coordinates. Each took one dimension from the four. Does every equation do that?

Let $F$ be a flat in $K^n$, where $K$ is the field of numbers, and add one more linear equation, in which not all coefficients are $0$. Its own solutions form a flat $H$ of dimension $n - 1$, a *hyperplane*. Let $U$ be the direction of $F$ and $W$ that of $H$. Since $W$ lacks only one dimension, there are [three possibilities][^three].

[^three]: ![three]
  A line $F$, and a new equation with the solutions $H$: it cuts, it says nothing new, or it contradicts.

- $U$ is not contained in $W$. Then $U + W$ is larger than $W$, so it is everything. The flats meet, and $\dim(U \cap W) = \dim U - 1$. The equation takes *one* dimension.
- $U$ is contained in $W$, and $F$ and $H$ meet. Then $F$ lies inside $H$. The equation says nothing new.
- $U$ is contained in $W$, and $F$ and $H$ do not meet. The equation contradicts the earlier ones.

This is what happens when one [solves a system of linear equations](/read/dev.lin.systems.how-many-solutions), one equation after the other. As long as there is a solution, each equation takes one dimension or none. So a flat of dimension $d$ in $K^n$ needs at least $n - d$ equations. Are so many always enough?

:::atom geo.affine.equations | Every flat has equations
Every flat of dimension $d$ in $K^n$ is the set of solutions of $n - d$ linear equations, and of no smaller number.
:::

To find them for $P + W$, take a basis of $W$ and extend it to a basis of $K^n$ by $n - d$ more vectors. Write the vectors of $K^n$ in this basis. The $n - d$ coordinates that belong to the additional vectors are $0$ exactly on $W$. So on $P + W$, and nowhere else, they have the same values as at $P$. Each of them is a linear expression in $x_1, \dots, x_n$, so these are $n - d$ linear equations.

Now count equations instead of directions. Let $F$ and $G$ be flats of dimension $d$ and $e$ in $K^n$. All their equations together are $(n - d) + (n - e)$. So *if* $F$ and $G$ meet, their common flat has at least the dimension $d + e - n$. For two planes in a room this is $1$, and in four dimensions it is $0$. That is the opening once more, in one line.

::drills equations

:::recall guess
This is what you would have calculated. Compare it with $Q - P$ and $U + W$.
:::

:::write whole-proof proof | When two flats meet, with nothing in front of you
Let $P + U$ and $Q + W$ be flats in an affine space, with subspaces $U$ and $W$ of the space of shifts. Prove that they have a common point if and only if $Q - P \in U + W$. Prove also that, if $R$ is a common point, all common points together are the flat $R + (U \cap W)$.
+++ hint
Write a common point in two ways.
+++ hint
For the second part, name both flats by $R$.
+++
If there is a common point, it is $P + u = Q + w$ with $u \in U$ and $w \in W$. So $Q - P = u - w$, and this lies in $U + W$, because $-w \in W$. Conversely, let $Q - P = u + w$ with $u \in U$ and $w \in W$. Then $Q + (-w) = P + u$. This point lies in both flats.

Let $R = P + u_0$ be a common point. Then $R + U = P + (u_0 + U) = P + U$, and in the same way $R + W = Q + W$. Every point is $R + v$ for exactly one shift $v$. It lies in $R + U$ exactly when $v \in U$, and in $R + W$ exactly when $v \in W$. So the common points are those with $v \in U \cap W$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A space need not be a place. Whatever is described by four numbers that can be chosen freely may be treated as a point in four dimensions, and there one can check what one cannot picture.
- To ask whether two things meet, write a common point in two ways, and subtract.
- Things that never meet need not be parallel. Only when their directions together fill the space are two flats sure to meet, wherever they lie.
- When a formula has two cases, look for a larger space in which it has one.
- An equation takes one dimension, or says nothing new, or contradicts the others.
:::

## Problems

:::write bearing proof | The sailor's rule
Two ships sail with constant velocities $v$ and $w$. At the time $0$ the shift from the first ship to the second is $d \ne 0$.

1. Show that there is a time, past or future, at which the ships are at the same place, exactly when $d$ is a multiple of $v - w$.
2. Sailors say: if another ship is seen in the same direction as before, and is nearer than before, you will collide, unless somebody changes course or speed. Prove it. So suppose that at some time $t_1 > 0$ the shift from the first ship to the second is $c\,d$ with $0 < c < 1$. Show that the ships collide, and say when.
+++ hint
What is the shift from the first ship to the second at the time $t$?
+++
At the time $t$ the first ship has moved by $tv$ and the second by $tw$. So the shift from the first to the second is $d - t(v - w)$.

1. It is $0$ at the time $t$ exactly when $d = t(v - w)$. Such a $t$ exists exactly when $d$ is a multiple of $v - w$.

2. We have $d - t_1(v - w) = c\,d$, so $t_1(v - w) = (1 - c)\,d$. Since $c \neq 1$, we get $d = \frac{t_1}{1 - c}(v - w)$. So the ships are at the same place at the time $\frac{t_1}{1 - c}$. This is later than $t_1$, because $0 < 1 - c < 1$.
:::

::problem x.geo.affine.planes-in-four

:::write pairwise proof | Two by two is not enough
1. Give three lines in the plane such that any two of them have a common point, but no point lies on all three.
2. Now take three sets of whole numbers, $A = r + a\mathbb{Z}$, $B = s + b\mathbb{Z}$ and $C = t + c\mathbb{Z}$, with positive $a$, $b$, $c$. Any two of them have a common element. Show that all three have one.
3. For two sets, one test decides in both cases: $P + U$ and $Q + W$ have a common element exactly when $Q - P$ lies in $U + W$. For three sets this is no longer so. Which rule about the three directions holds for whole numbers, and fails for the lines?

You may use that $\gcd(\operatorname{lcm}(a, b), c) = \operatorname{lcm}(\gcd(a, c), \gcd(b, c))$. It can be checked for each prime separately.
+++ hint
Let $x$ be a common element of $A$ and $B$. Then $A \cap B = x + \operatorname{lcm}(a, b)\mathbb{Z}$. When does this meet $C$?
+++ hint
Compare $x$ with $t$, first using $A$ and $C$ only.
+++
1. The three sides of a triangle, continued to lines.

2. Let $x$ lie in $A$ and $B$. Then $A \cap B = x + m\mathbb{Z}$ with $m = \operatorname{lcm}(a, b)$, since $a\mathbb{Z} \cap b\mathbb{Z} = m\mathbb{Z}$. This meets $C$ exactly when $x - t$ lies in $m\mathbb{Z} + c\mathbb{Z}$, that is, when $\gcd(m, c)$ divides $x - t$. Now $x - r$ is a multiple of $a$, and $r - t$ is a multiple of $\gcd(a, c)$, because $A$ and $C$ meet. So $\gcd(a, c)$ divides $x - t$. In the same way $\gcd(b, c)$ divides it. Hence their least common multiple does, and this is $\gcd(m, c)$.

3. Write $U$, $W$, $T$ for the three directions, or for $a\mathbb{Z}$, $b\mathbb{Z}$, $c\mathbb{Z}$. We needed $(U \cap W) + T = (U + T) \cap (W + T)$. For subgroups of $\mathbb{Z}$ this is the rule about $\gcd$ and $\operatorname{lcm}$. For the directions of the sides of a triangle it is false: the left side is the line $T$, and the right side is the whole plane.
:::
