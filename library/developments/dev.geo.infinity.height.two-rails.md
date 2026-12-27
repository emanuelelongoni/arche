---
id: dev.geo.infinity.height.two-rails
title: What is a point at infinity?
status: draft
commission: the reading "what-point-at-infinity" of the inquiry "projective" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.infinity.height.two-rails/checks/
mathematics: dev.geo.infinity.height.two-rails/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

You stand between two straight rails and draw what you see on a pane of glass. The ground is flat and has no end. On the glass the rails [come closer and closer][^glass], and they meet in a point of the horizon.

[^glass]: ![glass]
  The drawing. The sleepers lie at equal distances on the ground.

Every point below the horizon is the picture of a point of the ground. But on the ground the rails do not meet. So of what is *this* point the picture?

And look round. The rails also run away behind you, and there, too, they seem to meet.

:::write guess line
Suppose we give the two rails a common point "at infinity". Do they need one such point, or two, one for each end? Guess in one line.
:::

## Put the zero into the eye

Drawing is simple: join the eye to a point of the ground in front of you by a line, and mark where the line goes through the glass. So the glass does not matter much. What matters are the lines through the eye.

Let the eye be the zero of a space with three coordinates $(h, x, y)$. The first, $h$, is the *height*, and we count it downwards. The ground lies one unit below the eye. So [the ground is the plane $h = 1$][^side], and its point with the coordinates $x$ and $y$ is $(1, x, y)$. Here $x$ goes to the right and $y$ goes forward. The glass is the plane $y = 1$.

[^side]: ![side]
  Seen from the side: the eye, the ground, and lines through the eye. The dashed one never reaches the ground.

A line through the eye consists of the multiples of a vector $(h, x, y) \neq 0$. There are two kinds.

- If $h \neq 0$, exactly one multiple has the height $1$, namely $(1, \frac xh, \frac yh)$. The line meets the ground in exactly one point.
- If $h = 0$, all multiples have the height $0$. The line is parallel to the ground and never meets it. On the glass these lines make the horizon. Only the one that runs from left to right, parallel to the glass, does not reach it.

The rails are the lines $x = -1$ and $x = 1$ on the ground. Take a point $(1, 1, y)$ on the right one, far away. The line through the eye and this point goes through the glass in $(\frac1y, \frac1y, 1)$. If $y$ grows, this comes as near as we like to $(0, 0, 1)$. The left rail gives $(\frac1y, -\frac1y, 1)$, which comes near to $(0, 0, 1)$ as well.

So here is the answer. The meeting point on the glass is the picture of the line through $(0, 0, 1)$. This line meets no point of the ground. It is *the direction in which the rails run*.

::drills glass

## Lines through zero as points

We now take the lines through zero themselves as the points of a new space. A point of the ground is one of them, and a direction of the ground is another.

:::atom geo.infinity.space | Projective spaces
Let $W$ be a vector space over a field $K$. The *projective space* $\mathbb P(W)$ is the set of all subspaces of $W$ of dimension $1$. They are called its *points*. If $W$ has the dimension $n + 1$, then $\mathbb P(W)$ has the *dimension* $n$. For a subspace $U$ of $W$ the points that lie in $U$ form a *flat* $\mathbb P(U)$. It is a *line* if $\dim U = 2$.
:::

:::aloud
$\mathbb P(W)$ | P of W: the projective space of W
$[h : x : y]$ | h to x to y
:::

A point is given by a vector $w \neq 0$, and $w$ and $\lambda w$ with $\lambda \neq 0$ give the same point. So the projective space is a [quotient][^quotient]: the vectors different from zero, up to a factor. For $W = K^3$ one writes $[h : x : y]$ for the point of the vector $(h, x, y)$. Over the real numbers, for example, $[2 : 6 : 4] = [1 : 3 : 2]$, and this is the point of the ground with $x = 3$ and $y = 2$.

[^quotient]: To forget a difference on purpose, here the factor in front of a vector and its sign, is what a quotient does. What is left can still be calculated with, as long as every rule respects the factor.

:::atom geo.infinity.height | A space with its points at infinity
Let $X$ be an affine space over $K$, let $V$ be the space of its shifts, and let $O$ be a point of $X$. Send each point $P$ of $X$ to the point of $\mathbb P(K \times V)$ that is given by the vector $(1, P - O)$. This is a bijection from $X$ to the points of height different from $0$. The other points are given by the vectors $(0, v)$ with $v \neq 0$. They are the directions of the lines of $X$, and are called the *points at infinity* of $X$. A line with the direction $v$ gets the point of $(0, v)$. Two lines of $X$ are parallel exactly when they have the same point at infinity.
:::

For the proof, call the first coordinate of a vector its height. If it is not $0$, one multiple of the vector has the height $1$, and only one, as for the ground.

The point $O$ is only a help. If one chooses another, the points of $X$ get other names, and [the points at infinity keep theirs](/atom/geo.infinity.height).

You may have met the height before. When one [takes averages of points](/read/dev.grp.actions.torsor.points-without-origin), a sum with the weights $\lambda_1, \dots, \lambda_n$ is a point if the weights add up to $1$, and a shift if they add up to $0$. The sum of the weights is the height. A point $P$ is a vector of height $1$, and a shift is a vector of height $0$. *So points and shifts live in one vector space, at the heights $1$ and $0$.*

## One end or two?

We want points at infinity so that any two different lines of the ground have exactly one common point. Have we got this?

The line through the eye in the direction $(0, 0, 1)$ goes forward and backward. The vector $(0, 0, -1)$ is on it, too. So with our definition the end in front of you and the end behind you are one point.

This looks like a mistake. On a glass all around you, there would be two points. Could one not count them separately?

:::pause
Try it. Give every line of the ground two new points, one for each way in which one can run along it. Two lines get the same new point if one can run along them in the same way. How many common points do two parallel lines then have, and how many do two lines have that cross?
+++
Two lines that cross have one common point, as before. Parallel lines have two, one at each end. So we have not got what we wanted. And two points no longer decide a line.
:::

With *one* point for each direction, any two different lines of the plane have exactly one common point. But the other choice [is not foolish](/atom/geo.infinity.false-two-ends). All half-lines from the eye together are a sphere around the eye, and this is what a turning head sees. The ground is the lower half of it, and the ends of the lines are its rim, two for each line.

## Equations lose their constant

How does one calculate with such points? A line on the ground has an equation, for example

$$3x + 2y = 7 .$$

The point $[h : x : y]$ with $h \neq 0$ is the point $(\frac xh, \frac yh)$ of the ground. It is on the line exactly when $3 \frac xh + 2 \frac yh = 7$, that is,

$$3x + 2y = 7h .$$

This equation respects the factor, for all its terms have the degree $1$. And it makes sense for $h = 0$, too. Then it says $3x + 2y = 0$, and its solutions are the multiples of $(0, 2, -3)$. So the line has the one point at infinity $[0 : 2 : -3]$. Now take the parallel line $3x + 2y = 1$ as well. To find what the two have in common, solve both equations together:

$$3x + 2y = 7h , \qquad 3x + 2y = h .$$

It follows that $h = 0$. Two equations that contradicted each other have a solution now, and it is their common direction.

::drills coordinates

::live geo-infinity/common-point

## A formula without exceptions

[Two flats of an affine space](/read/dev.geo.affine.meet.when-flats-meet) can meet or miss each other, and the formula for the dimension has two cases. In a projective space there is only one.

:::atom geo.infinity.dimension | Flats that must meet
Let two flats of a projective space have the finite dimensions $d$ and $d'$. Let $s$ be the dimension of their intersection, and $j$ that of the smallest flat that contains both. Then

$$s + j = d + d' .$$

The empty flat has the dimension $-1$. If the whole space has the dimension $n$ and $d + d' \geq n$, the two flats have a common point.
:::

Why is there no exception? The flats are $\mathbb P(U)$ and $\mathbb P(U')$ with two subspaces, their intersection is $\mathbb P(U \cap U')$, and the smallest flat around both is $\mathbb P(U + U')$. For subspaces [one knows](/atom/lin.dimension.grassmann) that

$$\dim (U \cap U') + \dim (U + U') = \dim U + \dim U' .$$

Subspaces always meet, at least in zero. Every flat has a dimension smaller by $1$ than its subspace. So one subtracts $2$ on both sides, and this proves the formula. And as $j$ is at most $n$, we get $s \geq d + d' - n$. If this is not negative, the intersection is not empty.

Look at two different lines in space, with $d + d' = 2$. If they cross, then $s = 0$ and $j = 2$: they lie in a plane. If they are parallel, they meet at infinity, and again $s = 0$ and $j = 2$. If they pass each other, they have no common point at all, so $s = -1$ and $j = 3$. *Parallel lines are lines that meet, and lines that pass each other are something else.* Without points at infinity neither pair meets, and one needs a second question to tell them apart.

::drills dimension

## Thirteen players

Must one have numbers to speak of infinity? Here are nine friends who play cards on four evenings, at three tables for three. Any two of them meet at a table exactly once.

| evening | tables |
|---|---|
| Monday | $ABC$, $DEF$, $GHI$ |
| Tuesday | $ADG$, $BEH$, $CFI$ |
| Wednesday | $AEI$, $BFG$, $CDH$ |
| Thursday | $AFH$, $BDI$, $CEG$ |

Two tables of the same evening have nobody in common. They are "parallel". So let us [add a point for each class of parallels][^host]: every evening gets a host, a new person, who sits at all three tables of the evening. The four hosts also want to meet, and so there is one more table, only for them.

[^host]: ![host]
  Monday's three tables with their host $M$, and the table of the four hosts, who are the light points.

Now there are $13$ people and $13$ tables, with $4$ people at each. Any two people meet at exactly one table. And *any two tables have exactly one person in common*. Points and lines have become alike.

:::atom geo.projective.completion | Points at infinity without numbers
An *affine plane* consists of points and lines, where lines are sets of points. Any two different points lie on exactly one line, for a line and a point outside it there is exactly one line through the point that does not meet the line, and there are three points that are not on one line. Two lines are *parallel* if they are equal or have no common point. Add one new point for each class of parallel lines, to all lines of the class, and add one line that consists of the new points. In the result any two different points have exactly one line, any two different lines have exactly one common point, and there are four points of which no three are on one line. This is called a *projective plane*.
:::

In our story the hosts are special. But suppose that somebody shows you only the list of the thirteen tables. Can you find out which table was that of the hosts?

:::pause
Send home the four people of *any* one table. What is left?
+++
Nine people. The table of the four is empty, and every other table has lost exactly one person, since it had one in common with that table. So there are $12$ tables with three people, and any two people still meet exactly once. Each person who went home sat at three other tables. These have now nobody in common, and with three people each they seat all nine. So they form an evening.
:::

So every table can be the table of the hosts. In a projective plane infinity is not a place. It is a line that somebody has chosen. On the glass the horizon is a line like any other. There other points are missing: those of the line on the ground that runs below your feet from left to right. It is parallel to the glass, and the lines from the eye to its points never reach the glass.

::drills thirteen

::live geo-infinity/thirteen

:::recall guess
This was your guess about the two ends. What would you say now to somebody who guessed the other answer?
:::

:::write whole-proof proof | Any two lines meet
Take an affine plane, with its three rules, and call two lines parallel if they are equal or have no common point. Add the new points and the new line as above.

1. Prove: if $\ell$ is parallel to $m$, and $m$ to $n$, then $\ell$ is parallel to $n$.
2. Prove that any two different lines of the new plane, the new line included, have exactly one common point.
+++ hint
In the first part, suppose that $\ell$ and $n$ have a common point. How many parallels to $m$ go through it?
+++ hint
In the second part there are three cases: two old lines that meet, two old lines that are parallel, and an old line with the new one.
+++
1. If two of the three lines are equal, there is nothing to show. So let all three be different. Suppose that $\ell$ and $n$ had a common point $P$. As $\ell$ does not meet $m$, the point $P$ is not on $m$. So through $P$ there would be two different lines that do not meet $m$, namely $\ell$ and $n$. This contradicts the second rule. So $\ell$ and $n$ do not meet.

By this the lines fall into classes, and each line belongs to exactly one class.

2. *Two old lines that are not parallel* have a common old point. They have only one, since two points lie on only one line. They belong to different classes, so they have got different new points. *Two different parallel lines* have no common old point. They have got the same new point, and each line has only one. *An old line and the new line* have exactly the new point of the old line in common.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A point at infinity is a direction. Its height is $0$.
- If a rule has exceptions, ask which new things would remove them, and then ask what these things are.
- Go one dimension higher, and what was missing becomes part of a subspace.
- Infinity is a choice. Another choice makes other lines parallel.
:::

## Problems

:::write count proof | One sum, counted twice
Let $K$ be a field with $q$ elements, and $n \geq 0$.

1. How many points has $\mathbb P(K^{n+1})$? Count the vectors different from zero, and ask how many of them give the same point.
2. Count again. How many points have a height different from $0$? What are the others? Go on in the same way.
3. Which formula of algebra have you proved? For which numbers $q$ have you proved it, and why does it follow for all $q \neq 1$?
4. What do the counts give for $q = 1$, where there is no field?
+++ hint
In the second part, the points at infinity of a space of dimension $n$ form a projective space of dimension $n - 1$.
+++
1. There are $q^{n+1} - 1$ vectors different from zero, and each point is given by $q - 1$ of them. So there are $\dfrac{q^{n+1} - 1}{q - 1}$ points.

2. A point of height different from $0$ is given by exactly one vector $(1, x_1, \dots, x_n)$. There are $q^n$ of them. The others lie in the projective space of the vectors $(0, x_1, \dots, x_n)$, which has the dimension $n - 1$. There one counts again. At the end one point is left. So there are $q^n + q^{n-1} + \dots + q + 1$ points.

3. This is the sum of a geometric series:
$$1 + q + \dots + q^n = \frac{q^{n+1} - 1}{q - 1} .$$
We have proved it for all $q$ for which there is a field with $q$ elements. These are the powers of prime numbers, and already the prime numbers are infinitely many. Multiply by $q - 1$. Then both sides are polynomials in $q$, and two polynomials that agree at infinitely many places are equal. So the formula holds for every number $q \neq 1$.

4. The second count gives $n + 1$. The first has no meaning for $q = 1$, but its limit for $q \to 1$ is also $n + 1$. So a set with $n + 1$ elements plays the part of the projective space. Often a formula about subspaces becomes, for $q = 1$, a formula about subsets. For example, a set with three elements has three subsets with two elements, and they are its "lines".
:::

:::write symbols proof | A game with symbols
In a well-known game of cards every card shows some symbols, and *any two cards have exactly one symbol in common*. Whoever finds it first wins the card.

1. Make such a game with $7$ cards and $7$ symbols, with $3$ symbols on each card.
2. In the game that is sold, every card has $8$ symbols. Explain how one can make $57$ such cards with $57$ symbols.
3. Somebody makes a game in which every card has $k$ symbols, and no symbol is on all cards. Show that there are at most $k^2 - k + 1$ cards. What does this say about the second part?
+++ hint
Cards are lines and symbols are points. Over which field?
+++ hint
For the third part, choose a symbol. How many cards can show it, if there is a card that does not show it?
+++
1. Take the field with two elements. The plane over it has $4$ points and $6$ lines with $2$ points each, in $3$ directions. With its points at infinity it has $7$ points and $7$ lines, and each line has $3$ points. With the symbols $1, \dots, 7$ the cards are, for example, $124$, $235$, $346$, $457$, $156$, $267$, $137$.

2. Take the field with seven elements. The plane over it has $49$ points and $8$ directions with $7$ parallel lines each. With its points at infinity it has $49 + 8 = 57$ points and $56 + 1 = 57$ lines. Each line has $8$ points, and any two lines have exactly one point in common.

3. Let $S$ be a symbol, and let $c$ be a card that does not show it. Each card with $S$ has a symbol in common with $c$. Two different cards with $S$ have only $S$ in common, so they share different symbols with $c$. So at most $k$ cards show $S$. Now take any card. Each other card shares one of its $k$ symbols, and besides this card at most $k - 1$ cards show this symbol. So there are at most $1 + k(k - 1)$ cards. For $k = 8$ this is $57$. So with $8$ symbols on each card, and no symbol on all cards, nobody can make a game with more cards than ours.
:::
