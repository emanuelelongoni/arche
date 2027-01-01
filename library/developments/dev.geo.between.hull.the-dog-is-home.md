---
id: dev.geo.between.hull.the-dog-is-home
title: What lies between two points, and between many?
status: draft
commission: the reading "what-lies-between" of the inquiry "positive-weights" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.between.hull.the-dog-is-home/checks/
mathematics: dev.geo.between.hull.the-dog-is-home/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

The dog was out all night, and in the morning it is home again. Its collar has recorded where it went: twenty places, and from each of them it ran [straight to the next][^night], at last back to the first. A straight river without a bridge runs through the land, and all twenty places are on dry ground.

[^night]: ![night]
  The night of the dog. Do not count the crossings yet.

The collar also counts how often the dog swam through the river. It says: *seven times*.

You need no map to know that the collar is broken.

:::write guess line
Why can it not be seven? Guess in one line.
:::

## Between two points

First we need a word. From $P$ to $Q$ the dog passes through the points that lie between $P$ and $Q$. In an affine space we know [the averages](/read/dev.grp.actions.torsor.points-without-origin) $(1 - t)P + tQ$. If $P \neq Q$, they give the whole line when $t$ runs through all numbers. The points *between* are those for which no weight is negative. So we need numbers with an order.

:::atom geo.between.convex | Between, and convex
An *ordered field* is a field $K$ with a total order in which one may add a number on both sides of $a < b$, and in which the product of two positive numbers is positive. Examples are $\mathbb Q$ and $\mathbb R$.

Let $P$ and $Q$ be points of an affine space over $K$. The *segment* $[P, Q]$ is the set of the averages $(1 - t)P + tQ$ with $0 \le t \le 1$. Its points are said to lie *between* $P$ and $Q$.

A set $C$ of points is *convex* if it contains with any two points $P, Q$ the whole segment $[P, Q]$.
:::

Not every field can be ordered. In an ordered field every square is at least $0$, because $a^2 = (-a)^2$, and one of $a$ and $-a$ is not negative. So $1 > 0$ and $-1 < 0$. In the complex numbers $-1$ is a square. So over $\mathbb C$ the word "between" has no meaning in this sense.

All flats are convex, and there are very many other convex sets: a disc, a triangle with its inside, a half of the plane. The region between two circles with the same centre is not convex. The empty set is, for it has no two points that could fail. And *if you intersect convex sets, the result is convex*. Two points of the intersection lie in each of the sets, and so does the segment between them.

::drills convex

## A river has two sides

Where is the river? In coordinates it is a line with [one equation](/read/dev.geo.affine.meet.when-flats-meet), for example

$$f(x, y) = x + 2y - 6 = 0 .$$

On one bank $f$ is positive, and on the other it is negative. Now let the dog run from $P = (0, 1)$ to $Q = (6, 6)$. We have $f(P) = -4$ and $f(Q) = 12$. On the way the values change at a constant rate, because $f$ is an affine map:

$$f\bigl( (1 - t) P + t\, Q \bigr) = (1 - t)\, f(P) + t\, f(Q) = -4 + 16\, t .$$

This is $0$ exactly for $t = \frac14$. So the dog [swims once][^run], after a quarter of the way.

[^run]: ![run]
  The river $x + 2y = 6$ and one run. The numbers are the values of $f$.

Nothing here needs a plane. Let $X$ be any affine space over an ordered field. An *affine function* is an affine map $f \colon X \to K$. If it is not constant, its zeros form a hyperplane $H$. The points with $f > 0$ and those with $f < 0$ are the two *open sides* of $H$.

:::atom geo.between.crossing | To change sides one must cross
Let $f$ be an affine function on $X$ that is not constant, and let $H$ be the hyperplane $\{f = 0\}$.

The two open sides of $H$ are convex, and they are not empty. If $P$ and $Q$ are on the same open side, then $[P, Q]$ does not meet $H$. If they are on different open sides, then $[P, Q]$ meets $H$ in exactly one point, namely for

$$t = \frac{-f(P)}{f(Q) - f(P)} .$$
:::

The reason is the formula for the values. If $f(P)$ and $f(Q)$ are positive, then $(1 - t) f(P) + t f(Q)$ is positive for all $t$ between $0$ and $1$. For two negative values it is the same. If one is positive and the other negative, the equation has the one solution above, and it lies between $0$ and $1$. And no side is empty, for on a line through two points with different values $f$ takes every value.

## The broken collar

:::pause
Write down for each of the twenty places on which bank it is, say $+$ or $-$. How do you see from this list how often the dog swam? And why is this number even?
+++
The dog swims on a run exactly when the two places have different signs. So the number of crossings is the number of changes in the list, if you go round and come back to the first sign.

Each change leads from one bank to the other. At the end the dog is on the bank where it began. So it swam as often from $+$ to $-$ as from $-$ to $+$, and the number is twice something.
:::

One can also multiply. Let $\varepsilon_i = 1$ or $-1$ be the sign of the place number $i$. The dog swims between the places $i$ and $i + 1$ exactly when $\varepsilon_i\, \varepsilon_{i+1} = -1$. With $m$ crossings,

$$(-1)^m = (\varepsilon_1 \varepsilon_2)(\varepsilon_2 \varepsilon_3) \cdots (\varepsilon_{20}\, \varepsilon_1) = 1 ,$$

because every sign occurs twice. So $m$ is even.

::proofs two-reasons

:::atom geo.between.polygon | A closed path crosses an even number of times
Let $H$ be a hyperplane of an affine space over an ordered field. Let $P_1, \dots, P_n$ with $n \ge 2$ be points that do not lie on $H$, and put $P_{n+1} = P_1$. Then the number of indices $i$ with $1 \le i \le n$ for which $[P_i, P_{i+1}]$ meets $H$ is even.
:::

In the picture the dog swam eight times. The path may be as tangled as you like, and may cross itself. In space the river is a plane: a fly flies in straight pieces, never turns or rests in the plane of the window, and comes back to its place. Then it has gone through this plane an even number of times.

With $n = 3$ this is a famous sentence about triangles. *A line in the plane of a triangle that misses the corners meets none of the sides or exactly two.* Euclid does not list it among his assumptions. [Moritz Pasch][^pasch] made it an axiom, more than two thousand years later.

[^pasch]: In his [lectures of 1882](https://archive.org/details/vorlesungenuber00pascgoog). In a plane that is given only by axioms and not by numbers one has to demand this sentence, or another one that does the same work. It is called the axiom of Pasch. Here it is a theorem, because we have an order of the numbers.

::drills crossing

::live geo-between/walk

## Between many

Three trees $A$, $B$ and $C$, not on one line, stand on the land. Forget the night. The dog begins a new day, and at first it knows only these three trees. It runs only from a place that it knows straight to another such place. It can stop on the way as often as it likes, and then it knows the place where it stopped, too.

:::pause
Which places can it reach?
+++
First the three sides of the triangle. Then every point $P$ inside, because the line through $A$ and $P$ meets the opposite side in a point $M$, and $P$ is between $A$ and $M$. The dog never gets out, for the triangle with its inside is convex.
:::

So there are [two ways to describe][^hull] these places. From below, one builds them out of the points that are given: they are all averages of $A, B, C$ with weights that are not negative. From above, they are what every convex set must contain if it contains $A$, $B$ and $C$.

[^hull]: ![hull]
  A few points and their hull. A rubber band around all of them would take this form.

:::atom geo.between.hull | The convex hull
Let $S$ be a set of points of an affine space over an ordered field. The set of all averages

$$\lambda_1 P_1 + \dots + \lambda_n P_n , \qquad P_i \in S, \quad \lambda_i \ge 0 ,$$

with $\lambda_1 + \dots + \lambda_n = 1$ is convex, it contains $S$, and it is contained in every convex set that contains $S$. It is called the *convex hull* of $S$.
:::

You have seen this pattern before. There is the smallest *something* that contains a given set. It exists because the intersection of all such things that contain the set is again such a thing. And one can also reach its elements from below, step by step.

| What? | From above | From below |
|---|---|---|
| the flat through $S$, if $S$ is not empty | the intersection of all flats that contain $S$ | averages of points of $S$ |
| the convex hull of $S$ | the intersection of all convex sets that contain $S$ | averages with weights that are not negative |
| [the subgroup made by $S$](/read/dev.grp.foundations.generated-subgroup.what-you-can-reach) | the intersection of all subgroups that contain $S$ | products of elements of $S$ and their inverses |

:::write whole-proof proof | The hull from below and from above
The word "convex" speaks only of two points. Prove the statement on the hull, for averages of any number of points.
+++ hint
There are three things to show: the averages form a convex set, it contains $S$, and every convex set $C$ that contains $S$ contains all these averages. Only the last one needs an induction.
+++ hint
Suppose that $\lambda_n$ is neither $0$ nor $1$. Average the first $n - 1$ points first, with the weights $\frac{\lambda_i}{1 - \lambda_n}$.
+++
*The averages form a convex set.* Let $P = \sum \lambda_i P_i$ and $Q = \sum \mu_j Q_j$ be two averages of points of $S$, and $0 \le t \le 1$. Then $(1 - t)P + tQ$ is the average of all points $P_i$ and $Q_j$ together with the weights $(1 - t)\lambda_i$ and $t \mu_j$. They are not negative, and their sum is $(1 - t) + t = 1$.

*It contains $S$.* A point is the average of itself with the weight $1$.

*It is contained in $C$.* Let $C$ be convex with $S \subseteq C$. We show by induction on $n$ that $C$ contains every average of $n$ points of $S$. For $n = 1$ this is clear. Let $n > 1$. If $\lambda_n = 0$, leave out $P_n$. If $\lambda_n = 1$, all other weights are $0$, and the average is $P_n$. Otherwise $0 < \lambda_n < 1$, because the other weights are not negative. Let $M$ be the average of $P_1, \dots, P_{n-1}$ with the weights $\frac{\lambda_i}{1 - \lambda_n}$. They are not negative and have the sum $1$. So $M$ is in $C$. The average of all points is $(1 - \lambda_n) M + \lambda_n P_n$. It is between $M$ and $P_n$, and so it is in $C$.
:::

::drills hull

::live geo-between/walk show=hull

The shadow of the hull is the hull of the shadows, if the rays are parallel. For then the shadow is made by an affine map, and an affine map does not change the weights of an average.

:::atom geo.between.images | Shadows of convex sets
Let $f \colon X \to Y$ be an affine map between affine spaces over an ordered field. Then $f([P, Q]) = [f(P), f(Q)]$ for all points $P$ and $Q$. So images of convex sets are convex, and preimages of convex sets are convex, too. For every set $S$ of points of $X$ the image of the convex hull of $S$ is the convex hull of $f(S)$.
:::

A photograph is more dangerous. [It can send a point of a segment to infinity](/read/dev.geo.infinity.cross-ratio.the-car), and then the image of this segment is no segment any more. If no point of the segment goes to infinity, "between" is kept here, too.

## The country that does not exist

Now three straight rivers run through the land, along the three sides of the triangle $ABC$ and on without end. The dog can say for each river on which side it is. For each river there are two answers, and so there are $2 \cdot 2 \cdot 2 = 8$ possible answers together. Draw the rivers and count the countries between them.

[^seven]: ![seven]
  The three rivers through the sides of a triangle. The signs are those of the weights of $A$, $B$ and $C$, in this order.

There are only seven. Which answer is missing, and why?

Every point of the plane is an average of $A, B, C$ in exactly one way, with [weights that may be negative](/read/dev.geo.affine.determined.three-points):

$$P = \lambda_A A + \lambda_B B + \lambda_C C , \qquad \lambda_A + \lambda_B + \lambda_C = 1 .$$

The river through $B$ and $C$ is the line $\lambda_A = 0$. On the side where $A$ is, the weight $\lambda_A$ is positive. So the three answers of the dog are the three signs.

:::pause
Which three signs are impossible?
+++
All three negative. Three negative numbers cannot have the sum $1$. [All other signs occur][^seven]: give $-1$ to the corners with a negative sign, and share what is missing equally among the others. For example, $1, 1, -1$ gives a point behind the side $AB$.
:::

:::atom geo.between.regions | The countries around a triangle
Let $P_0, \dots, P_n$ be the corners of a triangle, or in dimension $n$ in general, $n + 1$ points that lie in no smaller flat of an affine space of dimension $n \ge 1$ over an ordered field. The hull of these points consists of the points whose weights are all $\ge 0$. For each list of $n + 1$ signs, the points whose weights have these signs form a convex set. It is empty if all signs are negative, and in no other case.

So the $n + 1$ hyperplanes through $n$ of the points divide the rest of the space into $2^{n+1} - 1$ regions.
:::

::drills signs

::live geo-between/countries

:::recall guess
This was your guess about the collar. Would you say it in the same way now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To know where a line is crossed, look at the values of one affine function.
- If something changes between two states and returns, the number of changes is even.
- What is known for two points can often be carried to many, one more point at a time.
- If intersections of sets of a kind are again of this kind, the smallest one is an intersection. Then look for a way to build it from below.
- If the numbers must have the sum $1$, not every combination of signs is possible.
:::

## Problems

::problem x.geo.between.four-points

:::write lamps proof | How many lamps does a screen need?
Every small dot of a screen has a red, a green and a blue lamp. If one leaves brightness aside, the colours of light can be drawn as points of a real plane, so that the following law holds: if several lights are put together, the colour of the mixture is an average of their colours, and the weights say how much there is of each light. The lamps have the colours $R$, $G$ and $B$, not on one line.

1. Which colours can the screen show?
2. For a certain colour $D$ of a clear blue-green, no mixture of the three lamps looks like it. But if one adds a little red light to $D$, the result looks like a mixture of green and blue. Which signs do the weights of $D$ have, and where does $D$ lie?
3. Suppose that all colours that light can have form a disc with its border. Can a screen with a finite number of kinds of lamps show all of them?
+++ hint
In the second part, write "$D$ and red together" as an average, and solve for $D$.
+++ hint
In the third part, take a point of the border circle. Can it be between two other points of the disc?
+++
1. The averages of $R$, $G$, $B$ with weights that are not negative. These are the points of the triangle with its inside, the hull of the three points.

2. Let $0 < s < 1$ be the weight of the red light, so that $(1 - s) D + s R = u\, G + v B$ with $u, v > 0$ and $u + v = 1$, because the mixture has green *and* blue in it. Then

   $$D = \frac{-s}{1 - s} R + \frac{u}{1 - s} G + \frac{v}{1 - s} B .$$
   The weight of red is negative, and the others are positive. So $D$ lies behind the side $GB$ of the triangle. When people measured the pure lights of the rainbow with three such lamps, they had to use this trick for some of them, and wrote down negative amounts of red.

3. No. Choose coordinates in which the disc has the centre $0$ and the radius $1$, with the usual scalar product. Let $Z$ be a point of the circle. Suppose that $Z = \sum \lambda_i P_i$ is an average of points of the disc with positive weights. Take the scalar product with $Z$: we get $1 = \sum \lambda_i \langle P_i, Z \rangle$. Each $\langle P_i, Z \rangle$ is at most $1$, by the inequality of Cauchy and Schwarz, because the vectors have at most the length $1$. So all of them are equal to $1$. Then $|P_i - Z|^2 = |P_i|^2 - 2 + 1 \le 0$, and $P_i = Z$. So a colour on the circle can only be shown by a lamp that has exactly this colour. The circle has infinitely many points, and so finitely many lamps are not enough.
:::
