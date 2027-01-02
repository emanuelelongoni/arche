---
id: dev.geo.between.hull.the-dog-is-home
title: What lies between two points, and between many?
status: draft
commission: the reading "what-lies-between" of the inquiry "positive-weights" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.between.hull.the-dog-is-home/checks/
mathematics: dev.geo.between.hull.the-dog-is-home/mathematics.yaml
raised: 2027-01-02
mathematics-changed: yes
assumes: []
---

Every dot on your screen has a red, a green and a blue lamp. For this experiment you get three duller lamps. The light of lamp $A$ consists of $6$ tenths red, $2$ tenths green and $2$ tenths blue, and we write $A = (6, 2, 2)$. The others are $B = (2, 6, 2)$ and $C = (2, 2, 6)$.

The left half of a round field shows a light $D$. On the right half the three lamps shine together, and there their amounts of red, green and blue add up. You choose how strongly each lamp shines. Make the two halves look alike. Only the shares count, and not which half is brighter.

::live geo-between/halves show=match

The light $(4, 3, 3)$ can be matched, with two parts of $A$, one part of $B$ and one part of $C$. The light $(1, 5, 4)$ resists, whatever you do.

:::write another-way line
You have only these three lamps, and no lamp can shine less than not at all. Is there still a way to make the halves look alike? Guess in one line.
:::

## Why it resists

:::pause
How can you be sure that no mixture of $A$, $B$ and $C$ is the light $(1, 5, 4)$?
+++
Every lamp gives at least $2$ tenths red. So every mixture has at least $2$ tenths red, and this light has only $1$.
:::

One share was enough. All three lamps have at least $2$ tenths red, so every mixture has, and $(1, 5, 4)$ has only $1$. What else can be used in this way?

Lights behave like [masses](/read/dev.grp.actions.torsor.points-without-origin). If lamps with the colours $P_1, \dots, P_n$ shine with the amounts $a_1, \dots, a_n$, the colour of the whole is the average

$$\begin{aligned} D &= \lambda_1 P_1 + \dots + \lambda_n P_n , \\ \lambda_i &= \frac{a_i}{a_1 + \dots + a_n} . \end{aligned}$$

The weights have the sum $1$, and none of them is negative. We call such an average a *mixture*. Its usual name is *convex combination*.

Now measure something at each light: the red share, or blue minus red, or any other affine function $f$. It respects averages. Let $m$ be the lowest of the values $f(P_1), \dots, f(P_n)$. Since the weights have the sum $1$,

$$\begin{aligned} f(D) - m = {} &\lambda_1 \bigl( f(P_1) - m \bigr) + \cdots \\ &{} + \lambda_n \bigl( f(P_n) - m \bigr) , \end{aligned}$$

and here no term is negative. With the highest value it is the same the other way round.

> A mixture never reads less than the lowest of its lamps, and never more than the highest.

The formula says a little more. A sum without negative terms is $0$ only if every term is $0$. So if a mixture reads as low as its lowest lamp, then *every* lamp that really shines in it, with $\lambda_i > 0$, has this lowest value. The same holds for the highest.

::drills highest

Nothing here depends on light. The colours $(r, g, b)$ with $r + g + b = 10$ are points of a plane, and the argument works in every affine space whose numbers have a suitable order. One must be allowed to add a number on both sides of $a < b$, and the product of two positive numbers must be positive. A field with such a total order is called *ordered*. Examples are $\mathbb Q$ and $\mathbb R$. In an ordered field all squares are at least $0$, so $1 > 0$ and $-1 < 0$. In $\mathbb C$ the number $-1$ is a square, so $\mathbb C$ cannot be ordered in this way. From now on the numbers come from an ordered field. For colours they are real.

## The other half

Until now all three lamps had to shine on the right. Nothing in the experiment asks for that.

::live geo-between/halves show=carry

Carry lamp $A$ across, to the light $D = (1, 5, 4)$. Then [four parts of $D$ and one part of $A$][^across] look like three parts of $B$ and two parts of $C$:

[^across]: ![across]
  Five parts of light on each side, and the same colour.

$$\begin{aligned} 4\,(1, 5, 4) &+ (6, 2, 2) \\ &= (10, 22, 18) \\ &= 3\,(2, 6, 2) + 2\,(2, 2, 6) . \end{aligned}$$

Solve this for $D$:

$$D = -\tfrac14 A + \tfrac34 B + \tfrac12 C .$$

We have met such equations. The points $A$, $B$, $C$ are not on one line, and so every point $D$ of their plane is an average $aA + bB + cC$ with $a + b + c = 1$ [in exactly one way](/read/dev.geo.affine.determined.three-points). Some of the weights may be negative. Now one can see what this means.

> A negative weight is a positive amount on the other side.

So with three lamps that are not on one line *every* light can be matched. Calculate its three weights, and carry each lamp with a negative weight across. If each lamp stands on one side only, there is no other way, because there are no other weights. Only the brightness of the whole is free. So a single negative weight also proves that $D$ is no mixture of the three lamps.

This proof is the old one. For a light with the red share $r$ the weight of $A$ is $a = \frac{r - 2}{4}$. It is negative exactly if there are less than $2$ tenths red.

:::recall another-way
If you wanted to take light away on the right, you were on the way: one takes it away there by adding it on the left. If you wanted another lamp, this helps as well, as we shall see. And if you saw no way, you were right about the right half alone.
:::

The human eye was measured like this. In the 1920s [William David Wright and John Guild](https://en.wikipedia.org/wiki/CIE_1931_color_space) let people compare the two halves of a round field, with light of a single wavelength on one side and three lamps on the other. If each of the three lamps has a single wavelength too, then for nearly all other pure lights one of them has to be carried across, and so the tables contain negative numbers. That lights add up as we assume here is itself a law found by experiment. It is named after [Hermann Grassmann](https://en.wikipedia.org/wiki/Grassmann%27s_laws_%28color_science%29).

## When does a lamp change sides?

Now let the light on the left change. It goes from $P = (4, 3, 3)$ to $Q = (1, 5, 4)$, in a straight line and at a constant speed. At the time $t$ it is

$$(1 - t)P + tQ , \qquad 0 \le t \le 1 .$$

These points are said to lie *between* $P$ and $Q$. Together they form the *segment* $[P, Q]$. On the way you keep the halves alike all the time.

:::pause
At the beginning lamp $A$ shines on the right, and at the end on the left. When do you have to carry it across? How strongly does it shine at this moment?
+++
The weight of $A$ is $\frac12$ at the beginning and $-\frac14$ at the end, and at the time $t$ it is $\frac12 - \frac34 t$. This is $0$ for $t = \frac23$. At this moment the lamp is off.
:::

The weight of $A$ is an affine function, so it falls evenly from $\frac12$ to $-\frac14$. It is $0$ exactly once, after two thirds of the way. *The lamp changes sides at the moment when it is off.* At this moment [the light lies on the line $BC$][^map], for it is mixed from $B$ and $C$ alone.

[^drift]: ![drift]
  The weights of the three lamps on the way from $P$ to $Q$. The time $t$ runs from $0$ at the left to $1$ at the right.

[^map]: ![map]
  The same way in the plane of the colours.

[The weights of the other two lamps][^drift] change evenly, too. They rise, and on this way they are never $0$. Every affine function $f \colon X \to K$ on an affine space $X$ changes evenly along a segment, or it stays constant there. If $f$ is not constant, its zeros form [a hyperplane](/read/dev.geo.affine.meet.when-flats-meet). The points with $f > 0$ and the points with $f < 0$ are the two *open sides* of this hyperplane.

:::atom geo.between.crossing | To change sides one must cross
Let $f$ be an affine function on $X$ that is not constant, and let $H$ be the hyperplane $\{f = 0\}$. Let $P$ and $Q$ be points that do not lie on $H$.

If $P$ and $Q$ are on the same open side, then $[P, Q]$ does not meet $H$. If they are on different open sides, then $[P, Q]$ meets $H$ in exactly one point, namely for

$$t = \frac{-f(P)}{f(Q) - f(P)} .$$
:::

We have all we need for the proof. If $f(P)$ and $f(Q)$ are both positive, a mixture of $P$ and $Q$ reads at least the lower of the two, and so it is not $0$. For two negative values one looks at the higher one. If the signs are different, then $(1 - t)f(P) + tf(Q) = 0$ has only the solution above, and it lies between $0$ and $1$.

Let the light now wander in straight pieces, from corner to corner, and at last back to the first corner. Lamp $A$ is off at none of the corners. You have kept the halves alike all the time, and you say that you carried lamp $A$ across seven times. Then you have miscounted. Each time the lamp changes sides, and in the end it stands where it stood at the beginning. So the number is even, however tangled the way was.

:::atom geo.between.polygon | A closed path crosses an even number of times
Let $H$ be a hyperplane, and let $P_1, \dots, P_n$ with $n \ge 2$ be points that do not lie on $H$. Put $P_{n+1} = P_1$. Then the number of indices $i$ with $1 \le i \le n$ for which $[P_i, P_{i+1}]$ meets $H$ is even.
:::

With $n = 3$ this says: a line in the plane of a triangle that misses the corners [meets none of the sides or exactly two][^pasch].

[^pasch]: Euclid uses this without saying so. Moritz Pasch [made an axiom of it in 1882](https://archive.org/details/vorlesungenuber00pascgoog): if such a line meets one side, it also meets one of the two others. Here it is a theorem, because we have numbers with an order.

::drills crossing

## Eight ways to place three lamps

Each of the three lamps can stand on the left, beside $D$, or on the right. So there are $2 \cdot 2 \cdot 2 = 8$ ways to place them. For which of these is there a light $D$ such that the halves are alike while all three lamps shine?

::live geo-between/colour-map

:::pause
Seven of the eight ways can be found. In the last one all three lamps stand on the left. Why is there no such light?
+++
On the right there would be no light at all, and on the left there would be four. In the language of weights: three negative numbers cannot have the sum $1$.
:::

The missing way has nothing on the right. Darkness is no mixture of lights. In weights, $a + b + c = 1$ forbids that all three are negative, and it forbids nothing else: $1, 1, -1$ and $3, -1, -1$ have the sum $1$, and so have three times $\frac13$. So the three lines $AB$, $BC$ and $CA$ cut the plane into [seven countries][^countries].

[^countries]: ![countries]
  The signs of the weights of $A$, $B$ and $C$, in this order. A minus stands for a lamp on the left.

Every country has its own equation, and each equation says what lies between what.

- All three on the right: $D$ is a mixture of $A$, $B$ and $C$. *It lies in their triangle.*
- $A$ on the left, $B$ and $C$ on the right: a mixture of $D$ and $A$ is also a mixture of $B$ and $C$. *The segments $[D, A]$ and $[B, C]$ have a common point.*
- $B$ and $C$ on the left, $A$ on the right: $A$ is a mixture of $D$, $B$ and $C$. *Now $A$ lies in the triangle of the others.*

The other countries differ from these only in the names of the lamps.

:::atom geo.between.regions | The countries around a triangle
Let $P_0, \dots, P_n$ be the corners of a triangle, or in general $n + 1$ points that lie in no smaller flat of an affine space of dimension $n \ge 1$. The mixtures of these points are the points whose weights are all $\ge 0$. For each list of $n + 1$ signs there are points whose weights have these signs, except if all signs are negative.

So the $n + 1$ hyperplanes through $n$ of the points divide the rest of the space into $2^{n+1} - 1$ regions.
:::

::drills signs

## More lamps

Here is a fourth lamp, $E = (0, 7, 3)$. It has no red at all. With it the light $D = (1, 5, 4)$ can be shown on the right half:

$$\begin{aligned} 4E &+ B + 3C \\ &= (0, 28, 12) + (2, 6, 2) + (6, 6, 18) \\ &= (8, 40, 32) = 8D . \end{aligned}$$

And still $D = -\frac14 A + \frac34 B + \frac12 C$. This is as true as before, but it no longer proves anything. With four lamps in a plane the weights of $D$ are not determined, and a minus in one recipe does not exclude another recipe without a minus.

> A new lamp spoils no recipe. It can spoil a proof that there is none.

So let any set $S$ of lamps be given, perhaps even an infinite one, from which one may switch on finitely many at a time. They show all mixtures of these lamps. What does the set of all these lights look like?

A simple device helps to see it. Suppose that you have a box that joins only *two* lights, in any ratio. What comes out may be put in again.

:::pause
Five lamps shall shine with the amounts $2, 2, 2, 3, 3$. Can the box make this mixture?
+++
Yes. Join the first two lamps in the ratio $2 : 2$. The result counts as four parts. Join it with the third lamp in the ratio $4 : 2$, then with the fourth in the ratio $6 : 3$, and with the last in the ratio $9 : 3$.
:::

The box can make every mixture. [Switch on the lamps one after the other][^one], with the amounts $a_1, \dots, a_n$, and leave out those that stay off. With $s_k = a_1 + \dots + a_k$ the colour after $k$ lamps is

[^one]: ![one-by-one]
  Five lamps with the amounts $2, 2, 2, 3, 3$. Each new lamp pulls the colour a little towards itself.

$$\begin{aligned} M_k &= \frac{a_1 P_1 + \dots + a_k P_k}{s_k} \\ &= \frac{s_{k-1}}{s_k} M_{k-1} + \frac{a_k}{s_k} P_k . \end{aligned}$$

So $M_k$ lies between $M_{k-1}$ and $P_k$. Each light comes from the one before by joining two, and $M_n$ is the whole mixture. *What holds for two at a time reaches many, one more at a time.*

The box knows nothing but segments. Sets that it cannot leave have a name.

:::atom geo.between.convex | Between, and convex
Let $P$ and $Q$ be points of an affine space over an ordered field. The *segment* $[P, Q]$ is the set of the averages $(1 - t)P + tQ$ with $0 \le t \le 1$.

A set $C$ of points is *convex* if it contains with any two points $P, Q$ the whole segment $[P, Q]$.
:::

A disc is convex, a triangle with its inside, and every flat. Each open side of a hyperplane is convex, for a mixture of two points reads at least the lower of their values and at most the higher. The region between two circles with the same centre is not. The empty set is convex, for it has no two points that could fail. And if convex sets are intersected, the result is convex: two of its points lie in each of the sets, and so does the segment between them.

This also completes the map of the countries. The points with one given list of signs are the intersection of three open sides, so they form a convex set. Seven lists occur, and each of them gives a single piece of the plane.

::drills convex

Now we can describe the lights that the lamps in $S$ can show. A convex set that contains $S$ contains $P_1$, and then $M_2$, $M_3$ and so on, so it contains every mixture. And the mixtures are themselves a convex set. For if one joins two of them, $\sum \lambda_i P_i$ and $\sum \mu_j Q_j$, with the weights $1 - t$ and $t$, one gets an average of all these lamps with the weights $(1 - t)\lambda_i$ and $t\mu_j$. None of them is negative, and their sum is $(1 - t) + t = 1$. *A mixture of mixtures is a mixture.*

:::atom geo.between.hull | The convex hull
Let $S$ be a set of points of an affine space over an ordered field. The set of all averages

$$\lambda_1 P_1 + \dots + \lambda_n P_n , \qquad P_i \in S, \quad \lambda_i \ge 0 ,$$

with $\lambda_1 + \dots + \lambda_n = 1$ is convex, it contains $S$, and it is contained in every convex set that contains $S$. It is called the [*convex hull*][^hull] of $S$.
:::

[^hull]: ![hull]
  Eleven points and their hull. A rubber band around all of them would take this form.

So there are two ways to reach the hull. From inside one mixes the points of $S$. From outside one takes the intersection of all convex sets that contain $S$. In the same way [the subgroup made by some elements](/read/dev.grp.foundations.generated-subgroup.what-you-can-reach) is found from inside by products and from outside by an intersection. If one allows negative weights too, the averages of the points of a non-empty set $S$ fill the smallest flat that contains $S$.

::drills hull

## How does one prove a "no"?

To show that a light can be mixed, one gives a recipe. To show that it cannot, one would have to try all recipes, and a minus in one of them is no proof any more.

Take the four lamps $A$, $B$, $C$, $E$ and the light $T = (1, 4, 5)$. Its red share lies between $0$ and $6$, the lowest and the highest red share of the lamps. Its green share lies between $2$ and $7$, and its blue share between $2$ and $6$. So no single share gives a proof. But one may combine them.

::live geo-between/meter

Blue minus red will do. It reads $-4$ at $A$, $0$ at $B$, $4$ at $C$ and $3$ at $E$. At $T$ it reads $4$. No lamp reads more, and only $C$ reads as much. So in a mixture that reads $4$ only $C$ shines, and $T$ is not $C$. There are also functions that read more at $T$ than at every lamp: twice blue minus three times red reads at most $6$ at the lamps, and $7$ at $T$. In the plane of the colours this is [a line with $T$ on one side][^meter] and no lamp there.

[^meter]: ![meter]
  On the line through $C$ and $E$ the function reads $6$, and at $T$ it reads $7$.

::drills outside

An affine function that is not constant throws a whole space onto a line, as parallel rays throw the shadow of a solid on the ground. It does not matter whether one first mixes and then takes the shadow, or first takes the shadows and then mixes them.

:::atom geo.between.images | Shadows of convex sets
Let $f \colon X \to Y$ be an affine map between affine spaces over an ordered field. Then $f([P, Q]) = [f(P), f(Q)]$ for all points $P$ and $Q$. So images of convex sets are convex, and preimages of convex sets are convex, too. For every set $S$ of points of $X$ the image of the convex hull of $S$ is the convex hull of $f(S)$.
:::

So an affine function with real values, read at all mixtures of finitely many lamps, takes every value from the lowest lamp to the highest, and no other.

If a light cannot be mixed, is there always an affine function that proves it? For finitely many lamps and real numbers there is. Among the mixtures one is nearest to the light. Measure how far a point lies in the direction from this mixture to the light: no lamp reads more than the mixture, and the light does. Why this is so belongs to the question [when a wall fits between two sets](/read/dev.geo.between.wall.sea-and-garden). And if a light can be mixed, how many of the lamps must shine at a time? That question leads to [what few points decide](/read/dev.geo.helly.few.crumbs-and-coin).

## Would a hundred lamps do?

The colours $R$, $G$, $B$ of the red, the green and the blue lamp of an ordinary screen are fixed by [a standard](https://en.wikipedia.org/wiki/SRGB). With respect to them the pure light with a wavelength of $490$ nanometres, a strong blue-green, has the weights $-0.41$ for $R$, $0.64$ for $G$ and $0.77$ for $B$, rounded to two places. So such a screen cannot show this light, and no picture of it there is right. Would more lamps help? How many does one need for all colours?

The region of all colours has [a border that is mostly curved][^border-of-colours]. Let us take the simplest region with a curved border, a disc in the real plane, with the centre $0$ and the radius $1$. Let $Z$ be a colour on the circle, and read $f(P) = \langle P, Z \rangle$ at every colour $P$ of the disc. Since $|P| \le 1$ and $|Z| = 1$,

[^border-of-colours]: ![all-colours]
  The pure lights of the rainbow form the curve, and a straight line of purples joins its two ends. In the triangle lie the colours that a screen can show. The light with $490$ nanometres is the point outside it.

$$\begin{aligned} 0 \le |P - Z|^2 &= |P|^2 - 2\langle P, Z \rangle + 1 \\ &\le 2 - 2 f(P) . \end{aligned}$$

So $f(P) \le 1$. And if $f(P) = 1$, then $|P - Z| = 0$, and $P = Z$.

:::pause
Some lamps with colours in the disc shine together, and the mixture has the colour $Z$. Which lamps are on?
+++
The mixture reads $1$, and no lamp can read more. So every lamp that shines reads $1$, and it has the colour $Z$ itself.
:::

The mixture $Z$ reads $1$, the highest value there is. So every lamp that shines in it reads $1$ too, and [this happens only at $Z$][^border].

[^border]: ![border]
  The line on which $f$ reads $1$ touches the disc only at $Z$. Lamps elsewhere in the disc all read less.

> If all lamps lie in the disc, every colour on the circle needs a lamp of its own.

The circle has infinitely many points, and so neither a hundred such lamps nor a million show the whole disc. But almost the whole disc is cheap. Put $n \ge 3$ lamps [evenly on the circle][^seven]. The sides of the polygon between them have the distance $\cos\frac{\pi}{n}$ from the centre, so every colour up to this distance can be shown. For $n = 23$ this is more than $0.99$.

And yet there are tables in which every colour is a mixture of the same *three* lamps. An international commission laid them down [in 1931](https://en.wikipedia.org/wiki/CIE_1931_color_space), from the measurements of Wright and Guild, and they are still in use. No weight in them is negative. The blue-green light that had the weight $-0.41$ has the weights $0.045$, $0.295$ and $0.660$ there. Even the standard for ordinary screens uses these tables. It fixes the red lamp $R$ by the weights $0.64$, $0.33$ and $0.03$.

:::pause
The border of the region of all colours is curved, too. How can three lamps be enough?
+++
Our proof was about lamps whose colours lie in the disc. Here the region of all colours takes its place, and these three lamps [lie outside it][^around]. No light has such a colour, so nobody can build these lamps. But one can calculate with them.
:::

[^around]: ![three-around]
  The same region, and the three lamps of the tables around it. Their names there are X, Y and Z.

The three lamps of the tables do not exist. Their colours lie outside the region of all colours, so no light has them. Such colours are called [imaginary](https://en.wikipedia.org/wiki/Impossible_color). One measures with three real lamps, carries one of them across where it is necessary, and then converts the weights.

For the disc we can find three such lamps ourselves. Take three lines that touch the circle and form a triangle around the disc, and put a lamp at each corner. The weight of a lamp is $0$ on the opposite side of the triangle and $1$ at the lamp itself. The disc touches the line through this side, and it lies on the same side of this line as the lamp. So nowhere in the disc is the weight negative. One touching line has shown what lamps in the disc cannot do. Three of them show what lamps outside it could do.

Where has the minus gone? Each of the three lamps lies outside the region of all colours, and this region contains all mixtures of real lights. So whoever writes one of the three as an average of real colours needs a negative weight.

> The minus has moved from the colours into the lamps.

[^seven]: ![seven-lamps]
  Seven lamps show at least the shaded disc.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a weight is negative, carry its term to the other side, and ask what the new equation says.
- To prove that a point is no mixture of given points, look for an affine function that reads more there than at each of them.
- Look at the case of equality. A mixture reads the highest value only if every point with a positive weight reads it.
- On a segment an affine function changes its sign only where it is zero.
- If no weight is negative, one can build an average of many points from averages of two.
:::

## Problems

:::write three-others short | Three other lamps
Three lamps have the colours $(5, 5, 0)$, $(0, 5, 5)$ and $(5, 0, 5)$. Which of the lights $(4, 3, 3)$, $(5, 3, 2)$ and $(6, 2, 2)$ can they show? For each light that they cannot show, find a way to make the two halves alike. Then say for every light $(r, g, b)$ whether these lamps can show it.
+++
Call the lamps $P$, $Q$, $R$ in this order, and their weights $p$, $q$, $r'$. Only $Q$ has no red, and the others have $5$ tenths each. So the red share is $5(p + r') = 5(1 - q)$, and $q = 1 - \frac r5$. In the same way $r' = 1 - \frac g5$ and $p = 1 - \frac b5$.

For $(4, 3, 3)$ this gives $p = \frac25$, $q = \frac15$, $r' = \frac25$, so it can be shown. For $(5, 3, 2)$ it gives $p = \frac35$, $q = 0$, $r' = \frac25$. It can be shown, and $Q$ is off. For $(6, 2, 2)$ we get $q = -\frac15$ and $p = r' = \frac35$. It cannot be shown, and $Q$ has to be carried across: five parts of the light and one part of $Q$ give $(30, 15, 15)$, and so do three parts of $P$ with three parts of $R$.

In general no weight is negative exactly if $r$, $g$ and $b$ are all at most $5$. So these lamps show the lights of which no share is greater than one half.
:::

:::write three-meters proof | Three quantities
At each light $(r, g, b)$ one measures three quantities: the largest of the three shares, the difference $r - b$, and the product $rg$. Several lamps are mixed. For each of the three quantities decide: can the mixture have a greater value than every one of its lamps? Can it have a smaller value than every one of them?
+++
*The difference $r - b$* is an affine function. So neither can happen.

*The largest share* is not affine. Suppose that it is at most $m$ at each lamp. Then at each lamp all three shares are at most $m$, and so are the three shares of the mixture, for each share is an affine function. So the value of the mixture is not greater than that of every lamp. But it can be smaller: equal parts of $(10, 0, 0)$ and $(0, 10, 0)$ give $(5, 5, 0)$, and the value falls from $10$ to $5$.

*The product $rg$* is not affine either. The same two lamps have the value $0$, and their mixture has $25$. So the value can be greater. It cannot be smaller. Let $r_i g_i \ge m$ for every lamp, and let $\lambda_i$ be the weights. Multiply out:
$$\begin{aligned} &\Bigl(\sum_i \lambda_i r_i\Bigr)\Bigl(\sum_j \lambda_j g_j\Bigr) \\ &\quad = \sum_{i, j} \lambda_i \lambda_j\, \frac{r_i g_j + r_j g_i}{2} . \end{aligned}$$
Here the terms for $(i, j)$ and $(j, i)$ have been shared equally. For numbers $x, y \ge 0$ we have $\frac{x + y}{2} \ge \sqrt{xy}$. So each fraction is at least $\sqrt{r_i g_j\, r_j g_i} = \sqrt{r_i g_i} \sqrt{r_j g_j} \ge m$, if $m \ge 0$ is the least of the values. The weights $\lambda_i \lambda_j$ are not negative and have the sum $1$, so the whole is at least $m$.

The theorem on affine functions decides only the first case. In the other two cases one half of it is still true, and it needs its own reason.
:::

:::write through-the-corners proof | Lines through the corners
Let $A$, $B$, $C$ be three points of a plane that are not on one line, and let $D$ be a point of the plane that is on none of the lines $AB$, $BC$, $CA$. The line $AD$ may or may not meet the segment $[B, C]$. In the same way the line $BD$ may meet $[C, A]$, and the line $CD$ may meet $[A, B]$. How many of these three things can happen for the same point $D$?
+++
Three or one. Two or none are not possible.

Let $D = aA + bB + cC$ with $a + b + c = 1$. None of the weights is $0$. On the line $AD$ the point $(1 - t)A + tD$ has the weights $tb$ and $tc$ for $B$ and $C$, and $1 - t(b + c)$ for $A$. It lies on the line $BC$ if the last one is $0$. If $b + c = 0$, this never happens. Then $b$ and $c$ have different signs. If $b + c \ne 0$, it happens for one $t$, and the point is
$$\frac{b}{b + c} B + \frac{c}{b + c} C .$$
It lies in $[B, C]$ exactly if neither weight is negative, and this means that $b$ and $c$ have the same sign. So in every case: $AD$ meets $[B, C]$ exactly if $b$ and $c$ have the same sign.

So the question is how many of the three pairs of weights have equal signs. If all three signs are equal, these are three pairs. Otherwise two signs are equal and the third is different, and there is one such pair. Both occur: the first inside the triangle, and the second in the other six countries.
:::

::problem x.geo.between.four-points

:::write thrown-away proof | Lamps that nobody needs
You have finitely many lamps, no two of the same colour. Put a mark on every lamp whose colour can also be mixed from the other lamps. Then throw away all marked lamps at once. Which colours can no longer be shown?
+++
None is lost.

It seems clear at first. A marked lamp $P$ can be replaced, in every recipe, by a mixture of other lamps. But the recipe for $P$ may use another marked lamp $Q$, and the recipe for $Q$ may use $P$. If both are thrown away, neither recipe can be used any more. So one has to ask whether $Q$ can still be mixed when $P$ has gone.

Let $R_1, \dots, R_k$ be the lamps other than $P$ and $Q$, and let
$$\begin{aligned} P &= pQ + \sum p_i R_i , \\ Q &= qP + \sum q_i R_i , \end{aligned}$$
both with weights that are not negative and have the sum $1$. Put the first into the second, and carry what belongs to $Q$ to the other side:
$$(1 - pq)\, Q = \sum (q p_i + q_i) R_i .$$
Here $p \ne 1$, for otherwise $P = Q$. So $p < 1$, and since $q \le 1$, the number $1 - pq$ is positive. Divide by it. The weights on the right are not negative. Their sum is $\frac{q(1 - p) + (1 - q)}{1 - pq} = 1$. So $Q$ is a mixture of the $R_i$ alone.

This means: if a marked lamp is thrown away, every other marked lamp can still be mixed from those that are left. So one may throw away the marked lamps one after the other. Each time no colour is lost, because in every recipe the lamp can be replaced by its own recipe from the lamps that are still there. After finitely many steps all marked lamps are gone.
:::
