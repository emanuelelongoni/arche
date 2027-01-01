title: Where on the track?
question: How many numbers tell you everything?
design: functions-enough
needs: continuous functions, and that they take every value in between; compact sets for two proofs
colour: #1f6f64
form: chapters

# Round the track
@ Can one number say where you are?

It is night. Somewhere on a closed running track you stand still and see nothing. In your hand you hold a device with a display. It shows *one number*, and when you walk, the number changes without jumps. It may be the height above the sea, the temperature, the distance from a tower, or anything else.

Can one build a device whose number always tells you where on the track you are?

:::piece heights
:::

*The track has been cut open and laid flat, so its two ends are the same place.* Pull the points until they show what your device displays. The line marks all the places with one reading. Can you manage that each reading belongs to only one place?

:::try one
What always goes wrong? Show that nearly every reading of the device appears at two places at least.
+++ A hint
Where does the device show its least number, and where its greatest?
+++ Another hint
From the one place to the other there are two ways.
+++ Ours
On the closed track the device has a least reading $a$, at some place $p$, and a greatest reading $b$, at some place $q$. If $a = b$, the device always shows the same. If not, $p$ and $q$ cut the track into two ways from $p$ to $q$. On *each* of them the number goes from $a$ to $b$ without jumps, so it takes all values in between. So each reading strictly between $a$ and $b$ appears on both ways. At best the least and the greatest reading are clear.
:::

It is not that the track has too many places. On a straight road one number is enough, the way from the beginning, and the road has just as many places. (Name each place of the track by its part of a round, a number from $0$ up to but not including $1$. Match the closed road from $0$ to $1$ to it like this: send $\frac1n$ to $\frac1{n + 1}$ for $n = 1, 2, 3, \dots$, and let every other number stay.)

:::try jump
Now the display is allowed to jump. Let a place in a square field be given by two numbers $x$ and $y$, from $0$ up to but not including $1$. Find *one* number from which both can be read off. Where does it jump?
+++ A hint
Write both numbers as decimals.
+++ Ours
Let $x = 0.a_1a_2a_3\dots$ and $y = 0.b_1b_2b_3\dots$, written without an endless row of nines. Show the number
$$z = 0.a_1b_1a_2b_2a_3b_3\dots$$
This row does not end in nines only, for then both rows would do so. So the digits of $z$ are known if $z$ is known, and one reads off $x$ and $y$.

It jumps. Let $y = 0$. At $x = 0.5$ the display shows $0.5$. If $x$ is a little smaller, say $x = 0.4999$, it shows $0.40909090$. So between $0.41$ and $0.5$ nothing is ever shown on this line.

In general the jumps are exactly at the places where at least one of the two numbers is positive and has only finitely many decimals. If one comes to such a number from below, its last digit that is not $0$ becomes smaller by one, and after it only nines follow. In the mixed row every second digit belongs to the other number, so these nines make up for only one eleventh of the loss. In all other cases, also from above, as many first digits as one likes stay the same if one is near enough.
:::

So with jumps one number tells everything about the field, and counting places leads nowhere. *It is the demand not to jump that makes numbers scarce.* From now on every reading depends continuously on the place.

The other way round it is different. A single moving point can pass through every place of a square field with its rim, from a first moment to a last one and without jumping, so that one number, the time, reaches all places. But then it comes to some places more than once.

:::read R:dev.top.compact.peano-curve.yes-and-no | How does one name every point with yes and no?
A walk without jumps that leaves out no place, and what it has to pay for this.
:::

:::found
Some readings *tell everything* about a space if for any two different places at least one of the readings is different.
:::

On the round track two readings are enough, for example the two coordinates on a map. One is not.

:::answer 0
A first answer, however rough. **How many numbers tell you everything?** What does it depend on?
:::

## Wait a little

You have only one device, and it is a poor one. It shows how far east you are. If the track is a circle with the radius $1$, and $\theta$ is the angle at which you are, the device shows $\cos\theta$. Each reading, except for two, belongs to two places. But now you run, always round in the same direction and with a constant speed that you know.

:::try wait
Read the device twice, now and when you have run on by the angle $\alpha$. For which $\alpha$ do the two readings tell where you were?
+++ A hint
What does $\cos(\theta + \alpha)$ contain besides $\cos\theta$?
+++ Ours
The readings are $u = \cos\theta$ and
$$v = \cos(\theta + \alpha) = \cos\theta\cos\alpha - \sin\theta\sin\alpha .$$
If $\sin\alpha \ne 0$, one can calculate $\sin\theta = \frac{u\cos\alpha - v}{\sin\alpha}$. Then both coordinates are known, and so is the place.

If $\alpha$ is a multiple of half a round, then $v = -u$ or $v = u$. The second reading says nothing new.
:::

:::piece delay
:::

*On the left you run, on the right stands the point whose coordinates are the two readings.* As long as the picture on the right does not collapse to a line, it is a track again, only bent.

:::try poor
Now let the device be any other one, with the reading $f(\theta)$ at the angle $\theta$, continuous and not constant. Is there one with which one never finds out the place, whatever $\alpha$ is, and however often one looks?
+++ A hint
It should not notice whether you are at one place or at another one, now and for ever.
+++ Ours
Yes, for example $f(\theta) = \cos 2\theta$. It shows the same at opposite places. If two runners are at opposite places now, they are so at each later time. So all their readings agree for ever, and the device cannot tell which of the two one is.
:::

So a device may be poor. But if it is blind to a symmetry of the motion, no patience helps. If it is not, some more readings can often do what one reading cannot. This is more than a trick with a circle. Floris Takens [showed in 1981](https://arxiv.org/abs/1710.00128) that something similar holds for very general motions. Let the states of a system form a compact smooth space without a border, in which $m$ numbers describe the states near each single one. One step of the motion is a map of this space to itself that can be undone. Let this map, its inverse and the reading be twice continuously differentiable. Then for *generic* pairs of a map and a reading, that is, for all but exceptional ones, $2m + 1$ readings of the single device, taken one after the other, tell the state. (On a circle, for example, a motion that stands still defeats every continuous device, since all its readings repeat the first one.) Why this number, and not $m$?

# Bridges
@ How many numbers does a network need?

A *network* consists of finitely many towns and finitely many roads. A road is like a stretch from $0$ to $1$ whose two ends are two different towns, and roads meet only in towns. You are somewhere, in a town or on the way. When is one number enough?

:::try fork
Three roads leave one town. Show that one number is not enough to tell all places on them apart. Which connected networks can do with one number?
+++ A hint
The device shows $c$ in the town. What does it show a little way out on each of the three roads?
+++ Another hint
What have we learned about a ring of roads?
+++ Ours
Let the display show $c$ in the town. If one number told everything, no other place would have the reading $c$. So on each of the three roads all readings are above $c$, or all are below. So for two of the roads they are on the same side, say above. On both roads the number begins with $c$ and gets larger without jumps. So on both it takes all values a little above $c$. This is a contradiction.

A ring of roads is a closed track, and there one number is not enough either. So in a network with one number at most two roads leave each town, and there is no ring. Let it be connected. Take a longest way along its roads that comes to no town twice. A road from one of its ends to a new town would make it longer, and a road from a town in between to a new town would be a third one there. So the way comes to every town, since the network is connected, and any other road between its towns would make a ring. So the whole network is one single way through all its towns, or just one town. There one number is enough.
:::

Two numbers are a point on a sheet of paper. So two numbers are enough exactly if the network can be *drawn on paper without crossings*. For a network without rings this always works. Draw each connected part in a disk of its own, and begin with one town. Then always add a town that is joined to one already drawn. Only one road leads from it to the towns already drawn, for a second one would make a ring. Draw this road as a straight line from its old end, in a direction that no road there uses yet. Make it shorter than the distance from this end to every other town and to every road that does not begin there, and keep it inside the disk. But it does not always work.

:::piece photo
:::

*Five towns in space, each joined to each other by a straight bridge.* Bridges meet only in a common town. Now take a photograph. Turn the network and look for a photograph on which all its places are still apart.

You will not find one, and it does not help to bend the bridges on the paper either. Usually some two bridges cross, and from a few special sides towns or bridges lie on top of each other. *This network cannot be drawn without crossings*, and neither can the one with three houses and three wells. A drawing without crossings gives [an order of the roads around each town](A:comb.minors.planar) with a certain count of towns, roads and faces, and [for these two networks no order has this count](A:comb.graphs.k5). (The first of these two steps is a theorem on curves in the plane, which we take on trust.) Two numbers are not enough for them. And how many are?

If several roads join the same two towns, first put a new town in the middle of each of them. Then any two towns are joined by one road at most, and nothing else has changed.

:::try curve
Put the towns of any network on the curve of all points $(t, t^2, t^3)$, and join them by straight bridges. Show that no two bridges meet, except in a common town.
+++ A hint
If two bridges met, their ends would lie in one plane.
+++ Another hint
In how many points can a plane meet the curve?
+++ Ours
A plane is given by an equation $ax + by + cz = d$ in which $a, b, c$ are not all $0$. A point of the curve lies in it if $at + bt^2 + ct^3 = d$. This equation has at most three solutions $t$. So *no four points of the curve lie in one plane*.

Suppose that two bridges without a common town had a common point. Two straight lines that meet lie in one plane, so the four ends would lie in one plane. This is impossible. If two bridges have a common town and one further common point, they lie on one line, and so do their three ends. Then a plane through this line and any fourth point of the curve would contain four points. This is impossible too.
:::

:::law Three numbers for every network
For every network, however large and tangled, three numbers are enough: there are three continuous readings that tell all its places apart.
:::

A photograph throws one number away. For networks like the two above some places then always fall together, usually because two bridges cross. In space there is so much room that two thin things usually miss each other. If one asks the same question for surfaces, two of them can cross in four dimensions, and in five they usually miss each other. *This is where $2m + 1$ comes from.* Two things of the dimension $m$ have room to miss each other in $2m + 1$ dimensions. A [theorem of Menger and Nöbeling](A:top.dimension.embedding) says that $2m + 1$ readings are enough for every compact space with a distance that has the finite dimension $m \ge 0$. (The linked theorem asks for countably many places that come near to every place. A compact space with a distance has them: for each $k = 1, 2, 3, \dots$ cover it by finitely many balls of the radius $\frac1k$, and take all their centres. Here the dimension is the [covering dimension](A:top.dimension.covering), which one defines with open sets and without any readings. It is $1$ for a network with at least one road and $2$ for a nonempty compact surface. For the network is a union of finitely many closed roads and single points, and the surface is a union of finitely many closed pieces that are bent squares: around each point take such a piece that has the point in its interior, and by compactness finitely many of these interiors cover the surface. [A road has the dimension $1$ and a square the dimension $2$](A:top.dimension.lebesgue). [Finitely many closed pieces make no larger dimension than the pieces have](A:top.dimension.sum), and [the whole has no smaller dimension than a closed piece](A:top.dimension.closed). The dimension need not be the number of readings that one needs near each place. Where three roads meet, one needs two, although the dimension is $1$.)

For many spaces fewer numbers are enough. The surface of a ball needs three, although near each place two are enough, away from the poles for example latitude and longitude.

:::try pole
Take a single point away from the surface of the ball, say the south pole. Show that now two numbers are enough.
+++ A hint
The longitude alone is a bad reading, for it jumps, and at the north pole it has no value. How does one draw a map on which the north pole is in the middle?
+++ Ours
Let the ball have the radius $1$. Let $r$ be the distance from the north pole along the surface, so $0 \le r < \pi$, and let $\lambda$ be the longitude. Take the readings
$$u = r\cos\lambda, \qquad v = r\sin\lambda .$$
They do not jump where $\lambda$ jumps from $360^\circ$ to $0^\circ$. At the north pole $\lambda$ has no value, but $u$ and $v$ tend to $0$ there. And they tell everything, since $r = \sqrt{u^2 + v^2}$, and if $r > 0$ they give the direction $\lambda$. Only the south pole would be spread over a whole circle. *This one point costs a third number.*
:::

:::read R:dev.top.loops.borsuk-ulam.equally-warm | Why does temperature and pressure not tell where on the earth one is?
At each moment there are two opposite places with the same temperature and the same pressure.
:::

# What does not count
@ What must one tell if some differences do not matter?

In a bag there are two numbers, each between $0$ and $1$. A bag has no order. The bag with $0.2$ and $0.7$ is the same as the one with $0.7$ and $0.2$. A device that reads bags may not use the words "the first number", for there is none.

:::try bag
Find two readings that tell everything about such a bag, and that use only addition and multiplication. What would you do for a bag with three numbers?
+++ A hint
Which equation has the two numbers as its solutions?
+++ Ours
Take the *sum* $s = u + v$ and the *product* $p = uv$. They do not depend on the order. And they tell everything, since $u$ and $v$ are the solutions of
$$x^2 - sx + p = (x - u)(x - v) = 0 .$$
For three numbers multiply out $(x - u)(x - v)(x - w)$. The coefficients are, up to signs,
$$u + v + w, \qquad uv + uw + vw, \qquad uvw .$$
If one knows them, one knows the polynomial, and with it the bag of its zeros. For $n$ numbers the same method gives $n$ readings.
:::

Now for shapes. Three points lie on a table, and you want to tell somebody about the triangle by telephone. Where it lies and how it is turned does not matter, and it may be turned over. Everybody knows that three numbers are enough, the lengths of the three sides. For four points there are six distances. If one says of each which two points it belongs to, [the figure is known](A:geo.motions.congruence). But suppose that the six numbers fall into a bag, and nobody remembers which belongs to which.

:::piece bag
:::

*The kite is on the right, and its bag is written below.* Move your four points until they have the same six distances, without being the same shape.

:::try kite
Is the bag of the six distances enough to know the shape? And for three points?
+++ A hint
Among the distances of the kite there are two pairs of equal ones. Look for another shape with two pairs of equal distances, one that is its own mirror image.
+++ Ours
*No.* The points $(0, 0)$, $(4, 0)$, $(1, 1)$ and $(1, -1)$ form a kite, and the points $(0, 0)$, $(4, 0)$, $(3, 1)$ and $(1, 1)$ a figure with two parallel sides. In both the six distances are $4,\ 2,\ \sqrt2,\ \sqrt2,\ \sqrt{10},\ \sqrt{10}$. But in the kite there is a point with the distances $\sqrt2, \sqrt2, 4$ from the others, and in the second figure there is none.

For three points the bag is enough. A triangle has only three sides, and whichever names one gives to them, one gets the same triangle, perhaps turned over.
:::

So one has to look closely whether the readings tell everything. If they do, one gets much more than one has asked for, at least on a *compact* space. This means that whenever open sets cover the space, finitely many of them already do. For a space with a distance it is the same to say that each sequence of points has a part that tends to a point of the space. The closed track is compact, and so is the square with its rim.

:::law Enough is enough for everything
Let $X$ be a compact space with a distance, and let the continuous functions $f_1, \dots, f_n$ tell all points of $X$ apart. Then every continuous real function $F$ on $X$ can be calculated from them: there is a function $G$ with
$$F(x) = G(f_1(x), \dots, f_n(x)) ,$$
and $G$ is continuous on the set of all rows of readings that occur.
:::

:::try everything
Prove it. Why is there such a function $G$, and why is it continuous?
+++ A hint
If $G$ were not continuous, there would be points $x_1, x_2, \dots$ whose readings tend to those of a point $x$, while $F(x_k)$ stays away from $F(x)$.
+++ Another hint
In a compact space with a distance one can select a part of the sequence that has a limit.
+++ Ours
*There is a $G$.* If a row of readings occurs, it belongs to exactly one $x$. Let $G$ give it the value $F(x)$.

*It is continuous.* Suppose not. Then there are a point $x$, a number $\varepsilon > 0$ and points $x_1, x_2, \dots$ such that $f_i(x_k)$ tends to $f_i(x)$ for each $i$, but $|F(x_k) - F(x)| \ge \varepsilon$ for all $k$. As $X$ is compact, a part of the sequence tends to some point $y$. Along this part $f_i(x_k)$ tends to $f_i(y)$ as well. So $f_i(y) = f_i(x)$ for each $i$, and $y = x$, for the readings tell all points apart. But then $F(x_k)$ tends to $F(x)$ along this part, a contradiction.
:::

Write a bag in order, $u \le v$. The distance of two bags is the larger of the two numbers $|u - u'|$ and $|v - v'|$. (If one pairs the numbers crosswise, the larger difference is at least as large. For let the crossed differences $|u - v'|$ and $|v - u'|$ be at most $r$. Then $u - r \le v - r \le u' \le v' \le u + r \le v + r$. So $|u - u'|$ and $|v - v'|$ are at most $r$ too.) So the bags form the triangle $0 \le u \le v \le 1$ with its rim, and this is a compact space. So for the bag with two numbers the law says: *whatever one can measure on a bag without jumps is a continuous function of the sum and the product.* The larger of the two numbers, for example, is $\frac12\left(s + \sqrt{s^2 - 4p}\right)$.

The law also answers the question about the point that moves through the whole field, from a first moment to a last one. The stretch of all these moments is compact. Suppose that the point came to each place only once. Then its place, that is two numbers, would tell all moments apart. So by the law the time would be a continuous function of the place, and it would be a single reading that tells all places of the field apart. But in the field there is a round track, and there one reading is not enough.

:::try torn
Cut the track open at one place, so that it consists of all angles with $0 \le \theta < 2\pi$, and keep the readings $\cos\theta$ and $\sin\theta$. They still tell everything. Which continuous function on the cut track is not a continuous function of them? What is wrong with the proof?
+++ A hint
Look at the two ends of the cut. Which function has very different values there?
+++ Ours
The function $F(\theta) = \theta$. On the cut track it is continuous. But near $2\pi$ the readings are nearly the same as at $0$, and $F$ is nearly $2\pi$ there and not $0$. So $G$ jumps.

The cut track is not compact. The angles $2\pi - \frac1k$ tend to no point of it. On a compact space readings that tell places apart exactly also tell them apart in a useful way. On other spaces they need not.
:::

:::answer 1
**How many numbers tell you everything?** What have you got to know about the space, and what about the differences that do not count?
:::

:::read R:dev.top.metrisation.completely-regular.all-the-values | What do all functions together know about a space?
What must be added to telling points apart if the space is not compact.
:::

# A few thermometers
@ What do readings at a few places say about all the others?

Up to now there was one place and we asked for many readings. Now there is one reading, the temperature, and it is known at a few places only. What can one say about the others? Without any assumption, nothing. So let us assume that along the ground the temperature changes by at most one degree in each kilometre.

:::piece cones
:::

*Pull the stations.* From each of them the possible temperatures spread out. The two bold lines are the highest and the lowest temperature that is possible at each place, as far as the stations can say. Where they leave the picture, they go on outside.

:::try between
At the kilometre $0$ it is $10$ degrees, and at the kilometre $10$ it is $4$ degrees. What can you say about the kilometre $3$? And what if at the kilometre $10$ it were $0$ degrees?
+++ Ours
From the first station: between $7$ and $13$ degrees. From the second, which is $7$ kilometres away: between $-3$ and $11$ degrees. So it is between $7$ and $11$ degrees.

In the second case the second station says: between $-7$ and $7$ degrees. So it is exactly $7$ degrees. The temperature has to fall as fast as it can along the whole way, and there is no freedom left.
:::

Is everything that one station after the other allows also possible for all of them at once?

:::try highest
Let $L \ge 0$, let $A$ be a set of places in any space with a distance $d$, not empty, and let the readings on $A$ satisfy $|f(a) - f(b)| \le L\,d(a, b)$ for all $a$ and $b$ in $A$. For each place $x$ let $H(x)$ be the least number that the stations allow as a bound from above, that is, the greatest lower bound of all numbers $f(a) + L\,d(a, x)$. Show that $H$ has the right values on $A$ and itself satisfies $|H(x) - H(y)| \le L\,d(x, y)$.
+++ A hint
Why is there a bound from below at all? Compare the station $a$ with a fixed station $b$.
+++ Another hint
Go from $y$ to $x$. By how much can $d(a, x)$ be larger than $d(a, y)$?
+++ Ours
Let $b$ be a station. For each station $a$ we have $f(a) \ge f(b) - L\,d(a, b)$, and $d(a, b) \le d(a, x) + d(x, b)$. So
$$f(a) + L\,d(a, x) \ge f(b) - L\,d(b, x) .$$
So there is a lower bound, and $H(x) \ge f(b) - L\,d(b, x)$. If $x = b$, this gives $H(b) \ge f(b)$. And $H(b) \le f(b)$, for $f(b) + L\,d(b, b)$ is one of the numbers.

For two places $x$ and $y$ and each station $a$ we have $H(x) \le f(a) + L\,d(a, x) \le f(a) + L\,d(a, y) + L\,d(x, y)$. This is true for each $a$, so $H(x) \le H(y) + L\,d(x, y)$. The same is true with $x$ and $y$ exchanged.

No other continuation with the same $L$ is higher anywhere. For if $F$ is one, then $F(x) \le f(a) + L\,d(a, x)$ for each station $a$, and so $F(x) \le H(x)$.
:::

:::law From a few places to all
Let $L \ge 0$, and let $f$ be a real function on a non-empty part $A$ of a space with a distance, with $|f(a) - f(b)| \le L\,d(a, b)$ for all $a, b$ in $A$. Then $f$ can be continued to the whole space with the same $L$. There is a highest continuation and a lowest one, and all others lie between them.
:::

Edward McShane [wrote down this formula in 1934](https://en.wikipedia.org/wiki/Kirszbraun_theorem). It is as explicit as one can wish, and it works in every space with a distance, on the ground, on a network or among bags. For the lowest continuation apply this formula to $-f$ and change the sign of the result. This gives the least upper bound of the numbers $f(a) - L\,d(a, x)$. If two continuations are allowed, their mean is allowed too. So one may take the middle between the highest and the lowest one.

This answers the question above. At *one* new place $x$ every value from the lowest to the highest one is possible. For let $H_{\rm low}$ and $H_{\rm high}$ be the two continuations, and choose $t$ from $0$ to $1$ so that $(1 - t)H_{\rm low}(x) + t\,H_{\rm high}(x)$ is the value that one wants. Take $(1 - t)H_{\rm low} + t\,H_{\rm high}$ with this same $t$ at all places. By the triangle inequality it changes by at most $L$ times the distance too. But values at *several* new places must also fit each other. With $10$ degrees at the kilometre $0$ and $4$ degrees at the kilometre $10$, the stations allow $11$ degrees at the kilometre $3$, and they allow $6$ degrees at the kilometre $4$. Both together are impossible, for this would be a change of five degrees in one kilometre.

:::try forced
There are finitely many stations, and $L > 0$. At which places is there no freedom at all?
+++ A hint
From which station does the highest possible value at $x$ come, and from which one the lowest?
+++ Ours
There is no freedom at $x$ exactly if the highest and the lowest value agree. As there are finitely many stations, the highest value comes from some station $a$ and the lowest from some station $b$. So the condition is
$$f(a) + L\,d(a, x) = f(b) - L\,d(b, x), \qquad\text{that is}\qquad f(b) - f(a) = L\big(d(a, x) + d(x, b)\big) .$$
As $f(b) - f(a) \le L\,d(a, b)$, two things must be true at the same time: $x$ lies *without a detour* between $a$ and $b$, so that $d(a, x) + d(x, b) = d(a, b)$, and between $a$ and $b$ the readings differ as much as is allowed at all. If two such stations are found, the two bounds do agree at $x$. If $x$ is itself a station, take $a = b = x$.
:::

## Two maps, one country

Two weather offices have drawn maps of the temperature along a road of ten kilometres. The map $f_1$ of the first one is good for all $x < 6$, the map $f_2$ of the second one for all $x > 4$. Neither of the maps jumps. *Good* means that at each place the error is less than one degree.

:::try join
Make one map for the whole road, without jumps and with an error of less than one degree everywhere. Now suppose that the offices report the *direction* of the wind, as an angle, with an error of less than $20^\circ$. Does your method still work?
+++ A hint
Between $4$ and $6$ change slowly from the one map to the other.
+++ Another hint
At one place the first office says $350^\circ$ and the second one $10^\circ$. What is the mean?
+++ Ours
Let $w(x)$ be $1$ up to the kilometre $4.5$, fall evenly to $0$ at the kilometre $5.5$, and be $0$ from there on. Take
$$f(x) = w(x)\,f_1(x) + \big(1 - w(x)\big)\,f_2(x) .$$
Where $f_1$ is not known, it has the weight $0$, and this begins already some way before the end of the map. The same is true for $f_2$. So $f$ does not jump. The true value $T$ satisfies $f - T = w(f_1 - T) + (1 - w)(f_2 - T)$, and this is a mean of two errors. So it is less than one degree.

*With directions it fails.* The mean of $350^\circ$ and $10^\circ$ is $180^\circ$, the opposite direction. Between two temperatures the mean lies between them. Between two directions there are two ways round, and the mean of the numbers may choose the wrong one. (Here one can help oneself. Both reports differ from the true direction by less than $20^\circ$, so they lie on an arc of $40^\circ$ around it. Go from the first report along the shorter way to the second one, but only the part $1 - w(x)$ of this way. One stays on the arc, and nothing jumps, for at the ends of the overlap only one of the reports counts.)
:::

The method also works for infinitely many offices, in any space with a distance. Each of them reports without jumps on an open region, and the regions cover the space. Then there are continuous weights, one for each office, none of them negative and with the sum $1$ at each place. Each place outside the region of an office has a neighbourhood on which the weight of this office is $0$, and near each place only finitely many weights are not $0$. The condition on the values at a single place is always the same: *between two allowed values every value must be allowed*, and for points of the plane the same must hold for all points on the straight way between two of them.

:::read R:dev.top.functions.partition.hats | When do local choices give one choice for the whole space?
Weights for any number of overlapping regions, and a choice on the circle that cannot be made.
:::

## More than a number at each place

The wind has two numbers in each place, so it is a point of the plane. Let the distance of two places be measured along the straight line. Suppose that between any two stations the point in the plane moves by at most $L$ for each kilometre of their distance. If one continues each of the two numbers separately, each changes by at most $L$ in each kilometre, and so the point moves by at most $\sqrt2\,L$. Mojżesz Kirszbraun [showed in 1934](https://en.wikipedia.org/wiki/Kirszbraun_theorem) that there is also a continuation for which the point moves by at most $L$. The same is true for a space with any finite number of coordinates in the place of each of the two planes, if all distances are measured along straight lines. For distances along the roads of a network it can fail. Let three roads of the length $1$ leave one town, and send their other ends to the corners of an equilateral triangle with the side $2$. This keeps their distances. The town in the middle would need a point that is at most $1$ away from all three corners. But only the middle of a side is at most $1$ away from both its ends, and its distance from the third corner is $\sqrt3$.

And if nothing is known about how fast the readings change? Then one can still continue every continuous *real* function from a closed set to the whole space, if the space has a distance, or more generally if it is normal. For a point of the plane one continues each coordinate. There is a proof of quite another kind. If $|f|$ stays below a bound, one makes a rough guess that is wrong by at most two thirds of the bound, and corrects it again and again.

:::read R:dev.top.compact.tietze.two-thirds | When does a function extend?
Two thirds, four ninths, eight twenty-sevenths: how the corrections add up.
:::

# Is there a function of two numbers?
@ How much is hidden in the sign $+$?

A calculator has the key $+$ and as many keys as you like for functions of *one* number: a square, a root, a sine, a logarithm, or any continuous function on an interval whose graph you draw yourself. It has no key for multiplication, for that would be a function of two numbers.

:::try product
Calculate $xy$ with this calculator. Also calculate the larger one of $x$ and $y$.
+++ A hint
Square a sum.
+++ Ours
$$xy = \tfrac12\left((x + y)^2 - x^2 - y^2\right) .$$
Multiplying by $\frac12$ or by $-1$ is a function of one number. And
$$\max(x, y) = \tfrac12\left(x + y + |x - y|\right) .$$
:::

So multiplication is no true function of two numbers. It only looks like one. Perhaps this is true of *every* function of two numbers? Let us begin with the simplest calculations.

:::try corners
Which functions on the square $0 \le x, y \le 1$ are of the form $f(x, y) = g(x) + h(y)$? Find a condition on the values of $f$ at the four corners of a rectangle with sides parallel to the axes, such that $f$ has this form exactly if all these rectangles satisfy it. Is $xy$ of this form?
+++ A hint
Add the values at two opposite corners.
+++ Ours
If $f(x, y) = g(x) + h(y)$, then for all $a, b, c, d$
$$f(a, c) + f(b, d) = f(a, d) + f(b, c) .$$
Both sides are $g(a) + g(b) + h(c) + h(d)$. The test is also enough. If it is passed by all rectangles, take $b = d = 0$. Then $f(a, c) = f(a, 0) + \big(f(0, c) - f(0, 0)\big)$, so $f$ is a function of $a$ plus a function of $c$.

For $xy$ the rectangle with the corners $0$ and $1$ gives $0 + 1$ on the one side and $0 + 0$ on the other. So $xy$ is not of this form.
:::

:::try onesum
Next allow one more function outside: $f(x, y) = g\big(\varphi(x) + \psi(y)\big)$ with continuous $g$, $\varphi$ and $\psi$. For positive numbers $xy = e^{\ln x + \ln y}$ is of this kind. Show that on the whole square $0 \le x, y \le 1$ it is not.
+++ A hint
Put $x = 1$. What does this say about $\psi$?
+++ Another hint
Put $x = 0$. On a whole interval of sums $g$ must be $0$. Now make $x$ a little larger than $0$.
+++ Ours
Suppose that $xy = g(\varphi(x) + \psi(y))$. For $x = 1$ we get $y = g(\varphi(1) + \psi(y))$. So $\psi$ takes different values for different $y$. As $\psi$ is continuous, it only rises or only falls, so $\psi\left(\frac12\right)$ lies strictly between $\psi(0)$ and $\psi(1)$.

For $x = 0$ we get $g(\varphi(0) + \psi(y)) = 0$ for all $y$. So $g$ is $0$ on the whole interval between $\varphi(0) + \psi(0)$ and $\varphi(0) + \psi(1)$. The number $\varphi(0) + \psi\left(\frac12\right)$ lies strictly inside it. If $x$ is small, then $\varphi(x) + \psi\left(\frac12\right)$ lies inside it too. So $\frac x2 = g\left(\varphi(x) + \psi\left(\frac12\right)\right) = 0$ for small $x > 0$. This is a contradiction.
:::

One such term is not enough for $xy$. Above there were three, one for each square. But two are enough, for
$$xy = \tfrac14(x + y)^2 - \tfrac14(x - y)^2 .$$
So the question is how many such terms one needs. How many are enough for all functions? It would not surprise anybody if there were functions for which no number of terms is enough.

In his list of problems of the year 1900 David Hilbert asked such a question, as number thirteen. The solutions of the equation $x^7 + ax^3 + bx^2 + cx + 1 = 0$ depend on three numbers. Can one calculate them with functions of only two numbers? He [believed that one cannot](https://en.wikipedia.org/wiki/Hilbert%27s_thirteenth_problem), even if arbitrary continuous functions of two numbers are allowed.

As far as continuous functions are concerned, he was wrong. In 1957 [Vladimir Arnold, nineteen years old and a student of Andrey Kolmogorov](https://en.wikipedia.org/wiki/Vladimir_Arnold), showed that every continuous function of three numbers, each from a closed stretch, can be put together from continuous functions of two numbers. This also holds for a solution of the equation, if $a$, $b$ and $c$ run through three closed stretches and one has chosen a solution for all of them that depends continuously on $a$, $b$ and $c$. (Not for all $a, b, c$ together is there a real solution that does so. Take $a = 0$, $b = 8$ and $0 \le c \le 20$. For $x \ge 0$ the left side is at least $1$. So every real solution is some $-r$ with $r > 0$, and $c = 8r + \frac1r - r^6$. This is positive for $r \le 1$, less than $18$ for $\frac12 \le r \le 2$, and negative for $r \ge 2$, since there $r^6 \ge 32r$. So $c = 0$ needs $r > 1$, and $c = 20$ needs $r < \frac12$. If $c$ grows from $0$ to $20$ and $r$ does not jump, $r$ passes $1$ at $c = 8$, and only later $\frac12$. But $r = \frac12$ belongs to $c = \frac{383}{64} < 8$.) In the same year Kolmogorov showed more. *Besides functions of one number, addition is enough.*

:::law Five sums
There are five continuous functions $\varphi_1, \dots, \varphi_5$ on the numbers from $0$ to $1$, chosen once and for all, with the following property. For *every* continuous function $f$ on the square $0 \le x, y \le 1$ there are five continuous functions $g_1, \dots, g_5$ of one number such that
$$f(x, y) = \sum_{q=1}^5 g_q\big(\varphi_q(x) + \sqrt2\,\varphi_q(y)\big) .$$
:::

There is also such a theorem for $n$ numbers, with $2n + 1$ sums. Here $2n + 1$ is back.

Five readings $\varphi_q(x) + \sqrt2\,\varphi_q(y)$ do more than tell where one is in the square. For that the two ordinary readings $x$ and $y$ are enough. These five are so good that every other continuous reading is a *sum* of continuous functions of the single ones. The proof is short enough to be given completely. It needs two facts about continuous functions. On a closed stretch, and on the square with its rim, a continuous function changes as little as one likes over all pieces that are small enough, wherever they lie. And if continuous functions tend to a limit, with errors that go to $0$ everywhere at the same time, the limit is continuous.

:::answer 2
**How many numbers tell you everything?** Before you see the proof: what do you believe that the five functions $\varphi_q$ look like?
:::

# Five sheets
@ How can sums of functions of one number imitate everything?

Take five sheets of glass, as large as the square. On each of them draw a pattern of small dark squares with narrow bright streets between them. The five patterns are the same but shifted against each other.

:::piece sheets
:::

*Move the point.* In the large square the darker cells are dark on more sheets. On how many of the five sheets does it lie in a dark square?

This is how the patterns are made. Cut the stretch from $0$ to $1$ into $5n$ equal cells and number them. For the sheet $q$ take out all the cells whose number leaves the same remainder as $q$ on division by $5$. These are the streets, and we take them without their ends. What is left are *blocks*, at most four cells long, with their ends. If the first or the last cell is a street, the point $0$ or $1$ is left over, and it is a block by itself. A dark square of the sheet $q$ is a block for $x$ times a block for $y$. (The squares are cut off at the rim. We call what is left a dark square too, even if it is a rectangle with unequal sides, a line or a single point.)

:::try three
Show that each point of the square lies in a dark square on at least three of the five sheets.
+++ A hint
On how many sheets can $x$ alone lie in a street?
+++ Ours
A number $x$ lies in the inside of at most one cell. This cell is a street on only one sheet. So $x$ lies in a street on at most one sheet, and $y$ too. On the other sheets, and there are at least three of them, both lie in blocks.
:::

Three of five, that is a majority. It will decide the matter.

## A number for each dark square

Now we want functions $\varphi_q$ that are constant on each block of the sheet $q$, so that each dark square of this sheet gets *one* number $\varphi_q(x) + \sqrt2\,\varphi_q(y)$. Different squares are to get different numbers.

:::try root
The function $\varphi_q$ has a constant value on each block of the sheet $q$, and these values are different fractions. Show that different dark squares of this sheet have different numbers. Why do we not take $\varphi_q(x) + \varphi_q(y)$?
+++ Ours
Let the values on the blocks be $a$ and $b$ for the one square, and $a'$ and $b'$ for the other one. If $a + \sqrt2\,b = a' + \sqrt2\,b'$ and $b \ne b'$, then $\sqrt2 = \frac{a - a'}{b' - b}$ would be a fraction. But $\sqrt2$ is not a fraction. So $b = b'$, and then $a = a'$. As different blocks have different values, it is the same square.

With $\varphi_q(x) + \varphi_q(y)$ each square would have the same number as its mirror image.
:::

This has to be done for finer and finer patterns, with the same functions $\varphi_q$. One function cannot do this exactly for two patterns of which one is much finer. For a block of the first contains several blocks of the second, and they would all get the same value. So we ask for a little less.

:::law The five functions
There are continuous functions $\varphi_1, \dots, \varphi_5$ and patterns with cells as small as one likes, such that for each of these patterns and each sheet $q$ the following is true. On each dark square of the sheet $q$ the numbers $\varphi_q(x) + \sqrt2\,\varphi_q(y)$ fill an interval or a point, and for different dark squares these intervals have no common point.
:::

*Proof.* Begin with any continuous functions, for example with $\varphi_q = 0$. Improve them step by step.

*One step.* Let the present functions be given, and let $\eta > 0$ be the size of the change that we allow ourselves. Take a pattern whose cells are so small that the functions change by less than $\frac\eta4$ over any five cells that follow one another. On each block of the sheet $q$ replace $\varphi_q$ by a constant fraction that differs by less than $\frac\eta4$ from a value of $\varphi_q$ on this block, and take different fractions for different blocks. Each street has a block on both sides. There join the two values by a straight line. So the new function is continuous. It differs from the old one by less than $\eta$ everywhere. Now each dark square of the sheet $q$ has one number, and different squares have different ones.

*The reserve.* There are finitely many dark squares, so there is a least distance between the numbers of two different squares of the same sheet. Call it $6\delta$. If later the functions are changed by less than $\delta$ in all, then each sum $\varphi_q(x) + \sqrt2\,\varphi_q(y)$ changes by less than $(1 + \sqrt2)\delta < 3\delta$. So the numbers of two different squares cannot meet.

*All steps.* Do one step after the other, with finer and finer patterns. Let the change in the step number $k$ be less than $2^{-k}$, and less than $2^{-k}$ times each of the reserves $\delta$ of the steps before. Then the functions tend to limits $\varphi_1, \dots, \varphi_5$. The errors go to $0$ for all $x$ at the same time, so the limits are continuous, by the second of the two facts. And after each step all later changes together are smaller than its reserve. So for each of our patterns the numbers of different dark squares stay apart. As $\varphi_q$ is continuous and a dark square is in one piece, its numbers fill an interval or a point. $\square$

In all this the function $f$ has not been mentioned. The five functions are ready before anybody asks for $f$.

## Two thirds and a little more

Now let a continuous function $f$ on the square be given, and let $M$ be the greatest value of $|f|$. We assume $M > 0$.

:::try rough
Choose one of our patterns, so fine that on each dark square $f$ changes by less than $\frac M6$. Find continuous functions $g_1, \dots, g_5$ with $|g_q| \le \frac M3$ such that
$$\left| f(x, y) - \sum_{q=1}^5 g_q\big(\varphi_q(x) + \sqrt2\,\varphi_q(y)\big) \right| \le \tfrac56 M$$
for all $x$ and $y$.
+++ A hint
Five sheets vote. At each point at least three of them know $f$ nearly exactly. How much may each of them say?
+++ Another hint
On the interval that belongs to a dark square let $g_q$ be a third of the value of $f$ in the middle of this square.
+++ Ours
Let $g_q$ be constant on each of the finitely many intervals that belong to the dark squares of the sheet $q$, namely a third of the value of $f$ in the middle of the square. The intervals have no common points, so this is possible. Between two intervals join the values by a straight line, and outside continue with constants. So $g_q$ is continuous, and $|g_q| \le \frac M3$.

Now let $(x, y)$ be a point. Choose three sheets on which it lies in a dark square. Each of them adds a third of a value of $f$ in the same small square. Each of these values differs from $f(x, y)$ by less than $\frac M6$. So the three sheets together give $f(x, y)$ with an error of less than $\frac M6$. The other two may say something quite wrong. But each of them says at most $\frac M3$. So the whole error is at most
$$\tfrac M6 + \tfrac M3 + \tfrac M3 = \tfrac56 M .$$
:::

:::try again
Finish the proof.
+++ A hint
What is left over is a continuous function on the square.
+++ Ours
Let $f_1$ be what is left over, $f$ minus the five terms. It is continuous, and $|f_1| \le \frac56M$. Do the same with $f_1$, with the *same* functions $\varphi_q$ and a finer pattern. What is left over then is at most $\left(\frac56\right)^2M$, and the new outer functions are at most $\frac56 \cdot \frac M3$. Go on like this. In the step number $k + 1$ the outer functions are at most $\left(\frac56\right)^k\frac M3$. The sum of these bounds is finite, so for each $q$ the outer functions of all steps add up to a continuous function $g_q$. What is left over tends to $0$. (After $26$ steps it is less than a hundredth of $M$.) So $f$ is equal to the sum of the five terms. If at some step nothing is left over, one is finished at once.
:::

Each round of voting makes the greatest absolute value of the error at most five sixths of what it was, and one repeats it. $\square$

:::try five
Why five sheets? What goes wrong in the vote with four? And how many sheets does a function of $n$ numbers need, if one proves the theorem in this way?
+++ A hint
Each of the numbers can spoil one sheet. How many sheets are then sure, and what part of $f$ may each of them say?
+++ Ours
With four sheets, made with the remainders on division by $4$, only two are sure. If each sheet says half of $f$, the two sure ones give all of $f$. But the two others can add errors of $\frac M2$ each, together $M$, and nothing has been gained. Another part does not help. If each sheet says the part $c \ge 0$ of $f$, even two perfect sheets can leave an error of $|1 - 2c|\,M$, and the two others can add $2cM$. The sum of these two bounds is at least $M$ for every $c$, so this proof does not get started. Two against two decides nothing.

For $n$ numbers take $2n + 1$ sheets. Each number lies in a street on at most one sheet, so at least $n + 1$ sheets are sure. Let each sheet say the part $\frac1{n + 1}$ of $f$, and let the pattern be so fine that $f$ changes by less than $\frac M{2(n + 1)}$ on each dark box. Then $n + 1$ sure ones give $f$ with an error less than this number, and the other $n$ add an error of at most $\frac n{n + 1}M$. Together this is at most $\left(1 - \frac1{2(n + 1)}\right)M$. The factor is less than $1$ and the same at each step, so the errors tend to $0$. *The number $n + 1$ is the smallest majority of $2n + 1$.* (To keep the dark boxes apart, it is enough to have $n$ positive factors in the place of $1$ and $\sqrt2$, such that no sum of them with fractions in front is $0$, unless all these fractions are $0$. Multiply them all by one small positive number, so that their sum is less than $3$. Then the same reserve is enough. One finds such factors one after the other: the sums of those that one has, with fractions in front, can be counted, so there is a number that is not among them.)
:::

So $2n + 1$ has appeared twice, once because two things need room to miss each other, and once because the good sheets have to outvote the bad ones.

And the calculator with the key $+$ can calculate *every* continuous function on the square. As far as continuous functions are concerned, a single function of two numbers is enough, and one can take the one that children learn first.

# What the numbers hide
@ What does it cost to say everything with few numbers?

## Far apart, and the same reading

:::try far
A device shows one number at each place of a square field with its rim, without jumps. The sides are one kilometre long. Show that there are two places with the same reading that are at least one kilometre apart.
+++ A hint
There is a round track in the field.
+++ Another hint
Compare the readings at two opposite places of the track, and walk half a round.
+++ Ours
In the field lies a circle with the diameter of one kilometre. Let $D(z)$ be the reading at $z$ minus the reading at the opposite place. If $D$ is $0$ at the start, we have our two places already. If not, go half a round. Then the two places have changed their roles, so $D$ has the opposite sign. In between it is $0$ somewhere, since it does not jump. Where $D$ is $0$, the two opposite places have the same reading, and they are one kilometre apart.
:::

So one number for the field does not only fail here and there. It confuses places that are as far apart as its sides are long, however cleverly it is chosen.

## The price of digits

No display is exact. Let the places of the field again be given by two numbers from $0$ up to but not including $1$. Suppose that each device shows a number of this kind and cuts it off after two decimals. So it can show $100$ different things, from $0.00$ to $0.99$.

:::try digits
The field is divided into $100 \times 100$ equal small squares, and the left and the lower side belong to each of them. You want to know in which one you are. At least how many devices do you need, also if they are allowed to jump? What does the trick with the mixed digits cost?
+++ Ours
There are $10\,000$ small squares. One device can show only $100$ different things, so it cannot tell them apart, whether it jumps or not. Two devices show $10\,000$ different pairs, and this is just enough: one for $x$ and one for $y$.

The mixed digits put both numbers into one display. But then it needs *four* decimals instead of two. Nothing has been saved.
:::

There are two different prices. Precision is paid in digits, and no trick changes the bill. To do without jumps is paid in numbers, and this bill depends on the form of the space.

The five sums of Kolmogorov have a hidden price too. The functions $\varphi_q$ are nearly constant on very many blocks, and there are such blocks as small as one likes. One can draw them as exactly as one wishes, for the functions after the step number $k$ consist of finitely many straight pieces and differ from the limits by less than $2^{-k}$. For each single $f$ the outer functions $g_q$ are continuous, so errors in the readings that are small enough do little harm. But no precision is enough for all $f$. However exact the readings are, there are two different points so near each other that each of the five readings differs by less than the possible error. Take a continuous $f$ that is $0$ at the one point and $1$ at the other, for example the distance from the first point divided by the distance of the two. Then at least one $g_q$ has to change by $\frac15$ or more between two inputs that the readings do not distinguish.

Could one choose smooth inner functions instead? No. Anatoli Vitushkin [showed in 1964](https://encyclopediaofmath.org/wiki/Composite_function) that inner functions with a continuous derivative cannot do it. However many of them one chooses once and for all, as long as they are finitely many, some function is left out, even one that near each place is given by a power series. Already in 1954 he had shown that for smooth functions Hilbert had suspected the right thing. Call a function *smooth to the order $k$* if it can be differentiated $k$ times. Then for each $k \ge 1$ there are functions of three numbers, smooth to the order $k$, that cannot be put together from functions of two numbers that are smooth to the same order. Whether a function of several numbers is true or only looks like one depends on what is allowed on the way.

## Too many differences

Sometimes no finite number of readings is enough. We call two endless rows near each other if, for some large $N$, they nearly agree in each of their first $N$ members. An endless row $b_1, b_2, b_3, \dots$ of zeros and ones can be told by one number, namely $\frac{2b_1}3 + \frac{2b_2}9 + \frac{2b_3}{27} + \cdots$. Where two rows differ for the first time, this counts for more than all that follows. So different rows have different numbers. And if two rows agree in the first $N$ members, their numbers differ by at most $3^{-N}$, so the number does not jump. But let each of infinitely many people hold a number between $0$ and $1$, one after the other in a row, each independently of the others. Such rows need infinitely many readings. For already the rows in which all numbers after the first $n$ are $0$ cannot be told apart by fewer than $n$ readings. (This follows from [a deep theorem](A:top.dimension.invariance) on the number of coordinates.) A list of readings, one for each person, does it.

If a list of readings $f_1, f_2, \dots$ with values between $0$ and $1$ tells everything about a compact space, one can make a distance out of it: add up the absolute values $|f_j(x) - f_j(y)|$ of the differences, the first with the weight $\frac12$, the second with $\frac14$, and so on. And there are compact spaces for which no list is long enough.

:::read R:dev.top.functions.countable-distance.half-of-the-half | When does a topology come from a distance?
Why a list of readings gives a distance, and a space with too many digits for any list.
:::

If one allows all continuous readings, they tell which places of a compact space with a distance are near each other, in the sense that two such spaces with the same readings can be mapped onto each other without jumps in both directions. The distance itself they need not tell. Two places at the distance $1$ and two places at the distance $2$ have the same readings. One need not even be told what the readings measure. It is enough to know how one adds and multiplies them.

:::read R:dev.top.functions.ring-knows-space.eight-solutions | Can every compact space be found again in its ring of functions?
Somebody hides a space and tells you only how to calculate with its functions.
:::

# Your turn
@ Which readings are enough?

## Four problems

:::try shadows
**Shadows.** On a table lie finitely many points, at most $n$ of them, with $n \ge 1$. A lamp that is very far away throws their shadows on a wall at the edge of the table. You see only at which places there is a shadow. Then the lamp is moved, and the light comes from another direction. Show that after $n + 1$ directions, no two of them the same or opposite, you know all points, if you know $n$. Are $n$ such directions always enough?
+++ A hint
Suppose that two different sets have the same shadows. Take a point $p$ that is in one of them and not in the other. In each direction there is a line through $p$.
+++ Another hint
For the second question and $n = 1$ try two points on one ray of light. For $n \ge 2$ look at the corners of a regular polygon with $2n$ corners, and colour them alternately.
+++ Ours
Let $F$ and $G$ be two different sets of at most $n$ points with the same shadows in $n + 1$ such directions. One of them, say $F$, contains a point $p$ that is not in $G$. For each direction the ray of light through $p$ ends in a shadow. So on this line there is also a point of $G$. These are $n + 1$ different lines through $p$, and no two of them have another common point. So $G$ has at least $n + 1$ points, a contradiction.

*There are always $n$ directions that are not enough.* For $n = 1$ take two different points on one ray of light. Now let $n \ge 2$. Take a regular polygon with $2n$ corners, and number the corners in order round the rim from $0$ to $2n - 1$. We count on round the rim, so that the numbers $j$ and $j + 2n$ mean the same corner. This does not change whether a number is even. Let $F$ be the corners with an even number and $G$ those with an odd one. The sides of the polygon have $n$ different directions. Look at the side from the corner $0$ to the corner $1$. The reflection in the line that halves this side at a right angle carries the corner $j$ to the corner $1 - j$. So the line through these two corners is parallel to the side, and of the two numbers one is even and the other is odd. The same is true for the directions of the other sides. So in these $n$ directions $F$ and $G$ have the same shadows.
:::

:::piece hexagon
:::

*Three dark points and three bright ones.* Turn the table. In how many directions of the light do the two sets have the same shadows? Alfréd Rényi proved such a theorem [in 1952](https://arxiv.org/abs/1406.0781), and Aladár Heppes carried it over to higher dimensions in 1956.

:::try clock
**A clock with equal hands.** The two hands of a clock start together at twelve and turn evenly, in twelve hours the hour hand once and the minute hand twelve times. Somebody has made them equally long and equally thick. At how many moments from $0$ o'clock until just before $12$ o'clock can one not tell the time? Does it help to look again one minute later?
+++ A hint
Measure the position of a hand by the part of a round, a number from $0$ up to $1$. If the hour hand is at $h$, where is the minute hand? When would the exchanged position also be a time?
+++ Ours
If the hour hand is at $h$, with $0 \le h < 1$, the minute hand is at $12h$, up to whole rounds. The time is not clear if the exchanged position also belongs to a time. Then $h$ and $12 \cdot 12h$ differ by a whole number, so $143h$ is a whole number. This gives $h = \frac k{143}$ with $k = 0, 1, \dots, 142$, that is $143$ moments. But if the two hands lie on top of each other, both readings give the same time. This happens if $11h$ is a whole number, so $11$ times, and as $143 = 11 \cdot 13$, these moments are among the $143$. So *at $132$ moments one cannot tell the time.*

It helps to look again. In one minute the one hand moves twelve times as far as the other. Exactly: if the hour hand has moved by $\delta$, then in the one case the hands are at $h + \delta$ and $12h + 12\delta$, and in the other at $12h + \delta$ and $h + 12\delta$. As the hands were at different places before, these pairs are the same only if $h + \delta$ and $h + 12\delta$ differ by a whole number, so if $11\delta$ is a whole number. This does not happen within the first hour. It is the runner with one poor device who has to wait a little.
:::

:::piece table
:::

:::try fill
**A table of sums.** In a table with $m \ge 1$ rows and $n \ge 1$ columns each row and each column has a hidden number, and in each cell stands the sum of the two. Some of the cells are covered. *Which cells must one see to know the whole table?* How few can they be?
+++ A hint
If three corners of a rectangle are known, so is the fourth.
+++ Another hint
Make a network: a town for each row and one for each column, and a road for each cell that one sees.
+++ Ours
Each cell belongs to one row and one column. Make a network with $m + n$ towns, one for each row and each column. A cell that one sees is a road from its row to its column.

*If the network is connected, the whole table is known.* Give the first row any number, say $0$. If one knows the number at one end of a road, one knows it at the other end, since the sum stands in the cell. So one gets all numbers one after the other. The first number was perhaps wrong. But if one makes all row numbers larger by $c$ and all column numbers smaller by $c$, no sum changes. So all cells are right.

*If it is not connected, something remains open.* Take one of its connected parts, make the row numbers in it larger by $1$ and the column numbers in it smaller by $1$. No cell that one sees changes. But some other cell does. Take a town in this part and one outside it. If one of them is a row and the other a column, their cell changes. If both are rows, take any column. It lies in the part or outside it, and so its cell with one of the two rows changes. For two columns it is the same.

Without roads the $m + n$ towns are $m + n$ separate parts, and each new road makes their number smaller by at most one. So to connect them one needs at least $m + n - 1$ roads, and so many are enough. So one has to see $m + n - 1$ cells, for example the first row and the first column.
:::

:::try hidden
**Three hidden numbers.** Somebody thinks of three real numbers and tells you their sum, the sum of their squares and the sum of their cubes. Do you know the three numbers? Is it enough to know the first two of these sums?
+++ A hint
Three other readings are enough: $u + v + w$, $uv + uw + vw$ and $uvw$.
+++ Another hint
Multiply out $(u + v + w)^2$, and then $(u + v + w)^3$.
+++ Ours
Let $p_1, p_2, p_3$ be the three sums. The first of the three other readings is $e_1 = p_1$. From $(u + v + w)^2 = p_2 + 2(uv + uw + vw)$ we get
$$e_2 = uv + uw + vw = \tfrac12\left(p_1^2 - p_2\right) .$$
For the cubes use $u^3 - e_1u^2 + e_2u - e_3 = 0$ with $e_3 = uvw$, since $u$ is a zero of the polynomial. The same is true for $v$ and $w$. Add up the three equations: $p_3 - e_1p_2 + e_2p_1 - 3e_3 = 0$. So $e_3 = \frac13(p_3 - e_1p_2 + e_2p_1)$. So one knows the polynomial, and with it the three numbers, but not who is the first.

Two sums are not enough. The numbers $0, 4, 5$ and the numbers $1, 2, 6$ both have the sum $9$ and the sum of squares $41$.
:::

## Still open

*The torn network.* Take a network with $n$ towns, $n \ge 3$, in which only counts which towns are joined. Make $n$ cards. On each of them one town with its roads is left out, a different one each time, and the names of all other towns are wiped out. So a card shows only the form of what is left. Equal cards are all kept. Do the $n$ cards tell the form of the whole network? This is the [reconstruction conjecture](https://mathworld.wolfram.com/GraphReconstructionConjecture.html) of Paul Kelly and Stanisław Ulam. Brendan McKay checked it with a computer for all networks with at most $13$ towns. A [survey of April 2026](https://arxiv.org/abs/2604.16567) presents it as a conjecture still.

*Hilbert's question, taken strictly.* The solutions of the equation $x^7 + ax^3 + bx^2 + cx + 1 = 0$ are algebraic functions of $a$, $b$ and $c$. Can they be put together from *algebraic* functions of two numbers? The theorem on the five sums does not help here, for its functions are far from algebraic. This question [has not been answered](https://en.wikipedia.org/wiki/Hilbert%27s_thirteenth_problem).

:::found
- One number without jumps cannot tell all places of a closed track. With jumps one number is enough for the track, and for a square field too
- One poor device that is read twice can be as good as two
- For every network three numbers are enough, and for some of them two are not
- The sum and the product tell everything about a bag with two numbers, but a bag with the six distances of four points need not give away their shape
- On a compact space readings that tell all places apart determine every other reading, continuously
- One reading in real numbers that is known at some places of a space with a distance, and there changes by at most $L$ times the distance, can be continued to the whole space with the same $L$
- On a space with a distance, continuous choices on open regions that cover it can be joined with weights, if the allowed values at each point form a convex set
- Every continuous function on the square can be calculated with functions of one number and addition, and five is the first number of sheets with a sure majority
- What this costs: digits, smoothness, and places far apart with the same reading
:::

:::answer 3
**How many numbers tell you everything?** Read your earlier answers. What would you say now to somebody who wants to manage with a single number?
:::

:::ours
If a reading may jump, one number tells everything about a place in the field, and the question is empty. It gets its meaning by the demand that near places have near readings. Then the number of readings that one needs is a property of the space: one for a road, two for a closed track, three for some networks and for the surface of a ball. To describe a space near each of its places fewer may be enough than to tell all its places apart.

Readings are enough if any two different places differ in one of them. On a compact space this has a strong consequence: all other continuous readings can then be calculated from these, and small errors remain small if the first readings are exact enough. Without compactness this can fail.

To calculate from several numbers, addition is enough besides functions of one number. This is a theorem on continuous functions. If every step has to be smooth to a fixed order $k \ge 1$, there are functions of three numbers, smooth to the same order, for which it is not enough. So the answer to "how many" always depends on what one allows: jumps or none, smooth or only continuous, exact readings or readings with two decimals.
:::
