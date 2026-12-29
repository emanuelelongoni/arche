title: Corners, walls and water
question: How many corners can the walls make?
design: polytopes
needs: linear equations and inequalities, binomial coefficients, polynomials and their zeros; that a continuous function has a largest value on a closed bounded set
colour: #2d6b1f
form: chapters

# A hundred cuts
@ What can a knife do?

On the table lies a cube of cheese. It has $6$ walls and $8$ corners. With a straight cut you take off one corner. Now there is a new wall, a small triangle. One corner has gone, and three have come.

Cut again, and again. A small cut like this one adds one wall. A deep one brings a new wall too, but it may take old walls away. *How many corners can a piece of cheese have that has a hundred walls?*

:::piece cheese
:::

*Choose a corner, choose how deep the knife goes, and cut.* Keep an eye on the two numbers.

In the plane there is nothing to ask. A sheet of paper with straight sides and no dents has as many corners as sides, for each side has two ends, and two sides meet at each corner. So a hundred sides make a hundred corners.

In space at least three walls meet at a corner, and three walls that meet in a single point make no second one. This gives a first bound.

:::try threes
How many ways are there to choose three of a hundred walls? Then look at one wall alone, and find a much better bound.
+++ A hint
What kind of figure is one wall? What are its sides?
+++ Ours
There are $\frac{100 \cdot 99 \cdot 98}{6} = 161\,700$ ways, so there are at most so many corners.

But one wall is a polygon. At each of its sides another wall begins, and different sides belong to different walls. So it has at most $99$ sides and at most $99$ corners. All walls together have at most $100 \cdot 99$ corners, and there each corner of the solid is counted at least three times. So there are at most $3300$.
:::

So much for what cannot be. And what can the knife do?

:::try knife
A cut takes off exactly one corner, at which three edges meet, and goes through no other corner. Show how the numbers of corners, edges and walls change. How many corners do you have after such cuts when there are $100$ walls?
+++ A hint
Where does the knife meet the three edges?
+++ Ours
The knife crosses each of the three edges once. So there are three new corners and one has gone: two more. The three edges have become shorter, and the triangle brings three new ones: three more edges. And there is one more wall.

At each new corner three edges meet again, so one can go on. From $6$ walls to $100$ it takes $94$ cuts, and there are $8 + 2 \cdot 94 = 196$ corners.
:::

Between $196$ and $3300$ there is a lot of room. With a deeper cut one can take off a whole edge, or half of the cheese. Does that ever bring more than two corners?

:::answer 0
**How many corners can the walls make?** Try some cuts, and guess. Then say what makes you believe it.
:::

Before we go on, it should be clear what we speak of. A wall of the cube says something about the points of the cube: one coordinate is at most $1$, or at least $0$. The new wall may say that $x + y + z$ is at most $\frac52$. So the cheese is a list of demands.

:::law What a solid is
A *solid* is the set of all points that meet a finite list of demands. Each demand says that some sum such as $ax + by + cz$, with fixed numbers, is at most a fixed number. The solid is bounded, and it contains some small ball. A *wall* is the set of its points where a demand is met with nothing to spare. No demand on the list is superfluous.
:::

Such a solid has no dents and no holes, for with two points it contains everything between them. And each demand has a wall, or it would not be needed. So we ask: *how many corners can a list of a hundred demands produce?*

# Into the water
@ What can one count while a solid sinks?

A hundred walls are too many to look at. So let us look at one corner after the other. Hang the solid on a thread and let it down into the water, slowly and without turning it. We hang it so that no two corners touch the water at the same moment.

Whenever a corner reaches the water, stop. Some of its edges are already under water. They come from below and *arrive* here. Others leave upwards. Count the ones that arrive.

:::piece water
:::

*Let the solid sink.* Then turn it, and let it sink again. Which numbers change, and which do not?

At the first corner no edge arrives, and at the last one all do. In between there are corners with one and corners with two. How many of each there are seems not to depend on how the solid hangs. That is strange. If one turns the cheese far enough, other corners come first, and at most corners something else is counted. But for the solids in this picture the totals stay.

We call a solid **simple** if exactly three edges and three walls meet at each corner. The cube is simple, and it stays simple under cuts that go through no corner. A pyramid over a square is not, because of its tip.

:::try up
Show that from a corner of a simple solid that is not the highest at least one edge goes up.
+++ A hint
At the corner three walls meet. Each lies in a plane. For a point of the solid let $y_1$, $y_2$, $y_3$ be its distances from these three planes. How does the height depend on them?
+++ Another hint
What are $y_1, y_2, y_3$ along an edge?
+++ Ours
Put the origin at the corner. Then on the side of the solid each distance is a linear function of the point. The three can serve as coordinates, since the three planes have only the corner in common. The height is a linear function, so there are numbers $c_1, c_2, c_3$ with
$$\text{height} = \text{height of the corner} + c_1y_1 + c_2y_2 + c_3y_3 .$$
On each of the three edges two of the distances are $0$ and the third one grows. If all three edges went down, $c_1, c_2, c_3$ would be negative. But in the whole solid $y_1, y_2, y_3$ are at least $0$. So each other point would be lower than the corner, and it would be the highest.
:::

This is special. Whoever climbs a mountain range and always goes up may end on a small peak and see a higher one. On a solid without dents this cannot happen. *What looks like the top from close by is the top.* The same holds on each single wall, which is a polygon.

:::try tops
Let a simple solid sink. Each wall has one highest corner. At how many walls is a corner the highest one if no edge arrives there, if one arrives, if two do, if three do?
+++ A hint
Three walls meet at the corner, and each contains two of the three edges.
+++ Ours
A corner is the highest of a wall exactly if both of its edges in this wall arrive, for from a corner of a polygon that is not the highest a side goes up. The three walls at a corner belong to the three pairs of edges. If none or one of the edges arrives, there is no such pair. If two arrive, there is one, and if three arrive, there are three. So the answers are $0, 0, 1, 3$.
:::

Now everything can be counted. Let $h_i$ be the number of corners at which exactly $i$ edges arrive.

:::try count
A simple solid has $n$ walls. Find $h_0$, $h_1$, $h_2$, $h_3$, the number of corners and the number of edges.
+++ A hint
Count each wall once, at its highest corner.
+++ Another hint
That gives $h_2$. For $h_1$ let the solid sink upside down.
+++ Ours
From each corner but the highest an edge goes up. So there is only one corner where all three arrive, and $h_3 = 1$. Each wall has exactly one highest corner. So $n = h_2 + 3h_3$, and $h_2 = n - 3$.

This is true however the solid hangs. So it is true upside down as well. There the edges that arrived leave, and those that left arrive. So corners with one edge and corners with two exchange their parts, and $h_1 = n - 3$ too. In the same way $h_0 = 1$.

Together there are $1 + (n-3) + (n-3) + 1 = 2n - 4$ corners. Each edge arrives at exactly one corner. So there are $(n - 3) + 2(n-3) + 3 = 3n - 6$ edges.
:::

So the totals do not depend on how the solid hangs, because they are fixed by the number of walls. And for a hundred walls there is no choice at all.

:::law Simple solids
Each simple solid with $n$ walls has $2n - 4$ corners and $3n - 6$ edges.
:::

No cut is cleverer than another, as long as it avoids the corners. Only the number of walls counts that are there in the end. And if it does not avoid them?

:::try blunt
Show that for every solid in space, simple or not,
$$\text{corners} - \text{edges} + \text{walls} = 2 .$$
Then show that a solid with $n$ walls never has more than $2n - 4$ corners.
+++ A hint
For simple solids check it. Then take a solid that is not simple, and cut off a little at each corner.
+++ Another hint
For the second claim: at each corner at least three edges meet, and each edge has two ends.
+++ Ours
For a simple solid $(2n - 4) - (3n - 6) + n = 2$.

Now take any solid, and at each corner cut off a bit so small that the cuts do not meet each other. If $k$ edges meet at a corner, then a cut there brings $k$ corners in place of one, $k$ new edges and one new wall. The sum changes by $(k - 1) - k + 1 = 0$. After all the cuts each corner lies on one shortened edge and on two sides of a cut. So three edges meet there, and the solid is simple. So its sum is $2$, and it was $2$ before.

Let there be $V$ corners and $E$ edges. Count the ends of the edges: $3V \le 2E$. So $V = 2 + E - n \ge 2 + \frac32V - n$, and this gives $V \le 2n - 4$.
:::

The equation is due to Leonhard Euler. The water shows why it holds: at a corner of a simple solid with $i$ arriving edges, corner minus edges plus walls gives $1, 0, 0, 1$. *Only the first and the last corner count.*

So a hundred walls make at most $196$ corners, and the plain knife that takes off one corner at a time is as good as any.

:::answer 1
**How many corners can the walls make?** In the plane $n$, in space at most $2n - 4$. What did the proof use of the three dimensions? What would you expect if there were more of them?
:::

# Two walks
@ What is a solid that nobody can see?

Ada walks in a yard with three walls, and Ben in another one. Where Ada stands is told by two numbers, and where Ben stands by two more. So the two of them together are one point with *four* coordinates. The walls of the yards are six demands on these four numbers.

Whatever is a list of numbers under a list of demands of this kind, we call a solid, with walls and corners as before. Only a picture is missing. The four numbers may as well be amounts of flour, sugar, butter and eggs.

:::law In any dimension
A *solid of dimension $d$* consists of all points $(x_1, \dots, x_d)$ that meet a finite list of demands, each of which says that a sum $a_1x_1 + \dots + a_dx_d$ is at most a fixed number. It is bounded, and it contains a small ball. No demand is superfluous.

A point of it is a *corner* if there is no straight line through it on which all demands that are met there with nothing to spare remain so.
:::

If at a point of the cube only one demand is met with nothing to spare, we can move away on the wall. With two we can move along an edge. With three we are stuck, and that is a corner.

When are Ada and Ben stuck, both together? When each of them stands in a corner. So there are $3 \cdot 3 = 9$ corners. And $2 \cdot 6 - 4$ is only $8$. *With four numbers the walls can do more.*

:::piece yards
:::

*Choose the two yards, and let the solid sink.* Each corner is a pair, a corner of the one yard and a corner of the other. From it four edges lead away: Ada walks along one of her two walls and Ben stands still, or the other way round.

If each yard has $50$ sides, there are $100$ walls and $2500$ corners. Is that the best?

## At a corner

We need to know how a solid looks near a corner if one cannot look. Call it **simple** if at each corner exactly $d$ walls meet. Let $v$ be a corner of a simple solid, and for a point $x$ let $y_1, \dots, y_d$ be what $x$ has to spare in the $d$ demands that belong to the walls at $v$.

These numbers determine the point. For if $x$ and $x'$ had the same ones, then on the line through $v$ in the direction from $x$ to $x'$ all $d$ demands would stay met with nothing to spare, and $v$ would be no corner. So $y_1, \dots, y_d$ can serve as coordinates. The corner is $(0, \dots, 0)$. In the whole solid all $y_i$ are at least $0$, and close to $v$ this is the only condition, for all other demands have something to spare at $v$.

So near a simple corner every solid of dimension $d$ looks the same, like a corner of the cube. There are $d$ edges, and on each of them one of the $y_i$ grows while the others stay $0$. And *any $k$ of the edges span exactly one face of dimension $k$*. By a **face** we mean all points of the solid that lie on certain chosen walls, if there are any. Here one chooses the $d - k$ walls that contain the $k$ edges. The faces of dimension $0$ are the corners, those of dimension $d - 1$ are the walls, and with no wall chosen one gets the solid itself.

Now it can sink. Any linear function may be the height, as long as it has different values at all corners.

:::try top
Show that each face of a simple solid has exactly one highest point, and that this is a corner. Show that a corner of a face is its highest one exactly if all of its edges in this face arrive.
+++ A hint
There is a highest point. If it is no corner, one can move from it in both directions.
+++ Another hint
For the second claim write the height with the coordinates $y_i$, as in space.
+++ Ours
A face is closed and bounded, so the height has a largest value on it, at some point $x$. If $x$ is no corner, there is a line through $x$ on which all demands that are met with nothing to spare remain so. One can follow it a little in both directions and stays in the face. So the height does not change on it, or it would be larger on one side. Follow the line until one more demand has nothing to spare. This happens, since the solid is bounded. The point there is as high as $x$ and lies on more walls. If it is still no corner, go on. After finitely many steps one is at a corner that is as high as $x$.

Clearly all its edges in the face arrive there. Conversely let $v$ be a corner of a face, and let all its $k$ edges in the face arrive. On the face only the $k$ coordinates that belong to them can be different from $0$, and they are not negative. The height is the height of $v$ plus a sum $\sum c_iy_i$ with $k$ negative numbers $c_i$. So every other point of the face is lower than $v$. In particular there is only one highest point.
:::

So a corner at which $i$ edges arrive is the highest corner of $\binom ik$ faces of dimension $k$, one for each choice of $k$ arriving edges. And each face is counted once.

:::law What the water counts
Let $h_i$ be the number of corners of a simple solid of dimension $d$ at which exactly $i$ edges arrive. Then the number of its faces of dimension $k$ is
$$f_k = \sum_i \binom ik h_i .$$
The numbers $h_i$ are the same for every height, and $h_i = h_{d-i}$.
:::

:::try same
Derive the last sentence from the equation.
+++ A hint
Begin with $k = d$, then $k = d - 1$.
+++ Ours
The equation for $k = d$ is $1 = h_d$. For $k = d - 1$ it is $f_{d-1} = h_{d-1} + dh_d$, so this gives $h_{d-1}$. In general the equation for $k$ contains $h_k$ with the factor $1$, and else only $h_i$ with $i > k$, which are known already. So the numbers of the faces determine all $h_i$, and the numbers of the faces know nothing of any height.

Now turn the height round. Where $i$ edges arrived, $d - i$ arrive now. So $h_i$ becomes $h_{d-i}$. But the numbers have not changed.
:::

For the solid of Ada and Ben with two triangles the numbers are $1, 2, 3, 2, 1$. Max Dehn found these equations in 1905 for the dimensions $4$ and $5$, and Duncan Sommerville in 1927 for all.

## Pairs of walls

:::try four
Let a simple solid of dimension $4$ have $n$ walls. Show that it has at most $\frac{n(n-3)}2$ corners. When does it have exactly so many?
+++ A hint
Find $h_4$, $h_3$ and $h_1$ first. Only $h_2$ is left.
+++ Another hint
A face of dimension $2$ lies on exactly two walls. How many pairs of walls are there?
+++ Ours
We have $h_0 = h_4 = 1$. The number of walls is $n = h_3 + 4$. So $h_1 = h_3 = n - 4$. The number of faces of dimension $2$ is
$$f_2 = h_2 + 3h_3 + 6 .$$
Each of them consists of the points that lie on two certain walls, and two walls have at most one such face in common. So $f_2 \le \frac{n(n-1)}2$. Hence
$$h_2 \le \frac{n(n-1)}2 - 3(n-4) - 6 = \frac{n(n-1)}2 - 3n + 6 ,$$
and there are $2 + 2(n-4) + h_2 \le \frac{n(n-1)}2 - n = \frac{n(n-3)}2$ corners.

There are exactly so many if any two walls meet. Each pair of walls that do not meet costs one corner.
:::

In Ada's yard two walls that are not neighbours do not meet, and in Ben's neither. That is what they lose. A hundred walls could make $4850$ corners, if each wall met each other one.

In space only one solid is of this kind, if it is to be simple: with $n$ walls there are $3n - 6$ edges, and this is less than the number of pairs as soon as $n > 4$. Only the tetrahedron is left. Should it be different in dimension $4$?

# A solid of curves
@ Is there a solid in which each two walls meet?

One can hardly search for a solid that one cannot see. So let us take points that we know well from elsewhere. Our points are now *functions*,
$$f(t) = a + bt + ct^2 + dt^3 + et^4 .$$
Fix some numbers $t_1 < t_2 < \dots < t_n$, at least five of them, for instance $1, 2, \dots, n$. We take all these functions that satisfy
$$f(t_1) \ge 0, \quad f(t_2) \ge 0, \quad \dots, \quad f(t_n) \ge 0 \quad\text{and}\quad f(t_1) + \dots + f(t_n) = 1 .$$

That is a solid. The unknowns are the five coefficients, and the last equation fixes one of them by the others, so there are four free numbers. Each demand is linear, as the $t_i$ are fixed and only $a, \dots, e$ vary. The solid is bounded, because all the values $f(t_i)$ lie between $0$ and $1$, and five of them determine a polynomial of degree at most $4$ by fixed linear formulas, so that the coefficients are bounded too. In the middle lies the constant function $\frac1n$, which meets all demands with something to spare. And no demand is superfluous. Take $(t - t_i)^2$ and subtract a very small number. This is negative at $t_i$ and positive at all other $t_j$. Divided by the sum of its values, it violates the demand $i$ and no other.

The wall number $i$ consists of the functions with $f(t_i) = 0$. *To touch a wall means to have a zero there.* And what are the corners?

:::try zeros
Show that the corners are those functions of the solid that have four zeros among the numbers $t_i$.
+++ A hint
If $f$ has fewer zeros there, find a function $g$ such that $f + \varepsilon g$ and $f - \varepsilon g$ are in the solid for some $\varepsilon > 0$.
+++ Ours
Let $f$ have only $k \le 3$ zeros among the $t_i$. The polynomials $g$ of degree at most $4$ that are zero at these $k$ places have at least two free coefficients. The condition $g(t_1) + \dots + g(t_n) = 0$ takes away one at most. So there is such a $g \ne 0$. For small $\varepsilon$ the functions $f \pm \varepsilon g$ still are positive at the other $t_i$. So $f$ can move on a line without leaving its walls, and it is no corner.

Let $f$ have four zeros among the $t_i$. More are impossible, since $f \ne 0$ has a degree of at most $4$. Two functions with the same four zeros are multiples of each other, and as the sum of their values is to be $1$, they are equal. So $f$ is stuck, and it is a corner.
:::

So one gets a corner by choosing four of the $t_i$. The curve goes through the axis there, and it is fixed but for its size and its sign. But not every choice will do. At all other $t_i$ the curve must be *above* the axis.

:::piece curve
:::

*Choose four of the seven points.* When is the curve above the axis at all three others? In between it may go below. There are $35$ choices. Find all that make a corner.

:::try neighbours
Which choices of four are corners? Write the numbers $1, \dots, n$ round a ring, so that $n$ and $1$ become neighbours.
+++ A hint
At each of the four zeros the curve changes from one side of the axis to the other.
+++ Another hint
Between two numbers that have not been chosen, how many zeros may there be?
+++ Ours
A polynomial of degree $4$ with four different zeros changes its sign at each of them and nowhere else. The points that are not chosen must all lie on the same side. If it is the lower side, turn the curve over. So the condition is: *between two points that are not chosen there is an even number of chosen ones.*

So in the row the chosen numbers form blocks without a gap, and each block has an even length, except that a block at the beginning and one at the end may be odd. But all together are four. So if one of these two is odd, the other is odd too, and on the ring they join to an even block. So: on the ring the chosen numbers fall into two pairs of neighbours. Conversely, for each two pairs without a common number the condition holds.
:::

:::try ring
In how many ways can one lay two dominoes on a ring of $n \ge 5$ squares, each on two neighbouring squares?
+++ A hint
First those without a domino on $n$ and $1$. Then the others.
+++ Ours
If no domino lies on $n$ and $1$, we have a row with two dominoes and $n - 4$ free squares, that is, $n - 2$ things in a row, two of which are dominoes. There are $\binom{n-2}2$ ways. If one lies on $n$ and $1$, the other lies in a row of $n - 2$ squares, and there are $n - 3$ ways. Together
$$\frac{(n-2)(n-3)}2 + (n - 3) = \frac{n(n-3)}2 .$$
Different ways cover different squares, for a block without a gap that leaves a square of the ring free can be covered with dominoes in only one way. So these are the corners.
:::

So the bound is reached. *A hundred walls make $4850$ corners in dimension four.* And we can say directly why any two walls meet: the function $(t - t_i)^2(t - t_j)^2$, divided by the sum of its values, touches the walls $i$ and $j$ and no other. A square is a curve that comes down to the axis and goes up again without crossing it.

## Any degree

Nothing here depends on the four. Polynomials of degree at most $d$ make a solid of dimension $d$ in the same way, if $n > d \ge 2$. (For $d = 1$ the demands at $t_1$ and $t_n$ contain all the others.) For $d = 2$ it is a polygon. For $d = 3$ it is a solid that one could build of wood.

:::try degree
How many corners has the solid of the polynomials of degree at most $3$? How many for any $d$? Treat even $d = 2m$ and odd $d = 2m + 1$ separately.
+++ A hint
For odd $d$ the sign at the far left is not the sign at the far right. So exactly one end block is odd.
+++ Ours
As before the corners are the choices of $d$ of the numbers $t_i$ such that between two that are not chosen there is an even number of chosen ones.

*Even, $d = 2m$.* These are $m$ dominoes on a ring of $n$ squares. If none lies on $n$ and $1$, they lie in a row together with $n - 2m$ free squares, which gives $\binom{n-m}m$ ways. If one does, there are $m - 1$ others in a row of $n - 2$ squares, and this gives $\binom{n-m-1}{m-1}$.

*Odd, $d = 2m + 1$.* Now the first block and the last block together have an odd number. So exactly one of them is odd. If it is the first one, then $t_1$ is chosen, and the rest are $m$ dominoes in a row of $n - 1$ squares. There are $\binom{n-m-1}m$ ways, and just as many at the other end. Together $2\binom{n-m-1}m$.

For $d = 3$ we have $m = 1$ and get $2(n - 2) = 2n - 4$, as many as every simple solid in space has.
:::

:::law The solid of curves
Let $n > d \ge 2$. The solid of the polynomials of degree at most $d$ on $n$ points has $n$ walls, dimension $d$, and this number of corners:
$$\begin{aligned} &\binom{n-m}m + \binom{n-m-1}{m-1} \text{ if } d = 2m, \\ &2\binom{n-m-1}m \text{ if } d = 2m + 1 . \end{aligned}$$
:::

Ten walls make $10$ corners in the plane, $16$ in space, then $35$, $42$, $50$, $40$, $25$, and in dimension $9$ again $10$. With twenty walls in dimension $10$ one gets $4004$. A cube of dimension $10$ also has twenty walls, one for each end of each of its ten directions, and $2^{10} = 1024$ corners.

# Every country a neighbour
@ Does this matter to anybody who lives in space?

A town has some bakeries, and everybody goes to the nearest one. So each bakery has its country, the places from which no other bakery is nearer. No two bakeries are at the same place. If two countries meet, they do so on the line of points that are equally far from both bakeries. We speak of a *border* only if they have a whole piece of this line in common, and not just one point.

:::piece shops
:::

*Pull the bakeries about.* How many borders can there be? With four bakeries each can be a neighbour of each other one. Try it with five.

Such a map looks like something made of glass, laid flat on the table. It is.

:::try glass
For a bakery at the point $p$ consider the plane $z = 2\langle p, x\rangle - |p|^2$ over the town, where $x$ is a place in the town and $\langle p, x \rangle$ the scalar product. Show that $x$ belongs to the country of $p$ exactly if over $x$ no other of these planes is higher than that of $p$.
+++ A hint
What is $|x|^2 - |x - p|^2$?
+++ Ours
We have $|x|^2 - |x - p|^2 = 2\langle p, x\rangle - |p|^2$. So the plane of $p$ is over $x$ at the height $|x|^2 - |x - p|^2$. The nearer $p$ is, the higher it is. The highest plane belongs to the nearest bakery, and if several bakeries are equally near, their planes are equally high.
:::

So take everything that lies on or above all these planes. Its lower border is a bowl with flat walls, one wall for each bakery. Forget the height of each point of the bowl, and keep only its place in the town. Then the walls become the countries, and the edges become the borders. This is the whole map. The bowl has no end, for some countries reach as far as one likes. But if the bakeries do not all lie on one line, one can put a lid on it, as we shall see, and then what lies between bowl and lid is a solid with one more wall. The lid cuts off the far parts of the map. If it is high enough, no neighbours are lost.

:::try borders
Let there be $n \ge 3$ bakeries, not all on one line. Show that the map has at most $3n - 6$ borders. So at most how many neighbours does a country have on the average?
+++ A hint
How many edges can a solid with $n + 1$ walls have? How many of them does the lid have at least?
+++ Another hint
For the lid one needs that the bowl rises on all sides. Choose the place $0$ well.
+++ Ours
In moving the whole town we change nothing on the map. So let $0$ lie inside a triangle of three of the bakeries. Then for each direction $x$ one of the three has $\langle p, x\rangle > 0$. The largest of the three products is continuous on the circle of all directions of length $1$, and positive everywhere, so it is never less than some $\mu > 0$. So at the distance $r$ from $0$ the bowl is at least $2\mu r$ high, less a fixed number. A horizontal lid closes it. Put the lid so high that all corners of the bowl are below it. Then a piece of each border is still there.

This solid has $n + 1$ walls. If it has $V$ corners and $E$ edges, then $3V \le 2E$, and with Euler's equation $E = V + n - 1 \le \frac23E + n - 1$. So $E \le 3n - 3$. At least three of the edges belong to the lid. The others are the borders, and so there are at most $3n - 6$.

Each border belongs to two countries. So on the average a country has at most $\frac{6n - 12}n$ neighbours, fewer than six.
:::

With five bakeries there are at most $9$ borders, and $10$ pairs. So two of them have no common border.

## Stars

Now take points in space instead, for instance stars. Each has its country, a region with flat walls. Here a border between two countries is a piece of a plane. How many borders can there be?

By the same trick the map in space is a bowl in dimension *four* of which one has forgotten the last coordinate, and the bowl can be closed with a lid if the stars do not all lie in one plane. And there any two walls can meet.

:::law All neighbours
There are arbitrarily many points in space such that every two of their countries have a common border. For instance, one can take any finitely many points of the curve
$$p(t) = (t,\, t^2,\, t^3) .$$
:::

:::piece ball
:::

*Choose two of the points.* The ball goes through both, and all other marked points are outside. (Between them the curve may enter it.) So its centre is a place on the border of the two countries, and it is nearer to them than to anybody else.

:::try sphere
Prove the law. Let $s \ne u$ be two values of $t$. Look for a centre $c$ and a number $R$ such that
$$|p(t) - c|^2 - R = (t - s)^2 (t - u)^2\, q(t)$$
with a polynomial $q$ that is positive everywhere.
+++ A hint
What does one know about the left side as a polynomial in $t$? Which of its coefficients can one choose with $c$ and $R$? For the moment $R$ may be any number. At the end one needs a radius $r$ with $r^2 = R$.
+++ Another hint
The left side has the degree $6$. Its coefficients at $t^6$, $t^5$, $t^4$ are $1$, $0$, $1$, and the four others can be chosen at will. So try $q(t) = t^2 + at + b$, and find $a$ and $b$.
+++ Ours
With $c = (c_1, c_2, c_3)$ the left side is
$$t^6 + t^4 + t^2 - 2c_3t^3 - 2c_2t^2 - 2c_1t + |c|^2 - R .$$
By choosing $c_3$, $c_2$, $c_1$ and then $R$ one can give any values to the coefficients at $t^3$, $t^2$, $t$ and to the constant one.

Let $e = s + u$ and $m = su$. Then $(t-s)^2(t-u)^2 = (t^2 - et + m)^2 = t^4 - 2et^3 + (e^2 + 2m)t^2 - \dots$ In the product with $t^2 + at + b$ the coefficient at $t^5$ is $a - 2e$. It must be $0$, so $a = 2e$. The coefficient at $t^4$ is $b - 2ea + e^2 + 2m$. It must be $1$, so $b = 1 + 3e^2 - 2m$.

Is $q$ positive? Its least value is
$$b - \frac{a^2}4 = 1 + 2e^2 - 2m = 1 + 2(s^2 + su + u^2) \ge 1 ,$$
for $s^2 + su + u^2 = \bigl(s + \frac u2\bigr)^2 + \frac34u^2$. So the right side is $0$ at $s$ and $u$ and positive everywhere else. For $t = s$ and $t = u$ we read $R = |p(s) - c|^2 = |p(u) - c|^2$. This is not negative, and it is not $0$, or $p(s)$ and $p(u)$ would be the same point. So $R > 0$, and $r = \sqrt R$ is the radius of a ball.

So $c$ is equally far from $p(s)$ and $p(u)$, and farther from all other points of the curve. Now let finitely many of these points be marked. At $c$ each of the other marked points is farther away than $p(s)$ and $p(u)$. These are finitely many inequalities between distances that change continuously. So they remain true for all places near $c$ in the plane between the two. So their countries have a border there.
:::

A. K. Dewdney and J. K. Vranch showed this in 1977 for the points with $t = 1, 2, \dots, n$. That there are arbitrarily many solids in space of which each two have a piece of a wall in common was known to Heinrich Tietze in 1905.

So a map of countries in space can need any number of colours, even if all countries are without dents. For whoever sorts stars, atoms or measurements by the nearest neighbour, it means that the list of neighbours can become as long as the number of all pairs, while in the plane it is always short. *It is dimension four that decides it, and it concerns our space.*

:::answer 2
**How many corners can the walls make?** You have seen the plane, space and dimension four, and solids that one can build for every dimension. What stands in your way if you want to be sure in dimension six?
:::

# The first wall
@ Can anybody do better than the curves?

In dimension four we counted pairs of walls. In dimension five this is still enough. There the numbers are $1, n - 5, h_2, h_2, n - 5, 1$. A face of dimension $3$ lies on two walls, so $h_3 + 4(n-5) + 10$ is at most the number of pairs of walls, and $h_2 = h_3$ is bounded.

In dimension six the numbers are $1, n-6, h_2, h_3, h_2, n-6, 1$, and one would like to go on with triples. A face of dimension $3$ lies on three walls, so
$$f_3 = h_3 + 4h_2 + 10(n - 6) + 20 \le \binom n3 .$$
But this helps little. For if few pairs of walls meet, $h_2$ is small, and then the bound for $h_3$ becomes *worse*. One would have to know that few pairs also mean few triples. The numbers $h_i$ must be compared with each other.

What do we have in hand? The numbers are the same for every height. So we may choose the height as we need it, a new one for each step.

Let $G$ be a wall. It is itself a solid of dimension $d - 1$, and it is simple: at each of its corners $d - 1$ other walls meet. *Hang the solid so that $G$ goes into the water first*, before all other corners.

:::try first
Let $h_i(G)$ be the numbers of the wall, and $h_i$ those of the whole solid. Show that $h_i(G) \le h_i$ for $i \le d - 1$.
+++ A hint
At a corner of $G$ there are $d$ edges. How many of them lie in $G$, and where does the other one go?
+++ Ours
Let the height be what a point has to spare in the demand of $G$, and add a very small multiple of another linear function, so that all corners get different heights. If the multiple is small enough, the corners of $G$ still come before the others.

At a corner of $G$ exactly one edge does not lie in $G$. It leads to a corner outside $G$, so it goes up. So at this corner as many edges arrive in $G$ as in the whole solid. The corners of $G$ with $i$ arriving edges are among the corners of the solid with $i$ arriving edges.

The numbers do not depend on the height. So $h_i(G) \le h_i$ holds for these numbers once and for all.
:::

Now do this for all walls. For each one the solid hangs in another way. But the inequality is only about numbers that do not know how it hangs. So we may add them all up, and then look at them again with *one* height for all.

:::try sum
Fix one height. Show that, summed over all walls,
$$\sum_G h_i(G) = (i + 1)\,h_{i+1} + (d - i)\,h_i .$$
+++ A hint
Count the pairs of a wall and a corner on it at which exactly $i$ of the edges in this wall arrive.
+++ Another hint
To each wall at a corner belongs the one edge that leaves the wall. Does it arrive or does it go up?
+++ Ours
Count the pairs $(G, v)$ where $v$ is a corner on the wall $G$ and exactly $i$ edges in $G$ arrive at $v$. For each wall there are $h_i(G)$, and this gives the left side.

Now take a corner $v$ at which $j$ edges arrive. There are $d$ walls through $v$, and each contains all edges at $v$ but one. If the missing edge is one of the $j$ that arrive, then $j - 1$ arrive in the wall. If it is one of the $d - j$ others, then $j$ arrive in the wall. So a corner with $j = i + 1$ gives $i + 1$ pairs, one with $j = i$ gives $d - i$ pairs, and all others give none.
:::

:::try bound
Let there be $n$ walls. Show that
$$h_i \le \binom{n - d - 1 + i}i .$$
+++ A hint
Put the two last results together, and compare $h_{i+1}$ with $h_i$.
+++ Ours
By the first result the sum is at most $nh_i$. So $(i+1)h_{i+1} \le (n - d + i)h_i$, that is,
$$h_{i+1} \le \frac{n - d + i}{i + 1}\,h_i .$$
We have $h_0 = 1$. Going up step by step,
$$h_i \le \frac{(n-d)(n-d+1)\cdots(n-d-1+i)}{1 \cdot 2 \cdots i} = \binom{n-d-1+i}i .$$
:::

For small $i$ this bound is good. For large $i$ it is bad, but there we have the mirror: $h_i = h_{d-i}$. So for the first half we use the bound, and the second half is equal to the first.

:::try exact
Let $d = 2m$. Show that the sum of the bounds for $h_0, \dots, h_m$ and for $h_{m+1} = h_{m-1}, \dots, h_{2m} = h_0$ is exactly the number of corners of the solid of curves. (For odd $d$ it is the same.)
+++ A hint
$\binom a0 + \binom{a+1}1 + \dots + \binom{a+i}i = \binom{a+i+1}i$.
+++ Ours
Put $a = n - 2m - 1$. The first $m + 1$ bounds have the sum $\binom{a + m + 1}m = \binom{n-m}m$. The bounds for $h_0, \dots, h_{m-1}$, which occur once more, have the sum $\binom{a+m}{m-1} = \binom{n-m-1}{m-1}$. That is the number of the ways to lay $m$ dominoes on the ring, even with the same two parts.

(The formula in the hint is proved by adding one term after the other: $\binom{a+i}{i-1} + \binom{a+i}i = \binom{a+i+1}i$. For $d = 2m+1$ each of the bounds for $h_0, \dots, h_m$ occurs twice, and with $a = n - 2m - 2$ the sum is $2\binom{n-m-1}m$.)
:::

:::try move
So far the solid was simple. Show that a solid with $n$ walls that is not simple cannot have more corners either.
+++ A hint
Move each wall outwards by a tiny amount, a different one for each.
+++ Another hint
Each corner is the only highest point of the solid for a suitable height. Where is the highest point after the walls have moved?
+++ Ours
Let $P$ be the solid, given by demands with the limits $b_1, \dots, b_n$. Replace $b_i$ by $b_i + \delta_i$ with small $\delta_i > 0$. We choose them such that no point meets more than $d$ demands with nothing to spare. That is possible. For whenever $d + 1$ demands can be met so at one point, their sums satisfy a linear equation, and it gives an equation for the $\delta_i$. There are finitely many such equations, and each of them fixes one $\delta_i$ if the others are given. So if each $\delta_i$ is chosen at random between $0$ and some small number, independently of the others, all the equations are avoided with probability $1$. So at each corner of the new solid $P'$ exactly $d$ walls meet, and $P'$ is simple.

Let $v$ be a corner of $P$. The sum of all demands that are met at $v$ with nothing to spare is largest at $v$ and only there, since any point where it is as large meets them all in this way. Take this sum as the height. We show that for small $\delta_i$ all highest points of $P'$ are near $v$. Let $0$ be a point inside $P$. Then all $b_i$ are positive, and $v$ has a height $H \ge 0$. If $\delta_i \le \varepsilon b_i$ for all $i$, then each point $x$ of $P'$, divided by $1 + \varepsilon$, is a point of $P$. And as $P'$ contains $v$, a highest point $x$ of $P'$ has at least the height $H$, so $\frac x{1+\varepsilon}$ has at least the height $\frac H{1 + \varepsilon}$. But the points of $P$ outside a small ball round $v$ have heights below some fixed number less than $H$. So for small $\varepsilon$ the point $\frac x{1+\varepsilon}$ lies in this ball, and $x$ is close to it. And one of the highest points of $P'$ is a corner, by the same walk along lines as before. So if the $\delta_i$ are small enough, $P'$ has a corner near each corner of $P$, and for different corners of $P$ they are different.

So $P'$ has at least as many corners as $P$. It has at most $n$ walls, for some demand may have become superfluous. As the bound grows with $n$, it holds for $P$.
:::

:::law The most corners
No solid of dimension $d$ with $n$ walls has more corners than the solid of the polynomials of degree at most $d$ on $n$ points.
:::

Theodore Motzkin had conjectured it in 1957, and Peter McMullen proved it in 1970. For twenty walls in dimension ten the truth is $4004$. That is far more than the cube has, and far less than the $184\,756$ ways to choose ten of twenty walls.

Nobody had to see a solid of dimension ten. The numbers were free of the height, and this freedom was used three times: once upside down, once with each wall first, and once with the same height for all.

# What the water does not show
@ Where does the counting end?

## A tip

The numbers $h_i$ belong to simple solids. For others they can depend on how the solid hangs.

:::piece tip
:::

*Let the pyramid sink with its tip up, and then with its tip down.* At the tip four edges meet, and two opposite ones do not span a wall. So at the tip an arriving pair of edges no longer means a wall that ends there, and the count breaks.

## The long way up

From every corner $v$ that is not the highest an edge goes up. For simple solids we have seen it. For the others make a flat cut so close to $v$ that all other corners are on the far side. The new wall is a solid of one dimension less, and its corners lie on the edges at $v$. If a point $x$ of the solid is higher than $v$, the ray from $v$ through $x$ meets the new wall, and there it is higher than $v$. So a highest corner of the new wall is higher than $v$ too, and the edge on which it lies goes up.

So here is a method for finding the best among all points of a solid: go to a corner, take any edge that goes up, and repeat. You cannot get stuck, and at the end you are at the top. This is how George Dantzig's simplex method of 1947 works. But how long is the way?

:::piece climb
:::

*Go from corner to corner, always up.* Can you visit all eight corners?

:::try squeezed
Let $0 < q < \frac12$, and let $x_1, \dots, x_d$ satisfy
$$0 \le x_1 \le 1, \qquad q\,x_{k-1} \le x_k \le 1 - q\,x_{k-1}\ \text{ for } k = 2, \dots, d .$$
This is a cube that has been squeezed a little. Show that it has $2^d$ corners, and that there is a way along edges through all of them on which the last coordinate $x_d$ always grows.
+++ A hint
A corner is found by choosing for each $k$ one of the two limits. Try $d = 2$ first.
+++ Another hint
Suppose you have such a way for $d - 1$. Walk it on the floor $x_d = q\,x_{d-1}$. What do you do at its end?
+++ Ours
All $x_k$ lie between $0$ and $1$, so the lower limit $q\,x_{k-1}$ is less than $\frac12$ and the upper one is greater. So of the two demands for $x_k$ at most one has nothing to spare. At a corner $d$ of them must have nothing to spare, one for each $k$. Each choice gives a corner, since one can calculate $x_1$, then $x_2$, and so on. That makes $2^d$, and one passes along an edge by changing one of the choices.

For $d = 1$ the way goes from $0$ to $1$. Suppose there is one for $d - 1$, on which $x_{d-1}$ always grows. Walk it on the floor, where $x_d = q\,x_{d-1}$. Then $x_d$ grows too. At its end go up to the ceiling $x_d = 1 - q\,x_{d-1}$. There walk the same way *backwards*. Now $x_{d-1}$ falls, so $x_d$ grows again. In the end one has been at all corners of the floor and of the ceiling.
:::

So with $50$ unknowns and $100$ demands, “any edge that goes up” can lead through $2^{50}$ corners, more than a million times a billion. Victor Klee and George Minty found such cubes about 1972, for the rule with which Dantzig had chosen the edge. In practice the method is surprisingly fast. The top is not hidden here either: from the lowest corner of the squeezed cube one edge leads directly to it. Going up does not mean getting near.

:::try direct
Check this last claim.
+++ Ours
The lowest corner is $(0, \dots, 0)$. Change only the last choice: $x_d = 1 - q\,x_{d-1} = 1$. The point $(0, \dots, 0, 1)$ is a neighbour, and $x_d$ is nowhere greater than $1$.
:::

## What the net knows

Suppose that somebody has made a list of the corners of a solid and of the edges, which corner is joined to which, and has lost everything else. Can the solid be found again?

In general not even the dimension is certain. Take six points of which any two are joined. This is the net of a solid of dimension $5$, the relative of the tetrahedron with six corners. It is also the net of a solid of dimension $4$.

:::try triangles
Let a triangle lie in the plane of the first two of four coordinates, and another one in the plane of the last two, both with the point $0$ inside. Take all mixes of their six corners, that is, all sums $\sum t_ip_i$ with $t_i \ge 0$ and $\sum t_i = 1$. Show that for each two of the six points there is a linear function which among all these mixes is largest exactly on the segment between the two.
+++ A hint
A linear function on a mix is the mean of its values at the six points. So look only at the six points.
+++ Another hint
For two points in one triangle there is a linear function on its plane that is $1$ at both of them. What is it at the third corner?
+++ Ours
A mean is as large as the largest value only if all points with a positive weight have this value. So it is enough to find a linear function that is $1$ at the two points and less than $1$ at the four others.

*Two corners of the same triangle.* On its plane there is a linear function that is $1$ on the line through the two. As $0$ is inside the triangle, the third corner lies on the same side of the line as $0$, so the value there is less than $1$. Let the function not depend on the other two coordinates. Then it is $0$ at the corners of the other triangle.

*Corners $a$ and $b$ of different triangles.* For each triangle there is a linear function on its plane that is $1$ at the chosen corner and less than $1$ at the two others: take the mean of the functions for the two sides that meet there. Add the two functions, each of them on its own coordinates. Each of the two is $0$ on the other triangle, so the sum is $1$ at $a$ and $b$ and less than $1$ at the four others.

This makes each of the segments an edge. By a theorem of Hermann Minkowski and Hermann Weyl the mixes of finitely many points can also be given by a finite list of demands. And here they contain a small ball round $0$, so they are a solid of dimension $4$. Let $m$ be the middle of a segment, and take all walls on which $m$ lies. The segment lies on them, for a demand with something to spare at one end would have something to spare at $m$. Conversely let $x$ be on all these walls. Then one can go from $m$ a little away from $x$ and stays in the solid. So $m$ lies between $x$ and another point of the solid. As our function is largest at $m$, it is as large at $x$, and $x$ is on the segment.
:::

But if one is told that the solid is simple, *the net knows all faces*: which corners lie together on a wall, or on any smaller face. (It does not know the lengths. A cube and a long box have the same net.) The key is once more the water, now without a solid. Put an arrow on each edge of the net, in any way, but so that nobody who follows the arrows ever comes back to the same place. Let $i(v)$ be the number of arrows that arrive at the corner $v$, and add up
$$\sum_v 2^{i(v)} .$$

:::piece net
:::

*This is the net of a cube. Turn arrows round, and make the sum as small as you can.*

:::try sinks
Show that for a simple solid the sum is never smaller than the number of all its faces, from the corners up to the solid itself. When are the two equal?
+++ A hint
Any set of edges at a corner spans a face. So what does $2^{i(v)}$ count?
+++ Another hint
In each face follow the arrows until it goes no further.
+++ Ours
At a corner $v$ each set of edges spans exactly one face. So $2^{i(v)}$ is the number of faces that contain $v$ and all of whose edges at $v$ arrive. (The empty set gives the corner $v$ itself.) Let us say that such a face *ends* at $v$. So the sum counts the pairs of a face and a corner at which it ends.

In each face there is at least one such corner. For follow the arrows within the face. One never comes back, and there are finitely many corners, so at some corner no arrow of the face leads on. So the sum is at least the number of faces, and it is equal if and only if every face ends at only one corner.

When the arrows go up for some height, each face ends only at its highest corner. So the smallest sum is exactly the number of faces.
:::

For the cube the smallest sum is $27$: eight corners, twelve edges, six walls and the cube. Call the arrows *good* if they reach the smallest sum. Whoever has only the net can find all good arrows, by trying.

:::try found
Let $H$ be a set of corners of the net that hangs together, and let each corner of $H$ be joined with exactly $k$ others in $H$. Suppose that there are good arrows such that no arrow leads into $H$ from outside. Show that $H$ consists of the corners of a face of dimension $k$. And show that all faces are found in this way.
+++ A hint
In $H$ follow the arrows to a corner $v$ from which none leads on in $H$. Which face do the $k$ arrows that arrive there span?
+++ Another hint
Let $G$ be this face. From each corner of $G$ one can follow arrows in $G$ to $v$. Why does $G$ lie in $H$?
+++ Ours
In $H$ there is a corner $v$ from which no arrow leads to a corner of $H$. So its $k$ edges in $H$ all arrive at $v$. They span a face $G$ of dimension $k$, and $G$ ends at $v$. As the arrows are good, $G$ ends only there. So whoever follows arrows in $G$, from any corner of $G$, arrives at $v$ at last. Read such a way backwards from $v$: no arrow leads into $H$ from outside, so all its corners are in $H$. So all corners of $G$ are in $H$.

In $G$ each corner is joined with $k$ others, and these are in $H$. But a corner of $H$ is joined with only $k$ corners of $H$. So no edge of $H$ leads from $G$ to a corner of $H$ outside $G$. As $H$ hangs together, $H$ and $G$ have the same corners.

Now let a face be given. There is a height for which it goes into the water first: the sum of what its points have to spare in the demands of its walls, changed a little. The arrows that go up are good, and none leads into the face from outside. The face hangs together, since from each corner a way leads up to the highest one.
:::

:::law The net of a simple solid
If one knows that a solid is simple, the net of its corners and edges determines all its faces.
:::

Roswitha Blind and Peter Mani proved this in 1987, and Gil Kalai found this short proof in 1988. *The water has become an arrow on each edge, and it still counts.* But to find the good arrows by trying is slow. For the cube there are $2^{12}$ ways to put arrows, for a solid with a hundred walls beyond all measure.

# Your turn
@ What sinks, and what is counted at its last moment?

In each problem something has to be put in order, from low to high.

## Four problems

:::try seven
**Seven edges.** A tetrahedron has six edges. Is there a solid in space with seven? For which numbers is there one with exactly so many edges?
+++ A hint
If there are $V$ corners, $E$ edges and $n$ walls, then $3V \le 2E$. What about the walls?
+++ Another hint
How many edges has a pyramid? What happens when one cuts off a corner at the base?
+++ Ours
At each corner at least three edges meet, so $3V \le 2E$. Each wall has at least three sides, and each edge belongs to two walls, so $3n \le 2E$. If $E = 7$, then $V \le 4$ and $n \le 4$. But $V + n = E + 2 = 9$. So there is none. And $E < 6$ is impossible as well: then $V \le 3$ and $n \le 3$, but a solid in space has at least four corners.

All other numbers occur. A pyramid over a polygon with $k$ sides has $2k$ edges. That gives $6, 8, 10, \dots$ At a corner of its base three edges meet. A cut that takes off this corner adds three edges. That gives $9, 11, 13, \dots$ So seven is the only gap from six on.
:::

:::try lines
**Cutting the plane.** Draw $n$ straight lines in the plane, no two of them parallel and no three through one point. Into how many regions do they divide the plane? And $n$ planes in space, if any two meet in a line, any three in exactly one point, and no four in one point?
+++ A hint
Count each region, together with its border, at its lowest point.
+++ Another hint
Some regions have no lowest point. Look at them on a line that lies very deep.
+++ Ours
Turn the plane so that no line is horizontal and no two crossings are equally high. We take each region together with its border. A region that has a lowest point has it at a crossing, for from every other point one can go down, inside the region or along a line. And at each crossing four regions meet, of which exactly one lies above it. So as many regions have a lowest point as there are crossings, $\binom n2$.

The others go down without end. For begin at any point of such a region and go down until a line stops you, and then along this line, downwards, to the next crossing. It is not the lowest point of the region, so one of the two sides of the region goes down from there. Follow it, and so on. As one meets each crossing once at most, one goes down for ever at last. Draw a horizontal line below all crossings. It meets just these regions, each in one piece, since they have no dents, and the $n$ lines cut it into $n + 1$ pieces. Together $\binom n2 + n + 1$.

In space it is the same. Turn it so that no plane is horizontal and no line in which two planes meet, and so that no two of the points where three planes meet are equally high. At each of the $\binom n3$ points where three planes meet there are eight regions, and exactly one of them has its lowest point there: the height is a combination of what one can have to spare at the three planes, and just one choice of the three sides makes all three go up. In the other regions one can go down without end, along planes and then along lines, as before. They are seen on a horizontal plane that lies below all these points, where $n$ lines, no two parallel and no three through one point, form $\binom n2 + n + 1$ regions. Together $\binom n3 + \binom n2 + n + 1$. So the pattern goes on in each dimension.
:::

:::try orders
**All orders of the cards.** An order of the numbers $1, \dots, n$ is a point with $n$ coordinates. Consider all points $(x_1, \dots, x_n)$ with the sum $1 + 2 + \dots + n$ for which any $k$ of the coordinates have at least the sum $1 + 2 + \dots + k$, for each $k < n$. Show that this is a simple solid of dimension $n - 1$ whose corners are the $n!$ orders. What do the numbers $h_i$ count? How many orders have exactly one number $k$ that stands somewhere to the left of $k + 1$?
+++ A hint
Suppose that the demands for two sets $A$ and $B$ of places are met with nothing to spare. Add them, and compare with the demands for $A \cup B$ and $A \cap B$. One of the two sets must contain the other.
+++ Another hint
For the edges: which corner lies next to an order? For the height take $c_1x_1 + \dots + c_nx_n$ with $c_1 < c_2 < \dots < c_n$.
+++ Ours
Write $x(A)$ for the sum of the coordinates at the places in $A$, and $g(k) = 1 + \dots + k$. The demands are $x(A) \ge g(|A|)$, one for each set $A$ of places that is not empty and not everything. So there are $2^n - 2$.

*Corners.* Let $x(A) = g(|A|)$ and $x(B) = g(|B|)$. Then
$$g(|A|) + g(|B|) = x(A \cup B) + x(A \cap B) \ge g(|A \cup B|) + g(|A \cap B|) .$$
The two numbers $|A|$ and $|B|$ have the same sum as $|A \cup B|$ and $|A \cap B|$, but the latter are farther apart, unless one set contains the other. And $g$ grows faster and faster, so the right side would be larger. So the sets with nothing to spare form a chain, each contained in the next, and there are at most $n - 1$ of them. At a corner there must be $n - 1$, as we are in dimension $n - 1$. So $A_1 \subset A_2 \subset \dots \subset A_{n-1}$ with $|A_k| = k$. The place in $A_1$ has the number $1$, the next one has $g(2) - g(1) = 2$, and so on. That is an order. Conversely, each order meets all demands, and exactly these $n - 1$ with nothing to spare. So the solid is simple. (It is bounded, as each coordinate is at least $1$ and the sum is fixed. The point with all coordinates equal has something to spare everywhere. And none of the demands is superfluous: the mean of all orders that lie on one wall has something to spare in every other demand.)

*Edges.* Leave out the set $A_k$ of the places of $1, \dots, k$. Then the numbers $k$ and $k + 1$ may be exchanged, and nothing else. So the $n - 1$ edges lead to the orders in which two consecutive numbers have changed places.

*Water.* With the given height it is an advantage to have the greater of the two numbers on the right. So the edge for $k$ arrives exactly if $k$ stands to the left of $k + 1$. So $h_i$ is the number of orders in which this holds for exactly $i$ of the numbers $k = 1, \dots, n - 1$. (If two orders have the same height, change the $c_j$ a little.)

And $h_1$ is known without counting any order: it is the number of the walls less the dimension,
$$h_1 = (2^n - 2) - (n - 1) = 2^n - n - 1 .$$
For four cards there are $14$ walls and $24$ corners, as it must be in space, and the numbers are $1, 11, 11, 1$.
:::

:::try helpers
**Helpers.** Ten numbers $x_1, \dots, x_{10}$ are to satisfy all demands $\pm x_1 \pm x_2 \pm \dots \pm x_{10} \le 1$, with all choices of signs. There are $1024$. Show that none is superfluous, and that this solid has only $20$ corners. Then find a list of $21$ demands on twenty numbers $x_1, \dots, x_{10}, t_1, \dots, t_{10}$ that says the same about the $x_i$: they are allowed exactly if there are $t_i$ that go with them.
+++ A hint
All demands together say $|x_1| + \dots + |x_{10}| \le 1$.
+++ Another hint
To violate just one of the demands take all $|x_i|$ equal and a little more than $\frac1{10}$. And let $t_i$ stand for something that is at least $|x_i|$.
+++ Ours
*None is superfluous.* Choose signs, and give each $x_i$ the chosen sign and the size $\frac1{10} + \delta$. With these signs the sum is $1 + 10\delta$, more than $1$. With any other signs at least one term is negative, and the sum is at most $8\bigl(\frac1{10} + \delta\bigr)$. That is less than $1$ for $\delta < \frac1{40}$. So only this one demand is violated.

*Twenty corners.* Let $\pm e_i$ be the twenty points with one coordinate $\pm1$ and all others $0$. Each point of the solid is a mix of them: give the weight $|x_i|$ to $e_i$ or to $-e_i$, by the sign of $x_i$, and share the rest equally between $e_1$ and $-e_1$. If a point is a mix in which at least two of them have a positive weight, it lies inside a segment of the solid, and it can move both ways without leaving its walls. So only the twenty can be corners. And each of them is one, since $x_i = 1$ happens only at $e_i$.

*The short list.* Demand $x_i \le t_i$ and $-x_i \le t_i$ for each $i$, and $t_1 + \dots + t_{10} \le 1$. If there are such $t_i$, then $|x_1| + \dots + |x_{10}| \le 1$. If this holds, take $t_i = |x_i|$.

So the solid with $1024$ walls is the shadow of one with $21$, in a space with ten more dimensions.
:::

## Still open

How far apart can two corners be? We have seen a long way up, but there was a short one next to it. Is there always a short way along the edges, up or down as one likes? Warren Hirsch asked in 1957 whether $n - d$ steps suffice for $n$ walls in dimension $d$. In 2010 Francisco Santos found a solid of dimension $43$ with $86$ walls for which they do not. One could still hope for a bound such as $n^2$ or $n^3$, that is, for some fixed power of $n$. A preprint of November 2026 gives solids for which no fixed power is enough. How fast the longest of the short ways really grows is not known.

Which numbers of corners, edges and faces are possible at all? For space Ernst Steinitz gave the answer in 1906. Besides Euler's equation it takes only the two conditions that there are at most $2n - 4$ corners for $n$ walls, and at most $2V - 4$ walls for $V$ corners. For simple solids of any dimension the possible lists of $h_i$ are known since 1979, by work of Louis Billera, Carl Lee and Richard Stanley. But take all solids of dimension four, simple or not. Which four numbers can be their numbers of corners, edges, faces of dimension $2$ and walls? Nobody knows.

:::answer 3
**How many corners can the walls make?** Answer for the last time. How many, why not more, and by what do you know it for solids that nobody can see?
:::

:::ours
**Our answer.** In the plane $n$ walls make $n$ corners, in space at most $2n - 4$, in dimension four at most $\frac{n(n-3)}2$. For a fixed dimension $d$ the largest number grows like the power $n^{m}$, where $m$ is half of $d$, rounded down. It is far less than the number of ways in which $d$ walls could meet, because many choices of $d$ walls give the same corner, or no single point, or a point outside the solid.

One knows it by letting a simple solid sink. Each thing is counted at its last moment, when its highest corner goes under. So at each corner a few arriving edges tell everything. The solid may hang as one likes, if only no two corners are equally high, and the counts stay the same. Turn it upside down, and the second half of the list is the first half. Let one wall go first, and the numbers of the wall are at most those of the whole. These two together leave no room. And if a solid is not simple, one moves its walls outwards by tiny amounts, a different one for each, which avoid finitely many equations. Then it is simple, and it has at least as many corners as before.

That the bound is reached one sees in a solid whose points are curves and whose walls are zeros. There a corner is a curve that meets the axis in pairs of neighbours, and to count corners is to lay dominoes on a ring. (In odd dimensions one end of the row is taken alone, and the dominoes lie on the rest.)

And it is not idle to ask it about solids that nobody can see. If stars do not all lie in one plane, a solid of dimension four knows which of their countries are neighbours.
:::

:::found
- A solid is a list of demands, and its corners are the points that are stuck
- Why every simple solid in space with $n$ walls has $2n - 4$ corners, and why Euler's equation holds
- Counts that do not depend on how the solid hangs, in every dimension
- A solid of polynomials in which each two walls meet
- Points in space of which each two are neighbours
- The most corners that $n$ walls can make, with a proof
- A way up through all corners of a squeezed cube, and a net that knows the faces of its solid
:::
