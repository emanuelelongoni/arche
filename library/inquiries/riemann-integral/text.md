title: A pushed pile
question: What does an integral add up?
design: riemann-integral
needs: areas of discs and rectangles, continuous functions, slopes; a little chance in the sixth chapter
colour: #1d4e89
form: chapters

# A pushed pile
@ What stays the same if a pile of cards is pushed askew?

Take a pack of cards and push it, so that it leans to one side. Its shape is another one now, and the area of its sides has become larger. But it needs just as much paper as before.

:::piece pile
:::

*Push the pile, straight or in waves. Then make the cards thinner.* No card has changed. So the volume is the same for each way of pushing, however many cards there are and however thin they are.

Bonaventura Cavalieri made a principle of this in the seventeenth century. Two bodies stand on a table. If at each height a level cut gives the same area in both of them, then they have the same volume. The two cuts need not have the same shape. A round card counts as much as a square one, if its area is the same.

:::law The principle of Cavalieri
Let a body lie between the heights $a$ and $b$, and let its level cut at the height $z$ have the area $A(z)$, where $A$ is continuous. Then its volume is determined by the function $A$ alone. It is
$$\int_a^b A(z)\,dz .$$
:::

The sign $\int$ is a long S, for a sum. What it means exactly we have still to say. The principle itself belongs to a theorem on [adding in another order](A:ana.integral.fubini): one may add up a volume layer by layer. For the moment we use only its first half. Equal cuts give equal volumes. This is enough for some surprises, and no integral has to be calculated.

:::try third
Everybody knows that a cone has a third of the volume of the cylinder around it. Why? Begin with a pyramid that stands on a square and has its tip straight above one corner of this square, as high as the side of the square is long.
+++ A hint
How many such pyramids fit into a cube?
+++ Another hint
What happens to the volume if the tip is pushed aside, or if the whole body is stretched upwards?
+++ Ours
Choose a corner of a cube. Three faces do not contain it. Join each of them to the corner, and you get three pyramids. They are equal, as they go into each other if one turns the cube around the diagonal through this corner. And they fill the cube. So each has the volume $\frac13$ of the cube.

If one stretches the body upwards by some factor, the volume is multiplied by this factor. If one pushes the tip aside at the same height, no cut changes its area. So the third is right for every pyramid on a square. For a cone with the same height, whose base has the same area, the cut at each height has the same area too: in both cases it is the base, made smaller by the same factor. So the third is right for the cone as well.
:::

:::try ball
Put a half ball with the radius $r$ on the table, with its flat side down. Next to it stands a cylinder with the radius $r$ and the height $r$, out of which a cone has been taken. The cone stands on its tip, and its base is the top of the cylinder. Compare the cuts at the height $z$. What is the volume of the ball?
+++ A hint
How large is the radius of the cut through the half ball? And that of the cut through the cone?
+++ Ours
The cut through the half ball is a disc whose radius has the square $r^2 - z^2$, by the theorem of Pythagoras. Its area is $\pi(r^2 - z^2)$. The cut through the cone at the height $z$ is a disc with the radius $z$. So in the cylinder there remains a ring with the area $\pi r^2 - \pi z^2$. The two are equal at each height.

So the half ball has the volume of the cylinder without the cone. The cone is a third of the cylinder, so this is $\frac23\pi r^3$. The ball has the volume $\frac43\pi r^3$.
:::

:::try ring
Somebody drills a round hole straight through the centre of a wooden ball. What remains is a ring, and it is $6$ centimetres high. How much wood is it? Nobody tells you how large the ball was.
+++ A hint
Let the ball have the radius $R$. How large is the radius of the hole, if the ring has the height $h$? Then cut at the height $z$ above the middle.
+++ Ours
Let the ring have the height $h$, and let the ball have the radius $R$. The edge of the hole lies at the height $\frac h2$ above the middle, on the ball. So the radius of the hole has the square $R^2 - \frac{h^2}4$. A cut at the height $z$ is a ring between two circles. Its area is
$$\pi\big(R^2 - z^2\big) - \pi\Big(R^2 - \frac{h^2}4\Big) = \pi\Big(\frac{h^2}4 - z^2\Big) .$$
The radius $R$ has gone. This is the cut through a ball with the diameter $h$. So the ring has the volume of this ball, which is $\frac{\pi h^3}6$. For $6$ centimetres it is $36\pi$, about $113$ cubic centimetres. It is the same for an apple and for the whole earth, only that the ring round the earth would be very thin.
:::

:::try crossing
Two round pipes with the radius $r$ cross at a right angle, and their axes meet. What is the volume of the part that belongs to both of them? Its surface is curved, and it has four edges.
+++ A hint
Lay both axes in a level plane, and cut at the height $z$ above it. What does one pipe give, and what do both give together?
+++ Ours
The cut through one pipe is a strip whose half width has the square $r^2 - z^2$. The two strips cross at a right angle. So the cut through the common part is a square with the side $2\sqrt{r^2 - z^2}$, and its area is $4(r^2 - z^2)$. The ball with the radius $r$ has a cut of the area $\pi(r^2 - z^2)$ at the same height. So at each height the ratio is $\frac4\pi$, and it is the same for the volumes. The common part has the volume $\frac4\pi \cdot \frac43\pi r^3 = \frac{16}3r^3$.

The number $\pi$ has disappeared, although everything here is round.
:::

:::answer 0
A first answer, however rough. **What does an integral add up?**
:::

# Two demands
@ What must one demand of an area so that only one number is left?

We want to say what the area is between the graph of a function and the axis. One can begin with a rule for calculating it. One can also begin like somebody who orders a thing from a craftsman without knowing how it is made. What must it be able to do?

Let $f$ be continuous from $a$ to $b$. For each stretch from $u$ to $v$ inside we want a number $I(u, v)$, where $u \le v$.

:::law Two demands
*Enclosed.* If $m \le f(x) \le M$ for all $x$ from $u$ to $v$, then
$$m\,(v - u) \le I(u, v) \le M\,(v - u) .$$
*Added.* If $u \le w \le v$, then
$$I(u, w) + I(w, v) = I(u, v) .$$
:::

Nobody will have an objection against either of them. An area lies between those of two rectangles, and two areas side by side are added. The two demands sound harmless. But together they leave no choice at all.

:::piece squeeze
:::

*Choose a function and cut finer and finer.* The lower steps are enclosed by the area, and the area by the upper steps. The number has to lie between the two.

:::try unique
Show that for a continuous function $f$ there is at most one way to satisfy both demands.
+++ A hint
Let $I$ and $J$ be two ways. Cut the stretch into short pieces. How far apart can $I$ and $J$ be on one of them?
+++ Another hint
On a stretch with both its ends, a continuous function has one distance that is good enough for all places.
+++ Ours
Let $\varepsilon > 0$. There is [one distance $\delta$ that serves all places](Q:continuity), so that $f$ changes by less than $\varepsilon$ between places that are nearer to each other than $\delta$. Cut the stretch from $u$ to $v$ into pieces shorter than $\delta$. On a piece of the width $w$, the greatest value $M$ and the least value $m$ differ by less than $\varepsilon$. Both $I$ and $J$ lie between $mw$ and $Mw$ there, so they differ by at most $\varepsilon w$. By the second demand one may add up all the pieces. So $I(u, v)$ and $J(u, v)$ differ by at most $\varepsilon(v - u)$. This holds for each $\varepsilon > 0$, so they are equal.
:::

That there is a way at all [is a theorem as well](A:ana.integral.continuous): the lower and the upper steps close in on one number. This number is the *integral* $\int_u^v f(x)\,dx$. If the function is negative somewhere, the area below the axis counts as negative. For $v < u$ one takes $\int_u^v = -\int_v^u$, so that the second demand holds in every order.

:::try rise
Let $f$ never fall from $a$ to $b$. Cut the stretch into $n$ equal pieces. How large is the difference between the upper steps and the lower steps exactly?
+++ Ours
On each piece the least value is at its left end and the greatest at its right end. The width is $w = \frac{b - a}n$. So the difference is $w$ times the sum of $f(\text{right}) - f(\text{left})$ over all pieces. In this sum everything cancels except the two ends, and there remains $\frac{(b - a)(f(b) - f(a))}n$. One can also see it: push the small rectangles between the steps to one side, and they stand on top of each other in one column.
:::

And now the two demands say more than they seem to. They say how the area grows if one moves its right edge.

:::try edge
Let $G(x) = I(a, x)$. Show that $G$ has the slope $f(x)$ at each place $x$.
+++ A hint
Look at $G(y) - G(x)$ for $y$ close to $x$. Between which bounds does it lie?
+++ Ours
Let $y > x$. By the second demand $G(y) - G(x) = I(x, y)$. Given $\varepsilon > 0$, all values of $f$ between $x$ and $y$ lie between $f(x) - \varepsilon$ and $f(x) + \varepsilon$, if $y$ is close enough to $x$. By the first demand
$$\big|G(y) - G(x) - f(x)(y - x)\big| \le \varepsilon\,(y - x) .$$
For $y < x$ it is the same with the places exchanged. This says that $G$ has the slope $f(x)$ at $x$.
:::

This is why one can calculate integrals at all. If one knows *some* function $F$ with the slope $f$, then $F$ and $G$ have the same slope everywhere, and so [they differ by a constant only](Q:derivative-first). Hence $\int_a^b f(x)\,dx = F(b) - F(a)$. All of this is contained in the two demands.

:::try inverse
Let $f$ be continuous and rise all the time from $f(0) = 0$. Let $g$ be the function that undoes it. Show for $c > 0$, without calculating anything, that
$$\int_0^c f(x)\,dx + \int_0^{f(c)} g(y)\,dy = c \cdot f(c) .$$
What does it say for $f(x) = x^2$ and $c = 1$?
+++ A hint
Look at the picture from the side.
+++ Ours
The rectangle with the corners $(0, 0)$ and $(c, f(c))$ is divided by the graph into two parts. The part below the graph has the area $\int_0^c f(x)\,dx$. The part above it lies between the graph and the vertical axis. If one looks at the sheet from the other side, so that the axes change places, it is the area under the graph of $g$ from $0$ to $f(c)$. Together they fill the rectangle.

For $x^2$ the function that undoes it is $\sqrt y$. As $\int_0^1 x^2\,dx = \frac13$, one gets $\int_0^1\sqrt y\,dy = \frac23$.
:::

:::read R:dev.ana.integral.fundamental-one.broken-milometer | Why are area and slope inverse to each other?
:::

# Three cuts are enough
@ Can one know the volume of a barrel from three measurements?

In 1613 Johannes Kepler bought wine for his wedding in Linz. The merchant put a stick through the hole of the barrel, and from the wet length he told the price. Kepler doubted that this could be right for every barrel, and two years later he published [a book on the volume of wine barrels](https://mathshistory.st-andrews.ac.uk/Biographies/Kepler/). Suppose that you may measure a little more than the merchant: the cut at the bottom, the one at the top, and the one exactly in the middle.

:::law The rule with three cuts
Let a body have the height $h$, and let its level cuts at the bottom, in the middle and at the top have the areas $B$, $M$ and $T$. As its volume take
$$\frac h6\,\big(B + 4M + T\big) .$$
:::

:::piece barrel
:::

*Try one body after the other.* Why should the middle count four times? And why should this be right for a ball, for a cone, for a pyramid and for a ring with a hole?

:::try familiar
Calculate the rule for a cone with the radius $r$ and the height $h$, for a ball with the radius $r$, and for the ring with the height $h$ from the drilled ball.
+++ Ours
*Cone.* At the bottom the area is $\pi r^2$, in the middle the radius is $\frac r2$, and at the top the area is $0$. The rule gives $\frac h6\big(\pi r^2 + \pi r^2\big) = \frac13\pi r^2h$.

*Ball.* The height is $2r$, the areas are $0$, $\pi r^2$, $0$. The rule gives $\frac{2r}6 \cdot 4\pi r^2 = \frac43\pi r^3$.

*Ring.* The cut at the height $z$ above the middle has the area $\pi\big(\frac{h^2}4 - z^2\big)$. So the three areas are $0$, $\frac{\pi h^2}4$ and $0$, and the rule gives $\frac h6 \cdot \pi h^2 = \frac{\pi h^3}6$.

Each time the result is exact.
:::

This is not by chance.

:::try prismoid
Let the area of the cut at the height $z$ be a polynomial in $z$ of a degree of at most three. Show that the rule with three cuts is exact.
+++ A hint
Measure the height from the middle. Then the cuts are at $-\frac h2$, $0$ and $\frac h2$. For which of the powers $1, z, z^2, z^3$ is there anything to do?
+++ Ours
Let $k = \frac h2$, and measure $z$ from the middle, so from $-k$ to $k$. Both the volume and the rule are added if two area functions are added, and multiplied if one is multiplied by a number. So it is enough to test the powers $1, z, z^2, z^3$.

For $1$ the integral is $2k$, and the rule gives $\frac{2k}6(1 + 4 + 1) = 2k$. For $z$ and for $z^3$ the integral is $0$, since what lies on the one side is cancelled by the other side, and the rule gives $0$ for the same reason. For $z^2$ the integral is $\frac{2k^3}3$, and the rule gives $\frac{2k}6(k^2 + 0 + k^2) = \frac{2k^3}3$.
:::

The rule was made for the square, and it gets the third power as a present. That is why it covers so many bodies. If a body is bounded by planes and has its corners only at the bottom and at the top, the area of the cut is a polynomial of the degree two at most. For balls, for ellipsoids and for cones it is so too. It is not so for every barrel.

:::try fourth
Show that the rule fails for $A(z) = z^4$ from $-1$ to $1$. Is its result too large or too small? What does this mean for a barrel whose staves are bent like a parabola, with the radius $R - cz^2$ at the height $z$ above the middle, where $c > 0$ and the radius is positive everywhere?
+++ Ours
The integral is $\frac25$. The rule gives $\frac26(1 + 0 + 1) = \frac23$. This is too large.

The barrel has the cut $\pi(R - cz^2)^2 = \pi R^2 - 2\pi Rc\,z^2 + \pi c^2z^4$. For the first two terms the rule is exact. For the last one it is too large. So the rule says a little more than what is in the barrel. The error is $\frac4{15}\pi c^2k^5$ for a barrel of the height $2k$. For a barrel that is only a little bent, $c$ is small, and $c^2$ is very small.
:::

If one uses the rule for functions, piece by piece, it is called Simpson's rule. With [other places for the cuts](A:ana.approx.gauss-quadrature) one can get still more for the same work.

:::read R:dev.ana.integral.gaussian.under-the-bell | Which areas can be calculated?
:::

# An area that turns times into plus
@ What is special about the area under $\frac1x$?

For the powers $x^n$ one finds the area with the help of $\frac{x^{n+1}}{n+1}$. For one exponent this fails, namely for $n = -1$, as one would have to divide by zero. What is the area under $\frac1x$?

:::piece hyperbola
:::

*Choose two numbers. The dark area goes from $1$ to $a$, the light one from $b$ to $ab$.* The two do not look alike. One is short and high, and the other is long and low. Their areas are the same.

:::try stretch
Explain it. Let $L(a)$ be the area from $1$ to $a$ for $a \ge 1$. Show that the area from $b$ to $ab$ is also $L(a)$, and that
$$L(ab) = L(a) + L(b)$$
for all $a, b \ge 1$.
+++ A hint
Stretch the sheet in the horizontal direction by the factor $b$, and press it together in the vertical direction by the same factor. What happens to a rectangle, and what to the curve?
+++ Ours
If one stretches by $b$ in one direction and presses by $b$ in the other, each rectangle with level and upright sides keeps its area. The steps below and above the graph are made of such rectangles, so each area between them is kept too. The point $\big(x, \frac1x\big)$ goes to $\big(bx, \frac1{bx}\big)$. This is again a point of the curve. So the curve slides along itself. The area from $1$ to $a$ goes to the area from $b$ to $ab$, and it has the same size.

The area from $1$ to $ab$ consists of the one from $1$ to $b$ and the one from $b$ to $ab$. So $L(ab) = L(b) + L(a)$.
:::

Whoever has a table of these areas can multiply by adding. This is what logarithms are for. Grégoire de Saint-Vincent studied the areas under this curve, and in 1649 his student Alphonse Antonio de Sarasa [saw that they are logarithms](https://en.wikipedia.org/wiki/History_of_logarithms). For $a < 1$ one takes the area as negative, and then the rule holds for all positive numbers. The function is written $\ln a$.

:::try base
Show that there is exactly one number $e > 1$ with $L(e) = 1$, and that $L(e^q) = q$ for each positive fraction $q$.
+++ A hint
Why does $L$ become greater than $1$ at some time? Look at $L(2)$, $L(4)$, $L(8)$ and so on.
+++ Ours
$L$ grows all the time and is continuous, since between $x$ and $y$ at most the area $y - x$ is added. We have $L(2) \ge \frac12$, as the graph lies above $\frac12$ from $1$ to $2$. So $L(4) = 2L(2) \ge 1$. As $L(1) = 0$ and no height is skipped, there is a number $e$ with $L(e) = 1$, and only one, as $L$ grows.

For a whole number $n \ge 1$ one gets $L(c^n) = n\,L(c)$ by using the rule again and again. So $L(e^n) = n$. Now let $q = \frac pn$. Then $n\,L(e^{p/n}) = L(e^p) = p$, and so $L(e^{p/n}) = \frac pn$.
:::

:::try interest
Somebody puts $1$ euro into a bank for a year. The bank pays $100$ per cent, in $n$ equal parts, each of them with the interest on what has already come. So in the end there are $\big(1 + \frac1n\big)^n$ euros. Show that
$$\Big(1 + \frac1n\Big)^n < e < \Big(1 + \frac1n\Big)^{n+1}$$
for each whole number $n \ge 1$.
+++ A hint
Enclose the area from $1$ to $1 + \frac1n$ between two rectangles.
+++ Ours
From $1$ to $1 + \frac1n$ the graph falls from the height $1$ to the height $\frac1{1 + \frac1n} = \frac n{n+1}$. So
$$\frac1n \cdot \frac n{n+1} = \frac1{n+1} < L\Big(1 + \frac1n\Big) < \frac1n .$$
Multiply by $n$ and by $n + 1$. By the rule for powers
$$L\Big(\big(1 + \tfrac1n\big)^n\Big) < 1 < L\Big(\big(1 + \tfrac1n\big)^{n+1}\Big) .$$
As $L(e) = 1$ and $L$ grows, the claim follows.
:::

For $n = 100$ this puts $e$ between $2.704$ and $2.732$. The bank cannot ruin itself, however often it pays.

:::try half
What does the sum $\frac1{n+1} + \frac1{n+2} + \cdots + \frac1{2n}$ approach for large $n$?
+++ A hint
Is it perhaps made of steps under a graph?
+++ Ours
Write $\frac1{n + k} = \frac1n \cdot \frac1{1 + \frac kn}$. This is the area of a rectangle with the width $\frac1n$ and the height of the graph of $\frac1x$ at $1 + \frac kn$. For $k = 1, \dots, n$ these are the lower steps from $1$ to $2$ with $n$ equal pieces. The difference to the upper steps is $\frac1n\big(1 - \frac12\big) = \frac1{2n}$. So the sum approaches $L(2) = \ln 2 \approx 0.693$, and the error is less than $\frac1{2n}$.
:::

:::answer 1
**What does an integral add up?** So far one has added layers, steps and pieces of a curve that slides along itself. Which rules did you use for this, and which would you call the essential ones?
:::

# What a tangent sweeps
@ How large is the area between two circles, if one knows only one segment?

Two circles have the same centre. A segment of the length $6$ touches the inner one in its middle, and its ends lie on the outer one. How large is the area of the ring between them? As with the drilled ball, nobody tells you the radii.

:::piece sweep
:::

*Let the segment run.* On the left it touches a curve and sweeps over an area. On the right the same segment is moved in parallel, so that it always starts from the same point. The two areas are equal.

In 1959 the student Mamikon Mnatsakanian found [this way of looking at it](https://en.wikipedia.org/wiki/Visual_calculus). When a segment runs along its own direction for a moment, it sweeps over nothing. Only its turning counts. And one can see its turning best if one of its ends is held.

:::law What a tangent sweeps
A segment starts at a point of a curve and lies in the direction of its tangent. The point runs along the curve, and the direction turns always to the same side. When the direction has the angle $\varphi$, the segment has the length $\ell(\varphi)$. Let it sweep over no place twice. Then the area over which it sweeps is
$$\frac12\int \ell(\varphi)^2\,d\varphi ,$$
as large as if the segment had turned around a fixed point.
:::

*Why.* Let the point be $r$, and let it move with the speed $v$ in the direction of the segment, while the direction turns with the angular speed $\omega$. Take the point of the segment at the distance $s$ from $r$, where $0 \le s \le \ell$. It has two velocities: $v$ along the segment, and $s\omega$ at a right angle to it. The first one only moves the segment within its own line. So a small piece $ds$ of the segment sweeps in the short time $dt$ over the area $s\,\omega\,dt\,ds = s\,d\varphi\,ds$. If one adds this up from $s = 0$ to $s = \ell$, one gets $\frac12\ell^2\,d\varphi$. The speed $v$ does not occur.

:::try annulus
Find the area of the ring, first with this law, and then in another way.
+++ Ours
Half of the segment, of the length $3$, starts at the inner circle in the direction of the tangent and ends on the outer circle. If it goes round once, its direction turns once around, and it sweeps over the ring. So the area is that of a disc with the radius $3$, and this is $9\pi$.

In the other way: let the radii be $r$ and $R$. By the theorem of Pythagoras $R^2 = r^2 + 3^2$. So the ring has the area $\pi R^2 - \pi r^2 = 9\pi$.
:::

The same is true for a bicycle. If [its rear wheel goes once around a convex curve](Q:derivative-first) and the front wheel is outside, there is the area $\pi\ell^2$ between the two tracks, whatever the shape of the curve. Here $\ell$ is the distance between the wheels.

:::try dog
A dog does not want to go for a walk. Its owner goes along a straight road, and pulls it behind them on a tight lead of the length $1$. At first the dog sits beside the road, so that the lead is at a right angle to it. The dog is pulled in the direction of the lead at every moment. How large is the area between its way and the road, if the owner goes on for ever?
+++ A hint
The lead is always a tangent of the way of the dog. How far does its direction turn altogether?
+++ Ours
The dog moves in the direction of the lead. So the lead is a tangent of its way, and it always has the length $1$. It sweeps over the area between the way of the dog and the road. Its direction turns from the right angle towards the direction of the road, which it approaches more and more. That is a quarter of a full turn. So the area is a quarter of a disc with the radius $1$, that is $\frac\pi4$.
:::

The area goes on without end along the road, and yet it is finite, and we have not even written down an equation for the way of the dog.

:::try arch
A wheel with the radius $r$ rolls on a straight road. A point on its rim describes an arch from one contact with the road to the next. How large is the area under the arch?
+++ A hint
At each moment the wheel turns around the point at which it touches the road. In which direction does the point on the rim move? To which point of the wheel does this direction lead?
+++ Another hint
Look at the rest of the rectangle around the arch. It is swept by segments that end at the top of the wheel.
+++ Ours
At each moment the whole wheel turns around the lowest point $K$, where it touches the road. So the point $P$ of the rim moves at a right angle to the segment $KP$. The highest point $H$ of the wheel lies opposite to $K$, so by the theorem of Thales the angle at $P$ between $K$ and $H$ is a right one. So $P$ moves along the line through $H$: the segment $PH$ is a tangent of the arch. At the top of the arch it shrinks to a point. So take the two halves of the arch one after the other.

The rectangle around the arch has the width $2\pi r$ and the height $2r$, so the area $4\pi r^2$. The segments $PH$ sweep over the part of it above the arch, since $H$ runs along its upper side. Now move all these segments in parallel so that they start from one point $H$. If one runs along with the wheel, $H$ stands still, and $P$ goes once around the rim. So the segments fill just the disc of the wheel, with the area $\pi r^2$. For the area it does not matter which end of the segment is held. So there remains $4\pi r^2 - \pi r^2 = 3\pi r^2$ under the arch.
:::

So the arch has exactly three times the area of the wheel.

# A noodle on lined paper
@ How often does a bent wire cross the lines of a sheet of paper?

A sheet is ruled with parallel lines at the distance $d$. You throw a needle on it, any way it likes to fall. How often does it lie across a line? Georges-Louis Leclerc de Buffon asked this in the eighteenth century. The answer is usually calculated with an integral over all positions of the needle. There is a way without any calculation, and it shows more.

:::piece noodle
:::

*Throw each of the shapes many times.* All of them are made of a wire of the same length. The circle always has two crossings, and the needle has none, one, two or more. But the averages come close to each other.

What we want is the *mean number of crossings*: the average over all positions, each with the same weight.

:::try additive
Show that for wires made of finitely many straight pieces the mean number of crossings is a fixed number $c$ times the length, whatever the shape is. The number $c$ depends only on $d$.
+++ A hint
How are the means of two pieces of wire related to the mean of both together? Does it matter how they are joined?
+++ Another hint
Let $m(\ell)$ be the mean for a straight piece of the length $\ell$. What do you know about $m(\ell + \ell')$?
+++ Ours
The number of crossings of a wire is the sum of the numbers for its pieces, except perhaps if a joint lies exactly on a line, and this has the chance $0$. The average of a sum is the sum of the averages, and this holds even if the pieces are joined and do not fall independently of each other. Each single piece falls like a free piece of the same length. So the mean of the wire is the sum of the means of its pieces, and the shape does not matter.

For a straight piece this gives $m(\ell + \ell') = m(\ell) + m(\ell')$, since one may think of a joint anywhere. So $m(q\ell) = q\,m(\ell)$ for each positive fraction $q$. A longer piece has at least as many crossings. So $m$ grows, and $m(\ell) = c\,\ell$ for all lengths, with $c = m(1)$.
:::

Now we need one single shape for which one knows the mean. There is one for which one need not even throw.

:::try circle
Which one? Find $c$.
+++ A hint
There is a closed curve that always has two crossings, up to a chance of $0$.
+++ Ours
A circle with the diameter $d$, as wide as the distance of the lines. It crosses one of the lines twice wherever it falls, except if it just touches two of them.

It is not made of straight pieces. But put a polygon inside, with its corners on the circle, and another one outside, whose sides touch the circle. A line that crosses the inner one crosses the circle too. So the inner polygon has at most two crossings, up to a chance of $0$, and the outer one has at least two. Hence $c$ times the perimeter of the inner one is at most $2$, and $c$ times that of the outer one is at least $2$. With more and more corners both perimeters approach $\pi d$. So $c\,\pi d = 2$, and
$$c = \frac2{\pi d} .$$
:::

:::law Buffon's noodle
A wire of the length $\ell$, thrown on lines at the distance $d$, has $\dfrac{2\ell}{\pi d}$ crossings on average, whatever its shape is.
:::

For a needle that is not longer than $d$ there is at most one crossing, up to a chance of $0$. So the mean is the chance of a crossing. If it is just as long as $d$, the chance is $\frac2\pi$, about $64$ per cent. The library proves the law [for every curve of finite length](A:geo.integral.buffon).

A few conclusions come for nothing. Some closed curves have the same width in every direction, and yet they are not circles. The rounded triangles that one gets from three arcs are the best known. If such a curve has the width $d$, it lies between two lines at the distance $d$ in whatever direction one takes them.

:::try width
Show that all convex curves with the constant width $w$ have the same perimeter $\pi w$.
+++ Ours
Throw the curve on lines at the distance $w$. Wherever it falls, exactly one line crosses it, or it just touches two of them. The latter has the chance $0$. A line that crosses a convex curve, and not only touches it, crosses it twice. So there are always two crossings, up to a chance of $0$. The mean is $2$, and by the law it is $\frac{2\ell}{\pi w}$. So $\ell = \pi w$.
:::

This is the theorem of Joseph-Émile Barbier from 1860. The proof does not need to know what the curve looks like.

:::try inside
A small convex figure lies inside a larger convex one. A straight line that is drawn at random crosses the larger one. How large is the chance that it crosses the small one too?
+++ A hint
Draw both figures on one transparent sheet, and throw it on lines that are far apart from each other.
+++ Ours
Let $p$ be the perimeter of the small one and $P$ that of the large one. Throw both together, fixed to each other, on lines whose distance $d$ is greater than the diameter of the large one. Then at most one line crosses the figures, and it crosses each of them twice or not at all, up to a chance of $0$. So the chance for the small one to be crossed is half of its mean number of crossings, that is $\frac p{\pi d}$. For the large one it is $\frac P{\pi d}$. Whenever the small one is crossed, the large one is crossed too. So the chance we look for is the quotient $\frac pP$.
:::

In particular the small one has the smaller perimeter. So one more thing has been added up that one would not expect: a length is an integral over all lines, and each line counts as often as it meets the curve.

## The shadow of a cube

One can throw bodies too, and look at their shadows. The sun stands straight above a level table. A cube with the side $1$ hangs over it, turned in any way. How large is its shadow?

:::piece cube
:::

*Turn and tilt the cube.* You see it as the sun sees it, so its outline is the shadow. If a face is level, the shadow has the area $1$. If a corner points to the sun, it is larger. And on average?

To take an average over all directions, one has to know how directions are spread. A direction is a point on a ball with the radius $1$, and equal areas on the ball have equal weights. So we need the areas on a ball. They have a surprising property.

:::try crust
A loaf of bread is a perfect ball. It is cut into slices of the same thickness. Which slice has the most crust?
+++ A hint
A narrow strip of the crust at the angle $\theta$ above the middle has the length $2\pi R\cos\theta$. How wide is it, and how thick is the slice to which it belongs?
+++ Ours
They all have the same. Let the ball have the radius $R$, and let $\theta$ be the angle of a point of the crust above the middle plane, seen from the centre. Its height is $z = R\sin\theta$. A narrow strip between $\theta$ and $\theta + d\theta$ has the width $R\,d\theta$ and goes round a circle with the radius $R\cos\theta$. So its area is $2\pi R\cos\theta \cdot R\,d\theta$. The height grows by $dz = R\cos\theta\,d\theta$ in it. So the area is $2\pi R\,dz$, and the angle has disappeared. A slice with the thickness $t$ has a crust of the area $2\pi Rt$, whether it comes from the middle or from the end.
:::

:::try shadow
Show that the shadow of the cube has the area $|u_1| + |u_2| + |u_3|$, if $u = (u_1, u_2, u_3)$ is the direction of the sun, of the length $1$, seen from the cube. What is the average over all directions, and what is the greatest shadow?
+++ A hint
How large is the shadow of one face? Which faces does the sun see?
+++ Another hint
For the average use the slices: the height of a random point of the ball is spread evenly.
+++ Ours
The sun sees at most three faces, one from each pair, and their shadows cover the shadow of the cube without overlap. The shadow of a face is smaller than the face by the factor $|\cos|$ of the angle between the sun and the direction that stands upright on the face. For the three faces these are $|u_1|$, $|u_2|$ and $|u_3|$. The sum is the shadow.

For the average it is enough to know that of $|u_3|$, since the three are alike. As slices of the same thickness have the same crust, the height $u_3$ of a random point is spread evenly from $-1$ to $1$. So the average of $|u_3|$ is $\frac12$, and that of the shadow is $\frac32$.

The square of $|u_1| + |u_2| + |u_3|$ is at most $3(u_1^2 + u_2^2 + u_3^2) = 3$, and for three equal numbers it is $3$. So the greatest shadow is $\sqrt3$, when a corner points to the sun.
:::

The surface of the cube is $6$, and $\frac32$ is a quarter of it. This is so [for every convex body](A:geo.integral.cauchy-bodies): its mean shadow is a quarter of its surface. For the ball one sees it at once, with the shadow $\pi r^2$ and the surface $4\pi r^2$.

:::answer 2
**What does an integral add up?** Layers, steps, moments of a movement, positions of a needle. What is common to all of them?
:::

# Steps and lanterns
@ When do small pieces not add up to the whole?

Go from one corner of a square to the opposite one, in many small steps to the right and up. If the steps become smaller and smaller, the way can no longer be distinguished from the diagonal. How long is it?

:::try steps
The square has the side $1$. How long is the way with $n$ equal steps, and how long is the diagonal? What about the *area* between the two?
+++ Ours
All pieces to the right together have the length $1$, and all pieces upwards too. So the way has the length $2$, for each $n$. The diagonal has the length $\sqrt2$. The area between them consists of $n$ triangles with the area $\frac1{2n^2}$ each. Together this is $\frac1{2n}$, and it approaches $0$.
:::

So the area follows if a figure approaches another one, and the length does not. For the area one needs the values only. A length depends on the direction too, and the small steps never have the direction of the diagonal.

How does one measure the length of a curve, then? One puts points *on* the curve, joins them by segments, and takes the least number that is not exceeded by any of these sums. For curves this has always been in order. In the nineteenth century people believed that one could do the same for surfaces. One would put points on the surface, join them by triangles, and let the triangles become smaller. This was printed in [a respected textbook](https://en.wikipedia.org/wiki/Schwarz_lantern). Then Hermann Schwarz folded a lantern.

:::piece lantern
:::

*Choose the number of points on each circle and the number of rings.* All corners lie on a cylinder with the radius $1$ and the height $1$. Its area is $2\pi \approx 6.283$. With many rings and few points the paper is folded like an accordion, and its area grows beyond every bound.

:::try fold
Each of the $n$ rings has $2m$ triangles. The base of each is a chord of the circle, and it stretches over the angle $\frac{2\pi}m$. Every second circle is turned by half of this angle. Let $m \ge 3$. Show that the area of the lantern is
$$2m\,\sin\frac\pi m\;\sqrt{1 + n^2\Big(1 - \cos\frac\pi m\Big)^2} .$$
What happens if $n = m^3$ and $m$ becomes larger and larger?
+++ A hint
How far is the middle of a chord from the point of the next circle that lies above it?
+++ Ours
A chord over the angle $\frac{2\pi}m$ has the length $2\sin\frac\pi m$, and its middle has the distance $\cos\frac\pi m$ from the axis. The third corner of the triangle lies on the next circle, in the same direction, at the distance $1$ from the axis. It is higher by $\frac1n$. So the triangle has the height $\sqrt{\frac1{n^2} + \big(1 - \cos\frac\pi m\big)^2}$. There are $2mn$ triangles, each with the area $\sin\frac\pi m$ times this height. If one takes $n$ into the root, one gets the formula.

For large $m$ the factor in front, $2m\sin\frac\pi m$, approaches $2\pi$, and $1 - \cos\frac\pi m = 2\sin^2\frac\pi{2m}$ is about $\frac{\pi^2}{2m^2}$. For $n = m^3$ the product $n\big(1 - \cos\frac\pi m\big)$ is about $\frac{\pi^2m}2$, and it grows beyond every bound. So does the area, although all triangles become as small as one likes and all their corners lie on the cylinder.
:::

If $n$ is only as large as $m$, everything is in order, and the area approaches $2\pi$. The triangles then lie flatter and flatter against the cylinder. For $n = m^3$ they stand up almost at a right angle to it. The corners are right, and the directions are wrong. It is as with the steps.

But one thing remains true for lengths. In the limit a length can get lost, and it cannot come from nowhere.

:::try shorter
Curves $c_1, c_2, c_3, \dots$, each run through in the time from $0$ to $1$, approach a curve $c$: at each time $t$ the point $c_n(t)$ approaches $c(t)$. None of the $c_n$ is longer than $\ell$. Show that $c$ is not longer than $\ell$ either.
+++ A hint
Look at finitely many points of $c$ only.
+++ Ours
Take finitely many times $t_0 < t_1 < \dots < t_k$. The sum of the distances $|c_n(t_i) - c_n(t_{i-1})|$ is at most the length of $c_n$, so at most $\ell$. For large $n$ each of these finitely many points comes as near as one likes to $c(t_i)$. So the sum of the distances $|c(t_i) - c(t_{i-1})|$ is at most $\ell$ too. This holds for each choice of the times, and the length of $c$ is the least number that is not exceeded by these sums.
:::

# Your turn
@ What do you want to add up, and along what?

You can cut a body into layers or turn it round, stretch a sheet or run along with a tangent, and average over all positions. In each of the following problems the first question is what one should add up.

## Four problems

:::try pizza
**An uneven pizza.** Two people share a round pizza. They cut it four times through one point, which is *not* the centre, each time after turning the knife by $45°$. So there are eight pieces of different sizes. They take them in turn as they lie around the point. Show that both get the same amount.
+++ A hint
An area around a point is $\frac12\int r(\varphi)^2\,d\varphi$, where $r(\varphi)$ is the distance to the rim. Which four directions belong together?
+++ Another hint
Two chords through the point cross at a right angle. What is the sum of the squares of the four pieces?
+++ Ours
Let the pizza have the radius $R$. Take two chords through the point $P$ that cross at a right angle, and let their distances from the centre be $p$ and $q$. The first chord has the half length $\sqrt{R^2 - p^2}$, and $P$ lies on it at the distance $q$ from its middle. So its two pieces are $\sqrt{R^2 - p^2} + q$ and $\sqrt{R^2 - p^2} - q$, and the sum of their squares is $2(R^2 - p^2 + q^2)$. For the second chord it is $2(R^2 - q^2 + p^2)$. Together this is $4R^2$, in whatever direction the chords lie.

One person gets the pieces that lie in four sectors of $45°$, each turned by $90°$ from the last. The total area of these is
$$\frac12\int_0^{45°}\Big(r(\varphi)^2 + r(\varphi + 90°)^2 + r(\varphi + 180°)^2 + r(\varphi + 270°)^2\Big)\,d\varphi ,$$
if one counts the angle $\varphi$ from the first cut. Under the integral there is always $4R^2$. The angle of $45°$ is $\frac\pi4$, so the area is $\frac12 \cdot \frac\pi4 \cdot 4R^2 = \frac{\pi R^2}2$. This is half of the pizza.
:::

:::try snow
**When did it begin to snow?** It began to snow in the morning, and it went on evenly. At noon a snow plough set out. It clears the same amount of snow in each minute, so it becomes slower as the snow gets deeper. In the first hour it came two kilometres far, in the second hour one. When did it begin to snow?
+++ A hint
Let it have snowed for $T$ hours at noon. How does the speed depend on the time?
+++ Another hint
The way is an area under a graph like that of $\frac1x$.
+++ Ours
Count the time $t$ in hours from the first flake. The depth of the snow is proportional to $t$, so the speed is $\frac ct$ with some number $c$. If the plough starts at the time $T$, it comes $c\,L\big(\frac{T+1}T\big)$ far in the first hour, by the sliding of the curve, and $c\,L\big(\frac{T+2}{T+1}\big)$ in the second. The first is twice the second, so
$$\frac{T+1}T = \Big(\frac{T+2}{T+1}\Big)^2 , \qquad (T+1)^3 = T(T+2)^2 .$$
If one multiplies out, there remains $T^2 + T - 1 = 0$, so $T = \frac{\sqrt5 - 1}2 \approx 0.618$ hours. These are about $37$ minutes. It began at about $11{:}23$.
:::

:::try mirror
**Too hard to calculate.** Find
$$\int_0^{\pi/2}\frac{dx}{1 + (\tan x)^{\sqrt2}} .$$
At $x = \frac\pi2$ the function has the value $0$.
+++ A hint
What becomes of the function if one replaces $x$ by $\frac\pi2 - x$?
+++ Ours
If one runs through the stretch backwards, the area stays the same. Now $\tan\big(\frac\pi2 - x\big) = \frac1{\tan x}$. With $t = (\tan x)^{\sqrt2}$ the function has the value $\frac1{1 + t}$ at $x$, and at $\frac\pi2 - x$ it has the value $\frac1{1 + \frac1t} = \frac t{1 + t}$. The sum of the two is $1$, and at the ends it is so too. So twice the area is $\frac\pi2$, and the integral is $\frac\pi4$. The number $\sqrt2$ plays no part. One gets the same for every other exponent that is positive.
:::

:::try tiles
**Whole sides.** A large rectangle is covered by finitely many smaller rectangles without gaps and without overlaps, and all sides are level or upright. Each of the small ones has *at least one* side with a whole length, either its width or its height. Show that the large one has this property too.
+++ A hint
Find a function on the sheet whose integral over a small rectangle is zero because of the whole side, wherever the rectangle lies.
+++ Another hint
The integral of $\sin(2\pi x)$ over a stretch of a whole length is $0$. Try $\sin(2\pi x)\sin(2\pi y)$.
+++ Ours
Lay the lower left corner of the large rectangle at the origin, and let it have the width $a$ and the height $b$. Add up the function $\sin(2\pi x)\sin(2\pi y)$ over the sheet. Over a rectangle from $u$ to $v$ and from $s$ to $t$ one gets the product
$$\int_u^v\sin(2\pi x)\,dx \cdot \int_s^t\sin(2\pi y)\,dy .$$
If one of the two sides has a whole length, one of the factors is $0$, since a wave has as much above the axis as below. So the function gives $0$ over each small rectangle, and hence over the large one. This means
$$\frac{1 - \cos(2\pi a)}{2\pi} \cdot \frac{1 - \cos(2\pi b)}{2\pi} = 0 .$$
So $\cos(2\pi a) = 1$ or $\cos(2\pi b) = 1$, and this says that $a$ or $b$ is a whole number.
:::

## Still open

**Equal for a reason.** The numbers $\pi$, $\ln 2$ and many others are integrals of simple functions, over regions that are described by polynomials with whole numbers. Sometimes two of these integrals are equal, though they look quite different. In all known cases one can pass from one to the other with three rules: one may add, one may change the variables, and one may use the theorem that connects slope and area. Maxim Kontsevich and Don Zagier supposed in 2001 that this is always so. Then no equality of this kind would be an accident. Even for quite special numbers this [seems to be out of reach](https://user.math.uzh.ch/ayoub/PDF-Files/periods-GKZ.pdf), and in December 2026 we found no proof.

**The smallest cover.** Which convex figure has the smallest area, if every figure with the diameter $1$ is to fit under it? The diameter of a figure is the greatest distance between two of its points, and one may turn the figure and turn it over. Henri Lebesgue asked this in 1914. A regular hexagon whose opposite sides are at the distance $1$ is large enough, and since then people have been cutting off smaller and smaller corners. [The smallest known cover has an area of about $0.8441$, and it is known that one needs at least about $0.832$](https://arxiv.org/abs/2512.04023). Nobody knows where the truth lies in between.

:::answer 3
**What does an integral add up?** Answer for the last time. Say what one demands of it, what one can choose freely, and where one has to be careful.
:::

:::ours
**Our answer.** An integral adds up a quantity that is spread over something: a height over a stretch, a cut over the heights of a body, a turning over time, a number of crossings over all positions of a needle. Two demands fix it for continuous functions. On each piece it lies between what the least and the greatest value would give, and the pieces are added.

From the two demands follows what one uses for calculating: the area grows at its moving edge as fast as the height there says. But often it is better not to calculate. If one adds in another order, or along another direction, or stretches the sheet, one may see that two sums are equal although one knows neither of them. So the drilled ball, the area under $\frac1x$, the ring, the way of the dog and the noodle were done without a formula for the curve.

One has to be careful about *what* is spread. Volumes and areas depend on places only. For lengths and for the areas of curved surfaces the directions count too. There it is not enough that the small pieces lie close to the whole.
:::

:::found
- That equal cuts at each height give equal volumes, and what follows for the ball, the drilled ball and two crossing pipes
- That two demands leave only one number for the area under a continuous function, and that this area grows at its edge with the slope $f(x)$
- That a rule with three cuts is exact whenever the area of the cut is a polynomial of a degree of at most three
- That the area under $\frac1x$ turns products into sums, and what the number $e$ has to do with it
- That a tangent that turns always to the same side sweeps over as much as if it turned around a point, as long as it sweeps over no place twice
- That a wire crosses parallel lines $\frac{2\ell}{\pi d}$ times on average, whatever its shape is
- That slices of a ball with the same thickness have the same crust, and that the mean shadow of a cube is a quarter of its surface
- That the lengths of curves and the areas of folded surfaces need not approach what they seem to approach
:::
