title: Nothing below zero
question: What changes when the weights must not be negative?
design: positive-weights
needs: points and lines with coordinates; means with weights; systems of linear equations; sums of angles in a polygon
colour: #9a3d12
form: chapters

# Three lamps
@ Why can no screen show every colour?

Each dot of a screen is made of three tiny lamps: a red one, a green one and a blue one. The screen mixes. It makes each lamp stronger or weaker, and your eye sees one colour.

Here is the map of all colours that an eye can see, without regard to how bright they are. On the curved border stand the pure lights, as they stand in the rainbow. The numbers are their wavelengths. On the straight side below stand the mixtures of the two ends.

The map is made so that mixing is easy to see: *the mixture of two lights lies on the segment between them*. Each light also has a strength. It acts as a weight, and a mixture lies at the centre of gravity.

:::piece lamps
:::

*Pull the three lamps.* At the beginning they stand where the lamps of a usual screen stand. The grey part has no colours here, because your screen cannot show them. Then choose one of the pure lights on the border, and read how much of each lamp it would need.

:::try shares
Let the lamps stand at $A$, $B$ and $C$, not on one line, and let $P$ be a point of the plane. Show that there is exactly one way to write $P = uA + vB + wC$ with $u + v + w = 1$. What do the three numbers have to do with areas?
+++ A hint
Write $P - A$ with the two arrows $B - A$ and $C - A$.
+++ Another hint
How does the area of the triangle $PBC$ change if $P$ moves parallel to $BC$? And if it moves towards $A$?
+++ Ours
The arrows $B - A$ and $C - A$ do not lie on one line. So there are exactly one $v$ and one $w$ with $P - A = v(B - A) + w(C - A)$. Put $u = 1 - v - w$.

The number $u$ is $0$ on the line $BC$ and $1$ in $A$, and it changes evenly. The same is true for the height of $P$ above $BC$, divided by the height of $A$. So $u$ is the area of $PBC$ divided by the area of $ABC$, and it is negative when $P$ lies on the other side of $BC$ than $A$. For $v$ and $w$ it is the same with the other sides.
:::

So every pure light can be calculated from the three lamps. For the light of the wavelength $500$ and the lamps of a usual screen one gets about
$$-0.66 \text{ red} + 1.22 \text{ green} + 0.45 \text{ blue} .$$
The calculation does not mind. But no lamp can shine with the strength $-0.66$.

In the twenties of the last century William David Wright and John Guild [measured such numbers](https://en.wikipedia.org/wiki/CIE_1931_color_space) in London. People looked at a small disc. On one half was a pure light, on the other half a mixture of three lamps, and they had to turn the lamps until both halves looked the same. For most pure lights it was not possible.

:::try behind
What can one do in this experiment to measure a *negative* amount of red?
+++ A hint
An equation stays true if one adds the same on both sides.
+++ Ours
Take the red lamp away from the mixture and let it shine on the *other* half, on the pure light. If now
$$\text{pure} + 0.66 \text{ red} = 1.22 \text{ green} + 0.45 \text{ blue},$$
then one has measured the number $-0.66$. So they did it. A negative weight is a positive one on the other side.
:::

Could one build a better screen, with four lamps, or with ten?

:::try never
Show: if a point of the map is a mixture of finitely many lamps with positive weights, and no segment between two other points of the map passes through it, then it is one of the lamps itself. What does this say about screens?
+++ A hint
Group the lamps: one of them, and all the others together.
+++ Ours
Let $P = w_1L_1 + \dots + w_kL_k$ with positive weights and the sum $1$, and suppose that $P$ is none of the lamps. Then there are at least two lamps. Mix all but the first one: $M = \frac{w_2L_2 + \dots + w_kL_k}{1 - w_1}$. This is a colour, so it is a point of the map. And $P = w_1L_1 + (1 - w_1)M$ lies on the segment from $L_1$ to $M$. It is different from $L_1$, so it is different from $M$ as well, for otherwise $L_1 = M = P$. So a segment of the map passes through it.

Where the border of the map is curved, no segment passes through a pure light. So such a light has to be a lamp itself. On the curved part there are infinitely many of them. So no finite number of lamps is enough.
:::

The map knows even more. From about $570$ on, the border is almost straight. So a pure orange can be mixed from red and a yellowish green, and the eye does not notice. But round $520$ the border turns sharply. There a screen with three lamps loses much.

With ten lamps there are many recipes for one colour. Do we ever need all of them?

:::try three
Ten lamps stand on the map. Show that each colour that they can mix can already be mixed from three of them.
+++ A hint
If more than three lamps are on, one can change all weights without changing the colour. How long?
+++ Ours
That is [Carathéodory's theorem](A:geo.convex.caratheodory) in the plane. Here is the way to see it. Suppose that at least four lamps $L_i$ shine with weights $w_i > 0$. Look for numbers $c_i$, not all $0$, with $\sum c_i = 0$ and $\sum c_iL_i = 0$. These are three equations, one for the sum and two for the coordinates, and there are at least four unknowns. So there are such numbers.

Now change the weights to $w_i - sc_i$ and let $s$ grow from $0$. The colour and the sum of the weights do not change. As $\sum c_i = 0$, some $c_i$ is positive, and so some weight becomes smaller. At some moment a weight is $0$ for the first time. Stop there. One lamp is off, and nothing was negative. Go on until at most three are on.
:::

Remember this trick. *Move the weights along a direction that changes nothing that matters, until the first one meets the wall at zero.* Because of the wall the first zero comes while all other weights are still allowed.

:::read R:dev.geo.between.hull.the-dog-is-home | The points between two points and between many, and a dog that swam seven times
:::

:::answer 0
A first answer, however rough. **What changes when the weights must not be negative?** What can one reach with all weights, and what with positive ones only?
:::

# Above the curve
@ What happens to a mean if the scale is bent?

A car drives for an hour at $80$ and for an hour at $120$ kilometres an hour. Another one drives for two hours at $100$. Both have gone $200$ kilometres in two hours. Which one has used more fuel against the wind?

The force of the wind grows like the square of the speed, and so the work in each hour grows like its *cube*. The first car pays $8^3 + 12^3 = 2240$, the second one $2 \cdot 10^3 = 2000$. The one that changed its speed pays $12$ per cent more. Was that luck?

:::piece pins
:::

*Hang weights on three points of the curve, and look at their centre of gravity.* It never lies below a curve that is bent upwards. Then take $B$ away and make $C$ negative.

:::try load
Let $f$ be a function on an interval whose curve is bent upwards: between two points of the curve, the curve is never above the segment that joins them. Let $w_1, \dots, w_n \ge 0$ have the sum $1$. Show that
$$f(w_1x_1 + \dots + w_nx_n) \le w_1f(x_1) + \dots + w_nf(x_n) .$$
+++ A hint
Say it with the points $P_i = (x_i, f(x_i))$. What is the set of all points on or above the curve like?
+++ Ours
Let $G$ be the set of points on or above the curve. With two points it contains the segment between them: the segment lies above, or on, the one between the points of the curve below them, and that one lies on or above the curve. So $G$ is convex. Then it contains every mixture of its points with weights that are not negative, by adding one point after the other. The centre of gravity of the $P_i$ is such a mixture. So it lies in $G$, and that is the claim.
:::

This is [Jensen's inequality](A:ana.ineq.jensen). For the car take $f(x) = x^3$ on the numbers from $0$ on. So for a given distance and a given time an even speed is at least as good as any drive with finitely many speeds, one after the other.

:::try product
Show for positive numbers $a_1, \dots, a_n$ that $\sqrt[n]{a_1a_2 \cdots a_n} \le \frac{a_1 + \dots + a_n}n$.
+++ A hint
Which function turns a product into a sum?
+++ Ours
The logarithm. Write $a_i = e^{x_i}$. The curve of $e^x$ is bent upwards, as its slope only grows. With all weights $\frac1n$ we get
$$e^{(x_1 + \dots + x_n)/n} \le \frac{e^{x_1} + \dots + e^{x_n}}n .$$
On the left stands the root of the product.
:::

:::try polygon
Of all polygons with $n$ corners on a given circle, and with the centre of the circle inside, show that none has a greater area than the regular one.
+++ A hint
Cut the polygon into triangles at the centre.
+++ Another hint
On which side of its segments does the curve of the sine lie between $0$ and $\pi$? Look at its slope.
+++ Ours
Let the radius be $1$. Lines from the centre to the corners cut the polygon into $n$ triangles with angles $\alpha_1, \dots, \alpha_n$ at the centre. Each angle is between $0$ and $\pi$, and their sum is $2\pi$. The triangle number $i$ has the area $\frac12\sin\alpha_i$.

Between $0$ and $\pi$ the sine is bent *downwards*, for its slope, the cosine, only falls. So the inequality holds the other way round:
$$\tfrac12\bigl(\sin\alpha_1 + \dots + \sin\alpha_n\bigr) \le \tfrac n2\sin\tfrac{2\pi}n .$$
On the right stands the area of the regular polygon. So none is greater.
:::

What about the negative weight in the picture? With a negative weight the centre of gravity leaves the segment, and what was true may turn round.

:::try beyond
Let $f$ be bent upwards, as before. Somebody knows $f(P)$ and $f(Q)$ and draws the straight line through these two points, to guess the other values. On which side is the guess wrong, between $P$ and $Q$ and beyond $Q$?
+++ A hint
If $R$ lies beyond $Q$, then $Q$ lies between $P$ and $R$.
+++ Ours
Between $P$ and $Q$ the guess is never too low, by what the word "bent upwards" means.

Now let $R$ lie beyond $Q$, so $R = (1 + s)Q - sP$ with $s > 0$. Then $Q = \frac{1}{1+s}R + \frac s{1+s}P$ is a mixture with positive weights. So $f(Q) \le \frac1{1+s}f(R) + \frac s{1+s}f(P)$, and this says
$$f(R) \ge (1 + s)f(Q) - sf(P) .$$
On the right stands the guess. So beyond $Q$ it is never too high. *With two points, one of them with a negative weight, the inequality turns round.* With more points either may happen.
:::

So to guess between two things that one knows is something quite different from guessing beyond them: one errs to the other side. How large the error is, the two values do not say in either place.

:::answer 1
Answer again. **What changes when the weights must not be negative?** What does one know about a mean without knowing the weights?
:::

# Insert and leave out
@ How does one draw a curve that does nothing unexpected?

A carpenter wants a round edge. They take a board with corners and saw off each corner. Now there are twice as many corners, but they are flatter. They saw again.

:::piece corners
:::

*Pull the black points, and saw.* Then count: how often does the coloured line meet the polygon, and how often the new one? Try to find a line that meets the round curve more often. Then choose the other rule, which makes a curve *through* the points.

Each cut puts two new points on the sides of a corner, at a quarter of each side, and removes the corner. George Chaikin [published this in 1974](https://en.wikipedia.org/wiki/Chaikin%27s_algorithm), to let computers draw curves quickly.

:::try saw
Let a list of points be given, each joined to the next, and a line on which none of the corners lies, old or new. Show that after a cut the line meets the polygon at most as often as before. Show that the polygon does not become longer.
+++ A hint
Do it in two steps. First put the new points on the sides, and remove nothing.
+++ Ours
*Insert.* If one puts a new corner on a side, the drawing does not change at all.

*Leave out.* Now remove a corner $B$ between its neighbours $X$ and $Y$. Two sides $XB$ and $BY$ are replaced by $XY$. If the line meets $XY$, then $X$ and $Y$ lie on different sides of it. The point $B$ is on one of the two sides. So the line also met exactly one of $XB$ and $BY$. So the number does not grow. And $XY$ is at most as long as the way through $B$.
:::

It is worth saying once more, for lists of numbers. The *changes* of a list are the places where the sign changes, when one leaves out all zeros. So $3, 0, -1, -2, 5$ has two changes.

*If one inserts between two neighbours a number that lies between them, or is equal to one of them, the number of changes remains the same. If one leaves out a number, it does not grow.* If one of the two neighbours is zero, the new number is zero or has the sign of the other one. So it adds no change.

Nobody can hide something between two neighbours as long as the weights are not negative. This small remark is strong. Here are the curves with which letters and cars are drawn. To the points $P_0, \dots, P_n$ belongs the curve
$$C(t) = \sum_{i=0}^n \binom ni t^i(1-t)^{n-i}\,P_i , \qquad 0 \le t \le 1 .$$
All weights are at least $0$, and their sum is $1$.

:::law No more than the pins
Let $b_0, \dots, b_n$ be real numbers and $p(t) = \sum_{i=0}^n \binom ni t^i(1-t)^{n-i}\,b_i$. Then for all $0 < t_1 < \dots < t_m < 1$ the list $p(t_1), \dots, p(t_m)$ has at most as many changes as the list $b_0, \dots, b_n$. So the curve $C$ changes the side of a line at most as often as the polygon $P_0P_1 \dots P_n$ does.
:::

For the proof we use the construction of Paul de Casteljau. Write the list $b_0, \dots, b_n$ in a row. Below each pair of neighbours $a, b$ write $(1 - t)a + tb$. So a shorter row comes up. Do the same with it, until a single number is left.

:::try tip
Show that this last number is $p(t)$. Show that the numbers at the right edge of the triangle, from bottom to top, are the pins for the part of the curve from $t$ to $1$: the curve with these pins has at $v$ the value $p(t + (1 - t)v)$.
+++ A hint
Let $L$ stand for "take the left neighbour" and $R$ for "take the right one". How often does each $b_i$ come into the last number?
+++ Another hint
Write $p(t) = \bigl((1 - t)L + tR\bigr)^n b_0$, where $L$ leaves the index as it is and $R$ raises it by one. What is $(1 - u)L + uR$ for $u = t + (1 - t)v$?
+++ Ours
Let $R$ raise the index of a pin by one: $Rb_i = b_{i+1}$, and let $L$ leave it alone. The rows come from the first one by applying $W = (1 - t)L + tR$ again and again. As $L$ and $R$ may change places, the binomial formula holds:
$$W^n b_0 = \sum_{i=0}^n \binom ni (1-t)^{n-i}t^i\, b_i = p(t) .$$

At the right edge stand, from bottom to top, $W^nb_0, \; W^{n-1}b_1, \; \dots, \; b_n$, that is $W^{n-i}R^ib_0$ for $i = 0, \dots, n$. The curve with these pins has at the place $v$ the value
$$\bigl((1 - v)W + vR\bigr)^n b_0 .$$
But $(1 - v)W + vR = (1 - u)L + uR$ with $u = t + (1 - t)v$. So this value is $p(u)$. When $v$ runs from $0$ to $1$, then $u$ runs from $t$ to $1$.
:::

In the same way the left edge, from top to bottom, has the pins for the part from $0$ to $t$.

:::try threads
Prove the law.
+++ A hint
How does one get from the first row to the left edge and the right edge together, by inserting and leaving out?
+++ Another hint
Let the left edge be followed by the right edge. Where does $p(t)$ stand in this list?
+++ Ours
Take the first row. Insert between all neighbours the numbers of the second row, and then leave out all numbers of the first row but the two at the ends. What is left is $b_0$, then the second row, then $b_n$. Do the same with the second row inside this list, and so on. At the end we have the left edge, the number $p(t)$ and the right edge, one after the other. We have only inserted numbers between neighbours and left numbers out. So this list has at most as many changes as the first row.

Begin with $t = t_1$. The right edge is the list for the part of the curve behind $t_1$. Treat it in the same way, with the place that belongs to $t_2$, and so on. At the end there is a long list with at most as many changes as the first one, and in it stand $p(t_1), \dots, p(t_m)$ in this order. Leave out everything else.

For the curve let $b_i$ be the height of $P_i$ above the line, negative on the other side. Then $p(t)$ is the height of $C(t)$, for the height of a mixture is the mixture of the heights.
:::

So whoever pulls the pins knows in advance what the curve can do. If the pins go up all the time, so does the curve, for then a level line meets the polygon at most once, and the curve begins lower than it ends. In no direction has it a wave that the pins do not have.

But it does not go through the pins. Can one have both?

:::try through
A rule that keeps all points and puts new ones between them: between $b$ and $c$, with the neighbours $a$ before and $d$ behind, insert $\frac{-a + 9b + 9c - d}{16}$. Find heights that are all at least $0$ for which the curve goes below $0$.
+++ A hint
Where are the negative weights?
+++ Ours
Take the heights $0, 0, 0, 1$ one after the other. Between the two in the middle one inserts $\frac{-0 + 0 + 0 - 1}{16} = -\frac1{16}$. The new curve goes through all points, but it takes a run before it jumps.

The weights $-\frac1{16}, \frac9{16}, \frac9{16}, -\frac1{16}$ have the sum $1$, but two are negative. So the new number need not lie between its neighbours, and a change can come up where none was.
:::

This rule pays a price. Its curve goes through the points and sometimes swings. The other one never swings more than its pins, and passes by the points. Whoever draws a car takes the second one.

# A net that untangles itself
@ What happens if every knot goes to the middle of its neighbours?

Knots are joined by threads to a net. Some of the knots are nailed on the border of a round table. The others lie anywhere, all in a tangle. Each thread is a rubber band, and pulls the more the longer it is.

:::piece net
:::

*Let go, and watch the crossings.* Tangle the net again as often as you like. Where does it come to rest?

If a thread pulls with a force that is its length times its strength, then a knot is at rest exactly where it is the mean of its neighbours, with the strengths as weights. So we look for places with
$$x_v = \sum_{u} w_{vu}\,x_u , \qquad w_{vu} > 0, \quad \sum_u w_{vu} = 1 ,$$
for each free knot $v$. The sum runs over its neighbours $u$. The weights may even be different from both sides, so that $w_{uv}$ is not $w_{vu}$.

:::try edge
Suppose that from every free knot one can walk along threads to a nail. Show that in the state of rest each free knot lies in the smallest convex region that contains all nails.
+++ A hint
Choose a direction and look at the highest knot.
+++ Ours
Choose a direction and call the height in this direction $h$. Let $m$ be the greatest height of all knots, and suppose that a free knot $v$ has it. Its height is a mean of the heights of its neighbours, with positive weights, and none is greater than $m$. So all neighbours have the height $m$. The same is true for their neighbours, if they are free, and so on. In the end we come to a nail. So a nail has the greatest height.

So in no direction does a free knot lie higher than all nails. A point outside the region would do that in some direction. So all free knots lie in the region.
:::

:::try one
Suppose again that from every free knot one can walk to a nail. Show that there is exactly one state of rest, for every choice of the positive weights.
+++ A hint
How many equations and how many unknowns are there? What is the difference of two states of rest?
+++ Ours
For each coordinate there are as many linear equations as free knots, and as many unknowns. Such a system has exactly one solution for each right side if for the right side $0$ it has only the solution $0$. Here this means: all nails are at $0$. By the last task, used for the greatest and the smallest value, then all knots are at $0$.
:::

So nothing depends on how the net was tangled at the beginning. The place of every knot is decided by the nails and the threads. But why are there no crossings at the end? The equations know nothing about crossings.

William Tutte proved it [in 1963](https://en.wikipedia.org/wiki/Tutte_embedding): suppose that a net *can* be drawn without crossings, and that it hangs together well enough. Take one of the regions of such a drawing, and nail the knots on its border, in their order, to the corners of a convex polygon. Then the net comes to rest without crossings. So one need not know the places of the other knots at all.

:::try cube
Draw the net of the edges of a cube. Nail the four corners of one face to the corners of a square, and give all threads the same strength. Where are the other four knots?
+++ A hint
Guess by what the picture must look like, and check.
+++ Ours
Let the nails be $P_1, \dots, P_4$, going round, with the middle of the square at $0$. We guess that the free knots are $Q_i = s \cdot P_i$ with one number $s$. The knot $Q_1$ has the neighbours $P_1$, $Q_2$ and $Q_4$. So we need $3sP_1 = P_1 + sP_2 + sP_4$. As $P_4 = -P_2$, this says $3s = 1$. So the sides of the inner square are a third as long as those of the outer one. Since there is only one state of rest, this is it.
:::

*Now give one thread a negative strength*, in the piece. It does not pull, it pushes. The rest of the net can bear it for a while. Then a crossing comes up.

:::answer 2
Answer a third time. **What changes when the weights must not be negative?** In the curves and in the net: what was it that could not happen?
:::

# Count the turns
@ Why does nothing cross?

We prove it for nets of triangles. All that we use are two things: a mean with positive weights never lies outside, and one can count.

:::law Nothing crosses
A convex polygon is cut into triangles, such that two triangles have nothing in common, or a corner, or a whole side. Its own corners are the only corners of triangles on its border. Now these outer knots remain where they are, and the inner knots move to new places, such that each of them is a mean of its neighbours with positive weights. The weights may be chosen freely. Then the moved triangles again cut the polygon into triangles in the same sense: none is flat, no two have inner points in common, and together they fill the polygon.
:::

Let there be $i$ inner knots and $a$ outer ones.

:::try angles
Show that there are $T = 2i + a - 2$ triangles.
+++ A hint
Add all angles of all triangles in the *old* drawing, in two ways.
+++ Ours
Each triangle has the sum $\pi$, so together it is $\pi T$. On the other hand, the angles round an inner knot have the sum $2\pi$, and those at the outer knots are together the angles of a polygon with $a$ corners, that is $(a - 2)\pi$. So $T = 2i + (a - 2)$.
:::

Now choose a direction in the *new* drawing and call it "up". We want to say of any two joined knots which one is higher. If they have the same height, we ask the *old* drawing, with a direction there of our choice, in which no two knots have the same height. So we have an order of all knots, without any ties.

Go round a knot $v$ and look at its neighbours one after the other. Some are higher than $v$, some are lower. Let $c(v)$ be the number of changes between "higher" and "lower" on this walk. For an outer knot the walk is not round: it goes from one neighbour on the border to the other.

:::try middle
Show that the sum of all $c(v)$ is equal to the number $T$ of triangles.
+++ A hint
Where in a triangle does a change happen?
+++ Ours
Each step on a walk round $v$ goes from a neighbour $u$ to a neighbour $w$ such that $v, u, w$ is a triangle. It is a change exactly if $v$ is between $u$ and $w$ in the order. Each triangle has exactly one corner that is the middle one. So each triangle gives exactly one change, at this corner.
:::

:::try least
Show that $c(v) \ge 2$ for each inner knot. Show that $c(v) \ge 1$ for each outer knot, except for two of them.
+++ A hint
An inner knot is a mean of its neighbours. Can all of them be higher?
+++ Ours
Let $v$ be an inner knot. If not all its neighbours have the same height as $v$ in the new drawing, then one is truly higher and one truly lower, as the height of $v$ is their mean with positive weights. If all have the same height, we ask the old drawing. There $v$ lies inside, with triangles all round it, so there too some neighbour is higher and some is lower. So on the walk round $v$ there is a change, and as one comes back to the beginning, there are at least two.

The outer knots are the corners of a convex polygon. From its highest corner one goes down on both sides to the lowest one. So each other corner has on the border one neighbour above it and one below it, and that makes at least one change. (Two neighbouring outer knots can have the same height only if they are the ends of a level side at the top or at the bottom. Whichever order the old drawing gives them, the sentence remains true.)
:::

Now add. The sum is at least $2i + (a - 2)$. But it is equal to $T$, and that is the same number. *So nowhere is there room for one more.* Each inner knot has exactly two changes. Each outer knot has exactly one, except the highest and the lowest, which have none. And this is true for every direction in the new drawing, and for every choice in the old one.

This is the whole secret. The rest is to use the freedom that we still have.

:::try flat
Show that no triangle has become flat in the new drawing, that is, that its corners do not lie on one line.
+++ A hint
Suppose that one is flat. Choose "up" at right angles to the line. Then its corners have the same height, and the old drawing decides.
+++ Another hint
Let $v$ be a corner of this triangle, and suppose that $v$ has a neighbour that is truly higher or lower. Choose the direction in the old drawing so that $v$ gets too many changes.
+++ Ours
Let $v, u, w$ be the flat triangle, and suppose first that $v$ has a neighbour that is not at the same height. If $v$ is an inner knot, then it has one that is truly higher and one that is truly lower. On the walk round $v$, the knots $u$ and $w$ follow each other. Go back from $u$ to the last neighbour before it that has truly another height than $v$. Say that it is higher. In the old drawing $v, u, w$ is a real triangle. So there we may choose a direction in which $u$ is lower than $v$, and $w$ higher. Now the walk has: higher, later $u$ lower, then $w$ higher, and somewhere else a knot that is truly lower. That makes at least four changes. But there are exactly two. If the one before $u$ is lower, exchange the two words.

If $v$ is an outer knot, we do the same on the side on which there is a knot of truly another height. We get at least two changes. But there is at most one.

So all neighbours of $v$ lie on the line, and the same is true for $u$ and $w$. So all triangles at $v$ are flat, and we can go on with their corners. In the end all knots lie on one line. But the outer ones do not.
:::

:::try sides
Let $v$ and $b$ be joined, not along the border. This thread belongs to two triangles, with the third corners $a$ and $d$. Show that in the new drawing $a$ and $d$ lie on different sides of the line $vb$.
+++ A hint
Choose "up" at right angles to the line $vb$.
+++ Ours
No triangle is flat. So $v$ and $b$ are different points, and neither $a$ nor $d$ lies on the line. Suppose that both lie on the same side, say above. In the new drawing $b$ has the same height as $v$. So let the old drawing decide, with a direction in which $b$ is lower than $v$.

On the walk round $v$ the knots $a, b, d$ follow each other: higher, lower, higher. If $v$ is an inner knot, it also has a neighbour that is truly lower, because it has one that is truly higher. So there are at least four changes, and not two. If $v$ is an outer knot, there are at least two, and not at most one.
:::

:::try fill
Finish the proof: show that every point of the polygon that lies on no thread is in exactly one of the moved triangles.
+++ A hint
Walk with a point from outside into the polygon, and count in how many triangles it is.
+++ Ours
All knots lie in the polygon, so all triangles do. Outside, a point is in no triangle. Move it, on a way that passes through no knot. The number of triangles in which it lies can change only when it crosses a thread. If it crosses a side of the polygon, it enters exactly one triangle, as this side belongs to only one. If it crosses an inner thread, it leaves one of its two triangles and enters the other, for they lie on different sides. Threads that it crosses at the same moment do not disturb each other. So inside the number is always $1$.

So no two triangles have inner points in common, and they fill the polygon.

It remains to see that no knot lies on a side of a triangle to which it does not belong, and no two knots at one place. Go round an inner knot $v$. By the last task each triangle follows the one before it on the other side of their common thread. So they all go round in the same sense. And they go round only once, for otherwise there would be more than two changes. So the triangles at $v$ alone already cover a small disc round $v$. If $v$ lay in another triangle too, inside or on the border, this one would have inner points in common with one of them. At an outer knot the triangles fill the angle of the polygon in the same way. So two triangles can meet only in a common corner or a common side.
:::

Look back at where positive weights were used. It was always through the same fact: if a free knot has a neighbour above it, then it also has one below it, and the other way round. Everything else is counting.

# Half a person
@ Can one do without halves?

Means with positive weights are easy to find. One solves equations, or one lets a net come to rest. But often the weights that one gets cannot be used. A plan says that half a machine should be bought, or that somebody should sit half in one team and half in the other. Somebody has to become whole.

:::piece many
:::

A family can choose only among the black points. What can $n$ families have *on average*? *Let $n$ grow.* The holes close.

:::law Almost everybody gets a whole one
Let $A_1, \dots, A_n$ be sets of points in the space with $d$ coordinates, and let $P = a_1 + \dots + a_n$, where each $a_k$ is a mixture of finitely many points of $A_k$ with weights that are not negative and have the sum $1$. Then one can write $P$ in this way such that all $a_k$ but at most $d$ of them are points of $A_k$ themselves.
:::

:::try folkman
Prove it.
+++ A hint
Among all ways to write $P$ like this take one with as few positive weights as possible. Use the trick with the lamps.
+++ Another hint
Suppose that more than $d$ of the families have to mix. Each of them has two points between which it could shift some weight.
+++ Ours
Take a way to write $P$ with as few positive weights as possible. Suppose that at least $d + 1$ families mix. Choose $d + 1$ of them, and for each of these, say for the family $k$, two points $x_k$ and $y_k$ with positive weights. The $d + 1$ arrows $y_k - x_k$ lie in a space with $d$ coordinates. So there are numbers $c_k$, not all $0$, with $\sum c_k(y_k - x_k) = 0$.

Now each of these families shifts the weight $s \cdot c_k$ from $x_k$ to $y_k$. The sum of the weights remains $1$ in each family, and $P$ does not change. Let $s$ grow until the first weight is $0$. Then we have a way to write $P$ with fewer positive weights. That was impossible.
:::

Lloyd Shapley and Jon Folkman found this, and Ross Starr [used it in 1969](https://en.wikipedia.org/wiki/Shapley%E2%80%93Folkman_lemma) for markets on which one can buy only whole things.

:::try town
In a town with $n$ families each family chooses a point of the same finite set $A$ of the plane, in which no two points are farther apart than $D$. Show that each point of the smallest convex region round $A$ is the average of $n$ such choices, up to an error of at most $\frac{2D}n$.
+++ Ours
Let $Q$ be the point. Then $nQ$ is a sum of $n$ mixtures, each equal to $Q$. By the law all but at most two of them can be replaced by points of $A$. The other two families take any point of $A$ that occurs in their mixture. A mixture is at most $D$ away from each point of $A$, since it lies in the convex region. So the sum is wrong by at most $2D$, and the average by at most $\frac{2D}n$.
:::

For a million families the error is almost nothing. The bound for the number of those who are left with a half does not depend on how many families there are. It depends only on how many things are counted.

But what if *many* things are counted, more than there are people?

People are to be divided into two teams. There are many groups: the tall ones, those who can swim, those with glasses, those from the north. In each group the two teams should be as equal as possible. With halves it is easy: everybody goes half into each team, and all groups are divided exactly. What is left of this if nobody can be cut in two?

:::piece teams
:::

Each field is a person. The groups are the five rows, the five columns, and the slanting lines in both directions, which go on at the opposite side. So each person is in four groups. *Press a field to change its team.* Groups in which the teams differ by more than $1$ are marked. Can you make all $20$ groups differ by only $1$?

:::law Two fair teams
Finitely many people belong to groups, and nobody belongs to more than $t$ of them, where $t \ge 1$. Then they can be divided into two teams such that in every group the numbers of the two teams differ by at most $2t - 1$.
:::

It does not matter how large the groups are or how many there are.

:::try rounding
Prove it.
+++ A hint
Give each person a number between $-1$ and $1$, at first $0$. At the end it has to be $1$ or $-1$. Whoever has arrived there stays.
+++ Another hint
Watch only the groups in which more than $t$ people have not yet arrived. Why are there fewer such groups than people who have not arrived?
+++ Ours
The people who have not arrived yet we call open. At first all are open, and in each group the sum of the numbers is $0$.

Suppose that $m \ge 1$ people are open. Call a group large if it has more than $t$ open people. Count the pairs of an open person and a large group to which they belong. There are at most $tm$, and more than $t$ times the number of large groups, if there is one. So there are fewer than $m$ large groups.

Demand that the sum in each large group does not change. These are fewer equations than open people. So there is a direction in which one can change the numbers of the open people without changing these sums. Go in this direction until the first number arrives at $1$ or $-1$. Then at least one person fewer is open. Go on until nobody is open.

What happens to a group? As long as it is large, its sum remains $0$. From the moment when it is no longer large, at most $t$ of its people are open. Each of them was strictly between $-1$ and $1$, so each number changes by less than $2$ until the end. So the sum at the end is less than $2t$ away from $0$. But it is a whole number. So it is at most $2t - 1$.
:::

József Beck and Tibor Fiala proved this in 1981. It is the trick with the lamps for a third time: change what does not matter, until somebody stands at the wall.

They guessed that much better teams exist, with a difference of at most some fixed number times $\sqrt t$. This was open for more than forty years.

# Your turn
@ What can you do without going below zero?

Four problems: a table, a fraction, a net and a polynomial.

:::try table
**Rounding a table.** In a table with rows and columns stand numbers that are not whole, and the sums of all rows and of all columns are whole. Show that each number can be rounded up or down such that no sum of a row or a column changes.
+++ A hint
If one number in a row is not whole, there is another one.
+++ Another hint
Walk from one such number to the next, in turn along a row and along a column, until you come back to a place.
+++ Ours
As long as there is a number that is not whole, its row contains another one, since the sum is whole. The column of this one contains a further one, and so on. Walk in this way, in turn along a row and along a column. The table is finite, so at some moment the walk comes to a place a second time. Take the walk from the first visit to there. It is a closed walk. If its first and its last step are both along a row, or both along a column, then leave out the place where it closes, and join its two neighbours directly. So one has a closed walk with steps in turn along rows and columns.

Now add $s$ to the numbers on this walk and subtract it, in turn. No sum changes. Let $s$ grow until the first number is whole. None has passed a whole number. So there is one number fewer that is not whole. Go on.
:::

:::try fractions
**Between two fractions.** If one adds numerators and denominators, $\frac12$ and $\frac45$ become $\frac{1 + 4}{2 + 5} = \frac57$. Show that for positive denominators the result always lies between the two fractions. Then explain how a hospital can have a better rate of success than another one for light cases and for heavy cases, and a worse one for all cases together.
+++ A hint
Write the result as a mean with weights.
+++ Ours
We have $\frac{a + c}{b + d} = \frac b{b+d} \cdot \frac ab + \frac d{b+d} \cdot \frac cd$. The weights are positive and have the sum $1$.

So the rate for all cases is a mean of the two rates, but each hospital has its own weights. Let the first one cure $9$ of $10$ light cases and $30$ of $90$ heavy ones, and the second one $72$ of $90$ light cases and $2$ of $10$ heavy ones. The first is better both times, with $0.9$ against $0.8$ and with $0.33$ against $0.2$. But together it has $39$ of $100$, and the second one $74$ of $100$. Each total lies between the two rates of its hospital. Nothing more is promised.
:::

:::try push
**Too strong a push.** Three nails stand at $(0, 0)$, $(6, 0)$ and $(0, 6)$. One free knot is tied to all three, with the strengths $1$, $1$ and $s$. Where is it at rest? For which $s$ does it lie inside the triangle, and what happens near $s = -2$?
+++ Ours
The mean is $\frac{1 \cdot (0, 0) + 1 \cdot (6, 0) + s \cdot (0, 6)}{2 + s} = \Bigl(\frac 6{2 + s}, \frac{6s}{2 + s}\Bigr)$. For $s > 0$ all weights are positive, and the knot is inside. For $s = 0$ it is in the middle of a side.

For $-2 < s < 0$ it lies below the side. If $s$ comes near to $-2$, it runs away to the right and downwards without end. At $s = -2$ there is no state of rest. For $s < -2$ one exists again, but it is no longer a place to which the knot would go: if one moves it a little, it is driven farther away. With positive strengths none of this can happen.
:::

:::try roots
**How many solutions?** How many solutions can the equation
$$t^3 + 3t^2(1-t) - 6t(1-t)^2 + (1-t)^3 = 0$$
have between $0$ and $1$, if one counts only those at which the left side changes its sign? Decide it first without calculating any value.
+++ A hint
Write the left side with the weights $1, 3, 3, 1$.
+++ Ours
It is $p(t) = 1 \cdot (1-t)^3 + 3 \cdot (-2) \cdot t(1-t)^2 + 3 \cdot 1 \cdot t^2(1-t) + 1 \cdot t^3$. So the pins are $1, -2, 1, 1$. This list has two changes. So $p$ changes its sign at most twice.

At $t = 0$ and $t = 1$ the value is $1$. In the middle it is $\frac18(1 - 6 + 3 + 1) = -\frac18$. So it changes exactly twice.
:::

:::read R:dev.geo.between.wall.sea-and-garden | When a wall fits between two sets, and a garden that the sea never reaches
:::

## Still open

**Fair teams.** In September 2026 Shengtao Guo, Fang and Lu [put a proof on the web](https://arxiv.org/abs/2609.11189) for a difference of less than $3\sqrt{2\pi t}$, so of the kind that Beck and Fiala had guessed. It answers a more general question of János Komlós: each person is an arrow with at most the length $1$, in a space with as many coordinates as you like, and one chooses for each arrow the sign plus or minus. Then all coordinates of the sum can be kept below a number that depends neither on the number of the arrows nor on that of the coordinates. A few days later there was [a short proof](https://arxiv.org/abs/2609.20979) with the number $36$. What the smallest such number is nobody knows.

**Whole lengths.** Every net that can be drawn on paper without crossings can be drawn so with straight threads. Can one do it with threads that *all have whole numbers as lengths*? Heiko Harborth asked this, and [it is still open](https://arxiv.org/abs/2607.02535). For some kinds of nets it is known.

:::answer 3
For the last time. **What changes when the weights must not be negative?** What does one lose, and what does one get for it?
:::

:::ours
**Our answer.** One loses most of what one could reach. With all weights three lamps reach the whole plane. With positive ones they reach a triangle, and no finite number of lamps reaches a region with a curved border.

What one gets is a cage. A mean lies between the smallest and the greatest. So a curve has no wave that its pins do not have, and a bent scale always errs to the same side. In a net a free knot with a neighbour above it also has one below it, and this fact, with some counting, keeps all threads apart.

And one gets a wall. If a mixture can be changed without changing the result, one goes on until a weight is zero. So each colour that many lamps can mix needs only three of them, and almost every family gets a whole thing. And with a wall at $1$ and at $-1$ two teams come out that are nearly equal in all groups at once, if nobody belongs to many groups.
:::

:::found
- Why a light can need less than nothing of a lamp, and how one measures that
- Why an even speed is cheapest, and why a guess beyond what one knows errs the other way round
- Curves that change sides at most as often as their pins, by inserting and leaving out
- A tangled net that comes to rest without a crossing, and a proof in which there is no room for one turn more
- Two teams that are nearly equal in every group, however many groups there are, if nobody belongs to many of them
:::
