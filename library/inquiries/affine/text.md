title: Nobody's zero
question: What is geometry before anyone has chosen an origin?
design: affine
needs: vectors in the plane and in space, linear maps and matrices of two or three rows; complex numbers in one chapter; the scalar product in one chapter; remainders modulo three in one chapter
colour: #2b3f73
form: chapters

# Six jumps
@ Which sums of places have a meaning?

Put three stones on the floor, anywhere, and call them $A$, $B$ and $C$. A frog sits somewhere. It jumps over the stone $A$ and lands on the other side, just as far from $A$ as before. Then it jumps over $B$ in the same way, then over $C$. Then again over $A$, over $B$, over $C$.

:::piece jumps
:::

*Pull the stones. Pull the frog.* After six jumps it is back. Always. The stones may form any triangle, or lie on a line, and the frog may begin where it likes. It does not come home after three jumps, as a rule, nor after five.

:::try sixjumps
Why does the frog come back?
+++ A hint
What do two jumps do together, first over $A$ and then over $B$? Draw the triangle with the corners "start", "after one jump" and "after two".
+++ Another hint
Two jumps carry the frog by the same arrow wherever it starts. Take the jumps in pairs: $A$ and $B$, then $C$ and $A$, then $B$ and $C$.
+++ Ours
Let the frog go from $X$ over $A$ to $X'$ and over $B$ to $X''$. In the triangle $XX'X''$ the stones $A$ and $B$ are the middles of two sides. So the way from $X$ to $X''$ is twice the way from $A$ to $B$. It does not depend on $X$.

Six jumps are three such pairs: twice the way from $A$ to $B$, twice the way from $C$ to $A$, twice the way from $B$ to $C$. Together this is twice the way round the triangle, from $A$ to $B$ to $C$ and back to $A$. And that is no way at all.
:::

One would like to *calculate* this. The stone $A$ is the middle between $X$ and $X'$, so $X' = 2A - X$. But what is $2A$? What is twice a stone?

For numbers on a line one would say: measure from zero. So draw an arrow to each point from some fixed point $O$, and calculate with the arrows. The trouble is that nobody has put a point $O$ on the floor. Somebody else takes another one and gets other arrows. *Will both find the same place for the frog?*

:::answer 0
A first answer, however rough. **What is geometry before anyone has chosen an origin?** Which statements about places could everybody agree on, though each of them has a zero of their own?
:::

Dates have the same trouble. One may ask how many days lie between two birthdays, and one may ask for the day in the middle between them. Nobody asks for the sum of two birthdays. If one counted the years from another beginning, the sum would be another day.

:::try weights
Take points $P_1, \dots, P_n$ and numbers $w_1, \dots, w_n$, the *weights*. Choose a zero $O$, multiply the arrow from $O$ to $P_i$ by $w_i$, and add. Let the result be the arrow $v$, and let $S$ be the point where it ends if one puts it at $O$. Now somebody takes $O'$ in place of $O$. For which weights do both get the same point $S$? For which do both get the same arrow $v$?
+++ A hint
Let $u$ be the arrow from $O'$ to $O$. Each arrow from $O'$ is $u$ and then the arrow from $O$.
+++ Ours
Each of the arrows gets the addition $u$. So the sum gets the addition $su$, where $s = w_1 + \dots + w_n$ is the sum of the weights.

The new arrow is $v + su$. It is the same as the old one for every choice of $O'$ exactly if $s = 0$.

The new point is reached from $O'$ by $v + su$. The old one is reached from $O'$ by first going to $O$ and then along $v$, that is, by $u + v$. They are the same for every choice of $O'$ exactly if $s = 1$.
:::

:::law What a sum of places means
If the weights have the sum $1$, then $w_1P_1 + \dots + w_nP_n$ is a *point*, the same for all who calculate it, whatever zero they have taken. If the weights have the sum $0$, it is an *arrow*, the same for all. For any other sum both the point and the arrow depend on the zero.
:::

This is the whole law of a geometry without a zero. In $2A - X$ the weights are $2$ and $-1$, with the sum $1$, so the frog's place has a meaning. So has the middle $\frac12P + \frac12Q$. In $B - A$ the sum is $0$, and this is the arrow from $A$ to $B$. But $A + B$ means nothing, and it is not a matter of taste.

Now one can calculate with places without fear, as long as one looks at the sum of the weights. After the jumps over $A$, $B$ and $C$ the frog is at
$$2C - \big(2B - (2A - X)\big) = 2(A - B + C) - X .$$
Call $D = A - B + C$. This is a point, since $1 - 1 + 1 = 1$. *So three jumps are the same as a single jump over $D$.* And whoever jumps twice over $D$ is where they were.

:::try quad
Where is $D$? What happens if there are four stones $A, B, C, D$, and the frog jumps over each of them in turn, again and again?
+++ A hint
$D - A = C - B$.
+++ Ours
$D - A = C - B$: from $A$ to $D$ the way is the same as from $B$ to $C$. So $ABCD$ is a parallelogram, and $D$ is its fourth corner (flat, if the three stones lie on a line).

With four stones the frog moves in one round by $2(B - A) + 2(D - C)$, whatever its place is. This arrow is $0$ if and only if $B - A = C - D$, that is, if $ABCD$ is a parallelogram. In that case the frog is home after four jumps. Otherwise each round carries it further by the same arrow, and it never comes back.
:::

:::try middles
Somebody has drawn a figure with five corners and marked the middle of each side. Then the figure was rubbed out, and only the five middles are left, in their order. Get the figure back. Why can one not do it with four corners?
+++ A hint
Let the frog start at a corner of the figure. Where is it after five jumps over the five middles?
+++ Another hint
Five jumps are the same as one jump. Over which point?
+++ Ours
If the frog starts at a corner, each jump brings it to the next one, and after five jumps it is at the start again. Now five jumps over $M_1, \dots, M_5$ bring $X$ to
$$2(M_5 - M_4 + M_3 - M_2 + M_1) - X .$$
This is one jump over the point $E = M_1 - M_2 + M_3 - M_4 + M_5$. Only one place is not moved by a jump over $E$, and it is $E$ itself. So the corner is $E$, and the other corners are where the frog lands when it starts there. (The five places that one gets do have the given middles, so there is exactly one such figure. It may cross itself.)

Four jumps are a shift. Either it is the shift by $0$, and every starting place gives a figure with the given middles, or there is no such figure at all.
:::

:::read R:dev.grp.actions.torsor.points-without-origin | What can one do with points when none of them is zero?
The same law, found with thermometers and with balance points.
:::

:::found
- Places can be added with weights. With the sum $1$ the result is a place, with the sum $0$ it is an arrow.
- An odd number of jumps is one jump. An even number is a shift.
:::

# One triangle is enough
@ How different are two triangles?

The sun throws the shadow of a window on the floor. The window is a square, and the shadow is not. Its angles are wrong, and so are its lengths. But something is kept: the middle of a bar falls on the middle of its shadow, and a third on a third. For the rays are parallel, and parallels divide all lines that they meet in the same ratio.

So let us call a map *fair* if it respects all sums with the weight $1$:
$$f(w_1P_1 + \dots + w_nP_n) = w_1f(P_1) + \dots + w_nf(P_n), \quad \text{if } w_1 + \dots + w_n = 1 .$$
The usual name is *affine*. Whoever has chosen zeros finds that such a map is [a linear map followed by a shift](A:geo.affine.map-averages). A fair map that can be undone carries lines to lines, parallels to parallels, and middles to middles. It multiplies all areas by one and the same number: it does so with the small squares of a net, which become small parallelograms, all equal, and figures are filled with such squares.

Lengths it does not respect, nor angles. How much freedom does this give?

:::try onemap
Let $ABC$ and $A'B'C'$ be two triangles. Show that exactly one fair map carries $A$ to $A'$, $B$ to $B'$ and $C$ to $C'$.
+++ A hint
Write a point $P$ as $uA + vB + wC$ with $u + v + w = 1$. Can one do this with every point of the plane, and in how many ways?
+++ Ours
Take $A$ as zero. The arrows $B - A$ and $C - A$ do not have the same direction, so each point has exactly one form $P = A + v(B - A) + w(C - A)$. With $u = 1 - v - w$ this is $P = uA + vB + wC$. So each point has exactly one such name $(u, v, w)$ with the sum $1$.

A fair map must send $P$ to $uA' + vB' + wC'$. So there is at most one. And this rule is a fair map. For if one takes an average of several points, the weight of $A$ in the average is the average of their weights of $A$, and in the same way for $B$ and $C$.
:::

So any two triangles are *the same* for a geometry without lengths and angles. This saves a great deal of work. If a statement about a triangle speaks only of lines, parallels, ratios on a line and ratios of areas, then it is true for all triangles as soon as it is true for one. And one may take the most beautiful one.

:::try medians
Join each corner of a triangle to the middle of the opposite side. Show that the three lines meet in one point, that it divides each of them in the ratio $2 : 1$, and that they cut the triangle into six pieces with the same area. You may look at an equilateral triangle only. Why?
+++ Ours
In an equilateral triangle the three lines are its axes of symmetry. They meet in the centre of the circle through the corners. The symmetries carry each of the six pieces to each other one, so they have the same area. So the piece between a corner, the centre and the middle of a side is one of six, and the two pieces at the side $AB$ together have twice the area of the triangle between $B$, the centre $S$ and the middle $M$ of $BC$. The triangles $ABS$ and $SBM$ have the same height from $B$. So their bases $AS$ and $SM$ are in the ratio $2 : 1$.

All this speaks of middles, of lines through a point, of ratios on a line and of ratios of areas. A fair map carries an equilateral triangle to any given one and keeps all of it.
:::

:::try heights
The three heights of an equilateral triangle meet in one point as well. Does it follow by the same argument that the heights of every triangle meet in one point?
+++ Ours
No. A height stands at a right angle to a side, and fair maps do not keep right angles. The images of the three heights are some three lines through the corners, but not the heights of the new triangle. What one gets from the equilateral triangle is a theorem about its medians once more.

(It is true that the heights of every triangle meet in one point. But this needs another proof, and one in which right angles occur.)
:::

One can gain more than one puts in. Here is a question about *ellipses*, with a proof that hardly knows what an ellipse is. An ellipse is a circle that has been carried by a fair map. Which is the largest one that fits into a given triangle?

:::piece triangle
:::

Look at it from the other side. Take any ellipse in the triangle. Some fair map makes a circle of it, and it makes another triangle of the triangle. The ratio of the two areas has not changed. So instead of searching for the best ellipse in one triangle, we can search for *the best triangle round one circle*.

:::try roundcircle
Show that among all triangles that contain a circle with the radius $1$, the equilateral one whose sides touch it has the smallest area, and that it is the only one.
+++ A hint
First push each side parallel to itself towards the circle until it touches. The triangle becomes smaller. Now from each corner two equal pieces of tangent go to the circle. Let their lengths be $x$, $y$ and $z$. Express the area by them.
+++ Another hint
The half angles at the corners have the sum of $90$ degrees and the tangents $\frac1x$, $\frac1y$, $\frac1z$. What does this give for $x + y + z$ and $xyz$? At the end use that the product of three positive numbers is at most the cube of their average.
+++ Ours
If a side does not touch the circle, a parallel nearer to it cuts off a smaller triangle that still contains the circle. So let all three touch. The triangle is made of three kites with the area $x$, $y$ and $z$ (two right triangles with the sides $1$ and $x$ each). So its area is $x + y + z$.

Let $\alpha, \beta, \gamma$ be the half angles. From $\gamma = 90° - (\alpha + \beta)$ we get $\tan\gamma \cdot \tan(\alpha + \beta) = 1$, that is, $\tan\gamma\,(\tan\alpha + \tan\beta) = 1 - \tan\alpha\tan\beta$. With the tangents $\frac1x, \frac1y, \frac1z$ and multiplied by $xyz$ this says
$$x + y + z = xyz .$$
Let $F$ be this number, the area. The product is at most the cube of the average, $F \leq \left(\frac F3\right)^3$. So $F^2 \ge 27$ and $F \geq 3\sqrt3$. Equality holds only for $x = y = z$, and then the triangle is equilateral.
:::

:::law The largest ellipse
In every triangle there is exactly one ellipse with the largest area. It touches the sides at their middles, and it fills $\frac\pi{3\sqrt3}$ of the triangle, about $60$ per cent.
:::

*Proof.* Carry an ellipse in the triangle to a circle with the radius $1$. By the last task its part of the area is at most $\frac\pi{3\sqrt3}$. If it is equal, the new triangle is equilateral and the circle is the one that touches its sides, in the middles. So the ellipse is the image of this circle under the one fair map that carries the equilateral triangle to ours, with the corners in some order. The order makes no difference, because the symmetries of the equilateral triangle do not change its circle. $\square$

Nobody has calculated with an ellipse. The best ellipse was found by taking a worse triangle and repairing it.

:::read R:dev.geo.affine.determined.three-points | How much of a map must one know to know all of it?
What one needs in space and in higher dimensions, and how a map splits into a linear one and a shift.
:::

# Eight litres
@ What do three weights say about a place?

A jug with $8$ litres is full of wine. Beside it stand two empty ones, for $5$ and for $3$ litres. There are no marks on them, so one can only pour until the one jug is empty or the other one is full. *Share the wine into two equal parts.*

The puzzle stands in Bachet's book of the seventeenth century, and it is probably older. One can try for a long time. But the litres in the three jugs always have the sum $8$. So divide them by $8$, and they are three weights with the sum $1$. *They are the name of a point.*

Draw a triangle and give its corners the names of the jugs. If all the wine is in one jug, the point is at this corner. If the jugs hold $a$, $b$ and $c$ litres, it is at $\frac a8A + \frac b8B + \frac c8C$. What does a pouring do to the point?

:::piece jugs
:::

:::try paper
When one pours from one jug into another, the third one does not change. On which line does the point move? Where does it stop? Then draw the region of all points that are possible with jugs for $5$ and $3$ litres.
+++ A hint
Where are all the points with $c = 2$?
+++ Ours
The points with the same weight of $C$ lie on a line parallel to the side $AB$: if $w$ is kept, then $uA + vB + wC$ changes by multiples of $B - A$. So a pouring moves the point parallel to a side of the triangle.

The possible points are those with $0 \le b \le 5$ and $0 \leq c \leq 3$ (and $a = 8 - b - c$ is then never negative). These are two strips that begin at the sides $AC$ and $AB$. Their common part is a parallelogram with a corner at $A$. The pouring ends when one of the jugs is empty or full, that is, when the point meets the edge of this parallelogram.
:::

So a puzzle with jugs is a walk in a parallelogram, always parallel to one of three directions and always as far as the edge. *Now one sees the solution.* There is hardly a choice: whoever does not want to go back to where they were can only go on along one of two chains.

:::try eightlitres
Find both ways from "all in the large jug" to "four and four". How many pourings does each need?
+++ Ours
Write the litres in the order $8$, $5$, $3$. If one fills the jug for $5$ first:
$$\begin{aligned}&(8,0,0), (3,5,0), (3,2,3), (6,2,0),\\ &(6,0,2), (1,5,2), (1,4,3), (4,4,0).\end{aligned}$$
These are $7$ pourings. If one fills the jug for $3$ first:
$$\begin{aligned}&(8,0,0), (5,0,3), (5,3,0), (2,3,3), (2,5,1),\\ &(7,0,1), (7,1,0), (4,1,3), (4,4,0).\end{aligned}$$
These are $8$.
:::

The picture shows more than the way. It shows a rule. Each time the small jug is poured into the middle one, three more litres come into the middle one, and each time it is full, five go back into the large one. So one counts in steps of three, and fives do not matter.

:::try residues
Let the two smaller jugs hold $p$ and $q$ litres, whole numbers without a common divisor except $1$, and let the large one hold $p + q$ litres and be full. Show that every whole number of litres from $1$ to $p + q$ can be measured, each in one of the jugs.
+++ A hint
Let $q < p$. Do always the same: fill the jug $q$, pour it into the jug $p$, and when $p$ is full, empty it into the large one and pour in what is left in $q$. What is in the jug $p$ after $k$ fillings of $q$?
+++ Another hint
The numbers $0, q, 2q, \dots, (p-1)q$ leave different remainders after division by $p$.
+++ Ours
If $p = q$, both are $1$, and the claim is clear. So let $q < p$. After $k$ fillings of $q$, as soon as the jug $q$ is empty again, the jug $p$ holds the remainder $r$ of $kq$ after division by $p$ (or is full, if this remainder is $0$; then empty it). One can always go on: the large jug then holds $p + q - r \ge q$ litres, enough to fill $q$ once more. If $kq$ and $lq$ leave the same remainder, then $p$ divides $(k - l)q$, and since $p$ and $q$ have no common divisor, it divides $k - l$. So for $k = 0, \dots, p - 1$ all remainders $r$ from $0$ to $p - 1$ occur.

So the jug $p$ can hold any number from $0$ to $p - 1$, and $p$ too. At these moments the jug $q$ is empty, and the large one holds $p + q - r$, which takes all values from $q$ to $p + q$. As $q < p$, these two ranges cover everything from $1$ to $p + q$.
:::

If the two numbers have a common divisor, it divides every amount that can ever occur, when one begins with the large jug full. With $6$ and $4$ litres one never gets $5$.

The same paper serves wherever three parts make a whole. People who study soil mark the parts of sand, silt and clay on it, and people who study elections mark the votes of three parties. In all these pictures *a place is a name made of weights*. Three points, and no zero and no axes, are enough to give a name to every point of a plane. In space one needs four.

:::answer 1
You know what sums of places mean, what a fair map keeps, and how three points give names to all others. **What is geometry before anyone has chosen an origin?** What can it see, and to what is it blind?
:::

# A cube on paper
@ When is a drawing right?

Put a dot $O$ on a sheet of paper. Draw three segments from it, in any directions and with any lengths, to $A$, $B$ and $C$. Then add the parallels, until there are twelve lines.

:::piece cube
:::

It looks like a cube. *Pull the three ends about.* Some of the pictures look like a brick or a slab, and some like nothing at all. One would say that most of them are wrong. Is there a rule that the three segments must obey, so that the drawing is a picture of a *cube*?

There are two honest ways to make a picture of a solid without a camera. Let parallel light fall on it and look at the shadow on a sheet of paper. The light may fall on the paper at a right angle, or at a slant.

:::try shadowmap
Show that the shadow in parallel light is a fair map from space to the paper. What follows for the twelve edges of a cube? Why do three of them decide the whole shadow?
+++ Ours
Let $k$ be the direction of the light. Each point $P$ goes to the one point of the paper that differs from $P$ by a multiple of $k$. Let $P_i' = P_i + t_ik$ be the shadows. If the sum of the weights is $1$, then $\sum w_iP_i'$ lies on the paper, because a plane contains the averages of its points, and it differs from $\sum w_iP_i$ by $(\sum w_it_i)k$. So it is the shadow of the average.

A fair map sends equal arrows to equal arrows. (The equation $D - C = B - A$ says $D = B - A + C$, and the weights have the sum $1$.) The twelve edges are three arrows, each drawn four times. So their shadows are three arrows, each drawn four times. This is what we have drawn.
:::

So the lines fit together for any choice of the three segments. What is left is this: a cube has three *equally long* edges at *right angles*. Will there be a cube for every choice?

There is no hope, one thinks. Lengths and right angles are exactly what such a map destroys. But the paper cannot know from what it has been destroyed.

:::try cylinder
Let $M$ be a linear map from space *onto* the plane. So it sends the arrows of one line $k$ to $0$, and no others. Which arrows $x$ are sent to arrows $Mx$ of the length $1$? Show that they end on a tube with the axis $k$, whose cross-section is an ellipse. Then cut this tube with a suitable plane so that the cut is a *circle*.
+++ A hint
If $x$ belongs to the tube, so does every $x$ plus an arrow in the direction $k$. On the plane at a right angle to $k$ the map $M$ can be undone.
+++ Another hint
Let the cross-section have the half axes $p \ge q$. Take the plane of the cross-section and tilt it about the longer axis. What becomes of the half axes of the cut?
+++ Ours
As $M$ does not notice arrows in the direction $k$, the set consists of whole lines in this direction. On the plane $H$ through the zero at a right angle to $k$, the map $M$ is linear and can be undone, and the arrows of $H$ that go to the circle of radius $1$ are the image of this circle under the map that undoes $M$. So they form an ellipse round the zero, with half axes $p \geq q > 0$. This is the cross-section.

Now tilt the plane $H$ by an angle $\theta$ about the long axis of the ellipse. In the new plane the cut has the half axis $p$ as before, and across it the half axis $\frac q{\cos\theta}$, since there the plane climbs along the tube. For $\cos\theta = \frac qp$ both are equal to $p$, and the cut is a circle.
:::

Each elliptic tube, looked at under the right slant, is round. Now it is a small step.

:::law Any three segments
Let $O, A, B, C$ be four points of a plane that do not all lie on one line. Then there are a cube and a direction of parallel light, so that the shadows of one corner of the cube and of its three neighbours on this plane are $O$, $A$, $B$ and $C$.
:::

:::try pohlke
Prove the law.
+++ A hint
Take a cube with edges of length $1$ along three axes, and the linear map $M$ that sends the three edges to $A - O$, $B - O$ and $C - O$. Find the plane $E$ in which the tube has a circular cut. What does $M$ do on $E$?
+++ Ours
The map $M$ is onto the plane, because the three arrows do not all have the same direction. Let $E$ be the plane of the last task and $p$ the radius of the circle. If $x$ is an arrow in $E$ with the length $p$, then $Mx$ has the length $1$. So on $E$ the map $M$ divides all lengths by $p$.

Now make everything in space smaller by the factor $p$, the cube too: its edges have the length $\frac1p$. For an arrow $x$ of the old space let $\frac xp$ be the new one. Lay the plane $E$ on the paper so that the arrow $\frac xp$ for $x$ in $E$ lies exactly on $Mx$. This can be done, because both have the same length for every $x$ in $E$. (If the two only fit after one of them has been turned over, turn $E$ over in space, and the cube with it.)

Let $x$ be any arrow. Write it as $x = e + t$ with $e$ in $E$ and $t$ in the direction $k$. This is possible, since $k$ does not lie in $E$: in $E$ only $0$ is sent to $0$. Light in the direction $k$ throws the end of $\frac xp$ on the end of $\frac ep$, and this is the point $Me = Mx$ of the paper. So the cube with the edges $\frac1p$ along the three axes has the shadow that we wanted.
:::

So there is no wrong drawing. *Whatever you have drawn is a true shadow of a true cube*, if the light may fall at a slant. Karl Pohlke, who taught descriptive geometry, found the law in 1853, and his student Hermann Amandus Schwarz published the first proof [in 1864](https://en.wikipedia.org/wiki/Pohlke%27s_theorem).

Yet some of the pictures looked strange. The eye has a wish of its own: it takes the light to fall at a right angle on the paper. So it asks for more, and now there is a rule.

:::try gauss
Let the paper be the plane of the complex numbers, with $O = 0$, and let $a$, $b$, $c$ be the numbers at $A$, $B$, $C$, not all $0$. Show: the drawing is the shadow of a cube *in light at a right angle to the paper* if and only if
$$a^2 + b^2 + c^2 = 0 .$$
+++ A hint
Put the three numbers into a matrix with two rows, the real parts $u = (u_1, u_2, u_3)$ and the imaginary parts $v = (v_1, v_2, v_3)$. What is the real part of $a^2 + b^2 + c^2$? What is the imaginary part?
+++ Another hint
A cube with the edge $s$ stands somewhere in space. Its three edges are $s$ times three arrows of length $1$ at right angles. Look at the first two coordinates of these three arrows. The rows of such a matrix have the length $1$ and are at right angles too.
+++ Ours
With $a = u_1 + iv_1$ and so on,
$$a^2 + b^2 + c^2 = |u|^2 - |v|^2 + 2i\,(u \cdot v) .$$
So the sum is $0$ if and only if $u$ and $v$ have the same length and are at right angles.

Let a cube with the edge $s$ be given. Its edges from one corner, divided by $s$, are the columns of a matrix whose columns have the length $1$ and are at right angles. The same is then true of its rows. Light at a right angle to the paper leaves the first two coordinates, that is, the first two rows, times $s$. These are $u$ and $v$. So they have the same length $s$ and are at right angles.

Conversely let $u$ and $v$ be at right angles and have the same length $s$. It is not $0$, since $a$, $b$, $c$ are not all $0$. Add to $\frac us$ and $\frac vs$ a third row of length $1$ at right angles to both. Then the columns of the matrix too have the length $1$ and are at right angles. Multiplied by $s$ they are the edges of a cube, and its shadow is our drawing.
:::

One equation between complex numbers, two between real ones: of the six numbers that describe the three segments, four are free. Carl Friedrich Gauss noted the rule without a proof, in papers that were [printed after his death](https://arxiv.org/abs/math/0001097). In the piece above you can see how the sum behaves while you pull. *Bring it to zero, and the picture looks right.*

:::try fourdots
Throw four dots on a sheet of paper, not all on one line. Show that they are the shadow of the four corners of a regular tetrahedron. Is there something special about the regular one?
+++ A hint
Where in the last but one proof was it used that the three edges belong to a cube?
+++ Ours
Nowhere. Let $T$ be any tetrahedron with the corners $T_0, T_1, T_2, T_3$. There is a linear map $M$ that sends the arrows $T_i - T_0$ to the arrows between the dots, and it is onto the plane. The rest is the same as before: on a suitable plane $E$ all lengths are divided by one number. So a tetrahedron of the form of $T$, of a suitable size, has the four dots as its shadow. Nothing is special about the regular one. *Four dots can be the shadow of a tetrahedron of any form you like.*
:::

# A zero that moves
@ How does one weigh on a balance that lies?

Two stones $A$ and $B$ are to be compared on a very fine scale. But the scale grows warm, and its zero moves. Nobody knows how far. If the zero stood still, one would weigh $A$, then $B$, and subtract: weights $1$ and $-1$ with the sum $0$, and the unknown zero disappears. Now it is at another place each time.

Suppose first that the zero moves *evenly*, by the same unknown amount from each weighing to the next. You weigh four times and may choose the order.

:::piece drift
:::

*Press the letters, until all three days say the same.* On each day the zero runs with another speed. The result is the average of the readings with $A$ minus the average of the readings with $B$.

:::try abba
Which orders of two $A$ and two $B$ give the right answer whatever the drift is? Why is $ABAB$ no good? Which rule holds for more weighings?
+++ A hint
The reading number $i$ is $x + c + di$, where $x$ is the true weight of the stone. Add up.
+++ Ours
The constant $c$ disappears, as both averages contain it once. The drift adds $d$ times the average number of the $A$-places and takes away $d$ times the average number of the $B$-places. So the result is right for every $d$ exactly if *the two averages of the numbers are equal*. With four weighings each pair must have the sum $5$. So the orders are $ABBA$ and $BAAB$. In $ABAB$ the averages are $2$ and $3$, and the error is $-d$.

The same rule holds for any number of weighings.
:::

Laboratories that compare weights [use this order](https://www.nist.gov/document/sop-4-double-substitution-20190506pdf): the standard first and last, the unknown weight twice between. It is the law of the weights once more, with one more condition. For readings $r_1, \dots, r_n$ and weights $w_1, \dots, w_n$ the number $\sum w_ir_i$ does not notice where the zero is if $\sum w_i = 0$. It does not notice an evenly moving zero either if also $\sum i\,w_i = 0$.

Now let the zero become faster and faster. With $c + di + ei^2$ there is a third condition, $\sum i^2w_i = 0$. Then $ABBA$ fails, since $1 + 16 \neq 4 + 9$.

:::try sixfail
Can an order of three $A$ and three $B$ help, with simple averages? And why are six weighings hopeless even for an evenly moving zero?
+++ Ours
The places $1$ to $6$ have the sum $21$. It is odd, so the three places of $A$ and the three places of $B$ cannot have the same sum. So even an evenly moving zero gives an error, in every order.
:::

So one would need more weighings. But nobody said that all readings must have the same weight.

:::try binomial
Weigh $A, B, A, B$ and calculate $r_1 - 3r_2 + 3r_3 - r_4$. What comes out if the zero is at $c + di + ei^2$?
+++ A hint
Calculate separately what the stones, $c$, $d$ and $e$ contribute.
+++ Ours
The stones give $A - 3B + 3A - B = 4(A - B)$. The zero gives $c$ times $1 - 3 + 3 - 1 = 0$, then $d$ times $1 - 6 + 9 - 4 = 0$, then $e$ times $1 - 12 + 27 - 16 = 0$. So the result is *exactly four times the difference*, in spite of a zero that runs away faster and faster. It was the order $ABAB$, which was useless before.
:::

:::law Weighing in turns
Weigh $A$ and $B$ in turns, $n \ge 2$ times in all, beginning with $A$. Multiply the readings by the numbers of the row $n - 1$ of Pascal's triangle, with the signs $+, -, +, -, \dots$, and add. If the zero of the scale at the weighing number $i$ is a polynomial in $i$ of degree at most $n - 2$, the result is $2^{n-2}(A - B)$.
:::

:::try turns
Prove it.
+++ A hint
Take the differences of neighbouring readings, $r_1 - r_2$, $r_2 - r_3$, and so on. Then the differences of these. What becomes of a polynomial? What becomes of $A, B, A, B, \dots$?
+++ Ours
Replace a row of numbers by the row of its differences, $r_i - r_{i+1}$. Do this $n - 1$ times. One number is left. In it $r_{i+1}$ has the weight $(-1)^i\binom{n-1}i$, for $i = 0, \dots, n - 1$: in each step a weight is the one of the step before minus its neighbour, which is the rule of Pascal's triangle with signs.

The values of a polynomial of degree $m \geq 1$ become the values of a polynomial of degree at most $m - 1$, and those of a constant become $0$. So after $n - 1$ steps nothing is left of a polynomial of degree at most $n - 2$.

The row $A, B, A, B, \dots$ becomes $D, -D, D, \dots$ with $D = A - B$. And $D, -D, D, \dots$ becomes $2D, -2D, 2D, \dots$ So the first step gives $D$, and each of the other $n - 2$ steps doubles it. At the end it is $2^{n-2}D$.
:::

So "without a zero" has degrees. Somebody who agrees with us about nothing but the differences of places has a fixed zero, and we do not know which. Somebody whose zero moves agrees with us about less, and still about something. For each kind of ignorance there are weights that do not notice it. *What is real is what is left when everyone has used their own zero.*

:::answer 2
**What is geometry before anyone has chosen an origin?** You have seen a zero that is missing, a cube that has lost its right angles, and a zero that runs away. What was it each time that remained?
:::

# The zero comes back
@ When does a figure choose its own zero?

An empty plane has no zero. But put a figure in it, and there may be one that nobody has to choose.

Here are five points, the corners of a pentagon that the sun has thrown on the floor at a slant. Somebody claims that it is the shadow of a *regular* one. How can one find out, without the sun and without the window?

:::piece own
:::

Three corners decide all. In a regular pentagon a turn carries each corner to the next one. Seen on the floor it is no longer a turn, but it is still a fair map that carries each corner to the next. So the shadow of a regular pentagon has this property:

*There is a fair map $f$ with $f(P_0) = P_1$, $f(P_1) = P_2$, $f(P_2) = P_3$, $f(P_3) = P_4$ and $f(P_4) = P_0$.*

Is this enough? Nothing is said of angles or lengths. Let us see what such a map brings with it.

:::try ownzero
Let $f$ be a fair map, and suppose that $f$ done $n$ times changes nothing. Show that some point is not moved by $f$.
+++ A hint
Take any point and follow it. Then take an average.
+++ Ours
Let $P$ be any point, and let $S = \frac1n\big(P + f(P) + f(f(P)) + \dots\big)$ with $n$ terms. This is a point, as the weights have the sum $1$. Since $f$ is fair, $f(S)$ is the average of the images. These are the same $n$ points, moved on by one place, the last one back to $P$. So $f(S) = S$.
:::

So there is a zero, and the figure has chosen it. From now on measure arrows from $S$. Then $f$ is a linear map. And the figure brings still more: *its own ruler*.

:::try ownruler
Let $f$ be a linear map of the plane such that $f$ done $n$ times changes nothing. For two arrows $v$ and $w$ let $v \cdot w$ be the usual scalar product. Find another scalar product $v * w$ that $f$ does not change: $f(v) * f(w) = v * w$.
+++ A hint
Again an average, this time of numbers.
+++ Ours
Let
$$v * w = \frac1n\big(v \cdot w + f(v) \cdot f(w) + f(f(v)) \cdot f(f(w)) + \dots\big)$$
with $n$ terms. If one replaces $v$ and $w$ by $f(v)$ and $f(w)$, the terms move on by one place, and the last one becomes $v \cdot w$. So the value is the same.

It is a scalar product: it is linear in $v$ and in $w$, it is the same for $w * v$, and $v * v$ is a sum of squares of lengths divided by $n$, one of which is the square of the length of $v$. So it is positive for $v \ne 0$.
:::

Measure lengths and angles with the new scalar product. Its "circle" is an ellipse for the old eye, and that is all the difference. In this measure $f$ keeps all distances.

:::law A finite symmetry has a zero and a ruler
Let $G$ be a finite set of fair maps of the plane to itself that can be undone, and suppose that with any two maps $f$ and $g$ the map "first $g$, then $f$" belongs to $G$ too. Then there is a point that none of them moves, and a scalar product with which all of them keep distances.
:::

*Proof.* Take the average of the points $g(P)$ for all $g$ in $G$. A map $f$ in $G$ only exchanges these points: it sends $g(P)$ to $(fg)(P)$, and different maps $g$ give different maps $fg$, because $f$ can be undone. So the average is not moved. Take it as zero. Then the average of the numbers $g(v) \cdot g(w)$ is a scalar product, and $f$ only exchanges the terms. $\square$

So a fair geometry has no new finite symmetries. Each such set $G$ is a set of turns and mirrors, if one looks at it with the right ruler. ([What sets of turns and mirrors there are](A:geo.plane.finite-group), one knows.)

:::law Five corners in a ring
Let $P_0, P_1, P_2, P_3, P_4$ be five different points of the plane, and let some fair map carry each of them to the next, and $P_4$ to $P_0$. Then a fair map that can be undone carries them to the corners of a regular pentagon, either in the order round the pentagon or in the order of its star.
:::

:::try fivering
Prove it.
+++ A hint
If the five points lay on a line, what could the map do on this line? And if they do not, $f$ done five times changes nothing at all. Why?
+++ Another hint
Now use the zero and the ruler. In this measure $f$ is a turn or a reflection.
+++ Ours
*They do not lie on a line.* If they did, $f$ would act on this line by $x \mapsto ax + b$. Done five times, it leaves five different points in place, so it is the identity of the line, and $a^5 = 1$. So $a = 1$, then $5b = 0$ and $b = 0$. Then $P_1 = P_0$, which is false.

So three of them form a triangle. The map $f$ done five times leaves it in place. So it is the identity of the plane, since a fair map is known from a triangle. By the last law (with the five maps $f$, $ff$, and so on) there are a zero $S$ and a ruler for which $f$ keeps distances. A reflection done five times is a reflection and not the identity. So $f$ is a turn about $S$, by an angle of which five make whole turns: $72k$ degrees with $k = 1, 2, 3$ or $4$. For $k = 1$ and $k = 4$ the points run round a regular pentagon, for $k = 2$ and $k = 3$ along its star. All this is in the new measure. Finally a linear map carries the new measure to the usual one: take two arrows that have the new length $1$ and are at a right angle in the new sense, and send them to two such arrows in the usual sense.
:::

Two kinds, and nothing between. Three corners can be chosen at will, as every triangle is as good as any other. But the fourth has then only two places, one for the pentagon and one for the star. In the piece you can go from the one to the other, and nowhere else.

# When one cannot divide
@ What was the average made of?

Twice the zero came back, and both times it was an average. To take an average one adds $n$ things *and divides by $n$*. Is this harmless?

Take it away. Suppose first that there are infinitely many symmetries.

:::try shear
The map $(x, y) \mapsto (x + y, y)$ and all its repetitions have a fixed point. Show that no ruler suits them: there is no scalar product that they all leave alone. And find a fair map without any fixed point.
+++ A hint
What does the map do with the arrow $(0, 1)$ if one repeats it?
+++ Ours
Done $n$ times, the map sends $(0, 1)$ to $(n, 1) = n(1, 0) + (0, 1)$. In a scalar product $*$ that is kept, these arrows would all have the same length. With $p = (1, 0) * (1, 0) > 0$, $q = (1, 0) * (0, 1)$ and $r = (0, 1) * (0, 1)$ the square of this length is $pn^2 + 2qn + r$, and this grows without bound. So there is none.

A shift by an arrow that is not $0$ moves every point.
:::

Infinitely many things have no average, at least not by adding and dividing. But it can go wrong with finitely many too. It depends on the *numbers*.

Everything so far was addition and multiplication of weights. Nobody has asked what kind of numbers they are. So let us take the smallest worlds. Let the only numbers be $0$, $1$ and $2$, and calculate as on a clock with three hours: $1 + 2 = 0$ and $2 \cdot 2 = 1$. The plane over these numbers has nine points $(x, y)$. Lines are given by equations as usual, and each has three points.

:::piece clock
:::

:::try threemedians
Choose a triangle in this plane, that is, three points that do not lie on a line. Where are the middles of its sides? Show that the three medians *never* meet. They are parallel.
+++ A hint
The middle between $B$ and $C$ has the weights $\frac12$ and $\frac12$. What is $\frac12$ on this clock? Then take the arrow from $A$ to this middle.
+++ Ours
As $2 \cdot 2 = 1$, one half is $2$, and $2 = -1$. So the middle between $B$ and $C$ is $2B + 2C = -B - C$. (The sum of the weights is $-2 = 1$, as it should be.) The arrow from $A$ to it is $-A - B - C$. This is the same for all three medians! So they are parallel. It is not $0$, for otherwise $A$ itself would be the middle between $B$ and $C$, and the three points would lie on a line.

In the usual plane the medians meet at $\frac13A + \frac13B + \frac13C$. Here $3 = 0$, and there is no $\frac13$.
:::

What becomes of the zero that comes back? The shift $x \mapsto x + 1$ on this clock changes nothing if it is done three times, and it has no fixed point. The proof wanted to divide by $3$.

:::try whole
Let the numbers be the whole numbers, with the points $x = \dots, -1, 0, 1, 2, \dots$ on a line. Find a map $x \mapsto ax + b$ with whole $a$ and $b$ that changes nothing if it is done twice, and that has no fixed point among the whole numbers. Which division fails?
+++ Ours
$x \mapsto 1 - x$. Done twice, it is $1 - (1 - x) = x$. A fixed point would satisfy $2x = 1$. The proof takes the average of $x$ and $1 - x$, and this is $\frac12$. It is the division by $2$ that fails.
:::

:::law One must be able to divide
Let $G$ be a set of $n$ affine maps of a space that can be undone, which contains with any two maps $f$ and $g$ also "first $g$, then $f$". If one can divide by $n$ among the numbers that serve as weights, then $G$ has a fixed point. If one cannot, it need not have one.
:::

The proof is the one that you know: the average of the points $g(P)$. And the two examples show that the condition is not there by accident. A shift by one hour, or the point reflection in a place that does not exist: these are symmetries without a zero.

So there is a zero for everybody who can divide. It sounds like a remark about arithmetic. But it is one reason why finite symmetries are easier to understand with the usual numbers than with a clock on which their number is $0$.

:::read R:dev.geo.affine.coordinates.nine-players | Where do the numbers of a plane come from?
Here the numbers were given and the plane was made of them. There one begins with points and parallels only, and the numbers come out.
:::

:::found
- A figure with finitely many symmetries has its own zero and its own ruler, and both are averages.
- An average needs a division. With a clock for numbers, or with whole numbers, the zero can stay away.
:::

# Your turn
@ What does everybody agree on?

## Four problems

:::try sevenlines
**Seven lines.** In a tetrahedron join each corner to the centre of the opposite face (the point where its medians meet), and join the middles of opposite edges. These are seven lines. Show that they all pass through one point. In which ratios does it divide them?
+++ A hint
Give each corner the weight $\frac14$.
+++ Ours
Let $S = \frac14(A + B + C + D)$. Then
$$S = \tfrac14A + \tfrac34\cdot\tfrac13(B + C + D) ,$$
so $S$ lies on the way from $A$ to the centre of the opposite face, and divides it in the ratio $3 : 1$. In the same way for the other three corners. And
$$S = \tfrac12\cdot\tfrac12(A + B) + \tfrac12\cdot\tfrac12(C + D) ,$$
so $S$ is the middle between the middles of $AB$ and $CD$. In the same way for the other two pairs of edges. No length has been measured, and the tetrahedron may be as crooked as you like.
:::

:::try slices
**Equal slices.** Draw the parabola $y = x^2$ and choose a width $w$. Cut the parabola with a line whose two crossings have the horizontal distance $w$. Show that the slice between the line and the curve has the same area for every such line. Then show that the tangent parallel to the line touches the curve exactly half way, seen from above.
+++ A hint
Look for fair maps that carry the parabola to itself. Where could the point $(0, 0)$ go?
+++ Ours
For a number $h$ let $F_h(x, y) = (x + h,\ y + 2hx + h^2)$. This is a fair map, and it carries $(x, x^2)$ to $(x + h, (x + h)^2)$. So it carries the parabola to itself, and the inverse is $F_{-h}$. Its linear part $(x, y) \mapsto (x, y + 2hx)$ pushes vertical lines along themselves, so it keeps areas. (Seen with the determinant: it is $1$.)

Let the line cut the curve above $s$ and $s + w$. Then $F_{-s - w/2}$ carries the two crossings to the points above $-\frac w2$ and $\frac w2$. So every slice of the width $w$ has the same area as this one. In it the line is level, and the tangent parallel to it touches at $(0, 0)$, half way. Fair maps keep parallels, tangents and middles, and our maps add the same number to every $x$. So it is half way in all slices.
:::

:::try fiveparallels
**Five parallels.** A figure has five corners, no three of them on a line. Each diagonal is parallel to a side, namely the one that has no corner in common with it. Show that the figure is the image of a regular pentagon or of its star under a fair map.
+++ A hint
Let $e_0, \dots, e_4$ be the arrows along the sides. Their sum is $0$. The condition says $e_{i-1} + e_i + e_{i+1} = \lambda_ie_i$ with numbers $\lambda_i$. Let $[v, w]$ be the area of the parallelogram of two arrows, with its sign. First show that all $[e_i, e_{i+1}]$ are equal.
+++ Another hint
The same diagonal is $-(e_{i+2} + e_{i+3})$. Calculate $[e_{i+2}, \lambda_ie_i]$ in two ways. You get a rule that leads from $\lambda_i$ to $\lambda_{i+1}$. After five steps you must be back.
+++ Ours
Count the numbers $i$ modulo $5$. From the corner $P_{i-1}$ to $P_{i+2}$ the way is $e_{i-1} + e_i + e_{i+1}$. This is the diagonal without a common corner with the side $e_i$, so it is $\lambda_ie_i$. It follows that $e_{i-1} + e_{i+1} = (\lambda_i - 1)e_i$.

*Equal areas.* Take the area with $e_i$. It gives $[e_i, e_{i-1}] + [e_i, e_{i+1}] = 0$, that is, $[e_{i-1}, e_i] = [e_i, e_{i+1}]$. So all these areas are the same number $d$. It is not $0$, since three corners in a row do not lie on a line.

*The rule.* The other way round the same diagonal is $-(e_{i+2} + e_{i+3})$. So $[e_{i+2}, \lambda_ie_i] = -[e_{i+2}, e_{i+3}] = -d$. And $e_{i+2} = (\lambda_{i+1} - 1)e_{i+1} - e_i$, so $[e_{i+2}, e_i] = (\lambda_{i+1} - 1)[e_{i+1}, e_i] = -(\lambda_{i+1} - 1)d$. Together $\lambda_i(\lambda_{i+1} - 1) = 1$, or
$$\lambda_{i+1} = 1 + \frac1{\lambda_i} .$$

*Back after five steps.* Done five times, $x \mapsto 1 + \frac1x$ gives $\frac{8x + 5}{5x + 3}$. (The numbers of Fibonacci!) For this to be $x$ we need $5x^2 - 5x - 5 = 0$, so $x^2 = x + 1$. Such an $x$ is not changed by the rule at all. So all $\lambda_i$ are the same number $\lambda$, and it is $\frac{1 + \sqrt5}2$ or $\frac{1 - \sqrt5}2$.

*The map.* Now $e_{i+1} = (\lambda - 1)e_i - e_{i-1}$ for all $i$, with the same numbers. The fair map that carries $P_0, P_1, P_2$ to $P_1, P_2, P_3$ sends $e_0$ to $e_1$ and $e_1$ to $e_2$. So by the rule it sends each $e_i$ to $e_{i+1}$, and each corner to the next. By the law of the five corners we are done.
:::

:::try invariant
**What can be said?** Which of these sentences have a meaning in a geometry of points, weights and nothing else? *The four points are the corners of a parallelogram. The four points are the corners of a rectangle. The curve is an ellipse. The curve is a circle. This triangle has twice the area of that one. This point lies inside the triangle. This side is the longest.*
+++ A hint
If a fair map that can be undone makes a true sentence false, it has no meaning there.
+++ Ours
These have a meaning: *parallelogram* ($A - B + C - D = 0$); *ellipse* (the image of an ellipse is an ellipse, as it is the image of a circle under two fair maps, one after the other); *twice the area* (all areas are multiplied by the same number); *inside* (all three weights are positive).

These have none: *rectangle* and *circle*, since a fair map makes a slanted parallelogram of a square and an ellipse of a circle; *the longest side*, since a fair map can carry the corners of a triangle to those of any other, in any order.

"Inside" needs to know which numbers are positive. On the clock with three hours there is no inside.
:::

## Still open

**The smallest triangle.** Put $n$ points into a square so that the smallest triangle with corners among them is as large as possible. Instead of the square one may take any parallelogram, for only ratios of areas count. How large can it be, when $n$ is large? Hans Heilbronn asked this, and the answer is not known. It is clear that the area cannot be larger than some multiple of $\frac1n$, and [much better bounds](https://arxiv.org/abs/2305.18253) are known. From below one can reach a little more than $\frac1{n^2}$. In September 2026 OpenAI published [a proof](https://github.com/openai/math) that one can do better by a small power of $n$.

**Smaller copies.** Take a convex region, closed, bounded and with inner points, and cover it with smaller copies of itself, made smaller by one and the same factor below $1$ and shifted, but not turned. How many does one need? For a parallelogram it is four, because no smaller copy can contain two of its corners. Four are enough for every convex region in the plane, and only a parallelogram needs all four. In space a box needs eight, and [in November 2026](https://arxiv.org/abs/2611.32334) three authors announced a proof that eight are always enough. Hugo Hadwiger expected $2^n$ for $n$ dimensions. From the dimension four on nobody knows. All parallelograms are one for this question, and that is why no circle and no square is mentioned.

:::answer 3
The last time. **What is geometry before anyone has chosen an origin?** Put your first answer beside this one.
:::

:::ours
It is what everybody finds, whatever zero they have taken. One may add places with weights. If the weights have the sum $1$, the result is a place, and if they have the sum $0$, it is an arrow. That is the whole language. It can say parallel, middle, ratio on a line, ratio of areas, ellipse. It cannot say long, round or upright.

For such a geometry there is only one triangle, and any three segments are a cube. This is a loss, and a gain as well. What has been shown for the most beautiful triangle holds for all, and weights that forget the zero can also forget that it moves.

And yet the zero is not lost for ever. A figure with finitely many symmetries has one, and a ruler too. Both come from an average, and so they come whenever one can divide by the number of the symmetries. Nobody has to choose them. They were in the figure.
:::
