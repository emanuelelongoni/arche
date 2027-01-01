title: The curve that comes back
question: Why do so many different things draw the same curve?
design: conics
needs: complex numbers, derivatives, the circle, linear maps
colour: #0e4f8a
form: chapters

# A ladder slides
@ What does a mark on a sliding ladder draw?

A ladder stands against a wall. Its foot slips, the top comes down the wall, and in the end the ladder lies on the floor. The foot has moved on a straight line, and so has the top. Now somebody has put a dot of wet paint on a rung. What does the dot draw in the air?

Most people see the ladder in their mind and say: a curve that hangs down, like the space under the ladder. Hold on to your picture for a moment, and then try it.

:::piece ladder
:::

:::try mark
The ladder is $5$ long. The dot is $2$ from the foot and so $3$ from the top. Which curve does it draw? And what does the middle of the ladder draw?
+++ A hint
Let $\varphi$ be the angle between the ladder and the floor. Where are the foot and the top?
+++ Another hint
The dot divides the ladder in the ratio $2$ to $3$. Look for small right triangles that are similar to the large one.
+++ Ours
Put the corner of wall and floor at $0$. The foot is at $(5\cos\varphi, 0)$ and the top at $(0, 5\sin\varphi)$. The dot has $\frac35$ of the way of the foot and $\frac25$ of the height of the top, so it is at
$$(3\cos\varphi,\ 2\sin\varphi) .$$
So $\frac{x^2}9 + \frac{y^2}4 = \cos^2\varphi + \sin^2\varphi = 1$. This is an ellipse, and we see a quarter of it. It bulges *outwards*, away from the corner. The middle is at $\frac52(\cos\varphi, \sin\varphi)$. It runs on a circle around the corner.
:::

The space under the sliding ladder does have an edge that hangs down towards the corner. Fix a place $x$ on the floor with $0 < x < 5$. As long as the ladder stands over it, its height there is $5\sin\varphi - x\tan\varphi$. The derivative by $\varphi$ has the sign of $5\cos^3\varphi - x$, so the height is greatest when $x = 5\cos^3\varphi$, and then it is $5\sin^3\varphi$. The curve $(5\cos^3\varphi, 5\sin^3\varphi)$ is a quarter of an *astroid*. But no dot draws this edge. Each dot between the two ends draws a quarter of an ellipse, which bulges the other way. (The foot and the top themselves only run along the floor and the wall.) And look at the numbers. The dot is $3$ from one end and $2$ from the other, and $3$ and $2$ are the *half axes* of the ellipse, half its length and half its width. (They are also called semi-axes.)

:::try longer
Let the ladder also slide through the floor and the wall, so that $\varphi$ can take every value. Now fix a dot on a stick that lengthens the ladder beyond the top: $6$ from the foot and $1$ from the top. What does it draw? State a rule for all dots on the line of the ladder.
+++ A hint
The formula of the last task still holds, if a part of the way may be negative.
+++ Ours
The dot is $\frac65$ of the way from the foot to the top. So it has the height $\frac65\cdot5\sin\varphi = 6\sin\varphi$, and its horizontal coordinate is $-\frac15\cdot5\cos\varphi = -\cos\varphi$. So it is always on the other side of the wall than the foot, unless the foot is at the wall. The curve is $x^2 + \frac{y^2}{36} = 1$.

*Rule.* A dot with the distances $p$ from the top and $q$ from the foot, both not $0$, draws the whole ellipse $\frac{x^2}{p^2} + \frac{y^2}{q^2} = 1$. The top and the foot themselves draw segments.
:::

Joiners use this to draw ellipses: two pins on a rod run in two grooves that cross at a right angle, and a pencil sits on the rod. The length of the rod beyond the pins may be chosen freely.

## A tired circle

The curve $(3\cos\varphi, 2\sin\varphi)$ is easy to understand without a ladder. Take the circle $(3\cos\varphi, 3\sin\varphi)$ and multiply all heights by $\frac23$. *An ellipse is a circle that has been pressed flat, evenly.* This also happens to the shadow of a coin when the sun is overhead and the coin is held at a slant.

The pressing is an *affine map*. It does not keep lengths. But straight lines stay straight, parallel lines stay parallel, and the middle of a segment stays its middle. And every area is multiplied by the same number.

:::try biggest
How large is the area of an ellipse with the half axes $a$ and $b$? And how large is the largest triangle that one can draw inside it? How many such triangles are there?
+++ A hint
Solve both questions in a circle and press.
+++ Another hint
In a circle, hold two corners of the triangle fast and move the third. When is the area largest?
+++ Ours
The circle with the radius $a$ has the area $\pi a^2$. Pressing multiplies this by $\frac ba$. So the ellipse has the area $\pi ab$.

The boundary belongs to the region, so corners may lie on it. In the circle a largest triangle exists, because the area depends continuously on the three corners, and these vary in a closed and bounded region. (Without the boundary there would be none.) Its corners lie on the circle, for a corner inside could be moved away from the opposite side. If two corners $A$, $B$ are held fast, the area is largest when the third is as far as possible from the line $AB$, and there it has equal distances from $A$ and $B$. This holds for each corner. So a largest triangle has three equal sides, and its area is $\frac{3\sqrt3}4a^2$. In the ellipse the largest area is $\frac{3\sqrt3}4ab$.

In the circle one may turn the largest triangle as one likes. So in the ellipse there are infinitely many largest triangles, *one with a corner at each point of the curve*. All have the same area. But if $a \ne b$, they do not all have the same shape. Let $a > b$, and let the heights be pressed. In the circle take one largest triangle with a level side and another one without. All their sides have the length $\sqrt3a$. Pressing leaves the level side as long as it is and makes each other side shorter. So the longest side of the first triangle is longer than every side of the second. As their areas are equal, they cannot be similar.
:::

:::try centre
An ellipse is printed on a page, without its centre. Find the centre with a ruler and a compass.
+++ A hint
Draw two parallel chords. Where are their middles, in a circle?
+++ Ours
In a circle the middles of parallel chords lie on a line through the centre, the one perpendicular to the chords. Pressing keeps middles and parallels and the centre. So in the ellipse the middles of parallel chords also lie on a line through the centre, though it need not be perpendicular to them. Draw two parallel chords, halve them, and join the middles. Do the same in another direction. In the circle two directions of chords give two different lines, and so they do after pressing. The two lines cross in the centre.
:::

:::answer 0
A ladder, a rod in two grooves, the shadow of a coin. **Why do so many different things draw the same curve?** Write down what you think now.
:::

:::found
A dot between the ends of a sliding ladder draws a quarter of an ellipse, and the whole ellipse if the ladder can take every angle. Its distances from the two ends are the half axes. The ends themselves run on segments. An ellipse is a circle pressed flat. So questions about middles, parallels and areas can be answered in the circle.
:::

# Two turns
@ What if the pen is not on the ladder?

Nail a board to the ladder, and put the pen anywhere on the board, far away from the line of the ladder. The board is dragged along and turns as it goes. Is the curve still an ellipse?

:::piece board
:::

For this the angle alone is clumsy. Let us write points of the plane as complex numbers. A point $z$ with $|z| = 1$ is $\cos\varphi + i\sin\varphi$, for short $e^{i\varphi}$, and to multiply by it is to turn by the angle $\varphi$.

:::try turns
The ladder has the length $2\alpha$. Its middle is at $\alpha e^{i\varphi}$. The board is stuck to the ladder. When $\varphi$ grows, in which direction does the board turn? Show that every point of the board has the place
$$\alpha e^{i\varphi} + we^{-i\varphi}$$
with a complex number $w$ that belongs to the point.
+++ A hint
Follow the arrow from the middle of the ladder to its foot.
+++ Ours
The arrow from the middle to the foot is $(2\alpha\cos\varphi, 0) - (\alpha\cos\varphi, \alpha\sin\varphi) = \alpha(\cos\varphi, -\sin\varphi) = \alpha e^{-i\varphi}$. So the ladder turns by $-\varphi$. While the middle goes round one way, *the ladder turns the other way, at the same rate*. The whole board turns with it. If a point is $w$ away from the middle at $\varphi = 0$, then it is $we^{-i\varphi}$ away later.
:::

So the pen does two turns at once: it goes around a circle with the radius $\alpha$, and at the same time around a second circle with the radius $|w|$, just as fast and in the opposite direction.

:::try beside
What curve does the pen draw, if $w = \beta e^{i\delta}$ with $\beta > 0$ and $\beta \ne \alpha$? Begin with $\delta = 0$.
+++ A hint
For $\delta = 0$ calculate the two coordinates of $\alpha e^{i\varphi} + \beta e^{-i\varphi}$.
+++ Another hint
In general, try to take a common turn out of both terms, so that what is left looks like the first case. By which angle?
+++ Ours
For $\delta = 0$ the point is $\bigl((\alpha + \beta)\cos\varphi,\ (\alpha - \beta)\sin\varphi\bigr)$. This is an ellipse with the half axes $\alpha + \beta$ and $|\alpha - \beta|$. In general
$$\alpha e^{i\varphi} + \beta e^{i\delta}e^{-i\varphi} = e^{i\delta/2}\bigl(\alpha e^{i(\varphi - \delta/2)} + \beta e^{-i(\varphi - \delta/2)}\bigr) .$$
In the bracket stands the first case with another angle, which also takes all values. The factor in front turns the whole curve by $\frac\delta2$. So the pen draws an ellipse with the same half axes, only in a slanting position.
:::

So the board draws nothing but ellipses, except from the points with $\beta = \alpha$ and from the middle itself, which has $w = 0$ and draws a circle.

:::try straight
Which points of the board move on straight lines? You know two of them, the foot and the top.
+++ A hint
Put $\beta = \alpha$ into the last answer.
+++ Ours
For $\beta = \alpha$ the bracket is $2\alpha\cos(\varphi - \frac\delta2)$, a real number. So the point runs to and fro on a segment through the corner, $4\alpha$ long, in the direction $\frac\delta2$. These points are all those at the distance $\alpha$ from the middle, the circle that has the ladder as a diameter. *Not two points of the board run on straight lines but a whole circle of them*, each on a line of its own, and all the lines go through the corner.
:::

## Two nails in the picture

Gardeners draw an ellipse in another way: two nails, a loose string between them, and a stick that keeps the string tight. For every point of the curve the distances to the two nails have the same sum. The nails are at the *foci* of the ellipse. Does the sum of two turns know anything about the nails?

It does, and the calculation has one line. Take $\alpha > \beta > 0$ and put $v = e^{i\varphi/2}$. So $v$ turns half as fast, and $e^{i\varphi} = v^2$, $e^{-i\varphi} = v^{-2}$.

:::try nails
Let $p = \alpha v^2 + \beta v^{-2}$ with $|v| = 1$, and $f = 2\sqrt{\alpha\beta}$. Write $p - f$ and $p + f$ as squares of simple expressions in $v$, and show that
$$|p - f| + |p + f| = 2(\alpha + \beta) .$$
+++ A hint
What is $\bigl(\sqrt\alpha\,v - \sqrt\beta\,v^{-1}\bigr)^2$?
+++ Another hint
The absolute value of a square is the square of the absolute value. And for the two diagonals of a parallelogram one has $|x - y|^2 + |x + y|^2 = 2|x|^2 + 2|y|^2$.
+++ Ours
With $x = \sqrt\alpha\,v$ and $y = \sqrt\beta\,v^{-1}$ we have $xy = \sqrt{\alpha\beta}$, so
$$(x - y)^2 = p - f, \qquad (x + y)^2 = p + f .$$
Therefore
$$\begin{aligned}&|p - f| + |p + f|\\ &= |x - y|^2 + |x + y|^2\\ &= 2|x|^2 + 2|y|^2 = 2\alpha + 2\beta .\end{aligned}$$
The last step uses that $|v| = 1$. So the nails are at $\pm2\sqrt{\alpha\beta}$, and the string is as long as the long axis.
:::

With the half axes $a = \alpha + \beta$ and $b = \alpha - \beta$ the distance of the nails from the centre is $c = 2\sqrt{\alpha\beta}$, and $c^2 = (\alpha + \beta)^2 - (\alpha - \beta)^2 = a^2 - b^2$.

:::try everypoint
Conversely, let $z$ be any point with $|z - f| + |z + f| = 2a$, where $a > f \ge 0$. Why does it lie on the ellipse with the half axes $a$ and $b = \sqrt{a^2 - f^2}$?
+++ A hint
Walk along a ray that begins at the centre. How often does it meet the ellipse? How often can the sum of the two distances be $2a$?
+++ Another hint
On the ray the sum $S(t)$ is a convex function of the way $t$. What is $S(0)$?
+++ Ours
With $\alpha = \frac{a + b}2$ and $\beta = \frac{a - b}2$ this is the ellipse of the last task, for $2\sqrt{\alpha\beta} = \sqrt{a^2 - b^2} = f$. (For $f = 0$ it is the circle with the radius $a$, and there is nothing to show.) Each ray from the centre meets the ellipse, because the ellipse goes round the centre, and at such a point the sum is $2a$. On the ray the sum $S(t)$ is convex, since each distance is. It begins with $S(0) = 2f < 2a$. A convex function that starts below $2a$ can take the value $2a$ only once: if it took it at $t_1 < t_2$, then at $t_1$, which lies between $0$ and $t_2$, it would have to be below $2a$. So on each ray the point with the sum $2a$ is the point of the ellipse.
:::

We need one more fact, and it sums up everything so far.

:::try every
Let $L$ be a linear map of the plane, that is, $L(z) = z_1A + z_2B$ for $z = z_1 + iz_2$ with real $z_1$, $z_2$, and with two complex numbers $A$ and $B$. Show that $L(z) = mz + n\bar z$ with complex $m$ and $n$. What can the image of the circle $|z| = 1$ be?
+++ A hint
$z_1 = \frac{z + \bar z}2$ and $z_2 = \frac{z - \bar z}{2i}$.
+++ Ours
$L(z) = \frac{z + \bar z}2A + \frac{z - \bar z}{2i}B$, so $m = \frac{A - iB}2$ and $n = \frac{A + iB}2$. For $z = e^{i\varphi}$ we get $me^{i\varphi} + ne^{-i\varphi}$, again two opposite turns. If $m = |m|e^{i\eta}$ is not $0$, this is $|m|e^{i(\varphi + \eta)} + ne^{i\eta}e^{-i(\varphi + \eta)}$, the point of a board. So the image is an ellipse around $0$, where a circle counts as an ellipse. Only if $|m| = |n|$ it is a segment, or the point $0$. (If $m = 0$ and $n \ne 0$ it is a circle.)
:::

:::law Three names of one curve
For a curve in the plane around the point $0$ the following say the same: it is the image of the circle $|z| = 1$ under an invertible linear map. It is drawn by $me^{i\varphi} + ne^{-i\varphi}$ with $|m| \ne |n|$. It consists of all points for which the distances from two points $f$ and $-f$ have a fixed sum that is larger than $2|f|$.
:::

If the two points are the same, $f = 0$, the curve is a circle.

:::answer 1
Ladder, shadow, string. **Why do so many different things draw the same curve?** What do you say after the two turns?
:::

:::found
Every point of a board on a sliding ladder makes two opposite turns, and these give an ellipse, a circle or a segment. The two foci come from writing the point as a square. A linear map that is not zero carries the circle $|z| = 1$ to such a curve. (The zero map leaves only the point $0$.)
:::

# On a spring
@ What makes a thing run round like this?

Up to now a hand has moved the ladder. But there are things that draw ellipses all alone. Tie a small ball to a rubber band that pulls it towards one point of a smooth table, and push it to the side. Or hang it on a long thread: if it swings only a little, it does nearly the same.

Let the pull be as simple as possible: *twice as far away, twice as strong*. What a pull does is to change the velocity. Let $z(t)$ be the place of the ball at the time $t$, a complex number, and $z'$ its velocity. The law says
$$z'' = -z .$$

:::piece spring
:::

:::try solve
The ball starts at $A$ with the velocity $B$. Show that $z = A\cos t + B\sin t$ obeys the law and has this start. Which curves can the ball draw?
+++ A hint
Compare with the linear maps of the plane.
+++ Ours
$z'' = -A\cos t - B\sin t = -z$, and $z(0) = A$, $z'(0) = B$. The point $\cos t + i\sin t$ runs round the circle, and $z(t)$ is its image under the linear map with $1 \mapsto A$ and $i \mapsto B$. So the curve is an ellipse with its *centre* at the centre of the pull, or a segment through it, if $A$ and $B$ lie on one line through $0$. A ball that rests at $0$ stays there. Every other ball is back with the same place and velocity after the time $2\pi$ and not earlier, however wide it swings.
:::

Is this the only thing that the ball can do? A law that says how the velocity changes should leave no choice, once place and velocity are given. But this needs a proof.

:::try only
Let $z$ and $y$ both obey the law, with the same place and the same velocity at the time $0$. Show that they are always at the same place.
+++ A hint
What law does the difference $d = z - y$ obey, and how does it start?
+++ Another hint
Take the derivative of $|d|^2 + |d'|^2$.
+++ Ours
The difference obeys $d'' = -d$ and starts with $d = 0$, $d' = 0$. Write $\langle x, y\rangle$ for the scalar product of two arrows. Then
$$\begin{aligned}\bigl(|d|^2 + |d'|^2\bigr)' &= 2\langle d, d'\rangle + 2\langle d', d''\rangle\\ &= 2\langle d, d'\rangle - 2\langle d', d\rangle = 0 .\end{aligned}$$
So $|d|^2 + |d'|^2$ keeps its first value, and this is $0$. So $d = 0$ at every time.
:::

The quantity $|z|^2 + |z'|^2$ in this proof is constant for every ball. Physicists call half of it the *energy*, and the second constant, which now follows, the *angular momentum*. For two arrows $x$ and $y$ let $D(x, y) = x_1y_2 - x_2y_1$. This is the area of the parallelogram that they span, with a sign: positive if the shorter turn from $x$ to $y$ is counterclockwise, negative if it is clockwise, and $0$ if both lie on one line through $0$.

:::try sweep
Show that $D(z, z')$ is constant. What does this say about the area over which the thread from $0$ to the ball sweeps? For which other pulls is it true?
+++ A hint
$D$ is linear in both places, and $D(x, x) = 0$.
+++ Ours
$D(z, z')' = D(z', z') + D(z, z'') = 0 + D(z, -z) = 0$. In a short time $h$ the thread sweeps over a thin triangle with the sides $z$ and nearly $hz'$, so with an area of nearly $\frac h2|D(z, z')|$. So the area grows evenly, at the rate $\frac12|D(z, z')|$. The sign of $D(z, z')$ says in which direction the ball goes round. If $D(z, z') = 0$, the ball stays on a line through $0$, and the thread sweeps over nothing. We have only used that $z''$ is a multiple of $z$. *Equal areas in equal times: this holds for every pull that points to a fixed centre, however strong it is.*
:::

Now both constants together say something about the ellipse, and time drops out of it. Two half diameters $z$ and $z'$ of an ellipse, where the second is parallel to the tangent at the end of the first, are called *conjugate*.

:::try conjugate
Let the ball run round an ellipse by the law of the spring, $z = A\cos t + B\sin t$, where $A$ and $B$ do not lie on one line through $0$. Show that $z'(t) = z(t + \frac\pi2)$, so that $z'(t)$ is a point of the ellipse, too. Then prove: for any two conjugate half diameters $u$ and $w$ of an ellipse with the half axes $a$ and $b$ one has
$$|u|^2 + |w|^2 = a^2 + b^2 ,$$
and the parallelogram of $u$ and $w$ has the area $ab$.
+++ A hint
Put $t + \frac\pi2$ into the formula.
+++ Another hint
Both sides of the claim are values of constants. Look at the moment when the ball is at the end of the long axis.
+++ Ours
$z(t + \frac\pi2) = -A\sin t + B\cos t = z'(t)$. So the velocity, drawn from the centre, ends on the ellipse. It is parallel to the tangent at $z(t)$. So $z(t)$ and $z'(t)$ are conjugate half diameters. Each pair $u$, $w$ arises in this way, up to a sign: when the ball that runs round this ellipse is at $u$, its velocity is a half diameter parallel to the tangent, and there are only two of these, $w$ and $-w$.

At the end of the long axis the place has the length $a$, and the velocity is perpendicular to it and has the length $b$. There $|z|^2 + |z'|^2 = a^2 + b^2$ and $|D(z, z')| = ab$. Both are constant, so they have these values everywhere.
:::

The two statements are ascribed to Apollonius of Perga, who lived more than two thousand years ago. For the ball on the spring they are the conservation of energy and the law of areas.

:::found
A pull towards a centre that grows like the distance makes each thing run round an ellipse with this centre or swing on a segment, all in the same time, unless it rests in the centre. For every pull towards a centre the thread sweeps over equal areas in equal times.
:::

# Square every point
@ Why does a planet do almost the same?

A planet also runs on an ellipse. Johannes Kepler found it from observations of Mars, and two things are strange if one comes from the spring. The Sun is not in the centre of the ellipse but at one of the nails, a *focus*, and the other nail is empty. (Only if the orbit is a circle do both nails and the centre fall together.) And the pull of the Sun does not grow with the distance. It becomes weaker: twice as far, a quarter as strong.
$$w'' = -\mu\,\frac w{|w|^3}$$
Here $w$ is the place of the planet, the Sun is at $0$, and $\mu > 0$ is a number that belongs to the Sun. The arrow $\frac w{|w|}$ has the length $1$, so the pull has the strength $\frac\mu{|w|^2}$.

Two laws that could hardly be more different, and the same curve. Is this an accident?

We have seen a hint. When we looked for the nails, the points of the ellipse became *squares*.

:::try squared
The ball on the spring draws the ellipse $z = 2e^{it} + e^{-it}$ with the half axes $3$ and $1$. Square every point of it. Which curve do the points $w = z^2$ draw, and where is $0$ in it? Then do it with $\alpha$ and $\beta$ in place of $2$ and $1$, where $\alpha > \beta > 0$.
+++ A hint
Multiply out. You get two opposite turns and a number that stands still.
+++ Another hint
The nails of $\alpha^2e^{2it} + \beta^2e^{-2it}$ are at $\pm2\sqrt{\alpha^2\beta^2}$.
+++ Ours
$z^2 = 4e^{2it} + e^{-2it} + 4$. Two opposite turns with the radii $4$ and $1$ give an ellipse with the half axes $5$ and $3$ and the nails $\pm4$. The number $4$ shifts everything to the right. So the centre is at $4$, and the nails are at $0$ and $8$. *The point $0$, which was the centre, has become a focus.*

In general $z^2 = \alpha^2e^{2it} + \beta^2e^{-2it} + 2\alpha\beta$. The nails of the first two terms are at $\pm2\alpha\beta$, and the shift is just $2\alpha\beta$. So the nails are at $0$ and $4\alpha\beta$, always. The half axes are $\alpha^2 + \beta^2$ and $\alpha^2 - \beta^2$.
:::

Every other ellipse around $0$ comes from one of these by a turn. Then its square is turned by twice the angle and keeps its focus at $0$. And the square of a circle around $0$ is a circle around $0$.

:::piece square
:::

The square of the ellipse of a spring is the ellipse of a planet. While the ball goes round once, the angle of $z$ changes by $2\pi$, up or down, and that of $z^2$ by $4\pi$. So the planet goes round twice.

But a motion is more than a curve. Does the squared point also *run* like a planet? With the same clock it does so only on a circle around $0$, where $|z|^2$ is constant. Our ellipse is none. At $w = 9$, far from the Sun, it moves as fast as at $w = -1$, close to it: the derivative of $z^2$ is $2zz'$, and $|z||z'|$ is $3\cdot1$ at both places. A real planet hurries when it is near.

:::try clock
Perhaps only the clock is wrong. Let $s$ be the time of the planet. A planet must sweep over equal areas in equal times, and so must the ball. Which clock $s$ makes both true?
+++ A hint
If a point has the distance $r$ and the angle $\theta$, the thread sweeps over the area at the rate $\frac12r^2\theta'$, with the sign minus for a turn with the clock.
+++ Another hint
Compare the distance and the angle of $w = z^2$ with those of $z$.
+++ Ours
Let $z$ have the distance $\rho$ and the angle $\chi$. For the ball $\rho^2\frac{d\chi}{dt}$ is constant. The point $w$ has the distance $\rho^2$ and the angle $2\chi$. For the planet
$$\bigl(\rho^2\bigr)^2\cdot2\,\frac{d\chi}{ds} = 2\rho^2\,\frac{dt}{ds}\cdot\rho^2\frac{d\chi}{dt}$$
must be constant. As the last factor is constant, and is not $0$ if the ball does not run on a line through $0$, $\rho^2\frac{dt}{ds}$ must be constant. We take $\frac{ds}{dt} = \rho^2 = |z|^2$. So the clock of the planet runs fast compared with that of the ball when both are far out. *There was nothing to choose, except the unit of time.*
:::

Now comes the question on which everything depends. We know the curve and we know the clock. What pull does the point $w$ feel?

:::try pull
Let $z'' = -z$ in the time $t$, with $z \ne 0$, let $w = z^2$ and $\frac{ds}{dt} = |z|^2$. Show first that $\frac{dw}{ds} = \frac{2z'}{\bar z}$. Then calculate $\frac{d^2w}{ds^2}$.
+++ A hint
A derivative by $s$ is the derivative by $t$, divided by $|z|^2 = z\bar z$.
+++ Another hint
In the second derivative the difference $z''\bar z - z'\overline{z'}$ appears. Both terms are real. Why is the difference a constant that you have met, with a minus sign?
+++ Ours
First $\frac{dw}{ds} = \frac{2zz'}{z\bar z} = \frac{2z'}{\bar z}$. Then
$$\begin{aligned}\frac{d^2w}{ds^2} &= \frac1{|z|^2}\cdot\frac{2\bigl(z''\bar z - z'\overline{z'}\bigr)}{\bar z^2}\\ &= -\frac{2\bigl(|z|^2 + |z'|^2\bigr)}{|z|^2\,\bar z^2} ,\end{aligned}$$
because $z''\bar z = -|z|^2$. In the bracket stands the constant of the spring. And $\frac1{\bar z^2} = \frac{z^2}{|z|^4} = \frac w{|w|^2}$. So with $\mu = 2\bigl(|z|^2 + |z'|^2\bigr)$
$$\frac{d^2w}{ds^2} = -\mu\,\frac w{|w|^3} .$$
:::

This is the law of the Sun, letter by letter. Nobody has put it in. *Square a spring, correct the clock, and there is gravity.* The energy of the spring has become the strength $\mu$ of the Sun, up to the factor $4$.

## All planets

We have shown that some motions around a Sun are squared springs. Are all of them? Let us go backwards. A planet is at $w(s)$ and obeys the law with a given $\mu$. From here on a stroke means a derivative by the time $s$ of the planet, and a dot one by the time $t$ of the ball. The speed of the planet is $|w'|$ and its distance is $r = |w|$.

:::try energy
Show that $E = \frac12|w'|^2 - \frac\mu r$ does not change along the way.
+++ A hint
$rr' = \langle w, w'\rangle$, from the derivative of $r^2 = \langle w, w\rangle$.
+++ Ours
$E' = \langle w', w''\rangle + \frac{\mu r'}{r^2} = -\frac\mu{r^3}\langle w', w\rangle + \frac{\mu r'}{r^2} = -\frac{\mu rr'}{r^3} + \frac{\mu r'}{r^2} = 0$.
:::

:::try back
Let $z$ be a square root of $w$ that moves continuously with it, and let $\frac{dt}{ds} = \frac1{|w|}$. As long as the planet does not fall into the Sun, this makes sense. Show that
$$\ddot z = \tfrac E2\,z .$$
+++ A hint
From $w' = \frac{2\dot z}{\bar z}$ follows $\dot z = \frac12w'\bar z$. Take the derivative of this by $t$, that is, $|z|^2$ times the derivative by $s$.
+++ Another hint
You also need the derivative of $\bar z$ by $s$. Express it by $\overline{w'}$ and $z$.
+++ Ours
$$\begin{aligned}\ddot z &= |z|^2\cdot\tfrac12\bigl(w''\bar z + w'\,\bar z'\bigr)\\ &= \tfrac12|z|^2w''\bar z + \tfrac14|w'|^2z .\end{aligned}$$
For the derivative of $\bar z$ by $s$ is $\frac{\overline{\dot z}}{|z|^2} = \frac{\overline{w'}z}{2|z|^2}$. In the first term put $w'' = -\mu\frac{z^2}{|z|^6}$. As $z^2\bar z = |z|^2z$, it becomes $-\frac\mu{2|z|^2}z = -\frac\mu{2r}z$. Together
$$\ddot z = \tfrac12\Bigl(\tfrac12|w'|^2 - \frac\mu r\Bigr)z = \tfrac E2\,z .$$
:::

So behind each planet there is a point $z$ with the simplest of all laws, and the energy $E$ decides which one. Let the planet not run on a line through $0$. Then $z$ does not either.

- $E < 0$: a spring. It can be stronger or weaker than ours, and for $E = -2$ it is just ours. With $k = -\frac E2$ and the time $\sqrt k\,t$ it is ours. The point $z$ runs on an ellipse around $0$.
- $E = 0$: no pull at all. The point $z$ runs evenly on a straight line.
- $E > 0$: a spring that pushes, $\ddot z = \kappa^2z$ with $\kappa = \sqrt{E/2}$. Then $x = \dot z + \kappa z$ and $y = \dot z - \kappa z$ obey $\dot x = \kappa x$ and $\dot y = -\kappa y$. So $xe^{-\kappa t}$ and $ye^{\kappa t}$ are constant, and $z = \frac{x - y}{2\kappa}$ has the form $Ae^{\kappa t} + Be^{-\kappa t}$.

The planet is the square of this.

:::try line
What is the square of a straight line? Take the line $z = 1 + iy$, where $y$ runs through all real numbers. Show that all points of the squared curve have the same distance from $0$ as from a certain line.
+++ A hint
$w = z^2$ has the distance $|z|^2$ from $0$.
+++ Ours
$w = (1 + iy)^2 = 1 - y^2 + 2iy$. Its distance from $0$ is $|z|^2 = 1 + y^2$. Its distance from the vertical line through $2$ is $2 - (1 - y^2) = 1 + y^2$ as well. So the curve is a *parabola* with the focus $0$. Every other line that does not go through $0$ arises from this one by a turn and a change of size. Then the square is turned and changed in size, too, and stays a parabola with the focus $0$. A line through $0$ gives a ray, there and back.
:::

:::try push
Let $z = X + Y$ with $X = Ae^{\kappa t}$ and $Y = Be^{-\kappa t}$, where $\kappa > 0$ and $A$, $B$ do not lie on one line through $0$. Show that for $w = z^2$ the difference $|w - 4AB| - |w|$ does not depend on $t$. Which curve is this?
+++ A hint
$XY = AB$ at every time. Compare $w - 4XY$ with $(X - Y)^2$.
+++ Ours
$w - 4AB = (X + Y)^2 - 4XY = (X - Y)^2$. So
$$\begin{aligned}|w - 4AB| - |w| &= |X - Y|^2 - |X + Y|^2\\ &= -4\langle X, Y\rangle .\end{aligned}$$
The lengths of $X$ and $Y$ change by opposite factors and their directions do not change. So $\langle X, Y\rangle = \langle A, B\rangle$ is constant. If $A$ and $B$ are not perpendicular, all points $w$ lie on one branch of a *hyperbola* with the foci $0$ and $4AB$. If they are perpendicular, the difference is $0$, and all points lie on the straight line in the middle between $0$ and $4AB$.

*It is the whole branch, or the whole line.* Put $R = |AB|$, let $\delta$ be the angle of $A$ minus the angle of $B$, and let $u = 2\kappa t + \ln\frac{|A|}{|B|}$. Turn the picture so that $4AB$ lies on the positive real axis. As $|X| = \sqrt R\,e^{u/2}$ and $|Y| = \sqrt R\,e^{-u/2}$, the point $w = X^2 + Y^2 + 2XY$ goes to
$$2R\,\bigl(1 + \cos\delta\cosh u + i\sin\delta\sinh u\bigr) .$$
Here $\sin\delta \ne 0$, and $u$ takes all real values. So the second coordinate takes every value. On the branch, and on the line, there is only one point for each second coordinate. So no point is missing.

For a planet this cannot happen, for there the difference is positive. We have $\dot z = \kappa(X - Y)$ and $w' = \frac{2\dot z}{\bar z}$, so $\frac12|w'|^2 = 2\kappa^2\frac{|X - Y|^2}{|X + Y|^2}$. With $r = |X + Y|^2$ and $E = 2\kappa^2$ this gives
$$\begin{aligned}\frac\mu r &= \tfrac12|w'|^2 - 2\kappa^2\\ &= \frac{2\kappa^2}r\bigl(|X - Y|^2 - |X + Y|^2\bigr) .\end{aligned}$$
So the difference is $\frac\mu{2\kappa^2} = \frac\mu E$. The planet is always nearer to the Sun than to the other focus. It runs on the branch that bends around the Sun.
:::

:::try border
A push can also have squares that are not planets. In the piece, take *A push* and make the first velocity smaller and smaller. What happens on the right, and exactly when?
+++ A hint
Repeat the calculation of the pull with $\ddot z = z$ in place of the law of the spring. Remember that a dot is a derivative by the old time $t$. Which number takes the place of the constant of the spring?
+++ Ours
Let the point not run on a line through $0$. Now $\ddot z\bar z = |z|^2$, and the calculation gives $\frac{d^2w}{ds^2} = -\mu\frac w{|w|^3}$ with
$$\mu = 2\bigl(|\dot z|^2 - |z|^2\bigr) .$$
This is constant, because the derivative of the bracket by $t$ is $2\langle\dot z, z\rangle - 2\langle z, \dot z\rangle = 0$. So the start decides. If the first speed $|\dot z|$ is greater than the first distance $|z|$ from $0$, the Sun pulls. If both are equal, the Sun has no strength, and $w$ runs evenly on a straight line. If the speed is smaller, the Sun *pushes*, and the point bends the other way, on the other branch.
:::

:::law Planets and comets
Let $w$ move by the law $w'' = -\mu\frac w{|w|^3}$ with $\mu > 0$, and not on a line through $0$. Then it runs on an ellipse, a parabola or a branch of a hyperbola with a focus at $0$, for $E < 0$, $E = 0$ and $E > 0$.
:::

The library has another proof [with vectors](A:ana.ode.kepler) for the ellipse, and one [with the velocities](A:geo.mechanics.velocity-circle) for all three. In this one the three curves have three plain ancestors: a pull, a push, and nothing at all.

:::try third
Let $E < 0$ and let $a$ be half the length of the long axis of the planet's ellipse. Show that $E = -\frac\mu{2a}$ and that the planet needs the time
$$T = 2\pi\sqrt{\frac{a^3}\mu}$$
for one round.
+++ A hint
Let $\ddot z = -kz$ with $k = -\frac E2$. The ball $z = \alpha e^{i\sqrt kt} + \beta e^{-i\sqrt kt}$ has the same constants as before, with a factor $k$: find $\mu$ from $k|z|^2 + |\dot z|^2$.
+++ Another hint
The planet is home when $z$ has become $-z$, after the time $t = \frac\pi{\sqrt k}$. How much is this on the clock $s$?
+++ Ours
Begin to count the time $t$ when $z$ is at an end of the long axis. Turn the picture so that this end lies on the positive real axis, and mirror it in this axis, if necessary, so that $z$ runs counterclockwise. Then $\alpha > \beta \ge 0$. Then $|z|^2 = \alpha^2 + \beta^2 + 2\alpha\beta\cos(2\sqrt kt)$, and $|\dot z|^2 = k\bigl(\alpha^2 + \beta^2 - 2\alpha\beta\cos(2\sqrt kt)\bigr)$. Half the long axis of the planet's ellipse is $a = \alpha^2 + \beta^2$. So $k|z|^2 + |\dot z|^2 = 2ka$. And from $w' = \frac{2\dot z}{\bar z}$ and $E = -2k$ we get
$$\begin{aligned}\frac\mu{|z|^2} &= \frac{2|\dot z|^2}{|z|^2} + 2k ,\\ \mu &= 2\bigl(|\dot z|^2 + k|z|^2\bigr) = 4ka .\end{aligned}$$
So $k = \frac\mu{4a}$ and $E = -\frac\mu{2a}$. The clock of the planet shows
$$\begin{aligned}T &= \int_0^{\pi/\sqrt k}|z|^2\,dt = \frac{\pi a}{\sqrt k}\\ &= \pi a\sqrt{\frac{4a}\mu} = 2\pi\sqrt{\frac{a^3}\mu} ,\end{aligned}$$
because the cosine runs through a whole period and adds nothing.
:::

This is Kepler's third law. The width of the ellipse does not appear in it. A planet on a circle and a comet on a long thin ellipse with the same $a$ need the same time and have the same energy.

:::answer 2
A spring that pulls more and more strongly and a Sun that pulls more and more weakly. **Why do so many different things draw the same curve?** What does the square say about it?
:::

:::found
Squaring the plane carries the ellipse around its centre to the ellipse around its focus. With the clock that the law of areas demands, the spring becomes gravity. Each planet with $E < 0$ comes from a spring, each with $E = 0$ from a free line, and each with $E > 0$ from a push. Around a given Sun the energy of a planet alone decides the length of the long axis of its ellipse and its time. (The way along the whole ellipse can be longer or shorter, for it also depends on the width.) What is then left for the direction in which it starts?
:::

# As far as it goes
@ What does the speed alone decide?

A fountain throws drops in all directions, all with the same speed. Every drop draws a part of a parabola, if it is not thrown straight up or straight down. But look at the fountain from the side: all together they fill a region with a sharp edge, a smooth dome that no drop ever crosses. Which curve is the dome?

:::piece throw
:::

Begin on Earth, where the pull is everywhere the same and points down. If a drop leaves $0$ with the velocity $(p, q)$, it is at $\bigl(pt,\ qt - \frac g2t^2\bigr)$ after the time $t$. A parabola consists of the points that are as far from a point, the focus, as from a line, the *directrix*.

:::try roof
Drops leave $0$ with the same speed $v$ in all directions. Show that all their parabolas have *the same directrix* (leave out the drops that go straight up or straight down), a level line at the height $H = \frac{v^2}{2g}$. Where can their foci be?
+++ A hint
A parabola $y = h - \frac{x^2}{4f}$ has its focus $f$ below its top and the directrix $f$ above it.
+++ Another hint
The drop leaves $0$, and $0$ is a point of the parabola.
+++ Ours
Let $p \ne 0$. Follow the parabola also backwards, to times before the throw. Its top belongs to the time $\frac qg$, which is negative if the drop is thrown downwards, and has the height $\frac{q^2}{2g}$. Seen from the top, and with the time counted from there, the drop is at $x = pt$, $y = -\frac g2t^2 = -\frac{g}{2p^2}x^2$. So $4f = \frac{2p^2}g$ and $f = \frac{p^2}{2g}$. The directrix has the height $\frac{q^2}{2g} + \frac{p^2}{2g} = \frac{v^2}{2g} = H$.

The point $0$ is on the parabola and has the distance $H$ from the directrix. So it has the distance $H$ from the focus. *All foci lie on the circle around $0$ with the radius $H$.* More exactly, a throw at the angle $\psi$ has $p = v\cos\psi$ and $q = v\sin\psi$, and the coordinates of the focus are $\frac{pq}g = H\sin2\psi$ and $\frac{q^2 - p^2}{2g} = -H\cos2\psi$. So every point of the circle except its top is the focus of a throw. (For the drop that goes straight up, $H$ is the height that it reaches.)
:::

:::try dome
Which points $Q$ can be hit? Find the edge of the region.
+++ A hint
For a parabola through $Q = (x, y)$ with this directrix, how far is the focus from $Q$?
+++ Another hint
So the focus must lie on two circles. When do two circles meet?
+++ Ours
Let $Q = (x, y)$ with $x \ne 0$. One of our parabolas passes through $Q$ exactly if its focus lies on the circle around $0$ with the radius $H$ and on the circle around $Q$ with the radius $H - y$. Two opposite throws share each parabola, one for each half, and just one of them hits $Q$. If $y \le H$, these circles meet if the distance $|Q|$ of the centres is at most the sum of the radii and at least their difference $|y|$. The second is always true. So the condition is
$$|Q| \le H + (H - y) = 2H - y .$$
A point with $y > H$ is not hit, and does not satisfy this either, for $|Q| \ge y > 2H - y$. So the edge consists of the points that are as far from $0$ as from the level line at the height $2H$. *The dome is a parabola again, and the fountain stands in its focus.* If $x \ne 0$, a point inside is hit in two ways and a point on the edge in one. For $x = 0$ the straight throws reach everything up to the height $H$, and there the condition says the same.
:::

:::try aim
You want to throw a ball from $0$ to a point $Q = (x, y)$ with $x \ne 0$ with as little effort as possible. In which direction? How does the answer look on level ground, and how up a slope of $30^\circ$?
+++ A hint
With the least speed $Q$ lies on the edge. Where is then the focus?
+++ Another hint
The tangent of a parabola at a point makes equal angles with the way to the focus and with the vertical line.
+++ Ours
With the least speed the two circles just touch. So the focus lies on the segment from $0$ to $Q$. At $0$ the tangent divides the angle between the direction to the focus and the direction straight up into two equal parts, by [the law of the mirror](A:geo.conics.reflection-parabola). So *throw in the middle between "straight up" and "straight at it"*. On level ground this is $45^\circ$. Up a slope of $30^\circ$ it is $60^\circ$. The speed follows from $|Q| = 2H - y$, that is, $v^2 = g(|Q| + y)$. This assumes that no air is in the way.

For $x = 0$ there is no parabola to throw along. To a point straight above one throws straight up, with $v^2 = 2gy$. To a point straight below one only lets the ball fall.
:::

## The same around a Sun

Now throw stones from a point $P$ at the distance $r_0$ from a Sun, all with the same speed, in all directions except straight at the Sun and straight away from it. Let that speed be too small to escape. Then $E = \frac12v^2 - \frac\mu{r_0}$ is the same for all of them and negative. So all stones run on ellipses whose long axes have the same length $2a$ with $a = \frac\mu{2|E|}$, whatever the direction. Their rounds also take the same time, but the ways that they travel in a round can differ. (The size of the Sun is left out. It is a point here.)

:::try farther
Where can the other focus of such an ellipse be? Which points $Q$ can be reached? Try it with $r_0 = 2$ and $a = 2$, and then in general.
+++ A hint
$P$ is on the ellipse, so its distances from the two foci have the sum $2a$.
+++ Another hint
Again the other focus must lie on two circles, around $P$ and around $Q$.
+++ Ours
Let $S$ be the Sun and $F$ the other focus. Then $|PF| = 2a - r_0$. So $F$ lies on a circle around $P$. Which points of the circle occur? Put $S = 0$ and $P = (r_0, 0)$, and let the stone start at the angle $\psi$ with $0 < \psi < \pi$. (The opposite throw runs through the same ellipse backwards.) The tangent at $P$ makes equal angles with the ways to the two foci. So the way from $S$ to $P$, mirrored in the tangent, leads on to $F$, and
$$F = P + (2a - r_0)(\cos2\psi, \sin2\psi) .$$
This is every point of the circle except $(2a, 0)$. For that point the distance of the foci would be $2a$, and there is no ellipse.

Now let $Q$ not lie on the ray from $S$ through $P$. The stone passes $Q$ if also $|QF| = 2a - |QS|$. The two circles meet if
$$|PQ| \le (2a - r_0) + (2a - |QS|) ,$$
for the other condition, that $|PQ|$ is at least the difference $\bigl||QS| - r_0\bigr|$ of the radii, is always true. That $|QS| \le 2a$ follows: $|QS| \le |PQ| + r_0$, and together with the inequality this gives $2|QS| \le 4a$. And the left-out point $F = (2a, 0)$ is never needed. If it were on the circle around $Q$, we would have $|SQ| + |QF| = 2a = |SF|$. Then $Q$ would lie on the segment from $S$ to $F$, and so on the ray. So the points in reach outside the ray are those with
$$|QS| + |QP| \le 4a - r_0 .$$
*The outer edge is an ellipse, and its foci are the Sun and the place of the thrower.* For $r_0 = 2$ and $a = 2$ the sum is $6$, so this ellipse has the half axes $3$ and $\sqrt8$. On the ray from the Sun through $P$ an ellipse around $S$ has only one point, and that is $P$. So the other points of this ray are not reached. The region has a slit there, because we have left out the straight throws.
:::

The fountain is a limit of this. Move the Sun farther and farther away, $r_0 \to \infty$, and make it stronger at the same time, so that the pull $g = \frac\mu{r_0^2}$ at $P$ and the speed $v$ stay the same. Let $y$ be the height of $Q$ over $P$, measured away from the Sun. Then $|QS| - r_0$ tends to $y$. And from $a = \frac\mu{2|E|} = \frac{gr_0^2}{2gr_0 - v^2}$ one gets that $4a - 2r_0$ tends to $\frac{v^2}g = 2H$. So the outer edge $|QS| + |QP| = 4a - r_0$ tends to $y + |QP| = 2H$, and this is the dome.

And with a fixed Sun and a fixed $P$ the number $4a - r_0$ grows without a limit when $E$ comes near $0$ from below. What happens at $E = 0$? This needs $v^2 = \frac{2\mu}{r_0}$, just $\sqrt2$ times the speed of a circle through $P$. Then the stones run on parabolas with the focus $S$, and *every point $Q$ outside the ray from $S$ through $P$ is in reach*. For draw the circles around $P$ and around $Q$ that go through $S$. Neither lies inside the other, since $\bigl||PS| - |QS|\bigr| < |PQ|$ outside the ray. So they have a common tangent with both circles on the same side. It does not go through $S$. The parabola with the focus $S$ and this line as its directrix goes through $P$ and through $Q$. Now throw a stone from $P$ along the *tangent* of this parabola, with the speed of escape, to the side on which its arc leads to $Q$. Its orbit is a parabola with the focus $S$ and the same tangent at $P$, and there is only one: by [the law of the mirror](A:geo.conics.reflection-parabola) the mirror image $G$ of $S$ in the tangent lies on the directrix, and the directrix is the line through $G$ perpendicular to $PG$. So the stone runs along our parabola. The thread sweeps over the area between $P$ and $Q$ at a constant rate that is not $0$, so the stone reaches $Q$ after a finite time.

:::found
On Earth all throws with the same speed have the same directrix, and around a Sun, below the speed of escape, all orbits have a long axis of the same length. Here the throws along the vertical line and along the line through the Sun are left out. The direction only moves a focus on a circle around the thrower. So the region in reach has a conic as its outer edge. On Earth it is a parabola around the thrower, and around a Sun an ellipse around both. But how do speed and direction change on the way?
:::

# A circle of speeds
@ What do the velocities of a planet draw?

A planet on a long ellipse is now fast, now slow, and its direction changes all the time. Take all its velocities and draw them as arrows from *one* point. What do the tips draw?

:::piece folds
:::

For the ball on the spring we know the answer: its velocities draw its own ellipse. For the planet one expects something at least as complicated. Let $r$ and $\theta$ be the distance and the angle of the planet, $u = e^{i\theta}$ the arrow of length $1$ from the Sun towards it, and $n = iu$ the same arrow, a quarter turn further. The planet does not run on a line through the Sun, and we look at the plane from the side from which it runs counterclockwise. So the constant $L = r^2\theta'$ of the law of areas, the *angular momentum*, is positive.

:::try hodograph
Compare the derivatives of $w'$ and of $n$. What do the tips of the velocities draw?
+++ A hint
$n' = iu' = i\cdot i\theta'u = -\theta'u$.
+++ Ours
$w'' = -\frac\mu{r^2}u$, and $n' = -\theta'u = -\frac L{r^2}u$. The two differ by a constant factor: $w'' = \frac\mu Ln'$. So
$$w' = \frac\mu L\,n + C$$
with an arrow $C$ that does not change. As $n$ has the length $1$, the tips lie on a *circle* with the radius $\frac\mu L$ and the centre $C$. Pull and turning both fade like $\frac1{r^2}$, and so the distance drops out.
:::

A circle again, and the planet runs around it in its own uneven way. William Rowan Hamilton published this in 1847 and gave the curve of velocities the name *hodograph*. August Ferdinand Möbius had it in a book of 1843.

:::try fastslow
A planet has $a = 5$ and $b = 3$. So the foci are $8$ apart, and the planet is $1$ from the Sun when it is nearest and $9$ when it is farthest. How many times faster is it when it is nearest? Is the starting point of the arrows inside the circle? What changes for a comet with $E \ge 0$?
+++ A hint
At the two ends of the long axis the velocity is perpendicular to the thread. Use the areas.
+++ Another hint
For the comet take the scalar product of $w' = \frac\mu Ln + C$ with itself and with $n$, and compare with $E$.
+++ Ours
At both places $r|w'| = L$. So the planet is $9$ times faster when it is nearest. The two velocities are opposite, $L$ and $-\frac L9$ on one line. They are the ends of a diameter, so the starting point is inside the circle. It cuts the diameter in the ratio $9$ to $1$.

For the comet compare two expressions. From $w' = \frac\mu Ln + C$ follows $|w'|^2 = \frac{\mu^2}{L^2} + |C|^2 + \frac{2\mu}L\langle C, n\rangle$. The part of $w'$ in the direction $n$ is $r\theta' = \frac Lr$, so $\frac Lr = \frac\mu L + \langle C, n\rangle$. Together
$$2E = |w'|^2 - \frac{2\mu}r = |C|^2 - \frac{\mu^2}{L^2} .$$
The starting point has the distance $|C|$ from the centre, and the radius is $\frac\mu L$. So it lies inside for $E < 0$, on the circle for $E = 0$ and outside for $E > 0$. A comet that goes away for ever runs only through a part of the circle.
:::

## The circle was on the table all the time

There is an old way to make an ellipse out of paper. Cut a disc, mark a point $F$ inside it, not on the edge, and fold the edge onto the mark, again and again. [The creases are the tangents of an ellipse](R:dev.geo.conics.light.forty-folds) whose foci are $F$ and the centre of the disc. If the point $G$ of the edge is folded onto $F$, then the crease is the line in the middle between $G$ and $F$, and it touches the ellipse where it crosses the radius to $G$.

:::try fold
Put the Sun $S$ in the centre of the disc, with the radius $2a$, and let $F$ be the other focus. A planet is at the point $P$ where the crease of $G$ touches the ellipse. Show that its velocity is perpendicular to the arrow from $F$ to $G$, and that its speed is proportional to the length of this arrow. What is the disc, then?
+++ A hint
The first part is clear from the crease. For the second let $h$ and $h'$ be the distances of $S$ and $F$ from the crease. The law of areas says how speed and $h$ are related.
+++ Another hint
If $F \ne S$, then [for every tangent of the ellipse](A:geo.table.focal-product) $hh' = b^2$. What are $h$, $h'$ and $b$ if $F = S$? And how long is the arrow from $F$ to $G$, in terms of $h'$?
+++ Ours
The planet runs along the tangent at $P$. This is the crease, and the crease is perpendicular to the segment $FG$. At each moment the thread sweeps over area at the rate $\frac12|D(w, w')| = \frac12h|w'|$, because $h$ is the height over the side $w'$. This rate is $\frac L2$, so $h|w'| = L$. The crease halves $FG$, so $|FG| = 2h'$. And $hh' = b^2$. (If $F = S$, the ellipse is a circle, each crease halves a radius of the disc and is perpendicular to it, and $h = h' = a = b$.) So
$$|w'| = \frac Lh = \frac{Lh'}{b^2} = \frac L{2b^2}\,|FG| .$$
Two arrows are perpendicular to $FG$ and have this length. Which of them is the velocity? Write $w = ru$ with $|u| = 1$, so $G = 2au$. Then $D(w, i(G - F)) = \langle w, G - F\rangle = r\bigl(2a - \langle u, F\rangle\bigr) > 0$, because $|F| < 2a$. And $D(w, w') = L$ is positive, too. So $w'$ points in the direction of $i(G - F)$. So the arrow from $F$ to $G$, a quarter turn further (counterclockwise) and in another scale, *is* the velocity. When the planet goes round, $G$ goes round the edge. *The edge of the paper disc is the circle of velocities, and the second focus is the point from which the arrows start.*
:::

The empty nail has a task after all: seen from it, the edge of the disc shows how fast the planet is. Richard Feynman went this way backwards in a lecture on 13 March 1964. He began with the circle of velocities, turned it by a right angle and folded the ellipse out of it.

:::try flatness
Take the scalar product of $w' = \frac\mu Ln + C$ with $n$ and find an equation between $r$ and $w$ in which $r$ appears only to the first power and $w$ only in a scalar product with a fixed arrow.
+++ A hint
$w = ru$. So $w' = r'u + r\theta'n$, and the part of $w'$ in the direction $n$ is $r\theta' = \frac Lr$.
+++ Another hint
Multiply by $r$ and use $rn = iw$. The number $\langle C, iw\rangle$ is the scalar product of $w$ with a fixed arrow, too.
+++ Ours
$\frac Lr = \frac\mu L + \langle C, n\rangle$. Multiply by $\frac{Lr}\mu$ and put $rn = iw$:
$$r = \frac{L^2}\mu - \frac L\mu\langle C, iw\rangle = \frac{L^2}\mu + \langle e, w\rangle ,$$
where $e = \frac L\mu iC$. For $\langle C, iw\rangle = -\langle iC, w\rangle$: a quarter turn of both arrows changes nothing, and it carries $C$ to $iC$ and $iw$ to $-w$.
:::

The distance from the Sun, which is made with a square root, is along the whole orbit equal to a function without any root and without any square.

:::found
The velocities of a planet that does not run on a line through the Sun lie on a circle, because the pull and the rate of turning fade in the same way. If the orbit is an ellipse, this circle, turned and in another scale, is the edge of the paper disc from which the orbit can be folded. And along the orbit the distance from the Sun is a constant plus a linear function of the place.
:::

# A flat lid
@ Where is the cone?

These curves are called *conic sections*, and yet we have met a ladder, a spring, a Sun and a fountain, but no cone. Where is it?

Lay the plane of the planets flat on a table, with the Sun at $0$. Above each point put a pole as high as the point is far from the Sun. The tips of the poles form a surface, $h = |w|$. It is a cone that stands on its tip at the Sun, with sides that rise at $45^\circ$. This cone does not belong to a planet. It is there for all of them.

Now take the equation $|w| = q + \langle e, w\rangle$ of an orbit, with $q = \frac{L^2}\mu$. The right side $h = q + \langle e, w\rangle$ is the height of a *flat board* over the table.

:::piece lid
:::

:::try lid
Explain: *every orbit is the shadow, straight down, of a flat cut through this one cone.* How steep is the board for an ellipse, a parabola, a hyperbola? Which cut belongs to a circle around the Sun?
+++ A hint
Walk in the direction in which the board rises fastest and compare it with the cone, which rises by $1$ for each unit.
+++ Ours
A point $w$ is on the orbit if the board and the cone have the same height above it. So every place of the planet lies under the curve in which the board cuts the cone. And if the planet is followed through all times, past and future, it comes to every point of the shadow. For in the direction $u$ the cut gives $r = \frac q{1 - \langle e, u\rangle}$, if the denominator is positive. These directions form one arc or the whole circle. From $\frac{ds}{d\theta} = \frac{r^2}L$ the planet needs only a finite time for each closed part of the arc, and there $r$ stays finite and away from $0$. So nothing can stop it on the way. The board rises by $|e|$ for each unit in the direction of $e$, and falls in the opposite direction.

If $|e| < 1$, the board meets each line of the cone, since the cone is steeper. The cut is closed, an ellipse. If $|e| = 1$, the board is parallel to one line of the cone and never meets it there: a parabola. If $|e| > 1$, the board stays above the cone in some directions, and the curve runs away: a branch of a hyperbola. (For the orbits of planets we know these three names from the energy. The next task calculates them from the board.) If $e = 0$, the board is level and the orbit is a circle.
:::

So *a focus is the place under the tip of the cone.* This is the shortest explanation why the Sun does not stand in the middle of an ellipse that is not a circle: the board is higher on one side, and there the cut goes farther out.

:::try same
Is each ellipse with a focus at $0$ the shadow of such a cut? Begin with the string: $|w| + |w - f| = 2a$ with $|f| < 2a$. And is each shadow $|w| = q + \langle e, w\rangle$ with $q > 0$ a conic?
+++ A hint
Bring $|w|$ to the other side and square.
+++ Another hint
For the converse find $a$ and $f$ from $q$ and $e$, and calculate $|w - f|^2$.
+++ Ours
$|w - f| = 2a - |w|$ gives $|w|^2 - 2\langle f, w\rangle + |f|^2 = 4a^2 - 4a|w| + |w|^2$. The squares cancel, and
$$|w| = \frac{4a^2 - |f|^2}{4a} + \Bigl\langle\frac f{2a}, w\Bigr\rangle .$$
So the board has the slope $|e| = \frac{|f|}{2a} < 1$, the number that is called the *eccentricity*. Above the Sun it has the height $q = \frac{4a^2 - |f|^2}{4a} = \frac{b^2}a$, which is called the *semi-latus rectum*.

Conversely, let $r = |w| = q + \langle e, w\rangle$. For $|e| < 1$ put $a = \frac q{1 - |e|^2}$ and $f = 2ae$. Then
$$\begin{aligned}|w - f|^2 &= r^2 - 4a(r - q) + 4a^2|e|^2\\ &= r^2 - 4ar + 4a^2 = (2a - r)^2 .\end{aligned}$$
As $r \le \frac q{1 - |e|} = a(1 + |e|) < 2a$, we get $|w - f| = 2a - r$, the string. For $|e| > 1$ put $a = \frac q{|e|^2 - 1}$ and $f = -2ae$. The same calculation gives $|w - f| = r + 2a$, a branch of a hyperbola. For $|e| = 1$ the right side is the distance of $w$ from the line $\langle e, w\rangle = -q$, so the curve is a parabola.
:::

We have looked at the shadow on the table. What about the cut itself, up in the board? The shadow is the cut, pressed in the direction in which the board rises. So the cut is the shadow, stretched by the factor $\sqrt{1 + |e|^2}$. Take the $x$-axis in this direction. The shadow is symmetric to it. So its equation is $\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1$, or $\frac{x^2}{a^2} - \frac{y^2}{b^2} = 1$ with $x \ge a$, or $y^2 = cx$, if the zero of $x$ is put in the right place. (The condition $x \ge a$ picks one branch. On the other one the board would be below the table, and no pole has a negative height.) The stretching by $m = \sqrt{1 + |e|^2}$ changes only the numbers $a$ and $c$. So the cut is an ellipse, a branch of a hyperbola or a parabola as well. [Balls in the cone](R:dev.geo.conics.cone.same-at-both-ends) show the foci of the cut itself: two balls for an ellipse, one for a parabola, and for a hyperbola one in each half of the double cone.

If the board is not level, these foci are not the points in which the vertical lines through the foci of the shadow meet the plane of the board. (For a hyperbola one of these points lies below the table.) For the ellipse the shadow has $b^2 = a^2(1 - |e|^2)$, and its foci have the distance $|e|a$ from its centre. The points of the plane on the vertical lines through them have the distance $m|e|a$ from the centre of the cut. But the cut has the half axes $ma$ and $b$, so its own foci have the distance $\sqrt{m^2a^2 - b^2} = \sqrt2\,|e|a$ from its centre, and $m < \sqrt2$. For the hyperbola the same calculation with $b^2 = a^2(|e|^2 - 1)$ gives again $\sqrt2\,|e|a$, and there $m > \sqrt2$. For the parabola $y^2 = 4fx$ the cut is $y^2 = \frac{4f}mX$ with $X = mx$. Its focus is at $X = \frac fm$, and the point on the vertical line through the focus of the shadow is at $X = mf$.

## Three looks at the sky

In general five points are needed to fix a conic. But if one focus is known, the work becomes easy, because a board is fixed by three points that do not lie on one line.

:::try sightings
A planet has been seen at $(3, 4)$, at $(-3, 4)$ and at $(0, -2)$. The Sun is at $(0, 0)$. Find its orbit, its nearest and its farthest point and the other focus.
+++ A hint
How high are the three poles? Look for $h = q + e_1x + e_2y$.
+++ Ours
The poles have the heights $5$, $5$ and $2$. So $q + 3e_1 + 4e_2 = 5$, $q - 3e_1 + 4e_2 = 5$ and $q - 2e_2 = 2$. The first two give $e_1 = 0$. Then $6e_2 = 3$, so $e_2 = \frac12$ and $q = 3$. The orbit is $r = 3 + \frac y2$. On the axis: upwards $y = r$ gives $y = 6$, and downwards $y = -r$ gives $y = -2$. So the planet comes as near as $2$ and as far as $6$. The long axis of the orbit is $8$ long, its centre is $(0, 2)$, and the other focus is $(0, 4)$.
:::

:::try twice
Two planets run around the same Sun in the same plane on two different ellipses. At how many points can the ellipses cross? Compare with two ellipses that have nothing to do with each other.
+++ A hint
Each orbit is the shadow of a cut with a board. What can two boards have in common?
+++ Ours
Two different boards have either no point in common or a line. A common point of the orbits is a point at which both boards have the same height as the cone, so it lies under a point of the cone on this line. A line meets the cone in at most two points or runs along it to the tip. The last is impossible, for the boards pass above the tip: $q > 0$. So there are *at most two* common points. All three numbers occur. The orbits $r = 1 + \frac x2$ and $r = 1 - \frac x2$ cross in the two points $(0, \pm1)$. The orbits $r = 1 + \frac x2$ and $r = 2$ have only the point $(2, 0)$ in common, where they touch. And two circles around the Sun with different radii have none. Two ellipses in general can cross in four points, for example $\frac{x^2}4 + y^2 = 1$ and $x^2 + \frac{y^2}4 = 1$ in the points $\bigl(\pm\frac2{\sqrt5}, \pm\frac2{\sqrt5}\bigr)$. More than four are impossible, since no three points of an ellipse are on one line and [five such points fix the conic](R:dev.geo.conics.five.moved-nail).
:::

This also shows why three sightings are enough. Let the planet be seen at three different places, none of them the Sun. The three points of the cone above them lie on one line only if the places lie on one ray from the Sun. Otherwise at most one board passes through them, and so there is at most one orbit. (With wrong data there may be none. If the three places lie on one line but not on one ray, the board would have to stand upright. If they lie on one ray, every board through the three points passes through the tip, so $q = 0$. And if they do not lie on one line, there is one board, but it might pass through the tip or below it.) Two sightings, or the same place twice, are not enough: $r = 1$ and $r = \frac34 + \frac{x + y}4$ both go through $(1, 0)$ and $(0, 1)$.

## A little more pull

Everything has fitted together so well that one may begin to believe that all pulls draw such curves. So change the law a little. Besides the pull $\frac\mu{r^2}$ let there be a small second one that fades faster, $\frac\nu{r^3}$ with $\nu > 0$.

:::piece rosette
:::

:::try more
Show that $r'' = \frac{L^2 - \nu}{r^3} - \frac\mu{r^2}$, where $L = r^2\theta'$. Suppose $\nu < L^2$. Look at a second point with the same distance $r$ but with the angle $\kappa\theta$. (Let $\theta$ change continuously, and count whole turns, too.) For which $\kappa$ does this point move like an ordinary planet? What does the first one draw?
+++ A hint
From $w = ru$ follows $w'' = (r'' - r\theta'^2)u + (2r'\theta' + r\theta'')n$. The second bracket is $\frac1r(r^2\theta')'$.
+++ Another hint
The second point has the constant $\kappa L$ in place of $L$.
+++ Ours
The pull points to the Sun. So $r^2\theta' = L$ is constant, and $r'' - r\theta'^2 = -\frac\mu{r^2} - \frac\nu{r^3}$. With $r\theta'^2 = \frac{L^2}{r^3}$ this is the claim.

For the second point $r^2(\kappa\theta)' = \kappa L$ is constant as well. It is an ordinary planet if $r'' - \frac{\kappa^2L^2}{r^3} = -\frac\mu{r^2}$. This means $\kappa^2L^2 = L^2 - \nu$, so $\kappa = \pm\sqrt{1 - \frac\nu{L^2}}$. Both signs are right: they give two possible second points, which are mirror images of each other. We take the positive root. Then the second point goes round in the same sense as the first. This $\kappa$ is less than $1$, and only a little less if $\nu$ is small compared with $L^2$.

So the second point runs on a conic with a focus at the Sun, $r = q + \langle e, \cdot\rangle$, which means
$$r = \frac q{1 - |e|\cos(\kappa\theta)} ,$$
if one measures the angle from the direction of $e$. Here $q = \frac{\kappa^2L^2}\mu = \frac{L^2 - \nu}\mu$. The first point has the same $r$ at the angle $\theta$. Let the conic be an ellipse that is not a circle. The second point is home when $\kappa\theta$ has grown by $2\pi$. Then the first one has the same distance as at the beginning, but $\theta$ has grown by $\frac{2\pi}\kappa$, more than a full round. So it is not home yet, except when $\frac1\kappa$ is a whole number. If $\nu$ is small compared with $L^2$, *the orbit is an ellipse that turns slowly*, a rosette. It closes exactly if $\kappa$ is a fraction of whole numbers. (If $e = 0$, the distance never changes, and the orbit is a circle. This can also happen to a planet that would run on an ellipse without the second pull: $e$ belongs to the second point and not to the old orbit.)
:::

So the curve that comes back is a guest and not the rule. In 1873 Joseph Bertrand proved how rare it is. Take the pulls towards a centre that depend smoothly on the distance alone, and among them those that allow stable circular orbits, that is, a small push changes such a circle only a little. There are only two of them for which *every* orbit closes that stays within bounds and does not run into the centre. They are the spring and the Sun.

:::answer 3
**Why do so many different things draw the same curve?** Write your last answer. Compare it with your first one.
:::

:::ours
Because behind them there are only two pictures, a pressed circle and a cut cone, and a square joins the two.

The ladder, the shadow and the spring show a circle through a *linear map*. Two opposite turns say the same. Here the centre of the circle stays the centre.

The Sun, the fountain, the folded disc and the cone all say that *a distance is equal to a constant plus a linear function*. The distance from one place, drawn as a height, is a cone, which has a circle at each level above the tip. A constant plus a linear function is a flat board, and the curve lies where they meet. Here the special place becomes a focus.

And $z \mapsto z^2$ leads from the first picture to the second. The centre becomes the focus and the spring becomes the Sun. That the same curve comes back is not an accident. The square carries every orbit of the spring that is not on a line through the centre to an orbit of the Sun, and every orbit of the Sun with $E < 0$ that is not on a line through the Sun comes from a spring in this way. So it joins the two laws and not only single orbits. Other pulls can also have single orbits that are circles or ellipses. But if the pull depends smoothly on the distance alone and allows stable circles, then by Bertrand's theorem only the spring and the Sun make *every* orbit close that stays within bounds and away from the centre.
:::

:::found
Over the plane of the planets stands one cone, and each orbit that is not on a line through the Sun lies under a flat cut of it. So three different places on it and the Sun fix such an orbit, and two different ones have at most two common points. A small change of the law destroys this: if a second pull $\frac\nu{r^3}$ is added, with $\nu > 0$ small compared with $L^2$, an orbit that stays within bounds and is no circle is an ellipse that turns. From one farthest point to the next it needs a little more than a full round.
:::

# Your turn
@ Can you find the hidden circle yourself?

## Four problems

Nothing says here which picture helps: the two turns, the square, the long axis of the orbit, the circle of speeds or the board.

:::try ring
A ring lies fixed on the table, with an inner radius of $5$. A disc with the radius $\frac52$ rolls inside it along the edge without slipping. It has holes for a pen. What can one draw with it? What does a point on the rim of the disc draw?
+++ A hint
When the centre of the disc has gone around by the angle $\varphi$, by which angle has the disc turned, and in which direction?
+++ Another hint
Where the disc touches the ring, equal lengths have rolled off on both.
+++ Ours
The centre of the disc is at $\frac52e^{i\varphi}$. On the ring the length $5\varphi$ has rolled off. On the disc this is an angle of $\frac{5\varphi}{5/2} = 2\varphi$, measured from the direction to the point of contact, and this direction itself has turned by $\varphi$ the other way. So the disc has turned by $\varphi - 2\varphi = -\varphi$. A hole is at $\frac52e^{i\varphi} + we^{-i\varphi}$. *The disc is a board on a sliding ladder.* One can draw a circle from the middle and ellipses from the other holes, in every slanting position. A point on the rim has $|w| = \frac52$. It runs to and fro on a diameter of the ring, on a straight line.
:::

:::try debris
A satellite runs on a circle with the radius $3$ around a Sun of strength $\mu$. It bursts. The pieces fly off in all directions *in the plane of its orbit*, and each has the *same speed* as the satellite had. Leave out those that fly straight at the Sun or straight away from it, and neglect the pull between the pieces. Show that all pieces meet again. Where and when? Which region will they never leave?
+++ A hint
What do all the orbits have in common, although they have different shapes?
+++ Ours
All pieces start at the same distance with the same speed. So they have the same energy, and by $E = -\frac\mu{2a}$ the same $a$ as the circle, $a = 3$. So all need the same time $T = 2\pi\sqrt{\frac{27}\mu}$ for one round. After this time each piece is back at the place of the explosion, *all at the same moment*, and so again after each further round. In between they are spread over ellipses that are fat or thin. Some pairs meet earlier, too: the piece that flies on like the satellite and the one that flies back along the same circle meet after half a round, on the other side of the Sun.

A piece reaches $Q$ only if $|QS| + |QP| \le 4a - r_0 = 9$. So no piece ever leaves the ellipse with the foci $S$ and $P$, the Sun and the place of the explosion, whose long axis is $9$ long. As $|SP| = 3$, its half axes are $4.5$ and $\sqrt{18}$. (For pieces that fly out of the plane the same inequality holds. Then the region is the body that this ellipse fills if one turns it about the line $SP$.)
:::

:::try transfer
Two planets run on circles with the radii $1$ and $4$ in the same plane and the same direction. The inner one needs one year. A ship leaves the inner planet, runs along half an ellipse that touches both circles, and meets the outer planet. How long is it under way? How much faster than the inner planet must it be at the start? (The pull of the planets themselves is neglected.) Where must the outer planet be when the ship leaves?
+++ A hint
Where is the Sun in this ellipse, and how long is its long axis?
+++ Another hint
For the speed use $\frac12v^2 - \frac\mu r = -\frac\mu{2a}$.
+++ Ours
The ellipse has its nearest point at the distance $1$ and its farthest at $4$ on the other side of the Sun. So $2a = 5$. By the third law a round would take $2.5^{3/2} \approx 3.95$ years. The way from the nearest point to the farthest is mirrored in the long axis to the way back, and the Sun lies on this axis. So on both ways the thread sweeps over the same area, and each takes half the time, about $1.98$ years.

From $v^2 = \mu\bigl(\frac2r - \frac1a\bigr)$ at $r = 1$ we get $v^2 = \mu(2 - 0.4) = 1.6\,\mu$. The inner planet has $r = a = 1$, so $v^2 = \mu$. So the ship must be $\sqrt{1.6} \approx 1.26$ times as fast, about $26$ percent faster.

The outer planet needs $4^{3/2} = 8$ years for a round. In $1.98$ years it moves on by about $\frac{1.98}8\cdot360^\circ \approx 89^\circ$. The ship arrives on the other side, after $180^\circ$. So the outer planet must be about $91^\circ$ ahead at the start.
:::

:::try fifth
A thing moves on a circle, pulled towards a fixed point $O$ that lies *on the circle itself*. By which power of the distance does the pull change? (Look at the motion as long as the thing has not arrived at $O$.)
+++ A hint
The square has made the orbit of a planet out of something simpler. Which map makes a circle through $0$ out of something simpler?
+++ Another hint
The map $w = \frac1u$ carries a line that does not go through $0$ to a circle through $0$, without the point $0$ itself. Let $u$ run evenly on the line. Find the clock from the areas, as with the square.
+++ A third hint
The clock is $\frac{ds}{dt} = \frac1{|u|^4}$. Now calculate $\frac{dw}{ds}$ and $\frac{d^2w}{ds^2}$ with $\ddot u = 0$, where a dot is a derivative by $t$.
+++ Ours
Let $O = 0$. A circle through $0$ with the centre $c \ne 0$ consists of the points with $|w|^2 = 2\operatorname{Re}(\bar cw)$. For $w \ne 0$ put $w = \frac1u$ and multiply by $|u|^2$. This gives $1 = 2\operatorname{Re}(cu)$ after taking the conjugate. So the points $u = \frac1w$ fill a line that does not go through $0$. Let $u$ run on this line with $\ddot u = 0$ and $\dot u \ne 0$, where a dot is a derivative by the time $t$. Then $|u|^2$ times the rate of its angle is constant. The point $w = \frac1u$ has the distance $\frac1{|u|}$ and the opposite angle. So $w$ sweeps equal areas in equal times $s$ if $|u|^{-2}\frac{dt}{ds}\cdot|u|^{-2}$ is constant, for example $\frac{ds}{dt} = |u|^{-4}$. Now
$$\begin{aligned}\frac{dw}{ds} &= -\frac{\dot u}{u^2}\,|u|^4 = -\dot u\,\bar u^2 ,\\ \frac{d^2w}{ds^2} &= |u|^4\cdot\bigl(-2\dot u\,\overline{\dot u}\,\bar u\bigr) = -2|\dot u|^2\,|u|^4\,\bar u .\end{aligned}$$
Here $|u| = \frac1{|w|}$ and $\bar u = \frac{|u|^2}u = \frac w{|w|^2}$. So
$$\frac{d^2w}{ds^2} = -2|\dot u|^2\,\frac w{|w|^6} .$$
The arrow $\frac w{|w|}$ has the length $1$. So the pull has the strength $\frac{2|\dot u|^2}{|w|^5}$: *it falls with the fifth power of the distance.*

There is no other possibility. A thing that is pulled towards $0$ sweeps over equal areas in equal times. So the curve fixes its clock up to a constant factor, and curve and clock fix the pull. Another factor in the clock only multiplies the pull by a constant.
:::

Newton already treats several of these pairs in his *Principia*, the circle through the centre of the pull among them. There is a rule behind them. Let the pull on $z$ be like $|z|^A$ with $A \ne -3$, say $\ddot z = -kz|z|^{A - 1}$. Stay away from $0$, and take $w = z^n$ with $n = \frac{A + 3}2$. (If $n$ is no whole number, let the angle of $z$ change continuously along the way, and multiply it by $n$.) With the clock $\frac{ds}{dt} = |z|^{2n - 2}$ the point $w$ feels a force along the line through $0$ that is a constant times $|w|^B$ with
$$(A + 3)(B + 3) = 4 .$$
The constant is $n\bigl(k|z|^{2n - 2} + (n - 1)|\dot z|^2\bigr)$. If it is positive, $w$ is pulled, if it is negative, pushed, and it can also be $0$, as we have seen with the spring that pushes. To see this, write $r = |z|$. Then $\frac{dw}{ds} = \frac{n\dot z}{\bar z^{n - 1}}$, and so
$$\frac{d^2w}{ds^2} = \frac{n\bigl(\ddot z\bar z - (n - 1)|\dot z|^2\bigr)}{r^{2n - 2}\,\bar z^n} = -c\,w\,r^{2 - 4n} \qquad\text{with } c = n\bigl(kr^{2n - 2} + (n - 1)|\dot z|^2\bigr),$$
because $\ddot z\bar z = -kr^{2n - 2}$ and $\frac1{\bar z^n} = \frac w{r^{2n}}$. The derivative of $c$ by $t$ is $0$: the two terms give $n(n - 1)\,2kr^{2n - 4}\langle z, \dot z\rangle$ and, since $\ddot z = -kzr^{2n - 4}$, the same with the sign minus. And $|w| = r^n$, so $r^{2 - 4n} = |w|^{B - 1}$ with $B + 3 = \frac2n = \frac4{A + 3}$.

Edward Kasner and later Vladimir Arnold found the rule. The spring has $A = 1$, so $n = 2$, and its partner is the Sun, $B = -2$. The fifth power, $A = -5$ and $n = -1$, is its own partner. (Our free line is the case in which the pull happens to be $0$.)

## Still open

Here an ellipse was found where nobody had put it. Two questions of this kind are still without a full answer.

A ball on a table with an elliptic edge [never crosses a certain smaller ellipse](R:dev.geo.conics.table.never-forgets), or always passes between the foci, or always runs through a focus. The smaller ellipses with the same two foci as the table are *caustics*: a path that touches one of them touches it again after every bounce. One inside the other, they fill the whole table up to the segment between the foci. *Is the ellipse, with the circle, the only smooth table, curved everywhere to the same side, for which convex caustics fill a whole strip along the edge in this way?* George David Birkhoff is said to have asked this, about a hundred years ago. Vadim Kaloshin and Alfonso Sorrentino proved in 2016: if one changes an ellipse only a little and smoothly enough, and if for *every* whole number $q \ge 3$ the new table still has a convex caustic whose tangents belong to paths that close after $q$ bounces and one round, then it is an ellipse again. A thin strip along the edge promises such caustics only for large $q$. Misha Bialy and Andrey Mironov proved it for tables with a centre of symmetry, if the strip reaches from the edge at least as far as the caustic of the paths that close after four bounces. Without such a condition it is open.

Two bodies that attract each other by Newton's law run on conics around each other, unless they move straight towards or away from each other. For more than two there are still special motions in which they do so: the shape of the whole group stays the same, and only its size and direction change. *For given masses in a plane, are there only finitely many such shapes?* For four bodies the answer is yes. For five, Alain Albouy and Vadim Kaloshin proved it in 2012 for nearly all masses. In October 2026 preprints appeared that claim the rest for five bodies and a part for six.

:::found
Rolling discs, broken satellites, ships and strange pulls: again and again a circle, a line or a flat board is hidden behind the curve. To find it is most of the work.
:::
