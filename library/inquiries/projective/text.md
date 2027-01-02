title: With a ruler
question: What survives when only straight lines are kept?
design: projective
needs: coordinates and straight lines; similar triangles; square roots that are not fractions; points at infinity
colour: #2c4fa0
form: chapters

# Primes with a ruler
@ Can a straight line multiply?

Draw the curve $y = x^2$. To the right write at each of its points the number $x$, and to the left also, without the sign. So each whole number $2, 3, 4, \dots$ stands twice on the curve, once on each side.

Now take a ruler. Join a number on the left to a number on the right.

:::piece sieve
:::

*Where does the line cross the upright axis?* Try some pairs. Then draw all lines at once.

:::try crossing
Prove that the line through $(-a, a^2)$ and $(b, b^2)$ meets the upright axis at the height $ab$, for all $a, b > 0$.
+++ A hint
What is the slope of the line?
+++ Ours
The slope is $\frac{b^2 - a^2}{b + a} = b - a$. So from $(-a, a^2)$ to the axis, which is $a$ steps to the right, the line climbs by $a(b - a)$. It arrives at the height $a^2 + ab - a^2 = ab$.
:::

So the curve is a multiplication table, and the ruler reads it. One line for each product.

:::try primes
Draw the lines for all pairs of whole numbers from $2$ on. Which whole heights on the axis are hit, and how many lines go through the height $n$?
+++ Ours
The heights that are hit are the products of two numbers from $2$ on. What is not hit, from $2$ on, are the *primes*.

Each line through the height $n$ belongs to a way to write $n = ab$ with $a, b \ge 2$, in this order. So there are as many lines as there are divisors of $n$ other than $1$ and $n$.
:::

Yuri Matiyasevich and Boris Stechkin [thought of this sieve](https://plus.maths.org/content/catching-primes). It crosses out the numbers that are not prime, as the Greeks did, but all at once and with a ruler.

The ruler knows nothing of multiplication. It only says whether three points lie on one line. How much can one say in this language?

:::try adding
Find a drawing that *adds* with a ruler: three scales such that $a$ on the first, $b$ on the second and $a + b$ on the third always lie on one line.
+++ A hint
Take three upright scales at equal distances.
+++ Ours
Put the number $a$ at the height $a$ on the left line and $b$ at the height $b$ on the right line. A straight line crosses the middle one at the height $\frac{a+b}2$. So write on the middle line at each height $h$ the number $2h$. There stands $a + b$.
:::

Here is the plan. We allow only what a ruler can see: points, lines, and whether a point lies on a line. No lengths, no angles, no circles. We ask what is lost and what is kept. What is kept is more than one thinks.

:::answer 0
A first answer, however rough. **What survives when only straight lines are kept?** What can you still say about a drawing if you may not measure anything in it?
:::

# A sheet that calculates
@ How do you solve an equation by laying a ruler across a page?

Before there were pocket calculators, engineers calculated with printed sheets. On the sheet there are scales. One lays a ruler on two numbers and reads the third. Maurice d'Ocagne began with this [in 1884](https://en.wikipedia.org/wiki/Nomogram), when railways were built in France and the same calculation had to be done many thousand times.

Here is a sheet for the equation $x^2 + px + q = 0$.

:::piece chart
:::

*Set $p$ and $q$.* The line joins $p$ on the left scale to $q$ on the right one. Where it crosses the curve, the solutions stand. Two crossings are two solutions. If the line passes above the curve, there is none that is positive.

:::try quadratic
Let $p$ stand at $(0, p)$ and $q$ at $(1, q)$. Where must the number $x > 0$ stand on the curve so that the sheet is right?
+++ A hint
Fix $x$. For which pairs $(p, q)$ is $x$ a solution? The lines for all these pairs have to go through one point.
+++ Another hint
At the place $t$ between the scales the line has the height $(1 - t)p + tq$.
+++ Ours
We need a $t$ such that the height $(1-t)p + tq$ is the same for all pairs with $px + q = -x^2$. So $1 - t$ and $t$ should be in the ratio $x$ to $1$. That gives $t = \frac1{1 + x}$, and then the height is
$$\frac{px + q}{1 + x} = -\frac{x^2}{1 + x} .$$
So $x$ stands at the point $\bigl(\frac1{1+x}, -\frac{x^2}{1+x}\bigr)$. Conversely, if the line of $(p, q)$ goes through this point, then $px + q = -x^2$. So the line of $(p, q)$ meets the curve exactly in the positive solutions.
:::

One can also see on the sheet how the curve was made.

:::try touch
Draw the lines for all pairs with $q = \frac{p^2}4$ and $p < 0$. How do they lie to the curve? What does this say about the sign of $p^2 - 4q$?
+++ A hint
How far is the line above the point of the curve at which $x$ stands?
+++ Ours
At the place of $x$ the line is at the height $\frac{px + q}{1+x}$ and the curve at $-\frac{x^2}{1+x}$. So the line is above the curve by
$$\frac{x^2 + px + q}{1 + x} .$$
For $q = \frac{p^2}4$ the numerator is $\bigl(x + \frac p2\bigr)^2$. So the line meets the curve only at $x = -\frac p2$, and everywhere else it is above. It touches the curve.

If $q$ becomes greater, the right end of the line goes up and it leaves the curve. If $q$ becomes smaller, the line cuts into it. So the sign of $p^2 - 4q$, which one learns at school, says for $p < 0$ whether a line misses the curve, touches it, or cuts it.
:::

And the negative solutions? Exchange $p$ for $-p$. Then each solution changes its sign.

Look at the trick. A condition on three numbers has become "these three points lie on one line". A whole family of equations has become one family of lines. And all lines that share a solution share a point.

:::try lens
Two lengths $u$ and $v$ are given, and one looks for $w$ with $\frac1w = \frac1u + \frac1v$. (So the distances of a thing and of its picture give the strength of a lens, and so one finds the resistance of two wires side by side.) Show that this is done by three equal scales that go out from one point, each at $60$ degrees to the next.
+++ A hint
Compare areas.
+++ Ours
Let the scales for $u$ and $v$ be the outer ones and the one for $w$ the middle one. Put $u$, $v$, $w$ on them, so that the three points lie on one line. The triangle with the sides $u$ and $v$ and the angle $120$ degrees is cut by the middle scale into two triangles with angles of $60$ degrees. So
$$\tfrac12 uv \sin 120^\circ = \tfrac12 uw \sin 60^\circ + \tfrac12 wv \sin 60^\circ .$$
The two sines are equal. So $uv = w(u + v)$, and that is the claim.

Conversely, for given $u$ and $v$ the line through the two points meets the middle scale in only one point. So this point shows $w$.
:::

A sheet of paper has an end. But the scales go on for ever. What do you do with $p = 1000$?

:::try sheet
Move the point $(x, y)$ of the upper half, $y \ge 0$, to $\bigl(\frac{x}{1+y}, \frac{y}{1+y}\bigr)$. Show that points on one line come to lie on one line. Where do the three upright scales of the adding sheet go?
+++ A hint
Write the new coordinates as $X$ and $Y$. What is $1 - Y$?
+++ Ours
We have $1 - Y = \frac1{1+y}$. So $x = \frac{X}{1 - Y}$ and $y = \frac{Y}{1-Y}$. Let the points satisfy $\alpha x + \beta y + \gamma = 0$. Multiply by $1 - Y$, and it says
$$\alpha X + \beta Y + \gamma(1 - Y) = 0 .$$
That is again the equation of a line.

The whole endless half now fits below the height $1$. The upright scale at the place $c$ becomes the piece of a line from $(c, 0)$ towards $(0, 1)$. So the three scales, which never met, now all run to the point $(0, 1)$. They never reach it. There would stand the number "infinity".
:::

So one may bend the lengths as one likes, and the sheet still calculates, as long as lines remain lines. The engineers used this all the time, to get the important part of a scale large and the rest out of the way.

But look at the picture once more. Upright lines that all run to one point, and marks that come closer and closer together. Where have you seen this?

# How tall is the stranger?
@ What does a photograph still know?

People stand on a wide, flat beach. Somebody has taken a photograph, with the camera held level. Nobody is beside anybody, so their sizes in the picture say nothing. Who is the tallest?

:::piece people
:::

*Guess first.* Then look at the horizon.

:::try horizon
The camera is at the height $e$ above the beach. In the picture an upright person goes from the foot up to the top, and the horizon passes at some height between or above. Show that
$$\frac{\text{from foot to top}}{\text{from foot to horizon}} = \frac{\text{height of the person}}{e} ,$$
however far away the person stands. (The film is upright too.)
+++ A hint
Which points of the world appear on the horizon line in the picture?
+++ Ours
The horizon line shows everything that is as high as the camera, for the level plane through the lens is seen as one line. So it crosses the picture of the person, or the upright line above the person, at the place that shows the height $e$.

The person is parallel to the film. So on this one upright line everything is shrunk by the same factor. So heights above the foot are in the picture in the same ratio as in the world.
:::

So the horizon cuts all people of the same height in the same ratio. If you are as tall as the camera stands high, your eyes, or rather the top of your head, are on the horizon, near or far. And if the mast of a ship rises above the horizon, then its top is higher above the water than your eyes, if the sea is flat.

Nobody knows how far away the people are. That is lost. But the ratio of their heights has survived.

:::try carry
Two people stand at different places. Compare their heights in the photograph with a *ruler alone*, without measuring.
+++ A hint
Think of a roof that is level, as high as the first person, from the one to the other.
+++ Another hint
In the world the line through the two feet and the line above it at the height of the first person are parallel. What do parallel level lines do in the picture?
+++ Ours
Draw the line through the two feet, and go on with it until it meets the horizon in a point $H$. Join $H$ to the top of the first person, and see where this line crosses the upright line through the second person.

In the world the line at the height of the first person is level and parallel to the line of the feet. So in the picture both run to the same point of the horizon. So the crossing shows the height of the first person at the place of the second. If the second person is taller, the top is above it.

If one person stands exactly behind the other, both lines are the same, and there is no crossing. Then carry the height first to a place beside them, and from there to the second person.

If the line of the feet runs level in the picture, it does not meet the horizon. Then the two are at the same distance from the film, and one draws the level line through the top of the first person.
:::

:::try unknown
Suppose that nobody knows how high the camera was, but one person in the picture is known to be $1.80$ metres tall. What can be found out about the others? And if nothing at all is known?
+++ Ours
From the known person one gets $e$, by the ratio above. Then one gets the height of everybody else who stands on the same beach.

If nothing is known, all heights are determined up to a common factor. One cannot get more. For make the whole world twice as large, with the camera: the picture is the same.
:::

A photograph can also give itself away. Somebody has pasted a person into the picture of the beach. The horizon is right, the size is right. But the sun is shining, and everybody has a shadow.

:::try pasted
The sun is so far away that its rays are parallel. Each person stands upright and throws a shadow on the level beach. How can one test with a ruler whether all of them stood under the same sun?
+++ A hint
In the world the lines from the top of each person to the end of the shadow are parallel. And the shadows themselves?
+++ Ours
For each person draw two lines in the picture: from the top of the head to the end of the shadow, and from the feet to the end of the shadow.

The first lines are parallel in the world. So in the picture they all go through one point, or they are all parallel. The point is the picture of the sun, if the sun is in front of the camera. If it is behind, the lines still meet, at a place where no sun is to be seen.

The shadows are parallel too, and they are level. So their lines meet in one point of the horizon, or they are parallel to it. And that point is straight above or below the first one, for the sun, its rays and the shadows lie in upright planes.

If one person does not fit, that person comes from another photograph. If all fit, nothing is proved: whoever did the pasting may have had a ruler too.
:::

What we used is always the same: straight things look straight, and lines that are parallel in the world have a common point in the picture. Lengths have gone. Ratios along a line have gone too, in general. What remains on a line is a ratio of ratios.

:::read R:dev.geo.infinity.cross-ratio.the-car | A car on a road, three posts, and the one number that a photograph keeps
:::

:::read R:dev.geo.infinity.height.two-rails | Where two rails meet
:::

:::answer 1
Answer again. **What survives when only straight lines are kept?** The sheets and the photograph: what may change, and what may not?
:::

# Numbers out of lines
@ Can one calculate without numbers?

We have read numbers from scales. Somebody had to put the numbers there. Can one do without? Here is a line with three points on it, which we call $0$, $1$ and "infinity". There is a ruler. Nothing is measured.

To see what we do, first let "infinity" be very far away, where parallels meet. Then "draw the line through $P$ and the point far away on $\ell$" means: draw the parallel to $\ell$ through $P$.

:::piece calculate
:::

*Set $a$ and $b$, and watch the lines.* Then bring the horizon nearer. The parallels are no longer parallel, for now they meet on the horizon. But the last line still hits the right number.

:::try sum
Let $0, a, b$ lie on a level line, and $U$ above $0$ at any height. Draw the level line through $U$, and the upright one through $b$. Let them meet in $V$. Draw the parallel to $aU$ through $V$. Show that it hits the first line at $a + b$.
+++ Ours
Going from $U$ to $a$ means going down by the height of $U$ and to the right by $a$. The parallel through $V$ does the same, but it begins above $b$. So it arrives at $b + a$.
:::

:::try product
Let $0, 1, a, b$ lie on a level line and $U$ above $0$. Draw the parallel to $1U$ through $b$. It meets the upright line through $0$ in $R$. Draw the parallel to $aU$ through $R$. Show that it hits the first line at $ab$.
+++ A hint
How high is $R$, if $U$ has the height $1$?
+++ Ours
The triangle $0, b, R$ is the triangle $0, 1, U$, made larger by the factor $b$ from the point $0$. So $R$ is $b$ times as high as $U$. The last line cuts off the triangle $0, a, U$, made larger by the same factor. So it arrives at $b \cdot a$.
:::

These constructions use only joining and crossing, and one line that plays the horizon. So they can be carried out on any photograph, and there the results are the pictures of the right numbers. In the middle of the nineteenth century Karl von Staudt built up the numbers in this way, from lines alone.

:::law What four points know
Let four points of the plane be given, no three on one line, and a ruler. Choose coordinates in which they are $(0, 0)$, $(1, 0)$, $(0, 1)$ and $(1, 1)$, so that two of the crossings of the lines through them are the points at infinity of the axes. One may draw lines through two points that one has, and the crossings of these lines are new points. Then one can reach exactly the points with coordinates that are fractions, and the points at infinity in directions with a slope that is a fraction or is upright.
:::

That such coordinates exist is [a theorem on projective maps](A:grp.linear.projective-frames). They take lines to lines, so the ruler does not notice them.

:::try fractions
Show that every point whose coordinates are fractions can be reached.
+++ A hint
First get all whole numbers on the two axes, then the fractions.
+++ Another hint
For $a : b$ draw the product in the other direction.
+++ Ours
The sides of the square give the axes and the points at infinity $X$ and $Y$ of their directions. The line $XY$ is the horizon. So we can draw parallels: join a point to the crossing of a line with the horizon.

With sums we get $2 = 1 + 1$, $3$, and so on. Differences are reached by drawing the sum backwards: if $V$ and $a + b$ are known, the parallel through $U$ gives $a$. So we have all whole numbers. Quotients are the product backwards: from $b$ one gets $R$, and the line from $ab$ to $R$ gives its parallel through $U$, which hits $a$. So we have all fractions on the first axis. In the same way we have them on the second. The parallels to the axes through two such points meet in the point with these two coordinates. A direction of slope $m$ is the one from $(0, 0)$ to $(1, m)$.
:::

:::try only
Show that no other point can be reached, however long one draws. In particular not the point $(\sqrt2, 0)$.
+++ Ours
At the beginning all points have fractions as coordinates. A line through two such points has an equation with fractions as coefficients. If one of the points is at infinity, it has such a slope, and the same is true. Two lines with fractions in their equations meet in a point whose coordinates one finds by adding, subtracting, multiplying and dividing. So they are fractions again, or the lines are parallel and the point at infinity has such a slope. So nothing else ever comes up.
:::

Put differently: from four points the ruler makes the fractions, and nothing but the fractions. The picture of four points already contains all of them, with sums and products. Nobody has put them there.

:::try remainders
Do the same in the plane in which the coordinates are the remainders $0, 1, \dots, p - 1$ modulo a prime $p$, together with the points at infinity. How many points does one reach?
+++ Ours
All. The constructions for sum and product work here too, for one can check them by calculation: the line $x + \frac au y = c$ has the same direction for each $c$. For $c = a$ it is $aU$. For $c = a + b$ it goes through $(b, u)$ and $(a + b, 0)$, and for $c = ab$ through $(0, bu)$ and $(ab, 0)$. With $a = 1$ and $c = b$ it leads from $b$ to $(0, bu)$. All this one can do with remainders. Already by adding $1$ again and again one gets all remainders. So one reaches all $p^2$ points with coordinates, and the points at infinity: for each of the $p$ slopes one, and the upright one. That makes $p^2 + p + 1$.

With $p = 2$ it is over very soon. The four points, and the three crossings of the lines through them, are all seven. In this plane the three crossings lie on one line.
:::

# A drawing that needs a root
@ Is there a figure of points and lines that forces a number on you?

Somebody tells you on the telephone: "I have drawn nine points and nine lines. I will tell you only which point is on which line." Can you draw such a figure with all points on squared paper, at the crossings of the squares?

Often one can. One pushes a point here and there until the coordinates are fractions, and then one makes the squares small enough.

:::try push
Somebody draws a figure point by point. Each new point is put anywhere, or on one line that is already there, or where two such lines cross. Suppose that a point lies on the line through two others only where it was put there in this way. Show that the same figure can also be drawn with fractions, and as near to the first drawing as you like.
+++ A hint
Which points can be chosen freely? What happens to the crossings if one moves these only a little?
+++ Ours
Repeat the drawing. Where a point was put anywhere, take a point with fractions very near to the old one. Where a point was put on a line, take on the new line a point with fractions very near to the old one. There is one, for the new line goes through two points with fractions, and so the points with fractions lie on it as close together as you like. A crossing of two lines with fractions has fractions by itself.

If the free points move little enough, all others move little too. So points that were different remain different, and a point that did not lie on a line does not come to lie on it. And each point still lies on the lines on which it was put.
:::

So a figure that resists must be one that cannot be drawn in this way, in no order. In every order some point has to be put on three lines at once. One cannot put a point on three lines. One can only hope that they meet.

:::piece golden
:::

Here is the figure, or rather a way to see it. Five points are on the paper, $O$, $P$, $Q$, $S$ and $T$, and four at infinity, in the directions of the two axes, of $OS$ and of $OT$. Ask that

- $P$ lies level with $O$, and $S$ on the upright line through $P$;
- $Q$ lies upright above $O$, and $T$ level with $Q$;
- $PT$ is parallel to $OS$;
- $QS$ is parallel to $OT$.

*Move $T$.* The point $S$ is always placed so that the first parallel is right. When is the second one right as well?

:::try golden
Put $O = (0, 0)$, $P = (1, 0)$, $Q = (0, 1)$, $S = (1, s)$ and $T = (t, 1)$. Which $t$ are possible?
+++ A hint
Write down the slopes of the four lines $OS$, $PT$, $OT$ and $QS$.
+++ Ours
We have $t \ne 0$, as $T$ is not $Q$, and $t \ne 1$, as otherwise $PT$ would be upright and $OS$ is not. The slopes are $s$ for $OS$ and $\frac1{t-1}$ for $PT$, then $\frac1t$ for $OT$ and $s - 1$ for $QS$. So we need
$$s(t - 1) = 1, \qquad t(s - 1) = 1 .$$
The two equations say $st = 1 + s$ and $st = 1 + t$. So $s = t$, and then $t^2 = t + 1$. So $t = \frac{1 + \sqrt5}2$ or $t = \frac{1 - \sqrt5}2$.
:::

If all nine points had fractions as coordinates, then the coordinates with $O$, $P$, $Q$ and the horizon at their places would be fractions as well, as one gets them by calculation. But $\sqrt5$ is no fraction. *So this figure cannot be drawn on squared paper, however fine.* Nobody has spoken of lengths, and nobody of pentagons. But the number that belongs to the regular pentagon is there.

Count in this figure, with the horizon as the ninth line. Each of the nine points lies on at least three of the lines. So whichever one leaves for the end, it cannot be put there by choice.

It is the figure of Micha Perles, from the sixties. If one brings the line of the four far points onto the paper, one can put the points so that they are corners and crossings of the diagonals of a regular pentagon, with its centre. That nine is the smallest possible number [was proved by József Solymosi in 2024](https://arxiv.org/abs/2408.09370): a figure with at most eight points that can be drawn at all can be drawn with fractions.

:::try root
Describe a figure of finitely many points and lines that can be drawn on paper, and in every drawing of which the number $\sqrt2$ or $-\sqrt2$ is hidden. Then describe one that looks harmless but cannot be drawn on paper at all.
+++ A hint
Use the constructions for sum and product. What happens if you demand that two results are the same point?
+++ Ours
Begin with four points and draw the number $2$ as $1 + 1$. Take a further point $x$ on the first axis, and draw the product $x \cdot x$. Now demand that the result is the point $2$. All this only says which points lie on which lines. In every drawing $x^2 = 2$ is true in the coordinates that belong to the four points.

For the second figure draw $x \cdot x$ and then $x \cdot x + 1$, and demand that the result is the point $0$. There is no such number on paper, as no square is negative. With complex numbers as coordinates the figure exists.
:::

So each equation with whole numbers can be told as a figure of points and lines. Whoever can decide about figures can decide about equations.

:::try everything
Explain: if there were a method that finds out for each such figure whether it can be drawn with fractions, then there would be a method that finds out for each equation with whole coefficients, in several unknowns, whether it can be solved in fractions.
+++ A hint
What could go wrong if some points of the figure fall together?
+++ Ours
Write the equation as a list of steps, each a sum or a product of two numbers that one has already, beginning with $0$, $1$ and the unknowns. At the end two results are to be the same. Turn each step into the construction with the ruler. A solution in fractions gives a drawing with fractions, and a drawing with fractions gives a solution.

One has to be careful in two places. The unknowns must be real numbers: so demand in the figure that no unknown lies on the line that plays the horizon. Without this $x = x + 1$ would have a drawing, with $x$ at the point "infinity". And no step may break down if points fall together, for example if an unknown is $0$. Look at the steps: each line joins a point of the first line to $U$, or a point that is not on the horizon to one on it. These two are always different. So each step gives the right number in all cases. But two names may then stand for the same point.
:::

That these two questions are equally hard [was shown by Bernd Sturmfels in 1987](https://doi.org/10.1090/S0273-0979-1987-15532-7). So a sheet of paper with points and lines is not a simple thing at all.

:::read R:dev.geo.infinity.frames.boat-in-the-painting | Four points, and everything else is determined
:::

:::answer 2
Answer a third time. **What survives when only straight lines are kept?** Where do the numbers come from if nobody has measured?
:::

# Send a line away
@ What can you see better from infinitely far?

Draw some lines, each two of which cross, and no three in one point. They cut the sheet into fields. Some of the fields are triangles. How many at least?

First we must agree on how to count. A field that runs out of the sheet on one side comes in again on the opposite side, through infinity. We count it as one field, cut by the horizon.

:::try fields
Each two of $n$ lines cross, and no three in one point. How many fields are there on paper? How many are there if one counts through infinity?
+++ A hint
Add one line after the other. How many fields does the new line cut in two?
+++ Ours
The line number $k$ crosses the $k - 1$ others, in different points. On paper these points cut it into $k$ pieces, and each piece cuts one field in two. So $n$ lines make
$$1 + (1 + 2 + \dots + n) = 1 + \frac{n(n+1)}2$$
fields. Through infinity the line is a ring. So the $k - 1$ points cut it only into $k - 1$ pieces. But the first line, which meets nobody, does not cut anything in two: one comes round it through infinity. So for $n \ge 1$ there are
$$1 + (1 + 2 + \dots + (n-1)) = 1 + \frac{n(n-1)}2$$
fields. That is $n$ fewer. Indeed on paper $2n$ fields are endless, and through infinity they are joined in pairs.
:::

With lines alone one may change the picture as one likes, as long as lines remain lines. So let us use this freedom. *Choose a line and send it to infinity.* Everything that touched it now reaches out without end.

:::piece triangles
:::

*Choose a line.* The dark fields are triangles that had a side on the line you have sent away. They have only two sides left that one can see.

:::law Three triangles at each line
Let $n \ge 4$ lines be given, each two of which cross, no three in one point. Count the fields through infinity. Then each line is a side of at least three triangles. So there are at least $n$ triangles among the fields.
:::

:::try three
Prove it.
+++ A hint
Send the line to infinity. Now look at all crossings of the other lines, and at the outermost of them.
+++ Another hint
Put a rubber band round all crossings. What is behind a corner of the band?
+++ Ours
Send the line $\ell$ to infinity. There remain at least three lines, each two of which cross on the paper, and no three in one point. So not all crossings lie on one line. Put a rubber band round all of them. It has at least three corners.

Let $P$ be a corner of the band, and $g$ and $h$ the two lines that cross there. All other crossings on $g$ lie on one side of $P$, for otherwise $P$ would lie between two crossings and would be no corner. So the other half of $g$, behind $P$, has no crossing. The same is true for $h$. Look at the angle between these two empty halves. If another line came into it, it would have to cross one of its two sides, since a whole line does not fit into an angle that is smaller than a half turn. But there are no crossings on the sides. So the whole angle is one field, and its sides are $g$, $h$ and $\ell$. It was a triangle.

For each corner we get another one. So each of the $n$ lines is a side of at least three triangles. Each triangle has three sides. So there are at least $\frac{3n}3 = n$ of them.
:::

Friedrich Levi proved it in 1926. Try to do it without sending the line away. One would have to look at cases: does the triangle lie on this side or on that one, is it cut by the edge of the sheet? From infinity there is only one case, and a rubber band.

On paper, where a triangle that runs out of the sheet does not count, there are at least $n - 2$. Samuel Roberts wrote this in 1889, but a correct proof came only in 1979, by Robert Shannon.

:::try atmost
Show that on paper there are at most $\frac{n(n-2)}3$ triangles among the fields, if $n \ge 4$.
+++ A hint
How many pieces between neighbouring crossings does a line have? Can such a piece be a side of two triangles?
+++ Ours
On each line there are $n - 1$ crossings, so $n - 2$ pieces between neighbours.

Let a piece from $P$ to $Q$ be a side of two triangles, one on each side. Through $P$ goes only one other line, and through $Q$ too. The two triangles have their other sides on these two lines. So the two lines would meet on both sides of the piece. That is impossible. So each piece belongs to at most one triangle.

So three times the number of triangles is at most $n(n - 2)$.
:::

Through infinity each line has one piece more, and there can be a few more triangles. There are at most $\frac{n(n-1)}3$. The proof needs one more thought. If two triangles shared a piece, their sides would lie on the same three lines: the line of the piece and the two others through its ends. Three lines alone make four fields through infinity, and two of these share each piece. But a fourth line runs through three of the four, so through at least one of the two. So again each piece belongs to at most one triangle. For six lines this would be $10$ triangles, and each line would have a triangle at each of its five pieces. Is there such a picture?

:::try ten
Find six lines with ten triangles.
+++ A hint
A line on the sheet is what one sees of a plane through the eye. So look for six planes through one point that lie as evenly as possible.
+++ Another hint
Which solid has twelve corners, in six opposite pairs?
+++ Ours
Take the solid with twenty equal triangles and twelve corners. Each pair of opposite corners gives a direction, and through the centre we put the plane that is at right angles to it. That makes six planes.

They cut a ball round the centre along six great circles. No three circles meet in one point, for no three of the six directions lie in one plane. The five circles that belong to the neighbours of a corner pass round it at the same distance, and the sixth one is far away. So round each of the twelve corners lies a field with five equal sides. Likewise three circles pass round the middle of each of the twenty triangles, at about $11$ degrees from it. The other three pass at about $53$ degrees, and the corners of the field are only about $21$ degrees away. So there lies a field with three sides. That is $12 + 20 = 32$ fields.

Now look from the centre onto a sheet of paper. Each plane is seen as a line, and two opposite fields of the ball are seen as one field through infinity. So six lines are left with $16$ fields: $6$ have five sides, and $10$ are triangles. By the count above $1 + \frac{6 \cdot 5}2 = 16$, so none is missing.
:::

*Choose "Six special lines" above, and send one after the other away.* On the ball everybody sees that the ten triangles are equal. On the sheet they look quite different, some are thin, and some are cut in two by the horizon. But for the ruler they are all the same.

And what about the order of points? If one sends a line away, a point between two others need not stay there.

:::try between
Show that for three points on a line each of them can be made the middle one, by a change of the picture that takes lines to lines. But if four points are given in the order $A, B, C, D$, then the pair $A, C$ always separates the pair $B, D$. What does "separate" have to mean for this to be true?
+++ A hint
Look at $x \mapsto \frac1{x - c}$ for different $c$. What happens to the line?
+++ Ours
On the line let the picture be changed by $x \mapsto \frac1{x-c}$. In the plane this is done for example by $(x, y) \mapsto \bigl(\frac1{x-c}, \frac y{x-c}\bigr)$, which takes lines to lines and sends the upright line at $c$ away. Let $A < B < C$, and choose $c$ between $A$ and $B$. Then $A$ becomes negative, and $B$ and $C$ become positive, with $B$ now farther out than $C$. So $C$ is in the middle. With $c$ between $B$ and $C$ it is $A$.

Close the line to a ring by its point at infinity. If $x$ runs to the right from $c$, then $\frac1{x - c}$ comes down from infinity to $0$, arrives there when $x$ is at infinity, goes on to negative numbers, and is at infinity again when $x$ comes back to $c$. So the change runs once round the ring, only in the other sense. So the order *on the ring* is kept. Two points $A$ and $C$ cut the ring into two arcs, and $B$ and $D$ lie on different ones. That is what "separate" means, and it remains true.

Here we mean by a change what a photograph does, and the photograph of a photograph. On the line this is always $x \mapsto \frac{\alpha x + \beta}{\gamma x + \delta}$ with $\alpha\delta \ne \beta\gamma$. For $\gamma \ne 0$ it is a shift, then $\frac1x$, then a stretching, perhaps with a reflection, and a shift again. They all keep the order on the ring, or turn its sense round.
:::

So "between" is lost for three points, but for four something of it is kept. With complex numbers as coordinates a line is no ring any more, and two points do not cut it into two parts.

# Your turn
@ What can you do with a ruler alone?

Four problems: two sheets, a floor and a star.

:::try cubic
**All on one curve.** Draw the curve $y = x^3$ and write at each of its points the number $x$. Show that three different numbers $a$, $b$, $c$ stand on one line exactly if $a + b + c = 0$.
+++ A hint
Calculate the slope from $a$ to $b$ and from $b$ to $c$.
+++ Ours
The slope from $a$ to $b$ is $\frac{b^3 - a^3}{b - a} = a^2 + ab + b^2$. The one from $b$ to $c$ is $b^2 + bc + c^2$. The three points lie on one line exactly if both are equal, so if
$$a^2 + ab - bc - c^2 = (a - c)(a + b + c) = 0 .$$
As $a \ne c$, this means $a + b + c = 0$.
:::

:::try doctor
**The sheet of the doctor.** A doctor divides the weight $w$ by the square of the height $h$. Find a sheet with *three straight scales* on which $w$, $h$ and $b = \frac w{h^2}$ stand on one line.
+++ A hint
Put $w$ upwards on one upright line and $b$ downwards on another, and the scale for $h$ straight between their zeros.
+++ Ours
Put $w$ at $(0, w)$ and $b$ at $(1, -b)$. The line through these points crosses the level axis at the place $t$ with $(1-t)w - tb = 0$. So $w = b \cdot \frac t{1-t}$. We want $\frac{t}{1-t} = h^2$, so $t = \frac{h^2}{1 + h^2}$. Write the number $h$ at this place. The three scales look like a letter N or Z.

If the numbers for $w$ are much larger than those for $b$, one uses different units on the two sides. Then only the places for $h$ change.
:::

:::try tiles
**A tiled floor.** In a photograph one sees one square tile of a floor, its four corners $A$, $B$, $C$, $D$ in this order, and no two sides look parallel. With a ruler alone draw the two lines that divide the tile into four equal squares. Then draw the next tile beyond the side $BC$.
+++ A hint
Where is the middle of the tile? Where do the sides meet in the picture?
+++ Another hint
In the world the line from $A$ through the middle of $BC$ goes on. Where does it meet the line $DC$?
+++ Ours
The diagonals $AC$ and $BD$ cross in the picture of the middle $M$. The sides $AB$ and $DC$ meet in the picture in a point $X$, which shows their common direction, and $BC$ and $AD$ in a point $Y$. The lines $MX$ and $MY$ show the parallels to the sides through the middle. They divide the tile into four squares.

The line $MX$ crosses $BC$ in $N$, the picture of the middle of $BC$. In the world the line from $A$ through the middle of $BC$ meets the line $DC$ at a point $E$ as far beyond $C$ as $D$ is before it, for the triangles at $N$ are alike and of the same size. So draw $AN$ and let it cross $DC$ in $E$. Then $EY$ meets $AB$ in $F$, and $B$, $F$, $E$, $C$ are the corners of the next tile.
:::

:::try star
**Triangles.** What is the largest number of triangles among the fields that four lines can have on paper? And five?
+++ Ours
By the bound it is at most $\frac{4 \cdot 2}3$, so at most $2$, for four lines. Take for example the lines $y = 0$, $x = 0$, $x + y = 4$ and $y = 2x - 2$. The crossings on $y = 0$ are $0$, $1$ and $4$. The triangle with the corners $(1, 0)$, $(4, 0)$, $(2, 2)$ is a field, and so is the one with the corners $(0, 0)$, $(1, 0)$, $(0, -2)$. So it is $2$.

For five lines the bound is $\frac{5 \cdot 3}3 = 5$. Extend the sides of a regular pentagon. That is a star, and its five points are triangles. So it is $5$.
:::

## Still open

*How many triangles can $n$ lines have on paper?* Kobon Fujimura asked this. The bound $\frac{n(n-2)}3$ is reached for some numbers and not for others. For $11$ lines it is $33$. For years one knew drawings with $32$ and did not know whether $33$ is possible. In November 2026 Roman Parpalak and Denis Utkin [announced](https://arxiv.org/abs/2611.03096), after a search by computer, that it is not, even if several lines may go through one point. For general $n$ the answer is not known.

*Can every figure be drawn with fractions if each point lies on exactly three of the lines and each line contains exactly three of the points?* (It must be possible to draw it on paper at all.) Branko Grünbaum thought so. It is known for up to $13$ points. In general it [is open](https://arxiv.org/abs/2408.09370), as far as we could find in January 2027. And whether there is a method that decides for every figure of points and lines if it can be drawn with fractions: by what we have seen this is the question about equations in fractions. In the autumn of 2026 two proofs were announced that there is no such method. They are being examined.

:::answer 3
**What survives when only straight lines are kept?** Answer for the last time. What is lost, and what cannot be lost?
:::

:::ours
**Our answer.** Lengths, angles, and ratios on a line are lost. For three points it is even lost which one lies between the others. What is kept is whether points lie on a line, and what follows from that: a ratio of ratios, and which pairs of points on a line separate each other.

But this holds a lot. Three points on a line can say $ab = c$, or that $x$ solves an equation. Two people in a photograph can be compared. From four points the ruler makes all fractions, with sum and product, and so one can write down equations as figures. Then a figure may force a number on us that nobody has put in, such as $\sqrt5$, or it may be impossible.

And what is lost is a freedom. Because nothing but lines counts, one may bring infinity onto the sheet, or send a line away. So the upright scales get an end, the parallels a meeting point, and a question with many cases becomes a rubber band round some points.

So what survives is arithmetic: what one can add, multiply and divide, starting from nothing but the position of four points. The measuring comes from us. The calculating was already in the lines.
:::

:::found
- A curve that multiplies, and a sieve that leaves the primes
- Sheets on which a ruler solves equations
- The heights of strangers, read from the horizon
- All fractions out of four points, and nothing but the fractions
- A figure of nine points that cannot be drawn on squared paper
- At least three triangles at each line, seen from infinity
:::
