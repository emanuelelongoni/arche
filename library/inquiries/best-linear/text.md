title: A small step
question: What is a derivative, if not a slope?
design: best-linear
needs: slopes of powers, roots, sine and tangent; arrows in the plane and their inner product; linear maps of the plane; areas of polygons and discs; integral of a continuous function; the mean value theorem by name; complex numbers for the picture of the roots; R:dev.ana.linearise.derivative.step-that-vanished; R:dev.ana.linearise.partials.fog-on-the-mountain; R:dev.ana.linearise.symmetric.four-corners
colour: #2b5797
form: chapters

# Under the glass
@ What does a bent sheet look like from very near?

Print squared paper on a sheet of rubber and pull it out of shape. The lines bend, the squares become wide or narrow, and no two of them look alike. Now take a magnifying glass, and look at one place.

:::piece glass
:::

*Move the glass about. Then make it stronger.* The large round picture shows what one sees through it.

:::try tidy
Compare the three sheets. What do you see in the glass when it is strong? Is there a place where it does not happen?
+++ A hint
On the folded sheet, try the crease.
+++ Ours
On the pulled sheet and on the twisted one, the lines in the glass become straighter and straighter, and in the end there is a net of equal parallelograms. At another place it is another net, but again a tidy one.

On the folded sheet the same is true as long as the glass does not touch the crease. On the crease the net has a corner, and no glass is strong enough to make it go away.
:::

A net of equal parallelograms is easy to describe. Two arrows are enough: where a small step to the right goes, and where a small step upwards goes. Every other step is made from these two, so many of the one and so many of the other, and in the glass its image is made of the two images in the same way. A map that does this with steps is called *linear*.

So here is what the glass shows. Let $F$ be the pulling, which takes each place of the paper to a place on the table. Stand at $a$ and make a step $h$. Then

$$F(a + h) = F(a) + L(h) + \text{rest},$$

where $L$ is linear, and the rest is small *even in comparison with the step*: the size of the rest divided by the length of $h$ tends to $0$ as $h$ tends to $0$. This is what the glass makes visible. It enlarges the step to a fixed size, and the rest is enlarged with it and still disappears.

:::law The derivative
If there is a linear map $L$ with this property, it is called the *derivative* of $F$ at $a$. It takes a step $h$ to the step $L(h)$ that $F$ makes of it, up to a rest that is small in comparison with $h$.
:::

:::try only
Could two different linear maps $L$ and $M$ both do it, at the same place?
+++ A hint
Look at $L(h) - M(h)$ for the steps $h = tv$, with a fixed arrow $v$ and smaller and smaller $t$.
+++ Ours
No. The difference $L(h) - M(h)$ is the difference of two rests, so it is small in comparison with $h$. For $h = tv$ with $t > 0$ it is $t\,(L(v) - M(v))$, and compared with the length of $tv$ this is the same number for every $t$. If it tends to $0$, it is $0$. So $L(v) = M(v)$ for each arrow $v$.
:::

:::try arrows
The pulled sheet is $F(x, y) = \left(x + \frac14\sin 2y,\ y + \frac15x^2\right)$. Find the two arrows at the place $(a, b)$, and show that the rest is at most half of the square of the length of the step.
+++ A hint
Make the step $(h, k)$ and sort what comes out. For the sine, Taylor's formula says $\sin(u + v) = \sin u + v\cos u - \frac{v^2}2\sin t$ for some $t$.
+++ Ours
The second part of $F$ changes by $k + \frac25ah + \frac15h^2$. The first part changes by $h + \frac14\left(\sin(2b + 2k) - \sin 2b\right)$, and this is $h + \frac12k\cos2b$ up to at most $\frac14\cdot\frac{(2k)^2}2 = \frac12k^2$.

So the step $(h, k)$ goes to $h\left(1, \frac25a\right) + k\left(\frac12\cos2b, 1\right)$. These are the two arrows, one for each direction. The rest has the parts $\frac12k^2$ at most and $\frac15h^2$, so its length is at most $\frac12k^2 + \frac15h^2 \le \frac12(h^2 + k^2)$. In a step ten times as short it is a hundred times as small.
:::

And where is the slope? If $F$ takes numbers to numbers, a linear map is a multiplication, $L(h) = sh$, and the number $s$ is the slope. So the slope is not the derivative itself. It is the way to write the derivative down when there is only one direction to go.

## A step need not be an arrow

Nothing in the formula asks for a sheet of paper. We need things that one can change by a little, so that changes can be added and made smaller, and a size for the changes. Here is a step in another world.

:::try percent
A shop sells $n$ jars at the price $p$. It raises the price by $3$ percent, and loses $2$ percent of its sales. By how many percent does the income change? Find the derivative of $np$, and the rest.
+++ Ours
If $n$ changes by $h$ and $p$ by $k$, then $np$ changes by $hp + nk$, and the rest is $hk$. Divided by $np$ this says: *the percentages are added*, and the rest is their product. Here $3 - 2 = 1$ percent, and the rest is $0.03\cdot(-0.02) = -0.0006$. The income grows by $0.94$ percent.

The derivative of the product at the place $(n, p)$ is the map that takes the pair of changes $(h, k)$ to $hp + nk$. It eats two changes and gives one.
:::

If one map follows another, the glass shows one tidy net after the other. So [the derivative of a map after a map is the derivative after the derivative](A:ana.linearise.chain). This is the chain rule, and in this form it is what one would expect.

:::read R:dev.ana.linearise.derivative.step-that-vanished | What takes the place of the slope?
There the step is a table of numbers, and the map squares it. The order of the factors begins to matter.
:::

:::answer 0
A first answer, however rough. **What is a derivative, if not a slope?**
:::

# Round the towers
@ How does a distance change?

You are on a wide plain, and somewhere stands a tower. You make a small step. How much nearer to the tower have you come? That depends on the direction. A step straight to it counts fully, a step straight away counts fully with the other sign, and a step to the side counts for nearly nothing.

Let $u$ be the arrow of length $1$ that points from the tower to you.

:::law How a distance changes
Let $r > 0$ be your distance from the tower. After a step $h$ it is $r + u\cdot h$, up to a rest that is never negative, and at most $\frac{|h|^2}r$ if $|h| \le \frac r2$.
:::

:::try tower
Prove it. The number $u\cdot h$ is the length of the shadow of $h$ on the line through the tower and you, with a sign.
+++ A hint
Let the tower be the origin. You were at $ru$, and now you are at $ru + h$. Its shadow on the line has the length $r + u \cdot h$, and beside the line it has at most the length of $h$.
+++ Ours
You are at $ru + h$. No shadow is longer than the arrow itself, so the new distance is at least $u\cdot(ru + h) = r + u\cdot h$. So the rest is not negative.

For the other side let $s = r + u\cdot h$. The part of $h$ beside the line is at most $|h|$ long, so by Pythagoras the new distance is at most $\sqrt{s^2 + |h|^2}$. As $\left(s + \frac{|h|^2}{2s}\right)^2 \ge s^2 + |h|^2$ for $s > 0$, this is at most $s + \frac{|h|^2}{2s}$. If $|h| \le \frac r2$, then $s \ge \frac r2$, and the rest is at most $\frac{|h|^2}r$.
:::

So the derivative of a distance is the shadow on one line. It is a map that takes arrows to numbers, and it is written down by an arrow, $u$. The first half of the theorem will be worth more than it seems: *the rest is never negative*, for no step, short or long.

## A wall that brings back the light

Fix two towers $A$ and $B$ and walk so that the *sum* of the distances stays the same. You walk on an ellipse. Gardeners draw one with two pegs and a string.

:::try whisper
A room has the form of an ellipse. Somebody whispers at $A$. Show that a sound that meets the wall goes on to $B$, wherever it meets the wall.
+++ A hint
Walk along the wall. The sum of the two distances does not change. What does this say about the arrows $u$ and $v$ that point from $A$ and from $B$ to you?
+++ Ours
Let your direction along the wall be $w$. The sum of the distances changes at the rate $u\cdot w + v\cdot w$, and this must be $0$. So the wall is perpendicular to $u + v$.

Two arrows of the same length have a sum that lies in the middle between them. So the line perpendicular to the wall halves the angle between the directions to $A$ and to $B$. This is how sound and light are thrown back: the angle at which they come is the angle at which they go. So what comes from $A$ goes to $B$.

(The sum $u + v$ is $0$ only if you stand between the towers on their straight line, and there is no wall as long as the string is longer than that.)
:::

## Where should they meet?

Three friends live in three houses on the plain and want to meet. Where should they do it, so that their ways together are as short as possible?

:::piece towns
:::

*Pull the full point.* The arrows at the point have the length $1$ and point away from the houses. The thick arrow is their sum.

:::try three
What must be true of the arrows at the best place, if it is not one of the houses? What does this say about the angles, for three houses?
+++ A hint
If the sum $s$ of the arrows is not $0$, in which direction would you go?
+++ Ours
A step $h$ changes the sum of the distances by $s\cdot h$, up to a small rest. For the step $h = -ts$ with a small $t > 0$ this is $-t|s|^2$, and the rest is small in comparison. So the sum becomes smaller, and the place was not the best. So at the best place $s = 0$.

Three arrows of length $1$ with the sum $0$ form a triangle with equal sides when one puts them one behind the other. So they make angles of $120$ degrees with each other: from the best place one sees each two of the houses under an angle of $120$ degrees.
:::

:::law The best place
Let houses be given, and let $P$ be a place that is none of them. Let $s$ be the sum of the arrows of length $1$ that point from the houses to $P$. No place has a smaller sum of distances to the houses than $P$ if and only if $s = 0$.
:::

:::try best
One half is done. Show the other one: if $s = 0$, no place is better, however far away.
+++ A hint
Which half of the theorem on distances holds for long steps too?
+++ Ours
Let $Q$ be any place, and $h$ the step from $P$ to $Q$. For each house the new distance is at least the old one plus $u\cdot h$, for this rest is never negative. Add this up for all houses. The sum of the distances at $Q$ is at least the sum at $P$ plus $s\cdot h$, and $s = 0$.
:::

It holds for any number of houses, and also if one house counts twice because two people live there. One can find the place with a table and strings: bore holes at the houses, tie one string for each house together in a knot, let the strings hang through the holes, and hang equal weights on them. The knot moves until the pulls cancel. Each string pulls with the same strength, in the direction of its hole.

It happens often that the derivative is $0$ at a best place. That one can go back from there, and see that the place *is* the best, is rare. It worked because the rests have a sign.

# What a shift leaves alone
@ What does the shortest way not know?

Somebody calls for help in the water. The lifeguard runs fast on the sand and swims slowly. The straight way is not the fastest one. It pays to run a little farther, and to swim a little less.

:::piece beach
:::

*Find the fastest way.* Here there are four strips: firm sand, soft sand, shallow and deep water. On each strip the speed is another. The points on the borders can be pulled. For each strip the piece shows a number: the cosine of the angle between the way and the border, divided by the speed.

:::try snell
What do you notice about the four numbers when the way is the fastest? Prove it.
+++ A hint
Move one crossing point along its border by a little. Two distances change. How?
+++ Ours
They are equal. Let $X$ be a crossing point, and move it by $t$ along the border. The way before it has the length $r$ and the angle $\alpha$ with the border, the way after it has the angle $\beta$. By the theorem on distances the first length changes by $t\cos\alpha$, and the second one by $-t\cos\beta$, up to small rests. So the time changes by
$$t\left(\frac{\cos\alpha}{v} - \frac{\cos\beta}{w}\right),$$
if $v$ and $w$ are the speeds. On the fastest way this must be $0$ for steps to both sides. So the number of each strip is that of the next one.
:::

Light does the same when it goes from air into water. Its speed there is smaller, and it bends as if it wanted to arrive as soon as possible. In optics the angle is usually measured from the perpendicular, and then the law has a sine in it. It has the name of Willebrord Snellius.

What *is* this number, that runs through all strips and does not change? It has a meaning of its own. Move the goal along the shore by a small $t$, and ask how the *least* time changes. One can keep the whole way up to the last border, and let only the last piece follow. This costs $t\,\frac{\cos\alpha}v$ with the numbers of the last strip. But one can also shift the end of the way from an earlier border on, all of it together. Then the later pieces keep their lengths, and only one piece in the middle is stretched. This costs $t\,\frac{\cos\alpha}v$ with the numbers of *that* strip. The number is the price of moving the goal, and it is the same wherever one pays.

All this rests on one thing: the borders are parallel, so a shift along them changes nothing. Each strip looks the same after the shift.

## A string on a vase

A vase from the potter's wheel looks the same after each turn about its axis. Stretch a string tightly on it from one point to another. Which way does it take?

:::piece vase
:::

*Choose the direction in which the string starts, at the widest place.* The piece calculates the way of a tight string, and shows how far it is from the axis, and at which angle it crosses the horizontal circle.

:::try watch
Start at different angles. Where does the string go? When does it climb over the neck, and when does it come back? Which number stays the same on the way?
+++ A hint
Multiply the distance from the axis by the cosine of the angle.
+++ Ours
The product $r\cos\alpha$ stays the same, where $r$ is the distance from the axis, and $\alpha$ the angle between the string and the horizontal circle. Call it $c$. As the cosine is at most $1$, the string can never come to a place where $r < c$. If the neck is narrower than $c$, the string turns round below it. If it is wider, the string goes over.
:::

:::law The string on a vase
Let a surface arise by turning a smooth curve about an axis that it does not meet. On each smooth way that is the shortest one between its ends, $r\cos\alpha$ is the same at all places.
:::

Now we shall need a step that is neither an arrow nor a pair of numbers. We make a small change to the *whole* string. Each point of the string may be turned about the axis by an angle of its own. So the step is a function, $\eta(s)$, which says how far the point at the length $s$ is turned. Only the ends stay, $\eta(0) = \eta(\ell) = 0$.

Describe the string by two functions: the angle $\theta(s)$ that it has gone round the axis, and the height $m(s)$ measured along the curve of the potter. At a place with the distance $r$ from the axis, a small turn by $d\theta$ is a way of the length $r\,d\theta$, and it is perpendicular to the curve of the potter. So the speed of the point is $\sqrt{r^2\theta'^2 + m'^2}$, and this is $1$ if $s$ is the length along the string. The part along the circle is $\cos\alpha = r\theta'$.

:::try eta
Turn the point at $s$ by $\varepsilon\,\eta(s)$, for a smooth function $\eta$. Show that the length of the string changes by
$$\varepsilon\int_0^\ell r^2\theta'\,\eta'\,ds ,$$
up to a rest that is small in comparison with $\varepsilon$.
+++ A hint
A turn does not change $r$ and $m$. So only $\theta'$ becomes $\theta' + \varepsilon\eta'$ under the root.
+++ Ours
The new speed is $\sqrt{r^2(\theta' + \varepsilon\eta')^2 + m'^2}$. As a function of $\varepsilon$ it has at $\varepsilon = 0$ the value $1$ and the slope $\frac{r^2\theta'\eta'}{1}$. The functions $r$, $\theta'$, $\eta'$ and $m'$ are continuous on a closed interval, so they are bounded, and the root stays away from $0$ for small $\varepsilon$. So by Taylor's formula the rest is at most a constant times $\varepsilon^2$, with one constant for all $s$. Integrate over $s$.
:::

The integral is linear in $\eta$. So here is a derivative again: it takes a function, the step, and gives a number.

:::try constant
On the shortest string this must be $0$ for every $\eta$ with $\eta(0) = \eta(\ell) = 0$. Conclude that $r^2\theta'$ is constant, and prove the theorem.
+++ A hint
Let $g = r^2\theta'$, and let $c$ be its mean over the string. Choose $\eta$ such that $\eta' = g - c$.
+++ Ours
If the integral were not $0$ for some $\eta$, then $\varepsilon$ with the right sign would make the string shorter. So it is $0$.

Let $\eta(s)$ be the integral of $g - c$ from $0$ to $s$. Then $\eta(0) = 0$, and $\eta(\ell) = 0$, because $c$ is the mean of $g$. So this $\eta$ is allowed, and $\int g\,(g - c)\,ds = 0$. Also $\int c\,(g - c)\,ds = 0$. Subtract the two: $\int(g - c)^2\,ds = 0$. A continuous function that is never negative and has the integral $0$ is $0$. So $g = c$ everywhere. And $g = r\cdot r\theta' = r\cos\alpha$.
:::

This is a theorem of Alexis Clairaut. On a cylinder $r$ does not change, so the angle does not change, and the string is a screw line. On a globe it says how far north the shortest way between two towns will go. *Where a shift or a turn changes nothing, a shortest way has something that stays.* Emmy Noether found in 1918 how general this is: where a law of nature comes from a least or resting value and does not change under a shift of time, there is an energy that stays, and so on for each such family of moves.

:::answer 1
**What is a derivative, if not a slope?** It has been a pair of arrows, a shadow, and an integral that eats functions. What do they have in common?
:::

# The peel
@ Why is the slope of the area a length?

The area of a disc is $\pi r^2$, and its slope is $2\pi r$. This is the length of its edge. The volume of a ball is $\frac43\pi r^3$, and the slope is $4\pi r^2$, its surface. For the square with the side $s$ the area is $s^2$, and the slope is $2s$. But the edge has the length $4s$!

:::try square
What went wrong with the square? How must one measure its size, so that the slope of the area is the length of the edge?
+++ A hint
If $s$ grows by a small $t$, how far does each side move outwards?
+++ Ours
If the side grows by $t$, the square grows on both sides, so each of the four sides moves outwards by only $\frac t2$. On each side lies a strip of the width $\frac t2$, and together they have the area $4s\cdot\frac t2 = 2st$.

So measure the square by the distance $d$ from its centre to a side. The area is $4d^2$, and the slope is $8d$, the edge. For the disc $r$ is this distance.
:::

So let us say what we really do. We push the edge outwards. For a polygon we may push each side by its own amount $t_i$, and the change of the area is
$$\ell_1t_1 + \ell_2t_2 + \dots + \ell_nt_n ,$$
up to a small rest, if the $\ell_i$ are the lengths of the sides. Again it is linear in the step, and the step is the list of pushes. *If all are pushed by the same amount, the edge itself is the derivative of the area.*

:::piece peel
:::

:::try corners
Put a peel of the thickness $t$ round a polygon without dents: all points of the plane that are at most $t$ away from it. Show that the whole has the area
$$A + Lt + \pi t^2 ,$$
where $A$ is the area and $L$ the length of the edge.
+++ A hint
On each side lies a rectangle. What remains at the corners?
+++ Ours
On the side $\ell_i$ stands a rectangle with the area $\ell_it$. Together they give $Lt$. At each corner a piece of a disc of radius $t$ remains, between two rectangles. Its angle is by how much one turns when one walks round this corner. On the whole way round one turns once, by $360$ degrees. So the pieces fit together to one full disc.
:::

So for shapes of any form we can say what the length of the edge *is*, without walking along it. It is the slope at which the area grows when one puts on a thin peel.

## Which shape has the thinnest peel?

Among all shapes with the area $A$, which has the shortest edge? Everybody guesses the disc. Our point of view gives a proof, and it begins with bricks.

If $K$ and $M$ are two shapes, let $K + M$ be the set of all points $k + m$ with $k$ in $K$ and $m$ in $M$. If $M$ is a disc of radius $t$ round the origin, then $K + M$ is $K$ with a peel of the thickness $t$. If $K$ is a rectangle with the sides $a$ and $b$, and $M$ one with the sides $c$ and $d$, parallel to the first, then $K + M$ is a rectangle with the sides $a + c$ and $b + d$.

:::law Roots of areas (Brunn, Minkowski)
For any two polygons or discs $K$ and $M$ in the plane
$$\sqrt{|K + M|} \ge \sqrt{|K|} + \sqrt{|M|},$$
where $|K|$ is the area of $K$.
:::

:::try bricks
Prove it for two rectangles with parallel sides.
+++ A hint
Square both sides.
+++ Ours
The square of the left side is $(a + c)(b + d) = ab + cd + ad + bc$. The square of the right side is $ab + cd + 2\sqrt{abcd}$. And $ad + bc \ge 2\sqrt{ad\cdot bc}$, because $(\sqrt{ad} - \sqrt{bc})^2 \ge 0$.
:::

:::try wall
Now let $K$ and $M$ each consist of finitely many such bricks, which have at most points of their edges in common. Prove it by going back to fewer bricks.
+++ A hint
If $K$ has at least two bricks, some line parallel to a side separates two of them. It cuts $K$ into two parts. Where would you like the same line to cut $M$?
+++ Another hint
You may shift $M$. That shifts $K + M$ and changes no area. So let the line cut both into parts in the *same proportion*. What do you know about the sums of the parts on the two sides?
+++ Ours
We go down with the number of bricks in both shapes together. For one and one it is done. Otherwise let $K$ have at least two, or change the names. Two bricks of $K$ are separated by a line parallel to a side of them, say an upright one. It cuts $K$ into a left part $K_1$ and a right part $K_2$. Each has fewer bricks than $K$, for one of the two bricks lies wholly on the other side, and a brick that is cut counts once on each side. Let $|K_1| = p\,|K|$ and $|K_2| = q\,|K|$, with $p + q = 1$. Both are not $0$.

Shift $M$ to the left or right until the line cuts it in the same proportion, $|M_1| = p\,|M|$ and $|M_2| = q\,|M|$. The parts of $M$ have no more bricks than $M$. Take the line as the axis $x = 0$. Then $K_1 + M_1$ lies to the left of it and $K_2 + M_2$ to the right, so they have no area in common. Both lie in $K + M$. So
$$|K + M| \ge |K_1 + M_1| + |K_2 + M_2| .$$
Each pair has fewer bricks together than $K$ and $M$. So the first area is at least
$$\left(\sqrt{p\,|K|} + \sqrt{p\,|M|}\right)^2 = p\left(\sqrt{|K|} + \sqrt{|M|}\right)^2 ,$$
and the second one is at least $q$ times the same square. As $p + q = 1$, the sum is at least the square itself.
:::

A polygon or a disc can be filled with bricks from within, so well that the missing area is as small as one likes. If $K'$ and $M'$ are such fillings, then $K' + M'$ lies in $K + M$, so $\sqrt{|K + M|} \ge \sqrt{|K'|} + \sqrt{|M'|}$, and the right side comes as near to $\sqrt{|K|} + \sqrt{|M|}$ as one likes. So the theorem holds. [It holds for all sets that have a volume](A:ana.lebesgue.brunn-minkowski), in every dimension, with the root that belongs to the dimension.

:::try fence
Let $K$ be a polygon without dents, with the area $A$ and an edge of the length $L$. Show that $L^2 \ge 4\pi A$. A disc has $L^2 = 4\pi A$.
+++ A hint
Let $M$ be the disc of radius $t$, and compare the two sides for very small $t$.
+++ Ours
The area of $K + M$ is $A + Lt + \pi t^2$. By the theorem it is at least $\left(\sqrt A + \sqrt\pi\,t\right)^2 = A + 2\sqrt{\pi A}\,t + \pi t^2$. So $Lt \ge 2\sqrt{\pi A}\,t$, and $L \ge 2\sqrt{\pi A}$.
:::

So no polygon does better than the disc. The inequality between areas was easy, and *its derivative* was the theorem about lengths.

# Backwards
@ How far does the cause move when the effect moves a little?

Choose twenty numbers, $1, 2, 3, \dots, 20$, and multiply out:
$$(x - 1)(x - 2)\cdots(x - 20) = x^{20} - 210\,x^{19} + 20615\,x^{18} - \cdots$$
Give the result to a computer, and let it find the twenty zeros. It should give back what you have chosen. James Wilkinson wrote about this polynomial in 1963, and many years later he called what he had found the most traumatic experience of his life with calculations. Take the number $-210$, and change it by less than one part in a billion.

:::piece wilkinson
:::

*Make the change larger, step by step.* The circles stand at the numbers $1$ to $20$. The full points are the zeros after the change, in the plane of the complex numbers.

A change in the tenth digit of one coefficient, and the zeros are torn from their places! It looks like a disaster of the computer, but the computer has done nothing wrong. Our tool can tell what happens.

The map that we know goes from the zeros to the coefficients. We ask for the way back.

:::try rootmove
Let $p$ be a polynomial, and $r$ a real zero of it with $p'(r) \ne 0$. Add a small multiple $\delta q$ of another polynomial $q$. Where does the zero go? Find the step first, without asking whether it is allowed.
+++ A hint
Let the zero go to $r + h$, and keep only what is linear in the small numbers $h$ and $\delta$.
+++ Ours
We need $p(r + h) + \delta q(r + h) = 0$. As $p(r) = 0$, this is $p'(r)\,h + \delta\,q(r) = 0$ up to small rests, so
$$h = -\frac{q(r)}{p'(r)}\,\delta .$$
:::

:::law How a zero moves
Let $p$ and $q$ be polynomials with real coefficients, and $r$ a real zero of $p$ with $p'(r) \ne 0$. There is an interval round $r$ such that for each small enough $\delta$ the polynomial $p + \delta q$ has exactly one zero in it. This zero is $r - \frac{q(r)}{p'(r)}\,\delta$, up to a rest that is small in comparison with $\delta$.
:::

:::try sign
Prove it, with the help of a change of sign.
+++ A hint
Let $c = -\frac{q(r)}{p'(r)}$, and let $\varepsilon > 0$. Look at the signs of $p + \delta q$ at $r + (c - \varepsilon)\delta$ and at $r + (c + \varepsilon)\delta$.
+++ Ours
Change the signs of both polynomials if necessary, so that $p'(r) > 0$. On some interval $I$ round $r$ we have $p' \ge m > 0$. The slope of $\delta q$ is smaller than $m$ on $I$ for small $\delta$. So $p + \delta q$ grows on $I$, and has at most one zero there.

For $h = (c \pm \varepsilon)\delta$ the value of $p + \delta q$ at $r + h$ is $p'(r)h + \delta q(r) = \pm\varepsilon\,p'(r)\,\delta$, up to a rest that is small in comparison with $\delta$. So if $\delta \ne 0$ is small enough, the two values have different signs. So there is a zero between the two places. Its distance from $r + c\delta$ is less than $\varepsilon|\delta|$. As $\varepsilon$ was any positive number, the rest is small in comparison with $\delta$.
:::

Now put in the numbers. Here $q = x^{19}$, and $p'(r)$ is the product of all differences $r - k$ with the other zeros $k$. For $r = 1$ the speed $\frac{q(r)}{p'(r)}$ is $\frac1{19!}$ in size, so this zero does not move at all as far as anybody can see. For $r = 16$ it is $\frac{16^{19}}{15!\cdot4!}$, and this is more than $2\,400\,000\,000$. So a change of one ten-millionth would send the zero $16$ more than $200$ units away, if the straight step were still right at such a distance. It is not, but the warning is.

:::try who
Which of the zeros $1, \dots, 20$ are in danger, and why? What would be better: numbers that lie close to each other, or far apart?
+++ Ours
The speed is $\frac{r^{19}}{(r - 1)!\,(20 - r)!}$. The factorials below are smallest for the zeros in the middle, and the power above is largest for the large ones. The worst is $16$. The speeds of $13$ to $19$ are all above $300$ million, and those of $1$ to $3$ are below $0.00001$.

The product of the differences stands below. So each zero that lies near makes the speed larger. The larger the differences, the calmer the zeros, compared with the size of $q$ there.
:::

## When the way back is cut off

The whole map takes the list of zeros $(r_1, \dots, r_n)$ to the polynomial $(x - r_1)\cdots(x - r_n)$. Move each zero by a step $h_i$. The product changes by
$$-h_1P_1 - h_2P_2 - \dots - h_nP_n, \qquad P_i = \prod_{j \ne i}(x - r_j),$$
up to a small rest: in each term one factor has been replaced by its change. So this is the derivative. It takes a list of $n$ steps to a polynomial of degree at most $n - 1$.

:::try collide
Show that this linear map can be undone if and only if the zeros $r_1, \dots, r_n$ are all different.
+++ A hint
If they are different, look at the values at $r_1, r_2, \dots, r_n$. If two of them are equal, compare two of the $P_i$.
+++ Ours
Let the zeros be different, and let $\sum h_iP_i = 0$. At $x = r_i$ all the products but $P_i$ are $0$, and $P_i(r_i) \ne 0$. So $h_i = 0$ for each $i$. The linear map loses nothing. And as both sides have $n$ dimensions, it reaches everything.

If $r_1 = r_2$, then $P_1 = P_2$. So the steps $h_1 = 1$, $h_2 = -1$, and $0$ for the others give the change $0$. The map loses something and cannot be undone.
:::

This is the pattern in general. If the derivative at a place can be undone, then [near this place the map itself can be undone](A:ana.contract.inverse-function), if its derivative depends continuously on the place, and the derivative of the way back is the derivative undone. If it cannot be undone, the way back can be infinitely steep. For $x^2 - \delta$ both zeros are $0$ at first. They go to $\pm\sqrt\delta$. A change of one part in a million moves them by one part in a thousand, and near $0$ their speed is beyond every bound. This is how two real zeros come together and leave the line, as you saw it happen to the zeros near $15$.

# Only turned
@ What does the whole know of its parts?

We have looked through the glass at one place. Suppose now that we know the derivative at *every* place. How much do we know of the map?

If two maps have the same derivative everywhere on a sheet in one piece, [they differ by a shift](A:ana.linearise.antiderivatives). So the derivatives know everything but the place where one begins. Let us see what this is good for.

Imagine a sheet that is pulled so that in the glass nothing is ever stretched. Every small square is again a square of the same size, moved and turned, or turned over. At one place it may be turned by a little, at another by more. That is a lot of freedom, one should think. A river does not turn everywhere by the same angle.

:::law Turned everywhere, turned by the same
Let $F$ map an open disc of the plane to the plane, with continuous second derivatives. If the derivative at each place keeps the length of every step, then $F$ keeps all distances: $F$ is a shift after a turn, or after a turn and a reflection.
:::

Let $F_1(x)$ be the arrow to which the derivative at $x$ takes a unit step to the right, and $F_2(x)$ the one for a step upwards. That lengths are kept says that these two arrows have the length $1$ and are perpendicular:
$$F_i\cdot F_j = 1 \text{ if } i = j, \qquad F_i\cdot F_j = 0 \text{ if } i \ne j .$$
We want to show that they do not depend on $x$.

:::try letters
Let $F_{ik}$ be the derivative of $F_i$ in the direction $k$, and write $c(i, k\,|\,j) = F_{ik}\cdot F_j$. There are two rules for these numbers. What happens if one exchanges $i$ and $k$? What if one exchanges $i$ and $j$? Use them in turn to show that all these numbers are $0$.
+++ A hint
The second derivatives do not depend on the order. And the derivative of the constant $F_i\cdot F_j$ in the direction $k$ is $0$.
+++ Another hint
Begin with $c(i, k\,|\,j)$ and use the two rules alternately, three times each. Where are you then?
+++ Ours
[First here, then there gives the same as first there, then here](A:ana.linearise.symmetric): $F_{ik} = F_{ki}$, so $c(i, k\,|\,j) = c(k, i\,|\,j)$. And $0 = F_{ik}\cdot F_j + F_i\cdot F_{jk}$, so $c(i, k\,|\,j) = -c(j, k\,|\,i)$.

So
$$\begin{aligned} c(i, k\,|\,j) &= -c(j, k\,|\,i) = -c(k, j\,|\,i)\\ &= c(i, j\,|\,k) = c(j, i\,|\,k)\\ &= -c(k, i\,|\,j) = -c(i, k\,|\,j) .\end{aligned}$$
A number that is its own negative is $0$. So $F_{ik}$ is perpendicular to $F_1$ and to $F_2$. Two perpendicular arrows of length $1$ leave no other direction in the plane, so $F_{ik} = 0$. So $F_1$ and $F_2$ do not change. The derivative is the same linear map $L$ everywhere, and $F(x) = F(a) + L(x - a)$. As $L$ keeps the lengths, $F$ keeps the distances.
:::

Two signs that do not go together, and all freedom is gone. *What is only turned in each small part is only turned as a whole.* The proof holds in space and in every dimension, word for word.

## Fold it

And yet you can take a sheet of paper, stretch it nowhere, and make something small out of it. You fold it.

:::try zigzag
Let $z$ be the zigzag function with the slope $1$ and $-1$ in turn, on pieces of the length $\frac1n$, with values between $0$ and $\frac1n$. Take the unit square, and let $F(x, y) = (z(x), z(y))$. What is the derivative of $F$? How large is the image?
+++ Ours
Away from the creases the derivative takes the step $(h, k)$ to $(\pm h, \pm k)$. So it keeps all lengths. But the whole sheet has become a small square with the side $\frac1n$, and in it lie $n^2$ layers. This is how one folds a map of a town.
:::

So the theorem breaks, although the derivative is missing only on finitely many lines. In the proof we have differentiated the arrows $F_1$ and $F_2$, and on the crease they jump. *Nearly everywhere* was not enough. A small set of bad places can carry the whole change.

:::read R:dev.ana.linearise.symmetric.four-corners | Does it matter in which direction one differentiates first?
Why the order does not matter where the derivative itself has a derivative, seen at the four corners of a small parallelogram. And a function for which it does matter at one point.
:::

:::answer 2
**What is a derivative, if not a slope?** You have gone back from the effect to the cause, and from the small parts to the whole. What does the derivative know, and when does it lose something?
:::

# Sand on a plate
@ What happens where there is no derivative?

Cut a plate out of cardboard in any form. Lay it on a glass and let dry sand trickle on it until nothing more stays. The heap has slopes that are equally steep everywhere, and it has sharp ridges.

:::piece sand
:::

*Pull the point about on the plate.* The lines join places of equal height, and the ridges are drawn thick.

If the sand slides on slopes that are steeper than $45$ degrees, the height of the heap over a place is its distance from the edge of the plate: as much as possible, but nowhere more than the slope allows. So let $d(P)$ be the distance from $P$ to the nearest point of the edge. How does it change with a small step?

That seems hard. If you move, the nearest point of the edge moves too, and who knows how.

:::law Whoever moves least does not matter
Let $E$ be a bounded closed set of points, not empty, and let $P$ be a place outside it. Let $d$ be the distance to the nearest point of $E$. If $P$ has only one nearest point $N$ in $E$, then $d(P + h) = d(P) + u\cdot h$ up to a small rest, where $u$ is the arrow of length $1$ that points from $N$ to $P$.
:::

So one may calculate as if $N$ stood still.

:::try envelope
Prove it. One half is easy, for you may simply keep $N$. For the other half use that the rest in the theorem on distances is never negative.
+++ A hint
Let $N_h$ be a nearest point for $P + h$. What does the theorem on distances say about the tower $N_h$ and the step from $P$ to $P + h$?
+++ Another hint
Why does $N_h$ tend to $N$ if $h$ tends to $0$?
+++ Ours
*At most.* The point $N$ is still there, so $d(P + h) \le |P + h - N|$, and this is $d(P) + u\cdot h$ up to a small rest.

*At least.* Let $u_h$ be the arrow of length $1$ from $N_h$ to $P$. As the rest is never negative, $d(P + h) = |P + h - N_h| \ge |P - N_h| + u_h\cdot h \ge d(P) + u_h\cdot h$.

*Why both are close.* We have $|P - N_h| \le |P + h - N_h| + |h| = d(P + h) + |h| \le d(P) + 2|h|$. If the points $N_h$ did not tend to $N$ as $h \to 0$, then for some sequence of steps they would stay away from $N$. A part of this sequence would converge to a point $N'$ of the bounded closed set $E$, with $N' \ne N$ and $|P - N'| \le d(P)$. That would be a second nearest point. So $N_h \to N$, and $u_h \to u$. So $u_h\cdot h$ differs from $u\cdot h$ by a small rest.
:::

You have met this before. When the goal of the lifeguard moved, only the last piece of the way was charged, although the whole fastest way changed. It is the same reason. *Near a best choice a small change of the choice costs nothing in the first order.* So the derivative of a best value sees only what is pushed from outside. In economics this is called the envelope theorem.

## On the ridge

:::try ridge
What if $P$ has two nearest points on the edge, $N$ and $M$? Look at the change of $d$ for steps in different directions.
+++ A hint
For both points $d(P + h)$ is at most the new distance.
+++ Ours
Let $u$ and $v$ be the arrows from $N$ and from $M$ to $P$. Then $d(P + h)$ is at most $d(P) + u\cdot h$ and at most $d(P) + v\cdot h$, up to small rests. So the change is at most the *smaller* of the two shadows.

Suppose that there were a linear map $L$ as a derivative. Then $L(h) \le u\cdot h$ for all arrows $h$, also for $-h$, and so $L(h) = u\cdot h$. In the same way $L(h) = v\cdot h$. But $u \ne v$. So there is no derivative on the ridge.
:::

So the places without a derivative are not a defect of the heap. They are where two reasons are equally strong. The same happens in the plain with the houses. The sum of the distances has a derivative except at the houses themselves. For there one of the distances is $|h|$, the length of the step, and this is not linear: it is the same for $h$ and for $-h$.

:::try attown
Three houses again. When is one of the houses itself the best meeting place? Answer with an angle.
+++ A hint
Make a step $h$ away from the house $A$. The distance to $A$ grows by $|h|$. What happens to the other two?
+++ Ours
Let $v$ and $w$ be the arrows of length $1$ that point from the other two houses to $A$. After the step $h$ the sum has changed by $|h| + (v + w)\cdot h$, up to a rest that is not negative. The worst step goes against $v + w$, and there this is $|h|\,(1 - |v + w|)$.

If $|v + w| \le 1$, nothing is gained by any step, so $A$ is the best place. If $|v + w| > 1$, a small step against $v + w$ is better. Two arrows of length $1$ have a sum of length $1$ exactly if they make an angle of $120$ degrees, and a shorter one if the angle is larger. So $A$ is the best place exactly if the triangle has at $A$ an angle of at least $120$ degrees.
:::

So together with the law of the best place, every triangle of houses has its answer. Where there is no derivative one can still compare steps. The change was $|h| + (v + w)\cdot h$: it is not linear, but for a step twice as long in the same direction it is twice as large.

How many places without a derivative can there be? The ridges on the plate look thin. Hans Rademacher proved that a function whose values at any two places differ by at most a fixed multiple of their distance [has a derivative at all places, except for a set without area](https://en.wikipedia.org/wiki/Rademacher%27s_theorem).

# Your turn
@ Which step, and what is linear in it?

:::try rods
**Four rods.** Four rods of given lengths are joined at their ends to a quadrilateral that can still move. In which position is its area largest? You may suppose that there is such a position, and that it has no dents and no straight corner.
+++ A hint
Draw a diagonal $e$. It cuts the quadrilateral into two triangles. Let $\alpha$ and $\gamma$ be the angles opposite to $e$. How do they change if $e$ grows a little?
+++ Another hint
From $e^2 = a^2 + b^2 - 2ab\cos\alpha$ one gets $2e\,de = 2ab\sin\alpha\,d\alpha$.
+++ Ours
The area is $\frac12ab\sin\alpha + \frac12cd\sin\gamma$. If $e$ changes by $h$, then $\alpha$ changes by $\frac{e\,h}{ab\sin\alpha}$ and $\gamma$ by $\frac{e\,h}{cd\sin\gamma}$, up to small rests. So the area changes by
$$\tfrac12ab\cos\alpha\cdot\frac{e\,h}{ab\sin\alpha} + \tfrac12cd\cos\gamma\cdot\frac{e\,h}{cd\sin\gamma} = \frac{e\,h}2\left(\frac{\cos\alpha}{\sin\alpha} + \frac{\cos\gamma}{\sin\gamma}\right) = \frac{e\,h}2\cdot\frac{\sin(\alpha + \gamma)}{\sin\alpha\sin\gamma} .$$
In the best position this is $0$, so $\alpha + \gamma = 180$ degrees. So opposite angles add up to $180$ degrees, and the four corners lie on one circle.
:::

:::try height
**How far from the tree?** You measure the height of a tree from the distance $d$ on the ground and the angle $\alpha$ under which you see the top, $H = d\tan\alpha$. The distance is known exactly, the angle has a small error. How far away should you stand?
+++ A hint
Express the error of $H$ with $H$ and $\alpha$ only. The tree does not grow when you walk.
+++ Ours
A step $k$ of the angle (in radians) changes $H$ by $\frac{d}{\cos^2\alpha}\,k$, up to a small rest. As $d = H\frac{\cos\alpha}{\sin\alpha}$, this is
$$\frac{H}{\sin\alpha\cos\alpha}\,k = \frac{2H}{\sin2\alpha}\,k .$$
It is smallest for $\alpha = 45$ degrees. So stand as far away as the tree is high. An error of one degree, $k \approx 0.0175$, then makes an error of about $3.5$ percent.
:::

:::try stretch
**A function that knows only directions.** Let $f$ be a function on the plane with $f(tx) = t\,f(x)$ for all points $x$ and all numbers $t$. Suppose that it has a derivative at the origin. What can you say about $f$? Give a function with this rule and without a derivative at the origin.
+++ Ours
From $t = 0$ we get $f(0) = 0$. Let $L$ be the derivative at the origin. For a fixed $x$ and small $t > 0$ we have $f(tx) = L(tx)$ up to a rest that is small in comparison with $t$. Divide by $t$: $f(x) - L(x)$ is as small as one likes, so it is $0$. So $f = L$ is linear.

The function $f(x, y) = \frac{x^3}{x^2 + y^2}$ with $f(0, 0) = 0$ has the rule. It is not linear, for its values at $(1, 0)$, $(0, 1)$ and $(1, 1)$ are $1$, $0$ and $\frac12$. So it has no derivative at the origin, though it has a slope along every line through it.
:::

:::try four
**Roads for four villages.** Four villages lie at the corners of a square with the side $1$. The two diagonals as roads connect them all, with the length $2\sqrt2 = 2.828\dots$ Find a shorter net of roads.
+++ A hint
A net may have junctions that are not villages. What must be true at a junction where three roads meet, if no small shift of it makes the net shorter?
+++ Ours
At such a junction the three roads must make angles of $120$ degrees. So let two villages on the left be joined to a junction $P$, and two on the right to a junction $Q$, and join $P$ and $Q$ by a road parallel to the sides, in the middle. The roads from a village to its junction make $60$ degrees with the direction of $PQ$, so each has the length $\frac{1/2}{\sin60°} = \frac1{\sqrt3}$. Seen in the direction of $PQ$, each of them covers $\frac1{2\sqrt3}$. So
$$\frac4{\sqrt3} + 1 - \frac1{\sqrt3} = 1 + \sqrt3 = 2.732\dots$$
At both junctions all angles are $120$ degrees. That no net at all is shorter is another matter, and takes a proof of its own.
:::

## Still open

**Foam.** Cut the plane into rooms of equal area with walls as short as possible. The bees seem to know the answer, rooms with six equal sides, and Thomas Hales proved it in a paper of 2001. In space the question is older. In 1887 Lord Kelvin asked how to cut space into rooms of equal volume with the least area of the walls. Three walls must meet along an edge under angles of $120$ degrees, since a small step of the edge would save something otherwise. Kelvin gave a foam with this property in which all rooms look alike. For about a hundred years nobody knew a better one. In 1993 Denis Weaire and Robert Phelan found one with two kinds of rooms and walls smaller by about a third of a percent. [Nobody has proved that theirs is the best](https://en.wikipedia.org/wiki/Weaire%E2%80%93Phelan_structure). That a small step makes things worse says nothing about a completely different foam.

**Roads.** How much can one save with new junctions, away from the villages? For three villages at the corners of a triangle with the side $1$, the best net without new junctions has two of the sides, and the length $2$. Three roads that meet in the middle have the length $\sqrt3$. This is $0.866\dots$ times as long. In 1968 Edgar Gilbert and Henry Pollak supposed that in the plane one can never save a larger part, for any number of villages. A proof of 1990 had a gap. In December 2026 several proofs appeared, and [two](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000017-v1.json) [of them](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000162-v1.json) have been checked by computer, step by step. Gilbert and Pollak were right. People have only begun to read the proofs. For villages in space the same question is open: there the corners of a regular tetrahedron [are not the worst case](https://arxiv.org/abs/1101.2117), and nobody knows how much can be saved.

:::answer 3
**What is a derivative, if not a slope?** Answer for the last time. Say what goes in and what comes out, what is small compared with what, and what one can learn from it.
:::

:::ours
**Our answer.** A derivative is a linear map that takes small steps to small steps. It belongs to a map and a place, and it follows the map there with an error that is small even in comparison with the step. The slope is only the number by which it multiplies when there is one direction to go.

The step can be anything that can be added and made smaller: an arrow, a pair of percentages, the pushes of the sides of a polygon, a turn that is different for each point of a string. What comes out can be an arrow, a number, a polynomial. So the derivative of a distance is a shadow, the derivative of the area is the edge, and the derivative of the length of a string is an integral.

At a best place the derivative is $0$, if there is one, and this gives equations: angles of $120$ degrees, a number that is the same in all strips. If the derivative can be undone and depends continuously on the place, the map can be undone nearby, and where it nearly loses something, a small effect may have an enormous cause. Known at all places of a sheet in one piece, it gives back the map up to a shift.

And where two reasons are equally strong, or at the point from which one measures a distance, there may be no derivative. The steps can still be compared there, one direction at a time.
:::

:::found
- What a strong glass shows, and why it is one linear map and no other
- How a distance changes, and that the rest is never negative
- The place with the least sum of distances, found and proved
- What stays the same on a fastest way and on a tight string
- Why the slope of the area is the edge, and why no polygon has a shorter edge than the disc of the same area
- How a zero moves when a coefficient moves, and when it runs away
- What is only turned in every small part is only turned as a whole, unless it is folded
- The derivative of a best value, and the ridges where it is missing
:::
