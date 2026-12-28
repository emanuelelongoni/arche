title: The sum of its parts
question: When is a thing as large as its parts together?
design: measure
needs: series of positive numbers, limits, a greatest lower bound, that nested intervals have a common point; remainders for one application; rotations of space and matrices for the sphere
colour: #7d5200
form: chapters

# Sixty-four and sixty-five
@ Can one get more by cutting?

Take a chessboard, eight squares by eight. Cut it into four pieces along three straight lines. Lay the pieces together in another way, and they make a rectangle, five squares by thirteen. Before the cutting there were $64$ squares. Now there are $5 \cdot 13 = 65$.

:::piece sixtyfour
:::

Nobody believes it. You did not say: how interesting, so cutting makes things larger. You said that there must be a mistake in the picture, before you had looked for one. You trust something so firmly that a drawing cannot shake it.

:::try gap
Find the mistake. Where is the extra square? The pieces are two triangles with the short sides $3$ and $8$, and two four-sided pieces whose parallel sides are $3$ and $5$ long, at a distance of $5$.
+++ A hint
The long line through the rectangle is made of a side of a triangle and a side of a four-sided piece. How steep is each of them?
+++ Ours
The side of the triangle rises by $3$ on a length of $8$, and the side of the other piece rises by $2$ on a length of $5$. As $\frac38 = 0.375$ and $\frac25 = 0.4$, the line from corner to corner is not straight. It has a slight bend. The upper half has the same bend the other way round. Between the two halves a gap stays open, long and very thin, with the corners $(0,0)$, $(5,2)$, $(13,5)$ and $(8,3)$. The gap is the square that was too many.
:::

The puzzle was printed by Oskar Schlömilch in 1868, and it is probably older. *Now move the cut.* If the longer part of the side is $a$ and the shorter one is $b$, the square has the side $a + b$, and the rectangle has the sides $a$ and $2a + b$.

:::try golden
Is there a place for the cut where the pieces fit exactly? And why did Schlömilch take $5$ and $3$?
+++ A hint
Compare $a(2a + b)$ with $(a + b)^2$.
+++ Ours
$a(2a+b) - (a+b)^2 = a^2 - ab - b^2$. This is $0$ if $\frac ab = \frac{1 + \sqrt5}2 = 1.618\dots$, the golden ratio. Then the two slopes $\frac b{a+b}$ and $\frac{a-b}a$ are equal too, and the trick is honest: a square has become a rectangle.

With whole numbers the difference is never $0$, because the golden ratio is not a fraction. The least that it can be is $1$ or $-1$. That happens for neighbours in the row $1, 1, 2, 3, 5, 8, 13, 21, \dots$, in which each number is the sum of the two before it. For $5$ and $3$ it is $25 - 15 - 9 = 1$. For $8$ and $5$ it is $64 - 40 - 25 = -1$. There the pieces overlap, and $169$ squares become $168$.
:::

:::answer 0
A first answer, however rough. **When is a thing as large as its parts together?**
:::

## What honest cutting can do

Let us call two polygons *cut-equal* if one can cut the first along straight lines into finitely many pieces, shift and turn the pieces, and lay the second with them, without a gap and without overlap. We do not ask what becomes of the points on the cuts. A cut has no width, so let us not be petty.

If $P$ is cut-equal to $Q$, and $Q$ to $R$, then $P$ is cut-equal to $R$: draw both kinds of cuts on $Q$ at the same time.

:::try triangle
Show that each triangle is cut-equal to a parallelogram. One cut is enough.
+++ A hint
Cut parallel to a side, at half of the height.
+++ Ours
Let the triangle be $ABC$. Cut it along the line through the middle $M$ of $AC$ and the middle $N$ of $BC$, which is parallel to $AB$. Turn the small triangle at the top by half a turn about $N$. Then $C$ comes to lie on $B$, and $M$ on a point $M'$. The two pieces make the parallelogram $ABM'M$ on the same base, with half of the height.
:::

And a parallelogram and a rectangle? The usual proof cuts off a corner and lays it down on the other side. It gets into trouble when the parallelogram leans far over. There is a way that never gets into trouble. *Pave the whole plane.*

Lay rows of equal rectangles, each row shifted a little against the one below. Now draw another pattern over it, made of parallelograms that go from each rectangle's lower corner to the next one above. Both kinds of tiles fill the plane, and both are repeated by the same shifts.

:::piece recut
:::

:::try sametile
Let $P$ and $Q$ be two polygons that each pave the plane, *with the same shifts*. Why are they cut-equal?
+++ A hint
The tiles of the second pattern cut $P$ into pieces. Each piece lies in some shifted copy of $Q$.
+++ Ours
Cut $P$ along the edges of the second pattern. A piece lies in some copy $Q + v$, where $v$ is one of the shifts. Move it back by $-v$. Now it lies in $Q$, and there it is the part that $Q$ has in common with $P - v$. The tiles $P - v$ pave the plane, so these parts fill $Q$, without a gap and without overlap. That is all.
:::

So a rectangle with the sides $a$ and $b$ is cut-equal to each parallelogram with the base $a$ and the height $b$, however far it leans.

:::try rectangle
Show that a rectangle with the sides $a$ and $b$ is cut-equal to one that has a side of any given length $c \ge b$. How long is its other side?
+++ A hint
Choose how far the parallelogram leans. Then look at it from another side.
+++ Ours
Slant the parallelogram on the base $a$ so far that its slanted side has the length $c$. This is possible because $c \ge b$. Now take the slanted side as the base. The parallelogram is cut-equal to a rectangle on this base, whose other side is the height $h$ above it. If $\alpha$ is the angle between the two sides, then $h = a \sin\alpha$ and $b = c\sin\alpha$. So $h = \frac{ab}c$.
:::

Now all is together. A polygon can be cut into triangles, each triangle becomes a parallelogram, and that becomes a rectangle. Take a length $c$ that is at least as long as some side of each of these rectangles, and give them all this side $c$. Then stack them.

:::law Every polygon is a rectangle
Every polygon is cut-equal to a rectangle with a side $c$, for every $c$ that is long enough. So any two polygons can be recut into two strips of the same width. If the strips are equally long, the polygons are cut-equal.
:::

The names that go with it are William Wallace, Farkas Bolyai and Paul Gerwien, all in the first half of the nineteenth century. It says that with scissors one can do *nearly everything*. A star becomes a square, and a square becomes a strip. Who tells us that there is no clever way to cut a strip and to lay with its pieces a *longer* strip of the same width? That would be a true $64 = 65$, without a gap.

"The area would change" is no answer. It is the question. Area is supposed to be a number that belongs to a figure and survives all cutting and moving. Is there such a number?

# Dots
@ How can one know that nobody will ever succeed?

To exclude a trick, one does not go through all tricks. One looks for a number that no trick can change. Here is what it should do.

1. *Parts add up.* If a figure is cut into two parts, its number is the sum of theirs. And no figure has a number below $0$.
2. *Moving changes nothing.*
3. *The square with the side $1$ has the number $1$.*

If there is a number like that for all polygons, then no strip can be recut into a longer strip. For the longer one is the shorter one with something added, and a small square fits into what was added. The small square with the side $\frac1m$ has the number $\frac1{m^2}$, because $m^2$ of them make the large one.

So we have to make such a number. The simplest numbers whose parts add up are those that one gets by *counting*.

:::piece dots
:::

Draw dots over the whole plane, in rows and columns with the distance $\frac1n$. Count the dots in the figure $A$, and divide by $n^2$. Call the result $c_n(A)$. If it tends to a number as $n$ grows, call this number $c(A)$, the *size* of $A$.

The first demand is now no theorem at all. If $A$ and $B$ have no point in common, then each dot of the two together is in exactly one of them. So $c_n(A \cup B) = c_n(A) + c_n(B)$ for each $n$, and it remains so in the limit.

:::try dotrect
Count for a rectangle. Let it consist of the points $(x, y)$ with $s \le x < s + a$ and $t \le y < t + b$. What is $c$?
+++ A hint
How many whole numbers $i$ satisfy $sn \le i < sn + an$?
+++ Ours
In a half-open interval of the length $an$ there are more than $an - 1$ and fewer than $an + 1$ whole numbers. The same holds for the other side. So the number of dots lies between $(an-1)(bn-1)$ and $(an+1)(bn+1)$, if $n$ is large. Divide by $n^2$, and both bounds tend to $ab$. So $c = ab$, wherever the rectangle lies.
:::

## Other figures

For a triangle, a disc or a cat, lay a chessboard over it whose squares have the side $\frac1m$. Let $s$ be the number of squares that lie entirely in the figure, and $t$ the number of those that meet it. By the last task each small square has the size $\frac1{m^2}$. So in the long run $c_n(A)$ is caught between $\frac s{m^2}$ and $\frac t{m^2}$, up to as little as one likes. The squares that make the difference, $t - s$ of them, meet the border of $A$.

Say that $A$ has a *thin border* if the number of squares that meet the border, divided by $m^2$, tends to $0$ as $m$ grows. A straight segment, or an arc of a circle, meets at most some fixed multiple of $m$ of the squares. So polygons and discs have thin borders, and so has everything that one draws with a pen. For these figures the two bounds approach each other, and *the size exists*. A border itself has the size $0$. So it does no harm if two parts have a border in common, and we were right not to be petty.

Shifting changes nothing, because a shifted square of the chessboard still has the size $\frac1{m^2}$. But what about *turning*? The dots stand in rows and columns. If one turns a square, quite different dots fall into it. *Turn the figure in the picture and watch the count.*

:::try turned
Fix an angle. For each figure $A$ with a thin border let $c'(A)$ be the size of the turned figure. (Its border is thin too, since each square of the turned chessboard meets at most nine squares of the upright one.) Show without any calculation that $c'(A) = c(A)$.
+++ A hint
The number $c'$ also adds up, and shifting does not change it. Let $k$ be its value for the unit square. What is its value for a square with the side $\frac1m$? And for any $A$?
+++ Another hint
So $c'(A) = k \cdot c(A)$ for all $A$, with one and the same $k$. To find $k$, one single figure is enough. Choose it well.
+++ Ours
The unit square consists of $m^2$ shifted copies of the small one, so $c'$ of a small square is $\frac k{m^2}$. Count squares inside $A$ and squares that meet $A$, as before: $c'(A)$ lies between $\frac{ks}{m^2}$ and $\frac{kt}{m^2}$. In the limit $c'(A) = k\,c(A)$.

Now let $A$ be a disc around the centre of the turning. The turned disc *is* the disc. So $c(A) = k\,c(A)$. And $c(A)$ is not $0$, because a small square fits into the disc. So $k = 1$.
:::

We wanted to know something about squares, and we learned it from a disc, without knowing its area. The number $k$ belongs to the turning and not to the figure. *So one may ask the figure that knows the answer.*

:::law There is an area
Each bounded figure with a thin border has a size. Parts add up, moving and turning change nothing, and the unit square has the size $1$.
:::

So $64$ is not $65$, whatever pieces one takes, as long as they are cut with scissors. With the first law we get the whole truth about polygons: *two polygons are cut-equal exactly when they have the same area*. The one number that no trick can change is also the only thing that stands in the way.

:::try cat
The same thought gives more. Push the upper parts of a drawing sideways, so that $(x, y)$ moves to $(x + ky, y)$. The cat on the drawing now leans. Has its area changed? And if one stretches a disc with the radius $1$ to the width $2a$ and the height $2b$, what is the area of the ellipse?
+++ A hint
The size of the image, as a number for the original figure, adds up again, and shifts do not change it. So there is a factor. Which figure do you ask?
+++ Ours
For each of the two maps there is a factor $k$ that is the same for all figures, by the proof that we had for turning. Ask the unit square.

Pushed, it becomes a parallelogram with the base $1$ and the height $1$. This is cut-equal to the square, by paving. So $k = 1$, and the leaning cat is as large as the upright one. Nobody had to cut a cat.

Stretched by $a$ and $b$, the unit square becomes a rectangle, so $k = ab$. The disc has the area $\pi$, and the ellipse $\pi ab$.
:::

In space one counts in the same way, with $n^3$ in place of $n^2$, and a ball in place of the disc. So there is a volume. But the second half of the story fails there. Max Dehn proved around 1900 that a cube and a regular tetrahedron of the same volume are *not* cut-equal. In space there is another number that no cut can change, and it knows about the angles at the edges.

:::read R:dev.lin.tensors.rings.cube-and-tetrahedron | The cube and the tetrahedron
There Dehn's second number is built, from lengths and angles. It also adds up when a solid is cut.
:::

# One tile
@ What must happen if there is too much for the place?

That parts add up looks like bookkeeping. But it can be used backwards. If a thing is larger than the place into which its parts are laid, then two parts must lie on each other. That is a proof that something *exists*.

:::piece tile
:::

*Paint on the squared paper.* All squares of the paper are laid on top of one another on a single one. Try to paint as much as you can without two painted places coming to lie on each other.

:::try overlap
Let $A$ be a bounded figure in the plane with a thin border and an area larger than $1$. Show that there are two different points in $A$ whose difference consists of whole numbers: one gets from the one to the other by going a whole number of steps to the right or left, and a whole number up or down. Is an area of exactly $1$ enough?
+++ Ours
Cut $A$ along the lines of the paper. As $A$ is bounded, there are finitely many pieces. Shift each of them by whole numbers onto one square. If no two of the shifted pieces had a point in common, their sizes would add up to at most $1$, the size of the square. But they add up to the area of $A$. So two of them have a point in common. It comes from two points of $A$ in different squares, and these differ by whole numbers.

An area of $1$ is not enough. The square itself, with only two of its sides, has the area $1$, and no two such points.
:::

Hans Blichfeldt published it in 1914, in a more general form. It is the old remark that ten letters in nine boxes must share a box, only that here nothing has to be a whole number. The paper need not have squares. Let $L$ be the set of corners of a paving with equal parallelograms of the area $\Delta$. If $A$ is larger than $\Delta$, then $A$ contains two different points whose difference leads from one corner in $L$ to another. The proof is the same, with a parallelogram as the place onto which everything is laid.

:::try symmetric
Let $L$ contain the origin. Let $K$ be bounded, with a thin border, and *convex*: with two points it contains the whole segment between them. And let it be symmetric: with each $x$ it contains $-x$. Show: if the area of $K$ is larger than $4\Delta$, then $K$ contains a point of $L$ other than the origin.
+++ A hint
Shrink $K$ to half of its width and height. How large is it now?
+++ Another hint
Two points in the half of $K$ have the form $\frac12 x$ and $\frac12 y$, with $x$ and $y$ in $K$. Their difference is the middle between two points of $K$.
+++ Ours
The shrunk figure has a quarter of the area, so more than $\Delta$. So it contains two different points $\frac12x$ and $\frac12y$ whose difference is in $L$. But $\frac12 x - \frac12 y$ is the middle of the segment from $x$ to $-y$. As $K$ is symmetric, $-y$ is in $K$, and as it is convex, the middle is too. It is not the origin, because the two points were different.
:::

This is a theorem of Hermann Minkowski, who built a whole theory of numbers on it.

## Two squares

*Which primes are a sum of two squares?* $13 = 4 + 9$ is one, and $29 = 4 + 25$. A square leaves $0$ or $1$ on division by $4$. So a sum of two squares never leaves $3$, and this excludes $7$, $11$, $19$ and many more.

We take one fact from the arithmetic of remainders: if a prime $p$ leaves $1$ on division by $4$, there is a whole number $u$ for which $u^2 + 1$ is divisible by $p$. For $p = 13$ one can take $u = 5$, since $26 = 2 \cdot 13$.

Now mark on the squared paper all points $(x, y)$ with whole coordinates for which $p$ divides $y - ux$. In each column, $y$ is determined up to multiples of $p$. So these points are the corners of a paving with parallelograms, spanned by $(1, u)$ and $(0, p)$. The upright side has the length $p$, and the width is $1$. So $\Delta = p$. Of all whole points we have kept one in $p$.

And these points have a special property. If $(x, y)$ is one of them, then $x^2 + y^2$ leaves the same remainder as $x^2 + u^2x^2 = x^2(1 + u^2)$, so it leaves $0$. *For each marked point, $x^2 + y^2$ is a multiple of $p$.*

:::try twosquares
Finish the proof. Find a figure that must contain a marked point, and in which $x^2 + y^2$ is too small to be $2p$.
+++ A hint
$x^2 + y^2$ is the square of the distance from the origin. So the figure should be a disc. How large must it be, and how large may it be?
+++ Ours
Take the disc with the radius $r$ and $r^2 = \frac32 p$. It is convex and symmetric, and its area is $\frac32\pi p = 4.71\dots p$, which is larger than $4p$. So it contains a marked point $(x, y)$ other than the origin. Then $x^2 + y^2$ is a multiple of $p$ with
$$0 < x^2 + y^2 \le \tfrac32p < 2p .$$
So $x^2 + y^2 = p$.
:::

:::law Two squares
Every prime that leaves $1$ on division by $4$ is a sum of two squares.
:::

The whole proof hangs on the inequality $\frac32\pi > 4$. The disc is a little too large for its place, and so a number is a sum of two squares.

:::read R:dev.nt.whole.gaussian-table.when-i-is-admitted | When $i$ is admitted
There one sees why there is such a number $u$, and a second road to the two squares, by dividing with remainder in a wider world of numbers.
:::

# The stick and its points
@ How many parts may there be?

Until now a thing had finitely many parts. Take a stick, all numbers from $0$ to $1$, and let us be radical. Its parts are its points.

:::try points
One point has the length $0$. The stick consists of nothing but points, and it has the length $1$. What do you make of it?
+++ Ours
Here the parts do *not* add up to the whole. It also is not clear what "add up" should mean. One can add two numbers, or a hundred. One can add an endless row $a_1 + a_2 + a_3 + \cdots$, by taking the limit of the sums. But all points of the stick at once?

If one could write the points in a row, the first, the second, the third, and so on, then the sum would be $0 + 0 + 0 + \cdots = 0$, and we should have a contradiction. So perhaps one cannot.
:::

Sums of endless rows we do want to keep. Cut the stick in the middle, the right half in the middle again, and so on: $\frac12 + \frac14 + \frac18 + \cdots = 1$. Parts in a row *should* add up. Does our size do that?

:::try dotsfail
On the stick, $c_n(A)$ is the number of dots $\frac in$ in $A$, divided by $n$. Let $A$ be the set of all fractions between $0$ and $1$. What is its size? What do you get if you shift the dots by $\sqrt2$? And if you count each fraction by itself?
+++ A hint
Which of the dots $\frac in$ are fractions?
+++ Ours
All of them. So $c(A) = 1$: the fractions are as large as the whole stick. Shift the dots by $\sqrt2$, and not one of them is a fraction. Now the size is $0$.

And by itself each fraction has the size $0$. But the fractions can be written in a row: $\frac12, \frac13, \frac23, \frac14, \frac34, \frac15, \dots$, by growing denominators, leaving out what has occurred. So these parts are in a row, each has the size $0$, and the whole has the size $1$.
:::

So counting dots is good for figures with a thin border, and worthless for others. The border of the set of fractions is the entire stick. We need a better number.

## The price

Here is another way to say how large a set is. *Cover it.* You may buy intervals, as many as you like, in an endless row if you wish. An interval costs its length. How cheaply can you cover the set?

:::law The price of a set
Let $A$ be a set of real numbers. The *price* $p(A)$ is the largest number that is not greater than any sum $|I_1| + |I_2| + |I_3| + \cdots$ of the lengths of intervals $I_1, I_2, I_3, \dots$ that together cover $A$. If all these sums are infinite, so is the price.
:::

So one can always cover $A$ for less than $p(A) + \varepsilon$, however small $\varepsilon > 0$ is, and never for less than $p(A)$. In the plane one buys squares, in space cubes, and everything goes in the same way.

A few things are plain. Every set has a price, however wild it is. A part does not cost more than the whole. Shifting changes nothing.

:::try umbrellas
What do all fractions together cost? And show for any sets $A_1, A_2, A_3, \dots$ that the price of all together is at most $p(A_1) + p(A_2) + p(A_3) + \cdots$.
+++ A hint
You have a small sum $\varepsilon$ to spend. Do not spend it on the first one.
+++ Ours
Cover the first fraction with an interval of the length $\frac\varepsilon2$, the second with one of the length $\frac\varepsilon4$, the third with $\frac\varepsilon8$, and so on. That costs $\varepsilon$ in all, and $\varepsilon$ was as small as you like. *The fractions cost nothing.*

In general, cover $A_k$ for less than $p(A_k) + \frac\varepsilon{2^k}$. All these intervals can be put in one row, and they cover everything for at most $p(A_1) + p(A_2) + \cdots + \varepsilon$.
:::

The fractions lie everywhere, and one covers them all for a penny. Around each fraction there is an interval, and between any two numbers there is a fraction. Has one not covered the whole stick for a penny? If so, then everything costs nothing, and the price is worthless too.

:::piece budget
:::

*Spend less than $1$, as cleverly as you like. The stick will always find a hole.* It asks in which half you have paid less, goes there, and asks again.

:::try hole
Turn it into a proof. Let open intervals $I_1, I_2, \dots$ have lengths whose sum is less than $1$. Show that they do not cover the stick from $0$ to $1$.
+++ A hint
For a piece $J$ of the stick, let the amount *paid in* $J$ be the sum of the lengths that $I_1, I_2, \dots$ have within $J$. If in $J$ less than $|J|$ was paid, what can you say about its two halves?
+++ Another hint
The halves lead to a single point. Suppose that this point is covered by the open interval $I_k$. What happens to the halves in the end?
+++ Ours
In the whole stick less than its length was paid. What was paid in a piece is the sum of what was paid in its two halves. If in both halves at least their length had been paid, then so it would have been in the piece. So in one of the halves less than its length was paid. Go there, and repeat. This gives a row of pieces $J_0 \supset J_1 \supset J_2 \supset \cdots$, each half as long as the one before, and *in each of them less than its length was paid*.

The pieces, taken with their ends, shrink to a point $x$ of the stick. Suppose that $x$ is covered, say by $I_k$. As $I_k$ is open, it contains a whole neighbourhood of $x$, and so it contains $J_n$ if $n$ is large. But then $I_k$ alone has paid the whole length of $J_n$. That is a contradiction. So $x$ is not covered.
:::

:::law An interval costs its length
$p([a, b]) = b - a$, and it is the same if one or both of the ends are missing.
:::

*Proof.* The interval covers itself, so it does not cost more. For the stick from $0$ to $1$ let any cover be given. Make its $k$-th interval longer by $\frac\varepsilon{2^k}$, and open. By the task this costs at least $1$, so the cover cost at least $1 - \varepsilon$, for every $\varepsilon$. For other lengths change the scale. And two ends cost nothing. $\square$

The proof used that parts add up, and that not all of them can be above the average. And it used that the line has no holes. The pieces shrink to a point, and the point *is there*. In a world in which only the fractions exist, the proof breaks at this place, and indeed the stick of that world is covered for a penny.

In the plane, cut a square into four quarters instead of two halves. The rest is the same.

:::try list
Now settle the question from the beginning. Can one write all points of the stick in a row?
+++ Ours
No. Whatever can be written in a row costs nothing, like the fractions. The stick costs $1$. So each row of points misses some point of the stick. It misses nearly all of them: what it leaves out still costs $1$, for the two parts together cost at least $1$.
:::

So the contradiction has gone. The points of the stick are not a row, and nobody has promised that so many parts add up.

:::answer 1
**When is a thing as large as its parts together?** You have seen parts of area, points of length zero, and fractions that are everywhere and cost nothing. What would you say now?
:::

# Nearly drawn
@ For which sets do the prices add up?

Every set has a price. A row of sets never costs more together than one by one. But is it *equal*, if no two of the sets have a point in common? Two sets could be so entangled that whoever pays for the one has half paid for the other.

It is convenient to bend the stick into a circle, so that $0$ and $1$ are the same point. The circle has the length $1$, and a turn is a shift that does not lead out. Instead of intervals we have arcs. By the last law the circle costs $1$.

The simplest sets are those that one can draw. A *drawing* is a set made of finitely many arcs, with or without their ends. The length $|E|$ of a drawing $E$ is the sum of its arcs. For drawings everything is as one learned at school:
$$|E \cup F| = |E| + |F| - |E \cap F| .$$

:::try drawing
Show that a drawing costs exactly its length, $p(E) = |E|$. The danger is again that somebody finds a cheaper cover.
+++ A hint
What is left of the circle is a drawing as well. What do you know about the circle?
+++ Ours
The arcs of $E$ cover $E$, so $p(E) \le |E|$. The rest $F$ of the circle is a drawing with $|E| + |F| = 1$. If someone covered $E$ for less than $|E|$, one could add the arcs of $F$ and would have covered the circle for less than $|E| + |F| = 1$. That is impossible.
:::

Of course not every set can be drawn. The set of fractions cannot. But one can *nearly* draw it, by leaving the sheet empty! The mistake costs nothing.

Compare a set $A$ with a drawing $E$. The points where they *disagree* are those that belong to one of them and not to the other.

:::law Nearly drawn
A set $A$ on the circle can be *nearly drawn* if for each $\varepsilon > 0$ there is a drawing $E$ such that the points where $A$ and $E$ disagree cost less than $\varepsilon$.
:::

Then $p(A)$ and $|E|$ differ by at most $\varepsilon$. For $A$ is covered by $E$ and the disagreement together, and $E$ is covered by $A$ and the disagreement.

:::try twosets
Let $A$ and $B$ be nearly drawn, without a common point. Show that $p(A \cup B) = p(A) + p(B)$. Show also that the rest of the circle outside $A$, and the union of any two nearly drawn sets, are nearly drawn.
+++ A hint
Take drawings $E$ for $A$ and $F$ for $B$. Where can $A \cup B$ and $E \cup F$ disagree? And what is $E \cap F$ made of, if $A$ and $B$ have nothing in common?
+++ Ours
*The rest.* The rest of $A$ and the rest of $E$ disagree at the same points as $A$ and $E$.

*The union.* Where $A \cup B$ and $E \cup F$ disagree, $A$ and $E$ disagree or $B$ and $F$ do. So this costs less than $2\varepsilon$. Here $A$ and $B$ may have points in common.

*Adding.* A point in both $E$ and $F$ is not in both $A$ and $B$, so it is a point of disagreement. So $|E \cap F| < 2\varepsilon$, and
$$|E \cup F| = |E| + |F| - |E \cap F| > p(A) - \varepsilon + p(B) - \varepsilon - 2\varepsilon .$$
And $p(A \cup B) \ge |E \cup F| - 2\varepsilon$. So $p(A \cup B) \ge p(A) + p(B) - 6\varepsilon$ for every $\varepsilon$. It is not larger than $p(A) + p(B)$ anyway.
:::

What two sets have in common is what lies outside the union of their rests, so this is nearly drawn as well. Now the endless rows.

:::try sequence
Let $A_1, A_2, A_3, \dots$ be nearly drawn, no two of them with a common point. Show that all together they are nearly drawn, and that
$$p(A_1 \cup A_2 \cup \cdots) = p(A_1) + p(A_2) + \cdots$$
+++ A hint
How large can $p(A_1) + \dots + p(A_n)$ become? What does that say about the sets with large numbers?
+++ Ours
Let $A$ be the union. By the last task $p(A_1) + \dots + p(A_n) = p(A_1 \cup \dots \cup A_n) \le p(A) \le 1$ for each $n$. So the endless sum converges, and it is at most $p(A)$. By the rule about rows it is at least $p(A)$. So they are equal.

As the sum converges, the sets from $A_{n+1}$ on cost together less than $\varepsilon$, if $n$ is large. The finitely many sets before them are together nearly drawn. A drawing that disagrees with these at a cost of less than $\varepsilon$ disagrees with $A$ at a cost of less than $2\varepsilon$.
:::

If the sets have common points, take from each what lies in the earlier ones. *From arcs one may form rests, unions of rows, and what a row has in common, again and again, in as many rounds as one likes. All that one gets can be nearly drawn, and its parts add up along rows.* For nearly drawn sets we now say *length* instead of price.

## One cut is enough

Are there other sets for which it goes well? Suppose we do not know whether a set $A$ can be nearly drawn. We only make one test. *We cut the circle into $A$ and the rest, and ask whether the two prices make $1$.*

:::try onecut
Show that a set $A$ which passes this one test, $p(A) + p(\text{rest}) = 1$, can be nearly drawn.
+++ A hint
Cover $A$ cheaply by a row of arcs, and let $O$ be their union. Cover the rest cheaply too, with the union $U$. What do $O$ and $U$ have in common, and how much does it cost?
+++ Ours
Let $O$ cost less than $p(A) + \varepsilon$, and $U$ less than $p(\text{rest}) + \varepsilon$. Both are unions of rows of arcs, so they can be nearly drawn, and for them everything adds up. Together they are the circle. So
$$p(O \cap U) = p(O) + p(U) - 1 < p(A) + p(\text{rest}) + 2\varepsilon - 1 = 2\varepsilon .$$
Where do $A$ and $O$ disagree? Only at points of $O$ outside $A$. These belong to the rest, so they are in $U$. So the disagreement costs less than $2\varepsilon$. And $O$ can be nearly drawn, so $A$ can be too.
:::

:::law One cut
For a set $A$ on the circle these say the same:
1. $A$ and the rest of the circle together cost as much as the circle.
2. $A$ can be nearly drawn.

The sets of this kind add up along every row of them without common points.
:::

We asked when a thing is as large as its parts together. If a single cut into two parts goes without loss, then these parts can be cut again and again, by all other sets of this kind, in endless rows, and nothing is ever lost. *The question has become the definition.*

:::try dust
Take a stick of length $1$ and cut the middle quarter out of it. From each of the two rests cut out a piece of length $\frac1{16}$ in the middle, from each of the four rests a piece of length $\frac1{64}$, and so on for ever. What remains contains no interval, however short. Can it be nearly drawn? How long is it?
+++ A hint
Do not measure what remains. Measure what was taken away.
+++ Ours
What was taken away is a row of intervals, with the length
$$\tfrac14 + 2\cdot\tfrac1{16} + 4\cdot\tfrac1{64} + \cdots = \tfrac14 + \tfrac18 + \tfrac1{16} + \cdots = \tfrac12 .$$
It can be nearly drawn, so the rest can be, and the rest has the length $\frac12$. It is a dust. No two of its grains hang together, since after $n$ steps each stick is shorter than $\frac1{2^n}$. And yet it is half of the stick, and nobody can cover it for less.
:::

:::read R:dev.ana.length.dust.half-a-stick | What is length for a complicated set?
More about the dust: how much of a small neighbourhood of one of its grains it fills. There you also find the usual definition of these sets, by cutting every set and not only the circle.
:::

## Coins

Toss a coin, again and again, for ever. Write $1$ for heads and $0$ for tails, and read the endless row as a number in base two, such as $0.1011\dots$ So each endless row of tosses is a point of the stick. If the first $n$ tosses are given, the point lies in an interval of the length $\frac1{2^n}$. And $\frac1{2^n}$ is also the *chance* that the first $n$ tosses fall in this way. So chance is length. (A few numbers belong to two rows, such as $0.1000\dots = 0.0111\dots$ They can be written in a row, so they cost nothing.)

:::piece pattern
:::

:::try text
Choose any finite pattern, say $1011$. Show that the chance is $0$ that it never comes. Then write all books in zeros and ones. What is the chance that some book never comes?
+++ A hint
Divide the tosses into groups of four. How large is the chance that none of the first $m$ groups is $1011$?
+++ Ours
Each group is $1011$ with the chance $\frac1{16}$. Among all $16^m$ possible beginnings with $m$ groups, $15^m$ have no such group. So the rows in which the pattern never comes lie in intervals of the total length $\left(\frac{15}{16}\right)^m$, for every $m$. So they cost nothing.

There are infinitely many possible books, but each is a finite pattern, and all finite patterns can be written in a row. For each of them the rows that miss it cost nothing. So the rows that miss *any* of them cost nothing in all. With the chance $1$, every book is tossed.
:::

Nearly every number between $0$ and $1$ contains the whole of Hamlet in its digits. The exceptions have the length $0$, but there are very many of them, more than a row can hold. If the tosses come in equal pairs, $00$ or $11$, then $1011$ never occurs, and there are as many such rows as rows of tosses.

*What has the chance $0$ can still happen.* If one asks for the exact point, each result has the chance $0$, and one of them happens every time. It is the riddle of the stick and its points once more.

# Nobody can draw it
@ Is there a set that fails the test?

All that one can describe step by step from arcs passes the test. Perhaps all sets do? Then our question would have a fine answer: always, along rows.

Suppose that it were so. Then *every* set on the circle would have a length, with three properties: the circle has the length $1$, turning changes nothing, and parts add up along rows. We shall ask this length one question too many.

Turn the circle by a fraction of a full turn, by $q = \frac12, \frac13, \frac23, \frac14, \dots$, and by $q = 0$. These turns can be written in a row. Call two points *related* if one of these turns leads from the one to the other. Then the circle falls apart into families. Each family is a point with everything that lies at a fractional distance from it.

Now choose from each family one member, and let $V$ be the set of the chosen points.

:::try vitali
Let $V_q$ be the set $V$ after a turn by $q$. Show that the sets $V_q$, for $0 \le q < 1$, have no points in common and fill the circle. Then ask how long $V$ is.
+++ A hint
A point $x$ has one representative $v$ in $V$. By which turn does one get from $v$ to $x$?
+++ Ours
A point $x$ belongs to one family, and one point $v$ of it is in $V$. Exactly one of our turns leads from $v$ to $x$. So $x$ lies in exactly one $V_q$.

So the circle consists of the sets $V_q$, and they form a row. All have the same length $v$, because turning changes nothing. If $v = 0$, the circle would have the length $0 + 0 + \cdots = 0$. If $v > 0$, it would have the length $v + v + \cdots$, and this is infinite. But it is $1$.
:::

:::law No length for all sets
One cannot give each set on the circle a length that does not change by turning and adds up along rows, if the whole circle has the length $1$.
:::

Giuseppe Vitali found it in 1905. Our price is never at a loss for an answer, so let us ask it. It is not changed by turning. The circle is not free, so $V$ costs something, $p(V) = v > 0$. Now take only finitely many of the copies, say $N$ of them with $N > \frac1v$. No two of them have a common point, all of them lie in a circle that costs $1$, and one by one they cost $Nv$, more than $1$. *The parts cost more than the whole.* That is $64 = 65$, only that here no gap has been overlooked.

So $V$ cannot be nearly drawn. Whatever arcs one buys to cover it, one pays for a good part of its rest as well.

:::try demands
We had four wishes: *every* set has a length, turning changes nothing, the circle has the length $1$, parts add up along rows. All four cannot be fulfilled. Can any three? Give up one after the other.
+++ A hint
For the turning: let somebody stand at one point of the circle.
+++ Ours
- *Not every set:* the length of the nearly drawn sets. This is what mathematics has decided for.
- *Not the $1$:* give every set the length $0$.
- *Not the turning:* choose a point, and give the length $1$ to each set that contains it, and $0$ to the others. This adds up, along every row.
- *Not the adding:* the price.
:::

Can you show me $V$? No. The proof says "choose from each family one member", and there are infinitely many families, more than a row can hold, with no rule that tells us whom to choose. The set exists if one grants the right to choose without a rule. The choice cannot be avoided. [Robert Solovay showed in 1970](https://en.wikipedia.org/wiki/Solovay_model) that without this right one cannot prove that there is a set which fails the test. (His proof assumes that a certain very strong axiom about infinite sets is free of contradiction.)

:::read R:dev.set.maps.choice.hats-in-a-line | What does a choice function give?
Infinitely many people name the colour of a hat that they cannot see, and only finitely many of them are wrong. It is the same trick with families.
:::

## Only finitely many parts

The weak place in the argument seems to be the endless row. So let us ask for less. *Finitely* many parts should add up, however wild they are. Can this still go wrong?

It would go wrong if somebody could cut the circle into finitely many parts, as wild as they like, and turn these parts so that they fill *two* circles. No number could survive that, for a number that is its own double is $0$ or infinite. Let us try to exclude it.

Suppose it can be done. Say that the circle is cut into the parts $P_1, \dots, P_k$. If one turns the first few of them, $P_1$ by $r_1$ and so on up to $P_j$ by $r_j$, they fill the whole circle. And if one turns the others, they fill it too.

:::try twomaps
Let $x$ be any point of the circle. It is covered twice, once by each group of parts. So there are two points from which $x$ has come. Call them $f(x)$, in one of $P_1, \dots, P_j$, and $g(x)$, in one of the others. (If there are several, take the one from the part with the smallest number.) Show: if $f(x) = f(y)$ then $x = y$. And $f(x)$ is never $g(y)$. How many different points does one get from one $x$ if one applies $f$ and $g$ in all possible orders, $n$ times?
+++ A hint
If you know the point $f(x)$, then you know in which part it lies, and so by which angle it was turned.
+++ Ours
If $z = f(x)$ is known, then the part $P_i$ in which it lies is known, and $x$ is $z$ turned by $r_i$. So $f(x)$ determines $x$, and in the same way for $g$. The values of $f$ and of $g$ lie in different parts, so they are never the same.

So from the result one can read off the last step, whether it was $f$ or $g$, and undo it, then the step before, and so on. So two different orders, such as $f(g(x))$ and $g(g(x))$, never lead from $x$ to the same point. There are $2^n$ orders of length $n$, so one gets $2^n$ different points.
:::

So a doubling would give each point an enormous following. Is there room for it on the circle?

:::piece steps
:::

:::try room
Each step with $f$ or $g$ is a turn by one of the $k$ angles $-r_1, \dots, -r_k$. How many different points can one reach from $x$ with $n$ such steps?
+++ A hint
Turning first by one angle and then by another is the same as the other way round.
+++ Ours
It does not matter in which order one turns, only *how often* one has used each angle. Each number is between $0$ and $n$, so there are at most $(n+1)^k$ possibilities, and at most so many points. But there should be $2^n$ of them. And $2^n$ becomes larger than $(n+1)^k$ when $n$ is large. With four parts this happens at $n = 17$, as $18^4 = 104976$ and $2^{17} = 131072$. This is a contradiction.
:::

:::law The circle cannot be doubled
However one cuts the circle into finitely many parts, one cannot turn them so that they fill two circles.
:::

The proof did not use any length, only that turns of a circle can be exchanged. So all the many ways lead to few places, and there is no room for two of everything.

:::answer 2
**When is a thing as large as its parts together?** You now know a test, a set that fails it, and a doubling that is impossible on the circle. How would you answer now?
:::

# Two from one
@ What can go wrong in space?

The proof for the circle leaves a hole in the fence. If turns could *not* be exchanged, there might be room.

In space they cannot. Take a book, turn it by a quarter about the upright axis and then by a quarter about the axis from left to right. Now do it in the other order. The book ends up differently.

Take a sphere, the surface of a ball, and two turns. The turn $a$ goes about the upright axis, and $b$ about a horizontal one, both by the angle whose cosine is $\frac35$. That is about $53$ degrees. We write $a^-$ and $b^-$ for the turns back. A row of such letters is a *word*, such as $a\,b\,b\,a^-$, and it means: do them all, beginning at the right end. A word in which a letter stands next to its own opposite can be made shorter. A word in which this does not happen we call *reduced*. The empty word $e$ does nothing.

There are $4 \cdot 3^{n-1}$ reduced words with $n \ge 1$ letters. On the circle nearly all of them would do the same as some other. Here?

:::law Two turns without a rule
No reduced word in $a$ and $b$, except the empty one, leaves the whole sphere as it is. So different reduced words are different motions.
:::

:::try modfive
Prove it, by calculating with remainders of $5$. Multiplied by $5$, the four turns are maps with whole numbers:
$$\begin{aligned} A(x,y,z) &= (3x-4y,\ 4x+3y,\ 5z),\\ A^-(x,y,z) &= (3x+4y,\ -4x+3y,\ 5z),\\ B(x,y,z) &= (5x,\ 3y-4z,\ 4y+3z),\\ B^-(x,y,z) &= (5x,\ 3y+4z,\ -4y+3z).\end{aligned}$$
Look at them modulo $5$. What does $A$ do to *every* point?
+++ A hint
Modulo $5$, $A(x, y, z) = (3x + y)\cdot(1, 3, 0)$. So $A$ sends everything to the multiples of one single vector. Find these vectors for the other three.
+++ Another hint
After $A$ one stands at a multiple of $(1,3,0)$. Which of the four maps can now lead to $(0,0,0)$?
+++ Ours
Modulo $5$ one finds
$$\begin{aligned} A &= (3x + y)\cdot(1,3,0),\\ A^- &= (x + 3y)\cdot(3,1,0),\\ B &= (3y + z)\cdot(0,1,3),\\ B^- &= (y + 3z)\cdot(0,3,1).\end{aligned}$$
The factors at the four vectors are
- at $(1,3,0)$: for $A$ it is $6$, for $B$ it is $9$, for $B^-$ it is $3$, and for $A^-$ it is $10$,
- at $(3,1,0)$: for $A^-$ it is $6$, for $B$ it is $3$, for $B^-$ it is $1$, and for $A$ it is $10$,
- at $(0,1,3)$: for $B$ it is $6$, for $A$ it is $1$, for $A^-$ it is $3$, and for $B^-$ it is $10$,
- at $(0,3,1)$: for $B^-$ it is $6$, for $A$ it is $3$, for $A^-$ it is $9$, and for $B$ it is $10$.

*The only factor divisible by $5$ belongs each time to the turn back.* In a reduced word that never comes. So take a reduced word with $n \ge 1$ letters and start with $(1,0,0)$ if the first step is $a$ or $a^-$, and with $(0,0,1)$ if it is $b$ or $b^-$. The first factor is $3$ or $1$, and no later one is divisible by $5$. So the result is not $(0,0,0)$ modulo $5$. But if the word did nothing, then the whole numbers would be $5^n$ times the start, and that is $(0,0,0)$ modulo $5$.

And if two different reduced words $v$ and $w$ were the same motion, then $w^-v$, made shorter as far as it goes, would be a word that does nothing. It is not empty, because $v$ and $w$ are different.
:::

## Doubling the words

Forget the sphere for a moment and look at the set $W$ of all reduced words. They fall into five parts: the empty word $e$, and the words that begin with $a$, with $a^-$, with $b$ and with $b^-$. Call these four parts $W_a, W_{a^-}, W_b, W_{b^-}$. By the count of the words, each of the four holds a quarter.

:::piece words
:::

:::try fourparts
Take all words that begin with $a^-$, and put an $a$ in front of each. What do you get? Lay the whole of $W$ twice, using only the four parts.
+++ A hint
$a\,a^-\,b = b$. Which words can stand after $a^-$ in a reduced word?
+++ Ours
In front of each word the $a$ removes the $a^-$. What remains is a reduced word that does not begin with $a$, and each such word appears, the empty one too. So $a\,W_{a^-}$ is *everything except* $W_a$. A quarter has become three quarters. So
$$\begin{aligned} W &= W_a \cup a\,W_{a^-},\\ W &= W_b \cup b\,W_{b^-}.\end{aligned}$$
The word $e$ was not even needed. It is left over.
:::

Here is $64 = 65$ without a gap. Words are only names, but the names belong to motions, and motions move points.

## Doubling the sphere

Every reduced word other than $e$ is a turn about some axis, so it leaves exactly two points of the sphere where they are. Let $D$ be the set of all these points, for all the words. The words can be written in a row, by their length, so $D$ can be too. Let $S$ be the sphere, and $S'$ the sphere without $D$.

:::try lots
Show that the words move $S'$ to itself. Then divide $S'$ into families as on the circle, choose from each family one member, and double $S'$.
+++ A hint
If $x$ stays under the word $w$, which word leaves the point $v(x)$ where it is? For the second part, let $M$ be the set of the chosen points. How many words lead from a member of $M$ to a given point?
+++ Ours
If $w$ leaves $x$ where it is, then $v\,w\,v^-$ does so with $v(x)$. So words lead from $D$ to $D$, and from $S'$ to $S'$.

Two points of $S'$ belong to one family if a word leads from the one to the other. Choose one point from each family. Let $M$ be the set of these points. Each point of $S'$ is $w(m)$ for exactly one $m$ in $M$ and *exactly one* reduced word $w$. For if $v(m) = w(m)$, then $w^-v$ leaves $m$ where it is, and as $m$ is not in $D$, it is the empty word.

So each point of $S'$ has a word as its name, within its family. Let $S_a$ be the set of all points whose name begins with $a$, and so on. Then what holds for words holds for points:
$$\begin{aligned} S' &= S_a \cup a(S_{a^-}),\\ S' &= S_b \cup b(S_{b^-}).\end{aligned}$$
The four parts have no points in common. Two of them, one turned, fill $S'$. The other two, one turned, fill it again. And $M$ is left over.
:::

It remains to bring $D$ back. For that there is an old trick. A hotel has rooms with the numbers $1, 2, 3, \dots$, and all are occupied. A new guest comes. Everybody moves on by one room, and room $1$ is free.

:::try hotel
First on the circle. Take away one point. Show that the circle and the circle without this point are cut-equal with two parts, if the parts may be any sets. Then do the same with $S$ and $S'$.
+++ A hint
Choose a turn $r$ that never brings the point back to itself. Look at the points $x, r(x), r^2(x), \dots$
+++ Another hint
On the sphere you need a turn $r$ such that $D, r(D), r^2(D), \dots$ have no points in common. How many turns about a fixed axis are forbidden?
+++ Ours
*On the circle.* Let $r$ be a turn by $\sqrt2$ full turns. Then $x, r(x), r^2(x), \dots$ are all different, because no multiple of $\sqrt2$ is a whole number. Let $E$ be the set of all these points. Then $r(E)$ is $E$ without $x$. So cut the circle into $E$ and the rest. Turn $E$ by $r$ and leave the rest. What one gets is the circle without $x$.

*On the sphere.* Take an axis that meets the sphere at no point of $D$. There is one, because $D$ and the points opposite to it can be written in a row, and the points of the sphere cannot. Now let $x$ and $y$ be two points of $D$, equal or not, and $n \ge 1$. There are only finitely many angles for which $n$ such turns lead from $x$ to $y$. So all angles that are forbidden for some $x$, some $y$ and some $n$ can be written in a row, and there is an angle that is not among them. For this turn $r$, no $r^n(D)$ with $n \ge 1$ has a point in common with $D$. So no two of the sets $D, r(D), r^2(D), \dots$ have one.

Let $E$ be the union of all these sets. Then $r(E)$ is $E$ without $D$. Cut $S$ into $E$ and the rest, and turn $E$ by $r$. What one gets is $S'$.
:::

Now put it together. $S'$ contains four parts from which one can lay $S'$ twice. And from each $S'$ one makes $S$ by cutting it into two parts and turning one of them back. So eight parts of the sphere, with no point in common, can be turned so that they are two whole spheres.

:::try ball
From the surface to the ball. Double the ball itself, with its inside.
+++ A hint
Let each point of the surface take along the spoke that leads from it to the centre. One point needs a hotel.
+++ Ours
To each part of the sphere take the spokes from its points down to the centre, without the centre. If the part is turned about the centre, the spokes turn with it. So the ball without its centre can be doubled.

The ball and the ball without its centre are cut-equal. For take an axis that passes near the centre but not through it, and a turn $r$ about it by $\sqrt2$ full turns. The centre runs round a small circle within the ball, and never returns to the same place. So the hotel of the points $o, r(o), r^2(o), \dots$ is inside the ball, and moving on by one room makes the centre free.
:::

:::law The theorem of Hausdorff, Banach and Tarski
A ball has finitely many parts, no two of them with a common point, that can be moved in space so that they fill two balls of the same size.
:::

Felix Hausdorff took a sphere apart by two turns, up to a set like our $D$, in 1914. Stefan Banach and Alfred Tarski used his ideas for the ball in 1924. Raphael Robinson showed in 1947 that five parts are enough for the ball, and that four are not.

## What this says

A number proved that cutting with scissors and moving change nothing. And now a ball has become two.

There is no contradiction. The number is still there. In space, too, each set that can be nearly drawn has a volume, moving does not change it, and parts add up. The proofs are the same, with cubes in place of arcs and the ball as the witness for turning. So *at least one of the parts above cannot be nearly drawn*. It has no volume, not a large one, not a small one, and not zero. No knife will ever cut it. We could not even name it, for again we chose from families without a rule.

But the finite form of our wish is gone as well. On the sphere there is no number for all sets, not even if only finitely many parts are to add up. The doubled sphere would have to be as large as the single one, so $0$ or infinite.

The reason is not that space is larger than the circle. On a circle, $n$ steps lead to few places. On the sphere they can lead to $4 \cdot 3^{n-1}$ new ones, and there is room for two of everything. *Whether finitely many parts can add up, however wild they are, is decided by the motions that one allows.*

In the plane a disc cannot be doubled. Suppose that it could. Then every place $y$ of the disc comes, in each of the two copies, from a place in a part of the old disc, and one of finitely many motions leads from $y$ back to it. Call the set of these motions $K$. Different places $y$, and the two copies of one place, come from different places. The motions of the plane [do not branch like those of the sphere](A:grp.amenable.solvable): there is a finite collection $F$ of motions so that the motions $kf$, first $f$ from $F$ and then $k$ from $K$, are fewer than $2|F|$.

Now take a point $p$, and let $n(p)$ be the number of the $f$ in $F$ that carry it into the disc. For each of them $f(p)$ is a place in the disc, and so two motions $kf$, one for each copy, carry $p$ to places in the old disc. All these motions are different. For if $kf = k'f'$, both lead $p$ to the same place in the same part. This tells the copy, the motion $k = k'$ and so also $f = f'$. So at least $2n(p)$ of the motions $kf$ carry $p$ into the disc.

But a single motion carries into the disc exactly the points of another disc of the same area $A$. So the area, added up over the plane with $n(p)$ as weight, is $|F|A$, and the motions $kf$ together would have to give at least $2|F|A$. They give less, because they are fewer than $2|F|$.

[Banach found in 1923](https://en.wikipedia.org/wiki/Banach_measure) even a size for *all* sets in the plane, for which finitely many parts add up and no motion changes anything. This does not make wild parts useless there. Tarski asked in 1925 whether a disc can be cut into finitely many parts from which one can lay a square of the same area. With scissors it is impossible. [Miklós Laczkovich showed in 1990](https://en.wikipedia.org/wiki/Tarski%27s_circle-squaring_problem) that it is possible with other parts, and that one does not even have to turn them, only to shift. In 2017 Łukasz Grabowski, András Máthé and Oleg Pikhurko showed that one can do it even with parts that can be nearly drawn.

# Your turn
@ What do you lay on what?

Each of these is solved by something that adds up. One has to choose what to cover, what to lay on what, or which size to take.

## Four problems

:::try octagon
**Eight corners.** Somebody paints a part of a circle blue, in any way at all, perhaps like $V$. The blue part costs less than an eighth of the circle. Show that one can draw a regular octagon into the circle none of whose corners is blue. Is it still true if the blue part costs exactly an eighth?
+++ A hint
Fix one corner. For which places of this corner is the third corner blue?
+++ Ours
Let $B$ be the blue part. Let the first corner be at $x$. The corner number $i$ is $x$ turned by $\frac i8$ of the circle, for $i = 0, \dots, 7$. It is blue exactly if $x$ lies in $B$ turned *back* by $\frac i8$. So the bad places for $x$ are eight turned copies of $B$. Together they cost less than $8 \cdot \frac18 = 1$, so they do not cover the circle. Any other $x$ will do.

With an eighth it can fail. Paint an arc of exactly this length, with one of its two ends. Each regular octagon has exactly one corner on it.

We did not have to know whether $B$ can be nearly drawn. For covers the price is enough, and every set has one.
:::

:::try wholeside
**A whole side.** A large rectangle is cut into finitely many small ones, all with sides parallel to its own. Each of the small ones has at least one side whose length is a whole number. Show that the large one has such a side too.
+++ A hint
Area is of no use here. Look for *another* size that adds up, one that is $0$ for each of the small rectangles.
+++ Another hint
Lay a chessboard over it, whose squares have the side $\frac12$, and let one of its corners lie at a corner of the large rectangle. Take the black area minus the white area.
+++ Ours
The black area minus the white area adds up like each of the two. Let a rectangle have a side of whole length, say the horizontal one. Then along each horizontal line it contains as much black as white, since the colours repeat with the period $1$ and share it equally. So its number is $0$. This is so for all small rectangles, wherever they lie. So the number of the large one is $0$.

Now let the large one have the sides $a$ and $b$, with a corner of the chessboard at its lower left corner. Suppose that neither $a$ nor $b$ is a whole number. Cut off strips of whole width and whole height, which have the number $0$. There remains a rectangle with sides $a'$ and $b'$ between $0$ and $1$, in the same position on the board. Its number is $h(a')\,h(b')$ in size, where $h(t)$ is $t$ for $t \le \frac12$, and $\frac12 - (t - \frac12) = 1 - t$ for larger $t$. This is not $0$, since $0 < a', b' < 1$. That is a contradiction.
:::

:::try fractions
**Close to a fraction.** Let $x$ be a real number that is not a fraction.
1. Show that there are infinitely many fractions $\frac mq$ with $\left|x - \frac mq\right| < \frac1{q^2}$. Use a figure that is too large for its place.
2. Can one do better, with $\frac1{q^3}$ in place of $\frac1{q^2}$? Show that the numbers between $0$ and $1$ for which there are infinitely many such fractions cost nothing.
+++ A hint
For the first part look in the plane at the points $(q, m)$ with whole coordinates. Take the parallelogram of all $(s, t)$ with $|s| \le N + \frac12$ and $|sx - t| < \frac1N$. How large is it?
+++ Another hint
For the second part, how much does it cost to cover all numbers that are so close to a fraction with the denominator $q$? And what does "infinitely many" say about the first thousand denominators?
+++ Ours
1. The parallelogram is convex and symmetric. It is $2N + 1$ wide, and each upright line cuts it in the length $\frac2N$. So its area is $(2N+1)\cdot\frac2N = 4 + \frac2N$, more than $4$. By Minkowski's theorem it contains a point $(q, m) \ne (0,0)$ with whole coordinates. Here $q$ is not $0$, for otherwise $|m| < \frac1N \le 1$, so $m = 0$. We may take $q > 0$, changing both signs if necessary. Then $q \le N$, and $\left|x - \frac mq\right| < \frac1{Nq} \le \frac1{q^2}$. As $x$ is not a fraction, $|qx - m|$ is not $0$. So with a larger $N$ one gets another fraction, closer than all before, and so on without end.
2. For one $q$ the fractions $\frac0q, \dots, \frac qq$ need at most $q + 1$ intervals of the length $\frac2{q^3}$. This costs $\frac{2(q+1)}{q^3} \le \frac4{q^2}$. If $x$ has infinitely many such fractions, then it has one with $q > Q$, however large $Q$ is. (For each $q$ there are only finitely many.) So all these $x$ together cost at most $\frac4{(Q+1)^2} + \frac4{(Q+2)^2} + \cdots$, and this tends to $0$.
:::

:::try distances
**Every small distance.** Let $A$ be a set on the circle that can be nearly drawn, with a length $\ell > 0$. It may be a dust. Show that there is a $\delta > 0$ such that for *each* $t$ with $0 < t < \delta$ there are two points of $A$ at the distance $t$. Then find three points $x$, $x + t$, $x + 2t$ in $A$, for each small $t$. What does this say about Vitali's set $V$?
+++ A hint
Lay $A$ on itself, shifted by $t$. If the two copies have no common point, then they disagree in all of $A$.
+++ Another hint
How much can a *drawing* with $k$ arcs disagree with itself when it is shifted by $t$?
+++ Ours
Take a drawing $E$ with $k$ arcs that disagrees with $A$ at a cost of less than $\frac\ell4$. Shifted by $t$, each arc changes only near its ends, and $E$ disagrees with its copy by at most $2kt$. So $A$ disagrees with $A + t$ at a cost of less than $\frac\ell4 + 2kt + \frac\ell4$. For $t < \frac\ell{4k}$ this is less than $\ell$. If $A$ and $A + t$ had no point in common, then all of $A$ would belong to the disagreement, and this costs $\ell$. So there is a point $y$ in both, and $y - t$ and $y$ are in $A$.

For three points take an $E$ that is good up to $\frac\ell8$. The points of $A$ that are not in $A + t$ cost less than $\frac\ell4 + 2kt$, and those that are not in $A + 2t$ less than $\frac\ell4 + 4kt$. For $t < \frac\ell{12k}$ these together cost less than $\ell$, so some point of $A$ is in both. In the same way one finds each finite pattern in $A$, if it is made small enough.

In $V$ there are no two points at a fractional distance. So $V$ is not a nearly drawn set of positive length. And one of length $0$ it cannot be, because its copies fill the circle. That is a second proof that nobody can draw it.
:::

## Still open

**Which patterns must be there?** A set of positive length contains every finite pattern, made small enough. Paul Erdős asked in 1974 whether there is an *infinite* pattern with this property, a set of infinitely many points of which each set of positive length contains a copy, shifted and made larger or smaller. He wrote that he hoped there is none. For fifty years this was not even known for the pattern $1, \frac12, \frac14, \frac18, \dots$ A preprint of September 2026 gives a set of positive length that contains no copy of it, and the formal version of the proof has been checked by computer. Whether every infinite pattern can be avoided in this way is not known.

**Paint the plane.** How much of the plane can one paint if no two painted points are at exactly the distance $1$? Discs with the diameter $1$, arranged like coins that keep the distance $1$ from each other, fill about $0.2267$ of it. The best that is known is a pattern of Hallard Croft from 1967, with $0.2293$. Erdős thought it very likely that a quarter cannot be reached. [Gergely Ambrus and four others](https://arxiv.org/abs/2207.14179) have proved it in the 2020s, with the bound $0.2470$. Between the two numbers nobody knows the truth.

:::answer 3
**When is a thing as large as its parts together?** Answer for the last time. A good answer says something about the number of parts, about their kind, and about the motions.
:::

:::ours
**Our answer.** For pieces that one can cut with scissors, always. This is not as plain as it looks: it holds because there is a number, found by counting dots, that no cutting and no moving can change.

If there are more parts than a row can hold, one must not expect it. The points of a stick have the length $0$, and the stick has not.

Along rows it holds for all sets that one can nearly draw. Whether a set is of this kind is shown by a single cut. If the set and its rest together cost as much as the whole, then nothing will be lost in any further cut by such sets. All that one can describe step by step belongs here, dust and the endless rows of coins too.

It does not hold for all sets. If one may choose without a rule, there is a set whose copies cost more than the circle in which they all lie. With finitely many parts it depends on the motions. On the circle the order of the turns does not matter, and a circle can never become two. On the sphere the order matters so much that one ball can become two.

So to have a size is no matter of course for a set. It is a property. For the things that have it, the whole is the sum of its parts.
:::

:::found
- Why every polygon can be recut into every other one of the same area, and into no other
- That there is an area at all, and why turning does not change it
- One tile: what must happen when there is too much for the place, and why a prime is a sum of two squares
- The price of a set, and why nobody can cover a stick for less than its length
- That the points of a stick cannot be written in a row
- The sets that can be nearly drawn, and the one cut by which one knows them
- That chance is length, and that every book is tossed some day
- A set without a length
- Why a circle cannot be doubled, and how a ball can
:::
