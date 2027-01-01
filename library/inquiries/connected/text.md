title: From here to there
question: When can one get from here to there, and what proves that one cannot?
design: connected
needs: coordinates, continuous functions, closed and bounded sets; complex numbers in the third chapter, power series in one task
colour: #455a64
form: chapters

# Three points
@ What can never change on the way?

Three points lie on a table, $A$, $B$ and $C$. You may push them about as far as you like, one at a time or several together. There is one rule. *They must never lie on one line.*

:::piece three
:::

*Bring the points to the three hollow places with the same letters.* They form the same triangle, seen in a mirror.

Somebody who has tried for ten minutes will say that it cannot be done. But ten minutes are not a proof, and neither are ten years. To show that there is a way, it is enough to go it once. To show that there is none, one has to speak about all ways, those too that nobody has thought of. How can one speak about all of them at once?

:::answer 0
A first answer, however rough. **When can one get from here to there, and what proves that one cannot?**
:::

## Left and right

Walk from $A$ to $B$, and look for $C$. It is on your left or on your right. In the drawing that you were given it is on the left, and in the hollow one it is on the right. Straight ahead or behind you it can never be, for that is forbidden. This suggests a proof: *to come from the left to the right, $C$ has to cross the line.* But all three points move, and the line moves with them. So let us say it with a number. Let
$$[ABC] = (b_1 - a_1)(c_2 - a_2) - (b_2 - a_2)(c_1 - a_1),$$
where $A = (a_1, a_2)$, and so on. Its size is twice the area of the triangle. It is positive if $C$ is on the left, negative if $C$ is on the right, and $0$ exactly if the three points lie on one line.

A *way* is a motion that lasts from the time $0$ to the time $1$ and does not jump: each coordinate is a continuous function of the time. Then $[ABC]$ is a continuous function of the time too, for it is made from the coordinates by adding and multiplying. It is positive at the beginning. At the end it should be negative. And it must never be $0$.

:::try halves
Let $f$ be a continuous function on the times from $0$ to $1$ that is never $0$. Why does it keep its sign? You know this from every drawing of a curve. Try to prove it.
+++ A hint
If $f(t) > 0$ at some time $t$, then $f$ is positive at all times near $t$. So near each single time the sign does not change. How could it be different at $0$ and at $1$ all the same?
+++ Another hint
If the sign at $0$ is not the sign at $1$, look at the time $\frac12$. In which half is there a change? Go on halving.
+++ Ours
Suppose that $f$ has different signs at $0$ and at $1$. Look at the middle. In at least one of the two halves the signs at the ends are different. Take such a half, and halve it again, and so on. This gives stretches of time, each inside the one before, whose lengths tend to $0$. Their left ends increase and stay below $1$, so they have a limit $t$. It lies in each of the stretches.

As $f(t)$ is not $0$ and $f$ is continuous, there is a small stretch around $t$ in which $f$ has everywhere the sign of $f(t)$. But one of our stretches is so short that it lies inside. At its two ends $f$ has different signs. This is a contradiction.
:::

The proof has used very little. It did not use that $f$ has numbers as values. It used only that near each time a certain thing, here the sign, does not change.

:::law What no small step changes
To each time from $0$ to $1$ let something be assigned: a sign, a colour, a word. Suppose that each time has a small stretch around it in which the same is assigned everywhere. Then the same is assigned to all times.
:::

*Proof.* If it were different at $0$ and at $1$, we could halve as before. The stretches close in on a time $t$, and near $t$ nothing changes, though it changes in each of them. So $0$ and $1$ are given the same. The argument works between $0$ and any other time as well. $\square$

This is how one speaks about all ways at once. One does not look at the way at all. One looks for a *difference* between here and there that no small step can change. For the three points it is the side on which $C$ lies.

## Is there a way if there is no difference?

A difference proves that there is no way. If we find none, we have proved nothing, and perhaps we have only not looked well enough.

:::try steer
Let two triangles $ABC$ and $A'B'C'$ be given, both with the third corner on the left. Describe a way from the first to the second. The three points must never be on one line.
+++ A hint
Bring $A$ to its place first, without changing the triangle. Then $B$.
+++ Ours
Shift the whole triangle until $A$ is at $A'$. Then turn it about $A'$ until $B$ lies in the direction of $B'$, and stretch or shrink it from $A'$ until $B$ is at $B'$. So far each picture on the way is similar to the first triangle, so the points are never on one line. Now $A$ and $B$ are in their places, and $C$ is somewhere on the left of the line from $A'$ to $B'$. There $C'$ is too. Move $C$ to $C'$ on a straight line. All of it is on the left.
:::

So for three points we know everything. All triangles fall into two kinds. Between two of the same kind there is always a way, and between the two kinds there is none.

:::read R:dev.top.connected.components.people-who-never-meet | Is a space nothing but its pieces side by side?
Three people on a line, on a circle and in the plane, who must never meet, and what the pieces of a space say about the space.
:::

Take a fourth point $D$, with the same rule: no three of the four points may ever lie on one line. Now there are four differences, the signs of $[ABC]$, $[ABD]$, $[ACD]$ and $[BCD]$. Four signs can be written in $16$ rows.

:::piece sixteen
:::

*Here you may cross the lines.* The drawing lights a row when it sees all four signs clearly. It skips pictures in which three points are on one line, or very nearly. How many rows can you light?

:::try seven
Two rows stay dark, whatever one does. Now forbid again that three points lie on one line, at every moment of a way. How many kinds of pictures are there, if two pictures are of the same kind when there is a way from one to the other? Do two pictures with the same row always belong to the same kind?
+++ A hint
Bring $A$, $B$ and $C$ to their places as before, and let the whole plane move with them, $D$ included. Then only $D$ is left. Where may it go?
+++ Another hint
Into how many regions do the three lines $AB$, $BC$ and $CA$ cut the plane? Are the regions convex?
+++ Ours
Shifting, turning and stretching move the whole plane, and they carry points of a line to points of a line. Only the last step, when $C$ goes to $C'$ alone, needs care. At each moment there is one map that is made of a linear map and a shift, leaves $A$ and $B$ where they are, and carries the old $C$ to the present one. It can be written down. Before this step let $D = A + r(B - A) + q(C - A)$. While $C$ moves, let $D$ be the point $A + r(B - A) + q(C - A)$ with the *same* numbers $r$ and $q$. So $D$ moves continuously. As $B - A$ and $C - A$ never have the same or opposite directions, the map can be undone. So it carries lines to lines and different points to different points, and no three points come to lie on one line.

So we may assume that $A$, $B$ and $C$ are in the same places in both pictures. The three lines through them cut the plane into seven regions: the triangle, three regions along its sides and three behind its corners. Each region is an intersection of half planes, so it is convex. If $D$ is in the same region in both pictures, it can go straight. If not, the two regions lie on different sides of one of the three lines, and then one of the signs $[ABD]$, $[ACD]$, $[BCD]$ is different, so there is no way.

So there are seven kinds for each of the two kinds of triangles, *fourteen in all*. Two pictures are of the same kind exactly if they have the same row of signs. So fourteen rows occur, and two do not.
:::

:::try dark
Find the two dark rows, and a reason for them. Expand $[ABC] - [ABD] + [ACD] - [BCD]$.
+++ Ours
Multiplied out, $[ABC] = (AB) + (BC) + (CA)$, where $(PQ)$ is short for $p_1q_2 - p_2q_1$. Note that $(QP) = -(PQ)$. So
$$[ABC] - [ABD] = (BC) + (CA) - (BD) - (DA),$$
$$[ACD] - [BCD] = (AC) + (DA) - (BC) - (DB).$$
The sum is $0$. If the four signs were $+, -, +, -$, four positive numbers would have the sum $0$. So this row is impossible, and the opposite row $-, +, -, +$ is too. These are two rows, and we have seen that fourteen others occur. So there are no more dark ones.
:::

:::law Four points
All pictures of four points $A, B, C, D$ in the plane, no three of them on one line, fall into fourteen pieces. There is a way from one picture to another exactly if the four signs agree.
:::

With $200$ points it seems to be only more work. One writes down on which side each point lies of each line through two others. If two pictures have the same table, there should be a way from one to the other. Gerhard Ringel asked in 1956 whether this is so. Keep the question.

# Four sticks
@ Can something other than a difference stand in the way?

Join four sticks by hinges to a closed frame. Lay it on the table, and nail down one stick, $AB$. The others may move, and they may pass over each other. Can the frame be brought into the shape of its mirror image without lifting it off the table?

:::piece sticks
:::

*Pull the hinges $C$ and $D$ until the frame covers the pale one.* If one hinge is stuck, pull the other. Then take other sticks.

With some sticks it can be done and with others it seems to be impossible. This is strange. For the three points there was an obvious wall. Here nothing is forbidden, no line must not be crossed, and still one does not get across. What is the difference between here and there?

Some frames can lie completely flat, with all four sticks on one line, for example if all sticks are equal. Let us leave these aside for the moment.

:::try diagonal
Watch the diagonal $AC$. The sticks have the lengths $|AB| = a$, $|BC| = b$, $|CD| = c$, $|DA| = d$. Which lengths $x$ can the diagonal have? If $x$ is given, how many shapes of the frame are there, if one calls two shapes the same when one can be laid on the other by turning and shifting?
+++ A hint
The diagonal cuts the frame into two triangles, one with the sides $a, b, x$ and one with $c, d, x$.
+++ Ours
A triangle with the sides $a, b, x$ exists exactly if $|a - b| \le x \le a + b$, if we also allow flat ones. So $x$ runs over the interval from the larger of $|a - b|$ and $|c - d|$ to the smaller of $a + b$ and $c + d$.

Lay the diagonal on a line. If neither triangle is flat, $B$ can lie on either side of it, and so can $D$. These are $2 \cdot 2 = 4$ shapes for each $x$. At the ends of the interval one of the triangles is flat, and its corner lies on the line through $A$ and $C$. It is only one, because we have left aside the frames that lie flat as a whole. So at each end there are only two shapes.
:::

So the space of all shapes is built from four copies of an interval, one for each choice of the two sides. Along each copy the frame moves without jumps, up to the ends. For the length $x$ is never $0$: this would need $a = b$ and $c = d$, and then the frame could lie completely flat. Put $A = (0, 0)$ and $C = (x, 0)$. Then
$$B = \left(p, \pm\sqrt{a^2 - p^2}\right) \quad\text{with}\quad p = \frac{a^2 + x^2 - b^2}{2x},$$
and $D$ is given by the same formula with $d$ and $c$ in place of $a$ and $b$. These points depend continuously on $x$. Where a triangle is flat, its root is $0$, and the two signs give the same point. If one then turns the frame about $A$ until $AB$ is back in its nailed place, this too depends continuously on $x$.

Inside the interval nobody can change from one copy to another. The side of $B$ is something that no small step changes, as long as the triangle $ABC$ is not flat, and the same holds for $D$. *Only at the ends of the interval are there doors.* Each end belongs to one of the triangles: it is flat there, and its corner may choose a new side.

:::try doors
There are four copies, and at each end a door for $B$ or a door for $D$. Which copies hang together? When can the frame be brought into its mirror image?
+++ A hint
There are two cases. The two doors may be for the same triangle or for different ones.
+++ Ours
*Both doors are for the same triangle, say for $B$.* Then $B$ can change its side as often as one likes, and $D$ never can. The four copies fall into two pairs, and there is no way from one pair to the other. In the mirror image $D$ is on the other side. So the frame cannot be brought there.

*The doors are for different triangles.* Then start with $B$ above and $D$ above. Go to the end with the door for $B$, and come back with $B$ below. Go to the other end, and come back with $D$ below. Go on in this way, and you pass through all four copies and come back to the first. All shapes form one closed circuit, and the mirror image lies on it.
:::

:::piece doors
:::

*Each of the four lines is one copy of the interval, and the point is the shape that you see.* Follow a circuit. Which of the gold doors does it pass?

In the first case we have found the difference: *the side on which $D$ lies*. It cannot be seen on the table at once, because the diagonal is not a stick. And if there is no such difference, we have a way. Again there is nothing else that can stand in the way.

Which sticks lead to which case can be said in one line.

:::try shortest
Let no choice of signs make $\pm a \pm b \pm c \pm d$ equal to $0$, and let the frame exist. Show that there are two pieces exactly if the shortest and the longest stick together are shorter than the other two together.
+++ A hint
The lower door belongs to the triangle with the larger difference of $|a - b|$ and $|c - d|$. The upper door belongs to the one with the smaller sum of $a + b$ and $c + d$. When is it the same triangle?
+++ Another hint
Let the triangle $a, b$ have both doors, with $b \le a$. Write down the inequalities for $c$ and $d$ in both orders.
+++ Ours
*Two pieces.* Let the doors both belong to the triangle with the sides $a$ and $b$, and let $b \le a$. (Otherwise rename the sticks.) Then $a - b > |c - d|$ and $a + b < c + d$. The first says $b + c < a + d$ and $b + d < a + c$. So
$$b + a < c + d,\qquad b + c < a + d,\qquad b + d < a + c .$$
Add the first two, and $2b < 2d$ follows. Add the first and the third, and $b < c$ follows. The last two give $b < a$. So $b$ is the shortest stick. Whichever of the others is the longest, one of the three lines says that it is, together with $b$, shorter than the other two.

*Conversely* let the shortest stick be called $b$, and let $a$ be its neighbour at $B$. If $b$ and the longest are together shorter than the other two, then this holds all the more for $b$ and any other one. So the three lines hold. The last two say $a - b > |c - d|$, and the first says $a + b < c + d$. So both doors belong to the triangle with $a$ and $b$.
:::

:::law Two circuits or one
Let four sticks with the lengths $a, b, c, d > 0$ form a closed frame in the plane, and let none of the sums $\pm a \pm b \pm c \pm d$ be $0$, so that the frame can never lie completely flat. Its shapes form two separate circuits if the shortest and the longest stick are together shorter than the other two, and otherwise one single circuit. In the first case there is no way from a shape to its mirror image, and in the second there always is.
:::

Engineers call the condition after Franz Grashof.

:::answer 1
You have found ways, and you have proved that there are none. **When can one get from here to there, and what proves that one cannot?** What did one have to find each time?
:::

# Born in pairs
@ What does one meet between two pieces?

Until now the wall was in our way. It can also be what we are looking for.

Read the first law once more in the other direction. If a continuous function is negative at the time $0$ and positive at the time $1$, then it cannot be without zeros. So it has one. *There is no way around the zero, and this proves that the zero exists.* Whoever turns a frame into its mirror image has a flat triangle on the way. Whoever goes on in spite of a wall must meet it.

So whoever knows the pieces knows something about the wall. Let us try this with equations.

## The number of real solutions

The equation $x^2 + px + q = 0$ has two real solutions if $p^2 > 4q$, and none if $p^2 < 4q$. Move $p$ and $q$. How do the two solutions disappear? They come together, for a moment there is only one, and then there is none. *They go in pairs.*

:::piece roots
:::

*Here are the four roots of a polynomial of degree four, as points in the plane of complex numbers, and below them its graph.* Pull the roots. The coefficients are to stay real, so what is off the line has a mirror image. Get rid of two real roots.

Can it be done without a moment at which two roots are equal? Let $P_n$ be the set of all polynomials
$$x^n + c_{n-1}x^{n-1} + \dots + c_1 x + c_0$$
with real coefficients whose $n$ complex roots are all different. A way in $P_n$ is a motion in which each coefficient changes continuously. We want to know its pieces. We guess that the number of real roots is a difference that no small step can change. But is this so? The roots depend on the coefficients in a complicated way. For the degree five there is not even a formula with radicals that serves for all polynomials. For example, [the roots of $x^5 - 4x + 2$ cannot be written with radicals](A:fld.galois.quintic).

:::try closeroots
Let $p$ be in $P_n$, and draw a small disc around each root of $p$, so small that the discs do not meet. Show: if $q$ has the degree $n$, the first coefficient $1$, and all other coefficients near enough to those of $p$, then there is exactly one root of $q$ in each disc.
+++ A hint
Let $r$ be a root of $p$. Then $q(r)$ is a small number. And $q(r)$ is the product of the differences of $r$ and the roots of $q$.
+++ Ours
Let $\varepsilon$ be the radius of the smallest disc, and let $r$ be a root of $p$. As $p(r) = 0$, the number $q(r) = q(r) - p(r)$ is as small as we like if the coefficients of $q$ are near enough to those of $p$. Let $|q(r)| < \varepsilon^n$, for each of the $n$ roots $r$. By [the fundamental theorem of algebra](A:ana.complex.fundamental-algebra) every polynomial of degree at least $1$ has a complex root. Split off one factor $x - s$ after the other, and $q$ is a product of $n$ such factors. With its roots $s_1, \dots, s_n$, where some may be equal, we have
$$|q(r)| = |r - s_1| \cdot |r - s_2| \cdots |r - s_n| .$$
If all factors were at least $\varepsilon$, the product would be at least $\varepsilon^n$. So some $s_j$ is nearer to $r$ than $\varepsilon$ and lies in the disc of $r$. So each of the $n$ discs contains a root of $q$. As $q$ has only $n$ roots and the discs do not meet, there is exactly one in each.
:::

No formula was needed, and no derivative. *Roots move without jumps* as long as they are all different.

:::try staysreal
Now let $p$ and $q$ be real. Show that $q$ has as many real roots as $p$, if it is near enough to $p$.
+++ A hint
If $s$ is a root of a real polynomial, so is its mirror image $\overline s$. Choose the discs well.
+++ Ours
Make the discs so small that those around roots off the real line do not meet the line, and let them all have the same radius. Let $r$ be a real root of $p$, and $s$ the root of $q$ in its disc. The disc has its centre on the line, so $\overline s$ lies in it too, and $\overline s$ is a root of $q$. But there is only one root in this disc. So $s = \overline s$, and $s$ is real. In the other discs no root is real. So the numbers agree.

A single real root cannot leave the line, *because it would have to leave to both sides at once*.
:::

So the number of real roots cannot change on a way in $P_n$. And again there is no other difference.

:::try pairsway
Let $p$ and $q$ in $P_n$ have the same number of real roots. Describe a way from $p$ to $q$ in $P_n$. In how many pieces does $P_n$ fall?
+++ A hint
Forget the coefficients. Move the roots, and keep the mirror images in step.
+++ Ours
Let both have $k$ real roots and $m$ pairs, so $k + 2m = n$. The real roots of $p$ are $r_1 < \dots < r_k$ and those of $q$ are $s_1 < \dots < s_k$. Move $r_j$ to $s_j$ on a straight line, all at the same time: at the time $t$ they are at $(1 - t)r_j + ts_j$, and this preserves the order. So they never meet.

Above the line there are $m$ different points, one of each pair. Bring them to their new places one after the other. Each has to avoid only finitely many points of the upper half plane, and it can go round them. (If a new place is still taken, let the one who sits there step aside first.) The points below the line are the mirror images.

At each moment the product of all factors $x - z$, with $z$ running through the roots, has real coefficients, and they change continuously. So this is a way in $P_n$. The number $k$ can be $n, n - 2, n - 4, \dots$ down to $1$ or $0$. So there are $\lfloor\frac n2\rfloor + 1$ pieces.
:::

:::law Real roots go in pairs
Real polynomials of degree $n$ with the first coefficient $1$ and $n$ different complex roots: there is a way between two of them exactly if they have the same number of real roots. On each way from a polynomial with more real roots to one with fewer, there is a moment with a multiple root.
:::

Look at what this says for somebody who has measured the coefficients. If a polynomial of degree five has five different real roots, then this remains true when each coefficient but the first is a little wrong. Nothing needs to be calculated again. The number of real roots is safe against small errors as long as all roots are different. It is in danger only at the wall, where some of them are equal.

:::try tangent
A line cuts the curve $y = x^4 - 3x^2 + x$ in four points. Move the line in any way you like, never upright, until it does not meet the curve at all. Show that at some moment it was a tangent of the curve.
+++ Ours
The line $y = mx + b$ meets the curve where $x^4 - 3x^2 + (1 - m)x - b = 0$. While the line moves, $m$ and $b$ change continuously, and so do the coefficients. In the beginning there are four real roots, in the end there are none. So at some moment there is a multiple root. But we need a real one. So look at the *first* moment with a multiple root. (There is a first one. Near a moment without a multiple root there are only such moments, as the discs show.) Before it all roots are different, so all four are still real. At this moment each root is as near as one likes to roots of a moment before, by the same calculation with the product. So it is real as well. So there is a real multiple root $r$. Then the difference between the curve and the line is $(x - r)^2h(x)$ with a polynomial $h$. Divide it by $x - r$. What is left, $(x - r)h(x)$, is the slope of the chord of the curve from $r$ to $x$ minus the slope of the line, and it tends to $0$ when $x$ tends to $r$. So the line is the tangent of the curve at $r$.
:::

In the last answer there was a small trap. For other polynomials of degree four two roots off the line may become equal too, and nobody sees it in the graph. So a multiple root alone does not give a tangent. We began with four real roots and took the first moment with a multiple root. This guarantees that the multiple root is real.

# Two wagons
@ Can one way prove that there is no other?

Two roads lead from the town $A$ to the town $B$. They wind through the hills. Two friends have gone from $A$ to $B$, each on their own road, tied together by a rope of $20$ metres. The rope did not tear. They may have waited for each other, and even gone back a little.

Now two wagons are to pass. One goes from $A$ to $B$ on the first road, the other from $B$ to $A$ on the second. Each carries a round load with a radius of $11$ metres, and its middle is always on the road.

:::piece wagons
:::

*Bring the wagons past each other.* You may let either of them wait or go back.

Nobody gives us a map of the roads. All that we know is a story about two friends and a rope. Can one conclude something about the wagons from it?

:::try square
Describe the place of the two wagons by a single point. Do the same for the friends. What would it mean that the wagons are at some moment at the same two places as the friends were at some other moment?
+++ A hint
Let $s$ be how much of the first road is behind you when you come from $A$, as a number from $0$ to $1$, and $t$ the same for the second road.
+++ Ours
A pair of places, one on each road, is a point $(s, t)$ of a square. The friends begin at $(0, 0)$ and end at $(1, 1)$. The wagons begin at $(0, 1)$ and are to end at $(1, 0)$. Both are ways in the same square, from corner to opposite corner. If the two ways have a point in common, then there is a place on the first road and a place on the second where first the friends were and then the wagons. The two places are at most $20$ metres apart, as the rope did not tear. But the middles of the two loads must have a distance of at least $22$ metres. So they collide.
:::

:::piece pairs
:::

*The same roads again, and beside them the square.* The green line is the way of the friends, and the gold line is yours. Grey shows roughly where the loads would overlap. For each small square this was tested at only one pair of places, at its middle or a little beyond.

So everything depends on this: two ways in a square, each from a corner to the opposite one, must meet. Whoever draws it believes it. But a way may turn back, cross itself, and wind through the square in a manner that no pencil can follow.

:::law The crossing
In the square let one way lead from the left side to the right side, and another one from the lower side to the upper side. Then they have a point in common.
:::

There is a theorem that tells us that something exists in a square: [each continuous map of the square to itself leaves some point where it is](A:top.loops.brouwer). This is Brouwer's theorem. (It is usually told for a disc. Stretch each radius of the disc evenly until it ends on the rim of the square around it. This is a continuous map $H$ from the disc to the square, and it can be undone continuously. If $F$ is a continuous map of the square to itself, then $H^{-1}FH$ is one of the disc, so it leaves some point $z$ where it is. Then $F$ leaves $H(z)$ where it is.) To use it, one has to make a map out of two ways that miss each other.

:::try missing
Let the square consist of all points with coordinates from $-1$ to $1$. Let $h(s)$ go from left to right and $v(t)$ from below to above, with $s$ and $t$ running from $-1$ to $1$. Suppose that $h(s) \ne v(t)$ for all $s$ and $t$. Let $N(s, t)$ be the larger of the two numbers $|h_1(s) - v_1(t)|$ and $|h_2(s) - v_2(t)|$. Show that the map
$$F(s, t) = \left(\frac{v_1(t) - h_1(s)}{N(s, t)},\ \frac{h_2(s) - v_2(t)}{N(s, t)}\right)$$
leaves no point where it is.
+++ A hint
Where in the square do all values of $F$ lie? So where would such a point have to be?
+++ Another hint
Look at one side, for example $s = -1$. There $h_1(s) = -1$. Which sign has the first coordinate of $F$?
+++ Ours
As the ways miss each other, $N$ is never $0$, and $F$ is continuous. One of the two coordinates of $F(s, t)$ is always $1$ or $-1$, and the other is not larger in size. So all values lie on the border of the square. A point with $F(s, t) = (s, t)$ would lie on the border too.

- If $s = -1$, then $h_1(s) = -1$. The first coordinate of $F$ is $\frac{v_1(t) + 1}N \ge 0$, and not $-1$.
- If $s = 1$, then $h_1(s) = 1$. The first coordinate is $\frac{v_1(t) - 1}N \le 0$, and not $1$.
- If $t = -1$, then $v_2(t) = -1$. The second coordinate is $\frac{h_2(s) + 1}N \ge 0$, and not $-1$.
- If $t = 1$, then $v_2(t) = 1$. The second coordinate is $\frac{h_2(s) - 1}N \le 0$, and not $1$.

So no point stays where it is. This contradicts Brouwer's theorem. So the two ways meet.
:::

This proof of [the crossing](A:top.second-proofs.crossing) is due to Ryuji Maehara, and the story of the wagons comes from N. Konstantinov. The friends go from the left side to the right side, from the corner $(0,0)$ to $(1,1)$. The wagons, if one lets their film run backwards, go from the lower side to the upper side, from $(1, 0)$ to $(0, 1)$. *So the wagons collide, on whatever roads.* The way of the friends is itself the wall that the wagons cannot pass.

:::read R:dev.top.turns.zero-inside.five-rounds | What can a turning number prove?
There Brouwer's theorem is proved, by counting how often a point goes round.
:::

One can also turn the story round. Suppose that two wagons with loads of radius $11$ metres have passed each other on these roads. Then no two friends with a rope of $20$ metres can go together from $A$ to $B$. *A way in one task is a proof that there is no way in the other.* Nobody has to look for a hidden difference.

:::try boards
Four towns lie on the outer rim of a board, in the order $A, B, C, D$. One road is to join $A$ to $C$, and another one $B$ to $D$, and the two must have no point in common. On a round board this is impossible, by the law. (Move the points of the rim along the rim until the board can be laid on a square with one town on each side, and let each point inside move with its radius.) Is it possible on a round board with a hole in the middle? On the surface of a ring, a torus, from which a small disc has been cut out, with the towns on the rim of the cut?
+++ A hint
On the board with a hole, forget the hole.
+++ Ours
*With a hole it is impossible as well.* Two roads that avoid the hole and each other would also be two roads on the full board, where they must meet.

*On the torus it is possible.* Take a square whose opposite sides are glued, and cut a small disc out of the middle. Let $A$ be on the right of the disc, $B$ above, $C$ on the left and $D$ below. The road from $A$ goes to the right until it reaches the side of the square, appears on the left side, and comes to $C$ from the left. The road from $B$ goes up, appears below, and comes to $D$ from below. The first stays on the horizontal line through the middle, the second on the upright line, and these two lines meet only in the middle, where the disc is missing.

If the towns stand elsewhere on the rim, in the same order, look at the surface from the side on which this order runs against the clock. Then push the points of the rim along the rim until the towns are at the four places, and let the push die out in a narrow strip around the rim. The rest of the surface stays as it is, and roads without a common point stay without one.

A hole gives a road more to go around, but no more freedom than there was without the hole. A handle gives something new. So the law of the crossing is a statement about the board and not about roads.
:::

# Nobody is the tallest
@ What follows if one knows only what is near?

Finitely many people stand on a square. Each holds hands with some of the others, at least with one. They notice something odd: *each of them is exactly as tall as the average of those whose hands they hold.*

:::try tallest
What can you say about their heights? What do you have to know about the hands?
+++ A hint
Look at the tallest person, or at one of the tallest.
+++ Ours
Let $M$ be the greatest height, and let Ann have it. The people whose hands she holds are at most as tall as $M$, and their average is $M$. So each of them has the height $M$. The same holds for those whose hands *they* hold, and so on. So everybody to whom a chain of hands leads from Ann is as tall as she is.

If from each person a chain of hands leads to every other, *all are equally tall*. If not, put two people into the same group if a chain of hands leads from one to the other. Then within each group all are equally tall, and two groups may differ.
:::

Nobody has measured anything, and nobody has looked farther than to the next one. What everybody knows about their neighbours decides about all, if they hang together.

We did the same with the times from $0$ to $1$. There, too, we knew only what happens near each time. But between two people there is a next one, and between two times there is not. What takes the place of the chain of hands?

## In one piece

Let us collect what the halving has shown. If the times are coloured, and each time has a small stretch around it in its own colour, then there is only one colour. This can be asked of any set $X$ in the plane or in space, or of any set of pictures or polynomials for which we know what *near* means.

:::found
A set $X$ is *in one piece* if it has a point, and if there is no way to paint it with two colours, both of them used, so that each point has a neighbourhood in $X$ in its own colour.
:::

A *neighbourhood* of $x$ in $X$ contains all points of $X$ whose distance from $x$ is less than some positive number. How small this number is does not matter, and it may be different for each point.

:::piece paint
:::

*Use both colours, and leave no gold seam.* On the seam are the points that have the other colour as near as one likes. For which sets can it be done?


The usual word is *connected*. The set of all triangles $ABC$ is not in one piece: paint a triangle red if $C$ is on the left, and blue if it is on the right. *A painting of this kind is precisely what we have called a difference.* And from this comes the tool that replaces the chain of hands.

:::law What spreads
Let $X$ be in one piece. Suppose that some property holds for at least one point of $X$. Suppose that, wherever it holds, it holds for all near points too, and wherever it fails, it fails for all near points too. Then it holds for all points of $X$.
:::

*Proof.* Paint a point red if the property holds and blue if it fails. Each point has a neighbourhood in its own colour, and red is used. So blue is not. $\square$

One has to be careful with the second condition, for it is easily forgotten. That a property spreads is not enough. It must not get lost at a limit either.

:::law No value is left out
Let $X$ be in one piece, and let $f$ be a continuous real function on $X$. If $f$ takes a value below $c$ and a value above $c$, then it takes the value $c$.
:::

*Proof.* If not, paint $x$ red if $f(x) < c$ and blue if $f(x) > c$. All points are painted, both colours are used, and near each point $f$ stays on the same side of $c$. This cannot be in a set in one piece. $\square$

This is the wall once more, and now $X$ may be any set in one piece. If the temperature changes along the equator without jumps, there are at each moment two opposite points with the same temperature. For take the difference between the temperature here and the one at the opposite point. At the opposite point it is the negative of what it is here. If it is $0$ here, we are done. Otherwise it is below $0$ at one of the two points and above $0$ at the other, and the equator is in one piece. So somewhere it is $0$.

:::try drum
Let $G$ be an open set in the plane, in one piece. Let $u$ be a continuous real function on $G$ such that for each point $x$ the value $u(x)$ is the average of $u$ over each small circle about $x$. (The temperature inside a plate is like this when it no longer changes, if the plate conducts heat equally well everywhere and in every direction, and gets or loses heat only at its rim. The height of a soap film that is nearly flat is so nearly.) Show: if $u$ has a greatest value somewhere in $G$, then $u$ is constant.
+++ A hint
The property is "$u(x) = M$", where $M$ is the greatest value. Check both conditions. For one you need the average, for the other only that $u$ is continuous.
+++ Ours
*It spreads.* Let $u(x) = M$. On each small circle about $x$ the values are at most $M$, and their average is $M$. If one value were smaller, all values near it on the circle would be smaller too, since $u$ is continuous, and the average would be less than $M$. So $u = M$ on each small circle about $x$, that is, at all points near $x$.

*Its failure spreads.* If $u(x) < M$, then $u < M$ near $x$, as $u$ is continuous.

By assumption it holds somewhere. So $u = M$ everywhere in $G$.
:::

Take such a plate that is bounded, and whose inside is in one piece, and let the temperature be continuous up to the rim. The plate with its rim is closed and bounded, so there is a hottest place. And [the hottest places are on the rim](A:ana.pde.maximum) and nowhere else, if the plate is not equally warm everywhere. It is the story of the tallest person again, without a next one.

:::try agree
Let $f$ and $g$ be real functions on an open interval. Suppose that near each point $a$ each of them is given by a power series in $x - a$. Suppose that they agree on some small stretch, however short. Show that they agree everywhere. Which property will you let spread?
+++ A hint
"$f(a) = g(a)$" will not do, for two curves may cross. Take "they agree near $a$".
+++ Another hint
That its failure spreads is the harder half. Suppose that there are points as near to $a$ as you like near which $f$ and $g$ agree. What do you know about all derivatives at $a$?
+++ Ours
Say that $a$ is *good* if $f$ and $g$ agree on some stretch around $a$. If $a$ is good, all points of this stretch are good.

Now let $a$ not be good. Suppose that there were good points as near to $a$ as one likes. At each of them all derivatives of $f$ and $g$ agree. The derivatives of a function given by a power series are continuous, so all derivatives agree at $a$ as well. But the coefficients of the power series are $\frac{f^{(k)}(a)}{k!}$. So $f$ and $g$ have the same series at $a$, and they agree near $a$. Then $a$ would be good. This is a contradiction. So near $a$ no point is good.

There is a good point, and an interval is in one piece. So all points are good.
:::

So such a function is a very rigid thing. Whoever knows it on a millimetre knows it everywhere.

## Is there always a way?

Now back to the ways. If there is a way from $x$ to $y$ in $X$, then no painting of $X$ can give them different colours, for along the way the colour cannot change. *But if no painting separates them, is there a way?* We know this for triangles, frames and polynomials. Each time we have found the way itself. Can one save this work?

:::try reach
Suppose that each point of $X$ has a neighbourhood in $X$ in which ways lead from each point to every other. Let $x$ be a point of $X$. Show: if there is no way from $x$ to $y$, then there is a painting that gives them different colours.
+++ A hint
If $x$ is red, which points must be red too? Try to paint only those red.
+++ Ours
Paint red all points to which a way leads from $x$, and blue all others. Then $x$ is red and $y$ is blue.

Let $z$ be red, and take its neighbourhood from the assumption. Whoever can come to $z$ can go on to each point of it. So all of it is red. Let $z$ be blue. If a point $w$ of the neighbourhood were red, one could come to $w$ and go on to $z$. So all of it is blue. *Each point has a neighbourhood in its own colour.*
:::

:::law A way or a difference
Let each point of $X$ have a neighbourhood in $X$ in which ways lead from each point to every other. Let $x$ and $y$ be points of $X$. Then either there is a way from $x$ to $y$, or there is a painting of $X$ with two colours, in which each point has a neighbourhood in its own colour, and in which $x$ and $y$ have different colours. Never both.
:::

In an open set of the plane the assumption is always true. Around each point there is a disc inside the set, and in a disc one can go straight. So an open set in the plane that is in one piece [can be walked through from each point to each other](A:top.connected.components), be it ever so winding.

Our three sets have the property too. If one moves the points of a picture only a little, no three come onto one line, so one can go straight to every near picture. For the same reason one can go straight to every near polynomial. The shapes of a frame form circuits, and one walks along them. So somebody who looks for a way from one picture to another, and does not find one, need not despair. *Either there is a way, or there is a difference to be found.* It does not say which, and it does not say how.

:::answer 2
**When can one get from here to there, and what proves that one cannot?** What can you add to your first answers? Which assumption on the space did you need?
:::

# The moth
@ Can there be no difference, and still no way?

A moth flies round a lamp. It comes nearer with every round, but it never flies nearer than one metre. It begins two metres away. After one round the distance is one and a half metres, after two rounds one and a third. In coordinates: after $v$ rounds let $\varphi = 1 + v$. Then the moth is in the direction of the angle $\varphi$, counted in full turns from the east, and its distance from the lamp is $1 + \frac1\varphi$.

:::piece moth
:::

*Move the slider to the right.* The moth flies faster and faster. The first round takes half of the time from $0$ to $1$, and each round takes half as long as the one before. The slider ends after $24$ rounds, but the moth flies on. At the time $1$ all of its infinitely many rounds are over. Where is it then?

Let $S$ be the path of the moth, and $K$ the circle with the radius $1$ around the lamp. Let $X$ consist of both.

:::try winding
Show that $X$ is in one piece.
+++ A hint
In which colours can $S$ be painted? What does a point of $K$ see in its neighbourhood?
+++ Ours
Let $X$ be painted, each point with a neighbourhood in its own colour. On $S$ one can fly from each point to every other. So all of $S$ has one colour, say red. Let $z$ be a point of the circle $K$. In each round the moth flies through the direction of $z$, at the distances $1 + \frac1\varphi$ that tend to $1$. So in each neighbourhood of $z$ there are points of $S$, and they are red. So the neighbourhood of $z$ in its own colour is red, and $z$ is red. Blue is not used.
:::

So no painting separates the moth from the circle. There is no difference between here and there. And the way?

:::try landing
Show that there is no way in $X$ from a point of $S$ to a point of $K$.
+++ A hint
Such a way would come to $K$ at a first moment. What has it done before?
+++ Another hint
Before this moment it was on $S$, and there the angle $\varphi$ is a continuous function of the time. What does $\varphi$ do, and what follows for the direction in which one sees the moth from the lamp?
+++ Ours
Suppose that there is such a way. The distance from the lamp is a continuous function of the time. It is greater than $1$ at the beginning and $1$ at the end. Let $t_0$ be the first moment at which it is $1$. (There is a first one, since at the limit of such moments the distance is $1$ too.) Before $t_0$ the way runs on $S$. There the distance is $r = 1 + \frac1\varphi$, so $\varphi = \frac1{r - 1}$ is a continuous function of the time. When the time tends to $t_0$, the distance $r$ tends to $1$, and $\varphi$ grows beyond all bounds.

So between each moment before $t_0$ and $t_0$ itself, $\varphi$ passes infinitely many whole numbers $n$, and infinitely many numbers $n + \frac12$. So as near to $t_0$ as one likes, the way is at points in the direction east of the lamp, and at points in the direction west. At $t_0$ the way is at one point $z$ of $K$, and near $t_0$ it must be near $z$. But the points of the first kind tend to the east point of the circle and those of the second kind to the west point. No $z$ is near both. This is a contradiction.
:::

The moth arrives nowhere. It is not that something stands in its way. At the time $1$ every place on the circle has the same right to be the end, and a way can have only one.

So there is a third possibility: *no way, and no difference*. The law "A way or a difference" does not forbid it, because here its assumption fails. Where? At the points of the circle. In a small neighbourhood of such a point one sees a piece of the circle and infinitely many pieces of the moth's path, one behind the other. From one to the next there is no way inside the neighbourhood.

:::read R:dev.top.connected.building.no-first-step | Can a space be in one piece although one cannot walk across it?
The best known example of this kind, and what one can say in general about points that are added to a space.
:::

## Small hops

The moth would reach the circle at once if it were allowed a tiny hop at the end. Perhaps this is what "in one piece" means: that one gets everywhere in hops, however small they have to be.

For a number $\varepsilon > 0$ an *$\varepsilon$-chain* from $x$ to $y$ in $X$ is a finite row of points of $X$ that begins with $x$ and ends with $y$, in which each point is closer to the next one than $\varepsilon$.

:::try hops
Let $X$ be in one piece. Show that for each $\varepsilon > 0$ there is an $\varepsilon$-chain in $X$ from each point to every other. Is the converse true? Look at the fractions, and at the set that consists of the two curves $y = 0$ and $y = \frac1x$ for $x > 0$.
+++ A hint
For a fixed $\varepsilon$ and a fixed $x$ paint those points red to which an $\varepsilon$-chain leads.
+++ Ours
Fix $x$ and $\varepsilon$. Paint a point red if an $\varepsilon$-chain leads from $x$ to it, and blue if not. Two points at a distance less than $\varepsilon$ have the same colour, because a chain can be lengthened by one hop. So each point has a neighbourhood in its own colour. As $x$ is red and $X$ is in one piece, everything is red.

*The converse is false.* Between two fractions there is a chain of fractions with hops as small as one likes. But the fractions are not in one piece: paint those below $\sqrt2$ red and the others blue. The two curves come as near to each other as one likes far on the right, so one can hop from one to the other. But each of them can be painted in a colour of its own.
:::

In both examples something runs away: to a hole at $\sqrt2$, or to the far right. If this cannot happen, small hops tell the truth.

:::try together
Let $X$ be a closed and bounded set in the plane, not empty, and for each $\varepsilon > 0$ let there be an $\varepsilon$-chain in $X$ between any two points. Show that $X$ is in one piece.
+++ A hint
Suppose that there is a painting. How far apart are the red and the blue points?
+++ Ours
Suppose that $X$ is painted with both colours, and each point has a neighbourhood in its own colour. Suppose that there were pairs of a red point $r_n$ and a blue point $b_n$ with distances that tend to $0$. As $X$ is closed and bounded, a part of the sequence $r_1, r_2, \dots$ converges to a point $z$ of $X$. The same part of the sequence $b_1, b_2, \dots$ converges to $z$ too. So in each neighbourhood of $z$ there would be points of both colours. This is a contradiction.

So there is $\delta > 0$ such that each red point has at least the distance $\delta$ from each blue one. But then no $\delta$-chain leads from a red point to a blue one. For somewhere it would have to change the colour in one hop.
:::

:::law Small hops
A closed and bounded set in the plane, not empty, is in one piece exactly if one can come from each of its points to every other in hops as small as one likes, all of them inside the set.
:::

This explains what the word promises and what it does not. A set in one piece holds together *for everybody who sees only down to some smallest size*. Whatever this size is, the late rounds of the moth come closer to the circle than that, so at this size the moth's path and the circle hang together. (The drawing above stops after finitely many rounds, so through the lens a gap can still be seen.) That there is a single motion which does it without any hop is a stronger statement, and for the moth it is false.

# The same table
@ Does the difference that we can see tell everything?

Now we can take up Ringel's question. Somebody has marked finitely many points on a sheet of paper, with numbers. For each three of them we write down whether one turns left or right when one goes from the first to the second and on to the third, or whether they lie on one line. That is the *table* of the picture. In the first chapter it was forbidden that three points lie on one line. Now it is allowed, and the table records it. The example below answers this broader question. For pictures with no three points on one line it decides nothing.

On a way that is allowed, the table must not change. So points that lie on one line stay on one line, and others never come onto one.

Two pictures have the same table. Is there a way from one to the other? For three and four points in general position we have proved it. For few points it is true: a theorem says so for all tables with at most eight points, if the points do not all lie on one line.

The space of all pictures with a given table is of the harmless kind that we know. It is described by finitely many equations and inequalities between polynomials, and near each point of such a set there are always ways. We take this theorem on trust. The proof for the thirteen points below does not need it. So there are only two possibilities. Either there is a way, or there is a difference. *If there is no way, the pictures must differ in something that the table does not say.* What could that be?

## Thirteen points

:::piece thirteen
:::

*Bring the first picture into the second without changing the table.* The thirteen points depend on three numbers $s$, $t$ and $u$. The table has $286$ entries, one for each three points. You are told how many are different from those of the first picture.

The picture was found by Yasuyuki Tsukamoto. It is made in this way. The points $1$, $2$, $3$ are the corners of a triangle, and $4$ lies inside. Then there are three free choices, and all other points follow with a ruler:

- $5$ is chosen on the line $13$, the point $7$ on the line $23$, and $9$ on the line $12$.
- $6$ is where $25$ and $14$ meet, and $8$ is where $17$ and $24$ meet.
- $10$ is where $79$ and $36$ meet, and $11$ is where $89$ and $45$ meet.
- $12$ is where the line through $1$ and $10$ meets $45$, and $13$ is where the line through $1$ and $11$ meets $36$.

To calculate with it, describe a point by three weights $(a, b, c)$. Think of the triangle as a light plate. Put the weights $a$, $b$, $c$ on the corners $1$, $2$, $3$. The point is where the plate balances. So $(1,1,0)$ is the middle between the corners $1$ and $2$, and $(1,2,0)$ is nearer to the corner $2$. Doubling all three weights changes nothing, so only their ratio matters. If the first weight is $0$, the point lies on the line $23$. If two points have the same ratio of the second to the third weight, they lie on one line with the corner $1$. The corners are $(1,0,0)$, $(0,1,0)$ and $(0,0,1)$. The point $4$ can be given the weights $(1,1,1)$, if one measures the weights at each corner in a suitable unit. Then
$$5 = (s, 0, 1), \qquad 7 = (0, t, 1), \qquad 9 = (1, u, 0) .$$

Three points lie on one line exactly if the determinant of their weights is $0$. Its sign says on which side the third one lies, if the total weight of each point is positive and the corner $3$ lies on the left of the way from $1$ to $2$, as in the picture. For let $\lambda_1, \lambda_2, \lambda_3$ be the units at the corners, all positive, and let $T_1, T_2, T_3$ be the total weights of three points, measured with these units. Let $W$ be the matrix whose rows are the three rows of weights. Multiply its columns by the units and divide its rows by the total weights. Then multiply it from the right by the matrix with the rows $(x_i, y_i, 1)$, where $(x_i, y_i)$ are the corners. The rows of the product are the coordinates of the three points, each with a $1$ at the end. The determinant of such a matrix is the bracket of the first chapter, that is, twice the signed area. As the determinant of a product is the product of the determinants, the bracket of the three points is
$$[123] \cdot \frac{\lambda_1\lambda_2\lambda_3}{T_1T_2T_3} \cdot \det W.$$
(A negative weight pulls upwards. If the total of a point is negative, change the signs of all its three weights. If the total is $0$, there is no such point in the plane.) All other points can be calculated, and then so can every entry of the table.

:::try ruler
Calculate the weights of the points $6$, $8$ and $10$.
+++ A hint
The line through $1$ and $4$ consists of the points whose second and third weight are equal. What is true of the points on $25$, on $17$, on $24$ and on $36$?
+++ Ours
On the line $25$ the first weight is $s$ times the third, and on $14$ the second and the third are equal. So $6 = (s, 1, 1)$. On $17$ the second weight is $t$ times the third, and on $24$ the first and the third are equal. So $8 = (1, t, 1)$.

On $36$ the first weight is $s$ times the second. A point on $79$ has the weights $\lambda(1, u, 0) + \mu(0, t, 1) = (\lambda, \lambda u + \mu t, \mu)$. So we need $\lambda = s(\lambda u + \mu t)$, that is, $\lambda(1 - su) = \mu st$. Take $\lambda = st$ and $\mu = 1 - su$. Then the second weight is $stu + t - stu = t$, and $10 = (st,\ t,\ 1 - su)$.
:::

In the same way one finds
$$12 = (s + t - st - s^2u,\ t,\ 1 - su)$$
and, with $k = t - u + su$ for short,
$$13 = (sk,\ k,\ 1 - u + su) .$$
Now comes the entry of the table on which everything depends. It belongs to the points $9$, $12$ and $13$. Their determinant is
$$u\,(1 - 2s)\,(1 - 2t + tu - su).$$

:::try half
The first picture has $s = \frac14$, $t = \frac7{12}$, $u = \frac13$. The second has $s = \frac7{12}$, $t = \frac5{12}$, $u = \frac13$. A calculation shows that all $286$ entries agree, and that the points $9$, $12$, $13$ are not on one line. Show that there is no way from the first to the second on which the table does not change.
+++ A hint
What would happen at the moment when $s = \frac12$?
+++ Another hint
Is $s$ defined for *every* picture with this table, and does it change continuously? Use areas.
+++ Ours
Take any picture on such a way. The point $4$ is inside the triangle $123$ as before, because the table says so. So one can choose the units of the weights such that $4 = (1,1,1)$, and the change of units is continuous. The points $5$, $7$ and $9$ are on their lines, so they give numbers $s$, $t$, $u$. For example
$$s = \frac{[523]\,[124]}{[125]\,[423]} ,$$
with the brackets from the first chapter. None of these four brackets is ever $0$, because in the table these triples are not on one line. So $s$ is a continuous function on the way. All other points follow with the ruler. In the table neither $1$, $3$, $7$ nor $1$, $4$, $8$ are on one line. So $t$ is neither $0$ nor $1$, and then none of the rows of weights that we have calculated is $(0, 0, 0)$. So the points have these weights, up to factors that are not $0$.

The determinant of $9$, $12$ and $13$ is never $0$ on the way. So $1 - 2s$ is never $0$. At the beginning it is $\frac12$ and at the end it is $-\frac16$. No continuous function does this without a zero. So there is no way.
:::

:::law The same table and no way
There are two pictures of thirteen numbered points in the plane, with some triples of points on one line, that have the same table, and such that every way from one to the other changes the table.
:::

What was the difference? It is the sentence "$s$ is less than $\frac12$". In the first picture it is true, in the second it is false, and on no way that leaves the table alone can it change. It says something about the picture that one cannot read off from any three points. *It follows from the whole table that $s$ is not $\frac12$, and the table does not say on which side it is.*

:::try product
In the table there is only the sign of the product $(1 - 2s)(1 - 2t + tu - su)$. Why can the points where a product is negative form two pieces? Describe a simpler set in the plane that shows the same, and compare it with the set of all $(x, y)$ with $x < 0$.
+++ Ours
A product is negative if one factor is negative and the other positive, and this can happen in two ways. To come from one to the other, both factors would have to change their sign at the same moment, or one after the other. In between the product would be $0$ or positive. The simplest example is the set of all $(x, y)$ with $xy < 0$. It consists of two quarters of the plane without the axes. Somebody who is told only that $xy$ is negative does not know in which quarter they are. But $x < 0$ alone describes a half plane. It is convex, so it is in one piece.

For three or four points, no three of them on one line, this cannot happen. When all but one of them have been brought to their places, a sign says on which side of *one line* the last one lies, and the regions that are left are convex.
:::

Nikolai Mnëv showed in 1988 that there is no limit to this. Count two pictures as the same if a map that carries lines to lines, and does not exchange left and right, leads from one to the other. Then the pictures with a given table can form a space that has, up to a deformation, the shape of any set that is described by finitely many equations and strict inequalities between polynomials with whole coefficients. So there are tables with as many pieces as one likes. And there are other questions of the same kind where nobody can expect a simple list of differences.

A chain of sticks in the plane with two free ends that does not cross itself can always be straightened, without the sticks passing through each other. Robert Connelly, Erik Demaine and Günter Rote published this in 2003. With a *tree* of sticks, where several meet at one hinge, it can be impossible. There are trees with two shapes and no way from one to the other. The number of pieces can grow exponentially with the number of sticks.

So the law "a way or a difference" is true, and in a certain sense it does not help. The difference exists. It may be as hard to find as the way.

# Your turn
@ Which way, and which difference?

## Four problems

For each of them one has to decide what to look for: a way, a difference, or something that spreads.

:::try pencils
**Two pencils and three.** Two straight wires, endless in both directions, hang in space. They may be moved, but at no moment may they meet or be parallel. Can the two be brought into the position of their mirror image? Now hang up three wires, any two of which do not meet and are not parallel. The same rule holds for any two of them. Can they be brought into the position of their mirror image? Try it with pencils, but think of them as endless.
+++ A hint
Lay the first wire on the ground and the second above it. By which angle must one turn the second to see the mirror image?
+++ Another hint
For three wires you need something that does not change. Choose a direction on each wire. With points $p_i$ on the wires and directions $u_i$ look at the sign of the determinant with the rows $u_1$, $u_2$ and $p_2 - p_1$. What does it do if you exchange the two wires, or turn a direction round?
+++ Ours
*Two wires can.* There is a line that meets both at right angles. Let it be upright. Then the first wire is horizontal, and the second one is horizontal at another height. Seen from above they cross at an angle $\theta$ between $0^\circ$ and $180^\circ$, measured from the first wire against the clock. In a mirror that contains the first wire and the upright line, one sees the first wire and the height unchanged, and the angle is $180^\circ - \theta$. So turn the second wire at its height until the angle is $180^\circ - \theta$. It never passes $0^\circ$ or $180^\circ$, so the wires are never parallel, and because of the heights they never meet. If another mirror is given, reflect the pair that you have now reached in the first mirror and then in the second. This leads to the image in the second mirror. Two reflections one after the other are a turn or a shift, and one can carry it out gradually, with both wires at once.

*Three wires cannot.* Let $s_{12}$ be the sign of the determinant with the rows $u_1$, $u_2$, $p_2 - p_1$. It does not depend on which points of the wires one takes, for another choice adds multiples of $u_1$ and $u_2$ to the last row. The determinant is $0$ only if the wires are parallel or lie in one plane, and in one plane they meet or are parallel. So it is never $0$. If one exchanges the wires, the first two rows are exchanged and the last one changes its sign, so $s_{21} = s_{12}$. If one turns the direction of one wire round, the sign changes.

Now take the product $s_{12}\,s_{13}\,s_{23}$. If one direction is turned round, two of the three factors change, and the product does not. So it belongs to the wires, whatever directions one has chosen. It does not change on any way. For near a given time one can choose on each wire the direction that makes an angle of less than $90^\circ$ with the direction at that time, and the point of the wire that is nearest to the origin. Near that time these directions and points move continuously, so the three determinants do too, and none of them is ever $0$. So near each time the product stays the same, and by the first law it is the same at all times. As $s_{ij} = s_{ji}$, it is also the same however the wires are numbered. But in a mirror each determinant changes its sign, so all three factors change, and so does the product. So there is no way.
:::

:::try rhombus
**Four equal sticks.** We have left out the frames that can lie completely flat. Let all four sticks have the same length, with $AB$ nailed to the table. Is there a way from each shape to every other one?
+++ A hint
There are three kinds of shapes. In one of them $B$ and $D$ are at the same place.
+++ Another hint
Each kind forms a circle. Where do two of the circles meet?
+++ Ours
Let the length be $1$. The points $B$ and $D$ both have the distance $1$ from $A$ and from $C$. If $A \ne C$, there are at most two such points. So there are three kinds of shapes:

1. $D = B$, and $C$ is anywhere on the circle about $B$.
2. $C = A$, and $D$ is anywhere on the circle about $A$.
3. $A \ne C$ and $B \ne D$. Then $B$ and $D$ are mirror images in the line $AC$, and the frame is a rhombus. So $D = A + (C - B)$, where $C$ is on the circle about $B$. We count all such shapes here, also if they are flat.

Each kind is a circle, so one can go round in it. The first and the second have the shape $D = B$, $C = A$ in common. The first and the third have the shape in common in which $B = D$ is the middle of $A$ and $C$. The second and the third have $C = A$ and $D = A + (A - B)$ in common. So there is a way from each shape to every other one, also to its mirror image. But here the space of shapes is not one circuit. It consists of three circles, any two of which touch at one point.
:::

:::try forms
**Bowls and saddles.** Look at all functions $f(x, y) = ax^2 + 2bxy + cy^2$ with $ac - b^2 \ne 0$. Two of them are to count as the same kind if one can be changed into the other by moving $a$, $b$ and $c$ without jumps, so that $ac - b^2$ is never $0$. How many kinds are there, and how do their graphs look?
+++ A hint
One difference is the sign of $ac - b^2$. If it is positive, can $a$ change its sign?
+++ Another hint
For $ac - b^2 < 0$ write $a = m + d$ and $c = m - d$.
+++ Ours
There are three kinds.

*Let $ac - b^2 > 0$.* Then $ac > b^2 \ge 0$, so $a$ is not $0$, and its sign cannot change. Let $a > 0$. Then $a f(x, y) = (ax + by)^2 + (ac - b^2)y^2$, so $f$ is positive except at $(0, 0)$. Conversely, if $f$ is positive except there, then $a = f(1, 0) > 0$, and $f(-b, a) = a(ac - b^2) > 0$. If $f$ and $g$ are positive in this way, so is $(1 - t)f + tg$ for $0 \le t \le 1$. So one can go straight from $f$ to $g$. These are the bowls. For $a < 0$ take the opposite signs. These are the bowls turned upside down.

*Let $ac - b^2 < 0$.* With $a = m + d$ and $c = m - d$ this says $d^2 + b^2 > m^2$. Let $m$ shrink to $0$, with $d$ and $b$ fixed. The condition remains true. Now $(d, b)$ is a point of the plane other than $(0, 0)$, and each can be brought to every other without passing through $(0, 0)$. So all of them are of one kind. These are the saddles. For in the direction of the angle $\theta$, at the distance $1$ from the origin, $f$ has the value $m + d\cos 2\theta + b\sin 2\theta$. The greatest of these values is $m + \sqrt{d^2 + b^2} > 0$, and the least, in the direction at right angles to it, is $m - \sqrt{d^2 + b^2} < 0$. So the graph goes up in one direction and down in the other. So a saddle can be changed on such a way until up and down are exchanged, and a bowl cannot.
:::

:::try nested
**One inside the other.** Let $K_1, K_2, K_3, \dots$ be closed and bounded sets in the plane, not empty, each in one piece, and each contained in the one before. Show that the points that lie in all of them form a set in one piece. Is this still true if the sets are not bounded?
+++ A hint
Let $K$ be the set of the common points. Suppose that it is painted with two colours. How far apart are red and blue?
+++ Another hint
Draw a narrow margin around the red points and one around the blue points. Can each $K_n$ have a point outside both margins?
+++ Ours
A part of a sequence with one point from each $K_n$ converges, and its limit lies in all of them. So $K$ is not empty. Suppose that $K$ is painted with both colours, and each point has a neighbourhood in its own colour. As with the small hops there is $\delta > 0$ such that red and blue points have at least the distance $\delta$. Let $U$ consist of all points of the plane that are nearer than $\frac\delta3$ to a red point, and $V$ of those that are nearer than $\frac\delta3$ to a blue one. No point lies in both.

Suppose that each $K_n$ has a point $z_n$ outside $U$ and $V$. A part of the sequence of these points converges to some $z$. It lies in all $K_n$, so in $K$, and it lies outside $U$ and $V$, since these are open. But all points of $K$ lie in $U$ or $V$. This is a contradiction. So some $K_n$ lies completely in the union of $U$ and $V$. Paint its points in $U$ red and those in $V$ blue. Both colours occur, since $K$ is contained in $K_n$. So $K_n$ is not in one piece, a contradiction.

*Without bounds it is false.* Let $K_n$ consist of the lines $y = 0$ and $y = 1$ and of all $(x, y)$ with $x \ge n$ and $0 \le y \le 1$. Each $K_n$ is in one piece. In common they have only the two lines.
:::

## Two further questions

*How many points does it take?* We know two pictures of thirteen points with the same table and no way between them. For at most eight points, not all on one line, there is always a way. What is the smallest number? When Tsukamoto wrote about his example, in 2012, it was not known.

*Does it hang together near each point?* Take a complex number $c$, begin with $0$, and repeat the step $z \mapsto z^2 + c$. The set of all $c$ for which the walk stays bounded is called the Mandelbrot set. In pictures it seems to be full of islands. Adrien Douady and John Hubbard proved that it is in one piece. Then they asked the next question. Has each point of the set arbitrarily small neighbourhoods in the set that are in one piece? A point without such neighbourhoods would be like the points on the circle of the moth. (Let $z$ be a point of that circle, and take any neighbourhood of $z$ in $X$ whose points are nearer to $z$ than $1$. It contains a point of the moth's path, at some distance $r > 1$ from the lamp. Later the moth passes the direction opposite to $z$, at a distance between $1$ and $r$. Only there has the path this distance from the lamp, and this place is farther from $z$ than $1$. So in the neighbourhood the distance from the lamp takes the values $1$ and $r$, but leaves out one between them. So it is not in one piece.) This was asked in 1984. On 20 December 2026 Manvir Jaswal announced a proof that there is no such point. A few days later Kaarel Kurik published a proof that starts from it and that a computer has checked. A week after the announcement no independent mathematician had yet confirmed the argument.

:::found
- What no small step changes does not change on any way, and what this says for signs, for tables and for the number of real roots
- The fourteen pieces of the pictures of four points
- When four sticks form one circuit of shapes and when two
- How roots move, and that real ones leave the line in pairs
- In a square a way from left to right meets every way from the lower to the upper side, and what a pair of friends says about a pair of wagons
- What spreads in a set in one piece, and that a continuous real function there takes every value between two of its values
- Where near points are joined by ways, there is a way or a difference, and for the moth there is neither
- Two pictures with the same table and no way between them
:::

:::answer 3
**When can one get from here to there, and what proves that one cannot?** Read your earlier answers. What would you say now to somebody who has been looking for a way for ten years?
:::

:::ours
That there is a way is shown by a way. That there is none is shown by a difference: something that has one value here and another there, and that no small step can change. For such a thing cannot change on any way at all, also not on those that nobody has thought of. With it one can also prove that something exists. If here and there lie in different pieces, then whoever goes from one to the other all the same must meet the wall. So there is a point of the wall on each such way: a flat triangle, a multiple root.

Sometimes another way plays the part of the wall. Where two friends have gone together, two wagons cannot pass.

If near each point there are ways to all near points, there is no third possibility: either there is a way or there is a difference. But the difference may be hidden. It can be the side of a diagonal that is not there, or the number of real roots, or the side of $\frac12$ on which a ratio lies, when the whole table says only that it is not $\frac12$. And if a space is wild near some of its points, like the circle that the moth never reaches, then it can hold together without a gap, and still there is no way across.
:::
