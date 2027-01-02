title: Two sheets
question: What can be done to the plane without changing any distance?
design: plane-motions
needs: angles, similar triangles, the triangle inequality; complex numbers in one chapter; the rational numbers lie densely among the real ones
colour: #0a5c74
form: chapters

# Two sheets
@ What does one see when nothing fits?

Sprinkle ink on a transparent sheet, so that a few hundred dots fall anywhere. Make an exact copy of it on a second sheet. Lay the copy on the original, not quite straight, and look.

:::piece glass
:::

*Turn the copy a little, and then a little more.* No dot lies on its copy, and nobody has drawn a circle. Yet circles are what one sees, all round one place. Press where you think that place is.

Leon Glass described this effect [in 1969](https://ui.adsabs.harvard.edu/abs/1969Natur.223..578G/abstract). He was interested in what the eye does. We ask what the sheet does.

:::try rings
Why are there circles? And why do they disappear when the copy is turned further?
+++ A hint
Follow a single dot while the sheet is being turned. On what line does it travel?
+++ Ours
If the sheet is turned about a point $C$, each dot travels on a circle round $C$, and its copy lies on the same circle, a short arc further on. The eye joins each dot to its nearest neighbour, and as long as the turn is small, for most dots near $C$ this is the copy. So it sees many short arcs of circles round $C$.

The arc is long where the dot is far from $C$. When it becomes longer than the usual distance between neighbouring dots, the nearest dot is a stranger, and the eye joins the wrong ones. So the rings disappear from the outside inwards.
:::

Now slide the copy instead of turning it. There are streaks, all in one direction, and no centre. And if the copy is turned over, back to front, there is nothing at all. The eye gives up. *Is there really nothing?*

A sheet of paper does not stretch. That is all we want to know about it. Whatever we do, two dots that were $3$ cm apart are still $3$ cm apart. So let us call a *motion* a map $f$ that sends every point of the plane to a point of the plane so that for any two points $P$ and $Q$
$$|f(P)\,f(Q)| = |PQ| .$$
We have not asked that the map comes from a movement of the hand. We have not even asked that lines go to lines.

:::answer 0
A first answer, however rough. **What can be done to the plane without changing any distance?**
:::

## Three dots know everything

How many dots must one follow to know where all the others go?

:::try threedots
Let $A$, $B$ and $C$ be three points that do not lie on one line. Show that a point $X$ is known if one knows its distances from $A$, $B$ and $C$. Why does it follow that a motion is known if one knows where it sends $A$, $B$ and $C$?
+++ A hint
Suppose that $X$ and $Y$ have the same three distances. Where do the points lie that are equally far from $X$ and from $Y$?
+++ Ours
The points that are equally far from two different points $X$ and $Y$ form a line, the perpendicular bisector of $XY$. If $X$ and $Y$ had the same distances from $A$, $B$ and $C$, all three would lie on this line. They do not. So $X = Y$.

Now let $f$ be a motion. The point $f(X)$ has the distances $|XA|$, $|XB|$, $|XC|$ from $f(A)$, $f(B)$, $f(C)$. These three do not lie on one line either. For if they did, one of their three distances would be the sum of the other two, and the triangle $ABC$ has the same three distances. So there is at most one place for $f(X)$.
:::

One can say more. There is a way to bring the three dots to their places, with mirrors only. The reflection in the perpendicular bisector of $P$ and $P'$ exchanges $P$ and $P'$, and it leaves alone each point that is equally far from both.

:::try threemirrors
Let $A, B, C$ be the corners of a triangle, and let $f$ be a motion. Bring $A$ to $f(A)$ by a mirror. Then bring $B$ to its place by a second mirror without spoiling the first. Go on. What have you proved?
+++ A hint
After the first mirror $B$ lies at some point $B_1$. Why is $f(A)$ equally far from $B_1$ and from $f(B)$?
+++ Ours
If $A \ne f(A)$, reflect in the bisector of $A$ and $f(A)$. If they are equal, do nothing. Now $A$ is in place, and $B$ is at some point $B_1$. Reflections change no distance, so $|f(A)B_1| = |AB| = |f(A)f(B)|$. If $B_1 \neq f(B)$, the bisector of these two points passes through $f(A)$. So the mirror in it brings $B_1$ to $f(B)$ and leaves $f(A)$ alone. Now $C$ is at some $C_2$, with the right distances from $f(A)$ and from $f(B)$. If $C_2 \ne f(C)$, the bisector of these two passes through both of them, and one more mirror brings $C$ home.

What we have made is a motion that agrees with $f$ at $A$, $B$ and $C$. So it is $f$.
:::

:::law Three mirrors
Each motion of the plane is the result of at most three reflections, one after the other. (No reflection at all is the motion that changes nothing.)
:::

So we have received things that we did not ask for. A motion sends lines to lines, because reflections do. It reaches every point of the plane, and it can be undone: use the same mirrors in the opposite order. It was enough that no distance changes.

:::read R:dev.geo.motions.isometry.seven-trees | Which maps keep distances?
The same in spaces of any dimension, and two proofs that a motion sends lines to lines, without any mirror.
:::

# Turned over
@ Is there an order that the eye does not see?

Every motion is made of one, two or three mirrors. Let us see what they make.

Take a mirror through the point $C$, and measure directions from it. A point in the direction $\alpha$ goes to the direction $-\alpha$, at the same distance from $C$. A second mirror through $C$, in the direction $\varphi$, sends the direction $\beta$ to $2\varphi - \beta$. So both together send $\alpha$ to $2\varphi + \alpha$. This is a turn about $C$ through twice the angle between the mirrors. If the mirrors are parallel, with the distance $d$, the same calculation with places instead of directions gives a shift by $2d$, at right angles to the mirrors.

:::law Two mirrors
Two reflections in lines that cross at $C$, one after the other, are a turn about $C$. Its angle is twice the angle from the first line to the second. Two reflections in parallel lines are a shift at right angles to them, by twice the way from the first line to the second.
:::

Look at what this says about the *mirrors*. Only their angle matters. So a turn about $C$ does not know which two lines through $C$ have made it. One of them may be chosen at will, and the other one follows. In the same way one of the two parallel mirrors of a shift may be chosen. This freedom is a small thing, and almost everything below is done with it.

:::try three
Take three mirrors $a$, $b$, $c$, in this order. If all three are parallel, or all three pass through one point, they do the work of a single mirror. Why? In every other case show that they do the same as this: a shift along some line, then the reflection in that line.
+++ A hint
First let $a$ and $b$ cross. You may turn this pair about the crossing point without changing what it does. Turn it until the second line of the pair is perpendicular to $c$.
+++ Another hint
Now the last two mirrors are perpendicular. They too may be turned together about their crossing point. Turn them until one of them is parallel to the first mirror.
+++ Ours
*All parallel or through one point.* Move the pair $a, b$, without changing what it does, until the second line of the pair is $c$. Then the mirror $c$ comes twice in a row, and that is nothing. The first line of the pair is left.

*The lines $a$ and $b$ cross.* Turn the pair about its crossing point until it is $a', b'$ with $b'$ perpendicular to $c$. Let $Q$ be the point where $b'$ meets $c$. Turn the pair $b', c$ about $Q$ until it is $b'', c''$ with $b''$ parallel to $a'$. Then $c''$ is perpendicular to both. The first two mirrors, $a'$ and $b''$, are parallel and make a shift at right angles to them, that is, along $c''$. And then follows the reflection in $c''$.

*The lines $a$ and $b$ are parallel.* Then $c$ is not parallel to them, and $b$ and $c$ cross. Read the mirrors backwards: $c, b, a$ is a case that we have done. So the opposite of our motion is a shift along a line followed by the reflection in it. So our motion is the reflection followed by the shift back. The two can be exchanged, since each point goes to the other side of the line, and along it, in either order.
:::

A shift along a line followed by the reflection in it is a *glide*. Your feet leave a glide in the snow. If the shift is $0$, only the mirror remains.

:::law Four kinds
Each motion of the plane, except the one that changes nothing, is of exactly one of these kinds: a turn about a point, a shift, a reflection in a line, or a glide with a shift that is not $0$.
:::

*Proof.* The three laws before show that there is nothing else. And no motion is of two kinds. A turn leaves exactly one point where it is, a reflection leaves a line of points, and the other two leave none. A shift moves all points in the same direction, and a glide does not. $\square$

## The two sheets again

So if you lay the copy down without turning it over, there is a centre, unless the copy was only slid. The centre may lie far outside of the paper. To find it one needs no eye for circles: it is equally far from each dot and its copy, so the bisectors of two such pairs cross there. (If both bisectors are the same line, take another dot.)

And what if the copy is turned over? Then it is a reflection or a glide, and there is a *line* somewhere. How can one find it, when the eye sees nothing?

:::piece midline
:::

*Join each dot to its copy, and mark the middle.* First with the copy turned over. Then with the copy only turned.

:::try midpoints
Explain what you have seen. Where do the midpoints lie if the copy is turned over? Where do they lie if it is turned about $C$, by an angle between $0$ and $180$ degrees?
+++ A hint
For a glide put the axis of the coordinates on its line. For a turn look at one dot at the distance $r$ from $C$.
+++ Ours
Let the line of the glide be the first axis, and the shift $t$. Then $(x, y)$ goes to $(x + t, -y)$, and the middle is $(x + \frac t2, 0)$. *All midpoints lie on the line of the glide.* For $t = 0$, a reflection, it is the same.

In a turn by $\theta$ let the dot be at the distance $r$ from $C$. The dot, its copy and $C$ form a triangle with two equal sides, and the middle lies on the bisector of the angle at $C$, at the distance $r\cos\frac\theta2$. So the midpoints form the whole picture once more, turned by $\frac\theta2$ and made smaller by the factor $\cos\frac\theta2$. For $\theta = 180$ degrees it shrinks to a single point.
:::

:::law The line of midpoints
Let $f$ be a reflection or a glide. Then for every point $P$ the middle between $P$ and $f(P)$ lies on one and the same line.
:::

So there was an order after all, and it was perfect. The eye joins each dot to a neighbour. Here the copy of a dot can lie on the far side of the sheet, and neighbours tell nothing.

The Danish geometer Johannes Hjelmslev gave his name to a theorem on two lines. Measure off the same lengths on two lines, and join the marks that belong together: the midpoints lie on a line, or they all fall together. You have proved it. Some glide or reflection takes the one line to the other, with the marks on it.

:::found
- A motion is known from three points that do not lie on one line, and three mirrors are enough to make it.
- There are four kinds. Two of them do not turn the plane over, the turn and the shift. The reflection and the glide do.
- Each kind except the shift has one place that it cannot hide: a centre, or a line.
:::

# The missing palm
@ How can something not depend on where one begins?

On an island there are an oak and a pine, and once there was a palm. An old paper says where the treasure is.

*Go from the palm to the oak and count your steps. Turn right by a right angle, go the same number of steps, and drive a stake into the ground. Go back to the palm. Go to the pine and count your steps. Turn left by a right angle, go the same number of steps, and drive in a second stake. The treasure lies half way between the stakes.*

You land on the island. There is the oak and there is the pine. The palm has disappeared, and nobody knows where it stood.

:::piece treasure
:::

*Pull the palm to other places.* George Gamow told the story, with a gallows in place of the palm, in a book of 1947, and solved it with complex numbers. The piece in your hands shows the answer. It does not show the reason.

:::try palm
Go in your thoughts from the first stake to the palm, and from there to the second stake. Each time it is a turn about a tree. What do the two turns make together?
+++ A hint
Seen from the oak, the palm and the first stake are equally far away, at a right angle. By which turn about the oak does one get from the stake to the palm, clockwise or the other way? And from the palm to the second stake, about the pine?
+++ Another hint
Two quarter turns in the same sense, about different centres. What kind of motion is this? How far does it turn?
+++ Ours
Whoever comes from the palm to the oak and turns right has the palm behind them and the stake on the right hand. So a quarter turn clockwise about the oak takes the stake to the palm. At the pine one turns left. So a quarter turn clockwise about the pine takes the palm to the second stake.

Both together make a motion $f$ that takes the first stake to the second. It does not depend on the palm at all, because it consists of a quarter turn about the oak and a quarter turn about the pine. Each direction is turned twice by $90$ degrees, so altogether by $180$. So $f$ is a half turn about some point $T$. And a half turn takes each point to the opposite side of $T$, so $T$ is the middle between the stakes. The treasure is the centre of $f$.
:::

This says *that* the treasure does not move. Where is it? The mirrors tell us. Let $m$ be the line through the oak and the pine. The first turn is made of two mirrors through the oak, and we may choose $m$ as the *second* of them. The second turn is made of two mirrors through the pine, and we choose $m$ as the *first*. Then $m$ comes twice in a row and disappears. Two mirrors remain, one through each tree, both at $45$ degrees to $m$. They cross at the treasure. So it lies at the right angle of a triangle with two equal sides, over the way from the oak to the pine. (On which side? On the left, if you go from the oak to the pine. Test it with a palm right beside the oak.)

:::law Angles add up
Let $A \ne B$. A turn about $A$ by $\alpha$ followed by a turn about $B$ by $\beta$ is a turn by $\alpha + \beta$, if $\alpha + \beta$ is not a multiple of a full turn. Its centre is the point where two lines meet: the line $AB$ turned about $A$ by $-\frac\alpha2$, and the line $AB$ turned about $B$ by $\frac\beta2$. If $\alpha + \beta$ is a multiple of a full turn, the result is a shift.
:::

:::try law2
Prove the law, with mirrors as above. When are the two lines parallel?
+++ Ours
Let $m$ be the line $AB$. The mirror in $m$ turned by $-\frac\alpha2$ about $A$, followed by the mirror $m$, is the turn about $A$ by $\alpha$, because the angle from the first to the second is $\frac\alpha2$. The mirror $m$ followed by the mirror in $m$ turned by $\frac\beta2$ about $B$ is the turn about $B$ by $\beta$. One after the other, the two $m$ in the middle cancel. The angle from the first of the remaining lines to the second is $\frac\alpha2 + \frac\beta2$. If this is not a multiple of $180$ degrees, the lines cross, and by the law of two mirrors the result is a turn by $\alpha + \beta$ about the crossing point. Otherwise the lines are parallel, and it is a shift.

(The shift can be $0$ only if the two lines are the same. Then this line contains $A$ and $B$, so it is $m$, and both turns are by multiples of a full turn.)
:::

The number $\alpha + \beta$ knows nothing of the centres. That is why the treasure could be found: the angles decide what kind of motion comes out, and only afterwards one asks where its centre is.

:::try brooch
A drawing is not changed by a third of a full turn about some point $A$, and not by a half turn about another point $B$ either. Show that it cannot fit on a sheet of paper, unless there is nothing on it.
+++ A hint
Let $f$ and $g$ be the two turns. Do $f$, then $g$, then $f$ backwards, then $g$ backwards. By which angle does this turn?
+++ Ours
The angles add up to $0$, so the result $s$ is a shift, perhaps by $0$. If it were by $0$, then $f$ followed by $g$ would be the same as $g$ followed by $f$. Then $f(B)$ would be a point that $g$ does not move, for $g(f(B)) = f(g(B)) = f(B)$. But $g$ leaves only $B$ alone, so $f(B) = B$. And $f$ leaves only $A$ alone, and $A \neq B$. So $s$ is a true shift.

The drawing is not changed by $s$, and so not by $s$ done ten times or a thousand times. Each dot of it has copies as far away as one likes.
:::

:::read R:dev.geo.motions.centre.impossible-brooch | Which groups can a figure in the plane have?
If a figure has only finitely many motions that do not change it, they all share a centre. There you find the full list.
:::

:::answer 1
You know all motions of the plane now, and what two of them make together. **What can be done to the plane without changing any distance?** Is a list of four kinds a good answer? What else would you want to say?
:::

# Thirds
@ What do the thirds of the angles know?

Halve the three angles of a triangle. The three lines meet in one point, and everybody learns it at school. Now divide each angle into three equal parts. The six lines do not meet in one point, and there is no reason why anything nice should happen. Look at the three points where two lines *beside the same side* meet for the first time.

:::piece thirds
:::

*Pull the corners. Make the triangle long and thin.* Frank Morley found this in 1899.

:::law Morley's theorem
In every triangle, the three points where neighbouring lines of the thirds meet form a triangle with three equal sides.
:::

Turns explain it, in a proof that Alain Connes published in 1998. Name the corners $A$, $B$, $C$ in the order in which one goes round *against* the clock, with the angles $3\alpha$, $3\beta$ and $3\gamma$. So $\alpha + \beta + \gamma = 60$ degrees. Let $f$, $g$ and $h$ be the turns about $A$, $B$ and $C$ by $2\alpha$, $2\beta$ and $2\gamma$, all against the clock. We write $fg$ for *first $g$, then $f$*, as one writes $f(g(x))$.

:::try fixedpoints
Let $P$ be the point where the two lines beside the side $AB$ meet. Show that $fg$ is a turn about $P$. What are the centres of $gh$ and of $hf$?
+++ A hint
Write $g$ as two mirrors, the second of which is the line $AB$. Write $f$ as two mirrors, the first of which is the line $AB$.
+++ Ours
The first third at $B$, counted from the side $AB$, lies on a line $n$ through $B$. Seen from $B$, turning against the clock leads from $n$ to $BA$ by the angle $\beta$. So $g$ is the mirror $n$, then the mirror $AB$. Let $l$ be the line of the first third at $A$, counted from $AB$. Turning against the clock about $A$ by $\alpha$ leads from $AB$ to $l$. So $f$ is the mirror $AB$, then the mirror $l$. Together $fg$ is the mirror $n$, then the mirror $l$, so it is a turn about the point where they meet, and that is $P$.

In the same way $gh$ turns about the point $Q$ beside the side $BC$, and $hf$ about the point $R$ beside $CA$.
:::

:::try cubes
Now do each turn three times. Show that $f^3 g^3 h^3$ changes nothing.
+++ A hint
$f^3$ is the turn about $A$ by $6\alpha$, twice the whole angle at $A$. Which two mirrors would you choose?
+++ Ours
The angle at $A$ is $3\alpha$, and it leads from $AB$ to $AC$. So $f^3$ is the mirror $AB$, then the mirror $CA$. In the same way $g^3$ is the mirror $BC$, then $AB$. And $h^3$ is the mirror $CA$, then $BC$. Do $h^3$ first, then $g^3$, then $f^3$. The mirrors are $CA, BC, BC, AB, AB, CA$. Everything cancels.
:::

So the triangle has been squeezed into one line, $f^3g^3h^3 = 1$, and the three points $P$, $Q$, $R$ are the centres of $fg$, $gh$ and $hf$. The sides and the angles are not needed any more. The rest is calculation. Let the plane be the complex numbers. A turn is a map $x \mapsto ax + b$, where $a$ is the number of absolute value $1$ in the direction of the angle. Let
$$f(x) = a_1x + b_1, \quad g(x) = a_2x + b_2, \quad h(x) = a_3x + b_3 .$$
The angles add up to $2\alpha + 2\beta + 2\gamma = 120$ degrees, so $a_1a_2a_3 = j$, the number with $j^3 = 1$ in the direction of $120$ degrees.

:::try equalsides
Three complex numbers $P$, $Q$, $R$ satisfy $P + jQ + j^2R = 0$. Show that they are the corners of a triangle with three equal sides, or all the same.
+++ A hint
$1 + j + j^2 = 0$. Replace the $1$ in front of $P$ by $-j - j^2$, or subtract $(1 + j + j^2)R$.
+++ Ours
Subtract $(1 + j + j^2)R = 0$. This gives $(P - R) + j(Q - R) = 0$, so $P - R = -j\,(Q - R)$. The number $-j$ has the absolute value $1$ and the direction $120 - 180 = -60$ degrees. So the way from $R$ to $P$ is the way from $R$ to $Q$, turned by $60$ degrees. If the two ways are not $0$, this is a triangle with two equal sides and $60$ degrees between them, so all its sides are equal.
:::

:::law The identity of Connes
Let $a_1a_2a_3 = j$, and let none of $a_1a_2$, $a_2a_3$, $a_3a_1$ be $1$. Let $P$, $Q$, $R$ be the points that $fg$, $gh$ and $hf$ do not move. Then $f^3g^3h^3$ is the shift by
$$-j\,a_1^2a_2\,(a_1 - j)(a_2 - j)(a_3 - j)\,\big(P + jQ + j^2R\big) .$$
:::

One checks it by multiplying out, with $P = \frac{a_1b_2 + b_1}{1 - a_1a_2}$ and its two relatives. It is a page of work and holds no surprise. ([Another way to arrange it](A:geo.plane.morley) needs less.) In our triangle the shift is $0$. The factors $a_i - j$ are not $0$, since $2\alpha$, $2\beta$ and $2\gamma$ are smaller than $120$ degrees. So $P + jQ + j^2R = 0$, and that is Morley's theorem. The three points are not all the same, because $P$ and $R$ lie on two different lines through $A$, and neither is $A$.

What has happened here? A statement about lengths has been proved without measuring any. The letter $j$ came in because the angles of a triangle add up to $180$ degrees, and a third of twice that is $120$. *The equal sides are there because of the sum of the angles.* On a ball the angles of a triangle add up to more, and there [the theorem fails](https://en.wikipedia.org/wiki/Morley%27s_trisector_theorem).

# One length
@ How little must be kept?

A motion keeps all distances. That is a very large number of demands, one for each pair of points. Suppose that somebody promises much less: a map $f$ from the plane to itself so that *points at the distance $1$ go to points at the distance $1$*. About all other distances they say nothing. The map may tear the plane to pieces. It may send many points to one. *What can still go wrong?*

Imagine points joined by rods of length $1$. After the map every rod is still a rod.

:::piece rods
:::

*Two triangles of rods share a side. Press the free corner: it has only two places.* In the first picture the far corners have the distance $\sqrt3$. Can the map fold the figure, so that both far corners fall on the same point?

:::try fold
One such figure alone can be folded. But the map must treat *all* points of the plane. Suppose that $X$ and $Y$ have the distance $\sqrt3$ and that $f(X) = f(Y)$. Find a third point that makes this impossible.
+++ A hint
Every point at the distance $\sqrt3$ from $X$ goes to a point at the distance $\sqrt3$ or $0$ from $f(X)$. Look at a second point of this kind, one that is a rod's length away from $Y$.
+++ Ours
Let $Z$ be a point with $|XZ| = \sqrt3$ and $|YZ| = 1$. There is one, because on the circle round $X$ with the radius $\sqrt3$ one can lay off a chord of length $1$ from $Y$. Now $f(Z)$ has the distance $1$ from $f(Y) = f(X)$. But $Z$ is a far corner opposite to $X$, so the distance of $f(Z)$ from $f(X)$ is $\sqrt3$ or $0$. It is not $1$. So $f(X) \ne f(Y)$.
:::

:::law The rhombus stays flat
If $f$ keeps the distance $1$, it keeps the distance $\sqrt3$.
:::

Now a net of rods, all in triangles, goes on for ever in all directions. Take one of its triangles. Its image is a triangle of the same size. Each neighbouring triangle shares a side with it, and its free corner must stay at the distance $\sqrt3$ from the opposite one. So it has no choice. Triangle by triangle the whole net is laid down again, exactly as it was. In particular the points on a straight row stay on a straight row, and *$f$ keeps the distances $2, 3, 4, \dots$*

:::try fractions
We need smaller distances. Take a triangle with two sides of length $n$ and one of length $1$, where $n \geq 2$ is a whole number. Use it to show that $f$ keeps the distance $\frac1n$. And then $\frac kn$ for every whole number $k \geq 1$.
+++ A hint
Let $A$ be the tip, and $B'$ and $C'$ the ends of the short side. On $AB'$ mark the point $B$ at the distance $1$ from $A$. What do you know about the distances of $A$, $B$ and $B'$?
+++ Ours
The distances $n$, $n$ and $1$ are kept, so the image of $AB'C'$ is a triangle of the same form. Mark $B$ on the ray from $A$ through $B'$ and $C$ on the ray from $A$ through $C'$, both at the distance $k$ from $A$. Then $|BB'|$ is the whole number $|n - k|$. All distances among $A$, $B$, $B'$ are whole numbers, so they are kept (a distance $0$ is kept anyway). One of them is the sum of the others, so $f(B)$ lies on the ray from $f(A)$ through $f(B')$, at the distance $k$. In the same way for $C$. So the image of the whole figure has the same form, and $|f(B)f(C)| = |BC|$. And $|BC| = \frac kn$, because the triangles $ABC$ and $AB'C'$ are similar.
:::

:::try squeeze
Now every fraction is kept. Show that every distance $d > 0$ is kept.
+++ A hint
You know that $f$ keeps $r$ and $s$ if they are fractions. Go from $X$ to $Y$ by way of a third point, first a long way $r$, nearly $d$, and then a very short one $s$.
+++ Ours
Let $|XY| = d$. Take a fraction $s$ with $0 < s < d$ and a fraction $r$ between $d - s$ and $d + s$. Then there is a triangle with the sides $d$, $r$ and $s$, so there is a point $Z$ with $|XZ| = r$ and $|ZY| = s$. The images have the same distances $r$ and $s$, so $|f(X)f(Y)|$ lies between $r - s$ and $r + s$, that is, between $d - 2s$ and $d + 2s$. The fraction $s$ can be as small as one likes. So $|f(X)f(Y)| = d$.
:::

:::law Beckman and Quarles
Let $f$ be a map from the plane to itself that sends any two points at the distance $1$ to two points at the distance $1$. Then $f$ keeps all distances. So it is a turn, a shift, a reflection, a glide, or it changes nothing.
:::

Frank Beckman and Donald Quarles published it in 1953. The instrument with which one measures may have a single mark. And there is nothing special about $1$: any one length will do.

## Where one length is not enough

:::try line1
On a line the theorem is false. Find a map from the line to itself that keeps the distance $1$ and is not a motion of the line.
+++ A hint
From $0$, which points can one reach by steps of length $1$?
+++ Ours
Steps of length $1$ lead from $0$ only to whole numbers. So send each whole number $x$ to $x + 1$, and leave all others where they are. Two numbers at the distance $1$ are both whole or both not whole, so their distance stays $1$. But $0$ and $\frac14$ go to $1$ and $\frac14$.
:::

In the plane the rods hold everything together, and on the line everything falls into parts that know nothing of each other. The same happens in the plane if one admits only points whose coordinates are fractions.

:::try fractionplane
Let both coordinates be fractions. Show that one cannot get from $(0,0)$ to $(\frac12, 0)$ by steps of length $1$ within this world. Then find a map of this world to itself that keeps the distance $1$ and is not a motion.
+++ A hint
A step is $\left(\frac pr, \frac qr\right)$ with whole numbers and $p^2 + q^2 = r^2$. Suppose that the three have no common factor. Can $r$ be even?
+++ Ours
If $r$ were even, $p^2 + q^2$ would be divisible by $4$. The square of an odd number leaves $1$ on division by $4$, so $p$ and $q$ would both be even, and the three would have the common factor $2$. So $r$ is odd. A sum of fractions with odd denominators has an odd denominator, when it is written in lowest terms. So by such steps one never gets to $\frac12$.

Now move the points with two odd denominators by $(1, 0)$, and leave all others alone. Two points at the distance $1$ belong to the same class. So the distance $1$ is kept. But $(0, 0)$ and $(\frac14, 0)$ go to $(1, 0)$ and $(\frac14, 0)$, and their distance has become $\frac34$.
:::

One might think that fractions are simply too few. But in the space of five dimensions, and in all higher ones, points with coordinates that are fractions are held together by their rods again, and there the theorem [is true](https://en.wikipedia.org/wiki/Beckman%E2%80%93Quarles_theorem). There are more directions to go.

:::answer 2
A whole plane hangs on one length. **What can be done to the plane without changing any distance?** Say it again, and say how much of "any distance" is really needed.
:::

# A screw
@ What is left of this in space?

In space there are planes in place of lines as mirrors. The argument with the three dots goes through with four, and at most four mirrors make any motion. The laws for two mirrors are the same: two planes that cross make a turn about the line where they cross, and two parallel ones make a shift. An even number of mirrors keeps a left hand a left hand. An odd number makes it a right one.

:::try axis
Hold a ball, turn it in your hands as you like, and put it back in its place. Show that two opposite points of the ball lie where they were before.
+++ A hint
The centre is where it was. How many mirrors are needed at most, and through which point do they all pass? Can the number be odd?
+++ Ours
The centre $O$ is already in place. So only three more points have to be brought home, and three mirrors are enough. Each of them is the bisecting plane of two points that are equally far from $O$, so it passes through $O$. No left hand became a right hand, so the number of mirrors is even: none or two. Two different planes through $O$ share a line through $O$. No point of this line has moved. It meets the ball in two opposite points.
:::

Leonhard Euler proved this in 1775. A ball that is turned has an axis, however many turns were made about other axes on the way. For a wheel this is clear, and for a football it is astonishing.

Now let the body also change its place. In the plane a turn followed by a shift was a turn again, about another centre. In space there is something new.

:::try screwlaw
Turn a body about an axis $u$ by an angle that is not a multiple of a full turn, and then shift it in any direction. Show that one could have done this instead: turn it by the same angle about some axis parallel to $u$, and shift it *along* this axis.
+++ A hint
Divide the shift into a part along $u$ and a part at right angles to $u$. What does the second part do together with the turn, if one looks along $u$?
+++ Ours
Let $w$ be the part of the shift at right angles to $u$. The turn and then the shift by $w$ do the same thing in every plane perpendicular to $u$. There it is a turn of this plane followed by a shift. A shift is made of two parallel mirrors, of which one can be chosen through the centre of the turn, and this one can be chosen as the second mirror of the turn. So it cancels, and two mirrors remain. They are not parallel, because the shift has two parallel ones and the turn has not. So it is a turn by the same angle about another point. Seen in space, it is a turn about an axis parallel to $u$. The part of the shift along $u$ is left.
:::

:::law Every motion in space is a screw
A motion of space that does not exchange left and right is a turn about some axis together with a shift along the same axis. The angle or the shift may be $0$.
:::

*Proof.* Let $O$ go to $O'$. Shift everything back by the way from $O$ to $O'$. What remains leaves $O$ alone and does not exchange left and right, so it is a turn about an axis through $O$, or nothing. Now use the last task. $\square$

Giulio Mozzi had it in 1763, and Michel Chasles in 1830. There is a beautiful way to make a screw. Take two lines that do not meet. Make a half turn about the first, and then a half turn about the second.

:::piece screw
:::

:::try halfturns
Change the angle between the two lines and their distance. What do they decide? Prove it.
+++ A hint
There is a line that meets both at right angles. Look along it. What does a half turn do to this line, and what does it do to a plane perpendicular to it?
+++ Ours
Let $k$ be the line that meets both at right angles, $d$ the distance and $\varphi$ the angle between the two lines, both measured from the first to the second. A half turn about a line that crosses $k$ at a right angle turns $k$ over at that point. Seen along $k$, in the picture where only the directions at right angles to $k$ count, it is a reflection in that line. So along $k$ we have two "mirrors" at the distance $d$, and they make a shift by $2d$. Across $k$ we have two mirrors at the angle $\varphi$, and they make a turn by $2\varphi$. *So it is the screw with the axis $k$, the angle $2\varphi$ and the shift $2d$.* And as $\varphi$ and $d$ can be chosen, every screw is made of two half turns.
:::

So the law of the two mirrors has come back, in a space without mirrors. And again one of the two lines may be chosen at will, among those that meet the axis at right angles.

## The chain

A molecule of protein is a long chain. Suppose that each link is attached to the one before in the same way, always with the same length, the same bend and the same twist. Nobody thinks of the whole. *What shape has the chain?*

:::try chain
Let $s$ be the motion that takes the first link to the second. Which motion takes the second to the third? On what curve do all the links lie? What shape is it if the chain lies flat on a table?
+++ A hint
"Attached in the same way" means: if one moves the first two links so that the first comes to lie on the second, then the second comes to lie on the third.
+++ Ours
The third link lies to the second as the second to the first. So $s$ takes the second to the third too, and the link number $n + 1$ comes from the first by doing $s$ exactly $n$ times. And $s$ is a screw. So corresponding points of all links lie on a helix round the axis of $s$. In special cases the helix becomes a circle, if the shift is $0$, or a straight line, if the angle is $0$ or the points lie on the axis.

On a table $s$ is a turn or a shift, so there it is a circle or a straight line.
:::

That is why there are so many screws in the world of small things. Nobody has to plan a helix. It is enough to do the same thing again and again. In the spiral that Linus Pauling, Robert Corey and Herman Branson found in proteins, the *alpha helix*, one step turns by about $100$ degrees and climbs by about $1.5$ ten-millionths of a millimetre.

# The list without names
@ What do distances not say?

We have asked what can be done if no distance changes. Now turn the question round. *Somebody gives me distances. Do I know the figure?*

If I am told which distance belongs to which pair, yes. A triangle is known from its three sides, and with more points it is no different: the mirrors lay any figure on any other in which corresponding points have the same distances. But suppose that the list has no names. There are four points, and their six distances are
$$1,\ 1,\ \sqrt2,\ \sqrt5,\ \sqrt5,\ \sqrt8 .$$

:::piece bag
:::

:::try twofigures
Find four crossings of the small grid with these six distances. And then find four others, so that no motion takes the first figure to the second.
+++ A hint
$\sqrt8$ must be a diagonal of the whole square. Where can the two others lie, so that two distances are $1$?
+++ Ours
One figure is $(0,0), (1,0), (0,1), (2,2)$. The two short distances meet in one corner, and the point $(2,2)$ is far away from all. The other is $(0,0), (0,1), (1,2), (2,2)$. Here the two distances $1$ have no point in common. A motion takes points at the distance $1$ to points at the distance $1$, so it would take two rods with a common end to two rods with a common end. So no motion takes the one to the other. Yet both have the same six distances.
:::

This is not a curiosity. X-rays that pass through a crystal tell, roughly speaking, which distances occur between its atoms and in which directions, and not which atoms they belong to. Two different crystals can give the same picture. They are called *homometric*. Even on a line it happens. The marks
$$0, 1, 2, 6, 8, 11 \qquad \text{and} \qquad 0, 1, 6, 7, 9, 11$$
have the same fifteen distances, and neither is the other read backwards. (Among rulers with whole numbers there is no shorter example. This was found by trying all of them.)

:::try uv
Here is a machine that makes such pairs. Let $U$ and $V$ be two finite sets of numbers, and suppose that all sums $u + v$ are different, and all differences $u - v$ too. Let $M$ be the set of all sums and $N$ the set of all differences. Show that $M$ and $N$ have the same list of distances. Try $U = \{0, 1, 3\}$ and $V = \{0, 4, 12\}$.
+++ A hint
A distance in $M$ comes from two pairs: $(u + v) - (u' + v') = (u - u') + (v - v')$. Which two elements of $N$ have the same difference?
+++ Ours
Send the pair $(u + v,\ u' + v')$ of elements of $M$ to the pair $(u - v',\ u' - v)$ of elements of $N$. Its difference is $u - u' + v - v'$, the same as before. And this is a one-to-one matching of all ordered pairs, since $u, v, u', v'$ can be read off again. So every difference occurs equally often in both.

For the example $M = \{0, 1, 3, 4, 5, 7, 12, 13, 15\}$. The set $N$, moved by $12$ so that it begins at $0$, is $\{0, 1, 3, 8, 9, 11, 12, 13, 15\}$. Read backwards it is $\{0, 2, 3, 4, 6, 7, 12, 14, 15\}$. Neither is $M$.
:::

Notice what the machine does. It reflects one part of the figure and not the other. A list of distances does not notice when the whole figure is reflected. In a figure that is built like a sum it does not even notice when a part is.

## Another ruler

The other thing on which everything rested was *how* we measure. In a city whose streets run north and east, the way from $(x, y)$ to $(x', y')$ is $|x - x'| + |y - y'|$ long, and nobody can take the diagonal.

:::try streets
Shifts keep all these distances, and so do quarter turns and some reflections. Show that a turn by $45$ degrees does not. Then show that exactly eight *linear* maps of the plane keep them.
+++ A hint
Which points have the distance $1$ from $(0,0)$? What form has this "circle"?
+++ Ours
The points at the distance $1$ from $(0,0)$ form a square that stands on a corner, with the corners $(\pm1, 0)$ and $(0, \pm1)$. The turn by $45$ degrees takes $(1, 0)$ to $\left(\frac1{\sqrt2}, \frac1{\sqrt2}\right)$, whose distance is $\sqrt2$.

A linear map that keeps distances takes this square to itself. It takes straight segments to straight segments, so corners to corners. The corner $(1, 0)$ can go to four places. Then $(-1, 0)$ goes to the opposite one, and for $(0, 1)$ two places are left. That makes eight, and all eight are symmetries of the square. They are quarter turns and reflections, and they keep all distances of this kind.
:::

(That a map with this property is linear, if it leaves $(0,0)$ in place and reaches every point, is a theorem of Stanisław Mazur and Stanisław Ulam. It holds for every way to measure the length of a vector.) So most turns are gone, and what is left is a square and its shifts. The great freedom of the round compass, a turn by *any* angle, is a gift of the theorem of Pythagoras. The word "distance" was not as innocent as it seemed.

:::found
- One length that is kept keeps all of them, in the plane. On a line, or in a plane of fractions, it does not.
- In space every motion that keeps left and right is a screw. Whoever repeats one step goes along a helix.
- Distances with names determine a figure up to a motion. Without names they need not.
:::

# Your turn
@ Which motion has been hidden?

## Four problems

:::try squares
**Four squares.** Draw any four-sided figure $ABCD$ and put a square on the outside of each side. Join the centres of opposite squares. Show that the two segments are equally long and at right angles.
+++ A hint
The centre of the square on $AB$ is the centre of a quarter turn that takes $A$ to $B$, or $B$ to $A$. Do the quarter turns for the sides $AB$ and $BC$ one after the other.
+++ Another hint
Two quarter turns in the same sense are a half turn. The one that takes $A$ to $B$ to $C$ has its centre in the middle $M$ of $AC$. What does the law on added angles say about the triangle with $M$ and the two centres?
+++ Ours
Let $K, L, N, O$ be the centres of the squares on $AB, BC, CD, DA$. A quarter turn about $K$ takes $A$ to $B$, and one in the same sense about $L$ takes $B$ to $C$. Together they are a half turn that takes $A$ to $C$, so its centre is the middle $M$ of $AC$. By the law, the lines $KM$ and $LM$ make $45$ degrees with $KL$. So $M$ is the corner with the right angle of a triangle with two equal sides over $KL$. (If $K = L$, the half turn has the centre $K$, and all three points are the same.)

The quarter turns about $N$ and $O$ lead from $C$ to $D$ to $A$. So they too make a half turn about $M$, and $M$ has the same position over $NO$. So one and the same quarter turn about $M$ takes $K$ to $L$ and $N$ to $O$. So it takes the segment $KN$ to the segment $LO$. They are equally long and at right angles.
:::

:::try mirror2
**The corner that sends everything back.** Two mirrors meet at a right angle. A ray of light runs in their plane and hits both. Show that it goes back in exactly the direction from which it came. In July 1969 the crew of Apollo 11 left an instrument on the Moon that sends a beam of light back to the Earth, wherever the beam comes from. How many mirrors does each of its corners need, and why?
+++ A hint
Follow only the direction of the ray. What does each mirror do to it?
+++ Ours
Only the direction matters, so shift both mirrors through one point. Each mirror reflects the direction. Two reflections in lines at a right angle are a half turn. So the direction is reversed.

In space let the three mirrors be the planes of the coordinates. Each changes the sign of one coordinate of the direction. So one needs three mirrors at right angles, and after all three $(x, y, z)$ has become $(-x, -y, -z)$. Two would leave the third coordinate as it is.
:::

:::try part
**A part of itself.** Find a set of points in the plane and a turn that takes this set to a *part* of itself, with something left over. Then show that no finite set can do this. Can your set fit on a sheet of paper?
+++ A hint
Take a turn that never comes back to the beginning, however often one does it.
+++ Ours
Let $r$ be a turn about $C$ by an angle that is not a fraction of a full turn, for example by $1$ radian. ($\pi$ is irrational, so no multiple of $1$ is a multiple of $2\pi$.) Take a point $P \neq C$, and let $S$ consist of $P, r(P), r(r(P)), \dots$ These points are all different. The turn takes $S$ to $S$ without $P$. And $S$ lies on a circle round $C$, so it fits on any sheet.

A finite set $S$ and its image have the same number of points, because a motion never sends two points to one. A part of $S$ with something left over has fewer.
:::

:::try pinned
**Two sheets of different size.** The copying machine was set to $90$ percent. You lay the small copy anywhere on the original, turned as you like, and even turned over. Show that one single dot of the plane lies exactly on its own copy.
+++ A hint
Every distance is multiplied by $0.9$. How far can two such points be apart? For the existence: put the copy over the copy, and again and again. Or solve an equation with complex numbers.
+++ Ours
If $P$ and $Q$ both lie on their own copies, then $|PQ| = 0.9\,|PQ|$, so $P = Q$. There is at most one.

Followed by an enlargement, the map is a motion, so it is made of a turn, or a reflection, and a shift. In complex numbers it is $z \mapsto az + b$, or $z \mapsto a\bar z + b$ if the copy is turned over, with $|a| = 0.9$. In the first case $z = \frac b{1 - a}$ is a solution of $z = az + b$. In the second case put the equation into itself: $z = a\overline{(a\bar z + b)} + b = |a|^2z + a\bar b + b$. This gives $z = \frac{a\bar b + b}{1 - |a|^2}$. And this $z$ does solve $z = a\bar z + b$. For $a\bar z = \frac{|a|^2b + a\bar b}{1 - |a|^2}$, and with $b$ added this is $\frac{a \bar b + b}{1 - |a|^2}$.

So changing the size even a little makes everything simpler. There is always a centre. The shift and the glide, the two motions without a fixed point, exist only because all distances stay exactly the same.
:::

## Still open

**Colours.** Colour each point of the plane so that points at the distance $1$ always have different colours. How many colours are needed? A net of rods shows that three are not enough, and with seven one can do it. In 2018 Aubrey de Grey found that four are not enough. In September 2026 OpenAI published [a proof](https://github.com/openai/math) that five are not enough either. So the answer is six or seven, if this proof holds, and nobody knows which.

**A sofa.** A corridor one metre wide turns a corner at a right angle. What is the largest area of a flat, rigid thing that one can push through? Now the motion has to be a movement, with a place at each moment. Joseph Gerver described a sofa of about $2.2195$ square metres in 1992, and in 2024 Jineon Baek published [a proof](https://arxiv.org/abs/2411.19826) that nothing larger gets through. In space nobody knows. For a corridor with a square cross-section and two corners, the second one leading upwards, one knows bodies that get through, and one knows upper bounds, and they are far apart.

**Points from their distances.** Somebody gives you a list of whole numbers and says: these are all the distances between the marks of a ruler. Find the marks. For most lists it can be done quickly, by trying the largest distances first. [Nobody knows](https://pmc.ncbi.nlm.nih.gov/articles/PMC11698667/) a method that is certain to be quick for every list.

:::answer 3
The last time. **What can be done to the plane without changing any distance?** Put your first answer beside this one.
:::

:::ours
Very little, and one can say exactly what. The plane can be turned about a point or shifted, reflected in a line, or shifted along a line and reflected in it. It takes at most three mirrors. One need not even promise to keep *all* distances: whoever keeps a single length keeps them all.

The four kinds are the smaller part of the answer. The larger part is what they do together. Two mirrors know only the angle between them, and so one of them can be chosen. From this freedom it follows that angles add up whatever the centres are, that a treasure can be found without the palm, that the thirds of any triangle make three equal sides, and that in space everything is a screw.

And the distances give the figure back, if each comes with the names of its two points. They leave open only where the figure lies and which side of it is up.
:::
