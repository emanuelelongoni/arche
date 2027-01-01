title: Once more
question: What becomes of a triangle if one does the same thing to it again and again?
design: triangle
needs: angles in a circle, complex numbers, sequences, derivatives and one integral
colour: #5a4310
form: chapters

# A map for triangles
@ Where do all triangles live?

Draw a triangle. Now do something to it that gives a new triangle: join the middles of its sides, or the feet of its heights, or the points where its inner circle touches the sides. Do the same to the new triangle. And once more. And once more, as long as a triangle comes out.

These triangles become small very fast. Measure them by the circle through the three corners, with the radius $R$. The circle through the middles of the sides [has the radius $\frac R2$, and the feet of the heights lie on the same circle](A:geo.plane.euler-line). The circle through the points of contact is the inner circle, and [its radius is at most $\frac R2$](A:geo.triangles.euler-distance). So each step makes the circle at least two times smaller. Do not mind that. Blow each one up again, and look only at its *shape*. Does it become rounder and rounder? Does it come back? Or does it do something that nobody can foresee?

:::answer 0
Three constructions: the middles of the sides, the middles of the arcs of the circle through the corners, the feet of the heights. **What becomes of a triangle if one does the same thing to it again and again?** Guess for each of the three.
:::

To follow a shape one needs a place for it. The shape of a triangle is given by its three angles $\alpha$, $\beta$, $\gamma$ at the corners $A$, $B$, $C$. They are positive, and their sum is $180^\circ$. So there are too many numbers: two would do. But which two? Whichever one takes, the third angle feels left out. There is a fairer way.

:::try viviani
Take an equilateral triangle with the height $180$. Show that for every point inside it the distances from the three sides have the sum $180$. Why is this a map on which each shape of a triangle has exactly one place?
+++ A hint
Join the point with the three corners of the large triangle and look at areas.
+++ Ours
Let $s$ be the side of the large triangle and $x, y, z$ the three distances. The lines from the point to the corners cut the large triangle into three with the areas $\frac{sx}2$, $\frac{sy}2$, $\frac{sz}2$. Together they are $\frac{180s}2$. So $x + y + z = 180$. (This is called Viviani's theorem.)

So each point inside belongs to three positive numbers with the sum $180$. Conversely, let such numbers $\alpha, \beta, \gamma$ be given. Now count the distance from a side line as positive on the side of the triangle and as negative on the other side. Then the sum is $180$ for every point of the plane, because the three areas, with the same signs, still add up to the large triangle. Draw the parallel to the first side at the distance $\alpha$ and the parallel to the second side at the distance $\beta$, both on the positive side. They meet in one point, and its third distance, with its sign, is what is left, $\gamma$. All three are positive, so the point is on the inner side of all three lines, that is, inside.
:::

So the map of all triangles is itself a triangle. The corners have names on it: if one exchanges the names, a triangle can get another place. If its three angles are different, it has six places. If just two are equal, it has three, and the equilateral triangle has one. Mirror images with the same names have the same angles, so they share a place.

:::piece map
:::

:::try places
Where on the map are the equilateral triangles, the isosceles ones, the right ones and the obtuse ones? What stands at the edge?
+++ A hint
Where is $\alpha = 90$?
+++ Ours
The equilateral triangle is the point in the middle, with three distances $60$. The isosceles triangles lie on the three lines of symmetry, where two distances are equal. The place $\alpha = 90$ is the line halfway between the first side and the corner opposite to it. Three such lines cut the map into four equal triangles, by the middles of its sides. In the middle one are all acute triangles, and in each of the others are the triangles that are obtuse at one corner. The lines between them hold the right triangles.

At the edge one angle is $0$ or two are. There is no triangle there any more. Keep the longest side at the length $1$ and go towards the edge. If only one angle tends to $0$, two corners fall together. If two angles tend to $0$, the triangle becomes flat, with the third corner between the two others. Where it lies there, the angles do not say. It may even fall together with one of them.
:::

So the acute triangles have a quarter of the map. Does this mean that a quarter of all triangles are acute? It does, if one chooses the point of the map evenly. There are other ways to choose a triangle at random, and with them the answer can be another one. For example, [throwing three darts](R:dev.geo.triangle.sphere.three-darts) belongs to a different map, on a sphere. It is a curious fact that there, too, exactly a quarter are acute.

:::try circle
Choose three points on a circle, independently and evenly. What is the probability that the centre of the circle lies inside their triangle?
+++ A hint
The angles of the triangle are half of the arcs. How are the three arcs distributed?
+++ Another hint
Turn the circle so that the first point is at $0$. Then two numbers between $0$ and $360$ are chosen evenly.
+++ Ours
Let the first point be at $0$ and the others at $x$ and $y$, evenly distributed in a square with the side $360$. If $x < y$, the arcs are $x$, $y - x$ and $360 - y$. This is an affine map from half of the square onto the triangle of all triples with the sum $360$. It keeps ratios of areas, so the triples are evenly distributed there. The same holds for $x > y$. Half of the arcs are the angles, so *the shape is evenly distributed on our map*. The centre is inside exactly if the triangle is acute. So the probability is $\frac14$.
:::

:::found
The shapes of triangles fill an equilateral triangle, with the angles as distances from its sides. The acute ones are the middle quarter. A construction that is repeated becomes a point that jumps about on this map.
:::

# The middles of the arcs
@ Does it settle?

Begin with a step that is easy to carry out. The triangle lies in the circle through its corners. Three arcs join the corners. Put a new corner in the middle of each arc: $A'$ in the middle of the arc from $B$ to $C$ that does not contain $A$, and so on.

:::piece arcs
:::

:::try arcs
Find the angles $\alpha', \beta', \gamma'$ of the new triangle.
+++ A hint
An angle in a circle is half of the arc on which it stands.
+++ Another hint
On which arc does the angle at $A'$ stand? Of which two halves does it consist?
+++ Ours
The arcs opposite to $A$, $B$, $C$ are $2\alpha$, $2\beta$, $2\gamma$. The angle at $A'$ stands on the arc from $B'$ to $C'$ that contains $A$. This consists of half of the arc from $C$ to $A$ and half of the arc from $A$ to $B$, so it is $\beta + \gamma$. Hence
$$\alpha' = \frac{\beta + \gamma}2 = 90^\circ - \frac\alpha2 .$$
:::

:::try calm
What does this step do on the map? A triangle has the angles $170^\circ$, $6^\circ$, $4^\circ$. How far are its three angles still from $60^\circ$ after seven steps, and to which side?
+++ A hint
Look at the deviation $\alpha - 60$.
+++ Ours
$\alpha' - 60 = 30 - \frac\alpha2 = -\frac12(\alpha - 60)$, and the same for the others. So each deviation is halved and changes its sign, if it is not $0$. On the map the centre stays where it is, and *each other point jumps through the centre to the other side, half as far away*. After $n$ steps all deviations have been multiplied by $\bigl(-\frac12\bigr)^n$. Here they were $110$, $-54$ and $-56$. After seven steps they are $-\frac{110}{128}$, $\frac{54}{128}$ and $\frac{56}{128}$ of a degree, in this order. None of them is as large as one degree.
:::

So this construction is calm. It forgets where it began, and it has only one goal. The points $D$, $E$, $F$ where the inner circle touches the sides $BC$, $CA$, $AB$ do the same. The triangle $AEF$ has two equal sides, so its angles at $E$ and $F$ are $90^\circ - \frac\alpha2$. At $D$ the triangles beside it leave $180^\circ - (90^\circ - \frac\beta2) - (90^\circ - \frac\gamma2) = \frac{\beta + \gamma}2$, the same formula.

But go back to the middles of the arcs, and look at the triangle itself and not only at its shape. All these triangles lie in the circle through the corners of the first one, so they do not become small. They become nearly equilateral. Does the triangle come to rest?

:::try rest
Let $A''$ be the corner in the middle of the new arc after two steps, on the side where $A$ was. Show that $A''$ is $A$, moved along the circle by $\frac{\gamma - \beta}2$, seen from the centre. Conclude: the first, third, fifth triangle and so on tend to a fixed equilateral triangle, and in it the corner $A$ ends turned by $\frac23(\gamma - \beta)$ from its first place, seen from the centre. (Let the letters run counterclockwise, and count angles in this direction.)
+++ A hint
Where is $A'$, seen from the centre, if $A$ is at the angle $0$?
+++ Another hint
Let $A$ be at $0$. Then $B$ is at $2\gamma$ and $C$ at $-2\beta$. The new corners $B'$ and $C'$ are at $-\beta$ and $\gamma$.
+++ Ours
$C'$ is the middle of the arc from $A$ at $0$ to $B$ at $2\gamma$, so it is at $\gamma$. In the same way $B'$ is at $-\beta$. The next corner $A''$ is the middle of the arc from $B'$ to $C'$ that does not contain $A'$. This is the arc through $0$, so $A''$ is at $\frac{\gamma - \beta}2$.

What are the angles after two steps? All deviations are divided by $4$, so $\gamma'' - \beta'' = \frac14(\gamma - \beta)$. The next two steps move the corner by a quarter of the first amount, and so on. Together
$$\frac{\gamma - \beta}2\Bigl(1 + \frac14 + \frac1{16} + \dots\Bigr) = \frac{\gamma - \beta}2\cdot\frac43 = \frac23(\gamma - \beta) .$$
So the first, third, fifth triangle and so on tend to an equilateral triangle $\Delta$ in the circle. The others tend to its opposite, since the middles of the arcs of $\Delta$ are the points opposite to its corners.
:::

:::found
The middles of the arcs halve all deviations from $60^\circ$ and change the signs of those that are not $0$. So every triangle tends to the equilateral shape, and very fast. On the circle the triangles tend to two opposite equilateral triangles in turn.
:::

# The feet of the heights
@ What if one takes the heights instead?

From each corner drop the perpendicular to the opposite side line. If the triangle has no right angle, the three feet $D$, $E$, $F$ form a new triangle, the *orthic triangle*. (At a right angle two feet fall together, and one has to stop.) Do it again. The picture looks as harmless as before.

:::piece feet
:::

Play for a while. Then try to say what the next triangle will be.

:::try feet
Let the triangle be acute. Show that its triangle of the feet has the angles $180^\circ - 2\alpha$, $180^\circ - 2\beta$, $180^\circ - 2\gamma$.
+++ A hint
Compare the triangle $AEF$ with $ABC$, where $E$ is on $CA$ and $F$ on $AB$. How long are $AE$ and $AF$?
+++ Another hint
$AE = AB\cos\alpha$ and $AF = AC\cos\alpha$. So which angle has $AEF$ at $E$?
+++ Ours
In the right triangle $ABE$ we have $AE = AB\cos\alpha$, and in $ACF$ we have $AF = AC\cos\alpha$. So $AEF$ has the same angle at $A$ as $ABC$, and the two sides at it are those of $ABC$, multiplied by $\cos\alpha$ and exchanged. So the triangles $AEF$ and $ABC$ are similar, and the angle at $E$ is $\beta$, the one at $F$ is $\gamma$. In the same way $CED$ has the angle $\beta$ at $E$, and $BDF$ has $\gamma$ at $F$, and both $BDF$ and $CED$ have $\alpha$ at $D$. In an acute triangle the feet lie on the sides themselves. So at $D$ the straight angle consists of $\alpha$, the angle of $DEF$ and $\alpha$. Therefore the angle of $DEF$ at $D$ is $180^\circ - 2\alpha$, and similarly at $E$ and $F$.
:::

If the triangle is obtuse, two of the feet lie outside, and the calculation has to be done again. But there is a view in which no cases appear. *Forget the angles of the triangle and look at the directions of its lines.* A direction is an angle with a fixed line, and since a line has no front and no back, it is counted modulo $180^\circ$.

:::try directions
Let the lines $BC$, $CA$, $AB$ have the directions $x$, $y$, $z$. Let the triangle have no right angle. Show that the line $EF$ has the direction $y + z - x$ modulo $180^\circ$. What happens to the difference $x - y$?
+++ A hint
A mirror stands in the direction $m$. Which direction has the mirror image of a line with the direction $x$? And in which mirror are the lines $CA$ and $AB$ exchanged?
+++ Another hint
Mirror the plane in the bisector at $A$. Then $B$ is on the line $AC$ and as far from $A$ as before. How must one shrink the plane from $A$, so that it becomes $E$?
+++ Ours
Mirror the plane in the bisector of the angle at $A$ and then multiply it from $A$ by the number $\cos\alpha$, which may be negative. The mirror carries $B$ to the point of the ray $AC$ at the distance $AB$ from $A$. The factor carries this point to the point of the line $AC$ with the signed distance $AB\cos\alpha$. This is the foot $E$, for an acute and for an obtuse angle. In the same way $C$ goes to $F$. So the line $BC$ goes to the line $EF$.

Multiplying from a point does not change directions. The mirror in a line with the direction $m$ changes the direction $x$ to $2m - x$. The bisector has the direction $\frac{y + z}2$, up to $90^\circ$, so $2m = y + z$ modulo $180^\circ$. Hence $EF$ has the direction $y + z - x$.

The three new directions are $y + z - x$, $z + x - y$, $x + y - z$. So $x' - y' = -2(x - y)$, and the same for the other pairs. *Every angle between two sides is multiplied by $-2$, modulo $180^\circ$.*
:::

This is the whole construction, with no cases: *times $-2$*. The middles of the arcs were *times $-\frac12$*, for the deviations.

:::try fold
What does this mean on the map? Show that an obtuse triangle with $\alpha > 90^\circ$ has a triangle of the feet with the angles $2\alpha - 180^\circ$, $2\beta$, $2\gamma$. Then describe what happens to each of the four parts of the map.
+++ A hint
The angles of the new triangle are positive, have the sum $180^\circ$ and are equal to $\pm2\alpha$, $\pm2\beta$, $\pm2\gamma$ modulo $180^\circ$, with the same sign for all three.
+++ Another hint
In which triangle of the map do the points with $\alpha > 90$ lie? By which enlargement does it become the whole map?
+++ Ours
Going round the triangle, the angles are the differences of the directions of its sides, all with the same sign. So the new angles are equal to $-2\alpha$, $-2\beta$, $-2\gamma$ modulo $180^\circ$, or all equal to $2\alpha$, $2\beta$, $2\gamma$, if the new triangle runs round the other way. For $\alpha > 90^\circ$ the angles $2\beta$ and $2\gamma$ are between $0^\circ$ and $180^\circ$ and have a sum below $180^\circ$. The numbers between $0^\circ$ and $180^\circ$ that belong to the first sign are $360^\circ - 2\alpha$, $180^\circ - 2\beta$, $180^\circ - 2\gamma$. Their sum is $360^\circ$, which is too much. For the second sign they are $2\alpha - 180^\circ$, $2\beta$, $2\gamma$ with the sum $180^\circ$. So it is these. (For an acute triangle it is the other way round, and we get the last result again.)

In the middle part, $\alpha' = 180 - 2\alpha$ means $\alpha' - 60 = -2(\alpha - 60)$. This part is turned by half a turn, enlarged twofold and laid on the whole map. In the part with $\alpha > 90$ the distance from the corner of the map is enlarged: $180 - \alpha' = 2(180 - \alpha)$, $\beta' = 2\beta$, $\gamma' = 2\gamma$. This is an enlargement by the factor $2$ from that corner. *Each of the four parts is enlarged twofold and covers the whole map.*
:::

On the lines between the parts the triangle has a right angle. There two feet fall into the corner of the right angle, and nothing is left of the triangle. The game is over.

## Backwards

Each place of the map is covered four times. So each triangle must be the triangle of the feet for four different shapes. Can one find them with a ruler and a compass?

:::try undo
Given an acute triangle, what are its heights in the triangle of the feet? Now let $DEF$ be any triangle. Find an acute triangle whose feet are $D$, $E$, $F$, and three obtuse ones.
+++ A hint
In the solution of the task on the angles, how large are the two angles between the sides of $DEF$ at $D$ and the side $BC$?
+++ Another hint
The bisectors of the inner and outer angles of $DEF$ are six lines. They meet in threes in four points.
+++ Ours
At $D$ the sides $DE$ and $DF$ make the same angle $\alpha$ with the line $BC$. The height $AD$ is perpendicular to $BC$. So the height *halves the angle* of $DEF$ at $D$, and the side $BC$ is the bisector of the outer angle there.

So draw the three outer bisectors of a given triangle $DEF$, with the angles $\delta$, $\varepsilon$, $\varphi$. *Where do they meet?* On the side of $EF$ on which $D$ does not lie, the outer bisector at $E$ makes the angle $90^\circ - \frac\varepsilon2$ with $EF$, and the one at $F$ makes the angle $90^\circ - \frac\varphi2$. The sum is less than $180^\circ$. So they meet on that side, in a point $A$, and the triangle $AEF$ has these two angles. Its angle at $A$ is $\frac{\varepsilon + \varphi}2 < 90^\circ$. On its way from $E$ to $A$ the bisector runs between $EF$ and the extension of $DE$. So $A$ is on the same side of the line $DE$ as $F$, and in the same way on the same side of $DF$ as $E$. This means that $A$ lies inside the angle at $D$. It is equally far from all three side lines of $DEF$, because it lies on two bisectors. So it lies on the inner bisector at $D$, and it is the centre of a circle that touches the side lines from outside. In the same way the outer bisectors at $F$ and $D$ meet in a point $B$ beyond $FD$, and those at $D$ and $E$ in a point $C$ beyond $DE$.

*The triangle $ABC$.* The points $A$ and $C$ lie on the outer bisector at $E$, on different sides of the line $DE$. So $E$ lies between them. In the same way $F$ lies between $A$ and $B$, and $D$ between $B$ and $C$. So the angle of $ABC$ at $A$ is the angle of $AEF$ there, which is less than $90^\circ$, and the same holds at $B$ and $C$. So $ABC$ is acute. At $D$ the inner and the outer bisector are perpendicular. So $AD$, $BE$, $CF$ are the heights of $ABC$, and $D$, $E$, $F$ are their feet. They cross in $I$, the centre of the inner circle of $DEF$. As $ABC$ is acute, $I$ lies inside it.

Now take the four points $A$, $B$, $C$, $I$. Leave out $A$: the triangle $IBC$ has the feet $D$, $E$, $F$ as well! Its side lines are $BC$, the inner bisector through $C$, and the one through $B$, and its heights are the lines $AD$, $AC$ and $AB$. Only the names have changed: the foot of the height from $B$ is now $F$, and the one from $C$ is $E$. In the same way for $ICA$ and $IAB$. These three are obtuse at $I$. For in the quadrilateral $AEIF$ the angles at $E$ and $F$ are right angles, so the one at $I$ is $180^\circ - \angle BAC$. The angle $BIC$ is opposite to it, and so it is equal to it and larger than $90^\circ$. The two others are larger than $90^\circ$ for the same reason. So the *four centres of the touching circles* of $DEF$, taken three at a time, are the four triangles with the feet $D$, $E$, $F$.
:::

Look at the acute one of the four. Its angles satisfy $180^\circ - 2\alpha = \delta$, where $\delta$ is the angle at $D$. So $\alpha = 90^\circ - \frac\delta2$. This is the formula for the middles of the arcs. *The calm step is one of the four ways to undo the wild one.* What goes to rest forwards runs apart backwards.

:::answer 1
The middles of the arcs multiply the deviations of the angles from $60^\circ$ by $-\frac12$. The feet of the heights multiply the differences of the directions of the sides by $-2$, modulo $180^\circ$. As long as the triangle is acute, they also multiply the deviations by $-2$. **What becomes of a triangle if one does the same thing to it again and again?**
:::

:::found
The feet of the heights multiply all angles between the sides by $-2$, modulo $180^\circ$. On the map each of four parts is enlarged twofold and covers everything. A right triangle ends the game. Backwards there are four ways, and one of them is the calm step.
:::

# A word for each triangle
@ Can one foresee it?

Go back to the last piece, take any angles, and send a close neighbour along. Two triangles whose places differ by a little differ by twice as much after one step, as long as both are in the same part of the map. If this goes on for ten steps, a thousandth of a degree has become more than a degree, and after some seventeen it would be as large as the map. (If the two are ever in different parts, they can also come closer again.) So a drawing is of no use, and a measurement does not help for long. Is there nothing that one can say?

Write down only one letter in each step: $O$ if the triangle is acute, and $A$, $B$ or $C$ if it is obtuse at that corner. The name of the corner goes along with the foot: $D$ becomes the new $A$, and so on. In this way each triangle writes a *word*, letter after letter, unless it meets a right angle.

:::piece word
:::

:::try same
Suppose that you know the first $n$ letters of the word of a triangle. How well do you know its shape? Can two different shapes have the same endless word?
+++ A hint
The first letter tells the part of the map. What does the second letter tell about the place inside this part?
+++ Ours
The first letter says in which of four triangles of half the size the place lies. This part is laid on the whole map by an enlargement. So the second letter says in which of the four quarters *of this part* the place is, and so on. After $n$ letters the place is in a triangle that is $2^n$ times smaller than the map. So one knows all angles up to an error of $\frac{180^\circ}{2^n}$. Two shapes with the same endless word lie together in triangles that become as small as one likes. So they are equal.
:::

An endless word is therefore an address, like the digits of a number. (If a right angle ends the word, one must know the last right triangle, too. From it one finds the way back, letter by letter.) Instead of cutting a segment into ten parts one cuts a triangle into four. And the step of the heights does to the word what multiplying by ten does to the digits: *it removes the first letter.*

:::try alternate
Find a triangle with the word $O\,A\,O\,A\,O\,A\dots$ What does its pair of shapes remind you of?
+++ A hint
After two steps the triangle must have the same angles as at the beginning.
+++ Ours
Let the angles at the beginning be $\alpha, \beta, \gamma$. The first step gives $180 - 2\alpha$, $180 - 2\beta$, $180 - 2\gamma$. As this triangle is obtuse at $A$, the second gives $2(180 - 2\alpha) - 180 = 180 - 4\alpha$ and $360 - 4\beta$, $360 - 4\gamma$. For these to be $\alpha, \beta, \gamma$ again, we need $\alpha = 36$ and $\beta = \gamma = 72$. The other shape has the angles $108$, $36$, $36$. Both are acute or obtuse as they should be, so the word is right.

These are the two triangles that the diagonals cut out of a regular pentagon.
:::

:::try seven
Now allow the corners to change their names. Find all triangles whose triangle of the feet has at $A$, $B$, $C$ the angles that the old triangle has at $B$, $C$, $A$. Then: for which triangles has the triangle of the feet the *same three angles*, but at each corner another angle than before?
+++ A hint
The new angle at $A$ shall be $\beta$, the one at $B$ shall be $\gamma$ and the one at $C$ shall be $\alpha$. Which equations do you get if the triangle is acute, and which if it is obtuse at $C$?
+++ Another hint
The acute case gives only $60, 60, 60$. If you know the solutions that are obtuse at $C$, you get those that are obtuse at $A$ or $B$ by moving the names round.
+++ Ours
Let the obtuse angle be $\gamma$. Then $2\gamma - 180$, $2\alpha$ and $2\beta$ are the new angles at $C$, $A$, $B$. Suppose that they are $\alpha$, $\beta$, $\gamma$. Then $\beta = 2\alpha$, $\gamma = 2\beta = 4\alpha$, and the sum is $7\alpha = 180$. The remaining equation $2\gamma - 180 = \alpha$ says $8\alpha - 180 = \alpha$ and holds, too. So the angles are $\frac{180}7$, $\frac{360}7$ and $\frac{720}7$ degrees at $A$, $B$, $C$, in the ratio $1 : 2 : 4$. The three equations stay the same if all three names move on by one place. So for an obtuse angle at $A$ or at $B$ one gets the same triangle with the ratios $4 : 1 : 2$ and $2 : 4 : 1$.

The acute case: $180 - 2\alpha = \beta$, $180 - 2\beta = \gamma$, $180 - 2\gamma = \alpha$ gives $\alpha - 60 = -8(\alpha - 60)$, so all angles are $60$. So the first question has four answers: the equilateral triangle and these three.

*The second question.* Two equal angles are impossible now, for at both their corners the third angle would have to stand, and it is there only once. So the three angles are different, and all three change their corner. Then they move round, one way or the other. The one way gives the three triangles that we have found. The other way gives the same with two names exchanged. So the answer is the triangle with the angles $\frac{180}7$, $\frac{360}7$, $\frac{720}7$ degrees, at the corners in any order. The equilateral triangle does not count here, because no corner gets another angle. The triangle with the ratio $1 : 2 : 4$ has its corners among the corners of a regular heptagon.
:::

Some shapes come back. The pair of the pentagon does so after two steps. How many are there? Two steps lead to the number. In the next three problems let $n \ge 1$.

:::try one
Take a word of $n$ letters and the small closed triangle that belongs to it. Show that there is exactly one point in it that is back at its place after these $n$ enlargements.
+++ A hint
Together the $n$ enlargements lay the small triangle on the whole map. Look at the way back.
+++ Ours
Together they have the form $p \mapsto \pm2^np + q$ with a fixed arrow $q$. The equation $p = \pm2^np + q$ has exactly one solution in the plane. It lies in the small triangle: the way back shrinks the whole map into the small triangle, which is a part of the map. If one repeats the way back, one gets smaller and smaller triangles, each inside the last. What they have in common is one point, and the way back leaves it where it is.
:::

So there are $4^n$ words and for each one point. But is each of these points a triangle, and are they all different?

:::try count
Which of the points lie at the edge of the map? Show that inside the map no point belongs to two words. How many shapes are back at their first place after $n$ steps, with the same names of the corners?
+++ A hint
On a side of the map, where $\alpha = 0$, only two of the four enlargements stay on this side. Which are they?
+++ Another hint
If a point belongs to two words, it lies on a border between two small triangles. Where is it after some steps, and can it leave this place?
+++ Ours
*Inside.* A point on a border between two small triangles belongs to a right triangle after some steps. Whichever of the two enlargements one takes then, it goes to the edge of the map, and the edge always goes into the edge. So a point inside the map that comes back is never on such a border. It belongs to one word only and never meets a right angle.

*At the edge.* The side $\alpha = 0$ is cut into two halves, one in the part $B$ and one in the part $C$, and each is laid on the whole side. The other two parts have at most one point of this side each, the part $O$ its middle and the part $A$ none. The middle goes to a corner of the map, and from there it does not come back. So the points on this side belong to the words made of $B$ and $C$, and there are $2^n$ of them. They include two corners of the map, for the words $BB\dots B$ and $CC\dots C$. The three sides together have $3\cdot2^n - 3$ points, because each corner was counted twice.

So
$$4^n - 3\cdot2^n + 3$$
shapes come back. For $n = 1$ this is $1$, the equilateral triangle. For $n = 2$ it is $7$: the equilateral one and three pairs like that of the pentagon. For $n = 3$ it is $43$.

If the corners may change their names, more shapes come back. For $n = 1$ we know two: the equilateral one and the one with the ratio $1 : 2 : 4$.
:::

:::try names
Now two triangles count as the same shape if they have the same three angles, at whatever corners. Show that exactly $4^n - 2^n$ shapes come back after $n$ steps.
+++ A hint
There are six ways to exchange the names. For each of them count the points $p$ inside the map that go in $n$ steps to the point $p$ with exchanged names.
+++ Another hint
For each word and each exchange there is again exactly one point. Which of these points lie at the edge?
+++ Ours
Let $\sigma$ be one of the six exchanges of names, and look for the points $p$ that go to $\sigma(p)$ in $n$ steps. As before there is exactly one such point for each word: go back from $\sigma(p)$, and this way back shrinks the map into a part of itself. A point inside the map that does this never meets a right angle, since it would go to the edge. So it belongs to one word only. We must take away the words whose point lies at the edge. Remember that each corner of the map stays, and that the middle of a side goes to a corner. So a point at the edge that goes to $\sigma(p)$ and is no corner never meets the middle of a side, because $\sigma(p)$ is no corner either. Hence it stays on its side of the map.

*No exchange.* These are the $3\cdot2^n - 3$ words from above. So $4^n - 3\cdot2^n + 3$ points are left.

*Two names exchanged, say $B$ and $C$.* Then $\sigma$ carries the side $\alpha = 0$ to itself and exchanges the two other sides. So a point at the edge is on the side $\alpha = 0$ or in the opposite corner. On the side there is one for each of the $2^n$ words made of $B$ and $C$. The corner belongs to the word $AA\dots A$. So $4^n - 2^n - 1$ points are left. There are three exchanges of this kind.

*All three names moved round.* Then no side and no corner goes to itself, and no point is at the edge. So all $4^n$ are left, for two exchanges.

Together these are
$$\begin{aligned}&(4^n - 3\cdot2^n + 3) + 3\,(4^n - 2^n - 1) + 2\cdot4^n\\ &\quad= 6\,(4^n - 2^n)\end{aligned}$$
pairs of a point and an exchange. How often is each shape counted? If its angles are all different, it has six places on the map, and for each of them one exchange fits. If two angles are equal, it has three places, and for each of them two exchanges fit. The equilateral shape has one place, and all six fit. So each shape is counted six times.
:::

## A die with four faces

Now let us choose the triangle at random, evenly on the map. Then something strange happens.

:::try dice
What is the probability that the word of the triangle begins with $O\,B\,B\,A$? And that the thousandth letter is $O$? Do the first letters tell anything about the later ones?
+++ A hint
How large is the part of the map in which the words begin with four given letters?
+++ Ours
The triangles whose word begins with $n$ given letters fill a small triangle with sides $2^n$ times shorter. Its area is $\frac1{4^n}$ of the map. So every word of $n$ letters has the same probability $4^{-n}$, here $\frac1{256}$. This is exactly the law for throwing a fair die with four faces $n$ times. So the letters are independent, and each has the probability $\frac14$ at every place, also at the thousandth. (Right angles do not matter. The triangles that ever meet one lie on countably many segments, and these have the area $0$.)
:::

So a rule without any chance in it, and a throw of a die, cannot be told apart by looking at the words. Write $1$ for each letter $O$ and $0$ for each other letter. These numbers are independent and have the mean $\frac14$. By the [strong law of large numbers](A:ana.measure.strong-law) their averages tend to $\frac14$ for *almost every* triangle, that is, for all but a set of area $0$. So almost every triangle is acute in a quarter of all steps in the long run. And almost every triangle sooner or later comes as close as one likes to every shape there is, since each word of finite length appears in its word. Why? Cut the endless word into blocks of $k$ letters. The probability that a given word of $k$ letters is none of the first $N$ blocks is $(1 - 4^{-k})^N$, and this tends to $0$. There are only countably many finite words, so almost every triangle has all of them. And the triangles whose word begins with a long given word are all close together.

Almost every, but not all. The shapes that come back are also everywhere. Take any beginning of a word, add the letter $O$, and repeat the whole for ever. The point that comes back with this word lies inside the map, because the words at the edge have no $O$. The shapes that end with a right angle are everywhere, too: from any right triangle go back along the given letters.

:::try whole
A triangle has three angles that are whole numbers of degrees. Show that sooner or later its shapes repeat, or that it ends with a right angle. Then show that it never goes through more than $14$ different shapes.
+++ A hint
What are the angles after one step? How many shapes with whole angles are there at all?
+++ Another hint
After two steps all angles are multiples of $4$. The step multiplies the differences of the directions by $-2$. As multiples of $4^\circ$ they count modulo $45$. What is $(-2)^{12}$ modulo $45$?
+++ Ours
From whole numbers the step makes whole numbers again. There are only finitely many triples of positive whole numbers with the sum $180$. So at some time a shape appears a second time, or a right angle has ended the game. From the repetition on everything repeats, because the next shape depends only on the present one. This works for all triangles whose angles are fractions of a degree.

For the number $14$: one step makes all angles even, or it takes $180$ from an even number, so they are even in any case. The next step makes them multiples of $4$, since $180$ is one. From then on the angles between the sides are multiples of $4^\circ$, modulo $180^\circ = 45\cdot4^\circ$. We have $(-2)^{12} = 4096 = 91\cdot45 + 1$. So twelve further steps multiply these angles by $1$, and the shape is the same again. The first two shapes and twelve others are at most $14$. A triangle with the angles $1, 1, 178$ really goes through $14$.
:::

This sequence of triangles has a history. John Kingston and John Synge studied it in 1988 and corrected older formulas for the angles. In 1990 Peter Lax proved that the step is *ergodic*: if a set of shapes is carried into itself and its complement, too, then one of the two has the area $0$. This follows from what we have seen with the die, but it says less. In the same year Peter Ungar put sequences of signs in the place of the triangles, and James Alexander later wrote them with four letters, as we do. Gyula Vályi had counted returning triangles already in 1903.

:::found
Each triangle has a word made of the letters $O$, $A$, $B$ and $C$, endless or not, and the step removes the first letter. A right angle ends the word. Among the triangles there are those that repeat, those that end, and, for almost every choice, those whose word looks like the throws of a fair die.
:::

# A third of each side
@ Is there anything between rest and chaos?

The middles of the sides give a triangle of the same shape, as everybody knows: it is the old one, half as large and turned by half a turn. If each new corner gets the name of the corner opposite to it, this step stands still on the map. Now take another point on each side. Walk round the triangle, and on each side go a *third* of the way: from $A$ towards $B$, from $B$ towards $C$, from $C$ towards $A$.

:::piece wheel
:::

:::try thirds
Let $a$, $b$, $c$ be the corners as complex numbers. After one step the corners are $\frac{2a + b}3$, $\frac{2b + c}3$, $\frac{2c + a}3$. In general the new triangle has another shape. Calculate the triangle after *two* steps and compare it with the first.
+++ A hint
Let the centroid be $0$, so $a + b + c = 0$.
+++ Ours
With $a + b + c = 0$ the first corner after two steps is
$$\frac{2\cdot\frac{2a + b}3 + \frac{2b + c}3}3 = \frac{4a + 4b + c}9 = \frac{4(a + b + c) - 3c}9 = -\frac c3 .$$
In the same way the others are $-\frac a3$ and $-\frac b3$. So after two steps there is the *old triangle again*, turned by half a turn and three times smaller. Only the names of the corners have moved on.
:::

So this step does not run wild. The equilateral shape stays. If one does not look at the names, every other shape goes to and fro between at most two shapes. With the names it does not settle: after each two steps the names have moved on, and everything is back after six steps and, as we shall see, not earlier. What about a quarter of each side? On the map of the angles the points jump about in a way that is hard to read. It is the wrong map for this step. We need one on which going along the sides is simple.

Every triangle is, up to its place, [the sum of two equilateral ones](R:dev.geo.triangle.parts.two-that-run-round). With $\omega = e^{2\pi i/3}$ and the centroid at $0$
$$\begin{aligned}a &= Q + P,\\ b &= \omega Q + \omega^2P,\\ c &= \omega^2Q + \omega P .\end{aligned}$$
One finds them from $3Q = a + \omega^2b + \omega c$ and $3P = a + \omega b + \omega^2c$. In the part $Q$ the letters run counterclockwise, and in the part $P$ clockwise. One of the two parts may be $0$. If one turns and enlarges the triangle, $P$ and $Q$ are multiplied by the same number. So the quotient $q = \frac PQ$ depends only on the shape, for $Q \ne 0$. Here a triangle and its mirror image have different numbers. On the map of the angles they share a place. So for each place of that map we take the triangle whose letters run counterclockwise. We shall see at once that $Q \ne 0$ then.

:::try secondmap
Where on the map of the numbers $q$ is the equilateral triangle? Which triangles have $|q| = 1$? What happens to $q$ if one takes the same three corners in the order $b, c, a$, so that $b$ stands in the first place, $c$ in the second and $a$ in the third?
+++ A hint
For $|q| = 1$ try $q = 1$ and look at $a$, $b$, $c$. The area of the triangle, counted as negative if the letters run clockwise, is a positive multiple of $|Q|^2 - |P|^2$.
+++ Ours
If the letters run counterclockwise, the equilateral triangle has $P = 0$, so $q = 0$. [The area with its sign](A:geo.shapes.parts) is a positive multiple of $|Q|^2 - |P|^2$. So $|q| < 1$ holds for the triangles whose letters run counterclockwise, and $|q| = 1$ for three points on one line. For example $q = 1$ gives $b = c$. So this map is a round disc, with the equilateral triangle in the centre. (The other triangles are outside, with $Q = 0$ at infinity. Bend the plane to a sphere, and one has the map of the three darts.)

Now the first corner is $b = \omega Q + \omega^2P$. So $\omega Q$ takes the place of $Q$ and $\omega^2P$ that of $P$, and $q$ becomes $\omega q$. This change of the names turns the disc by a third of a full turn.
:::

The two maps do not even agree at the edge. A whole side of the map of angles without its ends, where $A$ and $B$ have fallen together, is one single point of the disc. And the rest of the circle around the disc, three arcs with all kinds of three different points on a line, is squeezed into the three corners of the other map. (These corners can also be approached by triangles in which two corners fall together. If a triangle becomes flat so that two of its corners fall together, its place on the disc has a limit, but its angles need not have one.)

:::try turning
Let the step go the part $t$ of each side, with $0 < t < 1$. Show that $Q$ becomes $\lambda Q$ and $P$ becomes $\bar\lambda P$ with $\lambda = 1 - t + t\omega$. What does the step do on the disc? Check it for $t = \frac12$ and $t = \frac13$.
+++ A hint
The new first corner is $(1 - t)a + tb$.
+++ Another hint
$|\lambda| = |\bar\lambda|$. So what happens to $|q|$?
+++ Ours
The new first corner is $(1 - t)(Q + P) + t(\omega Q + \omega^2P) = \lambda Q + \bar\lambda P$, because $\omega^2 = \bar\omega$. The same holds for the second and the third with the factors $\omega$ and $\omega^2$. So $q$ becomes $\frac{\bar\lambda}\lambda q$. The factor has the absolute value $1$. *On this map the step is a turn of the disc around its centre.* If $\lambda$ has the angle $\psi$, it is a turn by $-2\psi$.

For $t = \frac12$ we have $\lambda = \frac{1 + \omega}2$ with the angle $60^\circ$. The disc turns by $-120^\circ$. So the shape stays and the names move on. (Here the first new corner lies on the side from $A$ to $B$. Above we gave it the name of $C$, the corner opposite to it, and then nothing moved.) For $t = \frac13$ we have $\lambda = \frac{2 + \omega}3$, which is $\frac12 + \frac{\sqrt3}6i$ with the angle $30^\circ$. The disc turns by $-60^\circ$, and two steps give again a change of names.
:::

:::piece disc
:::

So the equilateral shape, in the centre, stays. Each other triangle goes round on its circle like a point on a wheel. It keeps its distance $|q|$ from the equilateral shape for ever. It does not become rounder, however often one repeats the step.

:::try quarter
Take $t = \frac14$. Show that no triangle ever comes back to its shape with the same names, except the equilateral one.
+++ A hint
Calculate $\mu = \frac{\bar\lambda}\lambda$. It has the form $\frac{u + v\sqrt3i}{14}$ with whole numbers $u$ and $v$.
+++ Another hint
If $\mu^n = 1$, then $\mu^n + \mu^{-n} = 2$. For $n = 1$ this sum is $\frac{11}7$, and a denominator $7$ should not disappear in the powers. So show that $s_n = 7^n(\mu^n + \mu^{-n})$ is a whole number and find a rule that gives $s_{n+1}$ from $s_n$ and $s_{n-1}$. Then calculate modulo $7$.
+++ Ours
$\lambda = \frac{3 + \omega}4 = \frac{5 + \sqrt3i}8$. So
$$\mu = \frac{5 - \sqrt3i}{5 + \sqrt3i} = \frac{(5 - \sqrt3i)^2}{28} = \frac{11 - 5\sqrt3i}{14} .$$
As $|\mu| = 1$, we have $\mu^{-1} = \bar\mu$ and $\mu + \mu^{-1} = \frac{11}7$. Let $s_n = 7^n(\mu^n + \mu^{-n})$. Then $s_0 = 2$ and $s_1 = 11$. From $(\mu^n + \mu^{-n})(\mu + \mu^{-1}) = \mu^{n+1} + \mu^{-n-1} + \mu^{n-1} + \mu^{-n+1}$ follows
$$s_{n+1} = 11s_n - 49s_{n-1} .$$
So all $s_n$ are whole numbers, and modulo $7$ we have $s_{n+1} \equiv 4s_n$ for $n \ge 1$. As $s_1 \equiv 4$, no $s_n$ with $n \ge 1$ is divisible by $7$. If $\mu^n = 1$, then $s_n = 2\cdot7^n$ would be divisible by $7$. So $\mu^n \ne 1$ for all $n \ge 1$. A triangle with $q \ne 0$ comes back only if $\mu^nq = q$, and this never happens.
:::

:::try nearly
But it comes back *nearly*. Show that for each small distance $\varepsilon$ there is a number $n \ge 1$ with $|\mu^n - 1| < \varepsilon$. Conclude that a triangle comes as near as one likes to each shape on its circle.
+++ A hint
Cut the circle into arcs that are shorter than $\varepsilon$ and look at the points $1, \mu, \mu^2, \dots$
+++ Ours
Cut the circle into finitely many arcs shorter than $\varepsilon$. Two of the points $\mu^j$ and $\mu^k$ with $j < k$ lie in the same arc. Turn both back by $\mu^{-j}$: then $1$ and $\mu^{k-j}$ are nearer to each other than $\varepsilon$. With $n = k - j$ the turn by $\mu^n$ is a very small one, but not none. If one repeats it, one goes round the whole circle in steps shorter than $\varepsilon$. So one comes within $\varepsilon$ of every point.
:::

:::answer 2
Halves, thirds, quarters. **What becomes of a triangle if one does the same thing to it again and again?** Which kinds of fate have you seen so far?
:::

:::found
On the disc of the numbers $\frac PQ$, going the part $t$ of each side is a turn of the disc. So a triangle keeps its distance from the equilateral shape, and the equilateral shape itself stays for every $t$. With the names of the corners kept, each other shape comes back exactly for halves and thirds, and only nearly, but again and again, for quarters.
:::

:::read R:dev.geo.triangle.parts.two-that-run-round | What is a triangle made of?
:::

# Turned without a push
@ Can a triangle come back and yet be changed?

Up to now we have mostly followed the shape. Only for the middles of the arcs we asked where the triangle itself comes to rest. Let us do this once more. Three skaters of equal weight stand on perfect ice, on which no push from outside is possible. They hold three poles and can pull and push each other as they like. So they can change the shape of their triangle. They cannot begin to turn as a whole, because of a law: the *angular momentum* remains $0$. Two skaters pull each other along the pole between them, with equal and opposite forces, and so what one gains the other loses. In our language it says that
$$D(a, a') + D(b, b') + D(c, c') = 0$$
at every time. Here the centroid is at $0$, a stroke means the velocity, and $D(x, y)$ is the area of the parallelogram of two arrows, positive if one turns from $x$ to $y$ counterclockwise. In complex numbers $D(x, y)$ is the imaginary part of $\bar xy$.

Now they run through a series of shapes and come back to the first shape. Do they stand again as before?

:::piece cat
:::

:::try momentum
Put in the two parts $Q$ and $P$, which now depend on time. Show that the law says $D(Q, Q') + D(P, P') = 0$.
+++ A hint
Calculate $\bar aa' + \bar bb' + \bar cc'$. Which products cancel?
+++ Ours
$\bar aa' = (\bar Q + \bar P)(Q' + P')$. For $b$ the first part gets the factor $\omega$ and the second $\omega^2$, so $\bar bb' = \bar QQ' + \bar PP' + \omega\bar QP' + \omega^2\bar PQ'$, because $\bar\omega\omega^2 = \omega$ and $\overline{\omega^2}\omega = \omega^2$. For $c$ the factors $\omega$ and $\omega^2$ are exchanged. As $1 + \omega + \omega^2 = 0$, the mixed products cancel in the sum. What is left is $3(\bar QQ' + \bar PP')$. Its imaginary part is $3\bigl(D(Q, Q') + D(P, P')\bigr)$.
:::

:::try cat
Let the skaters change their shape so that $q = \frac PQ$ runs once counterclockwise around the circle $|q| = \rho$, where $0 < \rho < 1$. By which angle is the triangle turned at the end?
+++ A hint
Write $Q = |Q|e^{i\kappa}$ and $P = |P|e^{i\eta}$. What is $D(Q, Q')$?
+++ Another hint
$D(Q, Q') = |Q|^2\kappa'$. And the angle of $q$ is $\eta - \kappa$.
+++ Ours
For $Q = re^{i\kappa}$ we have $Q' = (r' + ir\kappa')e^{i\kappa}$, so $\bar QQ' = rr' + ir^2\kappa'$ and $D(Q, Q') = r^2\kappa'$, also if $r$ changes. So the law says $|Q|^2\kappa' + |P|^2\eta' = 0$. With $|P| = \rho|Q|$ this is $\kappa' + \rho^2\eta' = 0$. Let $\chi = \eta - \kappa$ be the angle of $q$. Then $\kappa' + \rho^2(\kappa' + \chi') = 0$, so
$$\kappa' = -\frac{\rho^2}{1 + \rho^2}\,\chi' .$$
At the end $\chi$ has grown by $360^\circ$ and the shape is the first one again. So $Q$ is turned by $-\frac{\rho^2}{1 + \rho^2}\cdot360^\circ$. As $q$ is the old one again, $P$ is multiplied by the same complex number as $Q$, and so is each corner. So the last triangle is the first one, turned about the centroid by this angle and perhaps enlarged or shrunk. If the skaters also come back to the old size, it is only turned. For $\rho = \frac12$ this is $-72^\circ$. *They have turned without ever turning.*
:::

A falling cat uses the same effect. Suppose that it is let go without any spin, and forget the air. Then its angular momentum stays $0$. But by changing its shape and coming back to it, it can turn over in the air.

The angle has a surprising meaning. On the sphere of shapes the height of a point is $h = \frac{1 - \rho^2}{1 + \rho^2}$ [above the middle](A:geo.shapes.sphere), and the equilateral shape is at the top. So $\frac{\rho^2}{1 + \rho^2} = \frac{1 - h}2$.

:::try area
Archimedes found that the part of the unit sphere above the height $h$ has the area $2\pi(1 - h)$. Express the angle by this area. Then let $\rho$ change on the way: let $q = \rho(\chi)e^{i\chi}$, where $\chi$ grows from $0$ to $2\pi$ and $\rho$ is a differentiable function with $0 < \rho < 1$ and $\rho(0) = \rho(2\pi)$. Which angle do you expect, and why is it true?
+++ A hint
The formula for $\kappa'$ did not need that $\rho$ is constant.
+++ Another hint
Cut the region inside the loop into thin sectors from the top.
+++ Ours
The angle, measured in radians, is $-2\pi\cdot\frac{1 - h}2$. This is *minus half the area* that the loop surrounds.

In general still $|Q|^2\kappa' + |P|^2\eta' = 0$, and so $\kappa' = -\frac{1 - h}2\chi'$ with the height at that moment. A sector of the sphere between $\chi$ and $\chi + d\chi$ and above the height $h$ has the area $(1 - h)\,d\chi$, since the whole cap has $2\pi(1 - h)$. So
$$\int\kappa'\,dt = -\frac12\int_0^{2\pi}(1 - h)\,d\chi ,$$
and the integral is the area of the part of the sphere between the loop and the top. If the skaters run through the same loop backwards, $\chi'$ changes its sign, and so does the angle.
:::

So a walk through the shapes leaves behind an area. The speed does not matter, nor how large the triangle was on the way. Only the loop on the map counts. (We have shown it for loops that go once around the top, that meet each quarter circle from the top to the equator once, and whose height is a differentiable function of the direction.) Here the map is more than a list of places. It has a geometry, and the skaters feel it.

:::found
With angular momentum $0$ a triangle that returns to its shape is in general turned about its centroid, and it is enlarged or shrunk if its size does not return, too. If $q$ goes once counterclockwise around $0$ and its distance from $0$ is a differentiable function of its angle, the triangle is turned by minus half the area between the loop and the equilateral shape on the sphere. The shape alone does not know this.
:::

:::read R:dev.geo.triangle.sphere.three-darts | How many shapes of triangles are there?
:::

# The right map
@ How many kinds of fate are there?

Collect what we have.

- The middles of the arcs, on the map of the angles: *times $-\frac12$* from the centre.
- The feet of the heights, on the same map: *four parts, each enlarged twofold*.
- The part $t$ of each side, on the disc of the numbers $\frac PQ$: *a turn*.

Each time a construction with circles, perpendiculars and ratios became one of the simplest things there are, as soon as we had the right map for it. On the wrong map even the turn looks wild.

This suggests a doubt. Perhaps the heights only *look* wild, because we have not found their best map? On another one they might be calm.

:::try nomap
Let somebody rename all shapes of triangles by any other objects, one for one. Show that no renaming turns the step of the heights into the step of the arcs, nor into a step with a part $t$ of the sides, nor these two into each other. (For the heights leave out the shapes that end with a right angle. The arcs and the turns are compared on all shapes, with the letters counterclockwise.)
+++ A hint
A renaming does not change how many shapes return after two steps.
+++ Another hint
Which steps can be undone in only one way?
+++ Ours
If a shape returns after two steps, its new name does so, too. For the heights there are $7$ such shapes. For the arcs there is only one, because the deviations are divided by $4$ in two steps and must be the same as before. So the two steps are different under every name.

The part $t$ of the sides is a turn of the disc. Such a step can be undone: a shape has only one shape before it. The heights have four before each shape. (All four never meet a right angle if the shape itself does not, for their words have only got one more letter at the front.) A renaming would keep this number, too.

The arcs and the turns differ as well. After the arcs all angles are smaller than $90^\circ$, so an obtuse shape has no shape before it. For a turn each shape has one.
:::

So no two of the three are the same step in disguise, and no renaming makes the heights into one of the two others. Counting returns and counting ways back are two simple tests that every renaming respects.

But they do not tell the whole story. That a step is *calm* means that it brings neighbours together, and a list of names does not say which shapes are neighbours. One must know this, too, and a renaming can destroy it. To compare how far apart two shapes are, as we do here, one chooses a distance on the map.

## A map for one road only

Not each construction shows its map so readily. Take the feet of the *bisectors*: on each side the point where the bisector of the opposite angle meets it. Begin with triangles that have two equal sides. The next triangle has two equal sides again, so we stay on one line of the map.

:::try bisector
Let the triangle have the base $a$ and two sides $b$. Put $u = \frac{a^2}{b^2}$, so $0 < u < 4$. Show that the triangle of the feet of the bisectors has the number
$$u' = \frac4{5 - u} .$$
You may use that a bisector divides the opposite side in the ratio of the two sides next to it.
+++ A hint
Let $D$ be the middle of the base $BC$, and $E$ and $F$ the feet on $CA$ and $AB$. How long are $CE$ and $EF$?
+++ Another hint
$CE = \frac{ab}{a + b}$. The line $EF$ is parallel to $BC$. For $DE$ take the triangle $CDE$ and the law of cosines, with $\cos\gamma = \frac a{2b}$.
+++ Ours
The bisector from $B$ divides $CA$ so that $CE : EA = a : b$. So $CE = \frac{ab}{a + b}$ and $EA = \frac{b^2}{a + b}$. As $EF$ is parallel to $BC$, we have $EF = a\cdot\frac{EA}b = \frac{ab}{a + b}$. This is the new base. The new side is $DE$, with
$$DE^2 = \frac{a^2}4 + \frac{a^2b^2}{(a + b)^2} - 2\cdot\frac a2\cdot\frac{ab}{a + b}\cdot\frac a{2b} .$$
Divide by $EF^2 = \frac{a^2b^2}{(a + b)^2}$. This gives
$$\begin{aligned}\frac1{u'} &= \frac{(a + b)^2}{4b^2} + 1 - \frac{a(a + b)}{2b^2}\\ &= \frac{5b^2 - a^2}{4b^2} = \frac{5 - u}4 .\end{aligned}$$
:::

:::try hidden
Which numbers $u$ stay where they are? Use them to find a map of these triangles on which the step is a multiplication by one fixed number.
+++ A hint
$u(5 - u) = 4$ has two solutions. One is the equilateral triangle. What is the other?
+++ Another hint
Calculate $u' - 1$ and $u' - 4$, and divide.
+++ Ours
$u^2 - 5u + 4 = 0$ has the solutions $1$ and $4$. At $u = 1$ is the equilateral triangle. At $u = 4$ the base is as long as both sides together, so this is the edge of the map. Now
$$u' - 1 = \frac{u - 1}{5 - u}, \qquad u' - 4 = \frac{4(u - 4)}{5 - u} .$$
So the number $w = \frac{u - 1}{4 - u}$ satisfies $w' = \frac14w$. *On the map of the numbers $w$ the step divides by four.* Hence $w \to 0$ and $u \to 1$: every triangle with two equal sides tends to the equilateral shape. If it is not equilateral from the beginning, it does this faster in the end than with the middles of the arcs. To see this, compare the same thing, the deviation of the angle $\alpha$ at the top from $60^\circ$. We have $u = 2 - 2\cos\alpha$. Near $60^\circ$ both $u$ and $w$ change in proportion to $\alpha$, up to smaller errors. So in the end each step divides this deviation by nearly $4$, and the arcs only halve it.
:::

For all other triangles the shapes tend to the equilateral one, too. Dan Ismailescu and Jacob Jacobs proved it in 2006. We know no map of all triangles on which this step is as simple as on the one line, and we did not find one in the books. That does not say that there is none.

:::answer 3
**What becomes of a triangle if one does the same thing to it again and again?** Write your last answer beside the first one.
:::

:::ours
The step decides which kinds of fate there are. On the right map the three constructions with arcs, with parts of the sides and with heights are three simple motions.

One shrinks all distances: the middles of the arcs. Then every triangle goes to the same end and forgets its beginning. One turns: the thirds and the quarters. Then every triangle keeps its distance from the equilateral shape and comes back, exactly or nearly. In both cases all triangles but the equilateral one share one kind of fate. And one stretches and folds: the heights. Then the triangle does decide, but so finely that no measurement can tell. Some triangles return, some end, and almost all of them behave like a die, and all these live side by side as close as one likes.

So for a new step one asks what it does to *two* triangles that are close together. Does it bring them nearer, keep their distance, or drive them apart?
:::

:::found
A good map turns a construction into a simple motion. But the number of returns and the number of ways back do not depend on the map. They show that no two of our three steps are the same under another name.
:::

# Your turn
@ Can you choose the map yourself?

## Four problems

Nothing says here which map helps, or whether one is needed at all.

:::try otherway
Go the part $t$ of each side, from $A$ towards $B$ and so on. In the new triangle go the part $1 - t$ of each side, again in the same direction of the letters. What do you get? Then: what do you get if you go the part $t$ twice, but the second time the other way round, from $A$ towards $C$?
+++ A hint
Which number belongs to the second step?
+++ Another hint
Compare $t + (1 - t)\omega$ with $\omega\bar\lambda$, where $\lambda = 1 - t + t\omega$.
+++ Ours
The first step multiplies $Q$ by $\lambda = 1 - t + t\omega$ and $P$ by $\bar\lambda$. The second has $\lambda' = t + (1 - t)\omega = \omega\bigl((1 - t) + t\bar\omega\bigr) = \omega\bar\lambda$. Together $Q$ is multiplied by $\omega|\lambda|^2$ and $P$ by $\bar\omega|\lambda|^2$. So the corners are now $|\lambda|^2b$, $|\lambda|^2c$, $|\lambda|^2a$: the old triangle, not even turned, smaller by the factor $|\lambda|^2 = 1 - 3t + 3t^2$, with names that have moved on.

If the second step goes the other way round, its number is $1 - t + t\omega^2 = \bar\lambda$. Together $|\lambda|^2$ for both parts. This is the old triangle with the old names, smaller by the same factor. So going back by the same part undoes the change of the shape. On the disc one turn undoes the other.
:::

:::try exact
How many shapes have the word that begins with five letters $O$ and then ends with a right angle, exactly at the sixth triangle? Describe where they lie on the map. How close to $60^\circ$ are their angles?
+++ A hint
Go backwards. Where are the right triangles, and what does the step back with the letter $O$ do to them?
+++ Ours
The first five triangles are acute and the sixth has a right angle. The right triangles lie on the three sides of the middle triangle, without its corners. Going back with the letter $O$ is the calm step: times $-\frac12$ from the centre. So five steps back are times $-\frac1{32}$. The shapes lie on the three sides, without the corners, of a triangle around the centre that is $32$ times smaller than the middle triangle and turned by half a turn. For example $90, 45, 45$ comes from $59.0625$, $60.46875$, $60.46875$. There are infinitely many.

On the sides of the middle triangle the largest angle is $90$. It deviates from $60$ by $30$, and the two others deviate by at most $60$ (an angle $0$ belongs to the corners, which are left out). So after five steps back all deviations are smaller than $\frac{60}{32} = 1.875$ degrees, and one is exactly $\frac{30}{32} = 0.9375$ degrees. So a triangle that looks equilateral to the eye can still meet a right angle after five steps.
:::

:::try morley
Divide each angle of a triangle into three equal parts. The rays next to each side meet in three points, and by [Morley's theorem](A:geo.plane.morley) these form an equilateral triangle. Another equilateral triangle belongs to the triangle, too: the triangle $\Delta$ in which the middles of the arcs come to rest. Show that the sides of both are parallel. You may use one fact from the [proof that begins inside](A:geo.plane.morley.proof-from-the-inside): if $Z$ is Morley's point next to $AB$ and $Y$ the one next to $CA$, then the triangle $AZY$ has the angle $60^\circ + \frac\beta3$ at $Z$.
+++ A hint
Compare both with the line $BC$. By which angle must one turn $BC$ to get the direction of $YZ$? And that of the side of $\Delta$ opposite to the resting place of $A$?
+++ Another hint
$A$ ends turned by $\frac23(\gamma - \beta)$, seen from the centre. The middle of the arc from $B$ to $C$ without $A$ lies at $\gamma - \beta + 180^\circ$. A side of an equilateral triangle in the circle is perpendicular to the radius of the opposite corner.
+++ Ours
Count angles counterclockwise, with $A$, $B$, $C$ in this order.

*The triangle $\Delta$.* Seen from the centre, $A$ is at $0$ at the beginning and ends at $\frac23(\gamma - \beta)$. The opposite side of $\Delta$ is perpendicular to this radius. The line $BC$ is perpendicular to the radius to the middle of its arc, which has the direction $\gamma - \beta$ up to $180^\circ$. So one turns $BC$ by $\frac23(\gamma - \beta) - (\gamma - \beta) = \frac{\beta - \gamma}3$ to get the side of $\Delta$.

*Morley's triangle.* The ray $AZ$ is turned by $\frac\alpha3$ from $AB$. At $Z$ the triangle $AZY$ has the angle $60^\circ + \frac\beta3$, so $ZY$ is turned from $AZ$ by $180^\circ - 60^\circ - \frac\beta3$. The direction of $BC$ is turned from $AB$ by $180^\circ - \beta$. So one turns $BC$ by
$$\begin{aligned}&\frac\alpha3 + 120^\circ - \frac\beta3 - 180^\circ + \beta\\ &\quad= \frac{\alpha + 2\beta}3 - \frac{\alpha + \beta + \gamma}3 = \frac{\beta - \gamma}3\end{aligned}$$
to get $YZ$. Both angles are the same. So one side of $\Delta$ is parallel to one side of Morley's triangle, and because both are equilateral, the others are parallel, too.
:::

:::try fractions
Go the part $t$ of each side, where $t$ is a fraction of whole numbers with $0 < t < 1$. For which $t$ does a triangle that is not equilateral come back to its shape, with the same names, after some number of steps?
+++ A hint
The disc turns by the number $\mu = \frac{\bar\lambda}\lambda$. Show that $c = \mu + \mu^{-1}$ is a fraction of whole numbers. What must $c$ be if $\mu^n = 1$? Think of the denominator $7$.
+++ Another hint
If $c = \frac uv$ in lowest terms, multiply $\mu^n + \mu^{-n}$ by $v^n$ and look at the remainder modulo a prime factor of $v$. So $c$ is a whole number between $-2$ and $2$. Which angles of $\lambda$ belong to these five?
+++ Ours
$\lambda = (1 - \frac32t) + \frac{\sqrt3}2t\,i$. So $\mu = \frac{\bar\lambda^2}{|\lambda|^2}$ has a rational real part, and $c$ is rational. Let $c = \frac uv$ in lowest terms with $v > 1$, and let $\ell$ be a prime factor of $v$. The numbers $s_n = v^n(\mu^n + \mu^{-n})$ satisfy $s_0 = 2$, $s_1 = u$ and $s_{n+1} = us_n - v^2s_{n-1}$. So they are whole, and $s_n \equiv u^n$ modulo $\ell$ for $n \ge 1$, which is not $0$. But $\mu^n = 1$ would mean $s_n = 2v^n \equiv 0$. So the triangle does not come back.

If $v = 1$, then $c = 2\cos(2\psi)$ is one of $-2, -1, 0, 1, 2$, where $\psi$ is the angle of $\lambda$. For $0 < t < 1$ it lies between $0^\circ$ and $120^\circ$. So $c \ne 2$, and $\psi$ is one of $30^\circ, 45^\circ, 60^\circ, 90^\circ$. (The value $c = -1$ belongs to $60^\circ$ and $120^\circ$, and $c = 1$ to $30^\circ$ and $150^\circ$.) For $45^\circ$ the real and the imaginary part of $\lambda$ would be equal, and $t = \frac2{3 + \sqrt3}$ is not rational. The others are $t = \frac13$, $t = \frac12$ and $t = \frac23$. Indeed the disc then turns by $-60^\circ$, $-120^\circ$ and $-180^\circ$, and the shape is back after $6$, $3$ and $2$ steps. *These three are the only fractions.*
:::

## Still open

**A ball in a triangle.** A ball runs in a triangle without friction and bounces off the sides like light from a mirror. In an acute triangle it can run round for ever on the triangle of the feet of the heights, because the heights halve its angles. In an obtuse triangle two of the feet lie outside. Is there always some other closed path? For a right angle there is one. For obtuse angles up to $100^\circ$ Richard Schwartz found the paths, with much help from a computer, and in 2018 George Tokarsky, Jacob Garber, Boyan Marinov and Kenneth Moore went up to $112.3^\circ$. In June 2026 Giovanni Forni posted an argument that every polygon has a closed path. When we wrote this, we found no word of others who had checked it. We have not checked it either, and we have not taken from it a way to find such a path or to say how often the ball bounces.

**How long is the round?** Take a prime number $p > 3$ and a triangle whose angles are whole multiples of $\frac{180^\circ}p$. The angles between its sides are multiplied by $-2$ in each step, modulo $p$ such parts. As $p$ is odd, no right angle appears, and as $-2$ can be undone modulo $p$, the triangle comes back. After how many steps?

:::try round
Show that a triangle of this kind has the same angles as at the beginning after at most $\frac{p-1}2$ steps. How many steps are needed for $p = 7$ and the angles $1, 2, 4$ (times $\frac{180^\circ}7$), if each corner must have its own angle again? And for $p = 5$ and the angles $1, 2, 2$?
+++ A hint
By Fermat's little theorem $(-2)^{p-1}$ leaves the remainder $1$ modulo $p$. This is the square of $(-2)^{(p-1)/2}$.
+++ Another hint
Which numbers have the square $1$ modulo $p$? And what happens to the angles if all directions change their signs?
+++ Ours
After $n$ steps the differences of the directions are multiplied by $(-2)^n$ modulo $p$. For $n = \frac{p-1}2$ the square of this number is $1$, so the number is $1$ or $-1$. If it is $1$, the directions have the same differences as at the beginning, and with them the angles. If it is $-1$, one has a mirror image, and the angles are the same, too.

For $p = 7$ the powers of $-2$ are $-2$, $4$, $-8 \equiv -1$. So after three steps we have the mirror image. Before that the angles stand at other corners, so three steps are needed. For $p = 5$ we have $-2$ and $4 \equiv -1$. So two steps are needed. Indeed, these are the triangles with $36^\circ, 72^\circ, 72^\circ$ and $108^\circ, 36^\circ, 36^\circ$.
:::

Now count a mirror image as different, so that the directions of the sides must have their first differences again. This takes as many steps as $-2$ needs to come back to $1$ modulo $p$. It is at most $p - 1$, and it is $p - 1$ exactly if the powers of $-2$ run through all remainders except $0$. Are there infinitely many such prime numbers? Emil Artin supposed so in 1927, for $-2$ as for all whole numbers other than $-1$ and the squares. For almost a hundred years this could not be proved for a single one of them. In October 2026 a proof appeared, and a computer has checked its steps. But Artin had said more: about $37.4$ of every hundred prime numbers should have this property for $-2$. Up to $300\,000$ it is $37.7$ of every hundred. That the share really tends to Artin's number has been proved only if one believes a famous conjecture about the zeros of certain functions, a wider form of Riemann's.

:::found
The step decides which kinds of fate there are. One finds them on the map on which it is simplest. And behind the simplest step of all, times $-2$, there are questions about prime numbers that are still open.
:::
