title: The gap in the wall
question: What is a space when there is no distance?
design: without-distance
needs: open sets and continuous maps, also on finite sets; nets of points and lines
colour: #6b2f1f
form: chapters

# A wall that leaks
@ When does a wall on a screen keep anything out?

A drawing program has a tool that looks like a bucket. One clicks on a place, and the paint runs from square to square until it meets a wall. If the wall has a hole, the paint runs out and the whole screen is spoiled.

Here is a wall of four black squares around a white one. The paint is poured in outside.

:::piece wall
:::

*Does the paint get in?* That depends on what a square counts as its neighbours. If paint passes only over the edges, so to four neighbours, the white square in the middle stays dry. If it also passes over the corners, to eight neighbours, it runs in between two of the black squares.

And is it a wall at all? If stones hold together over their edges only, then these four have nothing to do with each other. If they also hold together over corners, they form a closed ring.

:::try diamond
Take the same rule for the paint and for the stones: both four neighbours, or both eight. What do you say about the ring of four stones in each of the two cases? What is odd about it?
+++ Ours
With four neighbours for both, the stones are four single stones that do not hang together. And yet they keep the middle dry. So something that is no wall encloses a place.

With eight neighbours for both, the stones form a closed ring. And yet the paint comes in. So a closed wall encloses nothing.

On paper a closed line without crossings always has an inside and an outside. On the screen, with one rule for all, either of the two things can go wrong.
:::

Programmers found the way out early. *Give the two colours different rules.* If the stones hold together over edges and corners, the paint may pass over edges only. Or the other way round.

:::law The wall or the way
Let each square of a board with at least one square be black or white. Then exactly one of these holds: one can go from the left side to the right side on black squares, over edges and corners; or one can go from the top to the bottom on white squares, over edges only.
:::

:::try both
Why can both not be true at once? Draw each way as a line from middle to middle of the squares.
+++ A hint
[Two paths across a rectangle](A:top.second-proofs.crossing), one from left to right and one from top to bottom, have a common point.
+++ Ours
Prolong the two lines a little, to the sides of the board. Then one leads from left to right, the other from top to bottom, and they have a common point. Where can it be? It is not the middle of a square or a point on a prolongation, since there only one colour occurs: such points lie inside a square of the colour of their line. The white line passes from a square to the next one through the middle of an edge. So it consists of points that lie inside white squares or in the middle of an edge between two white squares. The black line lies inside black squares, or in the middle of an edge between two black ones, or at a corner. None of these is a point of the white line.
:::

:::try one
Why is one of the two always true?
+++ A hint
Pour paint on all white squares of the top row. Look at the rim of what becomes wet.
+++ Another hint
Put a row of white squares on top of the board, and a column of black squares at its left and one at its right, which also stand beside the new top row. Walk along the line between the wet part and the black squares that border on it.
+++ Ours
Add a white row on top, and a black column on the left and on the right, beside the white row too. Pour paint on the new row, and let it run over edges through white squares. Suppose that it does not reach the lowest row of the board. Below the lowest row add a row of squares that we call dry.

Now walk along the line that separates the wet squares from the others. Begin at the upper end of the line between the left black column and the new row, with the wet squares on the left hand. On the right hand there is always a square that is not wet. After each edge the line can be continued. If at a corner there are two ways to go on, because wet and not wet squares meet there crosswise, take the turn that keeps the same wet square on the left hand. So from each edge one can also tell which one came before it, and the first has none before it. So no edge is used twice in the same direction, and the walk can end only where the line meets the border of the whole picture a second time: at the upper end of the line between the new row and the right black column.

Each square on the right hand borders on a wet square with an edge. If it were white, it would be wet. So it is black, or it is one of the squares in the added lowest row. But it cannot be one of those, for then the lowest row of the board would be wet. So all squares on the right hand are black. Two of them that follow each other are equal or have a corner in common. They lead from the left black column to the right one. The last one in the left column and the first one after it in the right column enclose a part of the way on black squares of the board itself.
:::

So with unequal rules everything is as it should be. But it is a strange remedy. Why should black squares touch where white ones do not? On paper there is no such law. It looks like a trick.

:::try hexagons
A floor is laid with six-sided tiles, as in a beehive. Each tile has six neighbours. Do black and white need different rules here? Where does the difference come from?
+++ Ours
One rule is enough. Two tiles that touch in a corner also share an edge, so "over corners" and "over edges" mean the same.

The trouble with the squares comes from the places where *four* of them meet. If two opposite ones are black and the other two white, black could go through this point, or white could, but not both. In a beehive only three tiles meet in each corner. Two of them have the same colour, and these are neighbours.
:::

So it is all about one point, the corner. The squares quarrel over it, and our rules never spoke of it.

:::answer 0
A first answer, however rough. **What is a space when there is no distance?** What did the screen lack when it had only squares and neighbours?
:::

# Who owns the corner?
@ Which points does a screen really have?

Look again at the squares on paper. Besides the squares there are edges and corners. So let us count them as places too. A screen then has three kinds of points, and we call all of them *cells*:

- the *faces*, that is, squares without their rim;
- the *edges*, without their ends;
- the *corners*.

Which cells are near to which? On paper one can say it exactly. Take any point of a corner, an edge or a face and ask what lies all around it. Around a point inside a face there is only this face. Around a point of an edge lie the edge and the two faces beside it. Around a corner inside the picture lie the corner, four edges and four faces.

So we call a set of cells *open* if with each cell it contains all cells that lie around it: with an edge the two faces, with a corner its four edges and its four faces. If the squares cover the whole paper, a set of cells is open exactly if the region on paper that it covers is open.

There is no distance here, and none is missing. There is only this relation: *a cell $x$ lies on the rim of a cell $y$*. We say that $y$ lies *around* $x$. Let us allow that each cell lies on its own rim, and write $x \le y$.

:::read R:dev.top.nearness.preorders.arrows-between-points | Why each finite space is given by such a relation
:::

:::try strip
Begin with a single row: points that divide a line, and the pieces between them. List all cells around a dividing point and around a piece. Is there an open set that contains a dividing point and nothing else? Is there a set of two cells that is open?
+++ Ours
Around a dividing point lie the point itself and the two pieces beside it. Around a piece lies only the piece. So each open set that contains a dividing point has at least three cells, and no dividing point is open by itself.

Two pieces together are an open set.

Points and pieces alternate along the line: closed, open, closed, open. This is the *strip of cells*.
:::

When does a space hang together? On the line we said: when it cannot be split into two open parts that have no point in common, both not empty. For finite spaces this can be seen by walking.

:::law Hanging together
A space with finitely many cells hangs together exactly if one can go from each cell to each other one in steps, where each step leads from a cell to one on whose rim it lies, or back.
:::

:::try walk
Prove it.
+++ A hint
Take all cells that can be reached from $x$. Is this set open? Is the rest open?
+++ Ours
Let $R$ be the set of all cells that can be reached from $x$. With each cell it contains all cells around it, since one step leads there. So $R$ is open. The rest is open too: if a cell $y$ of the rest had a cell of $R$ around it, a step back would lead from there to $y$. If the space hangs together, the rest must be empty.

Conversely, suppose that the space is split into two open parts, both not empty. Go in steps from a cell of the first to one of the second. At some step one changes the part. So there are two cells in different parts of which one lies on the rim of the other, say $u \le v$. But the part that contains $u$ is open, so it contains $v$. This is a contradiction.
:::

Now colour the screen once more. This time *every* cell needs a colour, the edges and corners too. If only the faces are given, one has to decide who owns the rest. Say: *black wins*. An edge or a corner is black if it lies on the rim of a black face, and white otherwise.

:::piece owner
:::

:::try rule
Suppose that black wins. Show: two black faces can be joined by steps through black cells exactly if one can go from one to the other on black squares over edges and corners. And two white faces can be joined by steps through white cells exactly if one can go from one to the other on white squares over edges only.
+++ A hint
What do you know about the four faces around a white corner?
+++ Ours
*Black.* If two black faces have an edge or a corner in common, this cell is black, and two steps lead over it. Conversely, let a way of steps lead through black cells. Each black edge or corner on it lies on the rim of a black face. Replace it by such a face, and leave the faces as they are. If two cells follow each other on the way, one lies on the rim of the other. So the two faces that we now have contain a common corner on their rims, or they are equal. So they are neighbours over an edge or a corner.

*White.* If two white faces have an edge in common, is the edge white? It lies on the rims of these two faces only, so yes. Conversely, a way through white cells: each face on whose rim a white edge or a white corner lies is white, otherwise the edge or corner would be black. So we may replace each edge by one of its faces, and each corner by one of the faces around it. All of these are white. Two cells that follow each other now have faces that lie around one white edge or around one white corner. The faces around a white corner are all white, and one can go from each to each over edges.
:::

*So the trick was no trick.* Eight neighbours for black and four for white is exactly what comes out if the corner belongs to somebody. Whoever owns the rims may pass through the corners. And if white wins, the rules are exchanged.

That a surface can be made of finitely many cells in this way stands already in the book on topology by Pavel Alexandrov and Heinz Hopf of 1935. Screens came later. In the 1970s Efim Khalimsky studied the strip of cells for its own sake, and since then programmers have used it.

Can anything *move* in such a space? A motion is a continuous map from a stretch of time. Time is a real line, and the space has finitely many cells. That sounds as if the thing would have to jump.

:::try timetable
Something moves from a face $A$ over an edge $e$ into the neighbouring face $B$. At which times can it be where? Show that it can be on the edge for a single moment, and that it cannot pass from $A$ to $B$ if it is never in another cell than these two.
+++ A hint
A motion is continuous if for each open set of cells the times at which one is in it form an open set.
+++ Ours
The set that contains only $A$ is open, and so is the one with only $B$. So the times in $A$ must form an open set of times, for instance all times before noon, and those in $B$ another one, for instance all times after noon. At noon itself one is on the edge. An open set that contains the edge contains $A$ and $B$ too, and the times in it are all times.

With only $A$ and $B$ the whole time would be divided into two open parts, one for $A$ and one for $B$. But a stretch of time hangs together.
:::

So there are motions in a space with three cells. One is in a face for a while, and at a moment that has no length one is on the edge. That is just how we speak of crossing a border.

:::answer 1
Answer again. **What is a space when there is no distance?** What does one have to know about a screen so that walls, ways and motions are determined?
:::

# A circle made of four points
@ How much of a shape is in finitely many cells?

Cut a circle at two places. Then it has four cells: two points, $N$ and $S$, and two arcs, $E$ and $W$. Each of the two points lies on the rim of both arcs. This is a space with four points. Is it still round?

We now call any finite set of cells a *finite space* if it is said which cells lie around which. We write $x \le y$ if $y$ lies around $x$. Each cell lies around itself, and what lies around a cell around $x$ lies also around $x$. A set is open if it contains with each cell all cells around it. And a map between two finite spaces is continuous [exactly if it keeps this relation](A:top.nearness.preorders): if $x \le y$, then $f(x) \le f(y)$.

:::try round
A walker goes round through the cells: $N, E, S, W, N$. Count for each step one quarter, with $+$ in the sense $N, E, S, W$ and with $-$ in the other, and $0$ if one stays. Why is the sum of a closed walk always a whole number of rounds? Now change the walk a little: replace each of its cells $x_i$ by a cell $y_i$ around it, so $x_i \le y_i$, such that the $y_i$ are a closed walk again. Why is the number of rounds the same?
+++ A hint
Which steps are possible at all? Look at four cells $x_i, \ y_i, \ y_{i+1}, \ x_{i+1}$ and go round them.
+++ Ours
The only steps are between a point and an arc, or none. Mark the cells $N, E, S, W$ with $0, 1, 2, 3$. Each step changes the mark by what we count, up to multiples of $4$. So at the end of a closed walk the sum of the quarters can be divided by $4$.

Now for the change. Let us look at the small walk from $x_i$ to $y_i$, then to $y_{i+1}$, then to $x_{i+1}$ and back to $x_i$. If its sum is $0$, then the step from $x_i$ to $x_{i+1}$ counts the same as the way over the $y$. Add this up over the whole walk. The small steps from $x_i$ to $y_i$ occur once forwards and once backwards, so they cancel, and both walks have the same sum.

The small walk has four steps. So its sum could be different from $0$ only if it went once round the whole circle, through all four cells. Then one of $x_i$ and $x_{i+1}$ would be an arc, since they would follow each other on the circle. But an arc has nothing around it except itself. So this arc would be equal to its $y$, and there would be only three cells.
:::

Steps of this kind are the small motions of a finite space. Let $f$ and $g$ be two continuous maps into a finite space, and let $f(x) \le g(x)$ for each $x$. Then $f$ can be moved into $g$ without a break.

:::try leap
Prove it. Let $f$ be valid before noon and $g$ after noon. Which of the two can always be valid at noon itself?
+++ A hint
For an open set $U$ consider all pairs $(x, t)$ of a point and a time that are sent into $U$.
+++ Ours
Let $f$ still be valid at noon. Let $U$ be open. If $f(x)$ lies in $U$, then $g(x)$ does too, because it lies around $f(x)$. So the pairs $(x, t)$ that are sent into $U$ are these: all $(x, t)$ with $f(x) \in U$, at every time, and all $(x, t)$ with $g(x) \in U$ and $t$ after noon. Both are open sets of pairs, and so is their union. So the motion is continuous.

If $g$ were valid at noon already, it could go wrong. Take an $x$ with $f(x) \ne g(x)$, a corner and a face, say. The times at which one is in the face would have a first moment, noon, and that is not an open set of times. *At the moment of the change one is on the rim.*

If one runs the motion backwards, $g$ moves into $f$.
:::

Such leaps, up to cells around or down to cells on the rim, can be put one after the other. And what was proved about the walk says: *in the space with four points a walk round the circle cannot be drawn together by such leaps.* The four points have a hole.

This is no accident. In 1966 Michael McCord [proved](https://doi.org/10.1215/S0012-7094-66-03352-7) that for each figure that is built from finitely many triangles there is a finite space that has the same holes in all dimensions, in the sense that the same closed ways, and the same spheres, can be drawn together in both. One takes the cells.

But how many cells are needed? A large screen with a single hole has thousands. But most of them can be taken out, one after the other.

:::law Idle cells
A cell $x$ is *idle* if there is another cell $y$ such that one of these holds. Either $x \le y$, and each cell around $x$, other than $x$ itself, lies also around $y$. Or $y \le x$, and each cell on the rim of $x$, other than $x$ itself, lies also on the rim of $y$. If an idle cell is taken out, the rest is a space into which the whole can be moved by one leap, while all cells of the rest stay where they are.
:::

*Proof.* Let the first hold, and let $r$ send $x$ to $y$ and leave all others fixed. We have to see that $r$ is continuous, that is, that $u \le v$ gives $r(u) \le r(v)$. For $u = x$ and $v \ne x$, the cell $v$ lies around $x$, so around $y$. For $v = x$ we have $u \le x \le y$. In all other cases nothing changes. Each cell $u$ satisfies $u \le r(u)$. So staying and $r$ are two maps of which one is a leap away from the other. The second case is the same with "around" and "on the rim" exchanged. $\square$

:::piece idle
:::

*Take out idle cells until there are none.* Try another order. In the end you always have the same number of cells.

:::try table
Strip a single square with its four edges and its four corners. Then strip a row of two squares. What remains?
+++ Ours
One cell, each time. In a single square each edge is idle: around it lies, besides the edge itself, only the face. Take out the edges. Then each corner has only the face around it, and it is idle too. The face remains.

In the row of two squares the five cells on the rim of the first face that do not lie on the rim of the second one go in the same way, edges first. Then the first face is left with only the middle edge and its two corners on its rim. Both corners lie on the rim of the middle edge, so each cell on the rim of the face other than the face lies on the rim of the edge too. So the face is idle and goes. What is left is a single square, with the rest as before.
:::

What remains is a space without idle cells. One calls it a *core*. Does it depend on the order?

:::law Only one core
If a finite space is stripped in two different ways until no cell is idle, the two cores are the same, up to the names of the cells.
:::

:::try core
First step. Let $K$ be a finite space without idle cells. Let $f$ be a continuous map from $K$ to itself with $x \le f(x)$ for all $x$. Show that $f$ leaves every cell where it is.
+++ A hint
Suppose that some cells are moved. Among them choose $x$ such that no other moved cell lies around it.
+++ Ours
First, two different cells $x$, $y$ with $x \le y$ and $y \le x$ do not occur in $K$, for then each of them would be idle. So among the cells that are moved there is one, $x$, around which no other moved cell lies: go from a moved cell to another one around it as long as possible. One never comes back, and there are finitely many.

Let $y = f(x)$. Then $x \le y$ and $y \neq x$. Let $z$ be a cell around $x$ other than $x$. It is not moved, so $z = f(z)$. As $x \le z$ and $f$ is continuous, $y = f(x) \le f(z) = z$. So each cell around $x$, other than $x$, lies also around $y$. Then $x$ would be idle. So no cell is moved.

In the same way one sees it for maps with $f(x) \le x$.
:::

:::try unique
Second step. Let $K$ and $L$ be two cores of the same space $X$. Show that they are the same up to names.
+++ A hint
There are continuous maps $X \to K$ and $X \to L$ that are chains of leaps away from staying. Go from $K$ to $L$ and back.
+++ Ours
Let $r$ be the map from $X$ to $K$ that comes from stripping, and $s$ the one from $X$ to $L$. Each is joined with staying by a chain of leaps within $X$. Go from a cell of $K$ with $s$ to $L$, and then with $r$ back to $K$. This is a continuous map from $K$ to $K$. Replace in it $s$ step by step by staying, along the chain, and apply $r$ each time. So it is joined by a chain of leaps, as maps from $K$ to $K$, with $r$ itself on $K$, and that is staying.

By the first step the last map before staying is staying too: it is one leap up or down away from it. So is the one before it, and so on. So $r$ after $s$ leaves each cell of $K$ where it is. In the same way $s$ after $r$ leaves each cell of $L$ where it is. So $s$ from $K$ to $L$ and $r$ from $L$ to $K$ undo each other. Both are continuous, so they carry the relation in both directions. $\square$
:::

This is a theorem of Robert Stong, also from 1966. It also compares two different spaces. Let us say that two finite spaces *can be moved into each other* if there are continuous maps to and fro such that going there and back is joined with staying by a chain of leaps, on both sides. Each space can be moved into its core in this sense. Such moves can be made one after the other, and back. So two spaces can be moved into each other exactly if their cores can. If two cores can be moved into each other, then the proof of the second step says that the two maps undo each other. So finitely many steps decide the question: strip both and compare.

:::try six
Cut the circle at three places instead of two. So there are six cells, three points and three arcs. Show that none is idle. So the circle of six and the circle of four are different cores, though both come from the same circle. Is there a continuous map from the six to the four that goes round once? And from the four to the six?
+++ A hint
From the four to the six: how long is a closed walk that goes round the six?
+++ Ours
Each point has two arcs around it, and neither of them lies around the other. So no point is idle. Each arc has two points on its rim, and neither lies on the rim of the other. So no arc is idle.

From the six to the four there is such a map. Call the three points $p_1, p_2, p_3$ and the arcs $a_{12}, a_{23}, a_{31}$, each named after its two ends. Send $p_1$ to $N$, and $a_{12}, \ p_2, \ a_{23}$ all to $E$, then $p_3$ to $S$ and $a_{31}$ to $W$. If $x \le y$, then the images are in the same relation. It goes round once.

From the four to the six: a continuous map carries the closed walk $N, E, S, W, N$ to a closed walk with four steps. To go round the six one needs six steps. So each such map goes round zero times, and its image is not the whole circle of six.
:::

So a finite space keeps more than the shape. It also remembers how finely it was cut. A circle of six can be laid round one of four, and not the other way round. *The number of cells is a kind of length*, and it has crept back in where there is no distance.

# Guard and thief
@ What has an idle point to do with a chase?

Here is a game that seems to have nothing to do with all this. A guard and a thief are in a town of places and streets. First the guard chooses a place, then the thief chooses one. Then they move in turns. Whoever has the turn goes along a street to a neighbouring place, or stays. Both always see each other. The guard wins if he or she comes to the place where the thief is.

:::piece chase
:::

*You are the guard.* In one of the towns you can win. In the others the thief escapes for ever, if he or she pays attention.

:::try ring
Show that a thief in a ring of four or more places always escapes. Show that a guard always wins in a town that hangs together, has finitely many places and has no ring (a tree).
+++ A hint
In the ring, how can the thief keep the distance? In the tree, how many ways are there from the guard to the thief?
+++ Ours
In a ring of at least four places the thief begins at a place that is not next to the guard, and such a place exists. Whenever the guard moves one step, the thief moves one step in the same direction round the ring. When the guard stays, the thief stays. So the distances before the guard's turns are always the same, and the guard is never beside the thief when it is the guard's turn.

In a tree the guard always goes one step towards the thief. There is only one way between them. The thief cannot pass the guard, so the part of the town in which the thief can move becomes smaller with each step of the guard. As there are finitely many places, this comes to an end.
:::

When does the guard win? Think of the end. Just before the thief is caught, it is the thief's turn, and there is no place left. So every place to which the thief could go, and the thief's own place, are places which the guard can reach in one step or where the guard stands. Write $N[v]$ for the place $v$ together with its neighbours. Then $N[v]$ is contained in $N[w]$, where $v$ is the place of the thief and $w$ that of the guard. We say that $v$ is *cornered* by $w$.

:::law When one guard suffices
Let a town have finitely many places, at least one. One guard can catch the thief exactly if one can strip the town to a single place by taking out cornered places one after the other, where each must be cornered in what is left.
:::

Alain Quilliot found this in 1978, and Richard Nowakowski and Peter Winkler in 1983.

:::try escape
First half. Suppose that a town has at least two places and that none is cornered. Show that the thief always escapes.
+++ A hint
The guard has come to $w$, and the thief is at $v$. What does it mean that $v$ is not cornered by $w$?
+++ Ours
*The beginning.* Let the guard stand at $w$. If each place were in $N[w]$, then any other place $v$ would be cornered by $w$, since $N[v]$ is contained in the whole. So there is a place outside $N[w]$, and the thief begins there.

*Each turn.* The thief is at $v$, the guard has just come to $w \ne v$. As $v$ is not cornered by $w$, there is a place in $N[v]$ that is not in $N[w]$. The thief goes there, or stays if it is $v$ itself. Then the guard cannot reach the thief in one step. So it goes on for ever.
:::

:::try shadow
Second half. Let $v$ be cornered by $w$, and let the town without $v$ be called $T'$. Show: a guard can win in the whole town exactly if a guard can win in $T'$.
+++ A hint
The guard knows how to win in $T'$, but the thief can go to $v$. Which place of $T'$ can the guard think of instead?
+++ Another hint
Let the thief have a shadow. When the thief is at $v$, the shadow stands at $w$. Otherwise it is where the thief is.
+++ Ours
*From $T'$ to the town.* The shadow lives in $T'$, and it moves by the rules. For if the thief goes from $u$ to $v$, then $u$ lies in $N[v]$, so in $N[w]$, and the shadow goes from $u$ to $w$ or stays. The same holds for the way back. So the guard plays in $T'$ against the shadow and catches it. If the thief is where the shadow is, the game is won. Otherwise the thief is at $v$ and the guard at $w$. If the guard has the turn, one step from $w$ to $v$ ends the game. If the thief has the turn, he or she goes to a place in $N[v]$, so in $N[w]$, and the guard catches the thief with the next step.

*From the town to $T'$.* The thief stays in $T'$. In thought the guard plays in the whole town and wins there. But whenever he or she should be at $v$, the guard goes to $w$ instead. These are allowed steps in $T'$, for the same reason as before. In the end the guard in thought reaches the thief, who is not at $v$. So the real guard is there too.
:::

Both halves give the law. Strip as long as you can. Each time the question "can one guard win?" keeps its answer. If one place is left, the guard wins. If more are left and none is cornered, the thief escapes. And this yields something that one would not have guessed.

:::try order
Somebody has stripped a town clumsily and is stuck with seven places. Could a more skilful person have reached a single place?
+++ Ours
No. If one is stuck with seven places, none of them is cornered, and the thief escapes from one guard in this rest. As each step keeps the answer, the thief escapes in the whole town. If somebody else had come down to one place, the guard would win. Both cannot be true. So the order does not matter for the question whether one comes down to a single place.
:::

It is the same stripping as before. Join two cells of a finite space by a street if one lies on the rim of the other. If $x$ is idle because of $y$, then whatever is joined with $x$ is joined with $y$. So $x$ is cornered by $y$.

:::try spaces
Check this. Then conclude: in a finite space that can be stripped to one cell, one guard catches every thief. What does a thief need, in the circle of four points, in order to escape?
+++ Ours
Let $x \le y$, and let each cell around $x$, other than $x$, lie around $y$. Let $z$ be joined with $x$. If $x \le z$ and $z \neq x$, then $y \le z$, so $z$ is $y$ or joined with $y$. If $z \le x$, then $z \le x \le y$, so again. So $N[x]$ is contained in $N[y]$. The other case is the same with the order reversed. So a cell that can be taken out of the space can be taken out of the town, and the rest of the space is the rest of the town.

In the circle of four points the thief runs round the hole. That is what a hole is to a thief: a thing round which one can run for ever.
:::

And the screen comes back once more. Let the places be the squares of a board.

:::try boards
On a board with at least two rows and two columns, one guard has to catch a thief. Who wins if both move over edges only? Who wins if both move over edges and corners, as the king in chess?
+++ A hint
Look for cornered places. With the king's moves begin with the last column.
+++ Ours
*Over edges only.* Each square has its neighbours in the rows above and below or at its sides. Let $v$ be cornered by another square $w$. Then $v$ itself lies in $N[w]$, so $w$ is a neighbour of $v$, say the next one in the same row. As there are at least two rows, $v$ has also a neighbour in its column, and this one is not beside $w$. So no square is cornered, and the thief escapes.

*With the king's moves.* Let $v$ be a square of the last column and $w$ the one beside it in the same row, in the last column but one. Each neighbour of $v$ is $w$ or a neighbour of $w$. So $v$ is cornered. Take out the last column square by square, then the next one. At the end a single column is left, and there one strips from one end. So the guard wins.
:::

With four neighbours the board is full of holes, one around each corner where four squares meet. With eight neighbours each of these holes is stopped up. So the rule for the paint decides whether the board is a net or a skin.

:::answer 2
Answer a third time. **What is a space when there is no distance?** You have stripped spaces and towns. What may be taken away without a loss, and what is then left?
:::

# Two shapes, one shadow
@ If two things become the same, were they the same before?

Without distances shapes are soft. One must be careful about what "the same" means. Here are two flat figures. Each is a ring with two whiskers. In the figure $A$ both whiskers stand on the outer rim. In the figure $B$ one stands on the outer rim and the other on the inner one. In no figure do two whiskers stand in the same direction from the centre.

:::piece slide
:::

Now make both thick: give each the height of the stretch from $0$ to $1$. So the ring becomes a solid tyre with a square profile, and each whisker becomes an upright fin. The points are the pairs $(p, h)$ of a point $p$ of the figure and a height $h$. One writes $A \times [0, 1]$ and $B \times [0, 1]$.

:::law One shadow
$A$ and $B$ are different: no homeomorphism leads from one to the other. But $A \times [0, 1]$ and $B \times [0, 1]$ are the same.
:::

*Turn the knob* and watch the inner fin. In the thick figure it can climb over the top of the tyre and come down outside. In the flat figure there is no top.

:::try tyre
Describe this exactly. Find a homeomorphism from the tyre to itself that carries the upright line at which the inner fin stands to an upright line on the outer side, and that moves nothing near the other fin.
+++ A hint
Cut a short piece out of the tyre, a bar with a square profile. Turn the profile in the middle of the bar by half a turn, and less and less towards both ends.
+++ Another hint
A square can be turned in itself without corners getting in the way if one first makes it round.
+++ Ours
Choose a piece of the tyre that contains the line of the inner fin in its middle and is so short that the other fin is not near it. It is a bar: its points are the pairs $(q, s)$ with $q$ in the square profile and $s$ between $-1$ and $1$. There is a homeomorphism from the square to a round disc that sends the centre to the centre and each ray from the centre to the ray in the same direction. Let $D_\alpha$ be the turn of the disc by the angle $\alpha$, carried over to the square. Send $(q, s)$ to $\bigl(D_\alpha(q), s\bigr)$ with $\alpha = (1 - |s|) \cdot 180°$.

This is continuous, and turning back is its inverse. At both ends, $s = \pm1$, nothing moves. So it fits together with the rest of the tyre, which stays at rest. In the middle, $s = 0$, the square is turned by half a turn. Its inner side goes to its outer side, upside down.

Now continue the map to the fins. The fin that has not been touched stays. The inner fin consists of the line on the tyre and what hangs on it. Send it to a fin on the image of the line, with the height reversed. On the line itself the two maps agree. So there is a homeomorphism from $B \times [0, 1]$ to $A \times [0, 1]$.
:::

:::try apart
And why are $A$ and $B$ themselves different? Say how somebody who knows only the open sets can find the ring, the two places where the whiskers stand, and the two rims.
+++ A hint
Take out single points and see what falls apart. For the rims, lay a thread around a point.
+++ Ours
*The ring.* If one takes out a place where a whisker stands, or a point of a whisker other than its end, the figure falls into two parts. If one takes out any other point, it does not. Consider the set of these other points: they are the ring without the two places, and the two ends of the whiskers. In this set the two ends are lonely, and no other point is. Leave them out, and add the points to which points of the rest tend. That is the ring, and the two places are the points of it whose loss divides the figure. A homeomorphism respects all this.

*The rims.* Let $p$ be a point in the inside of the ring as a surface. However small a neighbourhood of $p$ is given, one can lay a closed thread around $p$ in it, near to $p$, that cannot be drawn together to a point within the neighbourhood without passing over $p$. For a point on a rim this is not so: it has as small neighbourhoods as one likes, half discs, in which each closed thread that avoids $p$ can be drawn together without passing over $p$. So a homeomorphism carries the rims to the rims.

The two rims are two separate closed lines. In $A$ the two places lie on the same one, in $B$ on different ones. So no homeomorphism leads from $A$ to $B$.
:::

One may not cancel, then. From $A \times C = B \times C$ it does not follow that $A = B$, where "$=$" means the same up to homeomorphism.

What is the distance worth here? Stanisław Ulam asked long ago in the Scottish Book whether two worlds with distances must be the same, distance for distance, if their squares are, that is, the worlds of their pairs. In December 2026 Yoshito Ishiki [announced a proof](https://arxiv.org/abs/2612.05613): for compact worlds that are not empty this is so, if the distance of two pairs is made from the two single distances in one of the usual ways. And a common factor that is such a world may be cancelled as well. So distances are less patient than open sets. With a ruler in hand one sees the fin climb over the top, and the two thick figures are no longer the same.

:::try inside
Another surprise of the same kind. Find two spaces of which each is the same as a part of the other, although they are not the same.
+++ A hint
Look at stretches of the line, with and without their ends.
+++ Ours
Take all numbers from $0$ to $1$, once with both ends and once without them. The second is a part of the first. The first is the same as the stretch from $\frac13$ to $\frac23$ with its ends, and this is a part of the second.

They are not the same. From the stretch with ends one can take out two points, the ends, such that the rest hangs together. From the stretch without ends one cannot take out even one.

For finite spaces this cannot happen. Each would have at most as many cells as the other, so the same number, and so each would be the whole of the other, up to names.
:::

# Near without return
@ Can a place be near to another one, and not the other way round?

With a distance, nearness is mutual. If $A$ is three steps from $B$, then $B$ is three steps from $A$. In a finite space it is not so: the corner lies on the rim of the face, and not conversely. Is that only a play with words?

In living cells there is a molecule, RNA, which is a chain of letters. The chain folds, and its shape is what it works with. When it is copied, sometimes one letter is changed. Mostly the shape remains. Sometimes another one appears. So one would like to say which shapes are *near* to which: those that one change of a letter easily produces.

Here is a small model. A word has $8$ letters, each of them $0$ or $1$. Its "shape" is a number: the length of the longest block of equal letters in it. The word $00010110$ has the shape $3$.

:::piece mutate
:::

*Choose a shape.* The bars show which shapes come out if one changes one letter, chosen at random, in a word of this shape, chosen at random. Compare the way from $8$ to $4$ with the way from $4$ to $8$.

:::try traffic
Let $|P|$ be the number of words with the shape $P$. Let $P \to Q$ be the share of all changes of one letter, in words of the shape $P$, that lead to the shape $Q$. Show that
$$|P| \cdot (P \to Q) = |Q| \cdot (Q \to P) .$$
What follows if $P$ is rare and $Q$ is common?
+++ A hint
Count the pairs of a word with the shape $P$ and a word with the shape $Q$ that differ in exactly one letter.
+++ Ours
Let $n$ be the length of the words. From each word there are $n$ changes, so from the words of the shape $P$ there are $n |P|$. Of these, the ones that lead to $Q$ are as many as there are pairs of words, one with the shape $P$ and one with the shape $Q$, that differ in exactly one letter. The same pairs are counted from the other side. So both sides are this number divided by $n$.

If $Q$ is a thousand times as common as $P$, then the way from $P$ to $Q$ is a thousand times as likely as the way back, if there is a way at all.
:::

In the model there are only $2$ words with the shape $8$. One quarter of their changes leads to the shape $4$. The way back has a share of less than one hundredth. So from $8$ one is at once near $4$, and at $4$ one is far from $8$.

Bärbel and Peter Stadler, Günter Wagner and Walter Fontana have computed this for RNA. In 2001 they [proposed](https://doi.org/10.1006/jtbi.2001.2423) to describe what evolution can reach not with a distance but with a structure that says only, for each shape, what lies around it. It explains, for instance, why some changes are easy and their reversal is not.

Is what they use a space in our sense? Let us say that $Q$ lies around $P$ if the share $P \to Q$ is at least $\frac1{10}$, or if $Q = P$.

:::try fourth
In a space of cells the following holds: what lies around a cell that lies around $x$ lies also around $x$. Does it hold for the shapes? If it does not, what happens if one enforces it, by adding whatever is missing?
+++ Ours
It does not hold. A word of the shape $8$ becomes one of the shape $4$ in a quarter of all changes. A word of the shape $4$ becomes one of the shape $2$ in more than a sixth. But no single change leads from $8$ to $2$: of the eight equal letters, one of the two sides of the changed letter keeps at least four. So $4$ lies around $8$, and $2$ lies around $4$, and $2$ does not lie around $8$.

If one adds what is missing, one allows any number of changes. Then "around $P$" means: what can be reached from $P$ at all by easy changes. This is a space of cells. It answers the question where one can get to. But it does not know any longer whether it takes one easy change or fifty. And it has lost nearly all that was one way. From $4$ one comes to $5$, from $5$ to $6$, from $6$ to $7$ and from $7$ to $8$, each time with a share of at least $\frac1{10}$. So after adding what is missing, $8$ lies around $4$ as well. In the same way each of the shapes from $2$ to $8$ lies around each other one. Only the shape $1$ can be left and not reached.
:::

Here the idea of a space comes to an end, and it is good to see where. Open sets know what is around what. If $y$ lies around $x$, they do not say whether one easy change leads there or fifty. For "can one get there?" that is no loss, it is the point. For "how soon?" one needs more than open sets and less than a distance.

:::read R:dev.top.nearness.axioms.all-around | Four rules for what lies around a point
:::

# Your turn
@ Can you do without the ruler?

Four problems. In the first there is something to count, in the others something to catch, to shrink and to thicken.

:::try rotate
**Counting spaces.** On a set of $n$ points let $T(n)$ be the number of ways to make it into a space, where the points have names. So $T(1) = 1$, $T(2) = 4$, $T(3) = 29$, $T(4) = 355$, $T(5) = 6942$. Show that for each prime $p$ the number $T(p) - 2$ can be divided by $p$.
+++ A hint
Put the $p$ points on a ring and turn it by one place. What becomes of a space?
+++ Another hint
Which spaces look the same after the turn? Let $x$ lie on the rim of the point $k$ places further on.
+++ Ours
Turning the ring by one place makes each space into a space, and after $p$ turns each is back. So the spaces fall into groups: each space with all that come from it by turning. As $p$ is a prime, a group has $p$ members or only one. So $T(p)$ is, up to multiples of $p$, the number of spaces that do not change when the ring is turned.

Consider such a space, given by its relation $x \le y$. If no point lies on the rim of another one, it is the space in which each point is open. Otherwise let $x \le x + k$ for some $x$, counted round the ring, with $k$ not a multiple of $p$. By turning, this holds for every $x$. So $x \le x + k \le x + 2k \le \dots$, and as $p$ is a prime, one reaches every point in this way. So every point lies around every other one: only the empty set and the whole are open.

These are two spaces, and they are different since $p \ge 2$. So $T(p) - 2$ can be divided by $p$. For $p = 3$ this is $27$, and for $p = 5$ it is $6940$.
:::

:::try guards
**More guards.** In a town there are no rings of three or of four places, and each place has at least $d$ neighbours, $d \ge 1$. Several guards now move together: in their turn each of them goes one step or stays. Show that $d - 1$ guards are not enough.
+++ A hint
The thief is at $v$ and has $d$ ways out. How many of these can a single guard threaten who is not at $v$?
+++ Ours
We show that after the guards' move, if none of them has reached the thief, the thief can go to a place that no guard can reach with the next move.

Let the thief be at $v$, and let $u_1, \dots, u_d$ be different neighbours of $v$. A guard at $w \neq v$ threatens $u_i$ if $w = u_i$ or if $w$ is a neighbour of $u_i$. Could one guard threaten two of them, $u_i$ and $u_j$? If $w = u_i$, then $u_i$ and $u_j$ would be neighbours, and $v, u_i, u_j$ a ring of three. If $w$ is a neighbour of both, then $v, u_i, w, u_j$ is a ring of four. So each guard threatens at most one. With $d - 1$ guards one of the $u_i$ is free, and the thief goes there.

*The beginning.* The guards stand at $d - 1$ places at most. The thief needs a place that is not reached at once. Suppose that the guards threatened or occupied all places. Take a place $v$ where no guard stands. There is one, since a place together with its $d$ neighbours are already more than $d - 1$. Imagine the thief there with the turn. By what was shown, one of the neighbours of $v$ is not threatened. So the thief begins there.

For instance, there is a town with $10$ places in which each has three neighbours and the shortest rings have five places (the last one in the piece). There two guards are not enough.
:::

:::try smallest
**No smaller circle.** Show that a finite space with one, two or three cells that hangs together can be stripped to a single cell. So four is the least number of cells of a space that hangs together and is not a single cell after stripping.
+++ Ours
If two different cells lie on each other's rims, each of them is idle. So we may suppose that this does not occur. With two cells that hang together, $x \le y$. Then $x$ is idle because of $y$: around $x$ lie only $x$ and $y$.

With three cells that hang together, one cell is joined with both others, say $y$ with $x$ and $z$. Suppose first that $x$ and $z$ are not joined. Then $x$ is joined with $y$ only, and so idle: whichever of the two lies on the rim of the other, all that lies around $x$, or all that lies on its rim, is $x$ and $y$. If all three are joined, they lie in a row, $u \le v \le w$ after renaming. Around $u$ lie $v$ and $w$, and both lie around $v$. So $u$ is idle. In each case we come down to two cells that hang together: the map that takes out an idle cell sends steps to steps.

With four cells the circle shows that one can get stuck.
:::

:::try many
**Many shapes with one shadow.** For each number $n$ find $n$ flat figures of which no two are the same, but which all become the same when they are made thick.
+++ A hint
The thick figure does not know on which rim a whisker stands. What does the flat figure know about the numbers?
+++ Ours
Take a ring with $2n - 1$ whiskers, no two in the same direction from the centre, of which $k$ stand on the inner rim and the others on the outer one, for $k = 0, 1, \dots, n - 1$. In the thick figure one fin after the other can be carried from the inner side to the outer one, as above, each in a short piece of the tyre that contains no other fin. So all are the same as the figure with all fins outside. (In what order the whiskers stand round the rim does not matter: they are all alike, and a rim can be moved along itself so that the places go to any other places in the same order.)

The flat figures are different. As above, a homeomorphism carries rims to rims and places to places. So the two numbers, $k$ on one rim and $2n - 1 - k$ on the other, are determined, except for the question which rim is called the inner one. Since $k \le n - 1$ is less than half of $2n - 1$, the smaller of the two numbers is $k$.
:::

## Still open

*How many spaces are there?* No simple formula is known for $T(n)$. One counts with computers, and each further step is a large undertaking. In June 2026 Rafael Ayala [published the number for $19$ points](https://arxiv.org/abs/2606.31526). It has $39$ digits.

*How many guards does a town need?* For a town that hangs together and has $n$ places, Henri Meyniel conjectured in the 1980s that there is a number $c$ such that $c \sqrt n$ guards always suffice, whatever the town looks like. For some towns one needs about so many. For forty years nobody could even show that $n^{0.99}$ guards suffice, up to a constant factor. In November 2026 Joshua Erde [announced a proof](https://arxiv.org/abs/2611.36721) that about $n^{3/4} \ln n$ are enough, again up to a constant factor. Between $\frac12$ and $\frac34$ everything is open.

:::answer 3
**What is a space when there is no distance?** Answer for the last time. What must be given, what can be done with it, and what does one miss?
:::

:::ours
**Our answer.** A space without a distance is a statement about what lies around what. On a screen it says: the two faces lie around the edge, and the four faces and four edges around the corner. That is all, and it is enough. It is then settled whether a wall keeps water out, whether something hangs together, and what a motion is. The strange rule of eight neighbours for one colour and four for the other is not an agreement among programmers. It is the answer to the question who owns the corner.

Such a space can be small. Four points make a circle, and nobody can draw a walk around it together. One may strip what is idle, in any order, and always arrives at the same core. The same stripping decides whether a guard catches a thief. So a hole is not something that one sees. It is something round which one can run for ever.

One also pays a price. Shapes become so soft that two different ones can be the same as soon as they are made thick. And if one cell lies around another, the open sets do not say how many small changes lead there. If one only wants to know where one can get to, that is a relief. If one wants to know how soon, one needs more.

And there are worlds in which a distance would be wrong, because near is not mutual. From a rare shape one may come easily to a common one, and hardly ever back.
:::

:::found
- Why black and white squares need different rules for their neighbours, and who owns the corner
- A circle with four points, and the proof that it has a hole
- How to strip a finite space, and why the order does not matter
- When one guard catches a thief, and why king's moves help the guard
- Two different figures that become the same when they are made thick
- Why one shape can be near to another and not the other way round
- That the number of spaces on $p$ named points, less two, can be divided by $p$ for each prime $p$
:::
