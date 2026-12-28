title: Around nothing
question: What is a hole?
design: homology
needs: sums over finite sets, linear equations and dimension, continuous curves, closed and bounded sets; the last chapters use closed chains of steps with whole or fractional numbers
colour: #4a3fb5
form: chapters

# How many holes has a straw?
@ Can one count what is not there?

How many holes has a drinking straw? One, because it goes through. Two, because there is one at each end. And a shirt? It has an opening for the waist, one for the neck and two for the arms. Is that four holes, or three?

One cannot settle this by looking more closely. A hole is not a part of the shirt. If you take away all the cloth, no hole is left over. So how does one count holes, if there is nothing to be counted?

:::answer 0
Say it as well as you can, for a straw, a shirt, a net, a cave. **What is a hole?**
:::

Nobody can touch a hole, but one can go round it. A thread laid round the straw cannot be drawn together, as long as it stays on the straw. A thread laid round a spot on the wall can. So let us not look at the holes. Let us look at the threads, and find out which of them mean nothing.

## Round and rim

Lay a net over the cloth. It has *corners*, *edges* between them, and *faces*. A thread now runs along edges. We forget in which direction it runs and where it begins. We keep the edges that it uses an odd number of times, for out and back on the same edge is as good as nothing. What remains is a set of edges, and it has one property: *at each corner an even number of their ends meet*. (An edge that begins and ends in the same corner has two ends there.) We call such a set a **round**. It may consist of several closed threads, and the empty set is a round too.

A **patch** is a set of faces. Go once round each of its faces, and count how often you use each edge. The **rim** of the patch consists of the edges that are used an odd number of times. In a cloth an edge between two faces of the patch is used just twice, and it does not count.

Two sets of edges can be *added*: what is in both of them vanishes. Two patches are added in the same way, and a face that is in both vanishes. So the sum of two rounds is a round, and the rim of a sum of patches is the sum of their rims.

:::piece cells
:::

*Press a face, and its rim is added to the thread.* The dark places are holes in the sheet. Which threads can you make vanish? Can you turn the thread round both holes into two small ones, one round each hole?

:::law What does not count
Every rim is a round. Two rounds count as the same if their sum is a rim. So a round that is a rim counts as nothing.
:::

The first sentence needs a reason. Whoever goes once round a face leaves each corner as often as they come to it, and sums of rounds are rounds. The second sentence is an agreement, and everything that follows comes from it. A round that is a rim can be got rid of by adding the rims of faces, one after the other, as you have just done. A round that is *not* a rim goes about something that is missing.

:::try straw
Cover a straw with a net. Show that the round at the upper end and the round at the lower end count as the same.
+++ A hint
Find a patch.
+++ Ours
Take all faces of the straw as one patch. Each edge inside the wall belongs to two faces. An edge at one of the ends belongs to one. So the rim of the patch consists of the two end rounds together. Their sum is a rim, and they count as the same. *Two openings, and one hole.*

One end alone is no rim, so the hole is really there. For if an edge inside the wall is not in the rim of a patch, the patch contains both faces at this edge or neither. If this holds for all edges inside the wall, the patch is the whole straw or empty, and it never has one end alone as its rim. That there is no other hole takes a count, and we shall soon have a way to make it. (A straw of $k$ squares in a ring has $2k$ corners, $3k$ edges, $k$ faces, and no skin but the empty one.)
:::

A shirt can be spread out until it lies flat, with the waist as its outer edge. Then it is a sheet with three holes in it. So the shirt is a case of the sheet on which you have pressed.

:::try sheet
A sheet of squares, like a piece of squared paper, has $k$ holes: $k$ squares are missing, no two of them touching each other or the outer edge. Show that there are exactly $2^k$ different rounds, if one counts as the same what is to count as the same.
+++ A hint
First fill the holes with dark squares. Show that on the full sheet each round is the rim of exactly one patch.
+++ Another hint
For the full sheet: from each square go to the left until you are off the sheet, and count how many edges of the round you cross. Then ask which dark squares belong to the patch.
+++ Ours
*The full sheet.* Let a round be given. Mark each square from which one crosses an odd number of its edges on the way to the left. Lay a border of further squares round the sheet, and count from them too. None of them is marked. On the left, above and below nothing is crossed. On the right one crosses all edges of the round in this row. Add up, for all corners above the row, how many edges of the round meet there. Each number is even, and each edge above the row is counted twice, so the number of edges that lead down into the row is even. Of two squares side by side, just one is marked exactly if the edge between them is in the round. For two squares one above the other, compare the two ways to the left. Between them runs a horizontal line of the net. Go along it, from the outside to the edge in question. At each corner that you pass, an even number of edges of the round meet. So the count above, the count below and the edges on the line fit together: just one of the two squares is marked exactly if the edge between them is in the round. Hence the round is the rim of the patch of marked squares. No other patch will do. For the sum of two such patches would have an empty rim, so with each square it would contain all its neighbours, and at last a square at the outer edge, whose outer side would be in the rim.

*The sheet with holes.* Now each round belongs to one patch of the full sheet, and this patch contains certain ones of the $k$ dark squares. Any choice of them occurs, for instance with the rims of just these squares. Two rounds count as the same if their sum is the rim of a patch without dark squares, and that means that both patches contain *the same* dark squares. So there are as many different rounds as there are sets of holes, and that is $2^k$.
:::

So a round on the sheet says one thing only: which holes it goes about. The shirt has $2^3$ different rounds. Its number of holes is $3$, the number of independent rounds, and the round of the waist is the sum of the other three. Whoever counts four openings has counted one round that is there already with the other three.

:::found
- What a round is, and what a rim is
- Two openings of a straw are one hole
- A sheet with $k$ holes has $2^k$ different rounds
:::

# One piece at a time
@ How does one count if one cannot see?

The sheet lay before our eyes, and we could count its holes without any theory. But if somebody gives us only a list, with ten thousand triangles and the names of the edges and corners of each, there is nothing to look at. Can one read off the number of holes from the list?

One can, and one need not even be clever. Build the thing up, one piece at a time, and keep an account.

The account has three entries. Let $p$ be the number of pieces that hang together. Let there be $2^h$ different rounds, if rounds count as the same as before. And let there be $2^c$ **skins**: a skin is a patch without any rim, such as all faces of a hollow ball. The empty patch is a skin too, so a sheet of paper has $c = 0$, and a hollow ball, with two skins, has $c = 1$. As $h$ counts the independent rounds, $c$ counts the independent skins.

:::piece build
:::

*Add edges and faces in any order you like.* Before you press, say what will happen to the account.

:::try edge
Add an edge between two corners that are there already. Show that either $p$ falls by $1$, or $h$ rises by $1$, and nothing else changes.
+++ A hint
Can the new edge belong to a round? Count at each corner the ends of edges. In a net the number of corners with an odd count is even.
+++ Ours
*The two corners lie in different pieces.* Then these become one, and $p$ falls by $1$. The new edge $e$ belongs to no round. For take away $e$ from such a round, and look only at the edges that lie in the one piece. There an odd number of ends of edges meet at the end of $e$, and an even number at each other corner. But each edge has two ends, so these numbers have an even sum. This cannot be.

*They lie in the same piece.* Then there is a way between them, and with $e$ it makes a round $r$. (If $e$ begins and ends in the same corner, $e$ alone is $r$.) The new rounds are the old ones, and the old ones with $r$ added. So there are twice as many. The patches have not changed, and neither have the rims. So there are twice as many different rounds, and $h$ rises by $1$.
:::

:::try face
Add a face whose edges are there already. Show that either $h$ falls by $1$, or $c$ rises by $1$, and nothing else changes.
+++ A hint
Is the rim of the new face a rim already, without it?
+++ Ours
*It is no rim yet.* Then the new rims are the old ones, and the old ones with this one added. There are twice as many rims, and the rounds are the same. So only half as many of them are different, and $h$ falls by $1$. A new skin would contain the new face, and the rest of it would be a patch with the same rim. There is none.

*It is a rim already*, of a patch $q$. Then no new rims appear, and $h$ remains. But $q$ and the new face together have no rim. So the new skins are the old ones, and the old ones with this one added. There are twice as many, and $c$ rises by $1$.
:::

So each piece does one of two things. An edge joins, or it makes a hole. A face fills a hole, or it closes a skin. There is no third case, and a machine can decide which one it is: it has to find out whether one set of edges is a sum of others, and this is a matter of elimination, as with linear equations.

:::law The account
A net with $V$ corners, $E$ edges and $F$ faces satisfies
$$V - E + F = p - h + c .$$
:::

For it is true of the empty net, a new corner adds $1$ to both sides, and we have just seen what the edges and the faces do. On the left stand things that one counts by pointing at them. On the right stand things that nobody can point at. The three numbers on the right do not depend on the order in which one has built, since they were explained for the finished net.

## What the account says about surfaces

A closed surface has a net in which each edge belongs to exactly two faces. Suppose that one can get from each face to every other by crossing edges.

:::try surface
How many skins has a closed surface? How many holes has a torus, and how many has a ball with $g$ handles? For a ball with $g$ handles $V - E + F = 2 - 2g$.
+++ A hint
If a skin contains a face, what about the neighbours of this face?
+++ Ours
If a skin contains a face, it contains the neighbour across each edge, or the edge would be in the rim. So it contains all faces. And all faces together have no rim. So there are two skins, the empty one and the full one, and $c = 1$. Also $p = 1$.

Hence $h = 2 - (V - E + F)$. For the ball it is $0$, for the torus $2$, and for a ball with $g$ handles $2g$.
:::

A torus has two holes. One is the hole in the middle of the ring, through which one can put a finger. The other is the hollow inside of the tube. Our threads know no difference between them. Both are places round which one can go.

:::try refine
Cut an edge into two by a new corner. Or cut a face into two by a new edge between two of its corners. Show that $p$, $h$ and $c$ do not change.
+++ A hint
A new edge that ends in a new corner joins something. What does the last piece do?
+++ Ours
*The edge.* Each round that contains one half contains the other, since only two edges meet at the new corner. So the rounds correspond one to one, and so do the rims. The same faces make up the skins, and the same corners hang together.

*The face.* Begin with the net that has the whole face, and take the face out. Put in the new edge. Its ends lie in one piece, so $h$ rises by $1$. Now put in the first half. Its rim contains the new edge, which no other face has. So it is no rim yet, and $h$ falls by $1$. Now the second half is missing. The rims of the two halves have the rim of the whole face as their sum. So the rim of the second half is a rim exactly if the rim of the whole face would have been one. So it does to the account just what the whole face did.
:::

So making a net finer changes nothing. And every net can be made so fine that all its faces are triangles with three different corners, and two triangles have nothing in common, or one corner, or one whole edge. We speak of nets with finitely many pieces, in which each face is a polygon that is sewn on along a closed walk of one or more edges. The walk may use an edge twice, even if the edge then drops out of the rim.

First cut each edge into three. In each face put a new corner, and join it to one corner on the walk about the face. This new edge ends blindly, so it is in no round, and the rim of the face does not change. Then follow the walk and join the new corner to each corner that comes, with a new edge each time, also if the walk has been at this corner before. Now all faces are triangles, and each has three different corners. But two of them may still have two corners in common and not the edge between them.

So cut all of them once more: each edge into two by a new corner, and each triangle into six, by a new corner inside that is joined to the six corners on its rim. Each small triangle then has one old corner, the middle of one edge and the inside of one triangle as its corners. These three belong to it alone, for different edges have different middles, and the corners of a triangle are different. In the same way the ends of a small edge belong to it alone. So what two small triangles have in common is just what their common corners span.

[For nets of such triangles the three numbers, counted with even and odd, depend only on the shape](A:top.singular.simplicial). So they are the same for any two nets on the same shape. They belong to the shape, and the net is only a scaffolding.

Enrico Betti studied such numbers in 1871, and Henri Poincaré named them after him. It was Poincaré who built a theory on rounds and rims, in 1895.

# Nobody has a map
@ What can one learn from neighbours alone?

Small sensors have been thrown out of an aeroplane over a forest. Each one notices a fire up to the distance $1$. None of them knows where it is. All that a sensor can say is which other sensors it hears, and it hears those at a distance of at most $\sqrt3$. Is every place in the forest watched?

It seems that this cannot be known. The list of neighbours says nothing about places. But let the edge of the forest be known: some of the sensors stand along it, one after the other, each within hearing of the next, and the lines between them form a closed fence that does not cross itself.

Make a net from the list. Its corners are the sensors, its edges are the pairs that hear each other, and its faces are the triples in which each hears both others. The net need not lie flat. Its triangles may cover each other many times.

:::piece fence
:::

*Switch sensors off, and see how few will do.* The gold triangles have the fence as their rim. The list of neighbours is enough to find them.

:::try triangle
Three sensors hear each other. Show that they watch the whole triangle between them.
+++ A hint
Let $P$ be a point of the triangle. How large is the largest of the three angles at which one sees the sides from $P$?
+++ Ours
Let $P$ be a point of the triangle $ABC$, and no corner. The angles at $P$ over the three sides add up to $360°$, so one of them is at least $120°$, say the one over $AB$. (If $P$ lies on a side, that side is seen at $180°$.) Let $a = |PA|$ and $b = |PB|$. If both were greater than $1$, then
$$|AB|^2 = a^2 + b^2 - 2ab\cos\angle APB \ge a^2 + b^2 + ab > 3 .$$
But $|AB| \le \sqrt3$. So $A$ or $B$ is at most at the distance $1$ from $P$.
:::

:::try fence
Suppose that the fence is the rim of a patch of this net. Show that every place inside the fence is watched.
+++ A hint
Suppose that a place $P$ inside is not watched. Then it lies in none of the triangles.
+++ Another hint
Shoot a ray from $P$ to the outside. How often does it cross the rim of a single triangle in which $P$ does not lie?
+++ Ours
Suppose that $P$ is not watched. By the last task it lies in none of the triangles of the patch. Shoot a ray from $P$ that meets no sensor. It crosses the rim of each triangle an even number of times, $0$ or $2$, since it begins outside and ends outside.

Now add up over all triangles of the patch. Edges that occur an even number of times fall out, and the fence remains. So the ray crosses the fence an even number of times. But the places inside a closed line that does not cross itself are just those from which a ray crosses it an odd number of times. That is how one tells inside from outside. So $P$ is not inside.
:::

The proof does not care whether the triangles lie side by side or in a heap. It uses only that the fence, which goes about the whole forest, is a rim in the net. If a round about something counts as nothing, then there is nothing missing inside.

:::try silent
If the test says no, is some place unwatched? Look for four sensors.
+++ A hint
Four sensors in a square. When does nobody hear the sensor opposite?
+++ Ours
No. Put four sensors at the corners of a square with the side $1.3$, and let it be the fence. The diagonal is $1.3 \cdot \sqrt2 = 1.838\dots$, which is more than $\sqrt3 = 1.732\dots$ So there are four edges and no triangle, and the fence is no rim. But the middle has the distance $0.919\dots$ from each corner, and the whole square is watched: each quarter of it, a square with the side $0.65$, lies within the distance $0.65\sqrt2 = 0.919\dots$ of its corner.

So a yes is a proof, and a no is only a warning.
:::

Vin de Silva and Robert Ghrist studied such networks in 2007, with sensors that have no way to find out where they are.

:::answer 1
You have counted holes in things that you could see, and in lists that nobody can look at. **What is a hole?** And what does one need to know about a thing in order to count its holes?
:::

# Points and prizes
@ When do differences come from heights?

Three teams have played each other. $A$ has beaten $B$ by $3$ goals, $B$ has beaten $C$ by $2$, and $C$ has beaten $A$ by $1$. How strong is each team?

If each team had a strength, a number, and if each result were the difference of two strengths, then the three differences along the round $A$, $B$, $C$, $A$ would add up to $0$. They add up to $3 + 2 + 1 = 6$. So no such numbers exist. Yet the results do say something about strength, and they also say something else. Can one separate the two?

## Rounds with numbers

For this we need directions. Give each edge of a net an arrow, in one way or the other. A **round** is now a number on each edge, *so that at each corner as much flows in as flows out*. A negative number flows against the arrow. Going once round $A$, $B$, $C$, with a $1$ on each edge, is such a round, and so are its multiples and sums. The rim of a face is the round that goes once about it, in a direction that is chosen for the face.

The numbers may be fractions, or real numbers. The proofs about edges and faces go through almost word for word, if one says “dimension” where we counted doublings: $h$ is now the dimension of the rounds, less the dimension of the rims. An edge that joins adds no round, an edge that does not adds one dimension. The equation $V - E + F = p - h + c$ holds as before.

**Results** are also a number on each edge, but without any condition: the number says by how much the beginning of the arrow is ahead of its end. If $A$ has beaten $B$ by $3$, an arrow from $A$ to $B$ carries a $3$. A *difference of heights* is, on each arrow, the height of its beginning less the height of its end. The *sum* of results along a round is the sum over all edges of the result times the flow.

:::try heights
Show: results are the differences of heights, one height for each corner, exactly if their sum along every round is $0$.
+++ A hint
Choose the height of one corner. How do the results fix the others?
+++ Ours
If there are heights, then a corner with the height $t$ contributes $t$ times what flows out, less $t$ times what flows in. That is $0$, and so is the sum along the round.

Suppose now that all sums along rounds are $0$. In each piece of the net choose a corner and give it the height $0$. Reach another corner along a way, add up the results on the way, and give the corner this sum with the opposite sign. (Against an arrow the result counts with the opposite sign.) A second way gives the same number, since the first way there and the second one back form a round. And across each edge the difference of the heights is the result, for one may take a way to one end of it and then the edge.
:::

:::piece scores
:::

*Press a game, and change its result.* An arrow goes from the winner to the loser. On the right are the heights that fit best: the squares of what is wrong with their differences, added up over all games, have the smallest sum. What does not fit is a round.

:::try split
Show that all results on a net can be written in exactly one way as a sum of two parts: differences of heights, and a round.
+++ A hint
Multiply the two parts edge by edge, and add up. What comes out?
+++ Another hint
Then compare dimensions. How many dimensions have the differences of heights, if the net has $V$ corners and $p$ pieces? How many have the rounds?
+++ Ours
Let $d$ be a difference of heights and $r$ a round. The sum of $d$ along $r$ is $0$, as we have just seen. If something is of both kinds, then its sum along itself is $0$. That is a sum of squares, so it is $0$ on each edge. So nothing but $0$ is of both kinds, and there is at most one way to write results as such a sum.

Two choices of heights give the same differences exactly if they differ by a constant on each piece. So the differences of heights have $V - p$ dimensions. The rounds have $E - V + p$: this is the account without faces. Together that is $E$, the dimension of all results. So the sums fill everything.

These are also the heights that fit best. For $r$ is what the differences $d$ miss. With other heights one misses $r + d'$, where $d'$ is a difference of heights too. The sum of the squares is then that of $r$ and that of $d'$ together, since the products of $r$ and $d'$ add up to $0$.
:::

For our three teams the flow of $6$ is shared out over the three games, $2$ for each. What is left is that $A$ beats $B$ by $1$, that $B$ and $C$ are equal, and that $A$ beats $C$ by $1$. These come from heights: $A$ stands one goal above the other two. The rest is a round in which everybody beats the next one by $2$, as in the game of stone, scissors and paper. It says nothing about strength. *What the best heights leave over is always a round.*

## Round the lake

Now put faces into the net. In a country with fields, each farmer has measured how much the ground falls along the edges of the field. Each of them has checked the work: round each field the sum is $0$. We say that the results *fit in each field*. Do they come from heights?

If the country is a sheet without holes, they do, for each round is a sum of rims. But suppose that there is a lake in it. Nobody measures on the water. Somebody walks round the lake and adds up what the farmers say, and is $4$ metres lower at the end than at the start, in the same place. No farmer has made a mistake that anybody could point to.

:::try lake
Suppose that the results fit in each field. Show that the sum along a round depends only on what the round counts as. Then show: results that fit in each field, if one counts as the same what differs only by differences of heights, have exactly $h$ dimensions.
+++ A hint
Results give a number to each round. Which results give $0$ to all of them? Which give $0$ to all rims?
+++ Another hint
A linear function on the rounds alone can be continued to a linear function on all ways to put numbers on edges. What is such a function?
+++ Ours
If two rounds differ by a rim, their sums differ by the sum along this rim. That is $0$, for it is $0$ along each field. This is the first claim.

Results are the same thing as a linear function on all distributions of numbers on the edges. Restrict it to the rounds. Every linear function on the rounds arises in this way, since it can be continued. Two results give the same function on the rounds exactly if they differ by differences of heights: the first task on heights says so. They fit in each field exactly if the function is $0$ on the rims.

So what we count are the linear functions on the rounds that vanish on the rims. They have as many dimensions as the rounds have, less those of the rims, and that is $h$.
:::

Here is the hole again, seen from the other side. We found holes by *going round* them. Now they are found by those who *measure*. If all is well in each small place, and yet it does not fit as a whole, then there is a hole, and each independent way not to fit is one hole. In each country both counts give the same number.

:::read R:dev.comb.heights.loops.which-sign-is-wrong | When do differences come from heights?
There one looks for the one wrong sign among many, and learns how many rounds one has to test.
:::

:::read R:dev.top.sheaves.exact.around-the-lamp | Where is surjectivity lost?
The lake becomes a lamp on a square, and the heights become directions.
:::

# Twice round
@ Can a hole vanish if one goes round it twice?

First we counted edges as even or odd, and then we put numbers on them. Does it make a difference? For the sheet, the straw and the torus one gets the same count. Here is a strip for which something happens.

Give one end of a paper strip half a twist, and glue it to the other end. The band has only one edge, and the edge runs round twice. Lay a second line along the middle. It runs round once.

:::piece twice
:::

*Press a square: once for a turn against the clock, twice for a turn with it.* The right side is glued to the left one upside down. Can you find a patch whose rim runs only along the edge and along the middle?

:::try mobius
Show that the edge of the band, as a round with numbers, counts as the same as twice the middle line. What is the edge if one counts only even and odd?
+++ A hint
Cut the band along its middle, and let all of it be one long strip.
+++ Ours
Cut the band along the middle line. What one gets is one strip, twice as long, whose one side is the old edge. Its other side is the middle line, run through twice. All squares of this strip can be turned in the same sense, for it is a band with two sides. Then the rim is the edge in one direction, and the middle line twice in the other. So the edge less twice the middle line is a rim.

If only even and odd are counted, then twice is nothing. So the edge of the band is itself a rim, namely the rim of all squares.
:::

Now sew a disc to the band along its edge. In the disc the edge is a rim, so it counts as nothing. But it is as good as twice the middle line. So *twice the middle line counts as nothing*. And the line itself?

:::try half
Find a net for this surface with very few pieces. Show: with even and odd this surface has $h = 1$ and $c = 1$. With fractions it has $h = 0$ and $c = 0$. With whole numbers only, the middle line is no rim, and its double is one.
+++ A hint
Cut along the middle line once more. What do the strip and the disc make together, and what is the rim of it?
+++ Ours
Cut the band along its middle line. As before, one gets a long strip that closes to a ring. One side of it is the old edge, and there the disc is sewn on. A ring whose one side is closed by a disc is a larger disc. Its rim is the other side of the ring, and that is the middle line, run through twice. So there is a net with one corner on the middle line, one edge $a$, which is the middle line itself and a round, and one face, whose rim is $a + a$.

*Even and odd.* The rim is empty. So $a$ is no rim, $h = 1$, and the face is a skin, $c = 1$.

*Fractions.* The rim is $2a$. So $a$ is the rim of *half* a face, and nothing is left: $h = 0$. No multiple of the face has the rim $0$ except the multiple $0$, so $c = 0$.

*Whole numbers.* The rims are the even multiples of $a$. So the middle line $a$ is not among them, and $2a$ is.
:::

So there is a hole that one feels only when going round it an odd number of times. With fractions it cannot be seen, for whoever may take half a face can fill it. With even and odd it looks like any other hole. The account holds in both cases, for $1 - 1 + 1 = 1 - 1 + 1 = 1 - 0 + 0$. The left side does not ask which numbers we use, but the split on the right side does.

:::try klein
Glue the sides of a square: the lower side to the upper one in the same direction, and the left side to the right one with a twist. Count $h$ and $c$ for even and odd, and for fractions.
+++ A hint
One corner, two edges $a$ and $b$, one face. Walk once round the square.
+++ Ours
All four corners become one. Both edges are rounds. Once round the square one meets the horizontal side $a$ twice, in opposite directions, and the vertical side $b$ twice in the *same* direction. So the rim is $2b$.

Even and odd: the rim is empty, so $h = 2$ and $c = 1$. Fractions: $2b$ and so $b$ is a rim, $h = 1$ and $c = 0$. And $1 - 2 + 1$ is $0$ in both cases.
:::

:::try twosides
A closed surface has a net in which each edge belongs to two faces, and one can get from each face to every other. Show that with fractions $c = 1$ if all faces can be turned so that they agree, and otherwise $c = 0$. (Two neighbours *agree* if they run through the edge between them in opposite directions.)
+++ A hint
What does a skin say about the numbers on two neighbouring faces?
+++ Ours
A skin is a number on each face, so that the rims cancel on each edge. Two faces meet at each edge, so their numbers are equal if they agree, and opposite if they do not. So the size of the number is the same on all faces. If it is not $0$, turn over each face with a negative number, and all faces agree. Conversely, if all faces agree, the number $1$ on each is a skin, and all skins are its multiples.
:::

:::answer 2
The same surface may have a hole for one kind of numbers and none for another. **What is a hole?** Is it in the thing, or in the way of counting?
:::

# What a band leaves over
@ How does one count the holes of what is outside?

Lay a closed curve on a table, one that does not cross itself. Let a twisted band, a Möbius band, stand over the table, with its whole edge on the curve and the rest above. The band may be stretched and bent as one likes. *It has to cross itself.* But why? The band may be as wild as a coastline, with no smooth piece anywhere, and nobody can follow it with a finger.

So let us look not at the band but at everything that is *outside* it. In that region of space we lay rounds of straight pieces.

- A **chain** is a sum of finitely many points, or segments, or triangles, or tetrahedra, each with a direction and with a number, which may be a fraction. A piece with the opposite direction counts as the piece with the opposite number. Pieces may be cut into smaller ones, and this changes nothing.
- The rim of a segment is its end less its beginning. The rim of a triangle $PQR$ consists of its sides $PQ$, $QR$ and $RP$. The rim of a tetrahedron consists of its four faces, each one going against the clock when one looks at it from outside, or each one the other way, if the tetrahedron has the opposite direction. A point has no rim.
- A **round** is a chain with the rim $0$. Each rim is a round: in a triangle each corner is once an end and once a beginning, and in a tetrahedron two neighbouring faces run through their common edge in opposite directions. A round *fills* in a region if it is the rim of a chain in the region.

A round of segments we call a **closed thread**, and a round of triangles a **closed skin**. The surface of a cube, for instance, cut into triangles that all go against the clock as seen from outside, is a closed skin.

## Two walls

:::try walls
Let $A$ and $B$ be closed and bounded sets. Let $z$ be a round that fills outside $A$, as the rim of $a$, and also outside $B$, as the rim of $b$. Then $a - b$ is a round that avoids $A \cap B$. Suppose that it fills outside $A \cap B$. Show that $z$ fills outside $A \cup B$.
+++ A hint
Let $a - b$ be the rim of $c$. Cut $c$ into pieces so small that none of them meets both $A$ and $B$. Why is this possible?
+++ Another hint
So $c = c_1 + c_2$, where $c_1$ avoids $A$ and $c_2$ avoids $B$. Write $a - b = \partial c_1 + \partial c_2$, with $\partial$ for the rim, and move the things that avoid $A$ to one side.
+++ Ours
The chain $c$ avoids $A \cap B$. If there were pieces of $c$, as small as one likes, that meet both $A$ and $B$, then a sequence of them would close in on a point of $c$ that lies in both sets, since the sets are closed. So small pieces meet at most one of them. Let $c_1$ be the sum of the pieces that avoid $A$, and $c_2$ the sum of the others. These avoid $B$.

From $a - b = \partial c_1 + \partial c_2$ we get
$$a - \partial c_1 = b + \partial c_2 .$$
The left side avoids $A$, and the right side avoids $B$. It is *one* chain, so it avoids both. Its rim is $z$, since a rim has no rim.
:::

What this says about holes is easy to picture. Two walls stand in a room, and a thread fills outside each of them alone. If it does not fill outside both together, then the two fillings, one less the other, form a closed skin that cannot be filled without meeting a point that belongs to both walls.

## Join it to a tip

Choose a point $T$, the *tip*, and join each piece of a round to it: a segment $PQ$ gives the triangle $TPQ$, and a triangle $PQR$ the tetrahedron $TPQR$. All sides that contain $T$ cancel, since the round has no rim. So the round is the rim of what one gets. In the whole space, therefore, every closed thread and every closed skin fills. (Points are different. A chain of points fills just when its numbers have the sum $0$, for otherwise something is left over at the tip.) The art is to choose the tip so that one misses certain points.

*A closed thread fills outside each point $x$ that is not on it.* The triangle $TPQ$ misses $x$ if $T$ is not in the plane through $P$, $Q$ and $x$. If $x$ lies on the line $PQ$, but not between $P$ and $Q$, it is enough that $T$ is not on this line. So only finitely many planes and lines are forbidden, and they do not fill space.

For a closed skin $S$ and a point $u$ that is not on it, choose the tip outside the planes of its triangles and outside the planes through $u$ and an edge. (If $u$ lies on the line of the edge, avoid this line.) Then $u$ lies on no side of a tetrahedron. Add up the numbers of the tetrahedra in which $u$ lies, with the sign $+$ or $-$ for the direction. The sum $n_u$ says how often $S$ **goes about** $u$. It does not depend on the tip. For go from $u$ along a ray that meets no edge, until you are outside of everything. In the end the sum is $0$. It changes only where the ray passes a triangle of the rim, that is, of $S$, by the number of this triangle, with a sign for the direction in which one passes. Between two tetrahedra it does not change, for there the common sides cancel. So $n_u$ can be read off from the ray and the skin alone.

For the same reason $n_u$ does not change as long as $u$ moves without meeting $S$. And if $u$ runs along finitely many segments that meet the triangles of $S$ only at inner points, never at a corner of the path and never lying along a triangle, it changes at each passage by the number of the triangle, with the sign for the direction. We shall count passages only along such paths. The surface of a cube goes once about each point inside, and not at all about the points outside.

*If a closed skin goes $0$ times about each of finitely many points, it fills outside these points.* Join it to a tip as above. A point $u$ lies in some of the tetrahedra, and their numbers have the sum $0$. Cut a very small cube about $u$ out of each of them. Together one has cut out the cube $0$ times, so the rim is the same as before. And what is left avoids $u$ and can be cut into tetrahedra.

:::try arc
Let $A$ be an arc. That is a set that one passes through from one end to the other in a certain time, without a jump and without coming to the same point twice, however wild it lies in space. Show that every closed thread outside $A$ fills outside $A$.
+++ A hint
Halve the time. Use the task of the two walls with the two halves of the arc, which have one point in common.
+++ Another hint
Suppose that it does not fill. Then it does not fill outside one of the halves, nor outside one of the quarters, and so on.
+++ Ours
Let the halves be $A_1$ and $A_2$, with the point $m$ in common. Suppose that the thread $z$ fills outside each of them, as the rim of $a$ and of $b$. The skin $a - b$ goes about $m$ a certain number $n$ of times. Add to $b$ the surface of a very large cube, $n$ times. It avoids $A$, it has no rim, and it goes once about $m$. So now $a - b$ goes $0$ times about $m$, and it fills outside $m$. By the task of the two walls $z$ fills outside $A$.

So if $z$ does not fill outside $A$, it does not fill outside one of the halves, then not outside one half of this half, and so on. The times shrink to one moment, and since there is no jump, the parts of the arc shrink to a point $x$. Outside $x$ the thread fills, as the rim of a chain. The chain avoids $x$, so it avoids a small ball about $x$, and in this ball lies one of our parts. This is a contradiction.
:::

An arc has no hole, and it leaves none outside. A closed curve does.

## How often is a thread linked?

Let $z$ and $c$ be two closed threads that do not meet. Fill $z$ in the whole space by a chain $s$, and choose the tip so that $c$ meets the triangles of $s$ only at inner points, never at a corner of $c$, and never runs along one of them. Again only finitely many planes are forbidden. Now count how often $c$ passes through $s$, with a sign for the direction and with the numbers on the triangles and on $c$. This is the **linking number** $L(z, c)$. If one adds two closed threads, on either side, the linking numbers are added too, for one can choose one tip that is good for all of them.

We often want to *run along* a closed thread. A **closed way** is one that can be run through once, segment by segment. Every closed thread is a sum of closed ways, each multiplied by a number. For turn its segments so that all numbers are positive. Start along one of them. At each corner as much flows out as in, so one can go on, until one comes to a corner for the second time. Take away the closed way that one has found, multiplied by the smallest number on it. At least one segment disappears, and what is left is a closed thread again. After finitely many steps nothing is left. If the numbers were whole, all the factors are whole.

:::piece link
:::

*Press a crossing to change which thread is above.* The number counts the crossings at which the violet thread runs above the gold one. It counts $+1$ if the gold thread, seen by somebody who runs along the violet one, passes from the left to the right, and $-1$ if it passes from the right to the left. Why is this the linking number? Let a curtain hang down from the violet thread, to a depth below both threads, and close it there by a floor. This is a filling. The gold thread passes through the curtain just where the violet one is above it, and it never reaches the floor.

*The number does not depend on the choice of $s$.* Two fillings differ by a closed skin. By what we have just seen we may suppose that $c$ is a closed way. Go once along it. The number of times that the skin goes about the place where one is changes with each passage, and in the end it is what it was at the beginning. So the passages add up to $0$.

*If $c$ is the rim of a chain $t$ that $z$ does not meet, then $L(z, c) = 0$.* For each point $x$ of $t$ there is a filling of $z$ that avoids $x$, and so it avoids a small ball about $x$. Finitely many of these balls cover $t$. Cut $t$ into triangles so small that each lies in one of them. Then for each small triangle there is a filling of $z$ that does not meet it at all, so its rim has the linking number $0$ with $z$. The sum of these rims, each with the number of its triangle, is $c$.

*Two linked threads cannot be pulled apart.* Let the corners of the threads move without a jump, with straight segments between them, so that the threads never touch. Then there is a number $\delta > 0$ such that at each moment they are at least $\delta$ apart. Divide the time into parts so short that in each part no corner moves as far as $\frac\delta3$ from where it was at the beginning. If a segment $PQ$ becomes $P'Q'$ in one part, take the two flat triangles $PQQ'$ and $PQ'P'$. Each of their points is less than $\frac\delta3$ away from $PQ$. We call the triangles of all segments together a **narrow strip**. The sides $PP'$ and $QQ'$ cancel as one goes round, so its rim is the old thread less the new one.

In each part of the time exchange first the old $z$ for the new one, while $c$ stays where it was. The strip does not meet $c$, which is at least $\delta$ away from the old $z$. Then exchange the old $c$ for the new one. The strip lies within $\frac\delta3$ of the old $c$, and the new $z$ within $\frac\delta3$ of the old one, so they do not meet either. Hence the linking number stays the same. If at last a plane lies between them, join $z$ to a tip on its own side. Then $c$ does not meet this filling, and the linking number is $0$.

Now let $C$ be a wild closed curve that $z$ does not meet. Go once round it, in the order in which the curve itself runs, and note places so close to each other that the piece of $C$ between two neighbouring ones lies in a small ball that $z$ avoids. For each place take a *corner*: the place itself, or a point so near to it that it lies in the balls on both sides. Join neighbouring corners by segments. We call this a **fine polygon** for $C$, and its linking number with $z$ is $L(z, C)$.

All fine polygons give the same number. First move each corner to its place on $C$. The old segment, the new one and the two short ways between them make a closed thread in one of the balls. It fills there, and $z$ avoids the ball. So the number stays the same. Then put more places in between. In each of the balls a segment is replaced by a way with the same ends, and again the two together fill in the ball. In this way any two polygons with their corners on $C$ lead to a third that has the places of both.

The corners need not lie on $C$, and this gives us freedom. Let a chain be given, and perhaps some places on $C$ that the chain avoids and that are to stay corners. Put at least one other corner between any two of these. Choose the other corners one after the other, each outside finitely many planes. Then the polygon meets the triangles of the chain only at inner points, never at a corner of the polygon, and does not run along them. And if a part of $C$, with its two ends, avoids a chain, the polygon avoids it there as well, if it is fine enough and its corners are near enough to $C$.

:::try circle
Let $C$ be a closed curve in space that does not cross itself. Show that a closed thread $z$ outside $C$ with $L(z, C) = 0$ fills outside $C$. (Two arcs make a circle.)
+++ A hint
Let $C$ consist of the arcs $A$ and $B$ with the ends $u$ and $v$ in common. Then $z$ is the rim of a chain $a$ outside $A$ and of a chain $b$ outside $B$. How often does $a - b$ go about $u$, and how often about $v$?
+++ Another hint
Follow a fine polygon for the arc $B$ from $u$ to $v$, and count its passages through $a - b$.
+++ Ours
Let the skin $a - b$ go $n_u$ times about $u$ and $n_v$ times about $v$. Take a fine polygon for $C$ with corners at $u$ and at $v$, which stay where they are, since the skin avoids both. Follow the part that belongs to $B$, from $u$ to $v$. Each passage through the skin changes how often it goes about the point where one is. So the passages, with their signs, add up to $n_v - n_u$ or its opposite.

But $B$ does not meet $b$, and neither does the polygon near it. So these are the passages through $a$. And $A$ does not meet $a$. So they are the passages of the whole polygon through $a$, and their sum is $L(z, C) = 0$. So $n_u = n_v = n$.

Add the surface of a very large cube to $b$, $n$ times. Now $a - b$ goes $0$ times about both points, and it fills outside $A \cap B$. By the task of the two walls $z$ fills outside $C$.
:::

So outside a closed curve there is at most one hole, for only the linking number tells one thread from another. That there is one is shown by a small trick with a cube. It can be used twice.

:::try split2
Let $C$ consist of the arcs $A$ and $B$ as before. Take the surface of a small cube about $u$, with $v$ outside, and all triangles going against the clock as seen from outside. Cut it so small that no triangle meets both $A$ and $B$. Why is this possible? Let $s$ be the sum of those that avoid $A$, and $z$ the rim of $s$. Show that $z$ avoids $C$ and that $L(z, C)$ is $1$ or $-1$.
+++ A hint
The rest of the surface avoids $B$, and its rim is $-z$.
+++ Ours
$A$ and $B$ have only $u$ and $v$ in common, and these are not on the surface. So on the surface there is a positive distance between them. As $s$ avoids $A$, so does $z$. The rest $s'$ of the surface avoids $B$, and $z = -\partial s'$, since the whole surface has no rim. So $z$ avoids $B$ too.

$L(z, C)$ counts the passages of a fine polygon for $C$ through $s$. The arc $A$ does not meet $s$, so only the part for $B$ counts. And $B$ does not meet $s'$. So we may count its passages through the whole surface. This goes once about $u$ and not about $v$. So the passages from $u$ to $v$ add up to $1$ or $-1$.
:::

## The band

Let $M$ be a twisted band in space that does not cross itself, however wild. Let $C$ be its edge and $m$ its middle line.

:::try even
Let $z$ be a closed thread with whole numbers that avoids $M$. Show that $L(z, C)$ is even.
+++ A hint
What does the edge count as on the band?
+++ Ours
On the band the edge less twice the middle line is a rim. The band is the image of a paper strip whose two ends are glued upside down. Divide the strip by a fine net of triangles that has the middle line among its lines and fits at the glued ends. Replace the image of each triangle by the flat triangle with the same corners in space. (If the three corners lie on a line, leave the triangle out. Its sides cancel, once they are cut at the corner in the middle.) If the net is fine, the image of each triangle lies in a small ball that $z$ avoids, and then so does the flat triangle. Their lines along $C$ and along $m$ are fine polygons for $C$ and for $m$. So a fine polygon for $C$, less twice one for $m$, is the rim of a chain that $z$ does not meet. Hence $L(z, C) = 2 L(z, m)$. And $L(z, m)$ is a whole number. For $z$ has whole numbers, and if we fill it by joining it to a tip, each triangle takes over the number of its segment.
:::

:::try two
Show that there is a closed thread $w$ outside $M$ with $L(w, C) = 2$.
+++ A hint
Cut the band across at two places. It consists of two strips $R_1$ and $R_2$, which have two arcs in common, $K_1$ and $K_2$. Use the trick, with a skin that goes once about each point of $K_1$ and not about the points of $K_2$.
+++ Another hint
Two parts of the edge $C$ belong to $R_2$. In which directions does $C$ run through them?
+++ Ours
Divide space into cubes, much smaller than the distance of $K_1$ and $K_2$. Take all cubes that $K_1$ meets, with the cubes that touch these. Let $S$ be the sum of the surfaces of all these cubes, where the squares between two of them cancel. It avoids $K_1$ and $K_2$, and it goes once about each point of $K_1$ and not about any point of $K_2$.

Now $R_1 \cap R_2$ consists of $K_1$ and $K_2$, and $S$ avoids both. So we can cut $S$ into triangles so small that none meets both $R_1$ and $R_2$. Let $s$ be the sum of those that avoid $R_1$, and $w$ its rim. As before, $w$ avoids $R_1$ and $R_2$, that is, the whole band. Take a polygon for $C$ that has corners at the four ends of $K_1$ and $K_2$. If it is fine enough, its parts for the pieces of $C$ in $R_1$ do not meet $s$, and its parts for the pieces of $C$ in $R_2$ do not meet the rest of $S$. So, as before, $L(w, C)$ counts the passages of these last parts through the whole of $S$.

There are two such parts. As the band is twisted, the edge is one closed line that runs through the band twice in the same sense: along $R_1$ from $K_1$ to $K_2$, along $R_2$ from $K_2$ back to $K_1$, and then the same again on the other side. So both parts lead from $K_2$ to $K_1$, from outside to inside, and each contributes the same, $1$ or $-1$. Together this is $2$ or $-2$. If it is $-2$, turn $w$ round.
:::

For a band without a twist the edge consists of two lines, which run in opposite directions if together they are to be a rim. There the two contributions would cancel.

Now the curve lies on the table, the band stands above, and we suppose that it does not cross itself. Hold a mirror under it: below the table hangs a second band $M'$, and the two have exactly the curve $C$ in common.

:::try end
There is a point $p$ on the table such that the following thread has an odd linking number with $C$: from $p$ up, over everything, down to a point $q$ of the table far away, and under the table back to $p$. Accept this for a moment. Neither $p$ nor $q$ lies on $C$. Let $a$ be a way of segments from $p$ to $q$ that runs *under* the table except at its two ends, and $b$ one that runs *over* it except at its ends. So $a$ avoids $M$ and $b$ avoids $M'$. Show first, with fractions, that $p$ and $q$ are joined by a way that avoids both bands. Then show, with whole numbers, that they are not.
+++ A hint
*First.* The thread $a - b$ has an odd linking number $k$. Change $a$, so that it still avoids $M$, but has the linking number $0$ together with $b$. You have the thread $w$, and you may take a part of it.
+++ Another hint
*Then.* Let $\sigma$ be a way from $p$ to $q$ that avoids both bands. Consider the closed threads $\sigma - a$ and $\sigma - b$.
+++ Ours
*With fractions.* Let $k = L(a - b, C)$. It is odd: another way under the table differs from $a$ by a closed thread that can be joined to a tip under the table, and what one gets does not meet $C$. The same holds for $b$. Put $a' = a - \frac k2\, w$. As $w$ is closed, $a'$ still leads from $p$ to $q$, that is, its rim is $q - p$. It avoids $M$, as $a$ and $w$ do. And $L(a' - b, C) = k - \frac k2 \cdot 2 = 0$. So $a' - b$ fills outside $C$, by the task on the circle. Now $C = M \cap M'$. By the task of the two walls, with $q - p$ in place of $z$, there is a chain with the rim $q - p$ that avoids $M \cup M'$.

This chain has fractions on its segments. Cut them so that they meet only at their ends. Then they are the edges of a net. If $p$ and $q$ lay in different pieces of this net, take only the segments in the piece of $q$. Their rim would be $q$ alone. This is impossible, for the numbers in the rim of each segment have the sum $0$. So $p$ and $q$ lie in one piece, and there is a way $\sigma$ along the segments from $p$ to $q$. It avoids both bands.

*With whole numbers.* The closed thread $\sigma - a$ avoids $M$. So its linking number with $C$ is even. The closed thread $\sigma - b$ avoids $M'$, which is a twisted band with the same edge. So its linking number is even too. Then so is that of the difference, $a - b$. But it is odd.

So the band crosses itself.
:::

It remains to find $p$. By the trick with the small cube there is a closed thread $z$, with whole numbers, that has the linking number $1$ or $-1$ with $C$. Move those of its corners that lie on the table a little away from it. Between the old thread and the new one lies a narrow strip, as above, that does not meet $C$, so the linking number stays the same. Now divide $z$ into closed ways. One of them has an odd linking number with $C$, or the one of $z$ would be even. Let this one be $z$ from now on. It passes through the table finitely often, at the points $p_1, \dots, p_r$, one after the other and none of them on $C$, and between two passages it runs only above or only below the table. (It does pass through it. Otherwise join it to a tip on its own side, and its linking number is $0$.) Let $q$ be a point of the table far away. For each $p_i$ choose a way $a_i$ to $q$ under the table and a way $b_i$ over it.

A piece of $z$ that runs above the table from $p_i$ to $p_j$ differs from $b_i - b_j$ by a closed thread. Join this thread to a tip above the table. What one gets meets the table at most in $p_i$, $p_j$ and $q$, so it does not meet $C$, and the linking number of this thread is $0$. The same is true below the table, with $a_i - a_j$. So one may put these ways in the place of all the pieces of $z$. Then $z$ becomes a sum of threads $b_i - a_i$ and $a_i - b_i$, one for each passage. If all their linking numbers were even, the one of $z$ would be even too, and it is odd. So one of the $p_i$ has an odd one. This is $p$.

:::law No twisted band has its edge on a table
Let a closed curve in the plane that does not cross itself be the edge of a Möbius band in space that lies otherwise on one side of the plane. Then the band crosses itself.
:::

If the band did not cross itself, then fractions would show a way from $p$ to $q$ past both bands, for *half* of a thread sets the count right. And whole numbers would show that there is none. A half that is there for some numbers and not for others, seen first on a strip of paper, decides here what has room in space.

Herbert Vaughan found a use for this about 1977. Let a closed curve in the plane be given that does not cross itself. For each two of its points mark a point above their middle, as high as they are apart. If one point is taken twice, the mark is the point itself.

What do the pairs look like, if their two points have no order? Run once round the curve while a clock hand turns once round. So each angle stands for a point of the curve. A pair consists of the angles $\theta - s$ and $\theta + s$, with $s$ between $0°$ and $180°$. But $\theta + 180°$ and $180° - s$ give the same pair. So it is enough to let $\theta$ run from $0°$ to $180°$. This is a strip, and its two ends are glued upside down. *The pairs form a twisted band.* Its edge consists of the points that are taken twice, with $s = 0°$ or $s = 180°$.

The marks bring this band into space, with its edge on the curve and the rest above the plane. If different pairs always had different marks, it would not cross itself. So there are two different pairs with the same mark. This mark is not in the plane, since there each point is the mark of one pair only. So the two pairs have the same middle and the same distance, which is not $0$. They are the ends of the two diagonals of a rectangle. *On each closed curve in the plane that does not cross itself lie the four corners of a rectangle.*

# What holes do not tell
@ When do two things have the same holes and differ all the same?

A hollow ball has $p = 1$, $h = 0$, $c = 1$, and a torus has $1$, $2$, $1$. So nobody can bend one into the other. But the numbers do not always tell. Take a ball and fasten two ears to it, two closed wires, each at one point. Each wire closes one round, so this thing has $1$, $2$, $1$ as well, for even and odd and for fractions. And it is surely no torus.

What has been lost? We add rounds, and in a sum the order does not matter. But somebody who walks does one thing after the other.

## Shuffling cups

Three cups stand in a row. Give each arrow of a net a *shuffle* of the three cups. Whoever walks along an arrow shuffles so, and against the arrow the shuffle is undone. Suppose that round each face, done one after the other, the shuffles bring each cup back to its place. These are results that fit in each field, but they are shuffles and not numbers.

So from here on a **closed thread** is no longer a sum. It is a walk along the edges, step after step, that ends where it begins. We keep the order of the steps, their directions, and every step that is taken twice, even if in the sum nothing is left.

Such a thread may be *pulled*: across a face, or by taking out, or putting in, a piece that runs along an edge and straight back. If the place where it begins stays the same, what it does to the cups does not change. If one lets it begin somewhere else, the shuffle may be another one, but a thread that moves no cup still moves none. So a thread that moves a cup cannot be pulled together to a point. (*On trust:* everything that one can do by pulling a thread without a break comes down to these steps.)

:::try rimloop
Cut a round piece out of a torus. Show that the rim of the hole counts as nothing, and yet cannot be pulled together to a point on what is left.
+++ A hint
The torus is a square with the sides $a$, $b$, $a^{-1}$, $b^{-1}$, one after the other, where $a^{-1}$ is $a$ against the arrow. With the hole cut at a corner there is a fifth side $d$.
+++ Another hint
Let $a$ exchange the first two cups and $b$ the last two. What must $d$ do?
+++ Ours
Cut out the hole at a corner. Then the surface is a polygon with the sides $a$, $b$, $a^{-1}$, $b^{-1}$, $d$, where $d$ is the rim of the hole.

*As a round.* The rim of the only face is $a + b - a - b + d = d$. So $d$ is a rim and counts as nothing.

*As a thread.* Let $a$ exchange the cups in the first and the second place, and $b$ those in the second and the third place. Do $a$, $b$, $a$, $b$ one after the other, for each of them undoes itself. Three cups $1\,2\,3$ become $2\,1\,3$, then $2\,3\,1$, then $3\,2\,1$, then $3\,1\,2$. All three cups have moved. Let $d$ be the shuffle that undoes this. Then all fits in the face. But $d$ moves the cups, so it cannot be pulled together.
:::

:::try ears
Let $a$ and $b$ be closed threads that begin in the same corner, and run round $a$, round $b$, back round $a$ and back round $b$. Show that on the torus this can always be pulled together. On the ball with two ears there are $a$ and $b$ for which it cannot. So the two are different.
+++ A hint
What does the face of the torus say about $a\,b\,a^{-1}b^{-1}$?
+++ Ours
For the two sides of the square, this thread is the rim of the square, and it can be pulled across it. Now take any two closed threads. Pushed onto the net, each is a row of steps $a$ and $b$, forwards and backwards. Across the square one may exchange a step $a$ and a step $b$ that follow one another. So one can do the two threads in either order.

On the ball with ears choose a corner on the ball. Let $a$ go from there over the ball to the first ear, once round it, and back the same way, and let $b$ do so with the second ear. Let the ears do the two shuffles of the last task, and let the ball do nothing. The faces lie only on the ball, so all fits. But $a\,b\,a^{-1}b^{-1}$ moves the cups.
:::

So rounds see less than threads. In return they can be calculated. For rounds there is an elimination that always comes to an end. For threads there is no such method. Take a net with a single corner, a closed edge for each letter of an alphabet, and finitely many rules, which say that certain words count as nothing. The empty word needs no rule. For each rule a face is sewn on along the walk that the word spells. Then a thread is a word, in which a letter may also be undone, and pulling it by our steps is calculating with the rules. For a step across a face exchanges one part of its rim for the rest of it, run through the other way, and by the rule both are worth the same. Conversely, take a word that counts as nothing. If one may put in and take out letters beside their inverses, it can be brought to a row of pieces of one form: go out along some word, run through a rule forwards or backwards, and come back by the same word. For call two words equal if they differ by such a row. Rows can be joined and run backwards, and if one goes out along a word, through a row and back, that is a row again. So with this agreement one can calculate, and all rules count as nothing. And whoever lets the rules count as nothing must let every row do so. Now each rule can be pulled across its face, and then the way out and the way back undo each other. [There are lists of letters and rules](A:grp.undecidable.novikov-boone) for which no program decides for every word whether it counts as nothing.

## How large is a hole?

A second thing gets lost. A pinhole counts as much as the opening of a cave. If all we have is a cloud of points, measured with small mistakes, that is too much exactness. Does this cloud have a hole?

Choose a distance $t$. Join two points if they are at most $t$ apart, and fill each triangle whose three sides are there. If $t$ is small, there are only points. If it is large, every round is filled. In between holes come and go.

:::piece cloud
:::

*Let the distance grow.* Each bar is one hole. It begins with the edge that makes it, and ends with the face that fills it.

There is no need to choose the right $t$. One looks at all of them, and calls *short* what is probably an accident, and *long* what is probably meant. For this one must know which face fills which hole, and here the building up, one piece at a time, comes into its own.

:::try bars
Count with even and odd again, and put in the pieces in the order in which they come, one at a time. When a face fills a hole, its rim was no rim before. Among all rounds that count as the same as this rim just before the face comes in, choose one whose last edge came in as early as possible. Show that this last edge is one that made a hole, and that two different faces never lead to the same edge.
+++ A hint
A round whose last edge is $e$ shows that $e$ closed something. For the second claim add the two rounds.
+++ Ours
The last edge $e$ of the chosen round belongs to a round whose other edges are older. So its two ends were already joined when it came, and it made a hole.

Suppose that a face $f$ and a later face $g$ lead to the same edge $e$, with the chosen rounds $r$ and $s$. Both contain $e$ as their last edge. So $r + s$ is a round whose last edge is older than $e$. Now $r$ counts as the same as the rim of $f$, so $r$ is a rim once $f$ is there. Just before $g$ comes in, $f$ is there already, so $r + s$ counts as the same as $s$. But then $s$ was not chosen with its last edge as early as possible. (And $r + s$ is not empty, or $s$ would be a rim already.)
:::

So each hole has a day on which it begins and a day on which it ends, or it lasts for ever. Whoever draws the bars keeps the beginning and the end of every hole, and need not decide beforehand what is large. Of the things that come at the same distance the edges are put in before the faces. If a hole is made and filled at the same distance, its bar has no length, and one does not see it. That happens with three points that are equally far from each other. (Pieces and skins are not in this picture. They would need bars of their own.)

:::try six
Six points are the corners of a regular hexagon with the side $1$. For which $t$ is there a hole? What happens at $t = \sqrt3$, and what at $t = 2$?
+++ A hint
At $t = \sqrt3$ each point is joined to all but the one opposite. How many triangles are there?
+++ Ours
From $t = 1$ on the six sides are there, and they close a round. No triangle is there, for each has a side of the length $\sqrt3$ or $2$. So there is one hole for $1 \le t < \sqrt3$.

At $t = \sqrt3$ there are $12$ edges, all pairs but the three opposite ones. A triangle takes one point out of each opposite pair, so there are $8$. The account gives $6 - 12 + 8 = 2$. Each edge belongs to two triangles, and the whole is a closed surface: an octahedron. So $p = 1$, $c = 1$ and $h = 0$. The hole of the ring is filled, but six points in a plane enclose, as neighbours, a hollow ball.

At $t = 2$ all $20$ triangles are there. Each round is a sum of triangles, so $h = 0$ again. The account gives $6 - 15 + 20 = 11 = 1 - 0 + c$, so $c = 10$. All this is counted with even and odd. If one also puts in the solid tetrahedra, they fill all of these skins. For choose one of the points, $x$. To a skin add the rims of the tetrahedra that join $x$ to those of its triangles that do not contain $x$. Then only triangles with $x$ are left. But in a triangle $xyz$ no other one of them has the edge $yz$, so it would be in the rim. So nothing is left.
:::

# Your turn
@ Where is the net, and what fills its rounds?

In each problem a net has to be found, or a round, or a filling.

## Four problems

:::try cube
**The drilled cube.** Drill three square tunnels through a wooden cube, each from the middle of one face to the middle of the opposite one. They are equally wide, narrower than the faces, their walls are parallel to the faces of the cube, and they meet in the centre. How many holes has the surface of what is left? And how many has the wood itself, as a solid?
+++ A hint
What is left can be pulled together to a scaffolding of beams. Which corners and edges does it have?
+++ Another hint
For the surface count corners, edges and faces. It is easier to begin with the surface of the cube and to ask what each drilling does to the number $V - E + F$.
+++ Ours
*The wood.* What is left are $8$ blocks at the corners of the cube, and $12$ bars, one along each edge, each between two blocks. This can be drawn together to a scaffolding. Measure from the centre in the three directions of the edges, and let the tunnels reach from $-a$ to $a$. A point is in the wood if at least two of its three coordinates are at least $a$ in size. Now let every coordinate that is greater than $a$ sink steadily to $a$, and every one that is less than $-a$ rise to $-a$. No point leaves the wood on its way, and at the end all lie on the edges of the small cube in the centre, the one with the side $2a$. The points of these edges have not moved. If a shape is [drawn together](A:top.homotopy.deformation) in this way, without a jump, into a part of itself whose points stay where they are, [the numbers $p$, $h$ and $c$ stay the same](A:top.singular.homotopy). So there remains a scaffolding with $8$ corners and $12$ edges. The edges make $12 - 8 + 1 = 5$ independent rounds, and there are no faces. So the wood has $5$ holes. (Six windows, and the sum of all their rounds, turned suitably, is nothing. This is the shirt once more, with six openings.)

*The surface.* Begin with the surface of the cube, which has the number $2$. Each of the six windows takes away one face, so $2 - 6 = -4$ remains. Inside runs the surface of the three tunnels. It is like the surface of a cross with six arms whose ends are open: a ball with six openings, with the number $2 - 6 = -4$. The two are sewn together along six closed lines. On a closed line there are as many corners as edges, so nothing changes in the sum. The surface has the number $-8$. It is one piece and has two sides, so $p = c = 1$ and $h = 2 + 8 = 10$. It is a ball with five handles.

The surface has twice as many holes as the wood. The empty space has the other five. The chamber in the centre and the space around the cube are joined by six passages. A net with two corners and six edges between them has $6 - 2 + 1 = 5$ independent rounds. Here the space around the cube stands as one corner, though it cannot be drawn together to a point. It can be drawn together to a hollow ball around the cube, and this has a skin but no hole of its own.
:::

:::try blankets
**Two blankets.** Two patches of a net lie one over the other. Each is in one piece and has no holes, $p = 1$, $h = 0$, $c = 0$. What they have in common, the faces, edges and corners that lie in both, falls into $k \ge 1$ pieces, each without holes and with no skin but the empty one. How many holes have the two together?
+++ A hint
Count $V - E + F$ for both together. When is there a skin?
+++ Another hint
Suppose that there is a skin. Divide it into the part that lies in the first blanket and the rest. Where does the rim of each part lie?
+++ Ours
Each of the blankets has $V - E + F = 1$, and what they have in common has $k$. So together they have $1 + 1 - k = 2 - k$. As $k \ge 1$, they are one piece, $p = 1$. So $h = 1 + c - (2 - k) = k - 1 + c$.

There is no skin except the empty one, if we count with even and odd. For let $q$ be one. Let $q_1$ be the part in the first blanket and $q_2$ the rest, in the second. As the sum has no rim, both have the same rim, and it lies in both blankets. It is a round in what they have in common, and that has no holes. So it is the rim of a patch $r$ in the common part. Then $q_1 + r$ is a skin of the first blanket, so it is empty, and $q_1 = r$. In the same way $q_2 = r$. So $q = r + r$ is empty, and $c = 0$.

So there are $k - 1$ holes. Two strips that meet at both ends make a ring, and with three places where they meet there are two holes.
:::

:::try money
**Exchange rates.** For each two of $n$ currencies there is a rate, a positive number, and changing back undoes changing. Suppose that nobody can make or lose money by changing three times in a triangle that begins and ends with euros. Show that nobody can do so along any round. How many triangles must be checked, if both directions round a triangle count as one check, and why do fewer not suffice?
+++ A hint
Use the logarithms of the rates. How many independent rounds has the net in which any two of $n$ corners are joined?
+++ Ours
The logarithm of a rate is a result on an edge, and changing back changes the sign. The triangles that contain the euro are one for each pair of the other currencies, $\frac{(n-1)(n-2)}2$.

Fill these triangles with faces. Each edge $xy$ without the euro belongs to exactly one of them, so in every round we can remove it by adding a multiple of the rim of this face. In the end only edges at the euro remain. But at the end of such an edge nothing else flows, so nothing is left. So each round is a sum of rims, and along each the sum is $0$. Then all rates come from heights: each currency has a price.

The net has $\frac{n(n-1)}2 - n + 1 = \frac{(n-1)(n-2)}2$ independent rounds. That is just the number of the triangles. With fewer tests, their rims do not produce all rounds. Then there are results that pass all the tests and still have a sum different from $0$ along some round.
:::

:::try numbers
**A shape made of numbers.** The corners are the primes up to $n$. Here $n$ is a whole number from $1$ on. A set of one or more primes is a piece of the shape if its product is at most $n$: two primes make an edge, three a triangle, four a tetrahedron, and so on. Continue the account to all dimensions, with $V - E + F - T + \dots$ on the left. Which sum over the numbers up to $n$ does it give? Draw the shape for $n = 30$ and count its holes.
+++ A hint
Each piece belongs to its product. Which numbers occur?
+++ Another hint
Up to $30$ the edges are $6, 10, 14, 15, 21, 22, 26$. Is there a triangle?
+++ Ours
Each set of one or more primes has a product, and different sets have different ones. The products are the numbers from $2$ to $n$ that no square greater than $1$ divides. A number with $j$ prime factors is counted with $+$ if $j$ is odd and with $-$ if $j$ is even. Usually one takes the opposite signs, writes $\mu(k)$ for them, and $0$ if a square divides $k$. As $\mu(1) = 1$,
$$V - E + F - \dots = 1 - \bigl(\mu(1) + \mu(2) + \dots + \mu(n)\bigr) .$$

For $n = 30$ the corners are $2, 3, 5, 7, 11, 13, 17, 19, 23, 29$, ten of them. There are seven edges, and one triangle, $30 = 2 \cdot 3 \cdot 5$. So the number is $10 - 7 + 1 = 4$. The primes $17, 19, 23, 29$ stand alone. The others hang together: $2$ with $3, 5, 7, 11, 13$, and $3$ with $5$ and $7$. So $p = 5$. There are $7 - 10 + 5 = 2$ independent rounds: $2, 3, 5$ and $2, 3, 7$. The first is filled by the triangle. The second is not, since $42 > 30$. So $h = 1$, and $5 - 1 + 0 = 4$.
:::

## Still open

The shape made of numbers was studied by Anders Björner. Its alternating sum is $1 - \bigl(\mu(1) + \dots + \mu(n)\bigr)$, and how fast the sum in the brackets can grow is one of the deep questions about primes. If for every $\varepsilon > 0$ its absolute value is at most $n^{1/2 + \varepsilon}$ times a number that depends only on $\varepsilon$, then the Riemann hypothesis is true, and conversely. (*On trust.*) For more than a century and a half nobody knew whether this hypothesis is true. In November and December 2026 two proofs were announced, both found with the help of computer systems. According to the announcements a computer has checked every step of each, down to a formal statement of the hypothesis. Mathematicians are now working to understand them. So one of the famous problems of mathematics asks how well the holes in even and in odd dimensions balance in a shape that a child can begin to draw.

:::answer 3
**What is a hole?** Answer for the last time. How is it found, with which numbers does one count it, and what does the count leave out?
:::

:::ours
**Our answer.** A hole is a round that is not a rim. One cannot point at it, but one can go round it, and two rounds go about the same if they differ only by the rim of something. How many holes there are is the number of rounds that are independent of each other in this sense. So a hole is no thing, and no place either. It is what is left when from all that closes one takes away all that is filled.

For this reason it can be counted without being seen. Put in one piece after another. Each piece, a corner, an edge or a face, changes exactly one entry of the account, by one. It is enough to have a list that names every corner, also one at which no edge ends, and that says for each edge where it begins and ends, and for each face how often its rim runs through each edge, forwards and backwards. A map is not needed.

One can go round a hole, and one can also find it by measuring. Where everything fits in each small place and does not fit as a whole, there is one. With fractions both ways give the same number.

It depends on what one counts with. There are holes that vanish if one goes round twice, and whoever admits fractions does not see them. That is no defect. Half a thread can cancel an odd linking number, and whole threads cannot. That is why the twisted band has no room above a table. And what the count forgets, the order of the steps and the size of the hole, can be kept if one does not add, or if one watches the holes come and go.
:::

:::found
- Why a straw has one hole and a shirt three
- An account in which each edge joins or makes a hole, and each face fills one or closes a skin
- How sensors without a map can prove that a forest is watched
- Why results split in just one way into differences of heights and a round
- A hole that vanishes when one goes round it twice
- Why no twisted band stands over a table with its edge on it, with a proof that also holds for wild bands
- Two things with the same holes that are different, and holes with a beginning and an end
:::
