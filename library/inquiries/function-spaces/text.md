title: Nearly the same way
question: When are two movements close?
design: function-spaces
needs: continuous functions, limits of sequences, that a bounded sequence of numbers has a convergent part; integrals for one chapter
colour: #34528c
form: chapters

# Three judges
@ What makes a copy a good one?

Somebody draws a line from the left edge of the paper to the right edge. You are to copy it. Then three judges look at both lines, and each of them has a rule of their own.

- The first one looks for the place where your line is farthest from the original, and measures the gap there.
- The second one measures the whole area between the two lines.
- The third one compares only the two lengths.

Small numbers are good.

:::piece judges
:::

*Your copy differs from the original only by its teeth.* Choose how many there are, how high they are, and how much of the paper they take up. Can you please one judge and make another one furious?

:::try judges
For each of the three judges ask: if this judge is nearly content, are the two others nearly content as well?
+++ A hint
Make the teeth higher and narrower, or lower and more numerous.
+++ Another hint
Let the paper be $1$ wide. What can the area be at most if the greatest gap is $\frac1{100}$?
+++ Ours
*The first judge pleases the second one.* If the gap is at most $\varepsilon$ everywhere and the paper is $1$ wide, the area is at most $\varepsilon$. *But not the third one.* A thousand teeth of the height $\frac1{100}$, side by side on a flat line, make it about $20$ long and not $1$, for each tooth goes up and down.

*The second judge pleases nobody.* A single tooth of the height $1$ on a foot $\frac1n$ wide encloses the area $\frac1{2n}$. It is as small as one likes, but the greatest gap is $1$, and on a flat stretch the line is longer by nearly $2$.

*The third one pleases nobody either.* A line that runs far above the original, with the same shape, has the same length.
:::

So "nearly the same" is not one thing. One has to say what the copy is for.

We shall not only copy lines, but *movements*. Something moves, a hand, a boat, a planet, and at each time $t$ from $0$ to $1$ it is at some place $w(t)$, which changes without jumps. The line from left to right is such a movement too: the time goes from left to right, and the height is the place. The first judge compares two movements $v$ and $w$ by their *greatest gap*
$$D(v, w) = \text{the greatest distance of } v(t) \text{ and } w(t) \text{ for } 0 \le t \le 1 .$$
Both places are taken *at the same time*.

:::try triangle
Three people move. The first and the second are never farther apart than $D(u, v)$, the second and the third never farther than $D(v, w)$. What does this say about the first and the third? Is it possible that $D(u, w) = 0$ although the movements are different?
+++ Ours
At each time the direct way is not longer than the way through the second one. So the distance of $u(t)$ and $w(t)$ is at most $D(u, v) + D(v, w)$, whatever $t$ is. Hence $D(u, w) \le D(u, v) + D(v, w)$. And if $D(u, w) = 0$, then $u(t) = w(t)$ at each time, and this is the same movement. So $D$ deserves the name *distance*, now between movements and not between places.
:::

A whole movement has become one point, and it has near and distant neighbours. What is this good for? One can ask which questions have nearly the same answer for near movements.

:::try questions
Two walkers on a straight road are never more than $\varepsilon$ apart, for a very small $\varepsilon$. For which of these questions must their answers nearly agree?

(a) Where are you at the time $\frac12$? (b) How far did you get, at the farthest? (c) What was your mean position? (d) When were you at your farthest place? (e) How long was your way?
+++ A hint
For (d) think of somebody who nearly reaches the farthest place twice.
+++ Ours
(a), (b) and (c) differ by at most $\varepsilon$. For (b): where the first one is farthest, the second one is at most $\varepsilon$ less far. So the second one's greatest value is at least the first one's minus $\varepsilon$, and the same holds the other way round.

(d) need not agree. Let both go to the place $1$ early and once more late. The first one gets a little farther the first time, by $\varepsilon$, and the second one the second time.

(e) need not agree either. The second one may tremble all the time.
:::

## A staircase

:::try stairs
Climb from the lower left corner of a square with the side $1$ to the upper right one by a staircase with $n$ equal steps. How long is the staircase? Where does it go when $n$ grows?
+++ Ours
All steps together go $1$ to the right and $1$ up. So the length is $2$ for every $n$. No point of the staircase is farther from the diagonal than $\frac1n$. So the staircases come to the diagonal as close as one likes, for the first judge. But the diagonal has the length $\sqrt2$, about $1.41$. *The length has made a jump in the limit, downwards.*
:::

Could it also jump upwards? Can a line of the length $2$ be the limit of lines of the length $\sqrt2$? The staircase will come back.

:::answer 0
A first answer, however rough. **When are two movements close?** Which of the judges would you trust, and with what?
:::

# On a leash
@ Must they be in step?

You sign your name twice. The two lines on the paper are nearly the same. But the second time you hesitated before the last letter. So at the time $0.8$ the two pens were at quite different places, and the greatest gap is large. The first judge says that the two signatures have little in common.

This judge should be given a dog.

A person walks along the first line and a dog along the second one, each from the beginning to the end. A leash joins them. Both may go as fast or as slowly as they like, they may stand still, but they never go back. *How long must the leash be at least?* This length tells how different the lines are if the time does not matter. It is named after [Maurice Fréchet](https://en.wikipedia.org/wiki/Fr%C3%A9chet_distance), and it is indeed used to [compare signatures](https://arxiv.org/abs/1404.1448).

:::piece leash
:::

*Pull the point through the square.* To the right the person goes on, upwards the dog does. In the dark regions the leash would be too short. A way from the lower left corner to the upper right one, never to the left and never down, is a pair of walks that this leash allows.

:::try pace
Two walkers go the same way on a straight road from $0$ to $3$. The person walks straight on. The dog runs from $0$ to $2$, back to $1$, and then to $3$. Each place that one of them visits is visited by the other one too. How long must the leash be at least?
+++ A hint
Where is the person when the dog is at $2$, and where when it is at $1$ on the way back?
+++ Ours
*At least $\frac12$.* When the dog turns at $2$, the person is at some place $x \ge 2 - L$, where $L$ is the length of the leash. Later the dog turns at $1$. There the person is at some place $x' \le 1 + L$. As the person never goes back, $x' \ge x$. So $1 + L \ge 2 - L$, that is $L \ge \frac12$.

*And $\frac12$ is enough.* Both go to $1.5$ together. There the person waits while the dog runs to $2$, back to $1$ and again to $1.5$. Then they go on together.

So it is not enough to compare which places are visited. The order counts, and only the speed does not.
:::

How does one find the shortest leash? There are infinitely many ways to walk. Let us make it simpler. The person and the dog hop from stone to stone. The person has the stones $p_1, \dots, p_m$ and the dog the stones $q_1, \dots, q_n$. In each step one of them or both hop to their next stone.

:::try table
With three stones each there are $13$ ways to do this, and with twenty stones each there are $45\,849\,429\,914\,943$. Find the shortest leash for twenty stones each without trying all of them. How many small calculations do you need?
+++ A hint
Let $c(i, j)$ be the length of the leash that is needed to come from the start to $p_i$ and $q_j$. Where were the two one step before?
+++ Ours
Let $d(i, j)$ be the distance of $p_i$ and $q_j$, and $c(1, 1) = d(1, 1)$. Before they came to $(i, j)$, they were at $(i - 1, j)$, at $(i, j - 1)$ or at $(i - 1, j - 1)$. They choose the best of these three, and at the end the leash must reach from $p_i$ to $q_j$. So
$$c(i, j) = \max\bigl(d(i, j),\ \min(c(i-1, j),\ c(i, j-1),\ c(i-1, j-1))\bigr) ,$$
where one leaves out what does not exist. Fill a table with $20 \cdot 20 = 400$ places row by row. In the last place stands the answer. *The walks are many, but they pass through few pairs of places.*
:::

For lines instead of stones Helmut Alt and Michael Godau used the dark regions in the square in the 1990s. Their method needs a little more than $mn$ steps for lines with $m$ and $n$ corners. Is there a much quicker one? In 2014 Karl Bringmann [showed](https://arxiv.org/abs/1404.1448) that if there were one that needs only about $n^{1.99}$ steps for two lines with $n$ corners, one could also solve certain puzzles with yes and no much faster than anybody believes to be possible. *Walking the dog takes time*, he says in the title.

So we have two ways of being close. If only the drawing matters, take the leash. If the movement matters, so that two dancers are to be together *at each moment*, take the greatest gap. From here on we stay with the greatest gap. But the leash is not forgotten: at the end you will find out why there is always a shortest one.

:::answer 1
**When are two movements close?** What did the staircase and the dog change in your answer?
:::

# Yes or no
@ How many movements are there?

Somebody walks up and down a straight road, for one hour, never faster than $1$ kilometre per hour. She starts at the milestone $0$. You see her all the time, and I am to know at each moment where she is, with an error of at most $\frac1n$ of a kilometre. You may tell me only *yes* or *no*, as few times as possible, and we have agreed beforehand what the answers mean.

There are infinitely many ways to walk. How many answers do you need?

:::piece report
:::

*The thin line is her walk, and the coloured line is what you report.* Up to the time $\frac18$ the report stays at $0$. Then in each eighth of an hour it goes up or down as fast as is allowed. Keep the error below $\frac18$ until the end. If you choose wrongly, you may notice it only later.

:::try enough
Show that $n - 1$ answers are always enough. Which question do you answer each time?
+++ A hint
Let the reported walk be at $c$ at some moment, and let her be at most $\frac1n$ away from $c$. Where can she be after a further time of $\frac1n$?
+++ Another hint
Do not ask whether she is above $c$ *now*. Ask whether she is above $c$ at the end of the step.
+++ Ours
Divide the hour into $n$ equal parts. During the first one I say $0$. She cannot get farther than $\frac1n$, so the error is small enough.

Suppose that at the beginning of a later part the report is at $c$, and she is at most $\frac1n$ away. The question is: *will she be at $c$ or above it at the end of this part?* If yes, the report goes up to $c + \frac1n$ at full speed, and if no, down to $c - \frac1n$.

Let the answer be yes. After the time $s$ of this part the report is at $c + s$. She was at $c + \frac1n$ at the highest and is not faster than $1$, so she is at $c + \frac1n + s$ at the highest. This is $\frac1n$ above the report. And at the end she will be at $c$ at least, and there remains the time $\frac1n - s$. So now she is at least at $c - \left(\frac1n - s\right)$, and this is $\frac1n$ below the report. So the error is at most $\frac1n$ during the whole part. For the answer no it is the same upside down.

There is one question for each part except the first, so $n - 1$ in all.
:::

With $n - 1$ answers one can say $2^{n-1}$ different things. Could one manage with less, if one is cleverer?

:::try necessary
Show that it is impossible with fewer than $2^{n-1}$ different reports, for $n \ge 2$.
+++ A hint
Find $2^{n-1}$ walks of which no two can share a report.
+++ Another hint
If two walks share a report, they are never more than $\frac2n$ apart. Divide the hour into $n - 1$ parts now.
+++ Ours
Divide the hour into $n - 1$ equal parts, and look at the walks that go at full speed all the time and in each part either up or down. There are $2^{n-1}$ of them. Take two different ones, and the first part in which they differ. At its beginning they are together. At its end they are $\frac2{n-1}$ apart, and this is more than $\frac2n$.

If the same report served for both with an error of at most $\frac1n$, they would never be more than $\frac2n$ apart. So each of these walks needs a report of its own.
:::

:::law As many answers as steps
Look at all walks on a straight road during the time $1$ that start at $0$ and are never faster than $1$. To know each of them with an error of at most $\frac1n$ at each time, one needs exactly $2^{n-1}$ different reports, for each whole number $n \ge 1$.
:::

So there are finitely many movements, *up to a small error*. This is like the points of a stretch or a cube, and yet it is quite different. For a cube with the edge $1$ about $n^3$ points are enough, so that each point of the cube is near one of them, and for a cube of the dimension $k$ about $n^k$, up to a factor that does not depend on $n$. The number $2^{n-1}$ is finally larger than each of these. *A movement is not described by three numbers, nor by three hundred.* Halve the error, and you need about twice as many answers. For a point in a cube you would need only a few more. Andrey Kolmogorov and Vladimir Tikhomirov [introduced this way of measuring sets of functions](https://arxiv.org/abs/1805.09883) in the 1950s.

## They must crowd together

Infinitely many walkers, and finitely many reports.

:::try crowd
Let $f_1, f_2, f_3, \dots$ be an endless list of such walks. Show that a part of the list tends to a walk $g$ of the same kind, so that the greatest gap tends to $0$.
+++ A hint
There is a report with the error $\frac12$ that serves for infinitely many of them. Go on with these.
+++ Another hint
You get lists one inside the other. Take one member of each.
+++ Another hint
Now the walks you have chosen are close to each other. At a fixed time their places form a sequence of numbers. Why does it have a limit?
+++ Ours
For the error $\frac12$ there are finitely many reports. So one of them serves for infinitely many of the walks. Cross out all the others. Among those that are left, infinitely many share a report with the error $\frac13$. Again cross out the others, and go on in this way.

Now let $g_1$ be the first walk of the first of these lists, $g_2$ a later one in the second list, $g_3$ a still later one in the third, and so on. If $i$ and $j$ are at least $k$, both $g_i$ and $g_j$ are in the $k$th list and share a report with the error $\frac1{k+1}$. So $D(g_i, g_j) \le \frac2{k+1}$.

At a fixed time $t$ the numbers $g_1(t), g_2(t), \dots$ come as close to each other as one likes, so they have a limit $g(t)$. If one lets $j$ grow in $|g_i(t) - g_j(t)| \le \frac2{k+1}$, one gets $|g_i(t) - g(t)| \le \frac2{k+1}$ for all $i \ge k$, *and for all times together*. So the greatest gap tends to $0$. And $|g(s) - g(t)| \le |s - t|$, since each $g_i$ satisfies this. So $g$ starts at $0$ too and is never faster than $1$.
:::

The same proof works in the plane and in space, and with any speed. Divide the time into short parts and the room into small cells. If one notes for the beginning of each part in which cell the walker is, one knows the whole walk up to a small error. There are finitely many such notes.

:::law Walkers crowd together
Let $K$ be a closed and bounded part of the plane or of space, and let $L$ be a number. Then each endless list of movements in $K$, during the time from $0$ to $1$ and never faster than $L$, has a part that tends to a movement in $K$, and this one is never faster than $L$ either. The greatest gap tends to $0$.
:::

Two things are used, a bounded room and a bound for the speed that is *common to all*. Without the second one it is false. The flag that is waved up and down $k$ times during the hour, with $k = 1, 2, 4, 8, \dots$, has no part that tends to a movement. What exactly takes the place of the speed in general is a theorem of [Ascoli and Arzelà](A:top.mapping.ascoli).

:::read R:dev.top.mapping.ascoli.notes-in-a-grid | When must some functions of a sequence crowd together?
What one must demand if there is no speed, and why nothing less will do.
:::

# Against the wind
@ What gets lost in the limit?

A sailing boat cannot sail straight against the wind. Let us say that ours can sail at an angle of $45^\circ$ to it, on the left or on the right side. The wind comes from the north, and to the north you want to go. So you have to tack, first to the north-east, then to the north-west, and so on.

:::piece tack
:::

*You sail in a channel.* Press when you want to turn. How few turns do you need?

:::try length
The harbour is one mile to the north. You sail there by tacking, in as many turns as you like. How far do you sail? And how far from the straight line do you have to go?
+++ Ours
On each stretch one gets as far to the north as one goes to the side, so the way is $\sqrt2$ times as long as the progress. It is $\sqrt2$ miles, *whatever the turns are*. With many turns one stays as close to the straight line as one likes. The courses come as close to the straight course as one likes, but none of them is it, and none is shorter than $\sqrt2$.
:::

Here is the staircase again, turned by $45^\circ$. A bird sees no difference between a boat that tacks a thousand times and one that goes straight to the north. But the second one is not allowed.

Which courses can one imitate in this way? Let $t$ be the way made good to the north, from $0$ to $1$, and $f(t)$ the distance to the east of the start. A course of our boat has the slope $1$ or $-1$ everywhere, except at finitely many turns.

:::try channel
Let $f$ be any function with $f(0) = 0$ that is nowhere steeper than $1$, so $|f(s) - f(t)| \le |s - t|$. Show that our boat can sail in the channel of all points whose distance from the graph, measured to the east or west, is at most $\frac1n$. Can it also imitate other functions as closely as one likes?
+++ A hint
Sail to the right until you touch the bank. What does the gap between you and $f$ do meanwhile?
+++ Another hint
The boat must not have to turn infinitely often.
+++ Ours
Let $g$ be the course of the boat. While it sails to the right, $g - f$ does not decrease, since $f$ rises by no more than $g$. While it sails to the left, $g - f$ does not increase. So sail to the right until $g - f = \frac1n$, then to the left until $g - f = -\frac1n$, and so on. The boat never leaves the channel.

*There are finitely many turns.* Between two turns $g - f$ changes by $\frac2n$. On a stretch of the length $s$ both $g$ and $f$ change by at most $s$, so $g - f$ changes by at most $2s$. So each stretch between two turns is at least $\frac1n$ long, and there are at most $n + 1$ turns.

*No others.* Each course $g$ satisfies $|g(s) - g(t)| \le |s - t|$. If courses tend to $f$, this remains true for $f$.
:::

So the rule "always at $45^\circ$" is lost in the limit, and the rule "never steeper than $45^\circ$" remains. One should know beforehand which rules remain.

:::try rules
Movements $w_1, w_2, \dots$ in the plane tend to a movement $w$, with the greatest gap tending to $0$. All of them obey one of the following rules. Must $w$ obey it too?

(a) Never leave this closed disc. (b) Never be faster than $1$. (c) Always have exactly the speed $1$. (d) Pass through the point $p$ at some time. (e) Never come to the same place twice. (f) Be at the start again at the end.
+++ A hint
For (d): the times at which the movements pass through $p$ form a sequence between $0$ and $1$.
+++ Ours
(a) Yes. If $w(t)$ were outside of the closed disc, the places $w_k(t)$ near it would be outside too.

(b) Yes. The distance of $w_k(s)$ and $w_k(t)$ is at most $|s - t|$, and this remains true in the limit.

(c) No, as the boat shows. If it sails steadily, the limit is a boat that goes straight, slower by the factor $\sqrt2$.

(d) Yes. Let $w_k(t_k) = p$. A part of the times $t_k$ tends to some time $t$. For these $k$ the distance of $p$ and $w(t)$ is at most the greatest gap plus the distance of $w(t_k)$ and $w(t)$. Both tend to $0$, so $w(t) = p$.

(e) No. Walk around a hairpin whose two legs come closer and closer. In the limit one walks back on the same way.

(f) Yes. From $w_k(0) = w_k(1)$ follows $w(0) = w(1)$.
:::

What remains is what is said with "at most" and "equal" about the places. What says something about *each moment by itself*, such as a direction or a speed, may be lost.

## Length can only drop

The length of a movement is by definition the least upper bound of what one gets if one measures at finitely many times and adds up the straight distances: the distance of $w(t_0)$ and $w(t_1)$, that of $w(t_1)$ and $w(t_2)$, and so on.

:::try drop
Let movements whose lengths are at most $L$ tend to $w$, with the greatest gap tending to $0$. Show that the length of $w$ is at most $L$. So length can drop in the limit, but it cannot jump up.
+++ A hint
Suppose somebody measures $w$ at finitely many times and gets more than $L$.
+++ Ours
Choose finitely many times $t_0 < t_1 < \dots < t_m$. For each $w_k$ the sum of the straight distances between the places at these times is at most $L$. There are only $m$ distances, and each of them tends to that of $w$. So the sum for $w$ is at most $L$ as well. As this holds for each choice of times, the length of $w$ is at most $L$.
:::

This answers the question about the staircase. *Trembling can disappear in the limit, but not arise.* And it is good luck that it is this way round. Somebody who looks for a *shortest* way does not mind if the length drops.

:::answer 2
**When are two movements close?** What can you now say about a whole set of movements, and what do close movements have in common?
:::

# Lost in the forest
@ Is there a best way out?

You have a map of the forest, but there is fog, and you know neither where you are nor in which direction you are looking. You want to get out, and you decide beforehand on a walk: so many steps straight on, then this turn, then that curve. *Which is the shortest walk that leads out of the forest for certain, wherever you start and whichever way you are looking?*

Richard Bellman [asked this in 1955](https://en.wikipedia.org/wiki/Bellman%27s_lost-in-a-forest_problem). For the answer we count the edge as outside: whoever reaches the edge is saved.

:::try disc
The forest is a round disc with the radius $1$. Show that the best walk is $2$ long, and straight.
+++ A hint
Let somebody bring you a shorter walk. How can you place it in the forest so that it does not get out?
+++ Ours
Straight on for the length $2$ is enough, for in the open disc no straight stretch is as long as $2$.

Let a walk have the length $\ell < 2$. Lay it on the map so that its *middle*, the point after the length $\frac\ell2$, is the centre of the disc. Each point of the walk is at most $\frac\ell2 < 1$ away from its middle, for the walk itself leads from the one to the other. So all of it lies inside the forest, and whoever starts at its beginning in this direction does not get out.
:::

A shorter walk need not be a worse idea in other forests. Suppose that you are on a strip of land $1$ mile wide and endlessly long, with a road along each of its two edges. Straight on may go wrong, for you could be walking along the strip. What now?

:::piece forest
:::

*Bend the walk.* The piece looks for the direction in which the walk is narrowest. If it is less than $1$ mile wide in some direction, it fits into the strip, and you may never see a road.

:::try strip
A walk leads out of every strip of width $1$ exactly if it is at least $1$ wide in *each* direction. Why? Then show that two sides of an equilateral triangle with the height $1$ are enough, a walk of the length $\frac4{\sqrt3}$, about $2.309$.
+++ A hint
The width in a direction is the length of the shadow that the walk throws on a line in this direction.
+++ Another hint
The two sides contain all three corners. So look at the shadows of the three sides. One of the sides is nearly parallel to the line.
+++ Ours
If the walk stays inside the open strip, its shadow on a line across the strip is a closed stretch inside an open one of the length $1$, so it is shorter than $1$. Conversely, if the shadow in some direction is shorter than $1$, one can place the walk in the strip with this direction across.

Let the triangle have the height $1$, so its sides have the length $\frac2{\sqrt3}$. The directions of the three sides differ by $60^\circ$ each. So for every line there is a side whose angle with it is at most $30^\circ$. Its shadow has at least the length $\frac2{\sqrt3} \cos 30^\circ = 1$. The two ends of this side are corners, and the walk passes through all corners. So its shadow is at least $1$ long too.
:::

It can be done better. Viktor Zalgaller found a walk with the length $2.2782\dots$, and [no shorter one](https://arxiv.org/abs/2607.24483) leads out of every strip of the width $1$. With five points in the piece one gets to about $2.282$.

But stop. Why should there be a best walk at all? Perhaps each walk can still be improved a little. The boat that wants to stay close to the straight line has no best course: each one can be beaten.

:::try best
Let the forest be a non-empty, open and bounded part of the plane, so without its edge. Show that among all walks that lead out for certain there is a shortest one.
+++ A hint
First find a walk that leads out for certain. Then let $\ell$ be the greatest lower bound of all lengths, and take walks whose lengths tend to $\ell$. Who makes them crowd together?
+++ Another hint
Walk each of them evenly, in the time $1$.
+++ Another hint
Three things remain. There is a limit walk $w$. How long is it? And why does it lead out, from each start $p$ and in each direction?
+++ Ours
*There are such walks.* A straight one that is longer than the greatest distance in the forest.

*They crowd together.* Let $w_1, w_2, \dots$ be walks that lead out for certain, with lengths $\ell_k$ that tend to the greatest lower bound $\ell$. Draw them all from the same point $0$, and walk each of them evenly in the time $1$. Then the speeds are the numbers $\ell_k$, and they stay below some number $L$. All the walks remain in the disc with the radius $L$ around $0$. So a part of them tends to a walk $w$. We forget the others.

*It is short enough.* For each $\varepsilon > 0$ the lengths are at most $\ell + \varepsilon$ from some $k$ on. So the length of $w$ is at most $\ell + \varepsilon$, since length can only drop. Hence it is at most $\ell$.

*It leads out.* Put the walk into the forest: choose a start $p$ in it, and turn the walk by any angle about its start. Each $w_k$, placed like this, is at some time $t_k$ at a place outside of the forest. A part of these times tends to some $t$. The places of $w_k$ at the times $t_k$ then tend to the place of $w$ at the time $t$. The forest is open, so what lies outside is closed, and the limit of places outside lies outside. So $w$ gets out as well, and at the time $t$ at the latest.

So $w$ is a walk that leads out for certain, and none is shorter than $\ell$. Its length is $\ell$.
:::

:::law The best way out
For each non-empty, open and bounded forest there is a shortest walk that leads out from every start and in every direction. The same is true for the endless strip.
:::

For the strip only the first step has to be changed, and there we had the two sides of the triangle.

Three steps have led to the goal, and they will be back. *Take attempts that get better and better. They crowd together. The limit still does what the attempts did.* The third step is the delicate one, and it was good that the length can only drop.

The proof does not say what the best walk looks like. For a forest in the shape of an equilateral triangle with the side $1$ it is a zigzag of three straight stretches with the length $\sqrt{\frac{27}{28}}$, about $0.982$. So it is shorter than a side! Abram Besicovitch found it in 1965, and only in 2006 did [Coulton and Movshovich](https://link.springer.com/doi/10.1007/s10711-006-9107-7) prove that there is no shorter one. For most shapes nobody knows the best walk.

# A moment late
@ What if one always reacts too late?

On a large ice rink there is a sign at each place, and it says with what velocity one has to skate there, how fast and in which direction. Neighbouring signs say nearly the same. A skater wants to obey at each moment. Can she?

It sounds as if she only had to do it. But at each moment her velocity depends on where she is, and where she is depends on her velocities up to now. Which movement is it? If the signs follow a complicated rule, nobody can write it down.

So let us take a skater who is a little slow. She reads each sign and does what it says, but only a moment $\delta$ later.

:::piece late
:::

*The faint line is a movement that obeys at once.* Make the delay shorter. On the first rink the signs send one round in a circle.

:::try late
At the time $t$ the slow skater has the velocity that the sign demands *at the place where she was at the time* $t - \delta$. Before the start, and at the start, she stands at $x_0$. Why is there no question whether such a movement exists?
+++ A hint
What does she do during the first moment, up to the time $\delta$?
+++ Ours
During the first $\delta$ she follows the sign at $x_0$, so she moves with a constant velocity. With this we know where she is up to the time $\delta$. So we know the velocities that she has between $\delta$ and $2\delta$, and adding them up, by an integral, we know where she is up to $2\delta$. In this way one goes on, step by step. *She only ever needs what is already past.*
:::

Now let the delay become shorter and shorter, $\delta = \frac1k$ for $k = 1, 2, 3, \dots$ Let $F(x)$ be the velocity on the sign at the place $x$. It depends continuously on $x$, and on the whole rink no sign demands more than the speed $M$. The movement with the delay $\frac1k$ we call $x_k$. So
$$x_k(t) = x_0 + \int_0^t F\left(x_k\left(s - \tfrac1k\right)\right) ds , \qquad 0 \le t \le 1 ,$$
where $x_k(s) = x_0$ for negative $s$. The rink is the whole plane, so nobody runs into a wall.

:::try settle
Show that a part of these movements tends to a movement $x$, with the greatest gap tending to $0$.
+++ A hint
How fast are they? How far do they get?
+++ Ours
All of them have at most the speed $M$, and during the time $1$ they get at most $M$ away from $x_0$. So they are movements in a closed disc with a common bound for the speed. *Walkers crowd together.*
:::

:::try obeys
Show that the limit $x$ obeys all signs at once.
+++ A hint
How far apart are $x_k\left(s - \frac1k\right)$ and $x(s)$?
+++ Another hint
In the closed disc with the radius $M$ around $x_0$ the signs are *uniformly* continuous: for each $\varepsilon$ there is one distance $\eta$ such that at any two places closer than $\eta$ the signs differ by less than $\varepsilon$.
+++ Ours
Let $D_k$ be the greatest gap between $x_k$ and $x$, for the $k$ that are left. In the time $\frac1k$ the skater gets at most $\frac Mk$ far. So the distance of $x_k\left(s - \frac1k\right)$ and $x(s)$ is at most $\frac Mk + D_k$, for all $s$ from $0$ to $1$ together, and this tends to $0$. (For $s < \frac1k$ too, since there $x_k\left(s - \frac1k\right) = x_0 = x_k(0)$.)

As the signs are uniformly continuous in the disc, $F\left(x_k\left(s - \frac1k\right)\right)$ tends to $F(x(s))$, for all $s$ equally fast. So the integrals tend to each other, and
$$x(t) = x_0 + \int_0^t F(x(s)) \, ds .$$
Now $F(x(s))$ depends continuously on $s$. So $x$ has at each time $t$ the velocity $F(x(t))$. It obeys.
:::

:::law Somebody can always obey
Let $F$ assign a velocity to each point of the plane, continuously and with a common bound for all speeds. Then from each start $x_0$ there is a movement during the time from $0$ to $1$ that has the velocity $F(x)$ whenever it is at $x$.
:::

This is [a theorem of Giuseppe Peano](A:ana.contract.peano). It also holds in space, and if the signs change with time. The slow skater is an idea of Leonida Tonelli, and one still speaks of [Tonelli sequences](https://arxiv.org/abs/1202.1152).

The steps are the same as in the forest: attempts, crowding, and a limit that keeps the demand. In the forest the demand was to get out for certain, and here it is a law of motion. And in both cases the proof gives no recipe. *Which* part of the attempts tends to something, it does not say, and there may be several limits.

:::try choice
On a straight track the sign at the place $x$ says: velocity $2\sqrt{|x|}$. The start is $x = 0$. Find two movements that obey. What does the slow skater do, however short her delay is? (For large $|x|$ the signs may be bounded, that does not matter here.)
+++ A hint
Try a movement of the form $x = ct^2$.
+++ Ours
The first one: stand still. At $0$ the sign says $0$. The second one: $x = t^2$. Its velocity is $2t$, and the sign at $t^2$ says $2\sqrt{t^2} = 2t$.

The slow skater reads $0$ at the start. So during the first moment she stands still, after it she reads $0$ again, and she will never leave. Her attempts settle, but they show only one of the movements that obey. *That there is a limit is one thing, and that it is the only one is another.*
:::

:::read R:dev.top.mapping.attempts.two-buckets | What are attempts worth that do not settle?
An empty bucket fills according to this law, and nobody knows when it begins. What all attempts together still tell.
:::

# Two clocks
@ And if it never ends?

All our movements have lasted from $0$ to $1$. Let us give up the end.

Two church clocks have twelve hours on their dials. One of them is right, the other one is slow by one second a day. Today both are set right. Would you call their movements close?

:::try clocks
When will their hour hands point in opposite directions for the first time? What is the greatest gap between the tips of the hour hands, for all time? What if the second clock is slow by only a millionth of a second a day?
+++ A hint
How slow must a clock be for its hour hand to be half a round behind?
+++ Ours
Half a round is six hours, that is $21\,600$ seconds. So it happens after $21\,600$ days, about $59$ years. At this moment the tips are two lengths of the hand apart, and they cannot be farther apart.

With a millionth of a second it takes a million times as long, but it happens as well. *For all time, the greatest gap is always the same*, two lengths of the hand, however little the clocks differ, unless they run at exactly the same rate.
:::

:::piece clocks
:::

*Choose how long you will look, and how much gap you allow.* Then set the second clock.

So the first judge is too strict here. He says that the slow clock is as far from the right one as a clock that stands still at the wrong hour. But if one makes the slow clock better and better, its movement should come nearer to the right one. What can one demand instead? That the gap is small *during a long time*, and the better the clocks agree, the longer it is.

Is this only a way out, or is it right? Let us ask what the word "close" has to do for us. We turn a screw on the clock, and its movement changes. We want to say that it changes *without a jump*. Let $z$ be the position of the screw, and let $w_z(t)$ be the place of the hand at the time $t$. What we can observe is a place, at a time, for a position of the screw. So what we mean is surely this: *the movement $w_z$ depends on $z$ without jumps if the place $w_z(t)$ depends continuously on $z$ and $t$ together*.

In place of the screw there may be anything that can be changed, several screws or a whole landscape of possibilities. Let us call a meaning of "close" *right* if, for each such space of possibilities, exactly these families change without jumps. (A meaning of "close" is here what mathematicians call a topology: it says which sets of movements are open.)

:::try one
Show that two people who have found a right meaning have found the same.
+++ A hint
What is the richest space of possibilities? Each movement should be a possible one.
+++ Another hint
Take as positions of the screw *the movements themselves*, with the nearness of the first person. The position $w$ gives the movement $w$.
+++ Ours
Let the positions be all movements, with the first person's nearness. To the position $w$ belongs the movement $w$ itself. For the first person this family changes without jumps, for nothing is done at all. As the first meaning is right, the place $w(t)$ depends continuously on $w$ and $t$ together, if nearness of movements is meant in the first way.

But then, as the second meaning is right as well, the same family also changes without jumps for the second person. So whatever is near in the first way is near in the second way. More exactly, each set of movements that is open for the second person is open for the first one. Now exchange the two people.
:::

So the question "when are two movements close?" has at most one right answer, as soon as one has said what it is to be good for. And there is one.

:::law During each bounded time
For movements without an end, in the plane or in space, there is exactly one right meaning of "close". In this meaning movements $w_k$ tend to $w$ if and only if for each $T$ the greatest gap between $w_k$ and $w$ during the time from $0$ to $T$ tends to $0$.
:::

[The proof](A:top.mapping.wishes) uses what we have used all the time, that [stretches of time from $0$ to $T$ are compact](A:top.mapping.uniform-on-compacts). If the time ends at $1$, one gets the first judge back.

:::read R:dev.top.mapping.wishes.turning-line | Is there one right way to say that maps are close?
Finitely many wishes of the form "during this time stay in this region", and why they make the right meaning.
:::

## Where it stops

*Where time has holes.* Suppose that we look only at times that are fractions. Then no meaning of "close" is right any more, not even for movements on a straight road. Between the fractions there are moments at which a movement can hide what it does.

:::read R:dev.top.mapping.locally-compact.tents-over-holes | Can one always say when functions are close?
Tents over a number that is missing, and a contradiction in a few lines.
:::

*Where there is too much room.* In a space with infinitely many directions that are at right angles to each other, let the $k$th walker stand still at the distance $1$ from the centre in the $k$th direction. They are all as slow as can be, and nobody goes far. But any two of them are $\sqrt2$ apart, and no part of them tends to anything. And there are spaces with infinitely many directions in which the signs can be such that [nobody can obey, not even for a moment](A:top.mapping.false-everywhere).

*Where it becomes too expensive.* Finitely many reports are enough for walks. But how many?

:::try bumps
Instead of the time take $d$ numbers from $0$ to $1$, for example the two coordinates on a map. Look at all functions of them that have values between $-1$ and $1$ and are nowhere steeper than $1$: if no coordinate changes by more than $s$, the value does not change by more than $s$. We want to know each of them with an error of at most $\frac1{20}$. Show that for $d = 2$ one needs at least $2^{81}$ reports, and for $d = 10$ more than three thousand million answers yes or no.
+++ A hint
Divide the square into $81$ equal small squares, and put a small hill or a small hollow on each.
+++ Another hint
How high may a hill be whose foot is a small square with the side $\frac19$? How far apart are its top and the bottom of a hollow there?
+++ Ours
Divide the region into $9^d$ equal cells with the side $\frac19$. On each cell put a hill or a hollow: the value at a point is the distance to the nearest wall of its cell, with the sign $+$ or $-$. This is nowhere steeper than $1$. In one cell with one sign this is clear. And if two points have different signs or cells, the straight way between them crosses a wall, where the value is $0$, and each part of the way is at least as long as the value at its end.

So there are $2^{9^d}$ functions. Two different ones differ at the middle of some cell, by $\frac1{18} + \frac1{18} = \frac19$. This is more than $\frac2{20}$. So no two of them can share a report. For $d = 2$ one needs at least $2^{81}$ reports. For $d = 10$ one needs at least $9^{10} = 3\,486\,784\,401$ answers yes or no.
:::

So whoever wants to learn an unknown quantity that depends on ten numbers, and knows about it only that it is not steep, has a hopeless task, although there are finitely many possibilities up to the error. *Crowding is a promise without a date.*

# Your turn
@ What would you take as an attempt?

:::try shortestleash
**The shortest leash.** For two movements $v$ and $w$ in the plane let $L$ be the greatest lower bound of the lengths of all leashes with which the person and the dog can walk. Show that they can also walk with the leash $L$ itself.
+++ A hint
A pair of walks consists of two timetables. At the time $u$ the person is at $v(\sigma(u))$ and the dog at $w(\tau(u))$. Here $\sigma$ and $\tau$ go from $0$ to $1$ and never back. Why do such timetables not crowd together?
+++ Another hint
They may be as fast as they like. Choose a new clock: let it show the mean of $\sigma$ and $\tau$.
+++ Ours
Take pairs $(\sigma_k, \tau_k)$ with leashes $L_k$ that tend to $L$. Instead of the time use the number $u = \frac12(\sigma_k + \tau_k)$ as the clock. It goes from $0$ to $1$ and never back. If it stands still, both stand still, for neither goes back. So the places of both are determined by $u$. When $u$ grows by $h$, the sum $\sigma_k + \tau_k$ grows by $2h$, and so each of the two grows by at most $2h$. *Now both timetables have at most the speed $2$.*

So a part of the pairs $(\sigma_k, \tau_k)$, as movements in a square, tends to a pair $(\sigma, \tau)$. The rules "from $0$ to $1$" and "never back" remain in the limit, for they are said with "equal" and "at least". At each time $u$ the distance of $v(\sigma_k(u))$ and $w(\tau_k(u))$ is at most $L_k$. As $v$ and $w$ are continuous, the distance of $v(\sigma(u))$ and $w(\tau(u))$ is at most $L$.
:::

:::try imitate
**The best imitation.** A nervous hand draws a continuous function $h$ on the stretch from $0$ to $1$. You are to follow it by a function $g$ that is nowhere steeper than $1$. Show that the smallest possible greatest gap is
$$e = \tfrac12 \cdot \text{the greatest value of } |h(x) - h(y)| - |x - y| \text{ for all } x \text{ and } y .$$
Is there only one best imitation?
+++ A hint
That it cannot be less: go from $h(x)$ to $g(x)$, to $g(y)$, to $h(y)$.
+++ Another hint
For the other half look at the function $k(x)$, the least value of $h(y) + |x - y|$ for all $y$. Where does it lie compared with $h$?
+++ Ours
*Not less.* If $g$ has the greatest gap $c$ from $h$, then $|h(x) - h(y)| \le c + |x - y| + c$. So $2c \ge |h(x) - h(y)| - |x - y|$ for all $x$ and $y$, and $c \ge e$.

*And not more.* Let $k(x)$ be the least value of $h(y) + |x - y|$. For $y = x$ one sees $k(x) \le h(x)$. If one changes $x$ by $s$, each of the numbers $h(y) + |x - y|$ changes by at most $s$, and so does the least one. So $k$ is nowhere steeper than $1$. And $h(x) - k(x)$ is the greatest value of $h(x) - h(y) - |x - y|$, so at most $2e$. So $k$ lies between $h - 2e$ and $h$, and $g = k + e$ lies between $h - e$ and $h + e$.

*There can be several.* Let $h$ have a single narrow peak and be $0$ elsewhere. At the peak $g$ is fixed. Far away from it one has room up to $e$ on both sides.
:::

:::try everything
**One walk for all.** Show that there is a single endless walk on the straight road, never faster than $1$, in which *every* walk of an hour that starts at $0$ and is never faster than $1$ appears as closely as you like: for each such walk $f$ and each $\varepsilon > 0$ there is a time $T$ with $|w(T + t) - w(T) - f(t)| \le \varepsilon$ for all $t$ from $0$ to $1$.
+++ A hint
How many walks does one need for the error $\frac1n$?
+++ Ours
For the error $1$ one report is enough, for the error $\frac12$ two, for $\frac13$ four. The reports are walks themselves, start at $0$, and are never faster than $1$. Write them all in one endless list, for $n = 1, 2, 3, \dots$ Now walk them one after the other, each during one hour, and begin each where the one before has ended. This is $w$.

For $f$ and $\varepsilon$ choose $n$ with $\frac1n \le \varepsilon$. One of the reports for the error $\frac1n$ belongs to $f$. Let $T$ be the time at which it begins in $w$.
:::

:::try harbour
**The nearest harbour.** In a lake, a closed and bounded part of the plane, there are islands, which are open and do not belong to it. Two points $a$ and $b$ of the lake can be joined by some way in the lake that has a finite length. Show that there is a shortest one. Then show that the following task need not have a solution: join $a$ and $b$ by a shortest way in the lake that does *not touch* any island.
+++ A hint
Attempts, crowding, and a limit that still does what the attempts did. Which rule is of the kind that remains?
+++ Ours
Let $\ell$ be the greatest lower bound of the lengths of all ways from $a$ to $b$ in the lake, and take ways whose lengths tend to $\ell$. Walk each evenly in the time $1$. The speeds are bounded, and the lake is closed and bounded. So a part of them tends to a movement $w$ in the lake. It begins at $a$ and ends at $b$, and its length is at most $\ell$, since length can only drop. So it is a shortest way.

Now let a round island lie exactly between $a$ and $b$. The shortest way touches it and goes a part of the way along its shore. Ways that do not touch it can come as close to this one as one likes, and in length too, but each of them is longer. So there is no shortest one among them. "Do not touch" is a rule that is lost in the limit.
:::

## Still open

*The worm.* Leo Moser asked for the smallest region in which every line of the length $1$ has room if one may turn and move it. It is the forest seen from the other side: such a region has room for every walk of the length $1$. Even its area is unknown. For regions without dents it is at most [$\frac\pi{12}$, about $0.2618$](https://en.wikipedia.org/wiki/Moser%27s_worm_problem), and it has been proved that it is at least $0.2322$. [A preprint of September 2026](https://arxiv.org/abs/2609.21968) by Ethan Keller claims that it lies between $0.239$ and $0.2464$.

*The forest.* For a triangle, a square, or a strip one can ask for the best way out one shape at a time. In July 2026 Alexander Temerev and Alessio Doria [announced](https://arxiv.org/abs/2607.24483) the exact answer for a triangle with the angles $36^\circ$, $36^\circ$ and $108^\circ$. The way out consists of seven pieces. A method that gives the exact answer for every shape is not known.

*The dog.* Nobody has found a way to calculate the shortest leash that is much quicker than filling the square, and nobody has proved, without a further assumption, that there is none.

:::found
- "Close" has several meanings, and they judge the same copy differently
- If only the drawing counts and not the time, the shortest leash measures the difference
- To know a slow walk up to $\frac1n$ one needs exactly $2^{n-1}$ different reports
- So walkers with a common bound for the speed, in a bounded room, must crowd together
- In the limit places, bounds and equalities remain, but directions may be lost, and length can only drop
- Attempts, crowding, and a limit that keeps the demand: in this way one finds a best way out, a shortest leash, and a movement that obeys a law
- If the movements have no end, the gap must be small during each bounded time, and this is the only meaning for which exactly the right families change without jumps
- With too much room there is no crowding, and with many variables it comes too late to be of use
:::

:::answer 3
**When are two movements close?** Read your earlier answers. What do you say now, and what do you want the word to do for you?
:::

:::ours
Two movements are close if at no moment of a long time they are far apart. For movements that end, the greatest gap says how close. For movements without an end one asks for each bounded time separately.

This is a choice, but not an arbitrary one. If "it changes without a jump" is to mean for a whole movement that its place depends continuously on the time and on what we change, there is only this one meaning. Whoever wants something else from the word gets something else. For two drawings it is the leash, which lets each go at its own pace.

What makes the greatest gap so useful is that there are few movements. If nobody is faster than a common bound, and all stay in a bounded room of finitely many dimensions, then up to a small error there are only finitely many, and each endless list of attempts has a part that comes to a limit. The limit keeps everything that is said with "at most" and "equal" about places. It does not keep the direction, and it may be shorter. So one must look each time whether the limit still does what one wanted. If it does, one has found something that nobody has to write down: a best way out, or a movement that obeys at each moment.
:::
