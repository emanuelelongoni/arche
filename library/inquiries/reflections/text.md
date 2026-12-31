title: No wrong turn
question: When is every step that looks good a good one?
design: reflections
needs: negative numbers; coordinates in the plane; proof by induction; systems of linear equations in one place
colour: #2b2f77
form: chapters

# Press the negative ones
@ Can one play this badly?

Four numbers stand in a row. You may press a number if it is negative. Then it changes its sign, and the *old* negative number is added to each of its neighbours. So a good deed here costs the neighbours something: when $-4$ becomes $4$, each neighbour loses $4$.

:::piece row
:::

*Press until no number is negative.* Then begin again with the same row and try to do it better, or worse. You may be careless, or greedy, or press the smallest number each time.

:::try three
Begin with $-1, -1, -1$. Play in every possible way. How does the game end, and after how many presses?
+++ A hint
In the first move there are three choices, but two of them are mirror images of each other.
+++ Ours
It always ends with $1, 1, 1$ after six presses. If one begins on the left, one way is
$$\begin{aligned} (-1,-1,-1) &\to (1,-2,-1) \to (-1,2,-3) \\ &\to (1,1,-3) \to (1,-2,3) \\ &\to (-1,2,1) \to (1,1,1) . \end{aligned}$$
If one begins in the middle, it is
$$(-1,-1,-1) \to (-2,1,-2) \to (2,-1,-2) \to \dots$$
and again the sixth press is the last one. Number the places $1, 2, 3$ from the left, and write down for each play which places are pressed. If one tries every negative number each time, one finds the eight plays
$$\begin{gathered} 121321, \; 123121, \; 123212, \; 132132, \; 132312, \\ 212321, \; 213213, \; 213231 \end{gathered}$$
and their eight mirror images, in which $1$ and $3$ are exchanged. So there are sixteen plays, and all have six presses.
:::

This is strange. A press repairs one number and damages its neighbours. Why does it come to an end at all? And why does it not matter what one does?

The numbers themselves do not tell. But let the numbers be steps of a walk: begin at the height $0$, go up by the first number, then by the second one, and so on. A negative number is a step down. Four numbers $x_1, \dots, x_4$ give five heights,
$$h_0 = 0, \quad h_1 = x_1, \quad h_2 = x_1 + x_2, \quad \dots$$

The heights are only a means to see the numbers as steps. What counts is the difference of two heights. So if a press on the first number makes the walk begin at another height than $0$, this does no harm.

*Let the piece above show the heights, and press again.*

:::try heights
What does a press do with the heights? Prove it.
+++ A hint
If one presses $x_i$, the numbers $x_{i-1}, x_i, x_{i+1}$ become $x_{i-1} + x_i$, $-x_i$ and $x_i + x_{i+1}$. What is the sum of the first two of them? And of all three?
+++ Ours
It exchanges $h_{i-1}$ and $h_i$ and leaves all other heights alone.

The heights before $h_{i-1}$ do not change. The new height number $i - 1$ is $h_{i-1} + x_i = h_i$. The next one is $h_i - x_i = h_{i-1}$. After that comes the step $x_i + x_{i+1}$, and it leads to $h_{i-1} + x_i + x_{i+1} = h_{i+1}$, as before. From there on nothing is changed. If $i = 1$, there is no number $x_0$, and the walk now begins at the height $h_1$ instead of $0$. If the number is the last one, there is no $x_{i+1}$, and only the last two heights are exchanged.
:::

So a negative number is a pair of neighbours in the wrong order, the higher one on the left, and a press puts these two in order. The whole game is sorting, in disguise.

Call two heights a *wrong pair* if the higher one stands on the left, whether they are neighbours or not.

:::try pairs
How many presses does a play have? Show that nobody can change this number.
+++ A hint
Two neighbours are exchanged. Which pairs of heights now stand in another order than before?
+++ Ours
Only the two heights that are exchanged change their order. Every other pair stands as before. The exchanged pair was wrong and is now right. So each press lowers the number of wrong pairs by exactly one.

As long as there is a wrong pair, some two *neighbours* are in the wrong order: otherwise each height would be at most as large as the next one, and no pair could be wrong. So there is a negative number, and the play is not over. When there is no wrong pair, no number is negative. So every play has exactly as many presses as there were wrong pairs in the beginning. In the end the heights are sorted, so the end is always the same too.
:::

:::law Sorting in disguise
A row of $n$ numbers is played by pressing negative ones. Let $h_0, \dots, h_n$ be the heights. Every play ends, and it has exactly as many presses as there are pairs $j < k$ with $h_j > h_k$. All plays end with the same row.
:::

:::try winner
Two people play with the row $3, -4, 1, -2$. They press in turn, and whoever makes the last press wins. Who wins, the first or the second?
+++ Ours
The heights are $0, 3, -1, 0, -2$. The wrong pairs are $0$ with $-1$ and with $-2$; then $3$ with $-1$, with $0$ and with $-2$; then $-1$ with $-2$; and the second $0$ with $-2$. These are seven. (The two zeros are not a wrong pair.) So there are seven presses, and the first player wins, however badly they play.
:::

:::try longest
How long can a play with $n$ numbers last, and from which rows does it last as long as that?
+++ Ours
There are $n + 1$ heights, so $\frac{n(n+1)}2$ pairs. All of them are wrong exactly if each height is lower than the one before it, and that means that all numbers are negative. So the play lasts at most $\frac{n(n+1)}2$ presses, and it lasts as long as that exactly if all numbers are negative in the beginning.
:::

Now suppose that somebody also presses *positive* numbers, by the same rule. Then two heights in the right order are exchanged, and there is one more wrong pair. To press a zero changes nothing. So no press at all, clever or not, lowers the number of wrong pairs by more than one, and at the end it has to be $0$. This means that the careless player, who presses any negative number, is as fast as anybody could be. A press on a positive number has to be paid for twice: for itself and for undoing it.

:::read R:dev.grp.reflections.length.forty-five-exchanges | Forty-five exchanges
How the wrong pairs measure each shuffle of ten things, and why a shortest way never crosses a wall twice.
:::

:::answer 0
A negative number looks as if it should be pressed, and in the row this is always right. **When is every step that looks good a good one?** What is it that made it so here?
:::

# Round the ring
@ What if there is no first number?

Now the numbers stand in a ring. Each has two neighbours, and the last one is beside the first one. The rule is the same.

:::piece ring
:::

*Play the three rings.* For one of them you may lose patience.

In $1986$ one of the problems of the International Mathematical Olympiad was about such a ring. [Five whole numbers stand at the corners of a pentagon](https://dwrensha.github.io/compfiles/problems/Compfiles.Imo1986P3.html), and their sum is positive. Does the game always come to an end?

In the ring the sum of all numbers never changes: the pressed number $x$ becomes $-x$, so the sum loses $2x$, and the two neighbours get $x$ each. This already decides one half of the question.

:::try negative
Show that the game never ends if the sum is negative. And if the sum is $0$?
+++ Ours
In the end all numbers would be $0$ or more, and so their sum too. A negative sum always remains negative, so there is always a negative number to press.

Let the sum be $0$. If all numbers are $0$, the game is over before it begins. If not, it never ends. For at the end all numbers would be at least $0$ with the sum $0$, so all would be $0$. But a press never makes this out of other numbers, since the pressed number becomes positive.
:::

Now let the sum $S$ be positive. We would like to have heights again. Where does the walk begin? Nowhere, and it also does not end. We walk round the ring again and again. After each round we are higher by $S$. So with $n$ numbers in the ring there are heights $h_i$ for *all* whole numbers $i$, with
$$h_{i+n} = h_i + S .$$
The picture under the ring shows some of them: a staircase that goes up in the long run, with steps down in between.

:::try ringpress
What does a press in a ring of $n \ge 3$ numbers do with the staircase? Show that the game ends if $S > 0$, and that the number of presses does not depend on the player.
+++ A hint
One number of the ring belongs to infinitely many steps of the staircase, one in each round.
+++ Another hint
If a number is negative, there are infinitely many wrong pairs. But they come in families, and one member of the family is one round further than another one.
+++ A third hint
Take a fixed $h_j$. How many heights further to the right can be lower?
+++ Ours
As in the row a press exchanges the two heights before and after the pressed step, but now in every round at the same time. These pairs have no height in common.

Count wrong pairs: $j < k$ with $h_j > h_k$. If $(j, k)$ is wrong, so is $(j + n, k + n)$, for both heights grow by $S$. Put into one *family* all the pairs that come from one pair by such shifts. In each family there is exactly one pair with $j$ among $1, \dots, n$. For a fixed $j$ only finitely many $k > j$ have $h_k < h_j$, because the staircase goes up by $S > 0$ in each round. So there are finitely many families of wrong pairs.

What does a press do with this list? Give each height a name of its own, and let it carry the name along when it is exchanged. The same exchanges are made in every round. So it makes no difference whether one first shifts by a round and then exchanges or the other way round, and a family of named pairs moves as a whole. A press changes the order only for the pairs that it exchanges. They are one family. It was wrong and is now right. Every other family keeps its order, though its pairs may now stand at other places. So the number of wrong families falls by exactly one with each press. If it is $0$, no step goes down, and the game is over. If it is not $0$, some step goes down, as in the row: otherwise every height would be at most as large as all later ones. So the number of presses is the number of wrong families in the beginning.
:::

:::law Round the ring
A ring has $n \ge 3$ numbers with a positive sum. Then every play ends, and all plays from this ring have the same number of presses. If the sum is negative, no play ends. If it is $0$, no play ends unless all numbers are $0$ from the beginning.
:::

:::try countring
How many presses does the ring $-1, 2, -1, 2, -1$ need? Do not play, count.
+++ A hint
The sum is $1$. Write down the heights for two or three rounds, beginning with $h_1 = -1$.
+++ Ours
The heights are, round by round,
$$\begin{gathered} -1, 1, 0, 2, 1, \\ 0, 2, 1, 3, 2, \\ 1, 3, 2, 4, 3, \quad \dots \end{gathered}$$
For each height of the first round we count the lower ones to the right of it.

After $-1$ there is none. After the first $1$ there are $0$ in the first round and $0$ in the second one: two. After the $0$ there is none. After the $2$ there are $1$ in the first round, $0$ and $1$ in the second one, and $1$ in the third one: four. After the last $1$ there is the $0$ in the second round: one. Together seven.
:::

Row and ring look different, but if the sum of the ring is positive, the reason is the same. There is a list of things that are wrong. The list is finite. A step that looks good crosses out one of them *and adds none*.

:::found
A press in the row, or in a ring with a positive sum, puts one pair right, or one family of pairs, and spoils no other one. If in addition something visible is wrong as long as anything is wrong, every play has the same length.
:::

But why does this work? For four numbers in a row the pairs were pairs of five heights. In the ring they were pairs on an endless staircase. In both cases we had to be lucky and find the heights. What are these pairs, seen from outside?

# Straight walls
@ How does one find home without a map?

Here is a park with straight walls that go right through it. The walls cut each other into pieces, and each piece has a small door. A door leads through one wall only. You stand in one of the rooms between the walls, and you want to go home. Say that a wall *separates* you from home if you stand on one side of it and home lies on the other.

:::piece rooms
:::

The small dots mark the rooms next door. *Press one to go there.* The piece counts the walls that separate you from home. A step looks good if it goes through one of these walls. Can you get lost by taking only steps that look good?

:::try straight
There are finitely many straight walls. Show: (a) no way home goes through fewer doors than the number of walls that separate you from home; (b) as long as you are not at home, one of the walls round your own room separates you from home; (c) if you always go through such a wall, you are at home after exactly this number of doors.
+++ A hint
For (a) and (c): which walls change their side when you go through one door?
+++ Another hint
For (b), look straight home over the walls.
+++ Ours
(a) A door leads through one wall. After it you are on the other side of this wall and on the same side of all others as before. So the number of separating walls changes by exactly $1$ with each door. At home it is $0$. So at least as many doors are needed as there are separating walls.

(b) Choose a point in your room and one at home so that the straight line between them does not go through a point where two walls meet. This is possible: seen from one point at home, each of these finitely many points rules out only one line, and we may move the points a little. Its two ends lie in rooms and not on a wall. So the straight line meets each wall at most once, and where it does, its two ends lie on different sides. You are not at home, so it leaves your room, and it does so through a wall of your room. That wall separates you from home.

(c) Each door of this kind lowers the number by exactly $1$. As long as you are not at home, there is one, by (b). When the number is $0$, no such door is left, and so you are at home.
:::

The whole proof hangs on one word: *straight*. If a straight line begins and ends inside of rooms, it meets each straight wall at most once.

*Choose the bent walls in the piece.* There are two walls now, one straight and one bent, and they cross twice. You stand at the top on the left, and home is at the top on the right.

:::try bent
Look at the two walls one after the other: does it separate you from home? Then go home. What goes wrong in the proof?
+++ Ours
Neither of the two separates you from home. Both rooms lie above the straight wall and outside the bent one. And yet they are different rooms. The first door that you take must lead you through a wall that did not separate you from home before. So the way home begins with a step that looks bad. A shortest one goes from the left through the bent wall into the room at the top in the middle, and from there through the bent wall again to the right.

In the proof (b) breaks down. The line of sight from the one room to the other goes through the bent wall twice, once in and once out. So a wall of your room that it meets need not separate you from home.
:::

What has this to do with pressing numbers? Take a row of two numbers $x, y$. We can draw *all* such rows at once: each is a point of a plane. The number $x$ says how far the point is from the first wall, in a suitable unit and with a minus if this wall separates it from home. The number $y$ says the same for the second wall.

:::piece plane
:::

*Pull the point, and press the numbers.* Three walls go through the middle: $x = 0$, $y = 0$, and also $x + y = 0$. To see why the third one is there, look at the heights $a, b, c$. Then $x = b - a$ and $y = c - b$ and $x + y = c - a$. So on the first wall $a = b$, on the second one $b = c$, on the third one $a = c$. The walls make six rooms, one for each order of the three heights. Home is the room with $a < b < c$, where both numbers are positive. *A wrong pair is a wall that separates you from home.*

For $-1, -1$ the heights are $0, -1, -2$. All three pairs are wrong, and the point lies in the room opposite home, with all three walls in between.

But one thing is different. In the park you walk through a door into the next room. In the game a press *exchanges* two heights. The point jumps, and it lands at its mirror image behind the wall $x = 0$ or $y = 0$. For this we have drawn the walls of home at an angle of $60^\circ$. If they stood at a right angle, a reflection in one wall would leave the distance from the other one as it is. At $60^\circ$ it changes by just as much as the rule wants. For a triangle with equal sides, where any two walls of home meet at this angle, the task on the three distances shows why. So you do not walk through the wall. You are reflected in it.

:::piece fold
:::

Here three families of parallel walls cut the plane into triangles with equal sides. Home is the one with the thick edge. You have only three buttons, one for each wall *of home*. You may be reflected in such a wall if it separates you from home. *Pull the point far away and bring it back.* (The picture shows more of the plane if a reflection leads out of it.) The piece counts the walls between you and home. What does a reflection do with their number?

Such a reflection can jump over many walls at once. So one might expect that this number changes a lot, or now and then goes up.

:::try fold
Straight walls lie in the plane, and each piece of finite length meets only finitely many of them. The whole pattern is its own mirror image in each of its walls. Let $H$ be home, and let $m$ be a wall of $H$ that separates the point $P$ from $H$. Let $P'$ be the mirror image of $P$ in $m$. Take all walls that separate $P$ from $H$, leave out $m$, and reflect the others in $m$. Show that these are exactly the walls that separate $P'$ from $H$.
+++ A hint
Reflect everything in $m$. A wall separates $P'$ from $H$ if and only if its image separates $P$ from the image of $H$.
+++ Another hint
The image of $H$ is the room next door, behind $m$. Which walls lie between $H$ and this room?
+++ Ours
Let $H'$ be the image of $H$ in $m$. As the pattern is its own mirror image, $H'$ is a room too, and it lies on the other side of the same piece of $m$. So only the wall $m$ separates $H$ from $H'$.

Let $l$ be a wall and $l'$ its image. Then $l$ separates $P'$ from $H$ if and only if $l'$ separates $P$ from $H'$. If $l' \ne m$, then $H$ and $H'$ lie on the same side of $l'$. So this is the case if and only if $l'$ separates $P$ from $H$. And $m$ is its own image. It separates $P$ from $H$, so it does not separate $P$ from $H'$, and so it does not separate $P'$ from $H$.

So the walls that separate $P'$ from $H$ are the images of the walls that separate $P$ from $H$, without $m$.
:::

:::law Folding home
A pattern of straight walls is its own mirror image in each of its walls, and each piece of finite length meets only finitely many of them. A point is reflected again and again, each time in some wall of home that separates it from home. Then it reaches home, or the edge of home, after exactly as many reflections as there were walls between it and home.
:::

The number falls by one each time, as we have seen. It remains to see that there is always such a wall. Let $P$ be neither in home nor on its edge. Take a straight line to $P$ from a point inside home. It leaves home, and we choose the point inside so that this does not happen in a corner. This is possible, since home has only finitely many corners near the way. So the line leaves home through one wall and does not come back to it. This wall separates $P$ from home.

In space, or with even more coordinates, the same proof works with flat walls. A row of $n$ numbers is a point in a space with $n$ dimensions. The numbers are its distances from the $n$ walls of home, in a suitable unit and with a minus behind the wall. There is one wall for each pair of the $n + 1$ heights, and home is where the heights go up. One has to place the walls of home at the right angles, so that a press is a reflection: $60^\circ$ for neighbours and $90^\circ$ for others. The heights themselves do this. Subtract their mean from the $n + 1$ heights, so that their sum is $0$. The points $(h_0, \dots, h_n)$ with the sum $0$ form a space with $n$ dimensions, and the walls are given by $h_j = h_k$. To exchange the two coordinates $h_{i-1}$ and $h_i$ is the reflection in the wall $h_{i-1} = h_i$. The arrow with $-1$ at the place $i - 1$, $1$ at the place $i$ and $0$ elsewhere is at a right angle to this wall and points towards home. It has the length $\sqrt2$, and the scalar product of two such arrows is $-1$ for neighbours and $0$ for others. So the arrows form angles of $120^\circ$ and $90^\circ$, and the walls angles of $60^\circ$ and $90^\circ$ inside home. The distance of the point from the wall is $\frac{x_i}{\sqrt2}$.

Compare the two ways home. In the park you have to look around in every room: which of my walls are good? Behind the mirrors you need to know *only the walls of home*. You never ask where you are. This is the reason why a few numbers are enough for the game: their signs tell you on which side of the walls of home you stand, and you need to know nothing else.

:::try viviani
Let home be a triangle with equal sides and height $1$. For a point $P$ let $x, y, z$ be its distances from the three lines through the sides, counted as negative if the line separates $P$ from home. Show: (a) $x + y + z = 1$ for each point of the plane; (b) a reflection in the first side carries $(x, y, z)$ to $(-x, y + x, z + x)$.
+++ A hint
For (a), begin with a point inside and divide the triangle into three triangles. Or find out how $x + y + z$ changes when $P$ moves.
+++ Another hint
For (b), the point moves by $2x$ at a right angle to the first side. What does this do to $y$?
+++ Ours
(a) The distance from a line, with its sign, is given by a formula $\alpha X + \beta Y + \gamma$ in the coordinates $X, Y$ of the point. So the sum $x + y + z$ is given by such a formula too. In each corner two of the three distances are $0$ and the third one is $1$, so the sum is $1$. If a formula of this kind is not constant, the points where it has a given value lie on one line. The three corners do not, so it is constant.

(b) Clearly $x$ becomes $-x$. The height onto the first side is a mirror that exchanges the other two sides. So when the point moves in the direction of this height, $y$ and $z$ change by the same amount. The sum stays $1$ and $x$ has changed by $-2x$, so each of the others has changed by $x$.
:::

And every ring of three numbers with the sum $1$ occurs. For the points with a given $x$ lie on a line parallel to the first side, and those with a given $y$ on a line parallel to the second one. These two lines meet in exactly one point, and its third number is $1 - x - y$.

So *a point of this plane is a ring of three numbers with the sum $1$, and a reflection is a press*. The game on the ring was a point that is folded home between three mirrors, and nobody had told us.

:::try triple
Three numbers with the sum $1$ stand in a ring, and none of them is a whole number. Let $\lfloor x \rfloor$ be the greatest whole number that is not larger than $x$. Show that every play has exactly
$$|\lfloor x \rfloor| + |\lfloor y \rfloor| + |\lfloor z \rfloor|$$
presses. How many are there for $(-2.5, \; 7.2, \; -3.7)$?
+++ A hint
In the pattern of triangles the walls of the first family lie at the distances $x = \dots, -2, -1, 0, 1, 2, \dots$ from the first side.
+++ Ours
All triangles of the pattern have the height $1$. So the walls parallel to the first side lie at distances that are whole numbers: they are the lines where $x$ is whole. Home lies between the lines $x = 0$ and $x = 1$. If $x > 0$, the walls $1, 2, \dots, \lfloor x \rfloor$ of this family separate the point from home, so $\lfloor x \rfloor$ walls. If $x < 0$, these are the walls $0, -1, \dots, \lfloor x \rfloor + 1$, so $-\lfloor x \rfloor$ of them. The same is true for $y$ and $z$. A press is a reflection in a wall of home, by the last task. Now take any wall of the first family, the line $x = k$ with a whole number $k$. The reflection in it changes $x$ by $-2(x - k)$ and adds $x - k$ to each of the others. Since $x + y + z = 1$, it carries $(x, y, z)$ to $(2k - x, 1 - k - z, 1 - k - y)$. So it carries lines on which one of the numbers is whole to such lines again. The same is true for the walls $y = k$ and $z = k$. So the pattern is its own mirror image in each of its walls. So by the law "Folding home" the sum is the number of presses.

For $(-2.5, 7.2, -3.7)$ it is $3 + 7 + 4 = 14$.
:::

:::answer 1
Now we have seen a row, a ring, a park and a plane full of mirrors. **When is every step that looks good a good one?** What do they have in common, and what was missing with the bent walls?
:::

:::read R:dev.grp.reflections.simple-roots.ten-candles | Ten candles between two mirrors
How the walls of one room know all the others, and how one counts rooms with their help.
:::

# Two first steps
@ What if one cannot draw a picture?

A row and a ring are not everything. Let numbers stand at finitely many places, and join some places by lines, at most one line between two places. This is what we now call a *picture*. The numbers at joined places are neighbours. A press on a negative number changes its sign and adds the old number to all neighbours. Say, a place in the middle has three neighbours, and one of them has another neighbour.

We know no heights for this and no walls. Perhaps there are some, in a space with many dimensions. Can we find out without them whether a good step can be a mistake?

Look only at one position, and at two people who press at *different* places, with the numbers $x$ and $y$, both negative.

:::try twosteps
Show that they can come to the same position again, and that both need the same number of presses for it. All presses must be allowed.
+++ A hint
If the two places are not joined, this is easy. If they are joined, let each of the two go on with these two places only.
+++ Ours
If the two places are not joined, neither press changes the other of the two numbers. Each presses what the other one has pressed, and both have the same position after two presses. A place that is a neighbour of both has got $x + y$ in both cases.

If they are joined, look at the two numbers $(x, y)$. The first person presses at the first place, then at the second one, then at the first one again:
$$(x, y) \to (-x, x + y) \to (y, -x-y) \to (-y, -x) .$$
The pressed numbers are $x$, $x + y$ and $y$. All three are negative, so all presses are allowed. The other person begins at the second place:
$$(x, y) \to (x + y, -y) \to (-x-y, x) \to (-y, -x) .$$
The pressed numbers are $y$, $x + y$ and $x$. So they meet after three presses each. And the other places? A neighbour of the first place gets all numbers that are pressed there: $x$ and $y$ from the first person, and only $x + y$ from the second one. This is the same. For a neighbour of the second place it is the same the other way round.
:::

In the picture with mirrors these are three walls through one point. One can walk round it from room to room on both sides, and on both sides one crosses the same three walls. (The point in the game jumps, and one jump can cross several walls. But after each jump there is one wall less between it and home, on both ways.)

It matters that both need *equally many* presses. If one may take one or two coins from a heap, two different first steps can also meet again, at the latest when the heap is empty. But one person empties four coins in two steps and another one in four.

:::law Never a wrong turn
Numbers stand at finitely many places, and some places are joined by lines. Suppose that *one* play from a position $P$ ends after $n$ presses. Then *every* play from $P$ ends after $n$ presses, in the same end. In all these plays the same negative numbers are pressed, each equally often, but perhaps in another order.
:::

:::try law
Prove it by induction on $n$.
+++ A hint
Let the given play begin with a press that leads to $A$, and another play with a press that leads to $B$. What is known about $A$?
+++ Another hint
You need one play from $B$ of which you know the length. Take one through the place where the two can meet.
+++ Ours
For $n = 0$ no number in $P$ is negative, and there is nothing to press. Let $n \ge 1$, and let the law be true for all shorter plays. The given play begins with a press that leads to $A$. From $A$ it ends after $n - 1$ presses. So by assumption *all* plays from $A$ have $n - 1$ presses, the same end $E$ and the same list of pressed numbers. (Here a list says how often each number is pressed, and not in which order.)

Now let some play from $P$ begin with a press that leads to $B$. If $B$ is $A$ by the same press, we are done. Otherwise, by the last task, there is a position $Q$ that both can reach after $m$ presses in all, where $m$ is $2$ or $3$, and the pressed numbers are the same on both ways. From $A$ one comes to $Q$ after $m - 1$ presses, and every play from $A$ has $n - 1$ presses. So from $Q$ one still has $n - m$ presses to $E$. So there is a play from $B$ through $Q$ to $E$ with $(m - 1) + (n - m) = n - 1$ presses. By assumption all plays from $B$ have this length, this end and the same list of pressed numbers. If we add the first press, the list on both ways consists of the numbers pressed on the way from $P$ to $Q$ and those pressed after $Q$. So it is the same.
:::

So nobody can go astray in this game, whatever the picture is. If there is a way to the end, each step that looks good is on a shortest one. And if you play for a long time and do not come to the end, you need not blame yourself: somebody who began differently would not have come there either.

The last sentence of the law is a surprise. The *places* need not be pressed equally often. With $-1, -1$ in a row one player presses the left place twice and the other one only once. But the pressed *numbers* are the same.

:::try values
Which numbers are pressed in a row of $n$ numbers? Find them from the heights. Then say which numbers are pressed if the row is $-1, -1, -1, -1$.
+++ Ours
A press puts a wrong pair of heights right, and the pressed number is the difference of these two, the right one minus the left one. Each wrong pair has its turn exactly once. So the pressed numbers are the differences $h_k - h_j$ of all wrong pairs.

For $-1, -1, -1, -1$ the heights are $0, -1, -2, -3, -4$, and all ten pairs are wrong. Four of them have the difference $-1$, three have $-2$, two have $-3$ and one has $-4$. So these numbers are pressed: $-1$ four times, $-2$ three times, $-3$ twice and $-4$ once.
:::

:::read R:dev.grp.reflections.matsumoto.two-lists | Two lists for the same work
Take a finite group that is made by reflections, and use only the mirrors at the walls of one room. Then exchanges like these two turn any shortest list of mirrors into any other one with the same result. How many mirrors one exchanges depends on the angle between the two walls.
:::

The game on pictures goes back to Shahar Mozes, who also allowed factors on the lines. Kimmo Eriksson and others studied it further. A [paper of Robert Donnelly and Eriksson](https://arxiv.org/abs/0810.5371) tells more of it.

The law says "if one play ends". It does not say when this is so. The ring with a negative sum shows that it may fail. What about other pictures?

# Pictures that never let go
@ On which pictures does the game always end?

A number stands in the middle, and three rows of places are joined to it, the *arms*. The buttons give the lengths of the three arms. *Choose three arms and play.* The piece can also press for you, any negative number, by chance. By the law it does not matter which.

:::piece arms
:::

For some pictures the number of presses is small. For some it is surprisingly large. And for some you will still sit there tomorrow. The arms $1, 2, 4$ need $120$ presses if one begins with $-1$ everywhere. What about $1, 2, 5$?

A long play is no proof that there is no end. In the ring we had a proof: the sum stays the same. On other pictures the sum can change. A press on $x_v$ at a place with $d$ neighbours adds $(d - 2)x_v$ to it. But perhaps one only has to count the places differently.

:::try weights
Give each place $v$ a positive weight $d_v$. Let
$$T = \text{the sum of all } d_v x_v .$$
What must be true for the weights so that $T$ does not change with any press? Find such weights for one place in the middle with four neighbours.
+++ A hint
A press on $x_v$ changes $x_v$ by $-2x_v$ and each neighbour by $x_v$.
+++ Ours
The press changes $T$ by $-2d_v x_v$ and by $d_u x_v$ for each neighbour $u$ of $v$. So the change is
$$\bigl(\text{sum of } d_u \text{ over the neighbours of } v \; - \; 2d_v\bigr) \cdot x_v .$$
A press at $v$ is possible whenever $x_v$ is negative. So $T$ never changes, whatever the numbers are, if and only if *twice each weight is the sum of the weights beside it*.

With four neighbours one can give the middle the weight $2$ and the others the weight $1$. For the middle, $2 \cdot 2 = 1 + 1 + 1 + 1$, and for each of the others $2 \cdot 1 = 2$.
:::

In a ring all weights $1$ are right. If such weights exist, $T$ never changes. At an end no number is negative, so there $T$ is at least $0$. So if $T$ is negative in the beginning, there is no end. One only has to begin with $-1$ at one place and $0$ everywhere else.

:::try arms
Three arms with $p$, $q$ and $r$ places are joined to a place in the middle. When are there weights of this kind? Find all possible lengths.
+++ A hint
Begin at the free end of an arm. If its weight is $w$, what are the next ones?
+++ Another hint
Let the middle have the weight $z$. What is the weight beside it in the arm with $p$ places?
+++ Ours
Let the last place of an arm have the weight $w$. Then its only neighbour has $2w$, the next one $3w$, and so on: twice each weight is the sum of the two beside it, so the weights grow by equal steps. In an arm with $p$ places the middle has $(p + 1)w = z$, and the place beside it has $pw = \frac{p}{p+1}z$. So the only condition that remains is the one for the middle:
$$2z = \Bigl(\tfrac p{p+1} + \tfrac q{q+1} + \tfrac r{r+1}\Bigr) z .$$
As $\frac p{p+1} = 1 - \frac1{p+1}$, this means
$$\frac1{p+1} + \frac1{q+1} + \frac1{r+1} = 1 .$$
Let $p \le q \le r$. The first fraction is the largest one, so it is at least $\frac13$, and $p + 1$ is $2$ or $3$. If it is $3$, none of the others is larger than $\frac13$, so all three are $\frac13$. If it is $2$, the other two add up to $\frac12$. The larger of them is at least $\frac14$ and smaller than $\frac12$, so $q + 1$ is $3$ or $4$, and then $r + 1$ is $6$ or $4$. So the arms are $(2,2,2)$, $(1,3,3)$ or $(1,2,5)$.
:::

There it is: on the arms $1, 2, 5$ the game with $-1$ everywhere will never end, since $T$ is negative. The weights are $6$ in the middle, $3$ in the short arm, $4, 2$ in the next one and $5, 4, 3, 2, 1$ in the long one.

There is one more kind of picture with such weights: a row whose two ends each have two further neighbours. The weights are $2$ on the row and $1$ on the four others. Here are all the pictures with weights that we have found.

:::piece six
:::

*Twice each weight is the sum of the weights beside it.* The dots stand for more places of the same kind. The weights also help if such a picture is only a part of a larger one.

:::law Six ways never to end
Suppose that a picture contains one of the following, perhaps with more places and more lines around it:

a ring of three or more places; a place with four neighbours; a row of two or more places whose ends have two further neighbours each, four different places; three arms of the lengths $2, 2, 2$ or $1, 3, 3$ or $1, 2, 5$.

Put $-1$ at one place of this part and $0$ everywhere else. Then no play ends.
:::

:::try contain
Prove it. The new places and lines can change the weighted sum. In which direction?
+++ A hint
Take the weights only for the places of the part, and let $T$ be the sum over this part.
+++ Ours
Let $T$ be the weighted sum over the places of the part. In the beginning $T < 0$. Look at a press on the number $x_v < 0$.

If $v$ lies in the part, then $T$ changes by $x_v$ times the sum of the weights of all its neighbours in the part, minus $2d_v x_v$. The neighbours along the lines of the part have the weights $2d_v$ together. If a further line joins $v$ to another place of the part, the sum is larger, and otherwise it is $2d_v$. As $x_v$ is negative, $T$ gets smaller or stays the same. If $v$ lies outside, some places in the part may get the negative number $x_v$, and $T$ again gets smaller or stays the same.

So $T$ remains negative for ever. So there is always a negative number in the part, and the game does not end.
:::

:::try rest
Which connected pictures contain none of these six?
+++ A hint
How many neighbours can a place have? How many places can have three?
+++ Ours
There is no ring. Each place has at most three neighbours. Two places cannot both have three: they are joined by a row of places, since the picture is connected, and then this row has two further neighbours at each end. These are four different places that do not lie on the row, because there is no ring.

So either no place has three neighbours, and the picture is a row, perhaps with only one place. Or exactly one has, and there are three arms with $p \le q \le r$ places. As $(2,2,2)$ is not contained, $p = 1$. As $(1,3,3)$ is not contained, $q \le 2$. If $q = 1$, then $r$ may be anything. If $q = 2$, then $r \le 4$, as $(1,2,5)$ is not contained.

So what remains are the rows and the arms
$$(1,1,r), \quad (1,2,2), \quad (1,2,3), \quad (1,2,4) .$$
And these really contain none of the six. They have no ring, no place with four neighbours and at most one with three, and their arms are too short for the last three pictures.
:::

Six bad ones, and what is left is a short list. For the rows we know that the game ends. For the arms we have only seen it, for a few lengths and a few starts. The arms $1, 2, 4$ took $120$ presses, and one place more would have meant for ever. Is $1, 2, 4$ really on the good side for *every* start? Or have we not been patient enough?

# The last arm
@ How does one prove that something ends?

The game needs a quantity that says "so far and no further". The weights do not give one now. We need something new, and it is hidden one level deeper.

In the row the numbers $x$ of the game came from other numbers, the heights, and a press was simpler for the heights than for the numbers. We look for something like this on every picture: hidden numbers $y$, one at each place, of which a press changes *only one*. This works if
$$x_v = 2y_v - (\text{the sum of the } y_u \text{ at the neighbours } u \text{ of } v) .$$
Take two joined places with the hidden numbers $-1, -1$. Then the game shows $x_1 = -2 + 1 = -1$ and $x_2 = -1$. A press on the first number makes $1, -2$ of them. The hidden numbers $0, -1$ give just this: $2 \cdot 0 + 1 = 1$ and $-2 - 0 = -2$. So only the first hidden number has changed.

Whether there are hidden numbers for every start is a question that we must not forget. First let us see what they are good for.

:::try hidden
Let hidden numbers be given that belong to the numbers $x$. Show that for a press on $x_v$ one only has to change $y_v$, and find out how.
+++ Ours
Replace $y_v$ by $y_v - x_v$ and leave the others alone. Then $2y_v$ falls by $2x_v$, so $x_v$ becomes $-x_v$. For each neighbour the sum of the $y$ beside it falls by $x_v$, so its number grows by $x_v$, and this is just what the press does.
:::

Since $x_v$ is negative, *a press makes one hidden number larger and leaves the others*. So the hidden numbers only grow. If we could show that they cannot grow for ever, we would be done. For this we look for something that holds them back, a quantity that stays the same while they grow.

:::try constant
Let
$$Q = \text{the sum of all } y_v^2 \; - \; \text{the sum of } y_u y_v \text{ over all lines } uv .$$
Show that no press changes $Q$.
+++ A hint
Let $s$ be the sum of the $y_u$ beside $v$. Then the old value is $y_v$. What is the new one, written with $s$?
+++ Another hint
Look at $Q$ as a function of $y_v$ alone. It is a parabola.
+++ Ours
The part of $Q$ in which $y_v$ occurs is $y_v^2 - s\,y_v = y_v(y_v - s)$. The new value is $y_v - x_v = y_v - (2y_v - s) = s - y_v$. If one puts it in, one gets $(s - y_v)(-y_v)$, and this is the same.
:::

This is a mirror again. Let $s$ be the sum of the hidden numbers beside $v$. The parabola $y(y - s)$ is its own mirror image, with the axis at $\frac s2$. The press jumps from one side to the other at the same height, always from the left to the right.

So the hidden numbers wander on the set $Q = \text{constant}$, always upwards. For two places joined by a line this is the curve $y_1^2 + y_2^2 - y_1 y_2 = \text{constant}$. It is an ellipse if the constant is positive, and a single point if it is $0$. An ellipse is bounded. So on it one cannot go up for ever in steps that do not become smaller and smaller, and with whole numbers $x$ each step is at least $1$. For which pictures is it "like an ellipse"?

It is one if $Q$ can be written as a sum of squares with positive factors that are all $0$ only if every hidden number is $0$. For the two places this is $\left(y_1 - \frac{y_2}2\right)^2 + \frac34 y_2^2$. (Squares alone are not enough. For a ring $Q$ is half the sum of the squares $(y_u - y_v)^2$ over all lines. If one adds the same amount to all hidden numbers of a ring, neither $Q$ nor any $x_v$ changes. So a fixed $Q$ does not hold the hidden numbers back.)

:::try squares
Look at one arm. Let $y_1, \dots, y_p$ be its hidden numbers, beginning at the free end, and let $z$ be the hidden number in the middle. Show that
$$y_1^2 + \dots + y_p^2 - y_1 y_2 - \dots - y_p z$$
is a sum of squares with positive factors, minus $\frac{p}{2(p+1)} z^2$.
+++ A hint
Begin with $p = 1$: $y_1^2 - y_1 z = \left(y_1 - \frac z2\right)^2 - \frac{z^2}4$.
+++ Another hint
Use induction on $p$. For the first $p - 1$ places $y_p$ plays the part of $z$.
+++ Ours
For $p = 1$ it is in the hint, since $\frac{1}{2 \cdot 2} = \frac14$. Let $p \ge 2$. For the first $p - 1$ places we already have squares minus $\frac{p-1}{2p} y_p^2$. The place $p$ itself brings $y_p^2$ and the line to the middle $-y_p z$. So what remains is
$$\Bigl(1 - \tfrac{p-1}{2p}\Bigr) y_p^2 - y_p z = \tfrac{p+1}{2p}\, y_p^2 - y_p z .$$
This is
$$\tfrac{p+1}{2p} \Bigl(y_p - \tfrac{p}{p+1} z\Bigr)^2 - \tfrac{p}{2(p+1)} z^2 .$$
So there is one new square, $\left(y_p - \frac p{p+1} z\right)^2$, with the positive factor $\frac{p+1}{2p}$.
:::

Now put three arms together. The middle itself gives $z^2$, and each arm takes something away. What is left for $z^2$ is
$$\begin{aligned} C &= 1 - \tfrac p{2(p+1)} - \tfrac q{2(q+1)} - \tfrac r{2(r+1)} \\ &= \tfrac12 \Bigl(\tfrac1{p+1} + \tfrac1{q+1} + \tfrac1{r+1} - 1\Bigr) . \end{aligned}$$
These three fractions are old friends: there were weights for three arms exactly if $\frac1{p+1} + \frac1{q+1} + \frac1{r+1} = 1$, and then the game had starts without an end. Now this same sum decides whether anything positive is left for $z^2$. For the arms that are left the sum is larger than $1$: for $(1, 1, r)$ this is clear, and
$$\begin{aligned} (1,2,2): &\quad \tfrac12 + \tfrac13 + \tfrac13 = \tfrac76, \\ (1,2,3): &\quad \tfrac12 + \tfrac13 + \tfrac14 = \tfrac{13}{12}, \\ (1,2,4): &\quad \tfrac12 + \tfrac13 + \tfrac15 = \tfrac{31}{30} . \end{aligned}$$
For the arms $1, 2, 4$ the sum is only one thirtieth larger than $1$, and so $C = \frac1{60}$. That is little, but it is not nothing.

:::try ends
Let the picture be one of the arms on the list, and let whole numbers $x$ stand on it. Show that every play ends.
+++ A hint
First you need hidden numbers for the given $x$. When does a system of equations with as many equations as unknowns have exactly one solution?
+++ Another hint
If $Q$ is a fixed number, how large can $z$ be? And then the number beside it?
+++ Ours
*Hidden numbers exist.* We look for $y$ with given $x$. These are as many linear equations as unknowns. They have exactly one solution if for $x = 0$ only $y = 0$ is a solution. From the rule for $x$ we get
$$2Q = \text{the sum of all } x_v y_v ,$$
because each $y_v^2$ occurs there twice, and each product $y_u y_v$ along a line occurs once for $u$ and once for $v$, with a minus. So if $x = 0$, then $Q = 0$. But $Q$ is a sum of squares with positive factors, and one of them is $C z^2$. So all squares are $0$. So $z = 0$, then the number beside it in each arm is $0$, and so on outwards. So $y = 0$.

So there are hidden numbers $y$ for each $x$. They need not be whole.

*They are bounded.* $Q$ keeps its value during the whole play. Each square with its factor is at most $Q$. So first $z$ lies between two bounds, then the hidden number beside it in each arm, since its distance from a multiple of $z$ is bounded, and so on to the free ends.

*They grow by at least $1$.* With whole numbers $x$ all numbers of the game remain whole. A press on $x_v < 0$ makes $y_v$ larger by $-x_v$, so by at least $1$, and leaves the others. So the sum of all hidden numbers grows by at least $1$ with each press. As it is bounded, the play ends.
:::

:::law The last arm
A connected picture has the property that every play from whole numbers ends if and only if it is a row, or it consists of three arms with $p$, $q$, $r$ places at one place in the middle and
$$\frac1{p+1} + \frac1{q+1} + \frac1{r+1} > 1 .$$
:::

(The arms on our list satisfy this inequality. In all other cases with three arms the picture contains one of the three with the sum exactly $1$, and then the sum for the larger picture is at most $1$.)

The same comparison with $1$ is known from triangles. Let $a = p + 1$, $b = q + 1$ and $c = r + 1$. A triangle with the angles $\frac{180^\circ}a$, $\frac{180^\circ}b$ and $\frac{180^\circ}c$ lies on a ball if $\frac1a + \frac1b + \frac1c$ is larger than $1$, in the plane if it is $1$, and in a curved plane, where the angles of a triangle add up to less than $180^\circ$, if it is smaller.

And the $120$ presses? In the row $-1, -1, \dots$ every pair of heights is wrong, so all walls lie between the start and home. It is the same here, although we do not prove it. Behind the arms $1, 2, 4$ there are mirrors in a space with eight dimensions, all through one point. There are $120$ of them, and the start with $-1$ everywhere lies in the room opposite home. How one reaches the room opposite home is told in [Inside out](R:dev.grp.root-systems.longest.inside-out).

These pictures have names, because the same short list comes up in other parts of mathematics, for example in the theory of symmetries. The rows are called $A_n$, the arms $1, 1, r$ are called $D_{r+3}$, and the last three $E_6$, $E_7$ and $E_8$, by the number of places. After $E_8$ there is nothing more. In the library one finds the [weights of the six endless kinds](A:grp.root-systems.extended) and the list of [all connected diagrams of root systems](A:grp.root-systems.classification).

:::read R:dev.grp.reflections.tits-cone.two-three-seven | Two, three, seven
What happens with three mirrors when the sum of the fractions is smaller than one.
:::

:::answer 2
In the game every step that looks good is a good one, on any picture, as soon as there is an end at all. But among the connected pictures only those on a short list always have one, for whole numbers. **When is every step that looks good a good one?** Which two things have to be shown?
:::

# Where one goes astray
@ When is a step that looks good a mistake?

A stack of pancakes of different sizes lies on a plate. You may put a spatula under any pancake except the top one and turn over everything that lies on the spatula, all at once. In the end the sizes are to grow from top to bottom.

:::piece pancakes
:::

*Press a pancake to turn over the stack from the top down to it.* The piece marks each place where two things lie on each other that do not belong together, and calls it a *gap*. Two pancakes belong together if their sizes follow one another, and the largest belongs on the plate.

A turn looks good if it closes a gap.

:::try gaps
Let the sizes be $1, 2, \dots, n$. Show: (a) if there is no gap, the stack is sorted; (b) no turn changes the number of gaps by more than one; (c) so one needs at least as many turns as there are gaps.
+++ Ours
(a) The largest, $n$, lies on the plate. If $n \ge 2$, one that follows in size lies on it, so $n - 1$. If there are more, $n - 2$ or $n$ lies on this one, but $n$ is already below. And so on up to $1$.

(b) A turn reverses the upper part. Inside this part the same pairs lie on each other as before, only upside down. Below it nothing changes. Only at one place, under the turned part, does something new lie on something.

(c) At the end the number of gaps is $0$, and each turn lowers it by at most one.
:::

So far this is as good as with the wrong pairs. The gaps can be seen, they are $0$ only at the goal, and nobody lowers them by more than one at a time. If there were always a turn that closes a gap, one could be careless here too.

:::try trap
Take the stack $4, 2, 1, 3$, from top to bottom. (a) Which turns close a gap? (b) One of them is right and one is a mistake. Which one?
+++ A hint
There are only three turns that change anything: two, three or all four pancakes.
+++ Another hint
Try to do it with as many turns as there are gaps.
+++ Ours
The gaps lie between $4$ and $2$, between $1$ and $3$, and between $3$ and the plate: three gaps.

(a) If one turns over two, one gets $2, 4, 1, 3$, with four gaps. If one turns over three, one gets $1, 2, 4, 3$, with two gaps. If one turns over all four, one gets $3, 1, 2, 4$, with two gaps as well. So two turns look equally good.

(b) From $3, 1, 2, 4$ one turns over three and gets $2, 1, 3, 4$, and then two, and one is done. These are three turns in all, and it cannot be done with fewer, because there are three gaps.

From $1, 2, 4, 3$ no turn closes a gap. The possible turns give $2, 1, 4, 3$ and $4, 2, 1, 3$ and $3, 4, 2, 1$, all with two gaps or more. So here one first has to take a turn that does not look good, and one needs more than two further turns. Three are enough, $1243 \to 3421 \to 4321 \to 1234$. The turn over three pancakes was a mistake, although it looked just as good.
:::

What was different with the numbers? There, too, something was counted: the wrong pairs, or the walls between you and home. There, too, no step lowered this number by more than one. But in a row, and in a ring with a positive sum, there was always a step that lowered it, *in every position that was not the end*. (And two good presses could always be continued by good presses until they met. For the two good turns this is impossible: after one of them there is no good turn any more, and the other one leads somewhere else.) Here is what we have used again and again, for any game.

:::law A measure without traps
There is a goal, and each position has a number, its *measure*, a whole number that is at least $0$. Suppose:

(a) the goal has the measure $0$, and no other position has it;

(b) no step lowers the measure by more than one;

(c) from every position other than the goal, some step lowers the measure.

Then the measure is the smallest number of steps to the goal, and every step that lowers it lies on a shortest way.
:::

:::try measure
Prove it. Then show that nothing works without (c): if (a) and (b) hold and (c) fails somewhere, there is a position from which one cannot reach the goal, or needs more steps than its measure says.
+++ Ours
By (b) one needs at least as many steps as the measure says. By (c) one can go on lowering it until it is $0$, and then one is at the goal, by (a). This takes at most as many steps as the measure, and so exactly as many. So the measure is the distance to the goal. A step that lowers it leads to a position whose distance is smaller by one, so it lies on a shortest way.

Now let (c) fail at the position $P$, which is not the goal. Let $m$ be its measure. Perhaps no way leads from $P$ to the goal. If there is one, its first step leads to a position with the measure $m$ or more. From there one needs at least $m$ steps, by (b). So from $P$ one needs at least $m + 1$.
:::

So a single position without a good step, other than the goal, is enough to make the measure false, and it may stand at the end of a way on which each step looked good.

One might hope for a better measure for the pancakes. There is one that is always right: the true distance. But one has to be able to *see* it. In $2011$ Laurent Bulteau, Guillaume Fertin and Irena Rusu proved that [pancake flipping is hard](https://arxiv.org/abs/1111.0434). In the language of computer science it is NP-hard to find the smallest number of turns for a given stack. If somebody found a method that is quick for all stacks, however high, there would be quick methods for thousands of other problems for which people have looked in vain.

In the game with numbers one can see everything. A press looks good if a number has a minus sign, and one needs no more than this.

But to get done at all is easy.

:::try careless
A cook goes by a fixed rule. They look for the largest pancake that does not yet lie in its right place, turn it to the top if it is not there, and then turn it down to its place. Then comes the next one. (a) Show that they never need more than $2n - 3$ turns for $n \ge 2$ pancakes. (b) How many do they need for $2, 4, 3, 1$? Can you do better?
+++ A hint
How many turns do the last two pancakes need?
+++ Ours
(a) For each of the sizes $n, n - 1, \dots, 3$ they need at most two turns, one up and one down. The pancakes that already lie right at the bottom are not moved any more. That is at most $2(n - 2)$ turns. After that the pancakes $1$ and $2$ lie on top, and they need at most one turn. Together $2n - 3$.

(b) They need five turns, as many as the rule allows for four pancakes:
$$2431 \to 4231 \to 1324 \to 3124 \to 2134 \to 1234 .$$
Three are enough: $2431 \to 3421 \to 4321 \to 1234$. In this way each turn closes a gap. (There are three gaps, between $2$ and $4$, between $3$ and $1$, and between $1$ and the plate.)
:::

# Your turn
@ What is the measure here?

:::try one
**The one that remains.** Five whole numbers with the sum $1$ stand in a ring, at the places $0, 1, 2, 3, 4$. At the end one place has a $1$ and the others have $0$. Why? And how can one say in the beginning *which* place this will be?
+++ A hint
Look for something that a press does not change, or changes only by a multiple of five.
+++ Another hint
Multiply each number by its place.
+++ Ours
The sum $1$ does not change, so the game ends, and in the end five whole numbers that are not negative have the sum $1$. So one of them is $1$ and the others are $0$.

Let $x_i$ be the number at the place $i$, and let
$$M = 0 \cdot x_0 + 1 \cdot x_1 + 2 \cdot x_2 + 3 \cdot x_3 + 4 \cdot x_4 .$$
A press at the place $i$ adds $-2i x_i$ and, from the two neighbours, $(i - 1)x_i + (i + 1)x_i$. This makes $0$. Only at the places $0$ and $4$ is it different. The left neighbour of the place $0$ is the place $4$ and not $-1$, so a press there adds $5x_0$ to $M$. The right neighbour of the place $4$ is the place $0$ and not $5$, so a press there adds $-5x_4$. So the remainder of $M$ after division by $5$ never changes. In the end $M$ is the place of the $1$. So *this place is the remainder of $M$ when it is divided by $5$*.

For $3, -4, 2, 1, -1$ we have $M = -4 + 4 + 3 - 4 = -1$. So the $1$ will stand at the place $4$, the last one.
:::

:::try books
**The shelf.** On a shelf stand books with the numbers $1$ to $n$ in some order. In one step you take out one book and put it in again at any place. What is the smallest number of steps that sorts the shelf? Find a measure, and test it with the three conditions.
+++ A hint
Which books need never be taken out?
+++ Another hint
Look for the largest group of books that already stand in the right order among themselves, with others between them perhaps.
+++ Ours
Let $L$ be the largest number of books that stand in the right order among themselves. They need not be neighbours. The measure is $n - L$.

(a) It is $0$ only if all $n$ books are in order. (b) One step takes out one book, and the others keep their order among themselves. If there are $L'$ books in order after it, then without the moved one at least $L' - 1$ of them were in order before. So $L' - 1 \le L$, and the measure falls by at most one. (c) If the shelf is not sorted, there is a largest group with $L < n$ books in order, and a book that does not belong to it. Take this book out and put it in where it belongs among the books of the group. Now $L + 1$ books are in order.

So $n - L$ is the smallest number of steps. For $5, 1, 2, 3, 4$ it is $1$. And it is never a mistake to take out a book that does not belong to some chosen largest group and to put it in where it belongs among the books of this group.
:::

:::try triangles
**Triangles at a distance.** The plane is covered with equal triangles, as in the piece with the mirrors, and one of them is home. How many triangles are there from which one has to go through exactly $k$ walls to come home?
+++ A hint
How many are there for $k = 1$ and $k = 2$? Which three whole numbers describe a triangle?
+++ Another hint
For a point in the triangle take $a = \lfloor x \rfloor$, $b = \lfloor y \rfloor$, $c = \lfloor z \rfloor$. Which sums $a + b + c$ are possible?
+++ Ours
For $k = 0$ it is one, and for $k \ge 1$ there are $3k$.

A triangle is described by the whole numbers $a, b, c$ between which $x, y, z$ lie: $a < x < a + 1$, and so on. As $x + y + z = 1$, the sum $a + b + c$ is less than $1$ and more than $-2$, so it is $0$ or $-1$. And for each such choice of $a, b, c$ there is exactly one triangle. (For the sum $0$ the points with $x > a$, $y > b$, $z > c$ and $x + y + z = 1$ form a triangle in which $x < a + 1$ and so on holds by itself. For the sum $-1$ take $x < a + 1$, $y < b + 1$, $z < c + 1$ in the same way.) The number of walls between it and home is $|a| + |b| + |c|$, as in the task with the three numbers. This is also the smallest number of walls that one has to go through: only finitely many walls lie anywhere near the two triangles, so this is as in the park. So we count the choices with $|a| + |b| + |c| = k$.

If $k = 2m$ is even, the sum of $a, b, c$ is even too, so it is $0$. The positive ones among them add up to $m$ and the negative ones to $-m$. If one of the numbers is $0$, the others are $m$ and $-m$: six ways. If none is $0$, two have the same sign. There are three ways to choose the third one, two ways for the signs, and $m - 1$ ways to write $m$ as a sum of two positive numbers. Together $6 + 6(m - 1) = 6m = 3k$.

If $k = 2m + 1$ is odd, the sum is $-1$. The positive ones add up to $m$, the negative ones to $-(m + 1)$. For $m = 0$ there are three ways. Let $m \ge 1$. With a $0$ there are six ways. With two negative ones there are $3 \cdot m$ ways, and with two positive ones $3(m - 1)$. Together $6 + 3m + 3m - 3 = 6m + 3 = 3k$.
:::

:::try votes
**Never behind.** Three candidates $A$, $B$ and $C$ get $3$, $2$ and $1$ votes. The votes are counted one after the other, in one of the $60$ possible orders. In how many of these orders is $A$ never behind $B$ and $B$ never behind $C$, at any time?
+++ A hint
Give $A$ two extra votes at the beginning and $B$ one. Then "never behind" becomes "never equal".
+++ Another hint
Now there are walls: $A = B$ and $B = C$. A counting that touches a wall is reflected up to the last moment when it does so. What do you get if you exchange two names in the first part of the counting?
+++ A third hint
Begin with all six ways to give the extra votes $2, 1, 0$ to the three candidates. Count each order with a plus or a minus.
+++ Ours
There are $16$.

With the extra votes $A$ begins with $2$, $B$ with $1$ and $C$ with $0$, and at the end they have $5$, $3$ and $1$. The orders that we look for are those in which $A$ is always ahead of $B$ and $B$ always ahead of $C$. As a vote changes a difference by at most one, somebody who is overtaken is first equal.

Now give the extra votes $2, 1, 0$ to the three candidates in *any* of the six ways, and look at all countings that lead from there to $5, 3, 1$. Count a counting with a plus if the way of giving comes from $(2, 1, 0)$ by an even number of exchanges, and with a minus otherwise. Take a counting in which at some time $A = B$ or $B = C$. Look at the last such moment. Exchange the names of these two candidates in the extra votes and in all votes up to this moment, with the vote that led to it. (Both cannot be true at the same moment. Then all three would have equally many, and since $C$ has $1$ in the end, at most $1$ each. But all three together have $3$ from the beginning, so this would be the beginning itself, and there they are different.) At this moment the two have equally many, so nothing changes from there on. This gives another counting to the same end with the other sign, and its last moment of this kind is the same, with the same two candidates. If one does it again, one has the old counting back. So these countings cancel in pairs.

The others never have $A = B$ or $B = C$. As in the end $5 > 3 > 1$, in them always $A > B > C$, and so they begin with $(2, 1, 0)$ and count with a plus. They are the orders that we look for.

So their number is the sum with signs over the six beginnings. From $(2,1,0)$ to $(5,3,1)$ there are $\frac{6!}{3!\,2!\,1!} = 60$ countings. From $(1,2,0)$ there are $\frac{6!}{4!\,1!\,1!} = 30$, with a minus. From $(2,0,1)$ there are $\frac{6!}{3!\,3!\,0!} = 20$, with a minus. From $(0,2,1)$ there are $\frac{6!}{5!\,1!\,0!} = 6$, with a plus. In the last two ways $C$ would begin with $2$, more than it has in the end, so there is none. Together $60 - 30 - 20 + 6 = 16$.
:::

This way of counting, with two candidates, is a well-known proof of [the theorem on votes](A:comb.count.ballot). (There $A$ has to be strictly ahead after each vote. So the first vote must be for $A$. It takes the place of the extra vote, and one reflects the countings of all other votes.) With many candidates, and for walks in other rooms between mirrors, it is told in a [paper by David Grabiner](https://arxiv.org/abs/math/0011218).

## Still open

**Pancakes.** Let $f(n)$ be the smallest number of turns that is enough for every stack of $n$ pancakes. The [exact numbers](https://oeis.org/A058986) are known up to $n = 19$: for $19$ pancakes $22$ turns are enough, and for some stacks they are necessary. For large $n$ nobody knows how fast exactly $f(n)$ grows. Bill Gates and Christos Papadimitriou showed in $1979$ that $\frac53(n + 1)$ turns are enough. The best published bound is about $\frac{18}{11} n$. One preprint claims $\frac85 n$, and [another one, of December 2026](https://arxiv.org/abs/2612.29200), that about $\frac43 n$ turns are enough. On the other side there are stacks that need about $\frac{15}{14} n$ turns, and a further preprint claims $\frac{13}{12} n$. In between lies what is not known.

:::answer 3
**When is every step that looks good a good one?** Somebody shows you a new game and a rule for good steps. What do you test first?
:::

:::ours
Suppose that there is a finite list of what is still wrong, and that it is empty at the goal and nowhere else. A good step crosses out one thing. The others stay, or each of them is replaced by its mirror image, and nothing is added. No step at all lowers the number of things by more than one. If in addition some good step is possible as long as anything is wrong, then every way of good steps has the same length, and no way is shorter.

For the numbers in a row the list consisted of pairs, for a ring with a positive sum of families of pairs, in the park and between the mirrors of the walls that separate us from home. The walls were straight. Therefore, in the park, one of the walls round our own room separates us from home as long as we are not in the room that is home. Mirrors give even more. There the goal is home with its edge, and for each point outside this region some wall of home separates the point from home. So one needs to know only the walls of home, and the signs of a few numbers replace the map.

If one cannot find the list, one can test two first steps. Suppose that in every position any two good steps can be continued by good steps until they meet, after equally many steps, and that at the goal no good step is possible. If then one way of good steps reaches the goal, every way of good steps from the same beginning reaches it, after equally many steps. This does not say that other steps cannot be faster. For that one still needs a measure. And whether any way of good steps comes to an end is another question. On a picture with three arms three fractions decide whether every play from whole numbers does.

It goes wrong where a position has no good step although it is not the goal. One such position is enough, and the steps before it do not give a warning.
:::
