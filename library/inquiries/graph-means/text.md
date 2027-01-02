title: Four cubes
question: What is a graph?
design: graph-means
needs: sets, maps between finite sets, induction, probability of independent coin throws
colour: #236245
form: chapters

# Four cubes
@ What does one have to know about a cube?

Here are four cubes. Each of their faces is red, blue, green or white. This is what is on opposite faces:

- First cube: blue and green, white and white, red and white.
- Second cube: blue and green, red and white, red and red.
- Third cube: blue and white, blue and green, red and white.
- Fourth cube: red and red, blue and white, red and green.

*Stack the cubes into a tower, so that on each of its four sides all four colours are seen.*

A cube can stand in $24$ ways. So there are $24^4 = 331\,776$ towers. If one does not count turning the whole tower or standing it on its head, $41\,472$ remain. In the years around $1967$ twelve million boxes with such cubes were sold, and most of the buyers probably gave up.

Let us first ask what matters in a cube. In a tower one sees two pairs of opposite faces of each cube, front and back, left and right. The third pair is hidden.

:::try cube
Suppose that on the front of a cube there is green and on the back blue, and you would like to have them the other way round. Can you exchange them without changing the left and the right side? What does this mean for the puzzle?
+++ A hint
About which line can one turn a cube?
+++ Ours
Turn the cube by $180^\circ$ about the line from left to right. Front and back change places, as well as top and bottom. Left and right stay where they are. So it does not matter *which* of the two colours is in front. One only has to decide for each cube which pair goes front and back, and which pair goes left and right.
:::

So a cube is just three pairs of colours. Let us draw it: four points for the four colours, and for each pair of opposite faces a line between its two colours. If both faces have the same colour, the line is a loop from a point back to itself. At each line we write the number of its cube. That makes twelve lines on four points.

:::piece cubes
:::

*Look for the front and the back first: take one line of each cube.* Press a line to take it, and press again for left and right.

:::try condition
Choose one line of each cube for front and back. What must these four lines look like, so that the cubes can be turned to show all four colours in front and all four behind?
+++ A hint
How often does each colour occur on the front and the back together?
+++ Another hint
If at each point there are exactly two ends of lines, what figures do the lines make? How can one walk along them?
+++ Ours
In front each colour occurs once, and behind, too. So at each of the four points there must be *exactly two ends* of lines. (A loop has both its ends at the same point.)

This is enough. Lines with two ends at each point fall into closed rings, where a loop is a ring, too, and so are two lines between the same points. Walk along each ring in one direction and turn each cube so that one walks from its front colour to its back colour. Then one leaves each point once and arrives there once. So each colour is once in front and once behind.
:::

:::try solve
Solve the puzzle. You need two choices of four lines with this property, one for front and back and one for left and right, and no line may be used in both.
+++ A hint
Take for the one choice a ring through all four colours.
+++ Another hint
There are only three choices with two ends at each point.
+++ Ours
Front and back: blue and green from the first cube, red and white from the second, blue and white from the third, red and green from the fourth. This is a ring, green, blue, white, red and back to green.

Left and right: white and white from the first cube, blue and green from the second, blue and green from the third, red and red from the fourth. Here we have two loops and a ring of two lines.

The only other choice of four lines with two ends at each point takes red and white, blue and green, blue and white, red and green, in the order of the cubes. It is a ring, too, but it shares lines with both. So there is *one* solution, up to turning.
:::

The puzzle was hard because a cube shows so much. In the drawing all that does not matter has disappeared: the third dimension, left and right, up and down. Points and lines are left. We call this a *graph*. In what follows two points are joined by at most one line, and there are no loops. So a graph says for any two different points whether they are joined or not, and it says [nothing else](A:comb.walks.maps).

:::answer 0
Say it roughly. **What is a graph?** What has to be forgotten so that one appears?
:::

# Somebody came twice
@ Which graphs can time draw?

Yesterday a book disappeared from a small library. Seven people were there during the day. Each of them says: "I came once, stayed for a while, and left." They all remember whom they met.

- Ada met Cora, Dora, Emil and Finn.
- Ben met Dora, Finn and Gina.
- Cora met Ada, Finn and Gina.
- Dora met Ada, Ben, Emil and Gina.
- Emil met Ada, Dora and Finn.
- Finn met Ada, Ben, Cora, Emil and Gina.
- Gina met Ben, Cora, Dora and Finn.

These statements fit together: if one says that they met the other, the other says so, too. And yet *somebody came twice*. Who?

:::piece library
:::

*Give each person a time.* The drawing shows which meetings are right, which are missing, and which are too many.

A meeting means that two stretches of time overlap. So the seven people are the points of a graph, and the question is whether this graph can come from stretches of time.

:::try fourring
Take four people who meet *in a ring*: the first meets the second, the second the third, the third the fourth, the fourth the first, and nobody else. Show that this is impossible if everybody came only once. What about a longer ring?
+++ A hint
Who of them leaves first?
+++ Another hint
Look at the moment in which the first of them leaves. Which of the others are in the room?
+++ Ours
Let $x$ be the one who leaves first. Everybody who met $x$ was there at the moment in which $x$ left: they had come before, and they had not yet gone. So *any two people whom $x$ met have met each other*. In a ring of four or more people, $x$ has two neighbours, and they did not meet. So there is no such ring.
:::

Now we can find the one who came twice.

:::try who
Find rings in the statements. Who came twice?
+++ A hint
Ada, Dora, Ben and Finn. Who of them met whom?
+++ Another hint
In each ring without other meetings there is somebody who came twice. Find three rings.
+++ Ours
Ada, Dora, Ben, Finn is a ring: Ada did not meet Ben, and Dora did not meet Finn. So one of these four came twice.

Dora, Emil, Finn, Gina is a ring: Dora did not meet Finn, and Emil did not meet Gina.

Ada, Cora, Gina, Dora is a ring: Ada did not meet Gina, and Cora did not meet Dora.

Only *Dora* is in all three. And it can have been like this: Dora came in the morning, when Gina and then Ben were there, and she came again in the evening to Ada and Emil.
:::

If a graph comes from stretches of time, then it has no ring of four or more points without a shortcut. Is the reverse true?

:::try star
Here is a graph without any ring. Ben, Cora and Dora have each met Ada. Besides, Ben has met Emil, Cora has met Finn, and Dora has met Gina. Nobody else has met. Can everybody have come only once?
+++ A hint
Emil, Finn and Gina did not meet. So one of them was there between the other two.
+++ Ours
No. Emil, Finn and Gina have three separate stretches of time. One of them lies between the other two. Let it be Finn, with Emil before him and Gina after him. Emil met Ben, Ben met Ada, Ada met Dora, and Dora met Gina. So from Emil to Gina there was always at least one of these five in the room. So Finn must have met one of the three, Ben, Ada or Dora. But he met only Cora. If Emil or Gina is the one in the middle, it is the same with other names.
:::

Time has only one direction to go on, and three long arms need more room than that. Cornelis Lekkerkerker and Johan Boland proved in 1962 that there are no other obstacles than these two. A graph comes from stretches of time exactly if it has no ring of four or more points without a shortcut, and no three points of which any two are joined by a path that stays away from the third one and from all its neighbours.

The argument with the one who leaves first can do more.

:::try seats
In the library each visitor needs a seat of their own from coming to leaving. The librarian knows that there were never more than $k$ people there at the same time. Show that $k$ seats are enough, even if nobody changes seats. And why does a graph alone show how large $k$ is?
+++ A hint
Give the seats in the order of arrival.
+++ Another hint
Suppose that any two of some people have met. Were they all there at one moment?
+++ Ours
Whoever arrives finds at most $k - 1$ others in the room, so a seat is free.

If any two of some people have met, look at the one of them who left first. At this moment all the others were there. So they were all there *at the same time*. So $k$ is the size of the largest group in which everybody met everybody, and this can be read from the graph.
:::

# A map for a tower
@ What does a puzzle look like from above?

Three pegs stand in a row. On the first one lie $n$ discs, the largest at the bottom and each on a larger one. One may move the top disc of a peg to another peg, but never a larger disc onto a smaller one. The whole tower shall go to the third peg.

Everybody who tries this soon loses the way. So let us draw a map. Each *position* of the discs becomes a point, and two positions are joined if one move leads from one to the other.

:::try positions
How many positions are there? How many moves are possible in each?
+++ A hint
Where can each disc be? If you know for each disc on which peg it is, do you know the position?
+++ Another hint
Compare the top discs of the three pegs.
+++ Ours
On each peg the order of the discs is fixed by their sizes. So a position is a list of $n$ pegs, one for each disc, and there are $3^n$ positions.

The smallest disc can always go to two other pegs. Of the other two pegs one has the smaller top disc, or is the only one that is not empty. This disc can move to the other peg, and no other move is possible between these two. So there are three moves, except if both are empty. Then all discs are on one peg, and there are only two moves.
:::

So at nearly each point there are three lines. But what does the whole look like?

:::try build
You have the map for $n$ discs. How do you get the map for $n + 1$ discs, with a new largest disc below?
+++ A hint
Let the largest disc stay where it is. What can the others do?
+++ Another hint
When can the largest disc move?
+++ Ours
As long as the largest disc stays on one peg, the others can move as if it were not there. So there are three *copies* of the old map, one for each peg of the largest disc.

The largest disc can only move from one peg to another if all others are on the third one. So between any two copies there is exactly *one* line. It joins corners of the two copies, where a corner is a position with all smaller discs on one peg.
:::

:::piece tower
:::

*Move the discs, and watch the point on the map.* Then take more discs.

One sees at once what was hidden in the puzzle. The map is a triangle made of three triangles, each of which is made of three triangles.

:::try shortest
How many moves does one need to take the tower of $n$ discs from one corner to another?
+++ A hint
How does one get from one copy to another?
+++ Another hint
Let $w_n$ be the number. Walk along the edge of the triangle.
+++ Ours
The way must leave the copy in which it begins, and it can do so only at its other corners. Going straight to the copy of the goal, it crosses the first copy from corner to corner, then the joining line, and then it crosses the last copy from corner to corner: $2w_n + 1$ moves. Going through the third copy, one would have to cross three copies, and this is longer. So $w_{n+1} = 2w_n + 1$ with $w_1 = 1$. This gives $w_n = 2^n - 1$.
:::

With $64$ discs and one move in each second this takes more than five hundred thousand million years. But the map can do more than this one question.

:::try everywhere
Show that one can begin with the tower on the first peg, visit *every* position exactly once, and end with the tower on the third peg.
+++ A hint
Suppose you can do it with $n$ discs, from any corner to any other one.
+++ Ours
With one disc it is easy: go by way of the second peg. Suppose that in the map for $n$ discs one can go from any corner to any other one and visit all points. In the larger map we visit the copies in the order first, second, third. In the first copy we start at the outer corner and end at the corner from which the line to the second copy starts. We arrive at a corner of the second copy and must leave it by another corner, and the same with the third one. In each copy the two corners are different. So all points are visited, in $3^{n+1} - 1$ moves.
:::

:::try neighbours
A stricter rule: discs may move only between *neighbouring* pegs, so never directly from the first to the third. What does the map look like now? How long is the way from the first to the third peg?
+++ A hint
How many moves are possible in each position now?
+++ Another hint
Which lines of the old map disappear? Draw it for one disc and for two.
+++ Ours
For one disc the map is a path with three points: first, second, third peg. For $n + 1$ discs there are again three copies of the map for $n$ discs. The largest disc moves between the first and the second peg if all others are on the third, and between the second and the third peg if all others are on the first. So the first copy and the second one are joined at the ends that belong to the third peg, and the second and the third copy at the ends that belong to the first. Since each copy is a path from *all on the first* to *all on the third*, the whole is a single path again.

So the map is one long path through all $3^n$ positions. There is no choice any more, and the way takes $3^n - 1$ moves. Nobody can lose the way, except by turning back.
:::

Here a strict rule makes the puzzle easier and the way longer.

:::read R:dev.comb.graphs.connected.every-point | Every point from every point
What it means that one can go everywhere, seen in three ways, and four knights that want to change places.
:::

# How many friends
@ What do numbers tell about a graph?

In a village everybody is asked how many of the others they know. Knowing is mutual. The answers are a list of numbers. What can one learn from such a list?

[The sum of all the numbers is twice the number of acquaintances](A:comb.count.handshake), since each acquaintance is counted at both ends. So an odd number of odd numbers is a mistake.

:::try equal
Show that in every group of two or more people two of them have the same number of friends in the group.
+++ A hint
Which numbers are possible? Can all of them occur at once?
+++ Ours
With $n$ people only the $n$ numbers $0, 1, \dots, n - 1$ are possible. If all answers were different, each of these numbers would occur. So there would be somebody who knows nobody and somebody who knows all others, also the first one. That is impossible.
:::

:::try couples
Five couples meet for dinner. Some shake hands, but nobody with their own partner. Afterwards the host asks the other nine people how many hands they have shaken, and gets nine *different* answers. How many hands has the host's partner shaken?
+++ A hint
The answers are $0, 1, \dots, 8$. Who is the partner of the person with the answer $8$?
+++ Another hint
Send this couple home. What does everybody else have now?
+++ Ours
Whoever said $8$ has shaken hands with everybody except their own partner. So everybody else has shaken at least one hand, and the one with $0$ must be the partner. Send these two home. Each of the others has lost exactly one handshake, the one with the person who said $8$. Now four couples are left, with the answers $0, 1, \dots, 6$, and the same argument works again. So the couples are $8$ and $0$, $7$ and $1$, $6$ and $2$, $5$ and $3$. What is left are the host and a person with the answer $4$. So the host's partner has shaken $4$ hands, and the host, too.
:::

Now a strange thing that many people feel, and that is true. Your friends have more friends than you.

:::try paradox
For each person take the average number of friends of their friends. Everybody has at least one friend. Show that the average of these numbers over all people is at least the average number of friends.
+++ A hint
Write it as a sum over all lines. What does the line between $x$ and $y$ contribute?
+++ Another hint
For positive numbers $\frac ab + \frac ba \ge 2$.
+++ Ours
Let $d(x)$ be the number of friends of $x$. Add up $\frac1{d(x)}\sum d(y)$ over all $x$, where $y$ runs through the friends of $x$. Each line between $x$ and $y$ occurs twice and contributes $\frac{d(y)}{d(x)} + \frac{d(x)}{d(y)} \ge 2$. So the sum is at least twice the number of lines, and that is the sum of all $d(x)$. Divide by the number of people.

There is equality only if any two friends have equally many friends.
:::

This is not about you. People with many friends occur in many lists. Whoever asks a *friend* does not ask just anybody. Scott Feld [described this in 1991](https://en.wikipedia.org/wiki/Friendship_paradox), and it is of use: to slow down a disease with little vaccine, one asks people at random to name a friend, and vaccinates the friend.

And when does a list of numbers belong to any graph at all? Take $5, 5, 4, 3, 2, 1$. The sum is $20$, so it is even. Nothing seems to be wrong.

:::piece lists
:::

*Change the numbers, and see whether a graph exists.*

:::try greedy
Here is a method. Take the person with the largest number $d$, and make them friends with the $d$ people who have the next largest numbers. Strike out this person, and lower the numbers of the new friends by $1$. Go on. Show that this never goes wrong: if there is a graph for the list, then there is also one in which the first person is joined to exactly these $d$ people.
+++ A hint
Suppose that in some graph the first person $x$ is joined to $z$ and not to $y$, though $y$ has at least as large a number as $z$.
+++ Another hint
Find a fourth person $w$, who is a friend of $y$ and not of $z$. Then exchange two lines.
+++ Ours
Let $x$ be joined to $z$ and not to $y$, with $d(y) \ge d(z)$. Among the friends of $z$ there is $x$, who is no friend of $y$. So $y$, who has at least as many friends, must have a friend $w$ who is not a friend of $z$, and $w \ne z$. Take away the lines $xz$ and $yw$, and draw the lines $xy$ and $zw$. Nobody's number has changed, and $x$ has one more friend among those with the largest numbers. After finitely many exchanges $x$ has the friends that the method demands.
:::

For $5, 5, 4, 3, 2, 1$ the method gives $4, 3, 2, 1, 0$. Now the largest number is $4$, and there are four others, but one of them has to have $0$. So there is no such graph. Václav Havel, in 1955, and Louis Hakimi found this method independently.

:::law Lists of friends
Let $d_1 \ge d_2 \ge \dots \ge d_n \ge 0$ be whole numbers with $n \ge 2$ and $d_1 \le n - 1$. There is a graph with these numbers of neighbours if and only if there is one for the list that one gets by striking out $d_1$ and lowering the next $d_1$ numbers by $1$.
:::

The same list can belong to [quite different graphs](A:comb.graphs.false-degrees). So numbers tell something, but they do not tell the graph.

:::answer 1
**What is a graph?** You have used people, cubes and positions of discs as points. What were the lines each time? What could you learn without knowing what the points were?
:::

# Made by coins
@ What does a graph without any plan look like?

Take $n$ points, and throw a coin for any two of them. If it shows heads, draw a line. So each graph on these points is equally likely. What will you get?

:::piece coins
:::

*Throw the coins, first with few points and then with many.*

:::try common
Let $n$ be large. How likely is it that two given points have no common neighbour? Show that the probability that *any* two points have a common neighbour tends to $1$.
+++ A hint
For two given points, each of the other $n - 2$ points is a common neighbour with the probability $\frac14$.
+++ Another hint
There are fewer than $n^2$ pairs. Add up the probabilities of all misfortunes.
+++ Ours
For a given pair the probability is $\left(\frac34\right)^{n-2}$. There are $\frac{n(n-1)}2$ pairs. So the probability that some pair has no common neighbour is at most $\frac{n(n-1)}2\left(\frac34\right)^{n-2}$. The power falls much faster than $n^2$ grows. For $n = 100$ this is already less than $10^{-8}$.
:::

So coins make graphs in which everybody is within two steps of everybody. No plan is needed for this. It is *avoiding* it that needs a plan.

With the same calculation one sees more. Let $A$ and $B$ be two separate groups of together $k$ points. For large $n$ there will almost surely be a point that is joined to everybody in $A$ and to nobody in $B$, whichever groups of this size one chooses.

What if the number of points is infinite? Take the points $0, 1, 2, 3, \dots$ and throw a coin for any two.

:::try extension
Show that with probability $1$ the following holds. For *any* two separate finite groups $A$ and $B$ there is a point outside them that is joined to all in $A$ and to none in $B$.
+++ A hint
Fix $A$ and $B$ with together $k$ points. What is the probability that one given point outside does it?
+++ Another hint
How many pairs of finite groups are there?
+++ Ours
One given point does it with the probability $2^{-k}$. Infinitely many points try, independently of each other. That all fail has a probability of at most $(1 - 2^{-k})^m$ for every $m$, so it is $0$. There are only countably many pairs of finite groups. Countably many events of probability $0$ together still have the probability $0$.
:::

And now throw all the coins *again*. You get another graph. How different will it be?

:::try backforth
Two graphs, each with countably many points, both have the property from the last task. Show that one can match their points so that joined points go to joined points and points that are not joined go to points that are not joined.
+++ A hint
Match the points one after the other. Suppose that finitely many are matched, and now comes the next point of the first graph.
+++ Another hint
How do you make sure that no point of the second graph is forgotten?
+++ Ours
Suppose finitely many points are matched correctly, and $x$ is the next point of the first graph. Let $A$ be the partners of those who are joined to $x$, and $B$ the partners of those who are not. In the second graph there is a point $y$ outside, joined to all in $A$ and to none in $B$. Match $x$ with $y$. This is correct again.

Then take the first point of the *second* graph that is still without a partner, and find one for it in the first graph in the same way. Go on in turn. Every point of both graphs has its turn. In the end all are matched.
:::

:::law The graph of the coins
Throw a fair coin for any two of countably infinitely many points. With probability $1$ one always gets the same graph, up to the names of the points.
:::

Chance, used infinitely often, leaves nothing to chance. With finitely many points nearly every throw gives a new graph, and with infinitely many there is only one. The library has [this theorem and more about this graph](A:logic.models.random-graph). One can even write it down without a coin.

:::try binary
Join two whole numbers $x < y$ if the digit for $2^x$ in the binary notation of $y$ is a $1$. Which numbers are joined to $5$? Show that this is the graph of the coins.
+++ A hint
$5 = 2^0 + 2^2$. And which larger numbers are joined to $5$?
+++ Another hint
Given $A$ and $B$, write down a number whose digits are as you need them.
+++ Ours
$5$ is joined to $0$ and $2$, and to all larger numbers that have a $1$ at the place for $2^5$, such as $32$ and $37$.

Given $A$ and $B$, let $M$ be larger than all numbers in $A$ and $B$, and $y = 2^M + \sum_{a \in A}2^a$. Then $y$ is larger than all of them. It is joined to all in $A$ and to none in $B$. So the property holds, and there is only one such graph.
:::

# The cards
@ Can one see the whole in its parts?

A graph with $n$ points is given. For each point a photograph is taken of the graph *without this point* and without the lines that end there. No names are on the photographs. One gets $n$ cards, in no order. Is it possible to find the graph again from its cards?

:::piece cards
:::

*Here are the cards of a graph with five points. Draw lines until your graph has the same cards.*

:::try twopoints
What about graphs with two points?
+++ Ours
There are two, one with the line and one without it. The cards are in both cases two single points. So here it is *not* possible.
:::

So from now on let there be at least three points.

:::try lines
How many lines does the graph have? Find the number from the cards. How many lines ended at the point that is missing on a given card?
+++ A hint
On how many cards is a given line to be seen?
+++ Ours
A line is missing only on the two cards of its ends. So it is on $n - 2$ cards. Add up the lines of all cards and divide by $n - 2$. This gives the number $m$ of lines. If a card has $c$ lines, then $m - c$ lines ended at the missing point.
:::

:::try regular
At each point of the graph there are equally many lines. Show that a single card is now enough to find the graph, if one knows all cards so as to be sure of this fact.
+++ A hint
Which points on the card have lost a neighbour?
+++ Ours
From the cards we know that at each point there were $d$ lines. On one card, some points have only $d - 1$ lines. These are the neighbours of the missing point. Put a new point there and join it to exactly these.
:::

:::try whole
Can one see from the cards whether the graph is connected, that is, whether one can go from each point to each other one?
+++ A hint
Take a connected graph. Is there always a point that one can take away without cutting it into pieces? Are there two?
+++ Another hint
Take a point that is as far as possible from a given point.
+++ Ours
Let the graph be connected, and let $y$ be a point as far as possible from a point $x$. A shortest way from $x$ to any other point does not pass through $y$, since what lies behind $y$ on it would be still further. So without $y$ the graph is still connected. Now take a point $z$ as far as possible from $y$. In the same way the graph without $z$ is connected. So at least *two* cards are connected.

If the graph is not connected and has at least three points, then at most *one* card is connected: one must take away a piece that is a single point, and there must be only one other piece. This other piece has at least two points. So counting the connected cards gives the answer.
:::

In the same way one can count on the cards how often any smaller figure occurs in the graph, for example triangles. If the figure has $k < n$ points, each copy of it is on exactly $n - k$ cards.

:::law What cards tell
Let $G$ be a graph with $n \ge 3$ points. Its cards determine the number of lines, the list of the numbers of neighbours, for each graph $H$ with fewer than $n$ points how often $H$ occurs in $G$, and whether $G$ is connected.
:::

But do they determine $G$ itself? Nobody knows. Paul Kelly published the first results on this question in 1957, and Stanisław Ulam made it widely known in 1960. Nobody has found two different graphs with the same cards and at least three points, and nobody has proved that there are none.

:::answer 2
**What is a graph?** When do you call two drawings the same graph? What did the coins and the cards have to do with this?
:::

# Lost in a ring
@ What can one find out from inside?

Somebody stands in a building that consists of halls and corridors. All halls look alike. The person can count the corridors that leave a hall, can walk, and has nothing to mark the walls with. Can this person find out what the building looks like?

:::try inside
Every hall has exactly two corridors. Is the building a ring of six halls, a ring of three, or one of a thousand? Can the person find out by walking?
+++ A hint
What does one see on a walk, in each of these buildings?
+++ Ours
In each hall one sees two corridors, whatever one does. So a walk of any length looks the same in all of these buildings. No walk can tell a ring of three halls from a ring of a thousand.
:::

Let us make this stronger. We let *all* points of a graph look around at the same time and tell each other what they see. In the first round, each point says how many neighbours it has. In each further round, each point hears what its neighbours said in the round before, and it gives itself a new name made from its own old name and the list of these names.

:::piece rounds
:::

*Let the points talk.* Points with the same name have the same colour.

:::try talk
If two graphs are the same up to the names of their points, then after each round the same names occur equally often in both. How can one use this? Find two different graphs for which it does not help.
+++ A hint
If all points have equally many neighbours, what do they have to tell?
+++ Ours
If after some round the lists of names are different, then the graphs are different. This is a quick test, and for most graphs it is enough. But if in both graphs each point has the same number $d$ of neighbours, all say the same in each round, for ever. So a ring of six points and two rings of three points can't be told apart. One is connected, and the other one isn't, and *no point notices it*.
:::

This is no game. Computers in a net are in the same situation.

:::try chief
Six computers are joined in a ring. They are built alike, run the same program and start at the same moment. They shall choose a chief: in the end exactly one of them shall say "I am it". Show that no program can do this without chance. How do coins help?
+++ A hint
What do the computers have in common after the first step? And after the second?
+++ Ours
At the beginning all are in the same state. If all are in the same state, they all send the same messages to the left and to the right, so they all receive the same, and the next state is again the same for all. So at each moment either all say "I am it" or nobody does.

With coins each one can throw a long random number. Then they pass the numbers round, and the one with the largest number is the chief. If two have the same largest number, they throw again. With probability $1$ this comes to an end.
:::

What saves the situation is that something is *not symmetric*. A graph in which each point can be told from each other by the lines alone needs no coins.

:::try asymmetric
Find a graph with six points in which no two points play the same part: the only way to match it with itself is to leave every point where it is.
+++ A hint
Begin with a path of five points, and add one point that destroys the symmetry.
+++ Ours
Take a path $a, b, c, d, e$ and a point $f$ that is joined to $c$ and $d$. The points $a$ and $e$ have one neighbour each. The neighbour of $a$ is $b$, with two neighbours, and that of $e$ is $d$, with three. So $a$ and $e$ play different parts. So $b$ and $d$ stay, as the neighbours of $a$ and $e$. Of the remaining points $c$ has three neighbours and $f$ has two. So all points stay where they are.

With two, three, four or five points there is no such graph.
:::

If one makes a large graph with coins, it is nearly always like this. And the infinite graph of the coins is the opposite. Any two of its points can be exchanged by a matching of the graph with itself.

Is there a quick method that tells for *any* two graphs whether they are the same? It would only have to find a matching, or show that there is none. But $n$ points can be matched in $n!$ ways. László Babai [announced in 2015](https://en.wikipedia.org/wiki/Graph_isomorphism_problem) a method that is much faster than all earlier ones. A flaw was found by Harald Helfgott in January 2017, and repaired within days. Whether there is a method whose time grows only like a power of $n$ is not known.

:::read R:dev.comb.graphs.maps.same-graph | When are two graphs the same?
Matchings of the points, and for which numbers of points a graph can look like its own missing lines.
:::

# Your turn
@ What are the points, and what are the lines?

Four problems. In each of them, decide first what shall be a point and what shall be a line.

:::try dominoes
**Dominoes.** A box has $28$ dominoes, one for each pair of numbers from $0$ to $6$, including the doubles. Can all of them be laid in one closed ring, so that neighbouring halves show the same number? Can it be done with the dominoes from $0$ to $5$ alone, and how many of these must be left out?
+++ A hint
Let the seven numbers be the points. What is a domino? What is a ring of dominoes?
+++ Another hint
[A connected graph has a closed walk that uses every line exactly once if and only if each point has an even number of lines](A:comb.graphs.eulerian).
+++ Ours
The dominoes that are no doubles are the lines between any two of the seven points. A ring of dominoes is a closed walk along all lines. At each point there are $6$ lines, an even number. So there is such a walk, and the doubles are put in where their number comes by.

With the numbers from $0$ to $5$ there are $5$ lines at each of the six points. At each point at least one domino must be left out, and a domino serves two points. So at least $3$ must be left out, and $3$ are enough: without $01$, $23$ and $45$ there are $4$ lines at each point, and the graph is still connected.
:::

:::try oneway
**One-way streets.** In a town one can drive from everywhere to everywhere. Now every street shall become a one-way street. When can this be done so that one can still drive from everywhere to everywhere?
+++ A hint
Which kind of street makes it impossible?
+++ Another hint
Begin with a ring of streets. Then add more of the town, in such a way that it stays right.
+++ Ours
If there is a street without which the town falls into two parts, it is impossible. One can cross this bridge in one direction only, and does not come back.

If there is no such street, it can be done. We may suppose that there are at least two crossings. Start with one crossing. Suppose that a part $T$ of the crossings can already be reached from each other along one-way streets, and $T$ is not everything. Then a street leads from a crossing $x$ in $T$ to a crossing $y$ outside. This street is no bridge, so there is another way from $y$ back to $T$. Follow it until it first meets $T$, and make the street and this way one-way in the direction of driving. From $T$ one now gets to all the new crossings, and from these to $T$. So $T$ has grown. In the end it contains all crossings, and the streets that are left may be directed as one likes. Herbert Robbins published this in 1939.
:::

:::try ranking
**The tournament.** In a tournament everybody has played against everybody once, and there was no draw. Show that all players can stand in a line so that each has beaten the next one. Is this line a fair order?
+++ A hint
Let all but one already stand in line. Where does the last one fit?
+++ Ours
Let the others stand in line, each having beaten the next, and let $x$ come. If $x$ has beaten the first one, $x$ goes to the front. If not, look for the last player in the line from the front such that this one and all before have beaten $x$. Put $x$ behind this player. Either $x$ is now at the end, or $x$ has beaten the next one.

It is not a fair order in general. If Ada has beaten Ben, Ben has beaten Cora, and Cora has beaten Ada, each of the three can be first.
:::

:::try four
**Among any four.** In a company, among any four people there is one who knows the other three. Knowing is mutual. Show that all people, with at most three exceptions, know everybody.
+++ A hint
Draw a line between two people who do *not* know each other.
+++ Another hint
What does the condition say about the lines among four points? Can two lines have no end in common?
+++ Ours
In the graph of *not* knowing, among any four points one has no line to the other three. So two lines always have a common end: otherwise their four ends would break the rule. Three lines with one common end are also impossible, since their four ends would break it. What can the lines be? None, one line, two lines with a common end, or three lines of which any two have a common end. Since not all three have the same one, they are a triangle. In each case the lines touch at most three points. Everybody else knows everybody.
:::

## Still open

**The cards.** Whether a graph with at least three points can always be found again from its cards is open. Brendan McKay has checked [all graphs with at most $13$ points](https://mathworld.wolfram.com/GraphReconstructionConjecture.html) by computer. It has been proved for trees, by Kelly in 1957, for graphs that are not connected, and for graphs in which all points have equally many lines. In 2025 [a preprint](https://arxiv.org/abs/2504.02353) proved it for the graphs of our library, those that come from stretches of time. Graphs in which each line may have a direction can have the same cards and be different.

**More pegs.** With four pegs the tower can be moved much faster than with three. Thierry Bousch proved in 2014 that a method known since 1941 is [the best one for four pegs](https://en.wikipedia.org/wiki/Tower_of_Hanoi). For five pegs and more [the same is believed](https://arxiv.org/abs/2605.20243), and only special cases are proved.

:::answer 3
**What is a graph?** Answer for the last time. What does it keep of a situation, and what does it forget? What does one gain by that?
:::

:::ours
**Our answer.** A graph is a set of points, together with the information for any two of them whether they are joined. Joined means something else each time: they met, one move leads from one to the other, they know each other, a coin has fallen on heads. The graph does not know it.

That is its use. Who forgets the cubes, the library and the pegs sees a ring where there was confusion. What one finds about the graph is then true of everything that gives this graph.

Two graphs are the same if their points can be matched so that lines go to lines and missing lines to missing lines. This is easy to say, and not easy to decide. The numbers of neighbours do not decide it, and the points themselves, looking around, may not notice whether they are in one ring or in two. Whether the cards decide it, nobody knows. And infinitely many coins always make the same graph.
:::

:::found
- Four cubes that become twelve lines on four points
- The one who leaves first, and how one catches somebody who came twice
- A puzzle whose map is a triangle made of triangles, and a rule that makes it a single path
- Why your friends have more friends than you, and when a list of numbers belongs to a graph
- One graph that infinitely many coins always make
- What cards without names tell, and what they may not tell
- Computers that can't choose a chief without a coin
:::
