title: Every two agree
question: What stops local choices from agreeing everywhere?
design: sheaves
needs: shares and averages, proof by induction; angles and turns; the rotations of a cube in one place
colour: #8f1d6b
form: chapters

# Three reports
@ Can three reports be right in pairs and wrong together?

In a window across the street are three lamps, $A$, $B$ and $C$. Each evening each of them is on or off. Three neighbours keep a record, but each can see only two of the lamps.

The first sees $A$ and $B$ and says: every evening exactly one of the two was on, each on half of the evenings. The second sees $B$ and $C$ and says the same about these. The third sees $A$ and $C$ and says the same about these.

:::piece evenings
:::

*Try to find eight evenings that fit all three reports.* Press a lamp to switch it.

Every two of the reports go well together. The first and the second both know the lamp $B$, and both say that it was on half of the time. Nobody can be caught in a lie by comparing two reports.

:::try three
Show that the three reports cannot all be true, not even for a single evening.
+++ Ours
On one evening $A$ and $B$ are different, and $B$ and $C$ are different. There are only two states, on and off. So $A$ and $C$ are both the contrary of $B$, and they are the same. But the third report says that they are different.
:::

So agreement in pairs was not enough. Is it enough for two reports? That is, if two reports say the same about what they both see, is there always a list of evenings that fits both?

:::law Two reports
Let one table have a row for each of $N$ evenings and columns for some things, and let another table have $N$ rows and columns for some things. Suppose that each combination of values in the common columns occurs equally often in both tables. Then there is a table with $N$ rows and all the columns from which one gets both tables, up to the order of the rows, by leaving out columns.
:::

:::try join
Prove it.
+++ A hint
Sort the rows of both tables by what stands in the common columns.
+++ Ours
Take one combination of values in the common columns. It occurs in equally many rows of both tables. So pair these rows, one from the first table with one from the second, in any way. Do this for each combination. Each pair gives one row of the large table, for the two agree in the common columns. There are $N$ pairs, and leaving out columns gives back what we started with.
:::

Look at the words "in any way". The large table is there, but it is not determined. Two reports leave freedom, and with this freedom one could go on to a third report. Here the trouble begins: the third report does not accept every choice.

How far from the truth are our three neighbours? For two lamps let their *difference* be the share of the evenings on which exactly one of them is on.

:::try budget
Show that for three lamps the three differences add up to at most $2$, whatever happens in the window. Show also that none of them is greater than the sum of the other two.
+++ A hint
Look at one evening. How many of the three pairs can be different?
+++ Ours
On one evening either all three lamps are in the same state, and no pair is different, or one of them is in another state than the other two, and exactly two pairs are different. So the number of different pairs is $0$ or $2$. On average it is at most $2$.

If on one evening $A$ and $C$ are different, then $B$ is different from one of them. So each evening that counts for $A$ and $C$ counts for $A$ and $B$ or for $B$ and $C$.
:::

The neighbours claimed $1 + 1 + 1 = 3$. That is too much by a whole unit. So the contradiction has a size, and the size belongs to no single report.

:::try build
Now let each lamp be on for half of the time, and let $x$, $y$ and $z$ be three fractions from $0$ to $1$ with $x + y + z \le 2$, none greater than the sum of the other two. Show that there is a window with $x$ as the difference of $A$ and $B$, $y$ of $B$ and $C$, and $z$ of $A$ and $C$.
+++ A hint
There are four kinds of evenings: all three alike, or $A$ alone is different, or $B$ alone, or $C$ alone. What shares must they have?
+++ Ours
Let $a$ be the share of the evenings on which $A$ alone is different, and $b$, $c$ in the same way. Then we need $a + b = x$, $b + c = y$ and $a + c = z$. So
$$a = \tfrac12(x + z - y), \quad b = \tfrac12(x + y - z), \quad c = \tfrac12(y + z - x) .$$
None of them is negative. The share of the evenings on which all are alike is $1 - \frac12(x + y + z)$, and it is not negative either.

Divide each of the four kinds into two halves, and in the one half switch every lamp to the contrary of what it is in the other. Then each lamp is on for half of the time, and the differences have not changed.
:::

So for three such lamps we know exactly when reports in pairs fit together. There is a condition that each pair does not see, and there is no other condition.

:::read R:dev.top.sheaves.nerve.impossible-triangle | A triangle of wood of which each corner can be built
:::

:::answer 0
A first answer, however rough. **What stops local choices from agreeing everywhere?** Who has made the mistake, if every two agree?
:::

# One more report
@ For which patterns is it enough to compare in pairs?

If there are only two lamps in each report, and the reports form a chain, $AB$, $BC$, $CD$, nothing can go wrong. Join the first two, then join the result with the third. In a ring, $AB$, $BC$, $CA$, something can. So it depends on the pattern: on *who sees what*, and not on what is seen.

:::piece pattern
:::

*Each region is a report, and the points in it are the things that it knows.* Press a report. It can be taken away if everything that it shares with the others is seen by a single one of them. We call such a report an *ear*. In which patterns can you take away everything but one?

:::law Ears
Let reports be given that agree in pairs, all with the same number of evenings. Suppose that one can take away ears, one after the other, until only one report is left. Then there is one table that fits all reports.
:::

:::try ears
Prove it.
+++ A hint
Put the reports back in the reverse order.
+++ Ours
We put the reports back, the last one that was left first, and after each step we have one table $T$ that fits all reports put back so far. At the beginning $T$ is the last report.

Let $R$ be the next one. When it was taken away it was an ear. So there is a report $S$ among those already put back that sees everything that $R$ shares with any of them. So the columns that $R$ has in common with $T$ are columns of $S$. There $T$ says the same as $S$, for it fits $S$. And $S$ says the same as $R$, since they agree in pairs. So $T$ and $R$ agree in their common columns. By the law on two reports they can be joined.
:::

:::try cure
Six things stand in a circle, numbered from $1$ to $6$. Three reports see $123$, $345$ and $561$. Find reports that agree in pairs and do not fit together. Then add a fourth report on $135$. Show that now agreement in pairs is always enough. What has the fourth report done?
+++ A hint
For the first part let the things $2$, $4$ and $6$ be lamps that are always off.
+++ Ours
Let $2$, $4$, $6$ be always off, and let $1$, $3$, $5$ play the part of $A$, $B$, $C$. The three reports say that $1$ and $3$ always differ, $3$ and $5$ always differ, $5$ and $1$ always differ, each on half of the time. Two reports share only one thing, and they agree on it. But no evening fits.

With $135$ added, the report $123$ shares the things $1$ and $3$ with the others, and $135$ sees both. So it is an ear. The same is true for the other two. So they can be taken away, and only $135$ is left.

The fourth report has not repaired anything. In the bad example nobody can write it, as it would have to agree with each of the other three. *The contradiction was there before, but no pair could see it. Now one pair can.*
:::

So more reports can make a pattern safe. What counts is that a single report sees everything that one report shares with all the others, and that this is so again and again, until one report is left.

:::try chains
Let things stand in a row, and let each report see a piece of the row without gaps. Show that agreement in pairs is always enough.
+++ A hint
Look at the report that begins farthest to the right.
+++ Ours
If a report begins farthest to the right, say at the place $l$, then every other report that shares something with it begins at $l$ or before. So what the two share begins at $l$ and ends somewhere. Of these shared pieces, which all begin at $l$, one contains all others. The report to which it belongs sees everything that our report shares with any other one. So our report is an ear. (If it shares nothing with anybody, it is one too.) Take it away. The others are again pieces of the row.
:::

One could think now that only rings are dangerous, that is, a walk from report to report that comes back. But the thing can be hidden better.

:::try hidden
Let there be $k \ge 4$ lamps, and for each lamp a report that sees all lamps *but this one*. So every two lamps are seen together by somebody. Find reports that agree in pairs and do not fit together.
+++ A hint
Let each report say: of the lamps that I see, an even number is on. How often must each combination occur so that two reports agree?
+++ Another hint
Let $S$ be the number of all lamps that are on. What do two reports say about $S$?
+++ Ours
Let each report say: an even number of my $k - 1$ lamps is on, and all combinations with an even number occur equally often. If one leaves out one more of the lamps, then all combinations of the other $k - 2$ occur equally often, for the lamp that one has left out is determined by them. So every two reports agree.

Suppose that there is an evening that fits all. Of the lamps without the lamp $i$ an even number is on. So the lamp $i$ is on exactly if the number of all lamps that are on is odd. This is so for each $i$. So all lamps are in the same state. But each report sees at least three lamps, and says that on some evenings two of them are on and the others are off. So no list of evenings fits.
:::

Nikolai Vorob'ev [determined in 1962](https://doi.org/10.1137/1107014) for which patterns agreement in pairs is always enough for shares of this kind. Twenty years later Catriel Beeri, Ronald Fagin, David Maier and Mihalis Yannakakis did it for the tables of a database. As one sees today, both found the same patterns: exactly those from which one can take away ears until one report is left.

# Ridges on a finger
@ What can one learn about the middle by walking round the rim?

Look at the tip of one of your fingers. The ridges run side by side, and near each point the picture is simple: parallel lines. But usually there are a few places where it is not.

At a *loop* the ridges come in, bend round, and go back on the side from which they came. At a *triangle* three bundles of ridges meet. Everybody can see that these places are special. But what exactly is wrong there?

:::piece ridges
:::

*Walk once round and watch the direction of the ridge under your feet.* It turns little by little. When you are back, it must be the direction from which you began. How often has it turned?

Here is the point. A ridge has no arrow. It is the same ridge after a half turn. So when one comes back, the direction need not have made whole turns. It has made a whole number of *half turns*. We count them as positive if the direction turns in the same sense in which we walk, and call the result the *number* of the walk.

:::try half
Find the number for a walk round a loop, round a triangle, and round the middle of ridges that run in circles.
+++ A hint
For the circles the ridge is always at a right angle to the direction to the middle.
+++ Ours
*Circles.* The direction to the middle makes one whole turn, and the ridge turns with it. That is two half turns, so the number is $2$.

*Loop.* Let the ridges come from below and go back down. Above the end of the loop they run from left to right, and at the two sides up and down. Below the end, inside of the loop, they also run up and down. If we walk from the right side over the top to the left, the direction goes from upright over level to upright, a half turn in the sense of our walk. On the way back below nothing changes. So the number is $1$.

*Triangle.* The picture looks the same after a third of a turn, so each third of the way adds the same. Begin on the right, where a ridge points to the middle, $30$ degrees above level. At the top the ridges run level. On the way they only become flatter and never stand upright. So on this way, over $60$ degrees, the direction has turned back by $30$ degrees. The picture is also the same in a mirror, so on the next $60$ degrees it turns back by $30$ more. There again a ridge points to the middle. So in a third of the way it turns back by $60$ degrees. Three times this is a half turn backwards. So the number is $-1$.
:::

:::law What the rim knows
Let a region without holes be covered with ridges that run smoothly, except at finitely many points inside. Then the number of the walk round the rim is the sum of the numbers of the walks round the single points.
:::

:::try add
Prove it.
+++ A hint
Cut the region into pieces. What happens on a cut if one walks round both pieces?
+++ Another hint
Show first that a piece without a special point has the number $0$.
+++ Ours
Cut the region into pieces and walk round each of them, always in the same sense. Each cut is walked twice, once there and once back. What the direction turns on the one way it turns back on the other. So the numbers of the pieces add up to the number of the rim.

Now cut so that each special point lies inside of a piece of its own, and the rest is divided into pieces so small that in each of them all ridges differ in direction by less than, say, $10$ degrees. This is possible as the ridges run smoothly there. On a walk round such a small piece the direction never leaves these $10$ degrees. So it cannot make a half turn, and the number is $0$. What remains are the walks round the special points.
:::

On the pad of a finger the ridges run level at the bottom, along the crease, and like an arch along the sides and the top. So it is, more or less, for nearly everybody, whatever happens in the middle.

:::try finger
What is the number of the walk round such a rim? What follows for the numbers of loops and triangles on a finger?
+++ A hint
There are fingers on which the ridges are just arches, one above the other, with no special point at all.
+++ Ours
For a finger with nothing but arches the number is $0$, by the law. The ridges along the rim run in the same way on all these fingers. So the number of the rim is always $0$.

A loop counts $1$ and a triangle $-1$. Ridges in circles count $2$, so as much as two loops. So on each finger on which there is nothing else there are as many triangles as loops, if one counts circles as two loops. Whoever finds two loops can look for the two triangles. They must be there, perhaps far out at the side.
:::

Lionel Penrose, who studied hands as a doctor, saw that one can count like this on the whole palm. There each finger adds something at the rim. His son Roger, the mathematician, wrote [an essay on it](https://doi.org/10.1111/j.1469-1809.1979.tb00677.x).

Now to our question. Suppose that each ridge is to get an arrow, so that near each point all arrows run the same way. Near each point that is easy, and there are exactly two ways.

:::try arrow
Show that one cannot put arrows on the ridges round a loop such that neighbouring arrows always run the same way. For which walks can one do it?
+++ Ours
Put an arrow at the beginning of the walk, and take it along, so that it always runs like the arrows near it. There is never a choice. It turns with the ridge. If the number of the walk is $w$, the arrow comes back turned by $w$ half turns. For a loop this is one half turn. So it comes back against the arrow from which it began.

So it is possible along a walk exactly if its number is even. For circles it is possible, round a loop or a triangle it is not.
:::

There is no ridge on which one could not put an arrow, and no two neighbours that could not agree. What cannot be done is to come back. It is as with the lamps: a condition on the whole walk, which nobody on the way can see.

:::read R:dev.top.sheaves.exact.around-the-lamp | Three friends who measure a direction, and a whole turn too much
:::

:::answer 1
Answer again. **What stops local choices from agreeing everywhere?** What do the three lamps and the ridges round a loop have in common?
:::

# A cube on a board
@ How can something come back changed if each step was harmless?

Put a cube on a square of an endless board. Its faces are as large as the squares. Tip it over an edge onto the next square, again and again. It never slides and never turns on the spot.

:::piece roll
:::

*Walk round and come back to the square from which you began.* Does the cube lie as before?

If you go one square to the right and back, it does. Each step can be undone. But go round a corner where four squares meet: right, up, left, down. On each step the cube has done nothing but what it had to do. And it comes back turned.

:::try corner
What has happened to the cube after the four steps round a corner of the board? How often must one go round until it lies as before?
+++ A hint
One corner of the cube stays all the time at the same point of the board.
+++ Ours
The corner of the cube that stands on the point where the four squares meet does not move in any of the four steps. At this corner of the cube three faces meet. At each step the next of these three faces comes to lie on the board. After three steps one would have gone through all three. After four steps one is one face further.

So the cube has made a third of a turn about the axis through this corner and the opposite one. After three rounds it lies as before.
:::

A cube can lie on a square in $24$ ways: $6$ faces can be below, and then there are $4$ directions.

:::try twelve
In how many ways can the cube lie when it comes back to its first square?
+++ A hint
A cube has four long diagonals. What does a step do with them?
+++ Another hint
After each round trip the number of steps is even.
+++ Ours
Each rotation of the cube rearranges its four long diagonals, and [different rotations give different rearrangements](A:grp.zoo.s4-cube). There are $24$ of both, so each rearrangement occurs exactly once.

A step is a quarter turn about a level axis, if one forgets that the cube moves on. It takes the four diagonals round in a ring of four. That is an odd rearrangement: it can be made from three exchanges. On a round trip one goes as often to the right as to the left and as often up as down, so the number of steps is even. So the rearrangement is even, and there are $12$ even ones.

All twelve occur. The third of a turn about a corner leaves one diagonal where it is and takes the other three round. One can choose which corner of the cube is the fixed one: in the first square the cube stands on four corners, and they belong to the four different diagonals. So one gets the rings of three for each choice of three diagonals, in both senses. These are $8$. With the cube as it was there are $9$. Two different ones, one after the other, give also exchanges of two pairs, for example the ring $1 \to 2 \to 3 \to 1$ and then $1 \to 2 \to 4 \to 1$. There are $3$ of these, and all are alike. That makes $12$.
:::

Here nobody compares reports. But it is the same question. Suppose that we want to write on each square how the cube will lie there, so that neighbouring squares fit together by one step. For two squares one can do it. For a row too. Around a single corner it is over.

Is this always so with solids that roll?

:::try solids
On a board of triangles, six round each point, roll a solid whose faces are equal triangles: a tetrahedron, where three faces meet at each corner, an octahedron, where four meet, or an icosahedron, where five meet. How does each of them come back if one goes round a point of the board?
+++ Ours
As with the cube one corner stays at the point, and at each step the next of the faces at this corner comes to lie on the board. There are six steps.

With the octahedron six steps are once round its corner and two faces more. So it comes back after a half turn about the axis through this corner. With the icosahedron it is once round and one face more, a fifth of a turn. With the tetrahedron six steps are exactly twice round. It comes back as it was.
:::

:::try home
Show that a tetrahedron always comes back as it was, on whatever way it has rolled. So one can print on the board, once and for all, which corner of the tetrahedron will stand where.
+++ A hint
Give the points of the board names of two digits, each digit $0$ or $1$, such that the three corners of each triangle have three different names.
+++ Another hint
In a pattern of parallelograms each point has two whole numbers as its address. Look at whether they are even or odd.
+++ Ours
Divide the board into parallelograms, each of two triangles. So each point has an address of two whole numbers $(a, b)$, and the triangles have the corners $(a, b), (a + 1, b), (a, b + 1)$ or $(a + 1, b + 1), (a + 1, b), (a, b + 1)$. For each point note only whether $a$ and $b$ are even or odd. So there are four names, and the three corners of each triangle have different ones.

Put the tetrahedron on a triangle and give each of its corners the name of the point on which it stands. The corner on top gets the fourth name. Now it is tipped over an edge. Two corners stay, and the corner on top comes to the new point. This is the point opposite the old third corner $r$, seen across the edge from $p$ to $q$, so it is $p + q - r$. Its name belongs neither to $p$ nor to $q$, as the three corners of the new triangle have different names. And it is not the name of $r$: the difference between $p + q - r$ and $r$ is $p + q - 2r$, which is $p + q$ up to even numbers, and $p$ and $q$ have different names. So it is the fourth name, the one of the corner on top.

So after each step each corner stands on a point with its own name. When the tetrahedron comes back to its first triangle, each corner stands where it stood.
:::

So it is the corners that decide. If nothing happens round each single corner, nothing happens on the whole board, for the board has no holes. A round trip can be pulled together over one point of the board after the other, and each time nothing changes.

# Everybody at the same time
@ Can a choice that exists be found without anybody who sees the whole?

Up to now there was an obstacle: no common choice existed. Now there will be one. But nobody sees the whole, and all have to choose at the same time.

Many people sit round a large table. Each is to choose a colour, and nobody may have the colour of a neighbour. Three colours are always enough. If one person went round and told everybody what to do, it would be easy. But nobody goes round. Each can only speak with the two neighbours, in rounds, and all follow the same rule.

:::try same
Suppose that all are in the same state at the beginning, and no one may toss a coin. Show that no rule leads to the goal, however many rounds there are.
+++ Ours
In the first round all say the same and hear the same. So all are again in the same state, and so on. In the end all have the same colour.
:::

So there must be something that makes them different. Let each have a number, no two the same, as telephones have numbers. Nothing is known about who sits where. Then the numbers themselves are a colouring, only with far too many colours. Can one have fewer, and quickly?

:::piece names
:::

*Press "One round" and look for the rule.* Each person looks only at their own number and at that of the next person in the direction of the arrow, both written in base two.

:::law Compare with the next one
Let all numbers be written in base two, with the places counted from the right, beginning with $0$. Each person looks for the first place $i$ from the right at which their own number differs from that of the next person. Let $b$ be their own digit there. The new number is $2i + b$. If neighbours had different numbers before, they have different numbers afterwards.
:::

:::try differ
Prove it. Then show that no number is greater than $2k - 1$ afterwards if all numbers had at most $k$ digits before.
+++ A hint
What would have to be true if the new numbers of two neighbours were the same?
+++ Ours
Let Vera sit before Tom. From $2i + b$ one can read off both $i$ and $b$. So if their new numbers were the same, both have found the same place $i$, and both have the same digit $b$ there. But Vera has found the place $i$ because her digit there differs from Tom's. That is a contradiction.

With $k$ digits the places are $0, \dots, k - 1$. So the new number is at most $2(k - 1) + 1$.
:::

:::try rounds
How many rounds does it take until all numbers are smaller than $6$, if at the beginning they are smaller than $10^{80}$? (That is about the number of atoms that we can see in the world.)
+++ A hint
A number below $10^{80}$ has at most $266$ digits in base two.
+++ Ours
After the first round all numbers are at most $2 \cdot 266 - 1 = 531$, so they have at most $10$ digits. After the second they are at most $19$, with at most $5$ digits. After the third at most $9$, with $4$ digits. After the fourth at most $7$, with $3$ digits. After the fifth at most $5$.

So *five* rounds are enough. From here on it does not become better: with three digits one can again get all numbers from $0$ to $5$.
:::

This is called [deterministic coin tossing](https://doi.org/10.1016/S0019-9958(86)80023-7), by Richard Cole and Uzi Vishkin. If all numbers have at most $k$ digits, then after one round all are smaller than $2k$. There is hardly anything that shrinks as fast.

:::try last
Now there are six colours, $0$ to $5$. Get from them to three, in three more rounds.
+++ A hint
Let all with the colour $5$ choose a new one at the same time. Why do they not get in each other's way?
+++ Ours
In the first of these rounds everybody with the colour $5$ takes a colour among $0$, $1$, $2$ that neither neighbour has. As there are only two neighbours, one is free. Two people who choose at the same time both had the colour $5$, so they are not neighbours. So the colouring remains right. In the next round those with the colour $4$ do the same, then those with the colour $3$.
:::

So eight rounds are enough for a table with as many people as there are atoms. Each needs to know only what stands up to eight seats away. With two colours it is quite different.

:::try two
Let the number $n$ of people be even, so that two colours are enough. Show that there is no rule with which everybody finds their colour after $r$ rounds, if $2r + 4 \le n$.
+++ A hint
After $r$ rounds a person knows only what stands up to $r$ seats away. For which tables would two colours never do, whatever the rule?
+++ Another hint
Take a smaller table, with an odd number of people. What does a person there see, and could they see the same at the large table?
+++ Ours
Suppose that there is such a rule. Put $2r + 3$ people with different numbers round a small table, and let each use the rule. A person sees $r$ seats to each side, so $2r + 1$ different people.

Take two neighbours at the small table. Together they see $2r + 2$ people in a row, all different. Such a row can also stand at a large table with $n \ge 2r + 4$ people, with others on the remaining seats. There the rule is right, and the two neighbours get different colours. But they see the same at both tables. So they also get different colours at the small one.

So the small table has two colours that take turns all the way round. But it has an odd number of seats, and that is impossible.

So with two colours everybody has to see the whole table, or all seats but one.
:::

Three colours or two: both choices exist, and both can be checked by looking at neighbours. But the first can be *found* nearby, and the second cannot. The third colour is a reserve. Wherever two pieces of a colouring do not fit together, one can hide the mistake in it. With two colours the mistake can only be pushed on, all round the table.

:::read R:dev.top.sheaves.partition.everybody-gives-way | With real numbers everybody can give way a little
:::

:::answer 2
Answer a third time. **What stops local choices from agreeing everywhere?** What is the difference between "there is none" and "nobody can find it nearby"?
:::

# A look around
@ Is there a rule that needs no more than a fixed number of seats?

Five rounds, then three. For larger numbers it would be six rounds, or seven, though the numbers would have to be monstrous. Could a cleverer rule do with the same number of rounds always, however large the numbers are?

Let us forget the rounds. Whatever is said in $r$ rounds, in the end each person knows at most the numbers up to $r$ seats away on both sides. That is a window of $k = 2r + 1$ numbers. The rule is a function that gives a colour to each window. And it has to give different colours to windows that are shifted by one seat.

:::piece pairs
:::

*Windows of two.* A cell stands for two neighbours $x < y$. Press it to change its colour. The cells $(x, y)$ and $(y, z)$ must have different colours, for these are windows that follow each other. Up to which number do two colours suffice?

To show that something is *not* possible we may make it easy for the rule. We only ask it to work where the numbers increase from seat to seat. The table shall have more people than the window, so that such a row can stand somewhere at it.

:::law One seat fewer
Let a rule with $c$ colours give different colours to $(x_1, \dots, x_k)$ and $(x_2, \dots, x_{k+1})$ whenever $x_1 < x_2 < \dots < x_{k+1}$ are whole numbers from $1$ to $N$, where $k \ge 2$. Then there is a rule with $2^c$ colours that does the same with windows of $k - 1$ numbers.
:::

:::try shorter
Prove it.
+++ A hint
Somebody who sees only $x_1, \dots, x_{k-1}$ does not know the next number. But they can think of all numbers that it could be.
+++ Another hint
Let the new colour be a *set* of old colours.
+++ Ours
Let $f$ be the old rule. Let $g(x_1, \dots, x_{k-1})$ be the set of all colours $f(x_1, \dots, x_{k-1}, t)$, where $t$ runs through the numbers from $x_{k-1} + 1$ to $N$. There are $2^c$ sets of colours.

Suppose that $g(x_1, \dots, x_{k-1}) = g(x_2, \dots, x_k)$ for some $x_1 < \dots < x_k$. The colour $f(x_1, \dots, x_k)$ belongs to the first set, so also to the second. So there is a $t > x_k$ with $f(x_2, \dots, x_k, t) = f(x_1, \dots, x_k)$. But these are windows that follow each other, and $f$ gives them different colours. So the two sets are different.
:::

:::try tower
Let a rule with three colours work with windows of $k$ numbers from $1$ to $N$. Which bound for $N$ do you find, for $k = 1, 2, 3, 4$? What does this say about a rule for all numbers?
+++ A hint
What does a rule have to do with windows of one number?
+++ Ours
With windows of one number the colours of $x$ and $y$ must differ for all $x < y$. So one needs as many colours as numbers, and $N \le 3$.

For $k = 2$ we get from the rule another one with $2^3 = 8$ colours and windows of one number. So $N \le 8$. For $k = 3$ it is $N \le 2^8 = 256$, and for $k = 4$ it is $N \le 2^{256}$, a number with $78$ digits. In general it is a tower of twos with a three on top, and for each $k$ it is finite. So no rule with a fixed window works for all numbers.
:::

So for numbers up to $10^{80}$, which has $81$ digits, one needs windows of at least five at every table with five people or more, and so at least two rounds. We have found a way with eight. And no fixed number of rounds is enough for all tables and all numbers. But what a comfort: our eight rounds are enough for all numbers below $2^{2^{127}}$, and a greater one nobody could write down digit by digit.

Nathan Linial [found this in 1987](https://doi.org/10.1137/0221015). It is a statement of a new kind about local and global. The common choice exists. Each can check it by looking left and right. Yet to make it one has to know something from ever farther away. And the proof is not a walk round the table. It is a game with sets of possibilities.

:::try small
Show that for $k = 2$ the bound is exact: with $c$ colours there is a rule for the pairs $x < y$ of the numbers from $1$ to $2^c$ such that $(x, y)$ and $(y, z)$ always have different colours.
+++ A hint
You have seen this rule already, or nearly.
+++ Ours
Write $x - 1$ and $y - 1$ in base two with $c$ digits. Let the colour of $(x, y)$ be the first place from the left at which they differ. As $x < y$, there $x - 1$ has the digit $0$ and $y - 1$ the digit $1$. If $(y, z)$ had the same colour, then at this place $y - 1$ would have the digit $0$. That is a contradiction. There are $c$ places, so $c$ colours. In particular, two colours suffice for the numbers up to $4$.
:::

# Your turn
@ Who sees enough?

Four problems, about a ball, a team of guards, a strange table and a family of clocks.

:::try ball
**A hairy ball.** Cover a ball with ridges that run smoothly except at finitely many points. Show that the numbers of these points add up to $4$, whatever the pattern is. (So a ball that has only loops and triangles has four loops more than triangles.)
+++ A hint
Find one pattern for which you can count. Then lay two patterns on the same ball and watch the angle *between* them.
+++ Another hint
The sum of the numbers that belong to the angle can be calculated on a small circle that has all special points on one side and none on the other.
+++ Ours
One pattern is easy: ridges along the circles of latitude. There are two special points, the poles, and round each of them the ridges run in circles. So the sum is $2 + 2 = 4$.

Now let any second pattern be given. At each point that is special for neither let $\varphi$ be the angle from the first ridge to the second one, seen from outside. It is determined up to half turns. So on each closed walk it turns by a whole number of half turns. Round a point this is the number of the second pattern minus the number of the first, for near a point one can measure both directions against one fixed direction.

Choose a small disc that contains no special point of either pattern. Its rim is at the same time the rim of the rest of the ball, which is a region without holes that contains all special points. As in the law on the rim, the walk round this rim gives for the angle the sum of all differences. But seen from the small disc it gives $0$. So the sums for both patterns are the same.
:::

:::try guards
**Guards.** Round the table, where nobody has the colour of a neighbour and there are three colours, some people are to be chosen as guards: no two guards sit next to each other, and everybody who is not a guard has a guard as a neighbour. Find a rule with three rounds. Conversely, show that from guards one gets three colours in a few rounds.
+++ Ours
In the first round all with the colour $0$ become guards. In the second everybody with the colour $1$ becomes a guard who has no guard as a neighbour, in the third those with the colour $2$. In one round no two neighbours become guards, as they have different colours. Whoever does not become a guard had a guard as a neighbour at that moment.

Conversely, let guards be given. Between two guards that follow each other there sit one or two people: not none, and among three the one in the middle would have no guard as a neighbour. Let the guards take the colour $0$. Of the others, those who have a guard as the next person in the direction of the arrow take $1$, and the rest take $2$. If two sit between two guards, the first one has the colour $2$ and the second one $1$. So neighbours have different colours.
:::

:::try latin
**A strange table.** Four people each know a number, $0$ or $1$. For every two people there is a report on how often which pair of numbers occurs. Let each number be $1$ half of the time, and let every two people have different numbers on a share $d$ of the evenings, the same $d$ for all six pairs. Show that $d \le \frac23$, and that $d = \frac23$ is possible. Compare this with what you find for three people.
+++ A hint
On one evening, how many of the six pairs can be different?
+++ Ours
If on an evening $m$ of the four have a $1$, then $m(4 - m)$ pairs are different. That is $0$, $3$ or $4$. So on average at most $4$ of the $6$ pairs are different, and $6d \le 4$.

If each of the six ways to give a $1$ to exactly two people occurs equally often, each has a $1$ half of the time, and every evening $4$ pairs are different. By symmetry each pair is different on $\frac46$ of the evenings.

For three people the bound is $3d \le 2$, so also $\frac23$. The fourth person has made nothing worse. With five people it is $6$ of $10$ pairs, so $\frac35$.
:::

:::try clocks
**Clocks.** In each town of a country hangs a clock that may show a wrong hour. On each road between two towns stands a sign: by how many hours the clock at the one end is ahead of the clock at the other. The roads are such that every round trip can be put together from trips round triangles of towns. What does one have to check so that there are hours for all clocks that fit all signs? How many solutions are there then, if one can get from each town to each other one?
+++ A hint
Choose the hour in one town, and carry it along the roads.
+++ Ours
One has to check only the triangles: if one adds the signs on a trip round a triangle, minus signs for roads in the other direction, the sum must be $0$ up to multiples of $12$. This is necessary, as on a round trip one comes back to the same clock.

It is sufficient. Choose any hour in one town, and carry it along the roads to every town that one can reach. (If some cannot be reached, begin there again.) If two ways lead to the same town, the one there and the other back is a round trip. Its sum is put together from the sums of triangles, so it is $0$. So both ways bring the same hour. Each sign is fulfilled, for one can carry the hour over this road last.

There are $12$ solutions, for the hour in the first town can be chosen and then everything is determined. If the sum is not $0$ on some triangle, there is none.
:::

## Still open

At the round table the last months have brought a surprise. Suppose that the neighbours may send each other not only words but particles in a quantum state. Does this help to find three colours? In August 2026 six researchers [showed](https://arxiv.org/abs/2608.11720) that it does not if the people have no numbers and the rule must *never* fail: then the number of rounds has to grow in proportion to the table. In September three researchers, two of them from the first group, [announced](https://arxiv.org/abs/2609.26788) that it does if the rule may fail with a very small chance. Then a fixed number of rounds is enough for tables of every size. Without quanta this is impossible, even with coins, as Moni Naor showed in 1991.

What is still open concerns other networks than a ring. Let everybody have up to $d$ neighbours, and let there be $d + 1$ colours. So there is always one left. How many rounds does one need? For numbers of a given size, in October 2026 a way was [announced](https://arxiv.org/abs/2610.16575) that needs at most about $\sqrt d$, apart from a small part like the one at the table. In December others [showed](https://arxiv.org/abs/2612.21181) that it cannot be done with less than about $\frac{\log d}{\log \log d}$. Before that one did not even know whether the number of rounds has to grow with $d$ at all. Between the two there is still a wide gap.

:::answer 3
**What stops local choices from agreeing everywhere?** Answer for the last time. What does one have to look at, if looking at pairs is not enough?
:::

:::ours
**Our answer.** Two that agree can always be joined. But the joint may be made in many ways, and a third may demand one in particular. So the trouble comes when one returns to something already decided, having gone round.

Then there is a quantity that nobody on the way can see: the sum of the differences, the number of half turns, the third of a turn of the cube. If one bends the ridges a little in one place, the number of half turns does not change. The mistake can be pushed on but not removed. So it has a size and no place. Where one can take a region apart into small pieces, one has to check only round the single points or triangles. And where the reports can be taken away one after the other, each time one whose common part with all the rest is seen by a single other report, there is nothing to check but the pairs.

But not every obstacle is a walk. Reports that see all lamps but one can be impossible together, though every two of them agree and every two lamps are seen by somebody. And at the round table the common choice exists, and still no fixed look around is enough to make it for all tables and all numbers, because the rule would have to be prepared for too many possibilities.

So local choices fail to agree for two quite different reasons. Either the whole has a property that no part has. Or there is a whole, but the parts do not know which one they belong to.
:::

:::found
- Three reports that agree in pairs and are wrong together, and exactly when three such reports fit
- Patterns of reports that are safe, and why one more report can make a pattern safe
- As many triangles as loops on a finger whose rim runs like an arch
- A cube that comes back in twelve ways, and a tetrahedron that always comes back as it was
- Three colours for a table of $10^{80}$ people in eight rounds, and why with two colours one has to see almost the whole table
- Why no fixed number of rounds is enough for all tables and all numbers
:::
