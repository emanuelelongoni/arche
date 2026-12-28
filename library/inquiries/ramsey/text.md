title: No draw
question: Which order can nobody avoid?
design: ramsey
needs: how to follow a proof, induction, choosing k things out of n; remainders in the fourth chapter
colour: #a8260f
form: chapters

# Six points
@ Can you keep two colours from making a triangle?

Put six points on a sheet of paper. Two people sit at it, one with a red pen and one with a blue pen. In turn they join two points that are not joined yet, each in their own colour. Whoever first completes a triangle in their own colour has lost. Only triangles whose corners are three of the six points count.

There are fifteen lines to draw. Can the game end in a draw, with all fifteen lines on the paper and no triangle of one colour?

:::piece six
:::

*Try it with five points first, and then with six.* You hold both pens, so nobody disturbs you.

With five points it can be done. With six you will always lose, with one pen or with the other. It is not that you play badly. There are $2^{15} = 32768$ ways to colour the fifteen lines, and not one of them is a draw.

The game is called Sim. Gustavus Simmons introduced it in 1969. We shall not ask how to win it, but why somebody must.

:::try six
Why is there always a triangle of one colour among six points? You need not look at many cases. Look at one point.
+++ A hint
Five lines leave this point, in two colours. What can you say about their number in each colour?
+++ Another hint
Three of the five lines have the same colour, say red. Now look at the three points at their other ends, and at the lines between *these*.
+++ Ours
Of the five lines at a point $a$ at least three have the same colour, because twice two is only four. Let the lines from $a$ to $b$, $c$ and $d$ be red. If one of the three lines between $b$, $c$ and $d$ is red, it makes a red triangle with $a$. If none of them is red, then $b$, $c$ and $d$ form a blue triangle.
:::

It is the same with people. Of any two people, either they know each other or they do not. Say *friends* and *strangers*, and draw a red line for friends and a blue one for strangers. So among any six people there are three friends or three strangers. Nobody has arranged it, and nobody can prevent it.

:::answer 0
Some order comes in by itself, whatever one does. **Which order can nobody avoid?** Say what you believe now. What else might be certain, if there are more points, more colours, or other things than points?
:::

## What was used

Two things, and we shall use hardly anything else.

:::law The crowded box
If more than $m \cdot c$ things have $c$ colours, then more than $m$ of them have the same colour.
:::

If each colour had at most $m$ things, there would be at most $m\cdot c$ in all. That is the whole proof.

The second thing is a move. *Choose one. Among the others, keep those that stand to it in the same way. Go on among these.* The chosen point $a$ is then done with. It is joined to all who remain by the same colour, and one does not have to think of it any more.

## The same party, seen from the corners

Our proof finds one triangle. If you have filled the picture several times, you may have noticed that there never was just one.

:::try angles
Show that among six points there are always at least *two* triangles of one colour. Do not look for the triangles. Count corners where two colours meet.
+++ A hint
Call a corner of a triangle *mixed* if its two sides have different colours. How many mixed corners has a triangle of one colour? How many has any other triangle?
+++ Another hint
Now count the mixed corners at one point. If $r$ red and $b$ blue lines leave it, with $r + b = 5$, how many are there? At most how many?
+++ Ours
A triangle of one colour has no mixed corner. Every other triangle has two sides of one colour and one of the other, and so exactly two mixed corners.

At a point with $r$ red and $b$ blue lines there are $r \cdot b$ mixed corners. With $r + b = 5$ this is at most $2 \cdot 3 = 6$. So at all six points together there are at most $36$, and so at most $18$ triangles with two colours. But six points have $20$ triangles. So at least two of them have one colour.
:::

:::try five
What does the same count say about five points? Show that every draw with five points is the same picture: a red ring through all five points, and a blue ring through all five.
+++ A hint
Five points have ten triangles. How many mixed corners does one need for a draw, and how many can there be at one point?
+++ Ours
In a draw each of the ten triangles has two mixed corners, so there are $20$. At a point with four lines there are at most $2 \cdot 2 = 4$, and $5 \cdot 4 = 20$. So at *every* point two lines are red and two are blue. If one follows the red lines, one walks in a ring. A ring has at least three points. So a smaller ring would leave out one or two points, and these could not form another. So the red lines are one ring through all five points, and the blue ones are too. Draw the red ring as a pentagon, and the blue one is the star in it.
:::

So with five points disorder is possible in just one way, and with six it is over. The pentagon with its star will be met once more, where nobody has drawn it.

The proof has not told us everything. It says neither where the triangle is, nor which colour it has. That is no accident. If all lines are red, there is no blue triangle, however many points there are. *Nobody can promise you the colour.* One can only promise that there is one.

# Two wishes
@ What if three is not enough?

Now we want more: four friends or four strangers. How many people must come? For three it is six. For four one might guess eight.

:::try tables
Invite nine people so that no four of them are all friends and no four are all strangers. How many people can you invite in this way if the number is not four but $k$?
+++ A hint
Let them sit at tables. All who sit at one table are friends.
+++ Ours
Three tables with three friends each, and people at different tables are strangers. Four friends would not fit at one table. Among four people two sit at the same table, so four are never all strangers.

With $k$ in place of $4$: take $k - 1$ tables with $k - 1$ people each. So $(k-1)^2$ people are not enough.
:::

So eight are too few, and nine too. Are ten enough? Let us try the old move. One person has nine others around, and at least five of them stand to this person in the same way. Say they are friends. Among these five we need three friends, who make four with the first person. If there are none, we need four strangers.

That is a new question. *How many people must come so that there are three friends or four strangers?* We had asked for the same number of both, because it looked tidy, and the proof does not care for tidiness. So let us give in to it.

Let $R(s, t)$ be the smallest number of people that makes sure that there are $s$ friends or $t$ strangers. We know $R(3,3) = 6$. And $R(2, t) = t$: among $t$ people there are two friends, or all $t$ are strangers.

:::try recursion
Now the old move works. Suppose that $R(s-1, t)$ and $R(s, t-1)$ exist. Show that $R(s-1, t) + R(s, t-1)$ people are enough for $s$ friends or $t$ strangers.
+++ A hint
Choose one person. When does this person have $R(s-1, t)$ friends?
+++ Ours
Choose one person. There are $R(s-1,t) + R(s,t-1) - 1$ others. So this person has at least $R(s-1, t)$ friends or at least $R(s, t-1)$ strangers around. Otherwise there would be at most $R(s-1,t) - 1 + R(s,t-1) - 1$ others, which is one too few.

In the first case there are, among the friends, $s - 1$ friends or $t$ strangers. In the first of these cases the chosen person joins them, and there are $s$. In the second case there are, among the strangers, $s$ friends or $t - 1$ strangers, and again the chosen person joins where it is needed.
:::

:::law Ramsey's theorem for two colours
For all $s$ and $t$ there is such a number $R(s,t)$, and for $s, t \ge 3$
$$R(s, t) \le R(s-1, t) + R(s, t-1) .$$
:::

Each step makes one of the two wishes smaller, until one of them is $2$. If one always adds, one gets numbers that you may know:
$$\begin{array}{c|cccc} & t=2 & 3 & 4 & 5\\ \hline s=2 & 2 & 3 & 4 & 5\\ 3 & 3 & 6 & 10 & 15\\ 4 & 4 & 10 & 20 & 35\\ 5 & 5 & 15 & 35 & 70 \end{array}$$
They are the numbers of Pascal's triangle. So $R(s,t) \le \binom{s+t-2}{s-1}$, and $R(k,k)$ is less than $4^k$. For four friends or four strangers, twenty people are enough. Frank Ramsey proved in 1930 that such numbers exist. He needed it for a question of logic.

## How good are these numbers?

The table says that a number is *enough*. To show that a smaller number is *not* enough, one has to seat the people. Tables are one way. Here is another: put them on a circle, and let it depend only on the distance along the circle whether two of them are friends.

:::piece circle
:::

*Choose the distances for friends.* Find eight people without three friends and without four strangers. Then look for as many people as you can without four of a kind.

:::try nine
So $R(3,4)$ is at least $9$, and by the table at most $10$. Show that nine are enough. Suppose that there were nine people without three friends and without four strangers. How many friends has each of them?
+++ A hint
If somebody has four friends, what do these four look like? If somebody has six strangers around, remember what happens among six.
+++ Another hint
Now everybody has exactly three friends. Count the pairs of friends.
+++ Ours
Four friends of one person would have to be strangers to each other, as there are no three friends. But then there would be four strangers. So everybody has at most three friends. Among six strangers of one person there would be three friends or three strangers, and in the second case there are four strangers with this person. So everybody has at most five strangers around. There are eight others, so everybody has exactly three friends.

Now go round and ask each of the nine for the number of their friends. The sum is $27$. But each friendship is counted twice, once from each end, so the sum is even. This is a contradiction, and $R(3,4) = 9$.
:::

So $R(4,4) \le R(3,4) + R(4,3) = 9 + 9 = 18$. Are seventeen not enough? On the circle with seventeen people let two be friends if their distance is $1$, $2$, $4$ or $8$. If you have not found this, set it now. The piece finds no four of a kind. One can see it without a computer, and the reason is arithmetic.

:::try seventeen
Calculate with the remainders on division by $17$. The squares, except $0$, are $1, 2, 4, 8, 9, 13, 15, 16$, and these are just $\pm1, \pm2, \pm4, \pm8$. So $x$ and $y$ are friends when $x - y$ is a square. Show that no four people are all friends. Then find out why no four are all strangers.
+++ A hint
If four people are all friends, one can turn the circle, so that one of them is $0$. One can also multiply all four by the same square. So let two of them be $0$ and $1$.
+++ Another hint
For strangers: what does multiplying by $3$ do to squares, and to numbers that are not squares?
+++ Ours
Let four people be friends. Subtract one of them from all, so that one is $0$. The others are then squares. Divide all by one of them. A square divided by a square is a square, so they are still friends, and now they are $0, 1, x, y$. So $x$ and $x - 1$ are both squares. In the list only $2$, $9$ and $16$ are such that the number before them is in the list too. So $x$ and $y$ are two of these. But their differences are $7$, $7$ and $14$, up to the sign, and these are not squares.

Multiplying by $3$ turns the eight squares into $3, 6, 12, 7, 10, 5, 11, 14$, and these are the eight others. So it turns friends into strangers, and as $9$ is a square, it turns strangers into friends. Four strangers would give four friends.
:::

So $R(4,4) = 18$. Robert Greenwood and Andrew Gleason published it in 1955. And for five of a kind? *Nobody knows.* The number lies between $43$ and $46$. That $46$ are enough was shown in 2024, with a great deal of help from computers. One cannot simply try all cases: the lines between $43$ points can be coloured in more than $10^{271}$ ways.

:::read R:dev.comb.tally.double-count.two-ways | What does one learn by counting the same thing twice?
The sum of all friends was even, and the mixed corners were counted once by points and once by triangles. There you find what else this can do.
:::

It is a strange kind of knowledge. We know that ten friends or ten strangers are certain as soon as $48620$ people come, and a hundred of a kind as soon as $4^{100}$ come. We have no idea of the true numbers. But whatever size one asks for, some crowd is large enough.

# Without end
@ What must an endless crowd contain?

If every size can be had, one may think that in an endless crowd everything can be had at once.

In a hall there is a table with one person, a table with two, a table with three, and so on without end. All who sit at one table are friends, and people at different tables are strangers.

:::try hall
Are there a hundred friends here? A million? Infinitely many people who are all friends? What else is there?
+++ Ours
There are a hundred friends at the hundredth table, and a million at the millionth. But whoever is friends with a given person sits at the same table, and each table is finite. So there are no infinitely many friends.

But there are infinitely many strangers: take one person from each table.
:::

So "of every size" is not the same as "without end". The groups of friends do not lie inside one another, and so they do not grow together to one endless group. The other colour has won, though its groups look less impressive at first.

Could somebody seat an endless crowd in such a way that *both* are avoided?

:::law Ramsey's theorem for an endless crowd
Let each pair of people from an infinite crowd have one of finitely many colours. Then there are infinitely many people among whom all pairs have the same colour.
:::

The old move is enough. Here is a crowd of $255$. That is not infinite, but one can see what will happen.

:::piece crowd
:::

*Choose somebody, keep one of the two parts, and choose again among those.* Each of the chosen stands in the same way to everybody who comes later.

*Proof.* Choose $x_1$. The infinitely many others are divided by the colour of their pair with $x_1$, and there are finitely many colours. So for some colour infinitely many remain. Keep them and forget the rest. Choose $x_2$ among them, and again keep infinitely many that have the same colour with $x_2$. Go on without end.

In the row $x_1, x_2, x_3, \dots$ *the colour of a pair depends only on the earlier of the two.* So each $x_i$ has a colour of its own, the one that it has with all later ones. Infinitely many $x_i$ share this colour. Any two of these have it as the colour of their pair. $\square$

With pairs we have reached single things, and single things need only a crowded box. That is the use of the move.

:::try walk
In the crowd of $255$, always keep the larger part. Show that you can choose at least eight people, and that among these there are always five friends or five strangers.
+++ A hint
How many remain after the first choice, at least? And after the second?
+++ Ours
Of the $254$ others at least $127$ remain, then at least $63$, $31$, $15$, $7$, $3$, $1$. So one can choose eight times. Each of the first seven has a colour with all later ones. Four of the seven have the same colour, and the last of the eight, who comes after all of them, can be added. That makes five.
:::

## A sequence without a plan

The theorem speaks of people, but the pairs may be pairs of anything, and somebody may colour them for a purpose. Take any sequence of real numbers $a_1, a_2, a_3, \dots$, as wild as you like.

:::try monotone
Show that one can cross out terms so that infinitely many remain, and these either never fall or always fall. What follows for a sequence that is bounded?
+++ A hint
Which two things can happen between two terms, $a_i$ and a later $a_j$?
+++ Ours
For $i < j$ colour the pair of places $\{i, j\}$ red if $a_i \le a_j$, and blue if $a_i > a_j$. There are infinitely many places with all pairs of one colour. If it is red, the terms at these places never fall. If it is blue, they always fall.

If the sequence is bounded, what remains is bounded too, and it goes in one direction only. So it converges. *Every bounded sequence of real numbers has a part that converges.*
:::

This last sentence carries a large part of analysis, and it is often proved by cutting an interval into halves again and again. That is the same move: keep the half in which infinitely many terms lie.

## From endless back to finite

The theorem about endless crowds says something about finite ones, although no crowd in the world is endless. We have shown it for two colours already. But this road works where counting becomes tiresome, and it is good to have walked it once.

:::law From infinite to finite
For each $k$ and each number of colours there is an $N$ such that among any $N$ people, however their pairs are coloured with these colours, there are $k$ with all pairs of one colour.
:::

*Proof.* Suppose that for some $k$ there is no such $N$. Then for each $N$ there is a *bad* colouring of the pairs of the people $1, 2, \dots, N$, one without $k$ of a kind. Write all pairs of positive whole numbers in one list: $\{1,2\}, \{1,3\}, \{2,3\}, \{1,4\}, \dots$

Infinitely many of the bad colourings agree on the first pair, because there are only finitely many colours. (Only finitely many are colourings of crowds too small to contain it.) Keep these. Infinitely many of them agree on the second pair as well. Keep these, and so on. This fixes a colour for every pair in the list, and so a colouring of the endless crowd. In it there are $k$ people of a kind, by the last theorem. Their pairs all stand among the first $m$ in the list, for some $m$. But infinitely many bad colourings agree with ours on the first $m$ pairs. So they contain these $k$ people with pairs of one colour too, and they are not bad. $\square$

Do you see it? One chose a pair, kept the colourings that agree on it, and went on among these. The people of this crowd were colourings.

There is a price. The proof says that there is an $N$, and it gives no hint how large it is.

## Three at a time

So far pairs were coloured. One can as well give a colour to each group of three.

:::law Ramsey's theorem for groups of three
Let each group of three from an infinite set have one of finitely many colours. Then there is an infinite part of the set in which all groups of three have the same colour.
:::

:::try triples
Prove it. The proof for pairs chose one thing and was left with a question about single things. Do the same one floor higher.
+++ A hint
Choose $x_1$. Now each *pair* of the others has a colour. Which one?
+++ Ours
Choose $x_1$. Give each pair $\{y, z\}$ of the others the colour of the group $\{x_1, y, z\}$. By the theorem for pairs there is an infinite part in which all pairs have the same colour. Keep only this part. Choose $x_2$ in it, and go on.

In the row $x_1, x_2, \dots$ the colour of a group of three depends only on the first of the three. So each $x_i$ has a colour, infinitely many have the same, and these $x_i$ are the part we want.
:::

In the same way one climbs from three to four, and so on. And from here one comes back to finite sets as before, with groups of three in the list instead of pairs. So for each $n$ there is an $N$ such that in every set of $N$ things, however its groups of three are coloured with two colours, there are $n$ things with all their groups of three in one colour.

What is that good for? Esther Klein put this question to her friends. Throw points on a sheet of paper, no three of them on a line. How many are needed so that some of them are the corners of a *convex* polygon, one without a dent, with $n$ corners?

:::piece dots
:::

*Place five points without a convex quadrilateral.* You will not succeed. *Then place eight points without a convex pentagon.* This can be done, and it is difficult.

:::try cup
Show that for each $n$ some number of points is always enough. We may turn the paper so that no two points stand exactly above each other. Then the points have an order, from left to right. Find two colours for groups of three points.
+++ A hint
Walk through three points from left to right. At the middle one you have to turn.
+++ Another hint
Suppose that all groups of three among some points turn to the left. Can one of the points lie inside a triangle formed by three others?
+++ Ours
Colour a group of three red if one turns to the left at the middle point, and blue if one turns to the right. If there are enough points, $n$ of them have all their groups of three in the same colour. Say, all turn to the left. So of three points the middle one always lies *below* the line through the two others.

These $n$ points are the corners of a convex polygon. If not, one of them, $p$, would lie in a triangle formed by three others $a, b, c$, named from left to right. Then $p$ stands between $a$ and $b$, or between $b$ and $c$. If it stands between $a$ and $b$, it lies below the line through $a$ and $b$. But there this line is the lower border of the triangle, because $b$ lies below the line through $a$ and $c$. So $p$ is outside. The other case is the same.
:::

Klein had found that five points are enough for a quadrilateral. Paul Erdős and George Szekeres then proved that some number is enough for every $n$. Klein and Szekeres married, and Erdős called it the *happy ending problem*. For a pentagon the number is $9$, for a hexagon it is $17$, and the last was proved with a computer in 2006. For seven corners nobody knows it. Erdős and Szekeres conjectured $2^{n-2} + 1$ in general.

:::answer 1
Triangles, groups of any size, endless groups, sequences that go in one direction, convex polygons. **Which order can nobody avoid?** What do all these have in common? And what were you not promised?
:::

# Marks on a ruler
@ Can one sort the numbers so that no list contains a sum?

Give a colour not to pairs but to single things, to the numbers $1, 2, 3, \dots$ With finitely many colours infinitely many numbers will share one. That is the crowded box, and for bare things there is nothing more to say. But numbers are not bare. One can add them.

So let us sort them into lists, by this rule: *no list may contain two numbers and also their sum.* The two numbers may be equal, so $1$ and $2$ do not go together.

:::piece lists
:::

*How far do you get with two lists? With three?*

With two lists the end comes at once. If $1$ is on the left, $2$ is on the right, $4 = 2 + 2$ is on the left, $3 = 4 - 1$ is on the right, and then $5 = 1 + 4 = 2 + 3$ has no place. With three lists one can get as far as $13$, if one looks ahead. With a hundred lists one gets very far. Do they last for ever?

:::try ruler
They do not. You know the reason, in a different dress. *Where in this question are there pairs?* Think of a ruler.
+++ A hint
Put marks on a ruler at $0, 1, 2, \dots, N$. What number belongs to a pair of marks?
+++ Another hint
Three marks have three distances. How are they related?
+++ Ours
Colour each pair of marks by the list in which their *distance* stands. If there are enough marks, there are three of them with all pairs in one colour. Call them $a < b < c$. The distances $x = b - a$, $y = c - b$ and $c - a = x + y$ then stand in the same list. So the rule is broken.
:::

:::law Schur's theorem
If the numbers $1, 2, \dots, N$ are sorted into finitely many lists, and $N$ is large enough for the number of lists, then some list contains numbers $x$, $y$ and $x + y$.
:::

How large is large enough? We need only triangles, now with $c$ colours. Let $T_c$ be a number of points that is enough. So $T_1 = 3$ and $T_2 = 6$.

:::try manycolours
Find a $T_3$. Then find a rule that leads from $T_{c-1}$ to $T_c$.
+++ A hint
Choose one point. How many lines of one colour do you need, so that among their other ends either this colour occurs, or only $c - 1$ colours are left and there are enough points for them?
+++ Ours
Let one point have $c\,(T_{c-1} - 1) + 1$ others around. Then for one colour, say red, at least $T_{c-1}$ lines from this point are red. If there is a red line among their other ends, we have a red triangle. If not, only $c - 1$ colours occur there, and $T_{c-1}$ points are enough. So we can take
$$T_c = c\,(T_{c-1} - 1) + 2 .$$
This gives $T_2 = 2 \cdot 2 + 2 = 6$, $T_3 = 3 \cdot 5 + 2 = 17$ and $T_4 = 4 \cdot 16 + 2 = 66$.
:::

For two lists six marks are enough, $0$ to $5$, and so the numbers up to $5$ cannot be sorted. That is exact. For three lists $17$ marks are enough, so one does not get to $16$. In truth one does not even get to $14$. The proof does not see this, because on the ruler equal distances have equal colours, and the proof makes no use of it.

## Fermat's equation

Issai Schur used his theorem at this place, more than a hundred years ago, for a question about Fermat's equation. Pierre de Fermat had claimed that $x^3 + y^3 = z^3$ has no solution in positive whole numbers, and neither has $x^n + y^n = z^n$ for any larger $n$. How might one prove it? Try remainders. If the equation had no solution among the remainders of some prime $p$, except those with a $0$, one would have learned that $p$ divides one of the three numbers. If this happened for infinitely many primes $p$, then some one of the three numbers would be divisible by infinitely many primes, and that is impossible for a positive number.

It begins well. The cubes among the remainders of $7$ are $1$ and $6$, except $0$. And $1 + 1 = 2$, $1 + 6 = 0$, $6 + 6 = 5$: no sum of two of them is one of them. So $7$ divides one of $x$, $y$, $z$. With $13$ it works too, for the cubes are $1, 5, 8, 12$.

:::try fermat
Fix $n$. Show that this plan fails: for every prime $p \ge T_n$ there are remainders $x, y, z$, none of them $0$, with $x^n + y^n = z^n$. Sort the remainders $1, 2, \dots, p-1$ into lists so that a sum in one list becomes a solution.
+++ A hint
Put $a$ and $b$ into the same list if $a = b\,t^n$ for some remainder $t \ne 0$. How many lists are there? You may use that at most $n$ remainders have the same $n$-th power, because a polynomial of degree $n$ has at most $n$ zeros.
+++ Another hint
Suppose that $a$, $b$ and $a + b$ stand in one list. Write all three with the help of one member $g$ of the list.
+++ Ours
There are $p - 1$ remainders that are not $0$, and at most $n$ of them have the same $n$-th power. So there are at least $\frac{p-1}n$ different $n$-th powers. The list of $b$ consists of all $b\,t^n$, so it has just as many members. So there are *at most $n$ lists*.

Now put the marks $0, 1, \dots, p-1$ on a ruler. There are $p \ge T_n$ of them, so some list contains numbers $a$, $b$ and $a + b$. All three are the product of one member $g$ with an $n$-th power: $a = g x^n$, $b = g y^n$, $a + b = g z^n$. So $g x^n + g y^n = g z^n$ in the remainders of $p$, and we may cancel $g$.
:::

:::law Fermat's equation and remainders
For each $n$ and each prime $p$ that is large enough for $n$, there are whole numbers $x, y, z$, none of them divisible by $p$, such that $p$ divides $x^n + y^n - z^n$.
:::

For cubes $p \ge 17$ is enough, and among the smaller primes only $2$, $7$ and $13$ have no such solution. So this road to Fermat's claim is closed, and what has closed it is a question about triangles.

Now read it backwards. Where the equation has *no* solution, the lists are good, and one gets a colouring without a triangle. For $n = 2$ and $p = 5$ the squares are $1$ and $4$, and $1 + 1$, $1 + 4$, $4 + 4$ are not squares. So put five points on a circle, and colour the pairs by whether their distance is $1$ or $4$, or else $2$ or $3$. There it is again, the pentagon with its star. The only draw of Sim with five points is a piece of arithmetic.

:::read R:dev.nt.division.linear-congruence.what-remainders-keep | What can one still do when only remainders are kept?
Open it if you want to see why one may cancel $g$, and what else remains true among remainders.
:::

## An endless ruler

Our ruler can be longer. Put marks at all whole numbers and take the theorem for endless crowds. There are infinitely many marks $m_0 < m_1 < m_2 < \dots$ with *all* distances in one list. Let $x_1 = m_1 - m_0$, $x_2 = m_2 - m_1$ and so on be the steps from each of these marks to the next. Then in one list there are
$$x_1,\quad x_2,\quad x_1 + x_2,\quad x_3,\quad x_2 + x_3,\quad x_1 + x_2 + x_3,\ \dots,$$
all sums of steps that follow one another. One can even have [infinitely many numbers with *all* their sums in one list](A:comb.ramsey.hindman), whichever of them one adds, each at most once. This is a theorem of Neil Hindman, and its proof needs a new idea.

:::try equalsteps
It would be even tidier if the steps were *equal*. Can one always find an $x$ such that $x$, $2x$, $3x, \dots$ stand in one list, or at least $x$ and $2x$?
+++ A hint
Divide a number by $2$ as often as you can.
+++ Ours
No. Write each number as $2^m u$ with an odd $u$, and sort by whether $m$ is even or odd. Then $x$ and $2x$ are always in different lists. Two lists are enough to avoid it.
:::

So here is an order that *can* be avoided, and very simply. The marks with equal distances are too much to ask. Is there nothing that is certain about equal steps?

# Equal steps
@ Must one colour contain numbers in a row?

Ask for less. Forget the colour of the step. Take the numbers themselves, and ask for a *row*: numbers $a$, $a + d$, $a + 2d, \dots$ with equal steps $d \geq 1$, all of the same colour. The first one, $a$, may be anything.

Colour the numbers from $1$ to $8$ red and blue without a row of three in one colour. For example, $1, 4, 7$ must not all be red. It can be done:
$$\text{red } 1, 2, 5, 6, \qquad \text{blue } 3, 4, 7, 8 .$$

:::try nineinarow
Show that it cannot be done with the numbers from $1$ to $9$. Begin with the $5$.
+++ A hint
Let $5$ be red. Suppose first that $4$ is red too, and see what is forced. If $6$ is red, it is the same in the mirror. Then let $4$ and $6$ be blue.
+++ Ours
Let $5$ be red. If $4$ is red, then $3$ and $6$ are blue, because of $3, 4, 5$ and $4, 5, 6$. So $9$ is red ($3, 6, 9$), so $1$ is blue ($1, 5, 9$) and $7$ is blue ($5, 7, 9$). So $8$ is red ($6, 7, 8$), so $2$ is blue ($2, 5, 8$). But now $1, 2, 3$ are blue.

If $6$ is red, put $10 - n$ in the place of each $n$.

If $4$ and $6$ are blue, then $2$ is red ($2, 4, 6$) and $8$ is red ($4, 6, 8$), and $2, 5, 8$ are red.
:::

A proof, and a short one, and it teaches us nothing about rows of four. Can the old move help? On the ruler we found three marks with one colour, but we could not say anything about *where* they are. A row of three needs a middle that is exactly in the middle. The move takes what the crowd offers, and nobody in the crowd has promised to stand half way.

So we need a second idea. It comes from a proof that is terribly wasteful. Where a clever proof ends after nine numbers, this one uses $325$. But it can be repeated.

## Two rows aim at one place

Suppose that we have a red pair and a blue pair, and both would become a row of three at the *same* number:
$$\text{red } a,\ a + d \qquad\text{and}\qquad \text{blue } b,\ b + e, \qquad\text{with}\quad a + 2d = b + 2e = f .$$
Which colour has $f$? If it is red, there is a red row. If it is blue, there is a blue one. There is no third colour, and so there is no way out. *Two rows aim at one number, and this number has to have some colour.*

How does one get two rows of different colours to aim at one number? Cut the numbers into blocks of five, and *look at each block as one thing whose colour is its whole pattern*.

:::piece aim
:::

*Give the block any pattern.* It stands at two places. The third block follows after the same gap, and about it one knows nothing.

:::try blocks
There are $65$ blocks of five numbers, $1$ to $325$. Why do two of the first $33$ blocks have the same pattern? Why does the third block still lie among the $65$? And why five numbers in a block? Put the proof together.
+++ A hint
A block has $2^5$ patterns.
+++ Another hint
Two of the first three numbers in the block have the same colour. Where does this pair aim?
+++ Ours
There are $32$ patterns, so among $33$ blocks two have the same. Let them be the blocks $i$ and $i + g$. So $i + g \le 33$, and the block $i + 2g$ is at most the block $65$.

Of the first three places in this pattern, two have the same colour, say red. If they are the places $u < v$, they aim at the place $w = 2v - u$, and this is at most $5$. That is why there are five places. If the place $w$ is red, there is a red row in the block. If it is blue, look at the place $w$ in the *third* block, the block $i + 2g$.

- The red place $u$ in the first block and the red place $v$ in the second aim at it, for the step from one to the other is $5g + (v - u)$, and one more step leads to $w$ in the third.
- The blue place $w$ in the first block and the blue place $w$ in the second aim at it, with the step $5g$.

So the place $w$ in the third block completes a red row or a blue one.
:::

What is gained? The colours were only a red and a blue. By taking *patterns as colours* we could use the crowded box, a second time and on a higher floor, and it gave us two equal blocks. Within them there is a small row, and between them a large one, and the two together aim at one point.

And it goes on. With three colours take blocks of seven numbers. By the same argument one finds, in any large block made of enough small blocks, either a row of three or two rows of different colours that aim at one place. Now take such large blocks as single things, with their patterns as colours. Two of them are equal. In the third there is a place at which *three* rows of three different colours aim. It has to have some colour.

The price is monstrous. A large block consists of $2 \cdot 3^7 + 1 = 4375$ small ones, and so it has $30625$ numbers. The number of its patterns has more than $14000$ digits, and one needs twice as many large blocks as there are patterns, and one more. In truth the numbers up to $27$ are enough, as a computer finds by trying. The proof does not mind. It has bought something else for its price: it does not care how many colours there are.

:::law Van der Waerden's theorem
For each length $k$ and each number of colours there is an $N$ such that, however the numbers from $1$ to $N$ are coloured with these colours, there is a row of $k$ numbers $a, a + d, \dots, a + (k-1)d$ of one colour, with $d \ge 1$.
:::

Bartel van der Waerden published this in 1927. We have seen it for three terms and two colours, and seen how it goes on for more colours. To get from three terms to four, one would have to start with *rows* of three equal blocks instead of pairs, and one can. It is time to write the argument down once, for all lengths and all numbers of colours. The strange thing is that it becomes easier if one forgets the numbers.

:::answer 2
**Which order can nobody avoid?** You have two ways now to force it, and you have seen something that can be avoided with two colours. Compare "some $x$ and $2x$" with "some $a$, $a + d$ and $a + 2d$". Do you see why the one gives way and the other does not?
:::

# A board without a draw
@ Can noughts and crosses always end in a draw?

On the usual board with nine squares a draw is easy, as everybody knows who has ever been bored at school. Now take three such boards, one above the other: a cube with $27$ cells. Three cells in a straight line win, also across the cube.

:::piece board
:::

*Fill the cube so that there is no line of three equal signs.* You will not succeed, and no one can. A computer finds it by trying. But why? And if a line needs four cells, or a hundred, and seven people play with seven signs?

In a fixed dimension long lines are easy to spoil. The more cells a line needs, the more places there are to spoil it. So let the *dimension* grow. Four dimensions are hard to draw, but they are easy to write down.

## A board made of words

Give each cell its address. On the flat board it is a word of two letters, such as $12$ for row $1$ and column $2$, and in the cube a word of three letters. In general, a cell is a word of length $n$ in the letters $1, 2, \dots, k$.

A line is a word with a star. The word $1{*}$ stands for $11, 12, 13$, the first row. The word ${*}{*}$ stands for $11, 22, 33$, a diagonal. In general:

:::law A line of words
Take a word of length $n$ in the letters $1, \dots, k$ and the sign $*$, with at least one $*$. If one replaces *all* stars by $1$, then all by $2$, and so on up to $k$, one gets the $k$ words of a *line*.
:::

The other diagonal, $13, 22, 31$, is not a line in this sense, because there one letter grows while the other falls. That does not matter. If one cannot avoid the lines of words, then one certainly cannot avoid them when still more lines are allowed.

:::try twoletters
Begin with $k = 2$: only the letters $1$ and $2$, and $c$ colours. Show that for $n = c$ there is always a line of one colour. A line has just two words here.
+++ A hint
Find $c + 1$ words of length $c$ such that *any* two of them form a line.
+++ Ours
Take the words $11\dots1$, $11\dots12$, $11\dots122$, and so on up to $22\dots2$. There are $c + 1$ of them, so two have the same colour. They differ in one stretch, where the one has only $1$ and the other has only $2$. Put stars there, and it is a line.
:::

This is the crowded box, written in words. Now for the theorem.

:::law The theorem of Hales and Jewett
For each $k$ and each number $c$ of colours there is an $n$ such that, however the words of length $n$ in the letters $1, \dots, k$ are coloured with $c$ colours, there is a line whose $k$ words have the same colour.
:::

*So for every length of a line, and for any number of players, there is a dimension in which no draw is possible.* Alfred Hales and Robert Jewett published it in 1963, in a paper on games. The proof will ask for far more dimensions than are needed. For three letters and two signs, if only lines of words count, a draw is still possible in the cube. In four dimensions it is not. Neil Hindman and Eric Tressler found this with the help of a computer, and anybody can repeat it: a search that fills the $81$ fields one after the other, and turns back whenever a line is full, comes to an end without a draw.

## The proof

We go from $k - 1$ letters to $k$. For one letter there is nothing to show. So suppose that the theorem holds for $k - 1$ letters, with *any* number of colours. That freedom is what we shall use.

Say that some lines *aim* at the word $f$ if each of them has $f$ as its last word, the one with the letter $k$ in the place of the stars, if in each of them the first $k - 1$ words have one colour, and if these colours are different for different lines.

*Claim.* For each $m \le c$ there is a length $n$ such that in every colouring there is a line of one colour, or there are $m$ lines that aim at one word.

For $m = c$ this is all we want. Then all $c$ colours aim at $f$, and $f$ has one of them.

:::try focus
**The beginning.** Show the claim for $m = 1$.
+++ A hint
Forget the letter $k$ for a moment, and use the theorem for $k - 1$ letters.
+++ Ours
Choose $n$ by the theorem for $k - 1$ letters and $c$ colours. Among the words without the letter $k$ there is a line of $k - 1$ words with one colour. With the letter $k$ added it is a line that aims at its last word.
:::

Now from $m$ to $m + 1$, just as with the blocks. Let the words of a length $n$ be long enough for $m$. Take longer words $uv$, with a front part $u$ and a back part $v$ of length $n$.

:::try fronts
**A line of front parts.** What takes the place of the pattern of a block? Find a line $U$ of front parts whose first $k - 1$ words $U(1), \dots, U(k-1)$ all have the same pattern.
+++ A hint
A front part $u$ can be followed by any $v$. Look at the colours of all these words $uv$ at once.
+++ Ours
The *pattern* of $u$ is the list of the colours of $uv$ for all $v$. There are finitely many patterns, at most $c^{k^n}$. Choose the length of the front parts so large that the theorem for $k - 1$ letters holds with the patterns as colours. Among the front parts without the letter $k$ it gives a line of $k - 1$ words with one pattern. With the letter $k$ added this is the line $U$. About the pattern of $U(k)$ we know nothing.
:::

The common pattern is a colouring of the words of length $n$. So, by the choice of $n$, there is a line $V$ of one colour in it, or there are $m$ lines $V_1, \dots, V_m$ in it that aim at one word $f$. In the first case $U(1)V$ is a line of one colour, and we are done.

:::try together
**One line more.** In the second case find $m + 1$ lines of long words that aim at one word, or a line of one colour.
+++ A hint
Let both parts move at once. Then find one more line, in which only the front part moves.
+++ Ours
Let $c_1, \dots, c_m$ be the colours of $V_1, \dots, V_m$ in the common pattern. Consider these lines:

- $U V_1, \dots, U V_m$, in which the stars of both parts are replaced together. For $j < k$ the word $U(j)V_i(j)$ has the colour $c_i$, because the pattern of $U(j)$ is the common one. The last word is $U(k)f$.
- $U f$, in which only the front part moves. For $j < k$ the word $U(j)f$ has the colour that $f$ has in the common pattern. The last word is again $U(k)f$.

If $f$ has one of the colours $c_i$ in the pattern, then $V_i$ is a whole line of one colour there, and $U(1)V_i$ is one among the long words. If not, the $m + 1$ lines have $m + 1$ different colours, and all aim at $U(k)f$.
:::

So the claim holds for $m = c$, and with it the theorem. $\square$

Hold it against the blocks. The front part says which block, and the back part says which place in the block. The line $UV_i$ was the red pair, one place in the first block and another in the second. The line $Uf$ was the blue pair, at the same place in both. Nothing has been added, only the numbers have gone.

## What the words are good for

Now one line for each harvest. *Read a word in another way, and the theorem says something else.*

:::try reading
Give each word the colour of the *sum of its letters*. Which theorem do you get? Then let the letters be not numbers but the four points $(0,0)$, $(1,0)$, $(0,1)$, $(1,1)$ of squared paper, and add them up in the same way. What do you get, if all points with whole coordinates are coloured with finitely many colours?
+++ A hint
In a line, how does the sum change when the stars go from $j$ to $j + 1$?
+++ Ours
*Sums.* Let a line have $d$ stars, and let the sum of its other letters be $s$. Then its words have the sums $s + d, s + 2d, \dots, s + kd$. This is a row with $k$ terms and the step $d$. So this is van der Waerden's theorem, with $N = kn$. It is proved now.

*Points.* A line with $d$ stars gives the points $s$, $s + (d, 0)$, $s + (0, d)$, $s + (d, d)$ for some point $s$. They have one colour, and they are the corners of a square. So *every colouring of squared paper with finitely many colours contains a square with four corners of one colour*, with its sides along the lines of the paper.
:::

Four corners of a square were only an example. Any finite set of points with whole coordinates may serve as the alphabet, in the plane or in space. So every finite figure, however intricate, appears in one colour, enlarged by some whole number and shifted, but not turned.

:::law Every figure
Let the points with whole coordinates, in the plane or in a space of any dimension, be coloured with finitely many colours, and let $S$ be a finite set of such points. Then there are a point $a$ and a whole number $d \ge 1$ such that all points $a + ds$, with $s$ in $S$, have the same colour.
:::

Draw your name in small squares. Whoever colours the endless sheet, with a thousand colours and all the malice in the world, writes your name on it in one colour.

## Who wins?

Let two people play noughts and crosses with lines of length $k$, in a dimension where no draw is possible. Whoever first has a line of their own sign wins.

:::try steal
Show that the first player can force a win. Do not look for good moves.
+++ A hint
Somebody can force a win. Why? Suppose that it is the second player.
+++ Another hint
Then let the first player put a cross somewhere, forget it, and pretend to be the second.
+++ Ours
*Somebody can force it.* Suppose that the first player cannot. Then after each move of the first player there is an answer after which the first player still cannot force a win. So the second player can go on like this to the end of the game. At the end the first player has not won, and there is no draw, so the second player has.

*It is the first.* Suppose that the second player had a plan that always wins. The first player begins anywhere, forgets this cross, and follows the plan. If the plan asks for the cell with the forgotten cross, the first player puts a cross anywhere and forgets this one instead. One cross too many never does harm. So the first player wins too, and both cannot win. So the second player has no such plan.
:::

A proof that somebody wins, and not one word about how. In Sim, the game with the six points, one cannot steal in this way, because there one more line is a danger and no help. There it is the second player who can force a win. This was found with a computer in 1974.

# What can be avoided
@ Where does the certainty end?

Order is certain. How much of it, and which? A theorem of this kind is understood when one knows what it does *not* promise. There are four limits.

**The colour.** Nobody can say in advance which colour it will be.

**The endless row.** A row of a hundred, of a million, but an endless one?

:::try endless
Colour the numbers $1, 2, 3, \dots$ with two colours so that there is no endless row $a, a + d, a + 2d, \dots$ of one colour.
+++ A hint
A row with the step $d$ cannot jump over $d$ numbers that follow one another.
+++ Ours
Colour in stretches that become longer and longer: one red, two blue, three red, four blue, and so on. A row with the step $d$ meets every stretch with at least $d$ numbers. There are such stretches in both colours beyond every place, so the row has both colours.
:::

It is as in the hall with the tables: any length, and no endless one. But for pairs there was always an endless group, of one colour or the other. For rows there need not be one. The move "choose one and keep infinitely many" gives endless things. The blocks give only finite ones.

**The equation.** We saw that $x$ and $2x$ can be kept apart. So nobody has to accept a solution of $x = 2y$ in one colour. But $x + y = z$ cannot be avoided. A row of three is a solution of $x + y = 2z$ with $x \neq y$. What about $x + y = 3z$?

:::piece digits
:::

The numbers are written in base $p$, and each gets the colour of its last digit that is not $0$. So there are $p - 1$ colours. *For each equation look for a base in which no solution has one colour.*

:::try threez
Show that with $p = 5$, so with four colours, $x + y = 3z$ has no solution in one colour. The piece has looked only at the numbers that it shows.
+++ A hint
If $5$ divides all three numbers, divide by it. This does not change the colours. When it does not, look at the last digits.
+++ Ours
Suppose that $x$, $y$ and $z$ have one colour $d$ and $x + y = 3z$. Divide all three by $5$ as long as this is possible for all of them. The equation and the colours stay. Now at least one of the three is not divisible by $5$, and its last digit is $d$. For the others the last digit is $d$ or $0$. So $x + y - 3z$ leaves the same remainder on division by $5$ as one of the numbers
$$d,\quad 2d,\quad -3d,\quad d - 3d = -2d,\quad 2d - 3d = -d .$$
None of them is divisible by $5$, because $d$ is $1$, $2$, $3$ or $4$. But $x + y - 3z = 0$. This is a contradiction.
:::

Look at what counted: $1$, $2$, $-3$, $-2$, $-1$. These are the sums that one can make from the coefficients $1, 1, -3$, taking some of them, at least one. None of these sums is $0$, and then one can choose a prime that divides none of them. For $x + y - z = 0$ this is hopeless, because $1 - 1 = 0$. So there is a test, and it is astonishing that it is exact.

:::law Rado's theorem for one equation
Let $a_1, \dots, a_n$ be whole numbers other than $0$. The equation
$$a_1x_1 + a_2x_2 + \dots + a_nx_n = 0$$
has a solution of one colour, in positive whole numbers, for *every* colouring with finitely many colours exactly when some of the coefficients, at least one, have the sum $0$. (The numbers $x_i$ need not be different.)
:::

*Proof that it can be avoided otherwise.* Suppose that no choice of coefficients has the sum $0$. Take a prime $p$ that is larger than $|a_1| + \dots + |a_n|$. Then $p$ divides none of these sums. Colour by the last digit in base $p$ that is not $0$. As before, a solution of one colour $d$ can be divided by $p$ until not all of its numbers are divisible by it. Then those that are not all end in $d$, and $d$ times the sum of their coefficients is divisible by $p$. This cannot be. $\square$

*Proof that it cannot be avoided.* Suppose that some coefficients have the sum $0$. If all of them together have, take all $x_i$ equal. Otherwise let $a$ be one of the coefficients of the choice, and let $b$ be the sum of the coefficients that are *not* in the choice. Give the unknown at $a$ the value $x$, all others of the choice the same value $y$, and all the rest the value $z$. The others of the choice have the sum $-a$. So the equation becomes
$$a\,(x - y) + b\,z = 0 .$$
If $b = 0$, take $x = y = z$. If not, we need three numbers of one colour such that the *difference* of two of them is a fixed multiple of the third. We may exchange $x$ and $y$, so signs do not matter. What is missing is this.

:::try step
Let $a$ and $b$ be positive whole numbers. Show that for each number $c$ of colours there is an $N$ such that in every colouring of $1, \dots, N$ with $c$ colours there are $x, y, z$ of one colour with $a(x - y) = bz$. Go from $c - 1$ colours to $c$, and use a long row.
+++ A hint
Let the row $y, y + d, y + 2d, \dots$ be red, and long. The differences in it are the multiples of $d$. Which $z$ would fit? What if none of these $z$ is red?
+++ Another hint
The difference $bjd$ fits $z = ajd$. If all the numbers $ad, 2ad, 3ad, \dots$ up to some place are not red, they have only $c - 1$ colours. And they look just like $1, 2, 3, \dots$
+++ Ours
For one colour take $y = 1$, $x = 1 + b$ and $z = a$.

Let $M$ be good for $c - 1$ colours. By van der Waerden's theorem there is a $W$ such that among the numbers up to $W$ there is always a row $y, y + d, \dots, y + bMd$ of one colour. Let it be red. For $j = 1, \dots, M$ look at $z = ajd$. If one of these $z$ is red, take it with $x = y + bjd$ from the row. Then $a(x - y) = abjd = bz$, and all three are red.

If none of them is red, then the numbers $ad \cdot 1, ad \cdot 2, \dots, ad \cdot M$ have only $c - 1$ colours. Give $j$ the colour of $adj$. As $M$ is good, there are $x', y', z'$ up to $M$ with $a(x' - y') = bz'$ in one colour. Multiply by $ad$, and $x = adx'$, $y = ady'$, $z = adz'$ is what we want. As $d \le W$, the number $N = W + aWM$ is large enough for everything.
:::

This is a theorem of Richard Rado, from 1933. With $a = b = 1$ it gives back Schur's theorem, $y + z = x$. So sums follow from rows, though the ruler had nothing to do with rows.

What does the test say? If some of the coefficients have the sum $0$, one can add the same number to all of *these* unknowns, and the equation stays true. So a part of the solution can be shifted freely, as a row can be shifted. In $x = 2y$ nothing can be shifted. *An equation survives every colouring when it has room to move.*

## How much order

The fourth limit is the size. We know that $4^k$ people are enough for $k$ of a kind. How many are not enough? With tables one gets $(k-1)^2$, which is much less.

:::try coins
Let $k \geq 3$, and let there be $n$ people with $n \le 2^{k/2}$. Decide by tossing a coin, for each pair, whether they are friends. Show that it can happen that there are no $k$ of a kind. You may use that there are at most $\frac{n^k}{k!}$ groups of $k$ people.
+++ A hint
A group of $k$ people has $\frac{k(k-1)}2$ pairs. How likely is it that all the coins agree? How many such groups does one expect on average?
+++ Ours
For one group the chance that all coins agree is $2 \cdot 2^{-k(k-1)/2}$. So the average number of groups of one kind is at most
$$\frac{n^k}{k!} \cdot 2^{1 - \frac{k(k-1)}2} \le \frac{2^{k^2/2}}{k!} \cdot 2^{1 - \frac{k^2}2 + \frac k2} = \frac{2^{1 + k/2}}{k!} .$$
For $k = 3$ this is $\frac{5.65\dots}6 < 1$, and for larger $k$ it is still smaller. An average below $1$ means that sometimes the number is $0$.
:::

So $R(k,k)$ lies between $2^{k/2}$ and $4^k$. The proof of the lower bound shows no seating. It only says that nearly every seating will do, if one lets the coins decide, once $k$ is large. And yet it does not point to a single one.

What does it mean for a city with a million people? As $\binom{22}{11} = 705432$, there are certainly *twelve* people who all know each other, or twelve who are all strangers. (In a real city, of course, the strangers win easily.) And as $2^{20}$ is more than a million, one could arrange the acquaintances so that there are no *forty* of a kind. The order that nobody can avoid is there, and it is small.

:::read R:dev.comb.graphs.colouring.how-few-colours | How few colours keep neighbours apart?
Here somebody coloured, and we looked for order. There you hold the pen and want to avoid something with as few colours as possible.
:::

# Your turn
@ What should get a colour?

For each of these problems one has to choose what is to be coloured, and by what. Open the hints late.

## Four problems

:::try rise
**Up or down.** A hundred and one people of different heights stand in a line. Show that eleven of them, without changing places, rise from left to right or fall from left to right. Show that a hundred people are not enough. How does this compare with $R(11, 11)$?
+++ A hint
Give each person two numbers: how long is the longest rising part that ends with this person, and how long is the longest falling one?
+++ Ours
Give each person the pair $(u, f)$ of these two numbers. Two people never have the same pair: if the later one is taller, the later $u$ is larger, and if the later one is smaller, the later $f$ is larger. If there were no eleven, then $u$ and $f$ would lie between $1$ and $10$. There are only a hundred such pairs, and there are $101$ people.

A hundred are not enough: let ten groups of ten follow each other. Within each group people rise, and each group is smaller than the group before. A rising part stays in one group, and a falling part takes at most one person from each.

By Ramsey's theorem one gets such a part too, but only for $R(11,11)$ people, a number between $101$ and $184756$ that nobody knows. Here pairs are not coloured by an enemy. If $a$ is before $b$ and smaller, and $b$ is before $c$ and smaller, then $a$ is smaller than $c$. *Friends of friends are friends*, and so the tables, which are far from the best for Ramsey, are exactly the best here.
:::

:::try products
**Products.** The numbers $2, 3, 4, \dots$ are sorted into finitely many lists. Show that some list contains numbers $x$, $y$ and $x \cdot y$.
+++ A hint
In which numbers does multiplying become adding?
+++ Ours
Look only at the powers of $2$. Give $m$ the colour of $2^m$. By Schur's theorem there are $u$, $v$ and $u + v$ of one colour. Then $2^u$, $2^v$ and $2^u \cdot 2^v = 2^{u+v}$ stand in one list.
:::

:::try sets
**Clubs.** From a very large group of people *every* possible club is founded: each part of the group, except the empty one, is a club. Each club has one of seven colours for its flag. Show that there are two clubs without a common member that have the same flag, and also the club of all their members together.
+++ A hint
You are looking for $A$, $B$ and $A \cup B$. That is Schur's theorem with sets in the place of numbers. What took the place of the numbers on the ruler?
+++ Another hint
Let the people stand in a line. Which club belongs to two marks between them?
+++ Ours
Let $N$ people stand in a line, and put marks before the first, between any two neighbours, and after the last. These are $N + 1$ marks. Give each pair of marks the colour of the club of all people who stand *between* them. If $N + 1 \geq T_7$, there are three marks whose pairs have one colour. The people between the first two marks form a club $A$, those between the last two form a club $B$, and those between the outer ones form $A \cup B$.

Schur's theorem is contained in it: give each club the colour of the number of its members.
:::

:::try brauer
**A row with its step.** We could not have $x$ and $2x$ in one colour. But show: for every length $k$ and finitely many colours there is a row $a, a + d, \dots, a + (k-1)d$ of one colour whose step $d$ has *the same colour* too.
+++ A hint
Go from $c - 1$ colours to $c$. Begin with a much longer row than you need.
+++ Another hint
If the long row has the step $d$ and is red, then it contains red rows with $k$ terms and the steps $d, 2d, 3d, \dots$ What if one of these steps is red? What if none is?
+++ Ours
We show that for each number $c$ of colours some $N$ is enough. For one colour $N = k$ is enough, with $a = d = 1$.

Let $M$ be enough for $c - 1$ colours. Take a red row $a, a + d, \dots, a + (k-1)Md$, by van der Waerden's theorem. If $jd$ is red for some $j$ from $1$ to $M$, then $a, a + jd, \dots, a + (k-1)jd$ is a red row, and its step is red. If none of $d, 2d, \dots, Md$ is red, they have only $c - 1$ colours. Then there is, among $1, \dots, M$, a row with its step in one colour, if $j$ gets the colour of $jd$. Multiply it by $d$. If the first row lies among the numbers up to $W$, then $d \le W$, and $N = WM$ is large enough for $M \geq 1$.
:::

## Still open

**How fast do the numbers grow?** For $R(k,k)$ we have $2^{k/2}$ from below and $4^k$ from above. Both are from the first half of the last century, up to small improvements. Only in 2023 four mathematicians, Marcelo Campos, Simon Griffiths, Robert Morris and Julian Sahasrabudhe, showed that one can replace the $4$ by a smaller number. Nobody knows where between $\sqrt2$ and $4$ the truth lies.

**Sums and products.** Some list contains $x$, $y$, $x + y$. Some list contains $x$, $y$, $xy$. Must one list contain all four, $x$, $y$, $x + y$ and $xy$? Joel Moreira proved that $x$, $x + y$ and $xy$ are always found in one list. With $y$ in it as well, Matt Bowen and Marcin Sabok proved it for all fractions in place of the whole numbers. For the whole numbers Hindman asked the question in 1979. A preprint of September 2026 answers it with yes, and with more than two numbers as well. As far as we know, nobody has confirmed the proof yet.

**Pythagoras.** Must $x^2 + y^2 = z^2$ have a solution in one colour? For two colours yes. Marijn Heule, Oliver Kullmann and Victor Marek showed it with a computer: the numbers up to $7824$ can be coloured without such a solution, and those up to $7825$ cannot. The computer's proof fills about two hundred terabytes. For three colours it is open, as far as we know. Compare it with Fermat's equation, where we asked for less, and with the test for equations, which says nothing about squares.

**Beyond the usual axioms.** Say that a group of numbers is *large* if it has at least as many members as its smallest number says. In our proof from infinite to finite one can ask for a large group of a kind, and it works in the same way. So for every size there is a large enough $N$. *On trust:* if one allows groups of any size to be coloured, this true statement on finite sets cannot be proved from the usual axioms for whole numbers, named after Peano, unless these contradict themselves. Jeff Paris and Leo Harrington found this in 1977. Here the road through the infinite is no detour.

:::answer 3
**Which order can nobody avoid?** Answer for the last time. Say what is certain, how one forces it, what one is not promised, and how one can tell in some case whether it can be avoided.
:::

:::ours
**Our answer.** If a large enough whole is divided into finitely many kinds, some part of it is of one kind and has a shape that one may demand beforehand. But not every shape may be demanded. For pairs the shape is a group of any size, and in an endless whole even an endless group. For numbers it can be a sum, or a row of any length. For points it is any finite figure, enlarged and shifted.

There are two ways to force it. One chooses a thing, keeps the many that behave alike towards it, and goes on among them. Or one takes whole patterns as colours, finds equal ones, and lets lines of all colours aim at one place.

For one equation there is an exact test: a solution of one colour is certain when some of the coefficients have the sum $0$, so that a part of the solution can be shifted freely. If not, the last digits in some base avoid it.

And the promise is small. It does not name the colour or the place. For rows it stops before the endless. The whole must be enormous, and what is certain in it is little: among a million people twelve of a kind are certain, and forty are not.
:::

:::found
- Among six people three friends or three strangers, and even two such groups of three
- Ramsey's theorem for finite and endless crowds, for pairs and for groups of three
- $R(3,4) = 9$ and $R(4,4) = 18$, with seatings for eight and for seventeen
- Every bounded sequence has a part that converges
- Enough points contain a convex polygon with as many corners as one likes
- Schur's theorem on sums, and why remainders of one prime after another do not prove Fermat's claim
- The theorems of van der Waerden and of Hales and Jewett, with one proof for both
- A game that the first player can win, though nobody can say how
- For which single equations a solution of one colour is certain
- Between $2^{k/2}$ and $4^k$ people for $k$ of a kind
:::
