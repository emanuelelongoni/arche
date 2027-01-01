title: What the paper knows
question: What does a sheet of paper know about points and lines?
design: incidence
needs: coordinates, vectors in space, remainders; polynomials in the seventh chapter
colour: #6d2e46
form: chapters

# Seven coins
@ How many rows can seven coins make?

Take seven coins and lay them on a table. Three coins on a straight line, with no fourth coin on that line, are a *row*. A coin may belong to several rows. How many rows can you make?

:::piece coins
:::

*Pull the coins.* They jump to the points of a grid. Every row is drawn as soon as it exists, and a line with four or more coins is drawn dotted and does not count.

:::try sixrows
Lay seven coins so that they make as many rows as you can. Four rows come easily, and five with some patience. There is a way to make six.
+++ A hint
Begin with a triangle, and look for rows that use its corners.
+++ Another hint
Three rows can be the sides of the triangle, each with a coin between the corners. The seventh coin lies inside.
+++ Ours
Put coins on the corners $A$, $B$, $C$ of a triangle and one coin $P$ inside it. The line from $A$ through $P$ meets the opposite side in a point $D$. The lines from $B$ and $C$ through $P$ give $E$ and $F$ in the same way. Lay the last three coins on $D$, $E$ and $F$.

Now there are six rows: the three sides, $BDC$, $CEA$, $AFB$, and the three lines through the middle, $APD$, $BPE$, $CPF$. For instance, $D$, $E$, $F$ can be the middles of the sides, and then $P$ is the point where the medians meet.
:::

Three coins look as if they could make a seventh row, namely $D$, $E$ and $F$. Every other pair of coins already lies in a row. Only the three pairs from $D$, $E$, $F$ are left over.

:::try inside
Let $P$ lie inside the triangle, as above. Show that $D$, $E$ and $F$ are never in a row.
+++ A hint
Where on the sides do the three coins lie?
+++ Another hint
A line that contains a point inside a triangle and goes through none of its corners meets the border in exactly two points.
+++ Ours
As $P$ is inside, each of the three coins lies on its side between two corners. Suppose that a line contains all three. It passes through no corner. For if it contained $A$, say, it would contain $A$ and $F$ and so be the side $AB$, but $D$ is not on that side.

The line has two shores. The corners $A$ and $B$ lie on different shores, because $F$ lies between them. In the same way $B$ and $C$ lie on different shores, and so do $C$ and $A$. But there are only two shores for three corners. So there is no such line.
:::

That was one way to lay the coins. Somebody more clever might put $P$ outside the triangle, or begin quite differently. For the moment we know that six is possible, and not whether seven is.

## Without a table

Now forget the table. Write the names of seven coins on a sheet, and write down rows as lists of three names. One rule is kept from geometry. Two different lines meet in at most one point, so *two coins lie together in at most one row*. Nothing else is asked.

:::piece rule
:::

*Press three names* to make them a row. A row that would put two coins together for a second time is refused.

:::try sevenrows
Write down as many rows of seven names as the rule allows, and show that there cannot be more.
+++ A hint
Each row uses up some pairs of names. How many pairs are there?
+++ Another hint
Try rows that follow one pattern. If the names stand round a circle, one row can be turned to give the next.
+++ Ours
There are $\frac{7\cdot6}2 = 21$ pairs of names. A row uses three of them, and no pair is used twice. So there are at most $7$ rows.

Seven can be reached. Take $1\,2\,4$ and add $1$ to each name again and again, where $1$ follows after $7$:
$$\begin{array}{c}124,\ 235,\ 346,\ 457,\\561,\ 672,\ 713.\end{array}$$
The differences between two names of $1\,2\,4$, counted round the circle, are $1$, $2$, $3$ and, the other way round, $6$, $5$, $4$. Each occurs once. So each pair of names lies together in exactly one of the seven rows.
:::

So the rule allows seven rows, and on the table we have six. One can go on with more coins.

:::try eightrows
How many rows does the rule allow for eight names, and for nine?
+++ A hint
In how many rows can one name be? It needs two new partners in each of them.
+++ Another hint
For eight, write six names round a circle and keep two apart. For nine, write the names in a square of three by three.
+++ Ours
With eight names each has seven possible partners and uses two of them in each row. So it lies in at most three rows. Counted over all names this gives at most $8\cdot3 = 24$ places, and each row has three. So there are at most $8$ rows. They exist. Write $1, \dots, 6$ round a circle and take two more names $A$ and $B$. The rows are
$$\begin{array}{c}A12,\ A34,\ A56,\ B23,\\B45,\ B61,\ 135,\ 246.\end{array}$$

With nine names there are $36$ pairs, so at most $12$ rows. They exist too. Write the names in a square. Take the three rows of the square, the three columns, and the six diagonals, where a diagonal that leaves the square on the right comes in again on the left.
:::

Here is what the rule allows, and beside it the most that anybody has laid on a table.
$$\begin{array}{r|ccc}\text{coins}&7&8&9\\\hline\text{rows allowed by the rule}&7&8&12\\\text{rows on a table}&6&7&10\end{array}$$
Ten rows of nine coins are an old puzzle, and the piece at the top has room for it. In 1821 a book of amusements by John Jackson had a whole section of puzzles of this kind, and in 1868 James Joseph Sylvester asked for the greatest number of rows of three.

Nobody has laid the seventh row, the eighth or the eleventh. If they are impossible, the table knows something that the rule does not say. What does it know, and how does it know it?

:::answer 0
The rule that two points have only one line allows more than one can draw. **What does the paper know besides this rule?**
:::

:::found
A row is a line with exactly three coins. The rule allows seven coins seven rows. On paper we have six, and we have shown for one way to lay the coins that the last three are not in a row.
:::

# The seventh row
@ What would be true if there were a seventh row?

The first attempt left a gap. We looked at $P$ inside the triangle, and coins can lie anywhere. So let us calculate, and in such a way that we need not ask what lies between what.

Put the sheet of paper into space, so that it does not go through the point $0$. Then each coin is an arrow from $0$ to its place on the sheet. Three coins lie on one line of the sheet exactly if their arrows lie in one plane through $0$. And for this it does not matter how long the arrows are. So *we may multiply each arrow by any number except $0$*, also by a negative one, which turns it round. If we say below that we choose the length of an arrow, we mean that we choose such a number.

This is a great freedom. If three coins $A$, $B$, $C$ are not on a line, their arrows are a basis of space. We take them as $(1,0,0)$, $(0,1,0)$, $(0,0,1)$. Then every other coin has three numbers, and only their ratios count.

:::try seventh
Take the coins $A$, $B$, $C$, $P$, $D$, $E$, $F$ with their six rows, wherever they lie. Choose the lengths of the arrows of $A$, $B$, $C$ so that $P = (1,1,1)$. Find $D$, $E$ and $F$. What must be true if they are in a row?
+++ A hint
$D$ lies in the plane of $B$ and $C$, and also in the plane of $A$ and $P$.
+++ Another hint
With these lengths $D = (0,1,1)$. Find $E$ and $F$ in the same way, and look for a combination of the three that is simple.
+++ Ours
No coordinate of $P$ is $0$, because $P$ lies on no side of the triangle. So we can choose the lengths of the three arrows such that $P = A + B + C = (1,1,1)$.

An arrow in the plane of $B$ and $C$ has the first coordinate $0$. An arrow in the plane of $A$ and $P$ has equal second and third coordinates. So $D = (0,1,1)$, up to its length. In the same way $E = (1,0,1)$ and $F = (1,1,0)$. Then
$$E + F - D = (2,0,0) = 2A.$$
Suppose that $D$, $E$, $F$ lie in one plane through $0$. Then $2A$ lies in it. If $2$ is not $0$, then $A$ lies in it, and by the same calculation with changed roles $B$ and $C$ as well. But $A$, $B$, $C$ are not in one plane. So a seventh row says that
$$1 + 1 = 0.$$
:::

On paper $1+1$ is not $0$, so $D$, $E$, $F$ are never in a row, wherever $P$ lies. And any seven rows of seven coins are laid like these.

:::try whyseven
Suppose that seven coins make seven rows. Show that one can name them $A, B, C, D, E, F, P$ so that the rows are those above, with $DEF$ as the seventh.
+++ A hint
Now each pair lies in exactly one row. In how many rows is each coin?
+++ Another hint
Choose any row, call it $DEF$, and any coin $P$ outside it.
+++ Ours
Seven rows use all $21$ pairs. So each coin is together with each other one, and lies in three rows. Take a row and call its coins $D$, $E$, $F$. Take a coin $P$ outside it. The rows through $P$ and $D$, through $P$ and $E$, and through $P$ and $F$ are different, since otherwise $P$ would lie in the row $DEF$. Call their third coins $A$, $B$, $C$. These are all coins.

Three rows are left. The pair $B$, $C$ is in none of the four rows so far. Its third coin cannot be $P$, $E$ or $F$, because these are already together with $B$ or $C$. It cannot be $A$ either. For then the pairs of $E$ and $F$ with $A$ would be missing: $A$ would be with $P$, $D$, $B$, $C$, and its last row would have to be $AEF$, but $E$ and $F$ are together already. So the row is $BCD$. In the same way we get $CAE$ and $ABF$.
:::

So a table never has seven rows of seven coins. In a world where $1+1=0$ it does. There one calculates only with $0$ and $1$, and the points are the seven triples of $0$ and $1$ other than $(0,0,0)$. Three of them are in a row if their sum is $(0,0,0)$. This is the *Fano plane*.

A *projective plane* is any system of points and lines in which two different points lie on exactly one line, two different lines meet in exactly one point, and there are four points of which no three lie on a line. The Fano plane is one. (In the list with $1\,2\,4$ the points $1, 2, 3, 6$ are four of this kind.) And it is the smallest. For take four such points. They can be put into two pairs in three ways. In each case the lines of the two pairs meet in a new point, and the three new points are different. So there are at least seven points.

## A drawing is an equation

The same way of calculating settles the eight coins.

:::try eighth
Eight coins shall have the eight rows
$$\begin{array}{c}A12,\ A34,\ A56,\ B23,\\B45,\ B61,\ 135,\ 246.\end{array}$$
Take $1 = (1,0,0)$, $3 = (0,1,0)$ and $A = (0,0,1)$. Show that one can choose $5 = (1,1,0)$, $2 = (1,0,1)$, $4 = (0,1,t)$, $6 = (1,1,u)$ for some numbers $t$ and $u$. What do the other four rows say?
+++ A hint
The row $246$ says something about $t$ and $u$.
+++ Another hint
$2 + 4 = (1,1,1+t)$. So $u = 1 + t$. For $B$ use the three rows $B23$, $B61$ and $B45$, one after another.
+++ Ours
The coin $5$ lies with $1$ and $3$ and is neither of them. So it is $(a,b,0)$ with $a, b \neq 0$, and we choose the lengths of $1$ and $3$ such that $a = b = 1$. The coin $2$ lies with $A$ and $1$ and is neither, so it is $(1,0,s)$ with $s \neq 0$, and we choose the length of $A$ such that $s = 1$. Then $4 = (0,1,t)$ and $6 = (1,1,u)$, since they lie with $A$ and $3$, and with $A$ and $5$.

*Row $246$.* An arrow in the plane of $2$ and $4$ is $a\cdot2 + b\cdot4 = (a, b, a + bt)$. For $6$ we need $a = b = 1$, so $u = 1 + t$.

*Rows $B23$ and $B61$.* The first says that the first and third coordinates of $B$ are equal. The second says that the third is $u$ times the second. So we may take $B = (u, 1, u)$. (The second coordinate is not $0$, since otherwise $B$ would be $1$.)

*Row $B45$.* It says $B = a\cdot4 + b\cdot5 = (b, a+b, at)$. So $b = u$, $a = 1 - u$ and $at = u$. With $t = u - 1$ this is $-(1-u)^2 = u$, or
$$u^2 - u + 1 = 0.$$
:::

For a number $u$ of the number line, $u^2 - u + 1 = (u - \tfrac12)^2 + \tfrac34$ is always greater than $0$. So the eight rows cannot be laid on paper. (The pattern is named after Möbius and Kantor.) And here, too, the eight rows of the rule are the only pattern, up to the names.

:::try eightnames
Show this: if eight names have eight rows, they can be renamed so that the rows are those above.
+++ A hint
Each name is in three rows, so there is exactly one other name that it never meets.
+++ Another hint
Call two names that never meet $A$ and $B$. The rows through $A$ put the other six in pairs, and so do the rows through $B$.
+++ Ours
Eight rows have $24$ places, and a name is in at most three rows. So each name is in exactly three, meets six others and misses one. Let $A$ and $B$ miss each other. The three rows through $A$ put the other six names into three pairs, and the three rows through $B$ also do. No pair occurs twice, because two names are together in one row only.

Join two of the six if they are a pair for $A$ or for $B$. Now each has two neighbours, one of each kind. Walk along, with the two kinds in turn. The walk closes after an even number of names, which is not $2$, so it is at least $4$. If it were $4$, two names would be left and would be a pair twice. So all six stand round one circle, and we number them $1, \dots, 6$ with $12$, $34$, $56$ as the pairs for $A$.

Two rows are left, and they contain only the six. In neither of them are two neighbours, because these have met already. So they are $135$ and $246$.
:::

Now also the nine coins can be counted.

:::try ten
Show that nine coins on paper make at most ten rows.
+++ A hint
Suppose there were eleven. How many places for coins do these rows have?
+++ Another hint
If all nine coins were in four rows or more, there would be at least $36$ places. Take away a coin that is in few rows.
+++ Ours
Suppose that nine coins make at least eleven rows. We keep eleven of them. They have $33$ places, and $9\cdot4 = 36$ is more. So some coin is in at most three of the rows. Take it away. The other eight coins still make at least eight rows of three, on lines which now contain exactly these three. That is impossible on paper. So there are at most ten rows.

Ten can be laid. Put three coins in each of three columns, with these coordinates:
$$\begin{array}{c}(0,1),\ (0,3),\ (0,5),\\(3,2),\ (3,3),\ (3,4),\\(6,1),\ (6,3),\ (6,5).\end{array}$$
If one takes away a coin that lies in three of the rows, eight coins with seven rows are left.
:::

So the numbers $6$, $7$ and $10$ are right, and the paper knows them because it knows numbers. What a drawing demands is that some equations hold, and that others do not. No two coins may fall together, and no line may get a coin too many. The seventh row asks for $1 + 1 = 0$, the eighth for $u^2 - u + 1 = 0$. The small worlds of remainders have other numbers.

:::piece world
:::

*Choose a prime number $p$ and a remainder $u$.* The eight coins are laid with the coordinates from above, calculated modulo $p$. Where the last row fails, the piece says so. For $u = 0$ and $u = 1$ some of the coins fall together, and then there are no eight coins.

Modulo $7$ the number $u = 3$ does it, for $9 - 3 + 1 = 7$. So in the plane of remainders modulo $7$ there are eight points with eight rows, and nothing is bent or broken there. It is a good plane. It has only other numbers.

## A row for nothing

Sometimes the equation is true for all numbers. Then the last row lays itself.

Take three coins $A$, $B$, $C$ on one line and three coins $A'$, $B'$, $C'$ on another. Cross over from one line to the other. Let $AB'$ and $A'B$ meet in $N$, let $AC'$ and $A'C$ meet in $M$, and $BC'$ and $B'C$ in $L$. Lay coins there. None of the six coins shall lie on both long lines. Then there are nine coins, and eight rows by construction, if nothing falls together. Now look at $L$, $M$ and $N$.

:::try pappus
Show that $L$, $M$ and $N$ lie on one line. You may take $A = (1,0,0)$, $B = (0,1,0)$, $A' = (0,0,1)$, $B' = (1,1,1)$, $C = (1,c,0)$ and $C' = (1,1,d)$.
+++ A hint
$N = (0,1,1)$, because its first coordinate is $0$, as for $A'$ and $B$, and because it lies in the plane of $A$ and $B'$.
+++ Another hint
$M = (1,c,cd)$. For $L$ look at $B' + k\,C$ and choose $k$ such that it lies in the plane of $B$ and $C'$. Then take $L - M$.
+++ Ours
*Why these arrows.* No three of $A, B, A', B'$ are on one line, so the first three are a basis, and $B'$ has no coordinate $0$. We choose the lengths such that $B' = (1,1,1)$. The coin $C$ lies with $A$ and $B$ and is neither, so it can be $(1,c,0)$ with $c \neq 0$. The coin $C'$ is a sum of multiples of $A'$ and $B'$ and is not $A'$. So it can be $(1,1,d)$.

*The crossings.* As said, $N = (0,1,1)$. The arrow $M$ lies in the plane of $A'$ and $C$, so it is $(1,c,z)$. It lies in the plane of $A$ and $C'$, where the third coordinate is $d$ times the second. So $M = (1,c,cd)$. The arrow $L$ lies in the plane of $B$ and $C'$, so it is $(1,y,d)$. It also lies in the plane of $B'$ and $C$, so it is $a B' + b C = (a + b,\ a + bc,\ a)$. Hence $a = d$, $b = 1 - d$ and $y = d + (1-d)c$. So $L = (1,\ d + c - dc,\ d)$.

*The row.*
$$L - M = \bigl(0,\ d - dc,\ d - cd\bigr) = d(1-c)\,N.$$
So the three arrows lie in one plane.
:::

This was known to Pappus of Alexandria. Look at the last line of the calculation. The second coordinate has $dc$, the third has $cd$. The row exists because these are equal. In a world of numbers in which $cd$ and $dc$ can differ, the ninth row can fail, and the library has [the exact statement](A:geo.plane.pappus), in the form in which the last three coins lie on the horizon, so that parallels take their place. There the plane consists of the pairs of numbers from a world in which one can also divide, and its lines are given by equations of the first degree. In such a plane this form of the theorem holds for all points on two lines through $0$ exactly if $cd = dc$ for all numbers.

One can also go the other way and lay an equation with coins. Let parallel lines be allowed. (One can think of them as lines that meet in a point of the horizon. Such a point stands for a direction. It has no distance.) Two lines cross in a coin $0$, and on each of them one coin is called $1$.

:::try root
On each of the two lines a coin that lies at $x$ times the coin $1$ is called $x$. Let a coin $x$ be given on the first line. Using only lines through two coins, parallels and crossings, lay $x$ on the second line, and then $x\cdot x$ and $x + x$ on it. So which arrangement of coins, lines and parallels says that $x^2 = 2$?
+++ A hint
Draw the line from $1$ on the first line to $1$ on the second, and a parallel to it through $x$.
+++ Another hint
For the product, join $1$ on the first line with $x$ on the second. Which point does the parallel through $x$ on the first line give?
+++ Ours
We use the two lines as axes, with $(1,0)$ and $(0,1)$ for the two coins $1$. A line counts as parallel to itself. If $x = 0$, all three answers are the coin $0$. So let $x \ne 0$.

*The coin $x$ on the second line.* Join the two coins $1$. This line has the direction $(-1,1)$. The parallel through $(x,0)$ meets the second line in $(x,0) + x\,(-1,1) = (0,x)$.

*The product.* Join $1$ on the first line with $x$ on the second. This line has the direction $(-1,x)$. The parallel through $(x,0)$ meets the second line in $(x,0) + x\,(-1,x) = (0,x\cdot x)$.

*The sum.* Through $x$ on the first line draw the parallel to the second line, and through $x$ on the second line the parallel to the first. They cross in $Q = (x,x)$. The line through $Q$ parallel to the join of the two coins $1$ meets the second line in $(x,x) + x\,(-1,1) = (0,x+x)$.

*The equation.* Do this once for the coin $1$, which gives the coin $1 + 1$. Now lay $x$ on the first line somewhere and make $x\cdot x$. The demand that the two coins $x\cdot x$ and $1+1$ are the same coin says $x^2 = 2$. The drawing exists on paper. It does not exist if all coins must lie on the crossings of squared paper, or on any points whose coordinates are fractions. For then the coins $0$, $1$ and $x$ of the first line have fractions as coordinates, and $x$ is a quotient of two differences of such coordinates, so a fraction. But no fraction has the square $2$. If $x = \frac ab$ in lowest terms, then $a^2 = 2b^2$, so $a$ is even, so $4$ divides $2b^2$ and $b$ is even, too.
:::

The same works for two different numbers. The parallel through $(x,0)$ to the join of $(1,0)$ and $(0,y)$ gives $(0,xy)$, for $(x,0) + x\,(-1,y) = (0,xy)$. The parallel through $(x,y)$ to the join of the two coins $1$ gives $(0,x+y)$. One can do these steps one after another. So every equation with whole numbers and the signs $+$ and $\cdot$ becomes a drawing with coins, lines and parallels, in which two coins shall be the same. (Bring terms with a minus to the other side.) In such a drawing coins may fall together that have different names. "There is a number with $x^2 + 1 = 0$" is a drawing that no paper has. So the question which of these drawings exist is as rich as the question which equations can be solved.

:::answer 1
A drawing with coins and rows asks for equations, and each equation can be asked by a drawing with coins, lines and parallels. The paper has the real numbers. In them $1 + 1$ is not $0$, and $u^2 - u + 1$ is greater than $0$. **Must one then calculate anew for each drawing? For a hundred coins this can be long work.**
:::

:::found
We calculate with arrows, and each may be multiplied by any number except $0$. The seventh row of seven coins says $1+1=0$, the eighth row of eight coins says $u^2-u+1=0$, and the ninth row of Pappus says $cd = dc$.
:::

# Two shores
@ Can one see without calculating that a row is missing?

For a coin $P$ inside the triangle we had a proof with other means. It used only that a line has two shores. It covered one case, but it needed no numbers. Can this be done for all cases and for any number of coins?

It is hard to see shores as long as the coins are points and the lines run between them. So we exchange the two. This is called *duality*.

## Coins become lines

Lay the coordinates on the table so that no two coins stand one exactly above the other. This is always possible, by a small turn of the axes. For a coin at $(a,b)$ draw, on a second sheet, the line
$$y = ax - b.$$

:::try dual
Some coins lie on one line of the first sheet. What do their lines on the second sheet have in common?
+++ A hint
The line on the first sheet is not vertical, so it is $y = mx + c$. What does it mean that $(a,b)$ lies on it?
+++ Another hint
Look at the point with the first coordinate $m$ on the second sheet.
+++ Ours
The coin $(a,b)$ lies on $y = mx + c$ exactly if $b = ma + c$, that is $-c = am - b$. This says that the line $y = ax - b$ goes through the point $(m,-c)$. So coins on one line become lines through one point, and the other way round.

As no two coins have the same $a$, no two of the new lines have the same slope. So each two of them cross.
:::

So from now on we have $n$ lines, each two of which cross, and they do not all go through one point. For $k \ge 2$ let $t_k$ be the number of points where exactly $k$ of the lines cross. A row has become a point with three lines, and $t_3$ is the number of rows. A pair of coins that lies in no row, and with no other coin on its line, has become a crossing of only two lines.

:::piece regions
:::

*Pull a line by one of its two handles.* The piece counts the crossings and the pieces into which the lines cut the sheet. It paints the triangles. It counts two crossings as one only if the lines go through the same point, up to an error of rounding. So crossings that are very close together can look like one.

:::try fewtwos
Work with the seven lines in the piece. Make as few crossings of exactly two lines as you can.
+++ A hint
One can do well by making many crossings with three lines.
+++ Another hint
Six rows of seven coins are a good model.
+++ Ours
With six triple crossings $21 - 6\cdot3 = 3$ pairs of lines are left, and they cross alone. The button *One solution* shows it: four lines cross in six points, and three more lines join these points in pairs. Nobody finds fewer than three, and we shall see why.
:::

## Counting pieces and corners

The lines cut the sheet into pieces. We count these, then we count their corners, and we compare.

:::try pieces
Show that $n$ lines, each two of which cross, cut the sheet into
$$1 + n + \sum_k (k-1)\,t_k$$
pieces.
+++ A hint
Draw the lines one after another. How many pieces does a new line cut in two?
+++ Another hint
A new line that meets the earlier ones in $s$ different points is itself cut into $s + 1$ parts, and each part cuts one piece in two.
+++ Ours
Without lines there is one piece. A new line that meets the lines before it in $s$ different points is cut by these points into $s + 1$ parts. Each part runs through one piece and cuts it in two. So $s + 1$ pieces are added.

All $n$ lines together add $n$ for the ones. The rest is the number of all pairs of a line and a crossing at which this line was not the first one to arrive. At a crossing of $k$ lines $k - 1$ of them arrive later. This gives the sum.
:::

Some of the pieces go on without end. Far away from all crossings each of the $n$ lines has two ends, and between neighbouring ends lies one endless piece. So there are $2n$ of them. Opposite each endless piece lies another, between the other ends of the same two lines.

The button *An endless field* in the picture above shows such a pair.

Now we glue: *an endless piece and the one opposite to it count as one field.* Each other piece is a field by itself. So the number of fields is
$$f = 1 + n + \sum_k (k-1)t_k - n = 1 + \sum_k (k-1)\,t_k.$$

:::try threecorners
Show that each field has at least three corners, if the lines do not all go through one point. (For a glued field the corners of both parts are counted together.)
+++ A hint
For a piece with an end this is quick. Two lines cross only once.
+++ Another hint
Take a glued field between the ends of the lines $g$ and $h$. Suppose each of its two parts has just one corner. Where is it? Then take a third line that does not go through this corner.
+++ Ours
*A piece without endless parts* is a polygon. With two corners it would lie between two lines that cross twice. So it has at least three.

*A glued field* lies between neighbouring ends of two lines $g$ and $h$, and opposite. The border of each part begins on $g$ and ends on $h$, so it has at least one corner. Suppose that both parts have only one. Then this corner is the crossing $S$ of $g$ and $h$ for both of them. The two parts are the full angle between $g$ and $h$ at $S$ and the angle opposite to it, and no other line enters them. But there is a line that does not go through $S$. Its two ends do not lie in the two parts, so they lie in the two other angles at $S$, one in each, since the line crosses $g$ and $h$ once. To get from one of these angles to the other without going through $S$, the line must cross one of the two parts. This is a contradiction. So the two parts have at least three corners together.
:::

Now the corners. Around a crossing of $k$ lines there are $2k$ corners of pieces.

:::try melchior
Put the counts together and show that
$$t_2 \ge 3 + t_4 + 2t_5 + 3t_6 + \cdots$$
+++ A hint
Count all corners in two ways.
+++ Another hint
$\sum_k 2k\,t_k \ge 3f$.
+++ Ours
There are $\sum_k 2k\,t_k$ corners in all, and each of the $f$ fields has at least three. So
$$\sum_k 2k\,t_k \ge 3 + 3\sum_k (k-1)\,t_k.$$
Bring everything to one side. The crossings of $k$ lines have the factor $2k - 3(k-1) = 3 - k$. So $\sum_k (3-k)\,t_k \ge 3$, that is
$$t_2 - t_4 - 2t_5 - 3t_6 - \cdots \ge 3.$$
The crossings of three lines are not in it. Their factor is $0$.
:::

:::law Melchior's inequality
Let $n \ge 3$ lines in the plane be given, each two of which cross, and which do not all go through one point. Then $t_2 \ge 3 + t_4 + 2t_5 + 3t_6 + \cdots$. So there are at least three points at which exactly two of the lines cross.
:::

Back on the first sheet: *if $n$ coins do not all lie on one line, at least three lines contain exactly two of them.* Eberhard Melchior published the inequality in 1940. Sylvester had asked in 1893 whether there is always one such line, the question was asked again in 1943, and Tibor Gallai answered it in 1944. That Melchior's result contained the answer was noticed later. That there is at least one such line is now called the theorem of Sylvester and Gallai.

:::try seventwo
Conclude, without coordinates, that seven coins on paper make at most six rows. What do you get for $n \ge 4$ coins?
+++ A hint
There are $21$ pairs of coins. At least three of them are not in a row.
+++ Ours
If all seven coins are on one line, there is no row. Otherwise at least three pairs lie alone on their line. The rows use three pairs each. So $3t_3 \le 21 - 3 = 18$ and $t_3 \le 6$.

For $n \ge 4$ coins in the same way
$$t_3 \le \frac13\Bigl(\frac{n(n-1)}2 - 3\Bigr).$$
For nine coins this is $11$, and we know from the calculation that $10$ is right. So the count does not see everything that the numbers see.
:::

:::read R:dev.geo.incidence.two.cut-out-piece | The cut-out piece
Another proof finds one line with exactly two coins by looking for a smallest distance. It is shorter, and it says less. The page also shows how many lines $n$ points have at least.
:::

The small plane with its seven points and seven lines satisfies the rule, and $t_3 = 7$, all others $0$. The inequality is false there. Where does the proof break? A line of three points has no shores. There are no pieces, no neighbouring ends, no angles. *That* is what the paper has.

How far can one go with more coins? Ben Green and Terence Tao proved in a paper of 2013 that for large $n$ there are always at least $\frac n2$ lines with exactly two of the coins, if the $n$ coins are not all on one line. For seven coins there can be three, as we saw, and for thirteen coins there can be six. No other exceptions are known.

:::found
Coins become lines and rows become triple crossings. The lines cut the sheet into fields, and if each two lines cross and they do not all go through one point, at least three crossings have only two lines. So coins that are not all on one line have at least three lines with exactly two of them. The proof uses that a line on paper has two shores.
:::

# Two colours
@ Can each line have both colours?

A game for one person. Paint each coin red or blue. You win if no line is of one colour, that is, if each line that goes through two or more coins has a coin of each colour.

With coins on a table that is hard to win. Take the seven coins with six rows and try it in your head. The lines with only two coins must have one of each. So first try the game where there is no table.

:::piece paint
:::

*Press a point to change its colour.* The lines are written under the circle, each as the list of its points. A line of one colour is marked.

:::try sevenpaint
Show that the game cannot be won with the seven points and their seven rows.
+++ A hint
One of the colours has at least four points. How many pairs do they make?
+++ Another hint
Four red points without a red row have six pairs in six different rows. How many red points can the seventh row have?
+++ Ours
One colour, say red, has at least four points. If it has five or more, these have at least $10$ pairs in only seven rows. So one row contains two red pairs, and then all its three points are red.

So let there be exactly four red points, and suppose that no row is red. Their six pairs lie in six different rows, each with two red points. Each point lies in three rows, so the red points have $4\cdot3 = 12$ places in all rows. These are used up by the six rows. The seventh row has no red point. It is blue.
:::

:::try thirteenpaint
Win the game with thirteen points. They stand round a circle, and there are thirteen lines with four points each. The first is $0, 1, 3, 9$, and the others arise by turning it.
+++ A hint
How many red points are needed at least, if each line shall have one? Each point lies on only four lines.
+++ Another hint
Six red and seven blue points are enough. Begin with a line, and exchange one of its points for others.
+++ Ours
For instance paint $0, 1, 2, 3, 8, 10$ red and the others blue. One goes through the thirteen lines and finds both colours on each.

These thirteen lines form a projective plane. The differences between two of the numbers $0, 1, 3, 9$, counted round the circle, are $1, 3, 9, 2, 8, 6$ and, the other way round, $12, 10, 4, 11, 5, 7$. Each of the numbers from $1$ to $12$ occurs once. So each two points lie on exactly one of the lines, and for the same reason each two lines have exactly one common point. Of the points $0, 1, 2, 5$ no three are on a line.
:::

So the rule alone does not decide the game. On paper something does.

:::try triangleproof
On paper, take coins that do not all lie on one line, and paint them. Change to the second sheet: now there are red and blue lines. What does it mean there to win? And what do you see if you walk once round a field and count how often the colour of the sides changes?
+++ A hint
To win means that at each crossing both colours meet.
+++ Another hint
The number of changes round a field is even. For a triangle it can be $0$ or $2$.
+++ Ours
A line of the first sheet through at least two coins is a crossing on the second. So one has won if *lines of both colours go through each crossing.*

Walk round a field. At each corner one goes from one side to the next, and the colour changes or it does not. After one round the colour is the same as at the beginning. So the number of changes is even. A field with three corners has at most $2$. A field with $k$ corners has at most $k$. For $k \ge 4$ we have $k \le 2k - 4$, and for $k = 3$ we have $2 = 2k - 4$. So in each case *a field with $k$ corners has at most $2k - 4$ changes.*

For a glued field this is also true. Its two parts are bordered by the ends of the same two lines $g$ and $h$. Walk along the first part from $g$ to $h$ and along the second from $h$ back to $g$. The changes happen at the corners, and one ends with the colour with which one began.
:::

Now the same corners can be counted at the crossings.

:::try colourproof
Finish the proof: on paper nobody can win, if the coins are not all on one line.
+++ A hint
How many changes are there round a crossing at which both colours meet? Opposite rays belong to the same line.
+++ Another hint
At least four. And how many in all fields together? You know the number of corners and the number of fields.
+++ Ours
*At a crossing.* Suppose that lines of both colours go through a crossing. Walk round it. In half a turn one goes from a ray of some line to the opposite ray of the same line, so one returns to the same colour and has met every line. So in half a turn the colour changes at least twice, and in a full turn at least four times. If one has won, then all crossings together have at least $4\sum_k t_k$ changes.

*In the fields.* A field with $k$ corners has at most $2k - 4$ changes. We add this over all fields. The number of all corners is $\sum_k 2k\,t_k$, and there are $f = 1 + \sum_k (k-1)t_k$ fields. So there are at most
$$2\sum_k 2k\,t_k - 4 - 4\sum_k (k-1)\,t_k = 4\sum_k t_k - 4$$
changes.

It is the same number, counted at the same corners. So $4\sum t_k \le 4\sum t_k - 4$. This is impossible.
:::

:::law The theorem of Motzkin and Rabin
Let finitely many points in the plane be painted red or blue, and let them not all lie on one line. Then there is a line that contains at least two of the points, and only points of one colour.
:::

Two colours matter. Three coins that are not on a line can be red, blue and green, and no line is of one colour.

Whoever paints a thousand coins on a wall, not all on one line, with two colours can be sure that somewhere a line is of one colour, and nobody has said where.

:::found
On paper one cannot paint coins that are not all on one line with two colours so that each line has both. In the plane with thirteen points one can. The proof counts changes of colour at the corners, once by fields and once by crossings.
:::

# Bent lines
@ Did the lines have to be straight?

Go back to the proofs with fields and colours and read them like a suspicious lawyer. Where did they use that the lines are straight?

:::try lawyer
Make a list of all facts about lines on a sheet that the proofs of the inequality of Melchior and of the theorem of Motzkin and Rabin use on the second sheet. Do not take more than is needed.
+++ A hint
What did we need when we drew a new line? What did we need at the ends?
+++ Another hint
How often do two lines cross, and what do they do there?
+++ Ours
These are enough.

- Each line comes from far away and goes far away. It does not meet itself, and it has two shores.
- Each two lines meet in exactly one point, and there they really cross, from one shore to the other.

The first gives the count of the pieces. From the second we get that two lines do not enclose a piece with two corners, that the ends of the lines far away come in an order which repeats after $n$ steps, and that a line which misses the crossing of $g$ and $h$ must run through one of the two angles. Nothing was measured, and nothing was straight.

*The order of the ends.* Cut off each line beyond its last crossings. The rest is a connected figure of finitely many arcs. Take a thin strip around it and fill the holes. This is a disc, and each of the $2n$ ends leaves it just once. On the border of the disc the two ends of a line $g$ are followed by the ends of the others. Each other line crosses $g$ once and so has one end on each shore of $g$. So between the two ends of $g$ there are $n - 1$ ends on either side. *After $n$ steps one is always at the other end of the same line.* Around a crossing of $k$ lines it is the same with a small disc: after $k$ steps one is on the other ray of the same line. In the proofs above this takes the place of "half a turn".
:::

So let a *family of bent lines* be finitely many curves on the sheet with these two properties. If they do not all go through one point, the inequality of Melchior and the theorem on two colours hold for them, with the same proofs.

:::law What only needs shores
Let $n \ge 3$ bent lines be given, each two of which cross exactly once, and which do not all go through one point. Then $t_2 \ge 3 + t_4 + 2t_5 + \cdots$. And if the lines are painted with two colours, there is a crossing through which only lines of one colour go.
:::

One could think that bent lines are only straight lines, badly drawn, and that each such picture can be pulled straight. Then nothing new would have been said.

## Light in water

Is there a plane with bent lines in which every two points still have one line? In 1902 the astronomer Forest Ray Moulton described one. Take the sheet with its two axes. Vertical lines stay as they are, and so do lines that run level or uphill, from left to right. A line that runs downhill is broken where it crosses the vertical axis. On the right of it, it is twice as steep as on the left.

:::try moulton
Show that through each two points there goes exactly one line of this kind.
+++ A hint
If both points are on the same side of the axis, only one side matters.
+++ Another hint
Let one point be on the left at $(x_1,y_1)$ and one on the right at $(x_2,y_2)$, with $y_2 < y_1$. How far does a line with the slope $m$ on the left go down between them?
+++ Ours
Two points one above the other have only the vertical line. Two points on the same side of the axis, or on it, have one straight line there, and it says how to go on. Now let $x_1 < 0 < x_2$. If $y_2 \ge y_1$, only an unbroken line will do, and there is one. If $y_2 < y_1$, the line runs downhill. With the slope $m < 0$ on the left its height changes between the points by
$$m(0 - x_1) + 2m(x_2 - 0) = m(2x_2 - x_1).$$
As $2x_2 - x_1 > 0$, there is exactly one $m$ for which this is $y_2 - y_1$, and it is negative.
:::

So the rule holds. Now lay the coins of Pappus with these lines.

:::piece bent
:::

*Pull the six coins on the two long lines*, and change between straight and broken lines. The three other coins are laid on the crossings, wherever they exist. If all three exist, the line through $L$ and $N$ is drawn, and the piece says whether $M$ lies on it, and if not, how far away it is. Otherwise it says that two lines are parallel.

With straight lines the three coins are in a row, wherever you pull, if only the three crossings exist. With broken lines they need not be. Leave the six coins where they are at the beginning and change to broken lines. Then eight rows are there, and the ninth is missing. If all nine coins lie on one side of the axis, the ninth row is there again, for on one side the lines are straight.

:::try unbendable
In the piece, leave the coins as they are at the beginning and change to broken lines. Take the nine bent lines, namely the two long lines, the six that cross over, and the line through two of the last three coins. Eight times three of them meet in a point, and the ninth time two of them meet and the third passes close by. Show that no nine straight lines meet in this way.
+++ A hint
Which theorem tells you what straight lines do?
+++ Ours
Suppose that there were nine straight lines which meet in threes in the same eight points. Two of them carry the coins $A$, $B$, $C$ and $A'$, $B'$, $C'$. The six others are the lines that cross over, and three crossings of pairs of them are $L$, $M$ and $N$. The ninth line goes through two of these. By the theorem of Pappus it goes through the third one as well. So the ninth time, too, three lines meet in a point. This is not the pattern that we have.
:::

:::read R:dev.geo.projective.moulton.half-of-glass | What do Pappus and Desargues know about numbers?
There the plane of Moulton is looked at from the side of the numbers: which of the two theorems belongs to which law of calculating.
:::

This picture cannot be pulled straight. Every single line of it can, and every pair, but not all nine together.

So the paper knows two different things. It knows *shores*: what a line separates and what lies between. This is common to straight and bent lines. And it knows *numbers*, with $cd = dc$ and with squares that are not negative. This one sees only with straight lines. The seventh row of seven coins is forbidden twice, once by each. The ninth row of Pappus comes only from the numbers.

Where exactly is the border? This is subtle. Among $n$ coins that are not all on one line there is always one that lies on many of the lines. For straight lines Zeye Han proved in 2017 that some coin lies on at least $\frac n3 + 1$ of them, and in October 2026 Matthew Kroeker and Ben Lund proved the like for coins that span a space of any dimension, also over the complex numbers. (What counts is the dimension of the space that the coins span, and not that of the space in which they lie.) It is conjectured that there is a fixed number $C$ such that some coin always lies on at least $\frac n2 - C$ of them. (This is called the *strong Dirac conjecture*.) On the second sheet this says that one of $n$ lines, not all through one point, has at least $\frac n2 - C$ crossings on it. For bent lines, which are called *pseudolines* in the literature, this is false. Lund, George Purdy and Justin Smith found families of $n$ bent lines in 2012 in which no line has more than $\frac{4n}9$ crossings. So if the conjecture is true, its proof must use that the lines are straight.

:::answer 2
The paper knows that a line has two shores. Take finitely many lines, each two of which cross exactly once, and not all through one point. Then the shores alone give that at least three crossings belong to exactly two of the lines, and that in two colours some crossing has lines of one colour only. Coins that are not all on one line become such lines on the second sheet. So at least three lines contain exactly two of the coins, and if the coins have two colours, some line through two or more of them has coins of one colour only. Bent lines that cross in this way have shores too, and for their crossings it is still true. That lines are straight is something else, and this is said by numbers. **Does all this still matter when there are very many coins?**
:::

:::found
The inequality and the theorem on colours also hold for bent lines, if each two of them cross exactly once and they do not all go through one point. The theorem of Pappus does not. In the plane of Moulton two points have one line, and yet its ninth row fails.
:::

# A line of their own
@ How many lines do very many coins have?

With seven coins three pairs were in no row, and so we had one row less than the rule allows. That is little. Now we take thousands of coins and ask for more than single lines.

If you throw a hundred coins on a table, almost surely no three are on a line, and each of the $4950$ pairs has a line of its own. If you lay all but one on a line, there are only $100$ lines. What is possible in between?

The rule gives a first answer. [At least as many lines as coins](A:comb.algebraic.lines), whenever they do not all lie on one line, in every plane whatever. Can it really be so few, without most of the coins being on one line?

:::piece own
:::

*Choose a size and a way to lay the coins.* The bar shows how many of the pairs lie on lines with two coins, with three, with four, and so on. The richest line is named as well.

:::try smallplane
Let $p$ be a prime number. Take all $p^2$ points of the plane of remainders modulo $p$. How many lines are there, how many points does each have, and through how many lines does each point go?
+++ A hint
Lines are $y = mx + c$ and $x = c$.
+++ Ours
There are $p^2$ lines $y = mx + c$ and $p$ lines $x = c$, in all $p^2 + p$. Each has $p$ points. Through each point go $p + 1$ lines, one for each slope and the vertical one. So with $n = p^2$ points there are only $n + \sqrt n$ lines, no line has more than $\sqrt n$ of the points, and all are treated alike.
:::

So in the small plane, for $p \ge 3$, no pair has a line of its own. Each line must serve $\frac{p(p-1)}2$ pairs. On paper this economy is impossible, and it is not a matter of a few lines.

## Too many meetings

Take $n \ge 1$ coins and $m \ge 1$ lines on paper, and count the *meetings*, that is the pairs of a coin and a line on which it lies. Each piece of a line between two neighbouring coins on it is a stroke that joins two coins. So the coins and strokes are a drawing. A line with $k \ge 1$ coins has $k - 1$ strokes. So there are as many strokes as meetings, less one for each line that contains a coin. If there are many more meetings than lines, there are many strokes. Two coins are joined by at most one stroke, no stroke goes through a third coin, and strokes with a common end do not cross. Now [such a drawing with $e$ strokes has at least $\frac{e^3}{64n^2}$ crossing pairs](A:comb.probabilistic.crossing), if $e \ge 4n$, however one draws it. And strokes of our drawing cross at most as often as lines do, that is at most $\frac{m(m-1)}2$ times. So there cannot be too many meetings. This is the way of László Székely, and it leads to a famous theorem.

:::law The theorem of Szemerédi and Trotter
Let $n \ge 1$ points and $m \ge 1$ lines in the plane be given. [The number of meetings](A:comb.probabilistic.incidences) is at most $4(mn)^{2/3} + m + 4n$.
:::

Again nothing here is straight. The proof needs the sheet, and that two lines have at most one common point. In the small plane there would be about $n^{3/2}$ meetings of $n$ points and as many lines, far more than $n^{4/3}$. But nobody can draw it.

:::read R:dev.geo.incidence.meet.thousand-and-nine | A thousand and nine
The whole proof, with coins that are thrown to decide which points stay in the drawing.
:::

:::try richlines
Let $k \ge 2$. Show that at most $\frac{512\,n^2}{(k-1)^3} + \frac{8n}{k-1}$ lines contain at least $k$ of the $n$ coins.
+++ A hint
If there are $m$ such lines, how many meetings are there at least?
+++ Another hint
$(k-1)\,m \le 4(mn)^{2/3} + 4n$. One of the two terms on the right is at least half of the left side.
+++ Ours
Let $m$ be the number of these lines. If $m = 0$, there is nothing to show. So let $m \ge 1$. Each has at least $k$ meetings, so $km \le 4(mn)^{2/3} + m + 4n$. Hence $(k-1)m \le 4(mn)^{2/3} + 4n$. So one of the two terms on the right is at least $\frac{(k-1)m}2$.

If it is $4n$, then $m \le \frac{8n}{k-1}$. If it is $4(mn)^{2/3}$, then $m^{1/3} \le \frac{8n^{2/3}}{k-1}$, so $m \le \frac{512\,n^2}{(k-1)^3}$. In both cases the bound holds.
:::

For comparison, count pairs only. A line with $k$ coins uses $\frac{k(k-1)}2$ pairs, and so there are at most $\frac{n(n-1)}{k(k-1)}$ such lines. This is what the rule knows, and the small plane reaches it for $n = p^2$ and $k = p$, with its $p(p+1)$ lines. On paper, as long as $k$ is not greater than $\sqrt n$, we have $\frac{8n}{k-1} \le \frac{8n^2}{(k-1)^3}$, so there are at most $\frac{520\,n^2}{(k-1)^3}$ such lines. Up to a fixed factor the paper divides once more by $k$. This one factor changes everything.

So lines of middle size are few, and they serve few pairs. This is the whole secret, and now it is counted.

:::try lonelypairs
Let $K$ be a large number. Count the pairs of coins that lie on lines with at least $K$ and fewer than $\frac nK$ coins. Show that there are at most $\frac{C\,n^2}K$ of them, with a number $C$ that depends on nothing.
+++ A hint
Sort the lines by size: from $k$ to $2k$ coins, for $k = K, 2K, 4K, \dots$ as long as $k < \frac nK$.
+++ Another hint
A line with fewer than $2k$ coins has fewer than $2k^2$ pairs. How many such lines are there? Then add up two geometric series.
+++ Ours
Let $K \ge 2$. If $K \ge \frac nK$, there are no such lines. So let $K < \frac nK$. Take the lines with at least $k$ and fewer than $2k$ coins. As $k - 1 \ge \frac k2$, there are at most $\frac{4096\,n^2}{k^3} + \frac{16n}k$ of them, and each has fewer than $2k^2$ pairs. Together these are at most
$$\frac{8192\,n^2}k + 32\,nk$$
pairs. Now add for $k = K, 2K, 4K, \dots$ below $\frac nK$. The first terms add up to at most $\frac{16384\,n^2}K$, because each is half of the one before. The second ones double each time, so their sum is less than twice the last one, less than $64\,n\cdot\frac nK$. So $C = 16448$ will do.
:::

If $K$ is large enough, this is only a small part of all pairs. So most pairs lie either on lines with few coins or on lines with a fixed part of all coins.

:::try beck
Show that there is a number $c > 0$ such that for all $n$ coins on paper, $n \ge 2$, one of two things is true: some line contains at least $cn$ of the coins, or there are at least $cn^2$ different lines through two or more of them.
+++ A hint
There are at least $\frac{n^2}4$ pairs. Choose $K$ such that the lines of middle size serve at most half of these.
+++ Another hint
If no line has at least $\frac nK$ coins, then all other pairs lie on lines with fewer than $K$ coins.
+++ Ours
There are $\frac{n(n-1)}2 \ge \frac{n^2}4$ pairs. Choose $K = 8C$ with $C = 16448$. Then lines with at least $K$ and fewer than $\frac nK$ coins serve at most $\frac{n^2}8$ pairs.

Suppose that no line has $\frac nK$ or more coins. Then at least $\frac{n^2}8$ pairs lie on lines with fewer than $K$ coins. Each of these serves fewer than $\frac{K^2}2$ pairs. So there are at least $\frac{n^2}{4K^2}$ such lines. The number $c = \frac1{4K^2}$ is good for both cases.
:::

:::law The theorem of Beck
There is a number $c > 0$ with this property. Of $n \ge 2$ points in the plane either at least $cn$ lie on one line, or there are at least $cn^2$ different lines through two or more of them.
:::

Our $c$ is absurdly small, and nobody believes that it is anything like the truth. The form of the sentence is what counts. *If $n$ coins on paper have fewer than $cn^2$ lines, then a fixed part of all coins is on one line.* The plane modulo $p$ has $n = p^2$ points and only $p^2 + p$ lines, and a line has only the part $\frac1p$ of the points. So whatever $c > 0$ one takes, both statements are false there as soon as $p$ is large enough.

:::try busycoin
Show that there is a number $c' > 0$ such that among $n \ge 3$ coins on paper, not all on one line, there is always a coin that lies on at least $c'n$ of the lines.
+++ A hint
In the first case of Beck's theorem look at a coin outside the long line.
+++ Another hint
In the second case add up over all coins the number of lines on which they lie.
+++ Ours
Suppose that a line contains at least $cn$ of the coins. There is a coin outside it. The lines from this coin to those on the line are all different. So it lies on at least $cn$ lines.

Otherwise there are at least $cn^2$ lines, each with two or more coins. So there are at least $2cn^2$ meetings, and one of the $n$ coins has at least $2cn$ of them. So $c' = c$ will do.
:::

In the small plane each point lies on $\sqrt n + 1$ lines. The proofs about meetings, rich lines and Beck's theorem also work for bent lines, if each two coins have a line of the family and two lines never have more than one common point. In the plane of Moulton this is so. The best possible number $c'$ may depend on whether the lines are straight.

:::found
On paper lines of middle size serve only few pairs of coins. So either a fixed part of all coins lies on one line, or there are about as many lines as pairs. This holds with one fixed number $c$ for all sets of coins. For the small planes no fixed number will do: if $p$ is large, the plane modulo $p$ has neither a line with the part $c$ of its points nor $cn^2$ lines. The proof needs crossings, and no straight lines.
:::

# Hit every line
@ Does the small plane know something, too?

The paper has won each time. It knew of shores and of crossings, and the small plane had nothing to say. That is unfair. We have asked only questions for the paper.

Here is another one. How many points must one mark so that *every* line contains a marked point? (Such a set is called a *blocking set*.) On paper no finite number is enough. In the small plane it is a game.

:::piece hit
:::

*Press a cell to mark it.* The board is the plane of remainders modulo $5$. It has $25$ points and $30$ lines. The piece counts the lines without a marked point, and on request shows one of them.

:::try nine
Hit all $30$ lines with as few points as you can.
+++ A hint
Mark a whole line. Which lines are not hit?
+++ Another hint
Only the other lines parallel to it. How many are these?
+++ Ours
Mark all $5$ points of one line. Each line that is not parallel to it is hit. The $4$ other parallels need one more point each. That makes $9$ points. In general one needs $p + (p-1) = 2p - 1$ points in this way.
:::

Can eight points do it? On this small board a count decides. Suppose that eight marked points hit all lines. If all five points of a line were marked, only three marks would be left for the four other parallels. If just four points of a line were marked, five other lines would go through its fifth point, and there would be only four marks to hit them. So no line has more than three marks. Now take five parallel lines. They share the eight marks, and each gets one, two or three. The most pairs of marks on a common line arise from $3, 2, 1, 1, 1$, and these are $3 + 1 = 4$. There are six directions, so at most $24$ pairs of marks have a line. But eight marks make $28$ pairs, and each pair has a line.

So nine is best modulo $5$. Is $2p - 1$ best for every prime number $p$? We shall prove it for the plane of remainders, and the proof needs the numbers. If one only knows the rule that two points have one line, and that lines are parallel or cross, there is no such bound for all sizes of planes, as we shall see.

## A polynomial that is nearly always zero

Let $S$ be a set of points that hits every line. We may move everything so that $0 = (0,0)$ belongs to $S$. A line that does not go through $0$ has an equation $ax + by = 1$, with remainders $a$, $b$ that are not both $0$. And each such pair $(a,b)$ gives a line.

:::try polynomial
Write down a polynomial in the two unknowns $a$ and $b$ that is $0$ for all pairs $(a,b)$ except $(0,0)$, and not for $(0,0)$. It should have the degree $|S| - 1$.
+++ A hint
Each point $(s,t)$ of $S$ says something about the lines $ax + by = 1$ on which it lies.
+++ Another hint
A product is $0$ if one of its factors is.
+++ Ours
Take
$$f(a,b) = \prod_{(s,t)} (sa + tb - 1),$$
the product over all points $(s,t)$ of $S$ other than $(0,0)$. If $(a,b) \ne (0,0)$, then $ax + by = 1$ is a line, and some point $(s,t)$ of $S$ lies on it. It is not $(0,0)$. So one factor is $0$. For $a = b = 0$ each factor is $-1$, and the product is $1$ or $-1$. The number of factors is $|S| - 1$, and each has the degree $1$. The terms of the highest degree are the product of all $sa + tb$. None of these factors is the zero polynomial, and so their product is not zero either, because the remainders modulo $p$ can be divided. So the degree is exactly $|S| - 1$.
:::

So we want to know how small the degree of such a polynomial can be. In one unknown one can say it at once. A polynomial that is $0$ at $p - 1$ places and is not zero altogether has at least the degree $p - 1$. In two unknowns there are far more places.

:::try degree
Let $f$ be a polynomial in $a$ and $b$ with remainders modulo $p$ as coefficients. Let it be $0$ at all pairs of remainders except $(0,0)$, and not at $(0,0)$. Show that its degree is at least $2(p-1)$.
+++ A hint
For all remainders $a^p = a$. So in $f$ one can replace $a^p$ by $a$ again and again. The values stay the same, and the degree does not grow.
+++ Another hint
The polynomial $(1 - a^{p-1})(1 - b^{p-1})$ has the same zeros. Compare it with the shortened $f$.
+++ Another hint
A polynomial that has degree less than $p$ in each of the two unknowns and is $0$ at all pairs is the zero polynomial.
+++ Ours
*Shortening.* For each remainder $a \ne 0$ we have $a^{p-1} = 1$. For multiplication by $a$ only changes the order of the remainders $1, \dots, p-1$. So the product of all of them is equal to $a^{p-1}$ times itself, and one can divide by it. Hence $a^p = a$ for each remainder, also for $0$. So replace $a^p$ by $a$ and $b^p$ by $b$ wherever possible. The values do not change, the degree does not grow, and in the end each unknown has only exponents up to $p - 1$. Call the result $g$.

*Values decide.* Let $h$ be a polynomial with exponents up to $p - 1$ in each unknown and with the value $0$ everywhere. Write it as $h = h_0(b) + h_1(b)a + \dots + h_{p-1}(b)a^{p-1}$. For each fixed $b$ this is a polynomial in $a$ of degree less than $p$ with $p$ zeros. So all $h_i(b)$ are $0$. This holds for each $b$, and the $h_i$ also have degree less than $p$. So all their coefficients are $0$, and $h$ is the zero polynomial.

*Comparison.* Let $c = f(0,0) \ne 0$. The polynomial $c\,(1 - a^{p-1})(1 - b^{p-1})$ has at $(0,0)$ the value $c$. At all other places it is $0$, since $a^{p-1} = 1$ for $a \ne 0$. So it has the same values as $g$, and by the second step it is equal to $g$. But it contains the term $c\,a^{p-1}b^{p-1}$ of degree $2(p-1)$. So $f$ has at least this degree.
:::

:::law To hit every line
Let $p$ be a prime number. A set of points in the plane of remainders modulo $p$ that contains a point of each line has at least $2p - 1$ points. Two lines that cross, with all their points, show that this is enough.
:::

So the nine points are only one case of many. Robert Jamison, and Andries Brouwer with Alexander Schrijver, found this independently in the 1970s, and for every finite field.

Where did we use more than the rule? At the very beginning. We wrote each line that does not go through $0$ as $ax + by = 1$, and the factor $sa + tb - 1$ says that a point lies on it. This needs a plane whose points are pairs of numbers and whose lines have equations of the first degree. With the rule alone there are names for points and lines, but no polynomial.

And here it really makes a difference. There are finite planes that obey the rule, with exactly one parallel through each point outside a line, and that have no numbers behind them. In some of them fewer points are enough. Jan De Beule, Tamás Héger, Tamás Szőnyi and Geertrui Van de Voorde found planes with $q$ points on each line in which about $\frac43 q$ points hit every line, instead of $2q - 1$. These numbers $q$ need not be primes. So the rule alone does not give the bound $2q - 1$ for every plane with $q$ points on each line. For the planes of remainders it is something that the numbers know, and it needs no shores, no order and no paper.

The theorem of Pappus holds in the small plane, too, with the same calculation as on paper.

$$\begin{array}{l|ccc}&\text{small}&\text{bent}&\text{paper}\\\hline n\text{ points, }n\text{ lines}&\text{yes}&\text{yes}&\text{yes}\\\text{Melchior}&\text{no}&\text{yes}&\text{yes}\\\text{one colour}&\text{no}&\text{yes}&\text{yes}\\\text{Beck}&\text{no}&\text{yes}&\text{yes}\\\text{Pappus}&\text{yes}&\text{no}&\text{yes}\end{array}$$

A *no* says that the theorem fails in some of these planes. In the row of Beck it says that no single number $c > 0$ is good for all small planes. *One colour* is the theorem on two colours. The first row says that there are at least as many lines as points. The points are never all on one line in the first three rows. In the column *bent* the rows of Melchior and of one colour speak of crossings: each two bent lines cross exactly once, and they do not all go through one point. The two rows on the number of lines speak of coins, each two of which have a line of the family, and each two lines have at most one common point, as in the plane of Moulton. The $2p - 1$ points are not in the table, because on paper no finite number of points hits every line.

:::answer 3
There are three sources. The rule that two points have one line gives a little, everywhere. Shores give the missing rows, the colours and the many lines, also when the lines are bent. Numbers give Pappus and the $2p - 1$ points, also when there are no shores. **Are there more sources than these three?**
:::

:::found
In the plane of remainders modulo $p$ one needs exactly $2p - 1$ points to hit every line. The proof turns points into factors of a polynomial. It uses numbers, and it uses neither order nor paper.
:::

# Your turn
@ Which source does it come from?

## Four problems

For each of them, first ask what is used: the rule, the shores or the numbers.

:::try fourtriangles
Let $n \ge 3$ lines be given on paper, each two of which cross, and let no three go through one point. As before, an endless piece and the one opposite to it count as one field. Show that at least four fields have exactly three corners. Show that for $n = 3$ and $n = 4$ there are exactly four.
+++ A hint
Now $t_2 = \frac{n(n-1)}2$ and all other $t_k$ are $0$. How many corners are there, and how many fields?
+++ Another hint
Give a field with $k$ corners the number $4 - k$ and add up.
+++ Ours
Let $t = t_2$ be the number of crossings. Each has four corners, so there are $4t$ corners. There are $f = 1 + t$ fields. Give each field with $k$ corners the number $4 - k$. The sum over all fields is
$$4f - 4t = 4.$$
Only fields with three corners have a positive number, namely $1$. So there are at least four of them.

For $n = 3$ there are $f = 4$ fields, and all have three corners. For $n = 4$ there are $7$ fields. None has more than four corners, as we show now. So four are triangles and three have four corners.

*A field uses each line for at most one side.* (In a glued field the two ends of $g$ together count as one side, and so do the two ends of $h$. Then it has as many sides as corners.) Walk along a line and note for each of its parts on which shores of the other lines it lies. At each crossing one shore changes, and it never changes back. So no two parts have the same list, and only the two ends have opposite lists. But two sides of one field on the same line would have equal or opposite lists. So with four lines a field has at most four sides.

 The proof used only shores. So the statement also holds for bent lines.
:::

:::try whichprimes
For which prime numbers $p$ less than $20$ do eight points with eight rows exist in the plane of remainders modulo $p$? Find a rule for all $p$ greater than $3$.
+++ A hint
One needs a remainder $u$ with $u^2 - u + 1 = 0$. Calculate $u^3$.
+++ Another hint
$(u+1)(u^2 - u + 1) = u^3 + 1$. So $u^3 = -1$. Which numbers can be the order of $u$, and what does the order divide?
+++ Ours
As for the eight coins on paper, such points give a remainder $u$ with $u^2 - u + 1 = 0$. Conversely, let $u$ be such a remainder. Then $u$ is neither $0$ nor $1$, since both give $1$. With $t = u - 1$ and $B = (u,1,u)$ the eight arrows have the eight rows, and they are different points, because $u$, $t$ and $1 - u$ are not $0$. No line contains four of them. For two of the four would be in a row, so the line would contain this row and another coin. This coin is in rows with two of the three, and these rows would bring two more coins. Each coin outside would be in a row with two of these six. So all eight would be on the line, but $1$, $3$ and $A$ are not. (We have arrows here, and want points of a plane that does not go through $0$. A plane through $0$ has an equation $ax + by + cz = 0$, and equations that are multiples of each other give the same plane. So there are $\frac{p^3-1}{p-1} = p^2 + p + 1$ planes through $0$. The equations that hold for one given arrow are given by two free numbers, so $\frac{p^2-1}{p-1} = p + 1$ of these planes contain it. For eight arrows this makes $8(p+1)$. The eight rows use $24$ of the $28$ pairs, so eight planes contain three of the arrows and were counted three times, and four planes contain two and were counted twice. So $8(p+1) - 16 - 4 = 8p - 12$ planes contain one of the arrows. As $p^2 - 7p + 13 > 0$, some plane through $0$ contains none of the arrows. The sheet parallel to it is a plane of remainders, and it meets all eight.)

For $p = 2$ both remainders give $1$, so there is none. For $p = 3$ take $u = 2$. Let $p > 3$. From $u^2 - u + 1 = 0$ we get $u^3 = -1$. So $u^6 = 1$ and $u^3 \ne 1$. If $u^2 = 1$, then $u - 1 = u^2 = 1$, so $u = 2$ and $u^2 - u + 1 = 3 \ne 0$. So $u^2 \ne 1$. So $u$ has the order $6$. As $u^{p-1} = 1$, it follows that $6$ divides $p - 1$. Conversely, let $6$ divide $p - 1$. The polynomial $a^{(p-1)/3} - 1$ has at most $\frac{p-1}3$ zeros. So there is an $a \ne 0$ for which $v = a^{(p-1)/3}$ is not $1$. But $v^3 = a^{p-1} = 1$, so $(v - 1)(v^2 + v + 1) = 0$ and $v^2 + v + 1 = 0$. Then $u = -v$ satisfies $u^2 - u + 1 = 0$.

So the primes are $3$ and those that leave the remainder $1$ when divided by $6$. Below $20$ these are $3$, $7$, $13$ and $19$. The source is the numbers alone.
:::

:::try allbutone
How many lines does one need in the plane of remainders modulo $p$ to cover all points except one, so that no line goes through this one point?
+++ A hint
With two directions it can be done with $2(p-1)$ lines.
+++ Another hint
Multiply the equations of the lines. What can you say about this polynomial?
+++ Ours
Let the exception be $(0,0)$. The $p - 1$ lines $x = c$ and the $p - 1$ lines $y = c$ with $c \ne 0$ cover all other points and avoid it. So $2(p-1)$ lines are enough.

Fewer are not. A line that avoids $(0,0)$ has an equation $ax + by - 1 = 0$. Multiply the left sides of all the lines. The product is a polynomial in $x$ and $y$ that is $0$ at each point except $(0,0)$, and there it is $1$ or $-1$. By what we have shown its degree is at least $2(p-1)$. And its degree is at most the number of lines.
:::

:::try shadow
Two triangles $ABC$ and $A'B'C'$ lie on paper so that the lines $AA'$, $BB'$ and $CC'$ are different and go through one point $S$. The point $S$ is none of the six corners, no corner is the same for both triangles, and corresponding sides are different lines. Suppose that $AB$ and $A'B'$ cross in $Z$, that $BC$ and $B'C'$ cross in $X$, and $CA$ and $C'A'$ in $Y$. Show, without any calculation, that $X$, $Y$ and $Z$ lie on one line. Is this true with the broken lines of Moulton?
+++ A hint
Look at the drawing as a picture of something in space. Three rays go out from $S$, and they need not lie in one plane.
+++ Another hint
In space the two triangles lie in two planes. Where do the lines $AB$ and $A'B'$ cross then?
+++ Ours
*In space.* Let three rays go out from a point $S$ that do not lie in one plane. Put $A$, $A'$ on the line of the first, $B$, $B'$ on that of the second, $C$, $C'$ on that of the third. Suppose that the planes $ABC$ and $A'B'C'$ are different. The lines $AB$ and $A'B'$ lie in one plane, that of the first two rays. So if they cross, their crossing lies in the plane $ABC$ and in the plane $A'B'C'$. The same is true for the two other pairs. Two different planes have only one line in common, and so all three crossings lie on it.

*On paper.* Hold a lamp at a point $L$ above the paper, not on it, and lift the picture off. We leave $S$, $A$, $A'$, $B$, $B'$ where they are. We choose a point $C_1 \ne C$ on the line $LC$, very near to $C$. The line $LC'$ lies in the plane of $L$, $S$ and $C$. It crosses the line $SC$ in $C'$. So it also crosses the line $SC_1$, in a point $C_1'$ near $C'$, if $C_1$ is near enough to $C$. The shadow of $C_1$ is $C$, and that of $C_1'$ is $C'$. In the same way $BC$ and $B'C'$ cross in $X$, and so $BC_1$ and $B'C_1'$, which lie in one plane through $S$, cross in a point $X_1$ near $X$. And $C_1A$ and $C_1'A'$ cross in a point $Y_1$ near $Y$. One choice of $C_1$ is good for all three crossings.

The triangles $ABC_1$ and $A'B'C_1'$ lie in different planes, because these planes meet the paper in the different lines $AB$ and $A'B'$. So $Z$, $X_1$ and $Y_1$ lie on the common line $\ell$ of the two planes. This line does not go through $L$. For otherwise the plane $ABC_1$ would contain $L$ and $C_1$, and so also $C$. But it meets the paper only in the line $AB$, and $C$ is not on that line.

So there is one plane through $L$ and $\ell$, and it meets the paper in a line. On this line lie $Z$ and the shadows of $X_1$ and $Y_1$. The shadow of $X_1$ is on $BC$ and on $B'C'$, so it is $X$. In the same way the shadow of $Y_1$ is $Y$.

*With broken lines* it is false in general, and Moulton made his plane to show this. The library has [an example](A:geo.projective.moulton).

Is the space around the paper a fourth source, then? No. The fact is the theorem of Desargues, here for a point $S$ and crossings that lie on the paper. It also has two forms with parallels. [A plane in which these hold has numbers](A:geo.coordinates.theorem), though perhaps with $cd \ne dc$. So the space around the paper shows us the numbers from another side.
:::

## Still open

Is it true for all $n$ except $7$ and $13$ that $n$ coins, not all on one line, have at least $\frac n2$ lines with exactly two of them? Green and Tao have proved it for all large $n$.

Is there a fixed number $C$ such that among $n$ coins, not all on one line, some coin always lies on at least $\frac n2 - C$ of the lines? In December 2026 the best bound that we know of is $\frac n3 + 1$, by Zeye Han.

The rule alone still has its own secrets. Take a finite plane with $q$ points on each line and exactly one parallel through each point outside a line. Such planes are known for every power $q$ of a prime number, and for no other $q$. Nobody knows whether there is one with $q = 12$. (With the points of the horizon it would be a projective plane with $13$ points on each line.)

:::ours
A sheet of paper knows more about points and lines than the rule that two points have one line.

It knows *shores*. A line cuts it in two, and lines cut it into fields with corners. So if the coins are not all on one line, some lines contain exactly two of them, and two colours are not enough. And very many coins have very many lines, unless a fixed part of them lies on one. Much of this remains true if the lines are bent. If each two cross exactly once and they do not all go through one point, some crossings belong to exactly two of them, and two colours are not enough for the lines. And if each two bent lines have at most one common point and each two coins have a bent line, the theorem of Beck still holds: one of them contains a fixed part of the coins, or very many of them contain two or more coins.

It knows *numbers*. Each drawing asks for equations, and for coins that do not fall together and are not in a row by accident. The paper has just the drawings for which the real numbers can do both. So the ninth row of Pappus comes by itself. Bent lines know nothing of it. The small planes do, which have numbers without shores, and they have theorems of their own.

The rule and these two were enough for everything that we have seen, and the space around the paper only showed the numbers once more.
:::
