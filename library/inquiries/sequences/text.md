title: The torn receipt
question: What does an exact sequence say?
design: sequences
needs: vector spaces and dimension, linear maps with kernel and image, whole numbers and remainders, polynomials, how to follow a proof
colour: #86305f
form: chapters

# The torn receipt
@ Only the sums are left. What do they still know?

A market stall keeps a table. Each row belongs to one kind of fruit and each column to a day. In the fields stands how many crates were sold. On the right there is the sum of each row and below the sum of each column. Then somebody spills coffee, and the whole inside is gone. Only the edge can be read.

:::piece receipt
:::

*Press a field to add one crate, or to take one away.* On the edge stand the old sums. Where your table has another sum, it is marked.

Three questions come up at once. Can one find the table again? If not, in what can two tables differ that have the same edge? And would any edge do, or can one see of some edges that there was never a table with them?

Let there be $m$ rows and $n$ columns. In the fields we allow all whole numbers, negative ones too, for returned fruit.

:::try edge
For which numbers $r_1, \dots, r_m$ and $c_1, \dots, c_n$ is there a table of whole numbers with these sums of the rows and columns?
+++ A hint
What do you get if you add all the $r_i$? And all the $c_j$?
+++ Another hint
Fill everything except the last row and the last column with $0$. What has to stand in the rest?
+++ Ours
Exactly if $r_1 + \dots + r_m = c_1 + \dots + c_n$. Both sums count all crates, so the condition is necessary.

If it holds, put $0$ into all fields outside the last row and the last column. In the last column put $r_i$ into the row $i$, for $i < m$, and in the last row put $c_j$ into the column $j$, for $j < n$. Into the corner put the number that makes the last row right, $r_m - (c_1 + \dots + c_{n-1})$. Then the last column has the sum
$$r_1 + \dots + r_{m-1} + r_m - c_1 - \dots - c_{n-1} ,$$
and this is $c_n$, since all the $r_i$ and all the $c_j$ have the same sum.
:::

So there is one condition and no other. Whoever reads an edge and finds the same total twice knows that there is a table for it. Now for the other question. Two tables with the same edge differ by a table in which all sums are $0$. Let us call such a table *silent*.

:::try silent
Find a silent table that is not $0$, with as few fields other than $0$ as possible. Show that one gets each silent table from tables of this kind by adding and subtracting. How many fields of a silent table can one choose freely?
+++ A hint
If there is a $1$ in one field, something has to make up for it in its row, and something in its column.
+++ Another hint
Given a silent table, use one corner of a rectangle to remove the number in a field. Put the opposite corner into the last row and the last column.
+++ Ours
Take two rows and two columns. Where they cross put $1$ and $-1$ in the first of the rows, $-1$ and $1$ in the second. All sums are $0$. With fewer than four fields it is impossible: in each row and each column with something in it there are at least two such fields.

Let a silent table be given. For each field outside the last row and the last column let $x$ be its number. Subtract $x$ times the rectangle with a $1$ in this field and its opposite corner in the last row and last column. In the end all fields outside the last row and column are $0$. The table is still silent, so the last column and the last row are $0$ as well, and at last the corner. So the table is a sum of rectangles.

And one can choose the $(m-1)(n-1)$ fields outside the last row and the last column as one likes. The rest then follows.
:::

:::law What the edge of a table knows
Let $m, n \ge 1$. Whole numbers $r_1, \dots, r_m$, $c_1, \dots, c_n$ are the sums of a table of whole numbers exactly if both lists have the same total. Two tables have the same sums exactly if they differ by a silent table. A silent table is known from its $(m-1)(n-1)$ fields outside the last row and the last column, and these can be chosen freely.
:::

In the proof we only added and subtracted. So the same holds for real numbers, for remainders, and in every commutative group. With remainders modulo $2$ it is a trick.

:::try cards
Somebody lays out $25$ cards in a square, some face up, others face down, as they like. You say "let us make it a little harder" and add a sixth row and a sixth column. Then you look away. One card is turned over. You turn round and say at once which one it was. How?
+++ A hint
You may choose the additional cards so that all rows and columns have something in common.
+++ Ours
Choose the sixth card in each row so that the row has an even number of cards face up, and in the same way for the columns. The card in the corner has to serve for the sixth row and for the sixth column, and it can do both: the total in the sixth column and the total in the sixth row are both even or both odd, just as all $25$ cards have an even or an odd number face up. This is the condition on the edge.

If one card is turned over, exactly one row and exactly one column become odd. They cross at the card.
:::

# Arrive and vanish
@ How does one say "this is everything"?

What we found can be written in one line. Let $T$ be the group of all tables, $K$ the group of the silent ones, $S$ the group of all edges, that is, of all lists of $m + n$ whole numbers, whether they come from a table or not. Then there are maps
$$0 \to K \to T \to S \to \mathbb Z \to 0 .$$
The first arrow regards a silent table as a table. The second takes the sums. The third takes the total of the rows minus the total of the columns. At the ends there stands the group that has only the element $0$.

:::law The word
Let $A \xrightarrow{f} B \xrightarrow{g} C$ be maps between commutative groups that respect addition. They are *exact* at $B$ if exactly those elements of $B$ go to $0$ in $C$ that come from $A$. A longer row of such maps is exact if it is exact at each place between two arrows.
:::

At $T$ this says: what is silent is a silent table, which is no surprise, for we defined $K$ in this way. At $S$ it says something: an edge comes from a table exactly if its totals are equal. So *exact* contains two sentences. Everything that arrives vanishes at the next step. That is mostly easy. And nothing vanishes unless it has arrived. That is the work.

:::try zeros
What does exactness say at $K$, and what does it say at $\mathbb Z$? What does it say in general if $0$ stands before an arrow, or behind it, or on both sides?
+++ A hint
What can come from a group that has only $0$? And what becomes of an element that is sent into it?
+++ Ours
From $0$ only $0$ arrives. So in $0 \to A \to B$ only $0$ may be sent to $0$: different elements go to different ones. At $K$ it says that a silent table other than $0$ is not $0$ as a table.

In $B \to C \to 0$ everything in $C$ vanishes, so everything in $C$ has to arrive: the map reaches all of $C$. At $\mathbb Z$ it says that every whole number is a difference of totals. Of course it is: take one row sum equal to the number, and the rest $0$.

If $0$ stands on both sides, $0 \to A \to B \to 0$, then the map does both. It is a bijection, and $A$ and $B$ are the same up to names.
:::

:::try three-rows
In each of these rows the first arrow multiplies and the second takes the remainder. Which one is exact in the middle, and what is wrong with the others?
$$\mathbb Z \xrightarrow{\cdot 2} \mathbb Z \to \mathbb Z/2, \qquad \mathbb Z \xrightarrow{\cdot 6} \mathbb Z \to \mathbb Z/2, \qquad \mathbb Z \xrightarrow{\cdot 2} \mathbb Z \to \mathbb Z/6 .$$
+++ A hint
In each case list what arrives and what vanishes.
+++ Ours
The first. The even numbers arrive, and the even numbers vanish.

In the second all that arrives vanishes, but too much vanishes: the number $2$ has not arrived. In the third $2$ arrives and does not vanish. But everything that vanishes, the multiples of $6$, has arrived.
:::

Now read such a row as if it were about equations. Someone asks: for which $b$ can one solve $f(x) = b$, and how many solutions are there?

:::law How to read an exact row
Let $D \xrightarrow{e} A \xrightarrow{f} B \xrightarrow{g} C$ be exact at $A$ and at $B$, and let $b$ be in $B$. The equation $f(x) = b$ has a solution exactly if $g(b) = 0$. If $x$ is a solution, then the solutions are exactly the $x + e(d)$ with $d$ in $D$.
:::

*Proof.* The first sentence is exactness at $B$. For the second, $f(x') = b = f(x)$ says $f(x' - x) = 0$, and by exactness at $A$ this says that $x' - x = e(d)$ for some $d$. $\square$

So $g$ is the complete list of what can go wrong, and $e$ is the complete list of what is left open. Whoever can write down an equation with its two neighbours has understood it.

:::try lake
A path goes round a lake. At $n$ posts along it somebody has measured how much higher the next post stands than this one. One wants to find the heights. What can go wrong, and what remains open? Write down the exact row.
+++ A hint
Add up all the measured differences.
+++ Ours
Let $H$ be the real vector space of all lists of $n$ numbers. One map sends the heights $h_1, \dots, h_n$ to the differences $h_2 - h_1, \dots, h_1 - h_n$. The row is
$$0 \to \mathbb R \to H \to H \to \mathbb R \to 0 .$$
The first arrow takes a number to the list in which it stands $n$ times. The last one adds up.

If the differences come from heights, their sum is $0$, since one returns to the beginning. If the sum is $0$, choose $h_1$ as you like and add up step by step. After the whole round one is back at $h_1$, so the last difference is right too. And heights with all differences $0$ are all equal. So the sum may go wrong, and the height above the sea remains open.
:::

In this row the numbers $1, n, n, 1$ stand for the dimensions, and $1 - n + n - 1 = 0$. That is no accident.

:::try alternate
Let $0 \to V_1 \to V_2 \to \dots \to V_k \to 0$ be an exact row of vector spaces of finite dimension. Show that
$$\dim V_1 - \dim V_2 + \dim V_3 - \dots \pm \dim V_k = 0 .$$
What takes its place for finite groups? Somebody has an exact row $0 \to A \to B \to C \to D \to 0$ of finite groups and knows that $A$, $B$ and $D$ have $2$, $12$ and $5$ elements. How many does $C$ have?
+++ A hint
Each $V_i$ falls into two parts: what comes from the left, and what goes on to the right.
+++ Ours
Let $a_i$ be the dimension of the image of the arrow that leaves $V_i$, for $i < k$, and let $a_0 = a_k = 0$. By exactness the kernel of this arrow is the image of the one before, so $\dim V_i = a_{i-1} + a_i$. In the sum with changing signs each $a_i$ occurs twice, with opposite signs.

For finite groups the number of elements of $V_i$ is the product of the number of those that come from the left and the number of those that arrive on the right. So the product of the sizes in the odd places is equal to the product in the even places. Here $2 \cdot |C| = 12 \cdot 5$, and $|C| = 30$.
:::

For the tables it gives back something that we know already: $\dim K - mn + (m + n) - 1 = 0$, so $\dim K = (m-1)(n-1)$. We did not even have to look for the rectangles.

:::read R:dev.mod.sequences.ends.twice-on-four-hours | What does it mean that an arrow kills exactly what arrives?
Small clocks, the zeros at the ends, and a row for every map.
:::

:::answer 0
A first answer. **What does an exact sequence say?** You have a receipt and a lake. What does each arrow tell about the one before it?
:::

# One side more
@ What if the conditions depend on each other?

Now there is not a table but a block. In the field $(i, j, k)$ stands how many crates of the fruit $i$ were sold on the day $j$ at the stall $k$. Three tables are left: one where the stalls were added up, one where the fruits were added up, one where the days were added up. Is there a block for them?

:::piece block
:::

*Press a cell of the block, and try to get the three tables right.* There are two layers, each with four cells. Small numbers show what is still wanted.

Let the block have $m \cdot n \cdot p$ cells. The three tables are
$$X(i, j) = \sum_k x(i,j,k), \quad Y(j, k) = \sum_i x(i, j, k), \quad Z(i, k) = \sum_j x(i, j, k) .$$
They have conditions. If one adds $X$ over all days $j$, one has all crates of the fruit $i$. One gets the same by adding $Z$ over all stalls $k$.

:::law Three tables of one block
Let $m, n, p \ge 1$, and let $X$, $Y$, $Z$ be tables of whole numbers with the sizes $m \times n$, $n \times p$ and $m \times p$. They come from a block of whole numbers exactly if for all $i, j, k$
$$\sum_j X(i, j) = \sum_k Z(i, k), \quad \sum_i X(i, j) = \sum_k Y(j, k), \quad \sum_j Y(j, k) = \sum_i Z(i, k) .$$
:::

:::try layers
Prove it. You may use what you know about the edge of a table.
+++ A hint
First make $X$ right, in the crudest way.
+++ Another hint
If $X = 0$, treat each layer $k$ as a table whose edge is known. Then look after the last layer.
+++ Ours
That the conditions are necessary is clear: on both sides the same cells are added.

*First step.* Put $X$ into the layer $k = 1$ and $0$ everywhere else. This block has the right $X$. Subtract its three tables from the given ones. The conditions still hold, and now $X = 0$. So we only have to find a block for tables with $X = 0$. The conditions then say $\sum_k Z(i, k) = 0$, $\sum_k Y(j, k) = 0$ and $\sum_j Y(j, k) = \sum_i Z(i, k)$.

*Second step.* For each $k \ge 2$ the layer $k$ shall have the row sums $Z(i, k)$ and the column sums $Y(j, k)$. Their totals agree by the third condition. So there is such a table. Choose one for each $k \ge 2$.

*Third step.* For the layer $1$ take the sum of all the other layers with a minus sign. Then the sums over $k$ are all $0$, as they should be. The row sums of the layer $1$ are $- \sum_{k \ge 2} Z(i, k) = Z(i, 1)$, and in the same way the columns are right.
:::

Now write the row. The first place belongs to the silent blocks, those with all sums $0$. Then come the blocks, then the triples of tables. Then come the conditions: one for each $i$, one for each $j$, one for each $k$. But these $m + n + p$ conditions are not independent.

:::try again
Write the differences in the three conditions as
$$u_i = \sum_j X(i, j) - \sum_k Z(i, k), \quad v_j = \sum_k Y(j, k) - \sum_i X(i, j), \quad w_k = \sum_i Z(i, k) - \sum_j Y(j, k) .$$
Show that whole numbers $u_i, v_j, w_k$ come from three tables exactly if they all add up to $0$. What is the whole exact row? What does it say for the dimension of the space of the silent blocks, if one takes real numbers?
+++ A hint
Each entry of $X$ occurs in one $u_i$ and in one $v_j$, with opposite signs.
+++ Another hint
Let all tables be $0$ except for their first row or first column. Make all $u_i$ with $i \ge 2$ right with $X$ alone.
+++ Ours
In the sum of all $u_i$, $v_j$, $w_k$ each entry of each table occurs once with plus and once with minus. So the sum is $0$.

Conversely let the sum be $0$. Put $X(i, 1) = u_i$ for $i \ge 2$, and $0$ elsewhere. This makes $u_2, \dots, u_m$ right. It changes only $v_1$ besides. Put $Y(j, 1) = v_j$ for $j \ge 2$, which makes $v_2, \dots, v_n$ right and changes only $w_1$ besides. Put $Z(1, k) = w_k$ for $k \ge 2$, which makes $w_2, \dots, w_p$ right and changes only $u_1$. There remain the values for $u_1$, $v_1$ and $w_1$, say with errors $a$, $b$, $c$ and $a + b + c = 0$. Adding $a$ to $X(1, 1)$ corrects $u_1$ and changes the error in $v_1$ to $b + a$. Adding $a + b$ to $Y(1, 1)$ corrects this and changes the error in $w_1$ to $c + a + b = 0$.

So with $B$ for the blocks, $T$ for the triples of tables, $L$ for the lists of $m + n + p$ numbers and $K$ for the silent blocks we have the exact row
$$0 \to K \to B \to T \to L \to \mathbb Z \to 0 .$$
Over the real numbers it gives
$$\dim K = mnp - (mn + np + mp) + (m + n + p) - 1 = (m-1)(n-1)(p-1) .$$
:::

So a row grows longer if the conditions themselves have conditions. The row says for each stage what goes wrong at the one before. It comes to an end when nothing is left that could go wrong. And the product $(m-1)(n-1)(p-1)$, multiplied out, turns out to be a row of arrows.

Is that the end of it? Back to the piece. All the conditions hold there. So there must be a block. Have you found one?

:::try friends
In the piece $X(i, j)$ is $1$ for $i = j$ and otherwise $0$. The same holds for $Y(j, k)$. But $Z(i, k)$ is $0$ for $i = k$ and otherwise $1$. Find all blocks of whole numbers with these tables. Show that none of them is free of negative numbers.
+++ A hint
Call the number in the first cell $a$ and go on from there.
+++ Ours
Let $x(1,1,1) = a$. The sums of two cells are known, so each cell tells its neighbours. One finds
$$x(1,1,1) = x(1,2,2) = x(2,2,1) = a, \quad x(1,1,2) = x(2,1,1) = x(2,2,2) = 1 - a,$$
$$x(1,2,1) = -a, \quad x(2,1,2) = a - 1 .$$
All twelve sums are right. If no number were negative, we would have $-a \ge 0$ and $a - 1 \ge 0$, so $a \le 0$ and $a \ge 1$.
:::

There is a small story in this. Somebody asks people three questions that are answered with yes or no, and reports: the first and the second question were always answered alike. So were the second and the third. The first and the third were always answered differently. Each pair of answers alone could be true, and the pairs agree about how many said yes to each question. And yet there was no such survey. The reason is logic, and the exact row does not notice it, since for the row $-1$ is as good as any other number.

For a flat table this does not happen.

:::try northwest
Let the sums of the rows and the columns be whole numbers $\ge 0$ with the same total. Show that there is a table with these sums and without negative numbers.
+++ A hint
Begin in the corner at the top left, and put in as much as possible.
+++ Ours
By induction on $m + n$. If there is only one row or only one column, the table is given by the edge. Otherwise put the smaller of the numbers $r_1$ and $c_1$ into the corner. If it is $r_1$, the first row is finished, with $0$ in all other fields. Strike it out and lower $c_1$ by $r_1$. All sums are still $\ge 0$, and the totals still agree. If it is $c_1$, strike out the first column in the same way.
:::

For blocks there is no simple test of this kind. [Jesús De Loera and Shmuel Onn showed](https://arxiv.org/abs/math/0207200) that the question "is there a block of whole numbers $\ge 0$ with these three tables?" is as hard as the hardest problems of a large family, even for blocks with only three layers.

# Two gears
@ Which pairs of positions ever occur together?

Two gears turn together, tooth by tooth. One has $m$ teeth and the other $n$. On each of them one tooth is marked. At the beginning both marks are at the top.

:::piece gears
:::

*Turn.* The field shows all pairs of positions. A pair is filled as soon as it has occurred.

After $N$ steps the first gear stands at the remainder of $N$ modulo $m$, the second at the remainder modulo $n$. So there is a map from $\mathbb Z$ to the pairs, $\mathbb Z/m \oplus \mathbb Z/n$. It has a neighbour on each side.

:::law Two remainders
Let $m, n \ge 1$, let $d$ be their greatest common divisor and $\ell$ their least common multiple. Then
$$0 \to \mathbb Z \xrightarrow{\ \cdot \ell\ } \mathbb Z \to \mathbb Z/m \oplus \mathbb Z/n \to \mathbb Z/d \to 0$$
is exact. The arrow in the middle takes $N$ to its two remainders, and the next one takes $(a, b)$ to $a - b$ modulo $d$.
:::

:::try teeth
Prove it. What does it say about the gears? What do you learn about $d \cdot \ell$?
+++ A hint
To hit $(a, b)$, begin with $N = a$ and go on in steps of $m$. Which remainders modulo $n$ do you meet?
+++ Ours
*At the first place.* Multiplying by $\ell$ sends only $0$ to $0$. *At the second.* $N$ has both remainders $0$ exactly if it is a multiple of $m$ and of $n$, so of $\ell$. *At the last.* Each remainder modulo $d$ is the difference of a pair, for instance of $(a, 0)$. Here $a - b$ is well defined modulo $d$, as $d$ divides $m$ and $n$.

*At the pairs.* If $(a, b)$ comes from $N$, then $a - b$ is $N - N = 0$ modulo $d$. Conversely let $d$ divide $a - b$. There are whole numbers $s, t$ with $ms + nt = d$. With $b - a = dk$ we have $b - a = msk + ntk$. So $N = a + msk$ has the remainder $a$ modulo $m$, and $N = b - ntk$ has the remainder $b$ modulo $n$.

So a pair occurs exactly if its positions differ by a multiple of $d$, and it comes back after $\ell$ steps. From $0 \to \mathbb Z/\ell \to \mathbb Z/m \oplus \mathbb Z/n \to \mathbb Z/d \to 0$ one reads off $\ell \cdot d = mn$.
:::

:::try feasts
In one village there is a feast every $12$ days, in the next one every $18$ days. This year the first feasts are on the days $a$ and $b$. Will there ever be a day with two feasts? How often?
+++ A hint
The day $N$ has to leave the remainders $a$ and $b$.
+++ Ours
Exactly if $a - b$ is divisible by $6$. Then it happens every $36$ days. If for example the first feasts are one day apart, whoever likes both never has to choose.
:::

With three gears there is a new question. Suppose that each *two* of the three positions fit together. Do all three?

:::try third
Let $a_1, a_2, a_3$ be positions of three gears with $m_1, m_2, m_3$ teeth, and let $a_i - a_j$ be divisible by the greatest common divisor of $m_i$ and $m_j$, for all $i$ and $j$. Show that there is an $N$ with all three remainders.
+++ A hint
Find an $N$ for the first two. It is known modulo the least common multiple $\ell$ of $m_1$ and $m_2$. What is the condition for the third gear?
+++ Another hint
Look at each prime number on its own. How often does it divide the greatest common divisor of $\ell$ and $m_3$?
+++ Ours
Let $N$ have the first two remainders. By the law there is a number with the remainder $N$ modulo $\ell$ and $a_3$ modulo $m_3$ if the greatest common divisor $g$ of $\ell$ and $m_3$ divides $N - a_3$.

Now $N - a_3 = (N - a_1) + (a_1 - a_3)$ is divisible by the greatest common divisor of $m_1$ and $m_3$, and in the same way by that of $m_2$ and $m_3$. So it is divisible by the least common multiple of these two. This multiple is $g$: if a prime occurs $x$, $y$ and $z$ times in $m_1$, $m_2$, $m_3$, then it occurs in $g$ as often as the smaller of $\max(x, y)$ and $z$ says. In the other number it occurs as often as the larger of $\min(x, z)$ and $\min(y, z)$ says. If $x \ge y$, both are $\min(x, z)$, and if $y \ge x$, both are $\min(y, z)$.
:::

So for whole numbers it is enough to compare two at a time. One is tempted to think that this is always so: whoever has data that agree in pairs can put them together.

:::try lines
Instead of numbers take polynomials $P(x, y)$ with real coefficients, and instead of remainders their values on the three lines $x = 0$, $y = 0$ and $x = y$. On each line a polynomial in one variable is given. Any two of the lines meet only in the origin, and there all three have the same value. Show: for two of the lines there is always a $P$. For all three there need not be one.
+++ A hint
Let the first two polynomials be $0$. What can one say about $P$?
+++ Ours
Let $p(y)$ be given on $x = 0$ and $q(x)$ on $y = 0$, with $p(0) = q(0) = c$. Then $P = p(y) + q(x) - c$ does it. Two different lines through the origin can always be treated in this way, in suitable coordinates.

Now let $0$ be given on the first two lines, and $t$ on the third at the point $(t, t)$. At the origin all three are $0$. If $P$ is $0$ for $x = 0$, then every term of $P$ contains $x$, and likewise $y$. So $P = xy\, Q$, and at $(t, t)$ it has the value $t^2 Q(t, t)$. This is never $t$.
:::

On the third line not only the value at the origin has a condition, but the slope as well. Comparing two at a time does not see this. Whoever claims "it is enough to compare pairs" claims that a certain row is exact at a certain place. With whole numbers it is, with polynomials in two variables it is not.

:::answer 1
**What does an exact sequence say?** Blocks, gears, lines: each time there was a list of conditions. When was the list complete? And what did the row not notice?
:::

# A fair rule
@ Can one undo the sums without making a choice?

To find a table for an edge, we put zeros everywhere except in the last row and the last column. Nobody would believe that the fruit was really sold in this way. Why the last row? We had to choose, and the choice was arbitrary. Is there a rule that treats all fruits and all days alike?

:::piece rule
:::

*Exchange two rows of the edge, and look at what the rule makes of it.* The rule is fair if in the table too only the two rows are exchanged.

A *rule* is a linear map $s$ from the edges with equal totals to the tables, such that the table $s(r, c)$ has the edge $(r, c)$. We take real numbers first. It is *fair* if exchanging two of the $r_i$ exchanges the two rows of the table and does nothing else, and if the same holds for columns.

:::law One fair rule
Let $m, n \ge 2$. There is exactly one fair rule with real numbers. With $t$ for the total it is
$$x_{ij} = \frac{r_i}{n} + \frac{c_j}{m} - \frac{t}{mn} .$$
With whole numbers, that is, as a map from edges of whole numbers to tables of whole numbers that respects addition, there is none.
:::

:::try fair
Check that the formula is a fair rule. Then derive from it that there is none for whole numbers, assuming that it is the only one.
+++ A hint
Put the total $1$ into the first row and the first column.
+++ Ours
The sum of row $i$ is $r_i + \frac tm - \frac tm = r_i$, and in the same way for columns. The formula is linear, and it treats all rows alike and all columns alike.

A fair rule for whole numbers gives a fair rule for real numbers: every real edge with equal totals is a combination of whole ones, for instance of the edges $e_{ij}$ with $1$ in the row $i$ and the column $j$ and $0$ elsewhere, and the rule can be extended to all combinations. (Whole-number edges have a basis that is also a basis of the real ones, for instance all $e_{i1}$ and all $e_{1j}$ with $j \ge 2$.) So it is given by the formula. But for $e_{11}$ we get
$$x_{11} = \frac1n + \frac1m - \frac1{mn} = \frac{m + n - 1}{mn} .$$
This lies strictly between $0$ and $1$, since $mn - (m + n - 1) = (m-1)(n-1) > 0$. So it is not whole.
:::

:::try only
Show that there is only one fair rule with real numbers.
+++ A hint
Fix a field $(i, j)$. What does a fair rule put there for the edge $e_{kl}$? How many different answers can there be?
+++ Another hint
There are four cases: $k = i$ or not, $l = j$ or not. And $e_{11} + e_{22} = e_{12} + e_{21}$.
+++ Ours
Fix $(i, j)$. Exchanging rows other than $i$, or columns other than $j$, does not change what stands in $(i, j)$. So for the edge $e_{kl}$ it is one of four numbers: $\alpha$ for $k = i$, $l = j$; $\beta$ for $k = i$, $l \ne j$; $\gamma$ for $k \ne i$, $l = j$; $\delta$ if both are different. From $e_{ij} + e_{kl} = e_{il} + e_{kj}$ follows $\alpha + \delta = \beta + \gamma$. So for each edge $e_{kl}$, and thus for each edge $(r, c)$ with equal totals, the number in the field is
$$p\, r_i + q\, c_j + u\, t \quad \text{with } p = \beta - \delta,\ q = \gamma - \delta,\ u = \delta .$$
By fairness $p, q, u$ are the same for all fields. Now the row sums must be right: $n p\, r_i + q\, t + n u\, t = r_i$ for all edges. For two edges with the same $t$ and different $r_i$ this gives $p = \frac1n$, and then $q + nu = 0$. The columns give $q = \frac1m$ and $p + mu = 0$. So $u = -\frac1{mn}$.
:::

Behind this stands a question that one can ask of every exact row of the form $0 \to K \to T \to E \to 0$. Is there a way back from $E$ to $T$? Here $E$ consists of the edges with equal totals. There are many ways back.

:::try two-ways
Let $s$ be a linear way back, so that the table $s(r, c)$ has the edge $(r, c)$. Show that the others are exactly the maps $s + h$, where $h$ is a linear map from $E$ to $K$. What is the dimension of the space of these $h$, over the real numbers?
+++ A hint
What edge has the difference of two tables with the same edge?
+++ Ours
If $s'$ is another way back, then $s'(r, c) - s(r, c)$ has the edge $0$, so it is silent, and $h = s' - s$ goes from $E$ to $K$. Conversely, adding a silent table does not change the edge.

$E$ has the dimension $m + n - 1$ and $K$ has $(m-1)(n-1)$. So the dimension is $(m + n - 1)(m-1)(n-1)$. For $m = n = 3$ it is $20$.
:::
 Among so many there may be a beautiful one. As soon as one asks that the way back respect a symmetry as well, it may be that there is exactly one, or none. It was the denominator $mn$ that decided here.

:::read R:dev.mod.sequences.sections.two-small-clocks | When can one go back?
Ways back from a quotient, and a row that has none.
:::

:::try proportion
A merchant takes another rule for edges with numbers $\ge 0$ and $t > 0$: $x_{ij} = \frac{r_i c_j}t$. Show that it has the right sums and treats all alike. Why does this not contradict the law? What does it do better than the fair rule in the law?
+++ A hint
Try an edge with $r_2 = c_2 = 0$.
+++ Ours
The row sum is $\frac{r_i (c_1 + \dots + c_n)}t = r_i$. It is not linear: if one doubles the edge, the table doubles, but the table for a sum of two edges is in general not the sum of the tables. For the edges $e_{11}$ and $e_{22}$ one gets the tables with a single $1$ in $(1,1)$ or in $(2,2)$. For their sum one gets $\frac12$ in the four fields of the first two rows and columns.

It never gives a negative number. The linear rule does: for $r_2 = c_2 = 0$ and $t > 0$ it gives $x_{22} = -\frac t{mn}$.
:::

Statisticians use the merchant's rule to say what one would expect if the kind of fruit had nothing to do with the day. What is left over, the true table minus this one, is a silent table.

# Eight points and a ninth
@ What does a curve know about points that it has not touched yet?

Nine points form a square grid. You have three lines, and want to lay them through as many of the points as possible. Nine is easy. Can you hit exactly eight?

:::piece nine
:::

*Press two points to lay a line through them.* After three lines the first one is taken away again.

If you have tried for a while, you suspect a law. It is not a law about lines. Let the nine points be $(i, j)$ with $i, j$ from $0, 1, 2$. Three lines with the equations $l_1 = 0$, $l_2 = 0$, $l_3 = 0$ together form the curve $l_1 l_2 l_3 = 0$, and $l_1 l_2 l_3$ is a polynomial of degree $3$.

:::law The ninth point
Let $P(x, y)$ be a real polynomial of degree at most $3$. Then
$$\begin{aligned} &P(0,0) - 2P(1,0) + P(2,0) \\ {}-2\,&P(0,1) + 4P(1,1) - 2P(2,1) \\ {}+{}&P(0,2) - 2P(1,2) + P(2,2) = 0 . \end{aligned}$$
So if $P$ is $0$ at eight of the nine points, it is $0$ at the ninth.
:::

:::try weights
Prove it. Then show that it is the only condition: if nine numbers satisfy this equation, they are the values of a polynomial of degree at most $3$.
+++ A hint
For one variable: $q(0) - 2q(1) + q(2)$ is $0$ if $q$ has degree at most $1$. Try the terms $x^a y^b$ one by one.
+++ Another hint
For the converse, there is exactly one polynomial with the nine given values in which $x$ and $y$ occur at most to the power $2$. Which of its terms must be missing?
+++ Ours
For $P = x^a y^b$ the left side is the product of $q(0) - 2q(1) + q(2)$ for $q = x^a$ and the same for $y^b$. If $a + b \le 3$, then $a \le 1$ or $b \le 1$. For $q = 1$ we get $1 - 2 + 1 = 0$ and for $q = x$ we get $0 - 2 + 2 = 0$. So one of the factors is $0$. Since none of the nine weights is $0$, the ninth value is known from the other eight, and it is $0$ if they are.

For the converse: for each point of the grid there is a product of a polynomial of degree $2$ in $x$ and one in $y$ that is $1$ there and $0$ at the other eight points. So there is a polynomial $P = \sum a_{ij} x^i y^j$ with $i, j \le 2$ and the given nine values. The left side for it is $4 a_{22}$, since $0 - 2 + 4 = 2$ for $x^2$, and all other terms give $0$. So if the equation holds, $a_{22} = 0$, and the remaining terms have degree at most $3$.
:::

Write $P_d$ for the space of the polynomials in $x$ and $y$ of degree at most $d$. We have shown that
$$P_3 \to \mathbb R^9 \to \mathbb R \to 0$$
is exact. What stands on the left? Which polynomials of degree at most $3$ are $0$ at all nine points? Two are easy to see, $f = x(x-1)(x-2)$ and $g = y(y-1)(y-2)$. They are the three vertical lines and the three horizontal ones.

:::try all-nine
Show that every polynomial of degree at most $3$ that is $0$ at all nine points has the form $\alpha f + \beta g$ with numbers $\alpha, \beta$. Write the exact row, and check its dimensions.
+++ A hint
Subtract a multiple of $f$ and a multiple of $g$, so that $x^3$ and $y^3$ disappear.
+++ Another hint
Why is a polynomial $0$ if $x$ and $y$ occur in it at most to the power $2$ and it is $0$ at the nine points?
+++ Ours
Let $\alpha$ and $\beta$ be the coefficients of $x^3$ and $y^3$ in $P$. In $P - \alpha f - \beta g$ both variables occur at most to the power $2$, and it is $0$ at the nine points. For a fixed $y$ from $0, 1, 2$ it is a polynomial in $x$ of degree at most $2$ with three zeros, so all its coefficients are $0$. These coefficients are polynomials in $y$ of degree at most $2$ with three zeros, so they are $0$ too.

The row is $0 \to \mathbb R^2 \to P_3 \to \mathbb R^9 \to \mathbb R \to 0$. The space $P_3$ has the dimension $1 + 2 + 3 + 4 = 10$, and $2 - 10 + 9 - 1 = 0$.
:::

Here one sees what such a row is good for. Somebody counts: a polynomial of degree $3$ has ten coefficients, and eight conditions leave two free. This is right, but it does not say that the two are $f$ and $g$. And somebody else counts: nine conditions leave one free. That is wrong. The nine conditions are not independent, and the last arrow says in what way.

:::try higher
Now take the degree $4$, and then any $d \ge 3$. Which polynomials of degree at most $d$ are $0$ at the nine points? Show that they are the $a f + b g$ with $a, b$ in $P_{d-3}$. When do two pairs $(a, b)$ give the same polynomial?
+++ A hint
Divide by $f$ and by $g$ until both variables occur at most to the power $2$.
+++ Another hint
If $af + bg = 0$, put in $x = 0$, $x = 1$ and $x = 2$.
+++ Ours
If a term with $x^3$ or a higher power of $x$ occurs, subtract a suitable multiple of $f$ with a factor of degree at most $d - 3$. The highest power of $x$ in this term is lowered, and the degree of the whole stays at most $d$. Do this as long as possible, and then the same with $g$. What remains has both variables at most to the power $2$ and is $0$ at the nine points. So it is $0$.

Let $af + bg = 0$. For $x = 0$ we get $b(0, y)\, g(y) = 0$, so $b(0, y) = 0$, and $b$ is divisible by $x$. In the same way it is divisible by $x - 1$ and by $x - 2$, so $b = cf$. Then $a = -cg$. So two pairs give the same polynomial exactly if they differ by $(-cg, cf)$ with a polynomial $c$ of degree at most $d - 6$.

So for $d \ge 4$ the row is
$$0 \to P_{d-6} \to P_{d-3} \oplus P_{d-3} \to P_d \to \mathbb R^9 \to 0 ,$$
where $P_d = 0$ for $d < 0$. At the right end nothing is missing any more, since all nine products of powers up to $2$ have degree at most $4$. For $d = 4$ the dimensions are $0, 6, 15, 9$, and for $d = 6$ they are $1, 20, 28, 9$.
:::

That the ninth point comes along with the eight holds in much greater generality, for nine points in which two curves of degree $3$ meet. [It is called the theorem of Cayley and Bacharach](https://en.wikipedia.org/wiki/Cayley%E2%80%93Bacharach_theorem).

:::answer 2
**What does an exact sequence say?** Two people counted unknowns and conditions, and one of them was wrong. What would you say to them?
:::

# One guest too many
@ What changes if there is no end?

A hotel has the rooms $0, 1, 2, 3, \dots$, without end, and all are taken. A new guest comes. The host asks everybody to move one room on. Room $0$ is free. [David Hilbert told this story](https://en.wikipedia.org/wiki/Hilbert%27s_paradox_of_the_Grand_Hotel) in the 1920s. But we ask for something else: how far can this be undone?

In each room $n$ there now stands a real number $a_n$. All lists $a = (a_0, a_1, a_2, \dots)$ form a vector space $L$. Moving on is the map $R(a) = (0, a_0, a_1, \dots)$. Moving back is $B(a) = (a_1, a_2, \dots)$. They have exact rows:
$$0 \to L \xrightarrow{R} L \to \mathbb R \to 0, \qquad 0 \to \mathbb R \to L \xrightarrow{B} L \to 0 .$$

To each linear map $A : V \to W$ belong two numbers. The dimension of the kernel tells how much is open in a solution of $A(v) = w$. The dimension of $W / A(V)$ tells how many conditions $w$ must satisfy. If both are finite, the difference
$$\operatorname{ind} A = \dim \ker A - \dim W / A(V)$$
is called the *index*. For $R$ it is $-1$, for $B$ it is $1$.

:::try finite
Let $V$ and $W$ have finite dimension. Show that $\operatorname{ind} A = \dim V - \dim W$, whatever $A$ may be. Conclude: if $A$ and $A'$ are maps from $V$ to $V$ with $A'A = 1$, then $AA' = 1$. What does the hotel say about this?
+++ A hint
Write down an exact row with four places.
+++ Ours
The row $0 \to \ker A \to V \to W \to W/A(V) \to 0$ is exact. The alternating sum is $\dim \ker A - \dim V + \dim W - \dim W/A(V) = 0$.

If $A'A = 1$, then $\ker A = 0$. For $V = W$ the index is $0$, so $A(V) = V$, and $A$ is a bijection. So $A'$ is its inverse, and $AA' = 1$.

In the hotel $BR = 1$: whoever moves on and then back changes nothing. But $RB(a) = (0, a_1, a_2, \dots)$, and the guest in room $0$ is lost. So $L$ has no finite dimension.
:::

So with finite dimension the index is boring: it does not know anything about the map. That is just why it is useful without it. Now there are conditions between neighbouring rooms:
$$p_n a_{n+1} - q_n a_n = b_n , \qquad n = 0, 1, 2, \dots$$
with given numbers $p_n$ and $q_n$. As long as $p_n \ne 0$, one room after the other can be calculated. If a $p_n$ is $0$, the thread breaks off.

:::piece rooms
:::

*Press a condition to change it.* The numbers $p_n$ and $q_n$ are $0$ or $1$. From the eighth room on all of them are $1$.

:::law One guest too many
Let $p_n, q_n$ be real numbers with $p_n \neq 0$ for all but finitely many $n$, and let $T : L \to L$ be the map that takes $a$ to the list of the $p_n a_{n+1} - q_n a_n$. Then the kernel of $T$ and $L / T(L)$ have finite dimension, and $\operatorname{ind} T = 1$.
:::

:::try tail
Prove it.
+++ A hint
Let $p_n \neq 0$ for all $n \ge N$. What is known if $a_0, \dots, a_N$ are known?
+++ Another hint
The first $N$ equations concern only $a_0, \dots, a_N$.
+++ Ours
Let $p_n \neq 0$ for $n \ge N$. The first $N$ equations, for $n = 0, \dots, N - 1$, contain only $a_0, \dots, a_N$. They form a linear map $M : \mathbb R^{N+1} \to \mathbb R^N$. If these numbers are chosen so that the first $N$ equations hold, then the equations for $n = N, N + 1, \dots$ give $a_{N+1}, a_{N+2}, \dots$ one after the other, each in exactly one way, whatever the $b_n$ are.

So the solutions of $T(a) = 0$ correspond to the kernel of $M$. And $T(a) = b$ has a solution exactly if $(b_0, \dots, b_{N-1})$ is in the image of $M$. So $L/T(L)$ has the same dimension as $\mathbb R^N / M(\mathbb R^{N+1})$. So $\operatorname{ind} T = \operatorname{ind} M = N + 1 - N = 1$.
:::

Whatever conditions one changes, the number of free choices is always larger by one than the number of conditions. In particular $T$ is never a bijection. And how does the index behave when one map follows another?

:::law Six places
Let $U \xrightarrow{A} V \xrightarrow{C} W$ be linear maps. The row
$$0 \to \ker A \to \ker CA \to \ker C \to V/A(U) \to W/CA(U) \to W/C(V) \to 0$$
is exact. Here the arrows are, one after the other: each element is regarded as itself, $A$, each element is sent to its class, $C$, and each class is sent to its class. So if $A$ and $C$ have an index, then so has $CA$, and
$$\operatorname{ind} CA = \operatorname{ind} C + \operatorname{ind} A .$$
:::

:::try six
Prove that the row is exact at $\ker C$ and at $V / A(U)$. These are the two places in the middle. Then derive the formula.
+++ A hint
At $\ker C$: let $v$ be in $\ker C$, and let its class in $V/A(U)$ be $0$. What does this say?
+++ Another hint
At $V/A(U)$: if $C(v)$ is in $CA(U)$, say $C(v) = CA(u)$, look at $v - A(u)$.
+++ Ours
*At $\ker C$.* An element $v$ of $\ker C$ has the class $0$ exactly if $v = A(u)$ for some $u$. Then $CA(u) = C(v) = 0$, so $u$ is in $\ker CA$. Conversely, what comes from $\ker CA$ lies in $A(U)$.

*At $V/A(U)$.* The class of an element of $\ker C$ goes to $0$. Conversely let the class of $v$ go to $0$, that is, $C(v) = CA(u)$ for some $u$. Then $v - A(u)$ lies in $\ker C$ and has the same class as $v$.

(The other places. An element of $\ker A$ other than $0$ stays different from $0$. An element of $\ker CA$ that $A$ sends to $0$ is in $\ker A$. The class of $w$ in $W/CA(U)$ becomes $0$ in $W/C(V)$ exactly if $w$ is in $C(V)$. And each class in $W/C(V)$ comes from a class in $W/CA(U)$.)

If $\ker A$, $\ker C$, $V/A(U)$ and $W/C(V)$ have finite dimension, then the other two have as well, since each stands between two finite ones. The alternating sum is
$$\dim \ker A - \dim \ker CA + \dim \ker C - \dim V/A(U) + \dim W/CA(U) - \dim W/C(V) = 0 ,$$
and this is $\operatorname{ind} A - \operatorname{ind} CA + \operatorname{ind} C = 0$.
:::

Neither the kernels nor the quotients add up. Only the difference does. What one map leaves open another can take away, and the arrow in the middle, from $\ker C$ to $V/A(U)$, says how much of the one meets the other.

:::try repair
Somebody wants to help the host. In all rooms from number $N$ on everybody moves back, $T(a)_n = a_{n+1}$ for $n \ge N$. In the first $N$ rooms one may do what one likes: $T(a)_n$ for $n < N$ is any linear function of the whole list. Show that $T$ is never a bijection.
+++ A hint
Solve $T(a) = b$ from the back.
+++ Ours
Let $b$ be given. The equations with $n \ge N$ say $a_{n+1} = b_n$, so $a_{N+1}, a_{N+2}, \dots$ are fixed. There remain the unknowns $a_0, \dots, a_N$ and the first $N$ equations. For $b = 0$ these are $N$ linear equations without constant terms for $N + 1$ unknowns. So there is a solution other than $0$, and $T$ sends it to $0$.
:::

So no finite effort removes the one guest too many. This number is a property of the infinite end.

:::found
- An exact row says for each arrow which conditions are complete and how much is left open.
- It counts without looking for solutions. It does not notice whether a number is negative.
- Kernels and quotients of a composite do not add up. Their difference does.
:::

# Your turn
@ What does an exact sequence say?

Four problems. In each one something arrives and something vanishes.

:::try square
*Magic squares.* Let $n \ge 3$. In a magic square all rows, all columns and both diagonals have the same sum. We allow all real numbers as entries. What is the dimension of the space of magic squares?
+++ A hint
First take those with the sum $0$. They are silent tables with two additional conditions.
+++ Another hint
Show that the two diagonal sums of a silent table can be prescribed freely. Use rectangles.
+++ Ours
It is $n^2 - 2n$.

Let $K$ be the space of the silent tables. Its dimension is $(n-1)^2$. Send each of them to its two diagonal sums. This map $K \to \mathbb R^2$ reaches everything. For $n \ge 4$ take the rectangle with a $1$ in the fields $(1,1)$ and $(2,2)$ and $-1$ in $(1,2)$ and $(2,1)$. Its diagonal sums are $2$ and $0$, since the second diagonal consists of the fields $(i, n + 1 - i)$ and contains none of these. Reflected, left and right exchanged, it gives $0$ and $2$. For $n = 3$ the field $(2,2)$ lies on both diagonals, and we get $2$ and $1$, and after the reflection $1$ and $2$. These two pairs are independent too.

So the magic squares with sum $0$ have the dimension $(n-1)^2 - 2$. If a magic square has the sum $s$, subtract the one in which $\frac sn$ stands everywhere. So there is one dimension more: $(n-1)^2 - 1 = n^2 - 2n$. For $n = 3$ it is $3$.
:::

:::try lock
*A lock with three rings.* Three rings with $12$, $18$ and $10$ positions are turned together by one wheel, step by step. At the beginning all are at $0$. How many of the $2160$ combinations occur? How can one tell whether a combination occurs, without turning?
+++ A hint
When are all three at $0$ again?
+++ Ours
After $180$ steps, the least common multiple, everything repeats, and not earlier. So there are $180$ combinations. By the task on the third gear a combination $(a, b, c)$ occurs exactly if $6$ divides $a - b$, $2$ divides $a - c$ and $2$ divides $b - c$. The third condition follows from the first two. So two conditions are enough, and they leave $\frac{2160}{6 \cdot 2} = 180$.
:::

:::try euler
*An equation with a derivative.* Let $V$ be the space of all real polynomials, and $T(f) = x f' - 3f$. For which $h$ does $T(f) = h$ have a solution in $V$, and how many? Now change $T$ for a single power of $x$ so that it becomes a bijection. Why is this possible here, and was not possible in the hotel?
+++ A hint
What does $T$ do with $x^k$?
+++ Ours
$T(x^k) = (k - 3) x^k$. So the kernel consists of the multiples of $x^3$. And $h$ is reached exactly if it contains no term with $x^3$. Then $f$ is determined up to a multiple of $x^3$. So the index is $1 - 1 = 0$.

Let $T'$ do the same as $T$ with all other powers, and $T'(x^3) = x^3$. This is a bijection. What was left open is used to satisfy the condition. For this there must be just as many free choices as conditions, and this is what the index $0$ says. In the hotel it is $1$, and one is always left over.
:::

:::try rank
*Two tables one after the other.* Let $A$ be a matrix with $n$ rows and $C$ a matrix with $n$ columns, over a field. Show that
$$\operatorname{rank} CA \ge \operatorname{rank} C + \operatorname{rank} A - n .$$
When does equality hold?
+++ A hint
Look at the arrow in the middle of the row with six places.
+++ Another hint
What are the dimensions of $\ker C$ and of $V/A(U)$, if $V$ has the dimension $n$?
+++ Ours
Let $A : U \to V$ and $C : V \to W$ with $\dim V = n$. Cut the row with six places after $\ker C$: the row $0 \to \ker A \to \ker CA \to \ker C$ is exact. So $\dim \ker CA \le \dim \ker A + \dim \ker C$. With $\dim \ker CA = \dim U - \operatorname{rank} CA$, $\dim \ker A = \dim U - \operatorname{rank} A$ and $\dim \ker C = n - \operatorname{rank} C$ this is the inequality.

Equality holds exactly if $\ker CA \to \ker C$ reaches everything. By exactness this is so exactly if the arrow from $\ker C$ to $V/A(U)$ sends everything to $0$, that is, if $\ker C$ is contained in the image of $A$.
:::

## Still open

*How many receipts?* In how many ways can one fill a table with $n$ rows and $n$ columns with whole numbers $\ge 0$ so that all sums are $r$? For each $n$ this is a polynomial in $r$. For $n = 2$ it is $r + 1$. For a long time it was known only up to $n = 9$ completely. [A preprint of September 2026](https://arxiv.org/abs/2609.25863) goes up to $n = 14$. Nobody knows a formula for all $n$ that one could calculate with for large $n$.

*A quick test for blocks.* For three tables of whole numbers one can see at once whether the conditions hold. But nobody knows a quick way to decide whether there is a block without negative numbers. If somebody found one, even if only for blocks with three layers, [it would also settle](https://arxiv.org/abs/math/0207200) timetables, routes and a thousand other problems for which no quick way is known.

:::answer 3
**What does an exact sequence say?** Write it for somebody who keeps the receipts of a market stall.
:::

:::ours
An exact sequence stands at each place for a sentence with the word *exactly*: what vanishes at the next arrow is exactly what has come from the last one. For a question "is there a solution?" the next arrow is the complete list of obstacles, and the arrow before is the complete list of what remains open. If the obstacles depend on each other, the row goes on.

As everything is either passed on or has come from before, the row counts. In finite dimension the numbers with changing signs add up to zero, and a missing one can be calculated. Without an end something can be left over, and then the difference between what is open and what is demanded may survive every finite change.

But the row only knows adding. It does not say which solution is fair, and it does not say whether there is one without negative numbers. And it is exact only where somebody has proved it: that data which agree in pairs can be put together is true for gears, and false for three lines.
:::
