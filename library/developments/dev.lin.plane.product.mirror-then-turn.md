---
id: dev.lin.plane.product.mirror-then-turn
title: Why are tables multiplied in this strange way?
status: draft
commission: the reading "why-multiplied-so" of the inquiry "tables" in docs/proposals/levels
mathematics: dev.lin.plane.product.mirror-then-turn/mathematics.yaml
assumes: [dev.lin.plane.tables.letter-on-rubber]
raised: 2027-01-01
mathematics-changed: yes
---

Take the letter F. Turn it by a quarter turn to the left, and then hold a mirror to it that exchanges left and right.

Now take a fresh F and do it in the other order: first the mirror, then the turn.

:::figure orders
Above: first the turn, then the mirror. Below: first the mirror, then the turn.
:::

:::write guess line
What stands at the place of the question mark? Is it the same letter as above? If not, how does one get from the one to the other?
:::

It is another letter. [Each of the two is the other one after half a turn.][^half]

:::recall guess
If you expected the same letter, you were thinking of numbers, where $3\cdot5$ and $5\cdot3$ are the same. Moves are not like that.
:::

[^half]: ![half-turn]
  Both letters in one picture. Half a turn carries the one to the other.

[Each of these moves has a table of four numbers.](/read/dev.lin.plane.tables.letter-on-rubber) The quarter turn and the mirror are
$$A=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad B=\begin{pmatrix}-1&0\\0&1\end{pmatrix}.$$

We want a product of tables such that $AB$ is the table of both moves together. *Whatever its rule is, it cannot obey $AB=BA$.*

## The obvious rule

How would one multiply two tables? One would multiply the entries that stand at the same place.

:::pause
Turn twice. What is the table of the whole movement? And what would one get by multiplying entry by entry?
+++
Two quarter turns are half a turn. It carries $(1,0)$ to $(-1,0)$ and $(0,1)$ to $(0,-1)$, so its table is $\begin{pmatrix}-1&0\\0&-1\end{pmatrix}$.

Entry by entry one gets $\begin{pmatrix}0&1\\1&0\end{pmatrix}$. This table exchanges the two arrows, so it is a mirror. But whoever only turns never gets into the mirror.
:::

One may multiply so, and [for some purposes one does][^hadamard]. But this rule does not say what happens if one thing is done after another.

[^hadamard]: The product entry by entry is named after Hadamard. It makes sense if both tables are lists for the same places, for example amounts and prices of the same goods.

## Follow the two arrows

So we do not invent a rule. We ask what the table of "first $B$, then $A$" *is*. A table is known from its two columns, and the columns are the places to which $(1,0)$ and $(0,1)$ go.

:::write first-column proof | Find the rule
Let $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$, and let $B$ have the columns $(p,r)$ and $(q,s)$. First $B$ acts, then $A$. Where does $(1,0)$ go? Where does $(0,1)$ go? Write down the table.
+++ hint
$B$ carries $(1,0)$ to its first column. What does $A$ do with this arrow?
+++
$B$ carries $(1,0)$ to $(p,r)$, and $A$ carries this to $p$ times its first column plus $r$ times its second, so to $(ap+br,\;cp+dr)$. In the same way $(0,1)$ goes first to $(q,s)$ and then to $(aq+bs,\;cq+ds)$. So the table is
$$\begin{pmatrix}a&b\\c&d\end{pmatrix}\begin{pmatrix}p&q\\r&s\end{pmatrix}=\begin{pmatrix}ap+br&aq+bs\\cp+dr&cq+ds\end{pmatrix}.$$
:::

There it is, the strange rule: *row times column.* Nobody chose it. (What a single [row times a column](/read/dev.lin.plane.scalar.shopping-list) measures has a meaning of its own.) For remembering, one sentence is enough: **the columns of $AB$ are $A$ applied to the columns of $B$.**

Let $x$ be a point, written as a column. In $AB$ the table $B$ acts first, because it stands next to the point: $(AB)x=A(Bx)$. One reads from the right.

::drills multiply

## Rolls, flour and shops

Tables need not be square. A bakery notes in one table what goes into its rolls, plaits and cakes, and in another one what two shops have ordered. What does the product say?

:::atom lin.plane.eg-bakery | A bakery with two tables
A bakery makes rolls, plaits and cakes from flour and butter. One roll takes $50$ grams of flour and $5$ of butter, one plait $300$ and $40$, one cake $200$ and $100$. Two shops order by the day: the first $100$ rolls, $10$ plaits and $5$ cakes, the second $60$ rolls, $20$ plaits and $10$ cakes.

$$A=\begin{pmatrix}50&300&200\\5&40&100\end{pmatrix},$$

$$B=\begin{pmatrix}100&60\\10&20\\5&10\end{pmatrix},$$

$$AB=\begin{pmatrix}9000&11000\\1400&2100\end{pmatrix}.$$

$B$ turns the numbers of days for which the two shops are supplied into numbers of rolls, plaits and cakes. $A$ turns these into grams of flour and butter. So $AB$ turns days into grams: the first shop needs $9000$ grams of flour and $1400$ of butter a day. One entry is the sum over all products of the bakery, for instance $5\cdot100+40\cdot10+100\cdot5=1400$.

$BA$ is a table too, with three rows and three columns. But it has no meaning here: its first entry $100\cdot50+60\cdot5$ pairs the first shop with the flour and the second shop with the butter.
:::

Who calculates the $1400$ goes along the *row* "butter" of the one table and down the *column* "first shop" of the other one. The output of the one table must be the input of the other one. Here both are amounts of rolls, plaits and cakes. So the number of columns of $A$ must be the number of rows of $B$, and no more is needed.

:::atom lin.plane.product | One table after another
A table $A$ of real numbers with $m$ rows and $n$ columns and the entry $a_{ij}$ in row $i$ and column $j$ carries a list $x=(x_1,\ldots,x_n)$, written as a column, to the list $Ax$ with the $m$ entries $a_{i1}x_1+\cdots+a_{in}x_n$. Let $B$ be a table with $n$ rows and $k$ columns. The *product* $AB$ is the table with $m$ rows and $k$ columns and the entries
$$a_{i1}b_{1j}+a_{i2}b_{2j}+\cdots+a_{in}b_{nj}.$$
Its $j$-th column is $A$ applied to the $j$-th column of $B$.

(a) $(AB)x=A(Bx)$ for every list $x$ of $k$ numbers, and $AB$ is the only table with this property. So $AB$ means: first $B$, then $A$.

(b) $(AB)C=A(BC)$, $A(B+B')=AB+AB'$ and $(A+A')B=AB+A'B$, whenever the sizes fit. Tables of the same size are added entry by entry.

(c) If $A$ and $B$ have as many rows as columns, the same number for both, and can be undone by $A^{-1}$ and $B^{-1}$, then $AB$ can be undone, and $(AB)^{-1}=B^{-1}A^{-1}$.

(d) For tables with two rows and two columns the determinant $ad-bc$ of $AB$ is the product of the determinants of $A$ and of $B$.
:::

## What one gets for nothing

Flour costs $\frac1{10}$ of a cent for a gram, and butter $1$ cent. These prices are a table with one row, $P=\begin{pmatrix}\frac1{10}&1\end{pmatrix}$.

:::pause
What do the flour and butter for the first shop cost in a day? There are two ways to find out. Calculate both, and say which products of tables they are.
+++
One can ask first what goes into each thing. The flour and butter for a roll cost $5+5=10$ cents, for a plait $30+40=70$, and for a cake $20+100=120$. That is $PA$. With the orders this makes $10\cdot100+70\cdot10+120\cdot5=2300$ cents. That is the first entry of $(PA)B$.

Or one asks first for the amounts. The shop needs $9000$ grams of flour and $1400$ of butter. That is the first column of $AB$. They cost $900+1400=2300$ cents. That is the first entry of $P(AB)$.
:::

It is the same bill. *The law $(PA)B=P(AB)$ says that it does not matter which two of three steps one takes together.* Whoever wants to check it with entries fills half a page with sums. But both sides do the same with every list: first $B$, then $A$, then $P$.

In the same way one sees how a product is undone. Who has put on first the socks and then the shoes takes off first the shoes. If $A$ and $B$ are square tables of the same size, and $A^{-1}$ and $B^{-1}$ undo them, then $(AB)^{-1}=B^{-1}A^{-1}$. [The same is true for all maps that can be undone](/read/dev.set.maps.composite.the-way-back). And if $A$ multiplies all areas by $3$ and $B$ by $5$, then both together multiply them by $15$. The signs fit as well, since a sheet that is turned over twice shows its front again. Written with entries, this says
$$\begin{aligned}&(ad-bc)(ps-qr)\\&\quad=(ap+br)(cq+ds)\\&\qquad-(aq+bs)(cp+dr),\end{aligned}$$
and who would have seen that?

:::pause
The brackets do not change the result, but they change the work. Let $A$ and $B$ have a thousand rows and a thousand columns, and let $x$ be a list of a thousand numbers. Calculate by the rule row times column, without any short cut. How many products of two numbers does one calculate for $(AB)x$, and how many for $A(Bx)$?
+++
To apply a table to a list takes one product for each entry, so a million. For $A(Bx)$ one does this twice: two million.

To get $AB$ one applies $A$ to each of the thousand columns of $B$. That is a thousand million, and after that comes another million. *The same result for about five hundred times as many products.*
:::

## When does the order matter?

:::atom lin.plane.false-commute | Not true
It is not true that $AB=BA$ for all tables $A$ and $B$ of real numbers with two rows and two columns.
:::

The two letters at the beginning have shown it. But were they an exception, or is this the rule?

::live lin-plane/moves

They were no exception, but there is no simple rule either. For many pairs the order matters, and for many it does not. If it does not matter, we say that the two tables *can be exchanged*. In these cases one sees why.

- Half a turn multiplies every arrow by $-1$, and enlarging multiplies it by $\frac32$. Every linear map respects multiples. So these two can be exchanged with everything.
- The stretch and the mirror work along the axes. Each of the two directions has its own factors, and for numbers the order is indifferent.
- Turns about the same point add their angles, in either order.

:::pause
Half a turn and enlarging can be exchanged with *every* table. Which other tables can? Let $M=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ be one. It must get along with the mirror and with the quarter turn. What does this say about $a$, $b$, $c$ and $d$?
+++
The mirror first and then $M$ gives $\begin{pmatrix}-a&b\\-c&d\end{pmatrix}$. The other order gives $\begin{pmatrix}-a&-b\\c&d\end{pmatrix}$. So $b=c=0$.

Now follow $(1,0)$. The quarter turn and then $M$ carry it to $(0,d)$. The other order carries it to $(0,a)$. So $a=d$.

Only the tables $\begin{pmatrix}a&0\\0&a\end{pmatrix}$ are left. They multiply every arrow by the same number $a$, and they can indeed be exchanged with everything. *Two tests have decided about infinitely many tables.*
:::

Write the turns down with tables, and you get something for it. To turn by $\beta$ and then by $\alpha$ is to turn by $\alpha+\beta$:
$$\begin{aligned}&\begin{pmatrix}\cos\alpha&-\sin\alpha\\\sin\alpha&\cos\alpha\end{pmatrix}\begin{pmatrix}\cos\beta&-\sin\beta\\\sin\beta&\cos\beta\end{pmatrix}\\&\quad=\begin{pmatrix}\cos(\alpha+\beta)&\cdots\\\sin(\alpha+\beta)&\cdots\end{pmatrix}.\end{aligned}$$

:::pause
The dots stand for the second column, which we do not need. Multiply the first column out. Which formulas do you get?
+++
$\cos(\alpha+\beta)=\cos\alpha\cos\beta-\sin\alpha\sin\beta$ and $\sin(\alpha+\beta)=\sin\alpha\cos\beta+\cos\alpha\sin\beta$. They are [the same formulas that came out of the product of two complex numbers](/read/dev.set.complex.turn.three-squares), because these tables are those numbers.
:::

[Which tables can be exchanged with a given one](/read/dev.grp.linear.commuting.three-lamps) is a longer question. And there is one more habit of numbers that one has to give up: [a product can be zero although no factor is][^zero].

[^zero]: If a product of two numbers is $0$, one of them is $0$. But $\begin{pmatrix}0&1\\0&0\end{pmatrix}$ times itself is the table of zeros.

::drills order

## The same move again and again

If a rule is given by a square table $A$, then to follow the rule ten times is to take the tenth power $A^{10}$ of the table, the product of ten tables $A$. So whoever can calculate powers can look ahead without going through every day between. [Which web page comes first](/read/dev.lin.positive.links.thousand-pages) is found in this way, and the first problem below does it with the numbers of Fibonacci.

To look a thousand steps ahead one does not need a thousand products. Square nine times, from $A$ to $A^2$, $A^4$ and so on up to $A^{512}$, and keep what you get. Since $1000=512+256+128+64+32+8$, five more products give $A^{1000}$. That makes fourteen.

And sometimes a power is a surprise.

:::pause
A turn by $120°$, done three times, does nothing. Its table contains $\frac{\sqrt3}2$. Is there also a table of *whole* numbers, other than $\begin{pmatrix}1&0\\0&1\end{pmatrix}$, whose third power does nothing? Do not calculate. Decide where the arrows shall go.
+++
Let three arrows go round in a ring: $(1,0)$ to $(0,1)$, then $(0,1)$ to some $r$, and $r$ back to $(1,0)$. We may choose $r$, and then the table is known. But then $r$ has no choice any more.

Take $r=(-1,-1)$, so that the three arrows have the sum $0$. A linear map carries $r=-(1,0)-(0,1)$ to $-(0,1)-r=(1,0)$. The ring is closed. The table is $\begin{pmatrix}0&-1\\1&-1\end{pmatrix}$, and its third power does nothing to $(1,0)$ and $(0,1)$, so it does nothing at all.
:::

::drills powers

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $AB$ means: first $B$, then $A$. This is the reason for the rule, and not a consequence of it.
- So one finds $AB$ column by column, and each entry is a row of $A$ times a column of $B$.
- $(AB)C=A(BC)$ needs no calculation. Both sides do the same three things.
- In general $AB\ne BA$. A product is undone backwards, and the factors for areas are multiplied.
- The sizes must fit: what comes out of $B$ must be what goes into $A$.
:::

## Problems

::problem x.lin.plane.fibonacci

::problem x.lin.plane.mirrors

:::note
![buses]
  Three towns and four bus lines.
:::

:::write rides proof | In exactly five rides
In a small country there are three towns. Buses run from $1$ to $2$, from $2$ to $1$, from $2$ to $3$ and from $3$ to $1$, and nowhere else. Let $A$ be the table with a $1$ in row $i$ and column $j$ if a bus runs from $j$ to $i$, and a $0$ otherwise.

1. What does the entry of $A^2$ in row $i$ and column $j$ count?
2. Somebody begins in town $1$ and makes exactly five rides. In how many ways can they end in town $1$ again?
3. Is there a number of rides after which one can be in any town, wherever one has begun?
+++ hint
Who goes from $j$ to $i$ in two rides changes the bus somewhere, in the town $k$. For the second part follow the column of town $1$ from ride to ride.
+++
1. The entry is $a_{i1}a_{1j}+a_{i2}a_{2j}+a_{i3}a_{3j}$. The term with $k$ is $1$ if a bus runs from $j$ to $k$ and one from $k$ to $i$, and otherwise it is $0$. So the entry counts the journeys from $j$ to $i$ with exactly two rides. In the same way, step by step, the entries of $A^n$ count the journeys with exactly $n$ rides.

2. We have $A=\begin{pmatrix}0&1&1\\1&0&0\\0&1&0\end{pmatrix}$, and it carries $(x,y,z)$ to $(y+z,\;x,\;y)$. Begin with $(1,0,0)$, which means one way to be in town $1$ without any ride. Then
$$\begin{aligned}(1,0,0)&\to(0,1,0)\to(1,0,1)\\&\to(1,1,0)\to(1,1,1)\\&\to(2,1,1).\end{aligned}$$
So there are two ways. They are $1,2,1,2,3,1$ and $1,2,3,1,2,1$.

3. One looks for a power of $A$ without zeros. Who begins in $1$ can be anywhere after four rides, as the line above shows, and also after five, since $(2,1,1)$ has no zero. From $2$ the first ride leads to $(1,0,1)$, so four rides lead to $(2,1,1)$. From $3$ the first ride leads to town $1$, so after five rides one can be anywhere. Once all entries are positive they stay so, because in each town at least one bus arrives, so that every row of $A$ contains a $1$. So five rides are enough: $A^5=\begin{pmatrix}2&2&1\\1&2&1\\1&1&1\end{pmatrix}$. Four are not enough, because from $3$ four rides lead to $(1,1,0)$.
:::
