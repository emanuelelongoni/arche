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

:::write guess line
Do the two letters look alike at the end? If not, how does one get from the one to the other? Guess, or try it with a piece of paper.
:::

:::figure orders
Above: first the turn, then the mirror. Below: first the mirror, then the turn.
:::

:::recall guess
They are not alike. Each of them is the other one after half a turn.
:::

[Each of these moves has a table of four numbers.](/read/dev.lin.plane.tables.letter-on-rubber) The quarter turn and the mirror are
$$A=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad B=\begin{pmatrix}-1&0\\0&1\end{pmatrix}.$$

We want a product of tables such that $AB$ is the table of both moves together. Whatever its rule is, *it cannot obey $AB=BA$.* The two letters forbid it.

## The obvious rule

How would one multiply two tables? One would multiply the entries that stand at the same place.

:::pause
Turn twice. What is the table of the whole movement? And what would one get by multiplying entry by entry?
+++
Two quarter turns are half a turn. It carries $(1,0)$ to $(-1,0)$ and $(0,1)$ to $(0,-1)$, so its table is $\begin{pmatrix}-1&0\\0&-1\end{pmatrix}$.

Entry by entry one gets $\begin{pmatrix}0&1\\1&0\end{pmatrix}$. This table exchanges the two arrows, so it is a mirror. But whoever only turns never gets into the mirror.
:::

The obvious rule is a rule. One may multiply so, and [for some purposes one does][^hadamard]. But it does not say what happens if one thing is done after another.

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

There it is, the strange rule from school: *row times column.* Nobody chose it. It comes out as soon as the product means one thing after the other. (What a single [row times a column](/read/dev.lin.plane.scalar.shopping-list) measures has a meaning of its own.) For remembering, one sentence is enough: **the columns of $AB$ are $A$ applied to the columns of $B$.**

One has to get used to one thing. In $AB$ the table $B$ acts first, because it stands next to the point: $(AB)x=A(Bx)$. One reads from the right.

::live lin-plane/moves

::drills multiply

## Rolls, flour and shops

Tables need not be square. A bakery knows how much flour and butter goes into a roll, a plait and a cake. That is a table with two rows and three columns. Two shops have ordered rolls, plaits and cakes by the day. That is a table with three rows and two columns.

:::pause
How much butter does the first shop need for a day? One roll takes $5$ grams, one plait $40$ and one cake $100$. The shop orders $100$ rolls, $10$ plaits and $5$ cakes.
+++
$5\cdot100+40\cdot10+100\cdot5=1400$ grams. You have gone along a *row* of the one table, which says "butter", and down a *column* of the other one, which says "first shop".
:::

:::atom lin.plane.eg-bakery | A bakery with two tables
A bakery makes rolls, plaits and cakes from flour and butter. One roll takes $50$ grams of flour and $5$ of butter, one plait $300$ and $40$, one cake $200$ and $100$. Two shops order by the day: the first $100$ rolls, $10$ plaits and $5$ cakes, the second $60$ rolls, $20$ plaits and $10$ cakes.

$$A=\begin{pmatrix}50&300&200\\5&40&100\end{pmatrix},\qquad B=\begin{pmatrix}100&60\\10&20\\5&10\end{pmatrix},$$

$$AB=\begin{pmatrix}9000&11000\\1400&2100\end{pmatrix}.$$

$B$ turns the numbers of days for which the two shops are supplied into numbers of rolls, plaits and cakes. $A$ turns these into grams of flour and butter. So $AB$ turns days into grams: the first shop needs $9000$ grams of flour and $1400$ of butter a day. One entry is the sum over all products of the bakery, for instance $5\cdot100+40\cdot10+100\cdot5=1400$.

$BA$ is a table too, with three rows and three columns. It adds up orders and grams without a meaning.
:::

The output of the one table must be the input of the other one. Here both are amounts of rolls, plaits and cakes. So the number of columns of $A$ must be the number of rows of $B$, and no more is needed.

:::atom lin.plane.product | One table after another
A table $A$ of real numbers with $m$ rows and $n$ columns and the entries $a_{ij}$ carries a list $x=(x_1,\ldots,x_n)$, written as a column, to the list $Ax$ with the $m$ entries $a_{i1}x_1+\cdots+a_{in}x_n$. Let $B$ be a table with $n$ rows and $k$ columns. The *product* $AB$ is the table with $m$ rows and $k$ columns and the entries
$$a_{i1}b_{1j}+a_{i2}b_{2j}+\cdots+a_{in}b_{nj}.$$
Its $j$-th column is $A$ applied to the $j$-th column of $B$.

(a) $(AB)x=A(Bx)$ for every list $x$ of $k$ numbers, and $AB$ is the only table with this property. So $AB$ means: first $B$, then $A$.

(b) $(AB)C=A(BC)$, $A(B+B')=AB+AB'$ and $(A+A')B=AB+A'B$, whenever the sizes fit.

(c) If $A$ and $B$ have as many rows as columns, the same number for both, and can be undone by $A^{-1}$ and $B^{-1}$, then $AB$ can be undone, and $(AB)^{-1}=B^{-1}A^{-1}$.

(d) For tables with two rows and two columns the factor for areas of $AB$ is the product of the factors $ad-bc$ of $A$ and of $B$.
:::

## What one gets for nothing

Look at the law $(AB)C=A(BC)$. Whoever wants to check it with entries fills half a page with sums. But what does it say?

:::pause
Say in words what $(AB)C$ and $A(BC)$ do with a list $x$. Why is there nothing to calculate?
+++
Both say: first $C$, then $B$, then $A$. In $(AB)C$ one has thought of the last two steps as one, and in $A(BC)$ of the first two. What is done is the same.
:::

This is the reward for the meaning. A law that is laborious for numbers is clear for movements. In the same way one sees how a product is undone. Who has put on first the socks and then the shoes takes off first the shoes. So $(AB)^{-1}=B^{-1}A^{-1}$, and [the same is true for all maps](/read/dev.set.maps.composite.the-way-back). And if $A$ multiplies all areas by $3$ and $B$ by $5$, then both together multiply them by $15$. Written with entries, the same statement is
$$(ad-bc)(ps-qr)=(ap+br)(cq+ds)-(aq+bs)(cp+dr),$$
and who would have seen that?

:::pause
The brackets do not change the result, but they change the work. Let $A$ and $B$ have a thousand rows and a thousand columns, and let $x$ be a list of a thousand numbers. How many products of two numbers does $(AB)x$ need, and how many $A(Bx)$?
+++
To apply a table to a list takes one product for each entry, so a million. For $A(Bx)$ one does this twice: two million.

To get $AB$ one applies $A$ to each of the thousand columns of $B$. That is a thousand million, and after that comes another million. *The same result for five hundred times the work.*
:::

## When does the order matter?

:::atom lin.plane.false-commute | Not true
It is not true that $AB=BA$ for all tables $A$ and $B$ of real numbers with two rows and two columns.
:::

The two letters at the beginning have shown it. But sometimes the order does not matter, and mostly one sees why.

- Two turns about the same point: the angles add, in either order.
- Two stretchings along the axes: each of the two directions has its own factors, and for numbers the order is indifferent.
- A stretching by the same factor in all directions, with any table: who enlarges the whole picture may do so before or after.

Write the first one down with tables, and you get something for it. To turn by $\beta$ and then by $\alpha$ is to turn by $\alpha+\beta$:
$$\begin{pmatrix}\cos\alpha&-\sin\alpha\\\sin\alpha&\cos\alpha\end{pmatrix}\begin{pmatrix}\cos\beta&-\sin\beta\\\sin\beta&\cos\beta\end{pmatrix}=\begin{pmatrix}\cos(\alpha+\beta)&\cdots\\\sin(\alpha+\beta)&\cdots\end{pmatrix}.$$

:::pause
Multiply the first column out. Which formulas do you get?
+++
$\cos(\alpha+\beta)=\cos\alpha\cos\beta-\sin\alpha\sin\beta$ and $\sin(\alpha+\beta)=\sin\alpha\cos\beta+\cos\alpha\sin\beta$. They are [the same formulas that came out of the product of two complex numbers](/read/dev.set.complex.turn.three-squares), because these tables are those numbers.
:::

[Which tables can be exchanged with a given one](/read/dev.grp.linear.commuting.three-lamps) is a longer question. And tables of numbers have more in common with numbers than one might think after the two letters, [though one thing fewer than most people expect][^zero].

[^zero]: If a product of two numbers is $0$, one of them is $0$. But $\begin{pmatrix}0&1\\0&0\end{pmatrix}$ times itself is the table of zeros.

::drills order

## The same move again and again

If a rule is a table, then to follow the rule ten times is to take the tenth power of the table. So whoever can calculate powers can look ahead without going through every day between. [Which web page comes first](/read/dev.lin.positive.links.thousand-pages) is found in this way, and the first problem below does it with the numbers of Fibonacci.

To look a thousand steps ahead one does not need a thousand products. Squaring ten times gives $A^{1024}$.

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
$$(1,0,0)\to(0,1,0)\to(1,0,1)\to(1,1,0)\to(1,1,1)\to(2,1,1).$$
So there are two ways. They are $1,2,1,2,3,1$ and $1,2,3,1,2,1$.

3. One looks for a power of $A$ without zeros. Who begins in $1$ can be anywhere after four rides, as the line above shows, and also after five, since $(2,1,1)$ has no zero. From $2$ the first ride leads to $(1,0,1)$, so four rides lead to $(2,1,1)$. From $3$ the first ride leads to town $1$, so after five rides one can be anywhere. Once all entries are positive they stay so, because from each town a bus arrives in each town. So five rides are enough: $A^5=\begin{pmatrix}2&2&1\\1&2&1\\1&1&1\end{pmatrix}$. Four are not enough, because from $3$ four rides lead to $(1,1,0)$.
:::
