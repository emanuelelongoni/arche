---
title: Linear algebra
question: What does a table of numbers say?
subject: Mathematics
tree: linear
needs: >-
  You need no linear algebra. A *vector* is here a triple of numbers, or the arrow from zero to the point with these coordinates. A *table* is a square of numbers, called a matrix elsewhere, and what it makes of a vector is said at the beginning. This page tells what happened and gives a reason where one is short. The proofs belong to the parts, for example to [the readings on determinants](R:dev.lin.det.maps.same-factor) and on [the lines that a map keeps](R:dev.lin.invariant.lines.ten-times).
---

Three sorts of grain stand in the field, good, middling and poor. Three bundles of the good, two of the middling and one of the poor give $39$ measures. Two, three and one give $34$. One, two and three give $26$. How much does one bundle of each sort give?

This is the first problem in the eighth of the *Nine Chapters on the Mathematical Art*, a Chinese book that was already old when Liu Hui wrote [his commentary on it in the year 263](https://muse.jhu.edu/book/487). Leave out the words, and nine numbers remain:
$$M=\begin{pmatrix}3&2&1\\2&3&1\\1&2&3\end{pmatrix}.$$

[[ones|One each]] [[two|1, 1, −3]] [[third|2, −3, 2]] [[answer|The answer]]

*The whole page returns to this one table.* Only once does one of its nine numbers change, to show what can go wrong. What changes otherwise is what one gives it: three numbers $x,y,z$, for the three sorts. It returns the three totals $3x+2y+z$, $2x+3y+z$ and $x+2y+3z$. Set the numbers below the picture and try to hit the three marks. The next section finds them. From there on you may set them as you like, and see which pictures answer.

## Before 263: something to clear away
@ How does one find what was given?

The numbers lie on a board as rods, one column for each harvest, the first on the right. [[#first]]The book's rule: multiply the middle column by $3$, the top number of the right one, and take the right column away from it until nothing is left at the top. [[#second]]Do the same with the left column. [[#last]]Then multiply the left column by $5$ and take away the middle one, four times.

What is left in the left column speaks of the poor grain alone: *$36$ bundles give $99$ measures*, so one gives $2\tfrac34$. With this the middle column gives $4\tfrac14$ for the middling sort, and the right one $9\tfrac14$ for the good. {rods}

Why may one do this? Each step can be taken back, so nothing is lost and nothing is added: the new columns are true for the same $x,y,z$ as the old ones. The nine numbers alone decide which steps to take, whatever the totals are.

Further on in the chapter numbers below zero appear in the columns. Liu Hui's remark on them says: [red rods for the positive, black for the negative](https://repository.kulib.kyoto-u.ac.jp/server/api/core/bitstreams/b3de5f58-b2f4-430e-bfc3-cf09ddd30deb/content).

The treatise [Elimination and rank](/treatise/planes) begins here.

## 1750: one number
@ Can the question be answered at all?

Gabriel Cramer needs the equation of a curve through given points, and for this he has to solve many equations at once. In an appendix he gives [a rule that leaves nothing to clear away](https://archive.org/details/bub_gb_HzcVAAAAQAAJ). Every unknown is a fraction, and all have the same denominator. Take one number from each row and each column of the table and multiply them. There are six ways to do it. Count in each how often a larger column number stands before a smaller one, and take the product away if that count is odd:
$$27+2+4-12-6-3=12 .$$

Seki Takakazu in Japan and Leibniz [had such rules before him](https://www.appstate.edu/~klimare/MAT5230_6_1.pdf). What the number is, Joseph-Louis Lagrange notices in 1773 in passing, at work on a body that turns: [six times a pyramid with one corner at zero](https://archive.org/details/oeuvresdelagrang03lagr). So it is the volume of a box. Its edges are the three columns of the table, $a$, $b$ and $c$.

[[#boxes]]And one sees why the rule is right. The totals are the vector $t=xa+yb+zc$. Put $t$ in the place of the edge $a$. The parts of $t$ along $b$ and $c$ only push the box askew and leave its volume as it is. So the new box is $x$ times the old one, where a box counts as negative if it is turned inside out. Hence
$$x=\frac{\text{box with }t\text{ for }a}{12},$$
and in the same way for $y$ and $z$. {box}

[[#flat]]Now let the last lot have fewer and fewer bundles of the poor grain. With $s$ of them in place of $3$, the box has the volume $5s-3$, and at $s=\tfrac35$ it is flat. All that the table can then return lies in one plane. For most totals there is no answer, and for the others there are infinitely many. {flat} [Cramer says just this of the case](https://archive.org/details/bub_gb_HzcVAAAAQAAJ) in which his denominator is zero.

## 1829: directions
@ What does the table leave in its place?

The table turns nearly every arrow into another direction. In the picture each direction is a point on a ball, and the lines show where the directions are drawn.

[[#three]]Three of them stay where they are, each with its opposite:
$$M\begin{pmatrix}1\\1\\1\end{pmatrix}=6\begin{pmatrix}1\\1\\1\end{pmatrix},\quad M\begin{pmatrix}1\\1\\-3\end{pmatrix}=2\begin{pmatrix}1\\1\\-3\end{pmatrix},$$
$$M\begin{pmatrix}2\\-3\\2\end{pmatrix}=1\begin{pmatrix}2\\-3\\2\end{pmatrix}.$$
How does one find such numbers? If $M$ multiplies an arrow other than zero by $\lambda$, then the table $M-\lambda$, with $\lambda$ taken away from each of the three numbers on the diagonal, sends this arrow to zero. So its three columns lie in one plane, and its box is flat. Its volume is $-(\lambda^3-9\lambda^2+20\lambda-12)$, and this is zero for $\lambda=1,2,6$ and for no other number. {kept}

The question came from the sky. Lagrange and Laplace had asked how the paths of the planets shift over the centuries, and met equations of this kind. Augustin-Louis Cauchy has [the planets in the title of his paper](https://arxiv.org/pdf/0704.2931), but he writes on tables that are symmetric about their diagonal, of any size. For them one can always choose axes, all [at right angles to one another](R:dev.lin.spectral.symmetric.tilted-ellipse), so that the table multiplies the arrows along each axis by one number. If the number is below zero, the arrows turn round, and if it is zero, they vanish.

Ours is not symmetric. It has its three directions all the same, though not at right angles. Other tables have none: [a quarter turn of the plane](R:dev.lin.invariant.field.quarter-turn) moves every line through zero.

[[#again]]Now apply the table again and again. The three directions do not lie in one plane, so every arrow is a sum of parts along them, and at each step these are multiplied by $6$, $2$ and $1$. If there is a part along $(1,1,1)$ at all, it soon outweighs the others, and the direction runs to $(1,1,1)$ or to its opposite. {again}

## 1858: a letter
@ Can one calculate with whole tables?

Arthur Cayley writes one letter for the whole table. Tables, he says, "[comport themselves as single quantities](https://doi.org/10.1098/rstl.1858.0002); they may be added, multiplied or compounded together". The product $MN$ is the table that does at once what $N$ and then $M$ do. In general $NM$ is a different one.

So there is $M^2$, and $M^3$, and one can put a table into an equation. Cayley finds a "remarkable theorem". Take the equation for the three numbers of the last section and write the table itself for the unknown. A plain number now means that many times the table that changes nothing. Then
$$M^3-9M^2+20M-12=0 .$$

[[#walk]]Check one place, the first: $78-9\cdot14+20\cdot3-12=0$. The picture checks the nine places in turn. Below them the four steps are drawn for your three numbers $v$, flattened from space to the page. Go along $M^3v$, then $-9M^2v$, then $20Mv$, then $-12v$, and *you stand where you began*, whatever $v$ is.

For our table there is a short reason. The left side is $(M-1)(M-2)(M-6)$, in any order. Each of the three directions is sent to zero by one of the factors, and every arrow is a sum of arrows along them. {own} For any table one needs [another](R:dev.lin.annihilate.own.four-zeros). Cayley himself had checked the tables with two and with three rows, "but I have not thought it necessary to undertake the labour of a formal proof of the theorem in the general case of a matrix of any degree."

And the farmer's question is answered once more. The equation says $M(M^2-9M+20)=12$. So the table that takes everything back is $\tfrac1{12}(M^2-9M+20)$, and no rod was moved. {inverse}

## 1888: without the axes
@ How much of the table is only a way of writing?

Giuseppe Peano, following Hermann Grassmann's book of 1844, [says what the things are that one adds and stretches](https://mathshistory.st-andrews.ac.uk/HistTopics/Abstract_linear_spaces/): any things at all for which certain rules hold. They need not be triples of numbers. If three axes reach everything and none of them can be spared, then choosing them turns each thing into a triple. And a rule from these things to themselves that takes sums to sums and multiples to multiples becomes a square table only with this choice.

So one map has many tables, one for each choice.

[[axes|Other axes]]

The arrow and what becomes of it stay where they are. Only the axes change, and the same map may now have another table. But three things do not change: the sum along the diagonal, $9$; the sum of the three small determinants that are left if one strikes out a row and the column with the same number, $20$; and the volume of the box, $12$. For they are the numbers in the equation for $\lambda$. Whether an arrow is multiplied by $\lambda$ [has nothing to do with the axes](R:dev.lin.bases.matrix.two-tables), so on all axes the equation begins with $\lambda^3$ and has the solutions $1$, $2$ and $6$, and only one equation of the third degree does that. {axes}

[[#own]]Now take the three directions of 1829 as the axes. The table becomes
$$\begin{pmatrix}6&0&0\\0&2&0\\0&0&1\end{pmatrix}.$$
On these axes the totals $39,34,26$ read $33\tfrac34$, $3\tfrac14$ and $1$. To find what was given, one divides by $6$, by $2$ and by $1$. {totals} *All the work has gone into the choice of the axes.*

Not every map can be written so simply. The table with the rows $1,1$ and $0,1$ keeps only one line through zero, and no choice of axes makes it diagonal. {shear}

## 1907 and 1998: chances
@ What becomes of a walk after a long time?

In each row of our table the numbers add up to $6$. Divide by $6$, and each row is a list of chances. Think of three places. Whoever is at the first stays there with the chance $\tfrac36$, goes to the second with $\tfrac26$ and to the third with $\tfrac16$. The other two rows speak for the other two places. The three numbers below the picture say in which proportion the walkers begin, up to rounding to whole walkers, and anything below zero counts as nothing. If none is above zero, the walkers are shared out as evenly as possible. Or press a place, and all of them begin there.

Now the table works on rows. If the row $p$ holds the chances of being at the first, the second and the third place, then $\tfrac16pM$ holds them one step later. Multiply the rows of $M$ by $7,8,5$ and add them up. This gives $42,48,30$, six times $7,8,5$, so the proportion $7:8:5$ stays as it is. Every other beginning differs from it by a sum of multiples of $(-1,0,1)$ and $(1,-1,0)$. At each step the first of these is multiplied by $\tfrac26$ and the second by $\tfrac16$, so both tend to zero. {chances} So wherever the $200$ walkers began, after some steps one expects about $70$ of them at the first place, $80$ at the second and $50$ at the third. Their real numbers go on swaying about these.

In 1907 Oskar Perron proves that [every table of positive numbers behaves like this](https://arxiv.org/pdf/1801.05252): one of its numbers is positive and larger than the size of all others, and there is a direction for it whose coordinates are all positive. {perron} The year before, Andrei Markov had begun to study chances that [depend on what came just before](https://digitalcommons.liberty.edu/honors/1097).

[[#search]]In 1998 Sergey Brin and Lawrence Page describe [a new search engine](https://snap.stanford.edu/class/cs224w-readings/Brin98Anatomy.pdf). A "random surfer" keeps clicking on links and now and then, being bored, starts on some page at random. The places are the pages of the web, and the rank of a page is the share of the time that the surfer spends there. The table has a row for every page, and nobody solves the equations with rods. One applies the table again and again.

## What comes back
@ Was it there from the start?

Here are the six readings together. Change the three numbers once more, and see which of them answer. The box does not: it belongs to the table alone.

The numbers $1$, $2$ and $6$ are in each. The box has the volume $1\cdot2\cdot6=12$. Sum of the diagonal: $1+2+6=9$. The equation of the table is $(M-1)(M-2)(M-6)=0$. The walk forgets its beginning at least as fast as the powers of $\tfrac26$ die away. If one chooses the axes at will, these three numbers are all that is left: every table with three rows whose numbers are $1,2,6$ is our map, seen on other axes. {back}

And one of them stood in the field from the first day. **Each of the three lots has six bundles.** If a bundle of each sort gave the same, each lot would give six times as much. Nobody has to calculate for that: it is the direction $(1,1,1)$, and it is multiplied by $6$.

But the farmer does not choose the axes at will. The question was about good, middling and poor grain, and only on the axes that belong to these three do the numbers $9\tfrac14$, $4\tfrac14$, $2\tfrac34$ say what a bundle of each gives. The chances too are tied to them: on other axes some of the nine numbers can be negative, and then they are no chances.

## Around it
@ Where does the likeness stop?

Nearly every subject makes tables. With each neighbour there is a point where the likeness stops.

- **Groups.** The tables of one size that can be taken back form [a group](/subject/groups), and the volume of the box turns their products into products of numbers. But a group knows only one operation. Tables can also be added, and then some of them cannot be taken back.
- **Fields.** The rule with the rods needs only the four operations, so it can be carried over to every field, with some care. One may multiply an equation only by a number that is not zero, and in the field with five elements the book's $5$ is zero. And if a zero stands where one wants to clear away, one takes in its place a column of the board that is still to come and has another number there. If there is none, one goes on to the next sort of grain. Also the same table may say something else there. In the field of two elements $1+1=0$. There $12$ is $0$, the first row and the third become equal, and the table cannot be taken back. {two}
- **Rings.** If one admits only whole numbers, one may not divide by $12$. Then [only one triple of whole totals in twelve](R:dev.lin.det.division.one-in-five) comes from whole $x,y,z$: in each block of $12\cdot12\cdot12$ of them exactly $144$. {twelve}
- **Geometry.** A table that can be taken back sends lines to lines and planes to planes, and parallel ones stay parallel. Of lengths and right angles it knows nothing. They have to be added as a further choice.
- **Analysis.** Take a smooth map between two spaces of the same finite dimension. If one goes a little way from a point, what it returns changes as a table says, up to an error that becomes small even beside the step. This table is the derivative at the point. But for all polynomials the list of axes $1,x,x^2,\dots$ has no end. And there a map of this kind can keep all things apart and still not reach everything: multiplying by $x$ does so, for it never gives $1$. {apartkept}
- **Combinatorics.** Write $1$ where two points of a network are joined, and $0$ where not. The powers of this table count the walks. But two different networks can have the same numbers $\lambda$, so these do not tell what the network looks like. {networks}
- **Physics.** In quantum mechanics a quantity is given by a map. If it can take only finitely many values, they are the numbers $\lambda$ of this map. But place and momentum are of another kind. Take the smooth functions on the line that, with all their derivatives, fall off faster than any power of $x$. On them $Q$ multiplies by $x$, and $P$ is the derivative times $-i\hbar$. Then $PQ-QP$ multiplies every function by the same number, $-i\hbar$. No two tables of finite size can do that, for the diagonal of $PQ-QP$ always adds up to $0$. {physics}

## The parts
@ Where does one go in?

Each part of the subject is an argument of its own. One of them is written.

::treatises

This page has kept to one square table with whole numbers in it, and it was a lucky one. Tables that are not square, two maps that one compares, and products of several factors have histories of their own.
