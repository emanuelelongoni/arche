---
title: Elimination and rank
question: What may one change, and what stays?
subject: Linear algebra
treatise: elimination-t
needs: >-
  You need [vectors that span a space, and independent ones](R:dev.lin.bases.basis.one-name), [the dimension of a space](R:dev.lin.dimension.size.changing-places), and what one can do [where one may divide](R:dev.lin.systems.how-many-solutions). Matrices are called tables here, and what is done with them is explained.
---

Three planes in space, and usually one point that lies on all of them. The planes are three equations,

$$\begin{aligned}x+y+z&=6\\x+2y-z&=2\\2x-y+z&=3 .\end{aligned}$$

Each is printed in its own ink, and where all three lie over one another the paper is black. Turn the space, with a finger or the mouse. The black changes its shape, for almost everywhere in it the planes only stand one behind another. But one point lies on all three. It has a ring.

[[swing|Swing a plane]] [[home|Put them back]]

Now swing a plane. Subtract the first equation from the second, and the second plane is another plane. *The point has not moved.* One can change every equation and never the answer. How far does that go: what may be changed, and what stays?

## The planes swing
@ What does elimination decide?

Add to one equation a multiple of another. Whoever solves the old equations solves the new ones, and the multiple can be subtracted again, so nobody new comes in. **The solutions are the same.** {same}

In space it looks like this. The first two planes meet in a line, which is white in the picture now. Write $E_1$ for $x+y+z-6$ and $E_2$ for $x+2y-z-2$. Where both are $0$, so is $E_1+tE_2$. So the plane $E_1+tE_2=0$ holds the white line, whatever $t$ is. If $t$ runs through all numbers, it swings about the line and takes every position but that of the second plane. For take a point $P$ on another plane through the line, but not on the line. There $E_2$ is not $0$, and with $t=-\frac{E_1(P)}{E_2(P)}$ the plane holds the line and $P$, so it is that one. {hinge} The third plane cuts the line where it did before.

So swing with a purpose.

[[#steps]]Subtract the first equation from the second, and twice the first from the third. Then $x$ is gone from both.

[[#floor]]Add three times the second to the third, and $y$ is gone from it as well. What is left of the third equation is $-7z=-21$, a level floor. Its height is $z=3$.

[[#walls]]Now go back up. With $z$ known, the second plane swings until it says $y=2$, and with both known the first one says $x=1$. {point}

The three planes are now the walls and the floor of a room, and the point stands in its corner. It was there all the time.

## No point at all
@ What prevents a system from being solvable?

Three planes need not meet. Take the first two as before, and as the third $2x+3y=9$. [[#tent]]Each two of them meet in a line, the three lines are parallel, and the space between is a tent without ends. {tent}

Why is there no point? Add the first two equations, and they say $2x+3y=8$. Subtract this from the third, and what is left is $0=1$.

That is one way to fail. **There is no other.**

*If a system has no solution, then some combination of its equations says $0=1$.* {obstruct}

*Proof.* Run the elimination. Take an unknown, and look for an equation in which it stands and that has not been used. If there is one, let this equation *own* the unknown, and use it to clear the unknown from all the others. Then take the next unknown. In the end each equation that still holds an unknown owns exactly one, and that one stands in no other equation. If some equation has lost all its unknowns and says $0=c$ with $c\ne0$, divide by $c$. It was made from the old ones, so it is the combination. If none does, set the unknowns that nobody owns to $0$, and each equation gives the value of the one it owns. (If all that is left is $x+y=1$, it owns $x$. Then $y$ is $0$ and $x$ is $1$.)

So whoever says "it can be solved" shows a point, and whoever says "it cannot" shows a combination. Both can be checked in a moment. [One of the two always exists](R:dev.lin.systems.obstruction.no-solution).

## Twenty-five lamps
@ How does one see that something is impossible?

Nothing of this needed space, or numbers with a decimal point. It needs adding, multiplying and dividing. So take the smallest world in which these can be done, with $0$ and $1$ only, and $1+1=0$.

Here are twenty-five lamps. Press one, and it changes, together with its neighbours above, below, left and right. **Put them all out.**

[[lampnew|Another pattern]] [[lampall|All on]] [[lamphint|Show the answer]]

To press twice is to press not at all, and the order does not matter. So a way to play is a set of lamps to be pressed, twenty-five unknowns that are $0$ or $1$. And each lamp gives an equation: the presses on it and on its neighbours add up to $1$ if it is lit, and to $0$ if not.

[[#quiet]]Elimination says when this can be won. Some of the $25$ equations, added up, lose all their unknowns. Which ones? Choose a set of lamps such that every press changes an *even* number of them. There are only two such sets, besides the empty one and their sum, which holds the lamps that lie in exactly one of them. {quiet} One can find them by hand. Choose which lamps of the first row belong to the set. A press on a lamp changes it and its neighbours, and an even number of these must belong. So the lamp itself and those above, left and right decide about the one below. The first row decides the second, the second and the first decide the third, and so on. Of the $32$ first rows only four leave the last row satisfied as well: $00000$, $10101$, $11011$ and $01110$. The two sets are drawn here in blue and in pink. If the lit lamps meet such a set in an odd number, the number stays odd, whatever one presses, and it will never be nought. If they meet both sets evenly, no sum of the equations says $0=1$, and by the last section there is a solution. Half of all patterns meet the blue set evenly, for one lamp is only blue, and to switch it makes pairs of an even and an odd pattern. Half of these meet the pink one too, for one lamp is only pink. **Of the $2^{25}$ patterns one can put out exactly a quarter.** {quarter}

And if all lamps are on? Both sets have twelve lamps, so it can be done. But it can be done on *every* board. Hang up any finite number of lamps and wire them as you like, if only each lamp changes itself, and the wires work both ways.

*If all lamps are on, they can all be put out.* {allon}

*Proof.* Suppose that it cannot be done. Then some of the equations add up to $0=1$. So there is a set $S$ with an odd number of lamps, such that every press changes an even number of lamps in $S$. Press each lamp of $S$ once, and count all the changes in $S$. This is a sum of even numbers, so it is even. But two lamps of $S$ that are joined change each other, and give two changes. What is left is that each lamp of $S$ changes itself. That is one change for each, an odd number. So the sum is odd, and there is no such set.

Nobody has said which lamps to press. We only know that nothing prevents it. Klaus Sutner published this in 1989.

## Every road, one end
@ Why does every road lead to the same reduced matrix?

Leave the unknowns away and keep the numbers. An elimination is now a play with the rows of a table, or *matrix*. One may add a multiple of one row to another, multiply a row by a number that is not $0$, and exchange rows. Play until the table looks like this: each row that is not all zeros begins with a $1$, farther to the right than the row above, this $1$ stands alone in its column, and rows of zeros lie at the bottom.

There are many ways to go. On the picture two players begin with one table, and each chooses by chance. So that the numbers stay small, they are counted modulo $5$: only the remainder on division by $5$ is kept, and $1:2$ is $3$, because $2\cdot3=6$.

[[race|Another table]]

[[#end]]**They end with the same table.** {onlyone}

*Proof.* Do not look at the rows. Look at the columns. In the first table here the fourth column is twice the first plus the third. Then it is so in every table that comes after, since each move does the same to all columns. And it was so before, since each move can be undone.

Now look at the end. Call a column an *owner* if it holds a leading $1$. The first owner has its $1$ in the first row and zeros elsewhere, the second owner in the second row, and so on. An owner is not a combination of the columns to its left, for these all have a $0$ where it has its $1$. A column that is not an owner has entries only in rows whose owners stand to its left. So it *is* a combination of these owners, in one way only, and its entries say which.

So the first table already says which columns will be owners, and what the entries of all the others will be. The end was fixed before anybody moved.

This says more than that one gets the same. *Two tables can be carried into each other by moves on the rows exactly if they end alike.* {complete} What stays when the rows move is this last table, all of it and nothing else.

## Let the columns move too
@ What is left when both bases are free?

[[#stamp]]Allow more, and less will stay. Now one may play with the columns as well as with the rows. What survives this? To the table of a map, such moves are what [another choice of the two bases](R:dev.lin.rank.normal.sixteen-matrices) does.

Here is a table of $0$ and $1$ drawn as a picture. Choose some rows and some columns, and ink every place where they cross. That is a *stamp*. Two stamps on one place cancel, since $1+1=0$. **Draw a picture, and see how many stamps it takes.**

[[draws|Another picture]] [[drawc|Clean paper]] [[drawp|Print it]]

A stamp is a column times a row. [[#peel]]One finds them by taking away. Choose any place that is inked. Its whole column and its whole row make a stamp. (For numbers in general, divide by the number at that place.) Take it from the picture, and that row and that column are empty, and stay so. Go on until nothing is left.

*However one chooses, one needs the same number of stamps, and nobody can do it with fewer.* {stamps} This number is the *rank*.

*Proof.* The column of the second stamp is empty where the first one had its place, the column of the third is empty at the places of the first two, and so on. So no column of a stamp is a combination of the later ones, and they are independent. Now each column of the picture is a combination of the $r$ columns of the stamps. It works the other way too. The column of the first stamp is a column of the picture. The column of the second is a column of the picture less a multiple of the first, and so on. So both span the same space, and $r$ is its dimension. If somebody does it with $s$ stamps, the columns of the picture are combinations of $s$ columns, so $s$ is at least $r$.

The proof counted columns, but a stamp has a row as well, and the same words hold for rows. So a table with a thousand rows and three columns has at most three independent rows. **The rows have the same rank as the columns.** {rowcol}

[[#normal]]And this number is all that survives. No move changes it: a move on the rows keeps the space that the rows span, and a move on the columns keeps the space of the columns. And one can always reach the same end. Take a place that is not $0$ and make it a $1$. With its row clear the rest of its column, and with its column the rest of its row. Go on in the other rows and columns. In the end there are single ones, no two in a line, and rows and columns can be exchanged until they stand on the diagonal. There are $r$ of them, since the rank is still $r$. *Two tables of the same size can be carried into each other by moves on rows and columns exactly if they have the same rank.* {rank}

## Only slides
@ By how much does a map multiply volume?

[[#slide]]Now allow less. No row may be multiplied, and none exchanged. One move is left, the first one: add to a row a multiple of another. A square table of real numbers also makes a block: its rows are the edges. (The map that the table describes carries the unit cube to another block, whose edges are the columns. [Both have the same volume](R:dev.lin.det.unique.twenty-seven-terms), so what we find here is also the number by which the map multiplies volume.) Take the three rows of our equations, $(1,1,1)$, $(1,2,-1)$ and $(2,-1,1)$.

The move slides one face of the block along itself. The base is the same and the height is the same, so *the volume stays*. The same steps as before turn the crooked block into a straight one, with the edges $1$, $1$ and $7$. {seven} To know its volume, one need only look.

The number that slides keep has a sign too, here $-7$, since [area is better off with one](R:dev.lin.det.sign.two-squares), and volume is so for the same reason. For blocks in $n$ dimensions, and for numbers of any kind that one can divide, it is the *determinant*, [the one number that is linear in every row, is $0$ when two rows are equal and is $1$ on the unit cube](R:dev.lin.det.unique.twenty-seven-terms). We ask once more: is it all that stays?

**Two tables with $n$ rows and $n$ columns, whose rows are independent, can be carried into each other by slides exactly if they have the same determinant.** {slides}

*Proof.* Add $m$ times the second row to the first. Since the determinant is linear in the first row, it grows by $m$ times that of a table with two equal rows, which is $0$. So slides keep it. The other way round, if $n=1$ the table is its determinant. (A table with no rows has the determinant $1$, and there is only one.) Let $n$ be at least $2$. The first column is not all zeros, since then the rows would be dependent. If there is something below the top, add a multiple of that row to the first, so that a $1$ stands at the top. If the only entry that is not zero is the top one, first add its row to another. With this $1$ clear the column. Then do the same with the rows below, which have one column less, and so on. In the last row a number $d$ remains, and nothing can be done about it. It is not $0$, for slides keep the rows independent, and so no row becomes zero. So one can clear what stands above, in the last column with $d$ and in the others with their $1$. Now the table has $1,\dots,1,d$ on its diagonal and zeros elsewhere, and its determinant is $d$. (From rows $(2,0)$ and $(0,3)$ one comes to $(2,0)$ and $(2,3)$, then to $(1,-\frac32)$ and $(2,3)$, to $(1,-\frac32)$ and $(0,6)$, and to $(1,0)$ and $(0,6)$.) So two tables with the same determinant slide to the same table. Slide from the one down to it, and up again to the other.

This also says what a volume with a sign *is*. Suppose that somebody has another way to give a number to any $n$ rows, one that slides do not change, and that is multiplied by $c$ if a row is, for every number $c$, also a negative one or $0$. On the table with $1,\dots,1,d$ it has $d$ times the value that it has on the unit cube. If the rows are dependent, slides make one of them zero. For then some multiples of them add up to $0$, not all with the factor $0$. Divide by one of the factors that are not $0$, so that it becomes $1$, and add to its row the others with theirs. Multiply it by $0$: nothing has changed, so the number is $0$, and so is the determinant. So it is the determinant, times one constant. {only}

## Where it goes

We asked one question three times. Say what may be changed, and find what stays.

- **Rows may move:** the reduced table stays.
- **Rows and columns may move:** one number stays, the rank.
- **Rows may only slide, in a square table:** one number stays, the determinant. If the rows are independent, it is all that stays.

[[#sixteen]]Each time the list is complete, for slides as long as the rows are independent. If two tables of the same size agree in what stays, one can get from the one to the other. The picture shows the first two games for small tables, two by two with $0$ and $1$. There are $16$ of them. When rows move they fall into $5$ families, and when columns move too into $3$. {sixteen} Blue has rank $1$ and pink has rank $2$.

There is a fourth game, and it is the hardest. Here each move on the rows forces one on the columns, which comes after it. Whoever adds $m$ times the second row to the first must then take $m$ times the first column from the second. Whoever exchanges two rows must exchange the same two columns, and whoever multiplies a row by $c$ must divide the column with the same number by $c$. That is what happens to the table of a map from a space to itself when one looks at it from another basis. Then the rank stays and the determinant stays, and so does the sum of the numbers on the diagonal. Still they are not all. The tables $\begin{pmatrix}1&0\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&1\\0&1\end{pmatrix}$ agree in all three, but the first one never changes. Over the complex numbers [the whole list is known](/atom/lin.operator.jordan), for tables of one size: for every number $\lambda$ and every $k\ge1$, the rank of $(A-\lambda)^k$, where $\lambda$ is taken from each place of the diagonal. {similar}

::inquiries
