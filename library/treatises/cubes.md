---
title: Cubes in a corner
question: How does one count what nobody can list?
subject: Combinatorics
treatise: counting
needs: >-
  Binomial coefficients, the sign of a permutation, and the determinant as a sum over permutations with its rules for rows and columns.
---

A room, seen from above, and cubes that are pushed into its corner. Each cube touches the floor or stands on another one, and on both sides of the corner it leans against a wall or against another cube. *Press a yellow point, and a cube comes or goes.*

[[stir|Any pile]] [[empty|Empty]] [[fill|Full]] [[grow|A larger room]]

In a room of $2\times2\times2$ there are $20$ piles, and with a little patience one can draw them all. In a room of $3\times3\times3$ there are $980$. In one of $6\times6\times6$ there are $1\,478\,619\,421\,136$. Whoever drew one of them every second would need more than forty-six thousand years.

Still, the number can be found with pencil and paper. For this one does something that looks like a mistake. One counts too much. One lets in wrong things among the right ones, gives each thing a sign, plus or minus, and takes care that **the wrong ones destroy each other in pairs.** What is left is the answer.

So one can count piles of cubes, walks beside an abyss, and trees. One understands why determinants, which were made for equations, are so good at counting. And in the end one sees what a very large pile looks like, although nobody has arranged it.

## Three colours
@ What does the picture know?

[[#flat]]Close one eye. The depth goes away, and there is a flat hexagon, covered with lozenges of three kinds. Some of them were the tops of cubes, and the others were sides that look to the left or to the right. The floor and the walls give lozenges too. An empty room is as full of them as a full one.

*Each kind always occurs equally often.* Let the room be $a$ squares deep on one side of the corner, $b$ on the other, and $c$ high. Look at it from straight above. Over each of the $ab$ squares of the floor one sees exactly one top. From the two sides one sees in the same way $ac$ and $bc$ faces.

[[#walks]]Now forget the cubes, and go through the hexagon from left to right, only over lozenges that have two upright sides. One comes in over the left one of these and goes out over the right one, and there the next lozenge begins. The left border consists of $c$ upright pieces. So there are $c$ walks. Each step leads half a cube down or half a cube up, and each walk has $a$ steps down and $b$ steps up.

A walk stops only at the right border, for nowhere else has the border an upright piece. And every lozenge with upright sides lies on one of the walks, for one can follow it back to the left. No two walks ever cross the same upright piece. *So they do not meet.*

These walks know everything. For each small triangle of the hexagon has exactly one upright side. If a walk crosses this side, the triangle belongs to a lozenge of the walk. If no walk does, the triangle makes a lozenge with its neighbour across that side, and this is one of the light ones. So every way to lead $c$ walks through the hexagon, none meeting another, belongs to exactly one covering with lozenges.

And it belongs to exactly one pile. Take the cubes apart into layers, from the floor upwards. The walk that starts lowest goes along the edge of the lowest layer, the next one along the edge of the second layer, and so on. If two layers had the same edge, the upper walk would lie exactly one cube above the lower one. Now the upper layer rests on the lower one. So its edge lies nearer to the walls or in the same place, and in the picture that is higher or equal. The walks are at least one cube apart. The other way round, let two walks start one cube apart or more, and never meet. In each step their distance changes by one cube or not at all, so it always stays at least one cube. Then the upper layer lies within the lower one.

**Piles in the room, coverings of the hexagon, and $c$ walks that do not meet are the same thing.** {walks}

## Exchange the tails
@ How does one count walks that keep apart?

A single walk is easy. It has $a+b$ steps, and one [chooses](R:dev.comb.tally.multinomial.how-many-choices) which $a$ of them lead down. So there are $\binom{a+b}a$ walks, and as many piles in a room that is one cube high. For $a=b=3$ there are $20$.

[[another|Two other walks]] [[swap|Exchange the tails]]

Now two walks. If they need not care about each other, there are $20\cdot20=400$ pairs. But some of them meet, and make no pile. How many?

[[#tail]]Take a pair that meets. Go to the *first* place where the two are together, and let them exchange all that comes after. Now the lower start leads to the upper goal, and the upper start to the lower one. We call such a pair *crossed*. Exchange once more, at the same place, and all is as it was.

And there is no other kind of crossed pair. For if the lower start leads to the upper goal, the distance of the walks, upper less lower, is positive at first and negative in the end. It changes by one cube or not at all in each step. So somewhere it is zero, and the two meet.

*So there are exactly as many wrong pairs as crossed ones.* And crossed pairs are easy to count, because nothing is asked of them. One of the walks has one step up more than before, and the other one step up less. This makes $15\cdot15=225$. What is left is $400-225=175$, and in general
$$\binom{a+b}a^2-\binom{a+b}{a-1}\binom{a+b}{a+1}.$$ {tails}
For $a=b=2$ it is $36-16=20$. Those are the piles in the smallest room.

Nobody has looked for the right pairs. The wrong ones were easier to find, since each of them has a partner that one can point at.

## Beside the abyss
@ What if the other one is a wall?

What helps two walks also helps one that is alone. It begins at the edge of an abyss, at the height $0$, takes $n$ steps up and $n$ steps down in any order, and must never fall below $0$.

[[step|Another walk]] [[turn|Turn the rest over]]

There are $\binom{2n}n$ walks in all. The wrong ones reach the height $-1$. Take the first place where this happens, and turn all that comes after it upside down, in the dashed line at $-1$. The walk ends at $-2$ now, instead of $0$. Every walk of $2n$ steps that ends at $-2$ arises like this, because it has to pass $-1$ somewhere. Turned over again, it is the old one. Such a walk has $n+1$ steps down, so there are $\binom{2n}{n+1}$ of them, and as many wrong ones. For the right ones there remain
$$\binom{2n}n-\binom{2n}{n+1}=\frac1{n+1}\binom{2n}n .$$ {wall}
For $n=4$ this is $70-56=14$. [Brackets, trees and polygons](R:dev.comb.paths.objects.same-cut) have the same numbers: read a step up as an opening bracket and a step down as a closing one.

[[#mirror]]Is this another trick? The pale walk is the picture of the first one in the dashed line. It begins at $-2$ and always does the opposite. To fall is to meet one's own mirror image. To turn the rest over is to exchange tails with it. *A wall is a second walker who does everything the other way round.*

## All at once
@ And if there are many walks?

With two walks there was one wrong order of the goals. With three there are five, and with $c$ walks $c!-1$. The wrong families no longer stand against the crossed ones, for a family can be crossed in one way and wrong in another. Now signs have to help.

[[others|Another family]] [[exchange|Exchange]]

[[#rule]]We let in every family of $c$ walks, one from each start, that end at $c$ different goals. Count the pairs of walks in which the lower start has the higher goal. If their number is even, the family counts $+1$, and if it is odd, $-1$. This is [the sign of the permutation](R:dev.grp.permutations.sign.twenty-five-exchanges) that leads from the starts to the goals.

Suppose that some walks of a family meet. Go to the first column in which two of them are in one place. If there are several such places there, take the lowest. If more than two walks come together in it, take the two that started lowest. These two exchange their tails. In the new family nothing has changed up to this place. So the rule finds the same place in it and the same two starts, and a second exchange undoes the first. But two goals have been exchanged, and that always turns the sign. *So all families in which walks meet make zero together.*

What is left? In a family in which no walks meet, their order never changes. The lowest start has the lowest goal, the next one the next, and the sign is plus. **All families, counted with their signs, give the number of piles.**

[[#sum]]And this sum is easy to write down. From the start number $i$ to the goal number $j$ there are $\binom{a+b}{a+i-j}$ walks. For each order of the goals one multiplies $c$ such numbers and adds the sign. That is a determinant:
$$\det\binom{a+b}{a+i-j}_{i,j=1,\dots,c}$$ {many}
For the room of $3\times3\times3$ it is the table in the picture, and it gives $980$.

So that is what a determinant is good at. It is a sum with a sign for every order, and whoever wants something to cancel gets the signs as a gift. Besides, one need not go through all orders, for a determinant can be [computed without writing the sum down](R:dev.lin.det.clever.seventy-seven-years). Bernt Lindström used the exchange of tails in 1973 for a question about vectors, and Ira Gessel and Xavier Viennot found in the 1980s how many countings it solves.

## The number
@ How many piles are there?

[[deeper|a larger]] [[wider|b larger]] [[higher|c larger]] [[cube|Back to 3, 3, 3]]

A determinant with $c$ rows is an answer, but one can do better. For what we did with two walks can be done with whole tables.

*Let $A$ be a table with $c\ge2$ rows and columns, and let $A_{ij}$ be what remains when the row $i$ and the column $j$ are struck out. Let $I$ be the inner table, without the first and last row and the first and last column. (For $c=2$ nothing is left of it, and its determinant counts as $1$.) Then*
$$\det A\,\det I=\det A_{11}\det A_{cc}-\det A_{1c}\det A_{c1}.$$ {jacobi}

*Proof.* Think of the entries of $A$ as unknowns, so that $\det A$ is a polynomial that is not zero. Let $B$ be the table with ones on the diagonal and zeros elsewhere, but with two other columns. In the first one stand the numbers $\det A_{11},\,-\det A_{12},\,\det A_{13},\dots$, and in the last one the numbers $\pm\det A_{cj}$, with the sign of $(-1)^{c+j}$. If one multiplies a row of $A$ by the first column of $B$, one expands a determinant along its first row. For the first row of $A$ it is $\det A$, and for the others it is a determinant with two equal rows, so $0$. With the last column it is the same, and there only the last row gives $\det A$. So $AB$ is the table $A$, with $\det A$ alone in the upper left corner and in the lower right one, and zeros below and above them. Hence $\det A\cdot\det B=(\det A)^2\det I$. Divide by $\det A$. And $\det B$ is the right side, because of its columns only the first and the last count. The signs of $\det A_{1c}$ and $\det A_{c1}$ are equal and go away. $\square$

Now take our table, and call its determinant $D(a,b,c)$. If one strikes out the first row and the first column, or the last ones, one has the table of the room that is one cube lower. If one strikes out the first row and the last column, all $i$ have become larger by one, and it is the table for $a+1$, $b-1$ and $c-1$. In the last case it is the one for $a-1$, $b+1$ and $c-1$. So
$$\begin{aligned}&D(a,b,c)\,D(a,b,c-2)\\&\quad=D(a,b,c-1)^2\\&\qquad-D(a+1,b-1,c-1)\\&\qquad\quad\cdot D(a-1,b+1,c-1).\end{aligned}$$
For $c=2$ this is the formula for two walks. And it determines all numbers from those for $c=0$ and $c=1$, because $D(a,b,c-2)$ is not zero: the empty pile is always there. (If $b-1=0$ or $a-1=0$, the room has no floor, and its determinant is $1$.) So a formula is right as soon as it obeys the rule and is right for $c=0$ and $c=1$. Percy MacMahon found one more than a hundred years ago:
$$\boxed{\;\prod_{i=1}^a\prod_{j=1}^b\frac{i+j+c-1}{i+j-1}\;}$$ {macmahon}
For $c=0$ it is $1$. For $c=1$ the numerators and denominators of each row cancel up to $\frac{a+j}j$, and the product of these is $\binom{a+b}b$.

[[#cut]]*And the rule?* Write $N(a,b,c)$ for the product, and $d=c-1$. Divide everything by $N(a,b,d)^2$. Nearly all factors cancel:
$$\begin{aligned}&\frac{N(a,b,d+1)\,N(a,b,d-1)}{N(a,b,d)^2}\\&\qquad=\frac{d\,(a+b+d)}{(a+d)(b+d)},\\[6pt]&\frac{N(a+1,b-1,d)\,N(a-1,b+1,d)}{N(a,b,d)^2}\\&\qquad=\frac{ab}{(a+d)(b+d)} .\end{aligned}$$
For the first line one needs that $N(a,b,d+1)$ is $N(a,b,d)$ times the product of all $\frac{i+b+d}{i+d}$ with $1\le i\le a$. For the second one goes from $a$ to $a+1$ with the product of all $\frac{a+j+d}{a+j}$ with $1\le j\le b$, and with $b$ in the same way.

The two lines have to make $1$ together. That is to say,
$$(a+d)(b+d)=ab+d\,(a+b+d),$$
and this one sees at once. A rectangle with the sides $a+d$ and $b+d$ consists of a rectangle $a\times b$ and an angle of the width $d$. Lay the angle out straight, and it has the length $a+b+d$. $\square$

So the number of piles hangs on one rectangle that is cut in two. For the room of $6\times6\times6$ the formula has $36$ fractions, and one needs no forty-six thousand years for them.

## Nothing to cancel
@ Can a table count without making mistakes?

The product no longer shows the lozenges. So look at the flat hexagon once more. Each of its small triangles has one upright side, on its left or on its right, and there are equally many of the two sorts. A lozenge is a triangle of the one sort with a neighbour of the other.

So write a table with a row for every triangle of the first sort and a column for every one of the second. Put $1$ where the two are neighbours, and $0$ elsewhere. To cover the hexagon with lozenges is to choose a $1$ in each row, so that each column has one of them too.

These choices are the terms of the determinant that are not zero. But the determinant gives them signs. Without signs [such a sum counts as it should](R:dev.lin.det.permanent.all-signs-plus), but nobody knows a quick way to compute it. Will the signs spoil everything?

[[#three]]*Press a yellow point.* A cube goes or comes. In the picture only the six triangles round this point have changed. They made three lozenges before, and they make three others now. Three triangles have passed their partners on in a round. To let three things go round takes two exchanges. *So the sign has not changed.*

And every pile can be taken away cube by cube. As long as there are cubes, take one that lies farthest from the corner, when one adds the steps in the three directions: nothing leans on it. So every covering has the same sign as that of the empty room. **In this table nothing cancels. Its determinant is the number of piles, or minus this number.** {table}

For the smallest room the table has $12$ rows. For $3\times3\times3$ it has $27$, and it gives $980$ like the small table with three rows. In the one all terms are right and have one sign. In the other most of them are wrong and cancel.

If one covers a chessboard with dominoes, such luck fails. Two dominoes that lie side by side can be turned, and then only two squares exchange their partners. So the sign does change. But one can help. Write the number $i$ with $i^2=-1$ into the table for each pair of squares that stand one above the other. If two dominoes are turned upright, this gives a factor $i\cdot i=-1$, and the sign is repaired. On a board without holes [such turns lead from every covering to every other](/atom/comb.tilings.flips), and so [the determinant counts again](/atom/comb.tilings.determinant). For the chessboard it is $12\,988\,816$.

## Trees
@ What else can one choose too freely?

The points of a net are joined by lines, and one can come from every point to every other. We want to take lines away, until exactly one way is left from each point to each other one. What remains is [a tree](R:dev.comb.graphs.trees.hold-together). How many are there?

[[arrows|Any arrows]] [[tree|A tree]] [[colour|Change the colour]]

Choose one point as the goal, the large one. In a tree every other point has one line on which its way to the goal begins. Draw an arrow there. So a tree gives one arrow at each point except the goal. *Press a point, and its arrow turns to the next line.*

The other way round, choose an arrow at each point as you like. If the arrows never lead round in a circle, everyone who follows them arrives at the goal. There are as many lines with an arrow as there are points without the goal, and they hold everything together, so they form a tree. If some arrows do lead round, the choice is wrong. (Two arrows against each other on one line are a circle too.)

To choose arrows freely is easy to count. One multiplies, for all points except the goal, the numbers of their lines. But how does one get rid of the circles?

[[#red]]As before, by letting in still more. Each circle may be green or red, as one likes, and each red circle counts $-1$. A choice with several red circles counts as the product.

Now let there be a circle in a choice of arrows. Number the points. A point has only one arrow, so it lies on one circle at most. Take the circle that contains the smallest number of all, and *change its colour*. The sign turns, and doing it again takes it back. So all choices with circles make zero together. Those without circles remain, and each of them counts $+1$.

[[#laplace]]And once more the sum is a determinant. Write a table with a row and a column for every point except the goal. On the diagonal stands the number of lines at the point. Beside it stands $-1$ where two points are joined, and $0$ where they are not. A term of the determinant belongs to a permutation. It leads some points round in circles, and leaves the others where they are. For a circle of $k$ points the sign is $(-1)^{k-1}$, and there are $k$ factors $-1$ from the table. Together this is $-1$. *These are the red circles.* Every point that stays brings the number of its lines, and that is the choice of an arrow.

**The number of trees is the determinant of this table.** {trees} Gustav Kirchhoff came upon it in 1847, when he calculated electric currents in wires. The proof with the colours is by Doron Zeilberger, from 1985.

## The great room
@ What does a pile look like that nobody has arranged?

[[ten|10 × 10 × 10]] [[twenty|20 × 20 × 20]] [[thirty|30 × 30 × 30]] [[new|Another pile]]

One can count piles, and so one can also draw lots among them. This one was drawn so that all piles had the same chance. *Draw another one.* It differs from the first nearly everywhere in detail, and yet it looks the same. In the middle the colours are mixed. At each of the six corners of the hexagon there is one colour only.

[[#corner]]A part of this can be read off our number. Look at the column of cubes in the very corner of the room, in a room of $n\times n\times n$. How often does it not reach the ceiling? Then no cube lies in the highest layer, for a layer that is not empty has a cube in the corner. So it is a pile in the room of the height $n-1$. The share of these piles is
$$\frac{N(n,n,n-1)}{N(n,n,n)}=\prod_{i=1}^n\frac{n+i-1}{2n+i-1}<\Bigl(\frac23\Bigr)^n,$$
because every single factor is less than $\frac23$. {corner} For $n=20$ it is about one pile in forty thousand. So at the upper corner of the hexagon there is nearly always a light lozenge. The hexagon can be turned by sixty degrees, and this carries coverings to coverings. So at the other five corners it is as rare that the lozenge of the corner is missing.

[[#circle]]{T0: The whole border between order and disorder is known. In very large rooms with three equal sides it is the circle that touches the six sides of the hexagon. Inside it all three kinds of lozenges occur everywhere, each in a proportion that depends on the place. Outside it there is one kind near each corner, up to a share of exceptions that tends to zero. Henry Cohn, Michael Larsen and James Propp proved this in 1998, and for other rooms with an ellipse.}

No single pile strives for the circle. There are simply so many piles near this shape that all the others together hardly count. To see that, one has to know how many there are, and nobody has ever made a list.

::inquiries
