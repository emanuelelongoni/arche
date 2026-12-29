---
title: The same number over every point
question: How little need one know of a group that moves things about?
subject: Groups
treatise: uniform-fibres
needs: >-
  You need [what a group is](R:dev.grp.foundations.units-of-a-monoid.undo), [cosets](R:dev.grp.cosets.lagrange.equal-cosets), [how a group moves things](R:dev.grp.actions.orbit-map.fibres-are-cosets), and [normal subgroups](R:dev.grp.cosets.normal-subgroups.blocks-that-multiply).
---

A cube can be turned in $24$ ways so that it fills the same space as before. These turns are a group, and they move whatever one can see in the cube: its faces, its corners, its axes. In how many really different ways can they move things about, if every thing can be brought to every other?

In exactly eleven. Here they are. Each is something in the cube, and *any* set on which the $24$ turns act, if it is not empty and they can bring each thing to each other, behaves like exactly one of these. {eleven}

We shall write one table with a row for each, and then cover up more and more of it. At each stage something is forgotten, and at each something can still be proved.

## Every fibre has the same size
@ Why is something counted the same number of times over every point?

Choose one of the eleven, say the eight corners, and one corner $x$. For each corner $y$ collect the turns that carry $x$ to $y$. If $g$ is one of them, all of them are the $gh$, where $h$ leaves $x$ alone, and $g$ itself comes from the $h$ that does nothing. So each collection is as large as the group $H$ of turns that leave $x$ alone. For the corners that is three, and $8\cdot 3=24$.

$$\#\text{things}\cdot\#H=24 .$$ {fibres}

And $H$ tells everything about the row. [The things *are* the cosets $gH$](R:dev.grp.actions.coset-action.every-transitive-action), moved by multiplication. Start from another thing, and $H$ is replaced by [a conjugate $gHg^{-1}$](R:dev.grp.actions.coset-spaces.conjugate-subgroups). So the kinds of moved set are the subgroups up to conjugacy. The cube has $30$ of them, in $11$ classes, and that is why there are eleven rows. They are counted by going through all cases.

## The table
@ What does a group look like through its action on the cosets of a subgroup?

Now forget the things and their names. Keep only numbers. For each row $X$ and each kind of subgroup $K$ write down **how many things of $X$ are left alone by every turn in $K$.** Burnside called these numbers marks. The columns stand in the same order as the rows, the largest set and the smallest subgroup first.

One would think that much is lost. Nothing is.

**A finite set on which the group acts, in one piece or in many, is determined by its eleven marks.** {marks}

[[#columns]]*Proof.* If $K$ leaves the coset $gH$ alone, then $K$ lies in $gHg^{-1}$. So in the row of $H$ there is a zero in every column whose $K$ does not fit into a conjugate of $H$, and all numbers above the diagonal are zero, for there $K$ has at least as many elements as $H$ and is not conjugate to it. On the diagonal stands no zero, because $H$ leaves its own coset alone. Now take any set, and let it consist of $n_1$ copies of the first row, $n_2$ of the second, and so on. The last column is zero except in the last row, so its mark gives $n_{11}$. Take these away. The last column but one now gives $n_{10}$, and so on to the first. $\square$

The table still remembers the first stage. **Each row is divisible by its number on the diagonal.** {diagonal} The turns that carry $H$ to itself by conjugation, taken modulo $H$, move the cosets $gH$ by $gH\mapsto gnH$, where $n$ is such a turn. This commutes with everything the group does, so it carries each set of things left alone to itself, and none of these moves, except to do nothing, leaves any coset where it is. There are as many of them as the diagonal says, because $H$ leaves $gH$ alone exactly when $g$ carries $H$ to itself. So the things left alone fall into equal families, one more time.

## Sums with the table
@ What does one learn from pairs?

If two sets stand side by side, their marks are added. If one takes all *pairs* of a thing here and a thing there, their marks are multiplied, since a turn leaves a pair alone exactly when it leaves both parts alone. {pairs} So one can calculate with sets as with numbers, and the table does the work.

**Choose any two in the picture, and the table does the sum.** Take pairs of faces. The row of the faces is $6,2,2$ in the columns of nothing, the half turn through faces and the quarter turn, and $0$ elsewhere. Multiplied by itself it gives

$$36,\quad 4,\quad 4 .$$

Begin at the right, as in the proof. In the column of the quarter turn stands $4$, and one row of faces brings $2$, so there are two such rows. They use up $12,4,4$. What is left is $24,0,0$, and that is the row of the positions, once:

$$36=6+6+24.$$ {faces}

So there are exactly three ways in which two faces can lie to each other. A face and itself make $6$ pairs, a face and the one opposite make $6$, and a face and a neighbour make $24$. And because the last piece is the row of positions, *a face and a neighbour, named in order, fix the whole cube*: no turn but the one that does nothing leaves both alone. **The numbers alone say that there are three kinds, with $6$, $6$ and $24$ pairs.** Only to name them does one look at the cube.



## One turn at a time
@ How can one count things that are the same after a movement?

Cover the columns of all subgroups that need more than one turn to make them. Five columns are left: to do nothing, the half turn about an axis through two faces, the half turn about an axis through two edges, the third of a turn, and the quarter turn. We know what each single turn leaves alone, and not what several leave alone together.

One thing is still known exactly. Count the pairs of a turn $g$ and a thing $x$ with $gx=x$. Turn by turn this gives the marks of the single turns, each taken as often as there are turns of its kind. Thing by thing, each family of $m$ things that can be brought to one another gives $m\cdot\frac{24}{m}=24$, by the first stage. So

$$\text{number of families}=\frac1{24}\sum_{g}\#\{x: gx=x\} .$$ {orbits}

This is [the count of orbits](R:dev.grp.actions.burnside.counting-orbits), one of the most used formulas about groups.

And now something *is* lost, and one can see it in the cube. It has thirteen axes: three through faces, four through corners, six through edges. Put the three and the four on one side. On the other side put the six, and add the cube itself, as one more thing. Seven here, and seven there. **Every single turn leaves as many alone on the left as on the right.** {seven} To do nothing leaves $7$ and $7$, a half turn of either kind $3$ and $3$, a third of a turn $1$ and $1$, a quarter turn $1$ and $1$.

Yet the two are not the same. On the right there is one thing that all turns leave alone, the cube, and on the left there is none. Whoever watches one turn at a time cannot tell them apart, and that is precisely what characters do. For take the things of a set as a basis of a space over the complex numbers, and let each turn move the basis as it moves the things. In the matrix of a turn there is a $1$ on the diagonal for each thing that stays, and a $0$ for each other. So the sum of the diagonal, which is the character, [is the number of things left alone](/atom/grp.extensions.permutation-character). It is the same for both sets, and [a representation of a finite group on a space of finite dimension is determined by its character](/atom/grp.extensions.character-determines-representation) up to a change of basis. So the two sets give the same representation. {same} In the table the eleven rows, cut to five columns, obey six independent equations of this kind. This is the smallest. With fewer than seven things it cannot happen, and with seven it happens only here. {smallest} This too was found by going through all cases.

## Only how many
@ How much room does a number leave?

Cover everything but the first column. We know only how many things there are, and that each can be brought to each. A group of order $36$ acts so on four things. What can be said?

[[#pigeon]]There are only $4\cdot3\cdot2\cdot1=24$ ways to rearrange four things. So two different elements $g$ and $g'$ do the same, and $g^{-1}g'$ does nothing at all. The elements that do nothing form a normal subgroup, which is not only the identity, nor the whole group. A group with more than one element and without such a subgroup is called *simple*. **So no group of order $36$ that can act like this is simple.** {thirtysix} In general [a simple group that moves $n$ things in earnest](R:dev.grp.actions.n-factorial.small-index) has at most $n!$ elements.

Where would one find the four things? In the last stage.

## Only what remains
@ What does a remainder prove?

Cover even the number, and keep [what is left of it when it is divided by a prime](R:dev.nt.division.linear-congruence.what-remainders-keep). Look at the table again, and write only whether each mark is even or odd. **Seven of the eleven columns become equal.** They are the columns of the subgroups with $1$, $2$, $4$ or $8$ elements. The other four become equal in pairs, so of eleven columns three are left. For if $K$ is half of a larger subgroup $L$, then $L$ moves the things that $K$ leaves alone in families of one or two, so both columns are even or odd together. The third of a turn is half of a group of six, and the group of twelve is half of all.

*Proof.* Let $K$ have $p^k$ elements, where $p$ is prime, and let it move the things of a finite set. By the first stage every family under $K$ has a number of things that divides $p^k$. It is $1$, or a multiple of $p$. The families of one are the things that $K$ leaves alone. So

$$\begin{gathered}\#\{\text{things left alone by }K\}\\\equiv\ \#\{\text{all things}\}\pmod p .\end{gathered}$$ {congruence}

This is [what a prime sees of an action](R:dev.grp.actions.fixed-point-congruence.modulo-p).

For $p=2$ every such column agrees with the first, up to even numbers. For $p=3$ it is the column of the third of a turn, and no other.

### What odd and even can prove

So little is left, and it proves one of the great theorems about *all* finite groups, and then that no group of order $36$ is simple. It takes three steps.

**First, all are alike.** Let $G$ have $p^k m$ elements, where $p$ does not divide $m$, and let $P$ be a subgroup with $p^k$ elements. Take the row of $P$. It has $m$ things, and $m$ is not a multiple of $p$. So **any** subgroup $Q$ whose order is a power of $p$ leaves something alone there, a coset $gP$, and then $Q$ lies in $gPg^{-1}$. In one line: all such $P$ are conjugate, and every such $Q$ lies in one of them. This is [Sylow's second theorem](R:dev.grp.sylow.conjugacy.conjugate-and-counted). {sylow} In our table it is the row of the three axes, where all seven numbers are odd, and so none is zero.

**Second, there is one.** This is found in the same way. Let $G$ move the sets of $p^k$ of its own elements by multiplication. Their number is not a multiple of $p$, since in

$$\frac{p^km}{p^k}\cdot\frac{p^km-1}{p^k-1}\cdots\frac{p^km-p^k+1}{1}$$

the top and the bottom of each fraction after the first hold the same power of $p$. So neither is the size of some family among them. The elements that leave one set of this family alone then form a group whose order is a multiple of $p^k$. It has at most $p^k$ elements, because only the identity leaves a single element of $G$ alone.

**Third, count them.** Let $P$ act on the conjugates of $P$ itself. It leaves only one of them alone, for if it leaves $gPg^{-1}$ alone, both lie in the group of elements that carry $gPg^{-1}$ to itself. By the theorem just proved they are conjugate there, and so they are equal. So their number is $1$ more than a multiple of $p$, and it divides $m$, because the elements that carry $P$ to itself contain $P$. For order $36$ and $p=3$ it is $1$ or $4$. If it is $1$, that subgroup is normal. If it is $4$, *there are the four things* of the last section. **In either case no group of order $36$ is simple.** {simple}

## Nothing, then all
The stages were one table, seen through a mask with fewer and fewer openings. With all columns it is the set itself. With those of single turns it is a character. With one column it is a number, and modulo two that column agrees with six others.

And the reasons ran in a circle. That every fibre has the same size gave the first line, the sum over the turns, the divisibility along the rows, and at last the remainder. The remainder says least about one set, and it needs only two assumptions: that the order of the group is a power of a prime, and that the set is finite.

## Where it goes
::inquiries
