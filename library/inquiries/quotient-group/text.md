title: As if it were nothing
question: When can the fibres themselves be multiplied, so that they form a group?
design: quotient-group
needs: whole numbers and fractions, products of moves (explained), simple areas, proof by contradiction
colour: #5b3f8f
form: chapters

# Heaps
@ When can one add heaps?

Three parties share all the votes. The newspaper rounds each share to whole per cents, and next day somebody writes an angry letter: the three numbers add up to $99$. Where has the hundredth voter gone?

:::piece percent
:::

*Move the two shares. The third party gets the rest.* You will find sums of $99$, of $100$ and of $101$.

Nobody has made a mistake. The newspaper has put the numbers into heaps. All shares from $33.5$ to just below $34.5$ lie in one heap, with the name $34$. Then the readers add names of heaps, as if they were numbers. That sometimes goes wrong.

:::try thirds
How often does it go wrong with three parties? Suppose that the parts of the first two shares behind the point are independent of each other and anything at all, each with the same chance.
+++ A hint
Let $s$ and $t$ be the errors that rounding makes in the first and the second share, rounded less exact. As halves are rounded up, an error is greater than $-\frac12$ and at most $\frac12$. What is the error in the third share, if the sum comes out right?
+++ Another hint
Draw a square with the side $1$ for all pairs $(s, t)$.
+++ Ours
An error is greater than $-\frac12$ and at most $\frac12$. All three errors together are the error of the sum. If the sum is right, the third error is $-s - t$, so $-\frac12 < -s-t \le \frac12$. If on the other hand $-s-t$ lies within these limits, then it really is the third error, because it leads from the third share to a whole number, and the sum is right. So the sum is right exactly if $-\frac12 \le s + t < \frac12$.

In the square of all pairs this cuts off two corners. Each is a triangle, half of a square with the side $\frac12$, and has the area $\frac18$. The borders have no area, so for the chance it does not matter which of them are included. The sum is right with the chance $\frac34$.
:::

One time in four the names do not add up. Could the newspaper have chosen better heaps?

Look at a case in which everything goes well. Throw all whole numbers with the same last digit into one heap. (Take numbers from $0$ on, and leave the negative ones for a moment.) To add a number from the heap $7$ and one from the heap $8$ gives a number from the heap $5$. It does not matter at all *which* two numbers. One can add the heaps themselves.

Now do the opposite. Forget the last digit and keep the others: $140, 141, \dots, 149$ are one heap. Then $142 + 153 = 295$, but $149 + 158 = 307$. The first summands are from one heap, and so are the second ones, and the sums are from different heaps. Rounding is of this kind. *The last digit may be kept and the others forgotten. The other way round it does not work.* Why?

:::try step
Divide all numbers, whole or not, positive or negative, into heaps in any way. Suppose that the heap of a sum depends only on the heaps of the two summands. Suppose that two numbers $u$ and $u + d$ lie in one heap. Show that then *every* number $x$ lies in one heap with $x + d$. What follows for rounding?
+++ A hint
How does one come from $u$ to $x$?
+++ Ours
Add the number $x - u$ to both. From $u$ and $u + d$ one gets $x$ and $x + d$. The summands lay in one heap, and the second summand was the same. So the sums lie in one heap.

If one rounds all numbers, $34.0$ and $34.3$ lie in one heap. If the heaps could be added, every number would lie in one heap with the number that is $0.3$ larger, and so with that which is $0.6$ larger, and so on. So $34$ would lie in one heap with $64$. Rounded shares must fail, however one places the borders, and rounding to tenths does not help either.
:::

So a heap cannot be a small region with borders. As soon as two things are the same, all things that differ by the same amount are the same.

:::try whole
Find all ways to divide *all* whole numbers, also the negative ones, into heaps so that heaps can be added.
+++ A hint
If two different numbers lie in one heap, let $m$ be the smallest positive difference that occurs between two numbers of one heap.
+++ Ours
Each number may be a heap for itself. That is one way, and nothing is forgotten.

Otherwise let $m$ be the smallest positive difference in a heap. Each $x$ lies in one heap with $x + m$, and so with all numbers $x + km$. So all numbers that leave the same remainder on division by $m$ lie in one heap. Two different remainders have a difference between $0$ and $m$, and so they do not. These are the heaps of a clock with $m$ hours. For $m = 1$ there is one single heap.
:::

:::law Heaps of whole numbers
Let the whole numbers be divided into heaps, so that the heap of a sum depends only on the heaps of the summands. Then either each number is alone, or there is an $m \ge 1$ such that two numbers lie in one heap exactly if their difference is a multiple of $m$.
:::

There is nothing else. To count as nothing means here to lie in the heap of $0$. Whoever divides the whole numbers into heaps and wants to go on adding has only to say *which is the smallest positive number that counts as nothing*, or that there is none. The rest follows. (It is not enough to say that $6$ counts as nothing. This is also so on the clocks with $1$, $2$ and $3$ hours.)

:::answer 0
**When can one calculate with heaps instead of things?** A first answer, however rough. You may think of the newspaper and of the last digit.
:::

:::found
- Three rounded shares add up in three cases out of four, if chance decides what stands behind the point
- If two things in a heap differ by $d$, then in the same way everywhere
- All heaps of whole numbers that can be added
:::

# Coloured tables
@ Which division of a group fits the multiplication?

Let us leave the numbers. A **group** is a collection of things that one can put together: $xy$ is again a thing of the collection, brackets do not matter, there is a thing $1$ that changes nothing, and each $x$ can be undone by some $x^{-1}$. The order may matter. The moves of three cards are such a group, with six elements, and so are the eight moves by which a square fits its hole. We write $xy$ for "first $y$, then $x$".

Divide the group into lots, and give each lot a colour. Then write the whole multiplication table, row by row and column by column, and sort the rows and the columns by lots. In each place stands a product, and it gets the colour of its lot.

:::piece blocks
:::

*Choose a group and a division.* Sometimes the table falls into blocks of a single colour. Then you can stand far away, so that you see only the blocks, and what you see is a multiplication table again, a smaller one. Sometimes the blocks are mixed, and from far away there is only noise.

:::try nothing
Suppose that the lot of $xy$ depends only on the lots of $x$ and $y$. Let $K$ be the lot in which $1$ lies. Show:

- products of elements of $K$ lie in $K$, and $k^{-1}$ lies in $K$ if $k$ does
- if $k$ lies in $K$, so does $gkg^{-1}$, for every $g$
- the lot of $x$ consists of exactly the elements $xk$ with $k$ in $K$.
+++ A hint
An element $k$ of $K$ lies in one lot with $1$. So wherever it occurs in a product, one may put $1$ in its place, and the lot remains the same.
+++ Ours
As an element $k$ of $K$ may be replaced by $1$, the product $kk'$ lies in the lot of $1 \cdot 1 = 1$. And $1 = kk^{-1}$ lies in the lot of $1 \cdot k^{-1}$, so $k^{-1}$ lies in $K$. In the same way $gkg^{-1}$ lies in the lot of $g \cdot 1 \cdot g^{-1} = 1$.

The product $xk$ lies in the lot of $x \cdot 1 = x$. If on the other hand $y$ lies in the lot of $x$, then $x^{-1}y$ lies in the lot of $x^{-1}x = 1$. So $k = x^{-1}y$ is in $K$, and $y = xk$.
:::

So if a division fits, all of it is known when one lot is known, the one with $1$. The element $gkg^{-1}$ is a **look** of $k$: undo $g$, do $k$, do $g$ again. The lot of $1$ must contain all looks of its elements. And from every set with these properties one can make a division that fits.

:::try enough
Let $K$ contain $1$, with two elements also their product, with each element what undoes it, and all its looks. Put $x$ and $y$ into one lot if $y = xk$ with a $k$ in $K$. Show that the lots can be multiplied and form a group.
+++ A hint
Take $xk$ and $yk'$ instead of $x$ and $y$. Bring the $k$ past the $y$.
+++ Ours
That it is a division: $x$ is in its own lot, since $1$ is in $K$. If $y = xk$, then $x = yk^{-1}$. If $y = xk$ and $z = yk'$, then $z = x\,kk'$.

Now $xk \cdot yk' = xy \cdot (y^{-1}ky)\,k'$. The bracket is a look of $k$, so it is in $K$, and so is its product with $k'$. So $xk \cdot yk'$ lies in the lot of $xy$. The lot of the product is therefore certain.

That brackets do not matter is taken over from the group. The lot of $1$ changes nothing, and the lot of $x^{-1}$ undoes the lot of $x$.
:::

If a division is given already, it is not enough to look at the lot of $1$. One must also see that the other lots are the sets $xK$. Divide the clock with six hours into the lots $\{0, 3\}$, $\{1, 2\}$ and $\{4, 5\}$. The first one has all the properties, and all are equally large. But $0 + 1 = 1$ and $3 + 1 = 4$ lie in different lots, although $0$ and $3$ lie in the same one.

:::law Lots that multiply
Let a group be divided into lots. The lot of a product depends only on the lots of its factors exactly if there is a set $K$, which contains $1$, all products, inverses and looks of its elements, such that the lots are the sets $xK$. Then the lots form a group.
:::

:::read R:dev.grp.cosets.quotient-group.cosets-form-a-group | When do the lots form a group?
The group that the lots form, how one calculates in it, and why $K$ and the group of the lots together do not yet tell which group one began with.
:::

A set $K$ with the first three properties, not necessarily with the looks, is a **subgroup**. From it too one can make lots $xK$ of equal size. But the blocks may be mixed. How badly?

:::try mixed
For three cards let $K$ consist of $1$ and the exchange of the first two places. How many colours does a block contain? Then in general: the block of the lots $xK$ and $yK$ contains the products $xk\,yk'$. Show that the number of its colours does not depend on $x$, and that it is $1$ exactly if $y^{-1}Ky$ lies in $K$.
+++ Ours
There are three lots of two. Look at the piece: the blocks in the column of $K$ itself have one colour, and all others have two.

In general $xk\,yk' = xy\,(y^{-1}ky)\,k'$. So its lot is that of $xy\,(y^{-1}ky)$. If one multiplies with $xy$ from the left, different lots remain different. So there are as many colours as there are lots that contain a $y^{-1}ky$, and $x$ has no part in it. It is one lot exactly if they all lie in the lot of $1$, in $K$.
:::

:::try halfof
Let $K$ be a subgroup that has exactly half of the elements of a finite group. Show that nothing can go wrong. Is the same true for a third?
+++ A hint
There are only two lots. What is $xk$ if $x$ is not in $K$? And $kx$?
+++ Ours
Let $g$ not be in $K$. Then the lot $gK$ is everything outside $K$, because it has the right size and no element in common with $K$. The set $Kg$ of all $kg$ is everything outside $K$ too, for the same reasons. So $gK = Kg$, so for each $k$ there is a $k'$ in $K$ with $gk = k'g$, and $gkg^{-1} = k'$. For $g$ in $K$ there is nothing to show.

For a third it is not true. With three cards, $1$ and an exchange are a third of the six moves, and we have just seen mixed blocks.
:::

## Without undoing

All of this used that things can be undone. What happens without it?

:::try many
Count things, with the numbers $0, 1, 2, 3, \dots$ and with adding. Nothing can be taken away. Make three heaps, *none*, *one* and *many*, where many means two or more. Can the heaps be added? What has become of "all lots are equally large", and of "one lot decides all others"?
+++ Ours
They can. None and a heap give this heap, one and one are many, and many with anything is many.

But two of the heaps hold one number each, and the third holds infinitely many. And the heap of $0$ decides nothing. Here it is $0$ alone. It is also $0$ alone if each number has its own heap, or if there are the two heaps *none* and *some*. These too can be added.
:::

So the step from $u$ to $x$, which made everything equal, was the undoing. In a group whatever happens at one place happens everywhere. That is why one may say so briefly what a division that fits does: *these things here, and no others, count as nothing.* All else follows.

:::found
- A division fits exactly if its table falls into blocks of one colour
- If a division fits, the lot of $1$ decides the others. It has products, inverses and looks, and every set $K$ that has them gives the lots $xK$, which fit
- Without undoing there are "none, one and many"
:::

# The border of a floor
@ What does one see if one walks round it?

Here is a floor with $18$ squares, and there are bars, each of which covers three squares in a row. The bars may lie along or across. Six of them have the right area.

:::piece floor
:::

*Press squares to add them to the floor or take them away.* The line says whether the floor can be covered. The floor at the beginning, call it the *hat*, cannot. One may find that out by trying. But why not?

There is a well known way to show such things: colours. Colour the squares in three colours, going diagonally, so that the three squares of a bar always have three different colours. If a floor can be covered, there are equally many squares of each colour.

:::try colours
Number the columns and the rows of the hat from $0$. The square in the column $i$ and the row $j$ gets the remainder of $i + j$ on division by $3$ as its colour, or, another time, that of $i - j$. Show that each bar has all three colours in both cases. Then count for the hat. From below its rows are the columns $1$ to $4$, then twice $0$ to $5$, then $2$ and $3$.
+++ Ours
If one goes along a bar, $i$ or $j$ grows by $1$ with each step, and so the remainder runs through all three.

The two long rows can be covered by bars, so they have equally many of all colours. Below, for $i + j$ with $j = 0$, stand the colours $1, 2, 0, 1$. Above, with $j = 3$, the colours of $2$ and $3$ are $2$ and $0$. Together that is each colour twice. For $i - j$ it is the same, because $j$ is $0$ or $3$.
:::

So colours see nothing. Perhaps better colours would? One could put any numbers on the squares, so that the sum of each bar is $0$, and look at the sum of the floor. That will not help either.

:::try negative
Suppose that one may lay bars on top of one another, also outside the floor, and that there are also *negative* bars, which take away one layer from three squares. Show that then the hat can be made: in the end one layer lies on each of its squares and none anywhere else. Why is it then hopeless to look for better colours?
+++ A hint
The two rows in the middle are easy. Lay two bars below, on the columns $1, 2, 3$ and $2, 3, 4$. What is too much, and what is missing?
+++ Another hint
Two upright bars, of which one stands one step higher than the other, differ only at their ends.
+++ Ours
Two bars below give the columns $1, 2, 3, 4$, and in the columns $2$ and $3$ there is a second layer. That is what is missing above. In the column $2$ put an upright bar on the rows $1, 2, 3$ and a negative one on the rows $0, 1, 2$. This takes away a layer below and adds one above. Do the same in the column $3$. Together with four bars in the middle rows there are eight bars and two negative ones.

If numbers are written on the squares and each bar has the sum $0$, then so has each negative one, and the hat too. So no such numbers can tell the hat from a floor that can be covered.
:::

John Conway and Jeffrey Lagarias found in 1990 [something that sees more](https://doi.org/10.1016/0097-3165(90)90057-4). Do not count what lies on the floor. Walk round it.

## Words for walks

Write $a$ for a step to the right and $b$ for a step upwards, $a^{-1}$ for a step to the left and $b^{-1}$ for one downwards. A walk along the lines is a word, read from left to right. So here $xy$ means first $x$, then $y$, the other way round than with the moves. Whoever walks round a bar that lies along the floor, with the bar on the left hand, writes
$$a\,a\,a\;b\;a^{-1}a^{-1}a^{-1}\;b^{-1} .$$
We are going to treat certain words as if they were nothing. If a step is taken and at once taken back, that is nothing: we strike out $aa^{-1}$ and the like. And now also: *three steps in the same direction count as nothing.* We strike out $aaa$ and $bbb$ wherever they stand, and we may also insert them. Then nothing is left of the word above, because $a^{-1}a^{-1}a^{-1}$ undoes $aaa$, and $b$ and $b^{-1}$ meet. The upright bar gives $a\,bbb\,a^{-1}b^{-1}b^{-1}b^{-1}$, and that is nothing too.

Two words are in one lot if one can be turned into the other by striking out and inserting. This division fits: if one puts together two words, it does not matter whether one strikes out before or after. The lots are a group. We shall call it the *short words*. In it $aaa = 1$ and $bbb = 1$, and so $a^{-1} = aa$ and $b^{-1} = bb$.

:::try glue
A floor without holes, whose border is one closed path that touches itself nowhere, has been covered with bars. Show that the word of its border is nothing among the short words. It does not matter where one begins to walk.
+++ A hint
Two floors lie side by side and share a piece of their borders. How does one get the walk round both from the walks round each?
+++ Another hint
Begin at one end of the common piece. In the two walks it is passed in opposite directions.
+++ Ours
If one begins to walk elsewhere, $uv$ becomes $vu = u^{-1}(uv)u$, a look of the first word. If one is nothing, so is the other.

If the floor is a single bar, we have seen it. Otherwise take a bar that has a part of its border in common with the border of the floor. The border of this bar leaves the border of the floor somewhere. From there follow it until it comes back to the border of the floor. This path $p$ runs inside the floor and cuts it into two floors with fewer bars, whose borders again touch themselves nowhere. Begin at the start of $p$. The walk round one part is $p\,u$, the one round the other is $v\,p^{-1}$, where $u$ and $v$ are pieces of the old border. The walk round the whole, begun at the end of $p$, is $u\,v$. Among the short words let $pu$ and $vp^{-1}$ be nothing. Then $u = p^{-1}$ and $v = p$, and $uv = p^{-1}p$ is nothing. So one can go on to smaller and smaller floors, until only single bars are left.
:::

:::law Walk round it
If a floor whose border is one closed path without self-contact can be covered with bars of three squares, then the word of its border is $1$ in the group of the short words.
:::

Now we must be able to see whether a word is nothing. Sort it: put together equal letters that stand side by side, and strike out threes. In the end there stand single $a$ or $a^{-1}$, and between them single $b$ or $b^{-1}$, in turn. If anything is left, could it perhaps vanish by cleverly inserting something?

:::try strike
Let a word be left with $n \ge 1$ letters, in turn $a^{\pm1}$ and $b^{\pm1}$. Show that it is not nothing. For this find moves $A$ and $B$ of finitely many points for which $AAA$ and $BBB$ change nothing, and for which the word moves a point.
+++ A hint
Let the first letter carry the point $0$ to the point $1$, the second one $1$ to $2$, and so on.
+++ Another hint
So that $AAA$ is nothing, each point that $A$ moves must go round in a round of three. Give each letter one more point of its own.
+++ Ours
Take the points $0, 1, \dots, n$ and for each letter one more point, $e_1, \dots, e_n$. The letter number $i$ gets the round that takes $i - 1$ to $i$, $i$ to $e_i$, and $e_i$ to $i - 1$, if it has no minus sign. If it has one, it gets the opposite round, so that the letter itself, as the inverse, still takes $i - 1$ to $i$. The letters $a$ have numbers that differ by at least $2$, so their rounds have no point in common. Let $A$ be all of them together, and $B$ all the rounds for the letters $b$. Then $AAA$ and $BBB$ change nothing.

If words are read from the left, letter after letter, then everything that is struck out or inserted changes nothing in what the points do. Our word carries $0$ to $n$. So it is not nothing.
:::

:::try hat
Walk round the hat. Begin at the lower left corner of its lowest row, and keep the hat on your left hand. What is left of the word?
+++ A hint
The beginning is $aaaa\,b\,a\,bb$.
+++ Ours
The walk is
$$aaaa\;b\;a\;bb\;a^{-1}a^{-1}\;b\;a^{-1}a^{-1}\;b^{-1}\;a^{-1}a^{-1}\;b^{-1}b^{-1}\;a\;b^{-1} .$$
As threes are nothing, $aaaa = a$, $a^{-1}a^{-1} = a$, $b^{-1}b^{-1} = b$ and $bb = b^{-1}$. So
$$a\,b\,a\,b^{-1}\;\;a\,b\,a\,b^{-1}\;\;a\,b\,a\,b^{-1}$$
is left, three times the same. These are twelve letters in turn, and nothing more can be struck out. So the hat cannot be covered.
:::

The colours had counted, and in counting the order is lost. The walk keeps the order. That is the whole difference: $aba\,b^{-1}$ three times is not nothing, although as a sum it would be six times $a$, and six is a multiple of three.

:::try backwards
Is every floor whose border vanishes among the short words one that can be covered? Look at six squares: a column of four, one more on the left of its top, and one more on the right of its foot.
+++ Ours
Walk round it, beginning at the lower left corner of the foot: $aa\,b\,a^{-1}\,bbb\,a^{-1}a^{-1}\,b^{-1}\,a\,b^{-1}b^{-1}b^{-1}$. If one strikes out $bbb$ and its opposite, $aa\,b\,a^{-1}a^{-1}a^{-1}\,b^{-1}a$ is left, and then $aa\,b\,b^{-1}a = aaa$. That is nothing.

But the square on the left of the top is in a row of two and in a column of one. No bar can lie on it. So the law has only one direction. If something is left, the floor cannot be covered. If nothing is left, one does not know yet.
:::

:::answer 1
**When can one calculate with heaps instead of things?** You have now decided yourself what counts as nothing: a step that is taken back, and three equal steps. What does one gain by such a decision, and what does one risk?
:::

:::found
- A floor that no colouring can tell from one that can be covered
- The group of the short words, made by a decision
- The walk round a covered floor is nothing, if its border is one closed path that does not touch itself
:::

# Ends and area
@ What is left of a walk if one forgets less?

Three equal steps do not count as nothing now. Take all walks with steps to the right, upwards, to the left and downwards, and strike out only what is taken back at once. What could one forget now, so that something simple is left?

If one lets $a$ and $b$ change places, very much is lost. Of a walk only the end remains: how many steps to the right altogether, how many upwards. Each closed walk is nothing. Let us forget a little less. The word
$$c = a\,b\,a^{-1}b^{-1}$$
is the shortest closed walk on which no step is taken back at once, apart from standing still. It goes round a single square. We do not say that it is nothing. We only say: *it may change places with everything.*

:::piece walk
:::

*Walk.* The line gives the end and one more number, $A$. It counts the coloured squares, the orange ones as negative. A number in a square says how many times it counts. (If the walk is not closed, think of it as closed in this way: first go right or left until the beginning is straight above or below, and then go there.) Find a second walk with the same end and the same $A$, then one with the same end and another $A$.

:::try collect
Among the words in which $c$ may change places with everything, show: $ab = c\,ba$. Use this to bring every word into the form $c^A\,b^y\,a^x$. What are $x$ and $y$?
+++ A hint
From $c = aba^{-1}b^{-1}$ follows $c\,ba = ab$. Which letters must be moved to the left?
+++ Ours
$c\,ba = aba^{-1}b^{-1}ba = ab$. In the same way one finds $a\,b^{-1} = c^{-1}\,b^{-1}a$ and $a^{-1}b = c^{-1}\,b\,a^{-1}$ and $a^{-1}b^{-1} = c\,b^{-1}a^{-1}$, by multiplying the first equation with what undoes $a$ or $b$. Each time a step $b$ or $b^{-1}$ goes past a step $a$ or $a^{-1}$ to the left, there appears a $c$ or a $c^{-1}$. These may be brought to the front at once. At last all $b$ stand before all $a$, and what stands side by side and undoes each other is struck out.

In all this one thing has not changed: the number of letters $a$ less the number of letters $a^{-1}$, if one also counts those inside of $c$. For $c$ contains one of each, and one strikes out one of each. So $x$ is the number of steps to the right less those to the left, and $y$ is the same for up and down. So $(x, y)$ is the end of the walk.
:::

:::try area
What is $A$? Show that a step upwards contributes to $A$ the number $x$ at which it is done, and a step downwards $-x$. What does this mean for a closed walk that does not touch itself?
+++ A hint
Bring the letters $b^{\pm1}$ to the front one after the other, the first one first. Past which letters must a certain $b$ go?
+++ Another hint
Divide the inside of the walk into rows of squares. How long is a row, if its right border is a step upwards and its left border a step downwards?
+++ Ours
A letter $b$ must go past all letters $a^{\pm1}$ that stand before it. For each $a$ there is a $c$, and for each $a^{-1}$ a $c^{-1}$. Together that is $c^x$, where $x$ is the place at which one is before this step. For $b^{-1}$ it is $c^{-x}$.

Let a closed walk go round a piece of the plane, with the piece on the left hand. In each row the borders are steps up and down. If one goes through the row from right to left, there is a step up, where the inside begins, then a step down, where it ends, and so on. A piece from $x'$ to $x$ contributes $x - x'$, the number of its squares. So $A$ is the *area*. If one walks the other way round, it is minus the area. If the walk crosses itself, each square counts as often as one walks round it with the square on the left, less the times with the square on the right.
:::

:::law Ends and area
Two walks are equal, if one only decides that $c = aba^{-1}b^{-1}$ may change places with everything, exactly if they have the same end $(x, y)$ and the same number $A$. If one does first a walk with $(x, y, A)$ and then one with $(x', y', A')$, the result is
$$(x + x',\; y + y',\; A + A' + x\,y') .$$
:::

:::try triples
One thing is missing in the proof. We have seen that equal ends and equal $A$ make two walks equal. Why can two walks with different $A$ not be equal all the same, by some chain of changes that we have not thought of? And why the term $xy'$?
+++ Ours
The second walk begins at $(x, y)$ and not at $(0, 0)$. So all its steps upwards and downwards are done $x$ further to the right. That is $x$ more for each step up and $x$ less for each step down, together $xy'$.

Now take the triples as they are, with this multiplication. It is a group. Brackets do not matter: both ways one gets $A + A' + A'' + xy' + xy'' + x'y''$. The triple $(0, 0, 0)$ changes nothing, and $(-x, -y, xy - A)$ undoes $(x, y, A)$. Here $a = (1, 0, 0)$, $b = (0, 1, 0)$, and $c$ comes out as $(0, 0, 1)$, which may change places with everything. So every change that is allowed leaves the triple as it is. Different triples cannot become equal.
:::

So one letter more is kept than if all things may change places, and this letter is the area. A surveyor who walks round a field and writes down each step has written its area into the word. They need not see the inside.

## Long numbers in short words

:::try shorthand
How can one write $c^{100}$ with $40$ letters $a^{\pm1}$, $b^{\pm1}$? Show that $c^m$, for $m \ge 1$, can be written with at most $4s$ letters, where $s$ is the smallest positive whole number with $s^2 \ge m$.
+++ Ours
$c^{100}$ is a closed walk with the area $100$. A square with sides of ten steps does it: $a^{10}b^{10}a^{-10}b^{-10}$.

For $m$ squares lay full rows of $s$ squares above one another and, if there is a rest, one more row with the rest, beginning on the left. There are at most $s$ rows. The walk round this figure is as long as the one round a rectangle with the sides $s$ and at most $s$, because the step in the outline takes away no length. So it has at most $4s$ letters.
:::

:::try fence
Show that one cannot do much better. A closed walk with $n$ steps has $|A| \le \frac{n^2}{16}$, also if it crosses itself.
+++ A hint
Let $p$ steps be to the right or left and $q$ up or down, $p + q = n$. How far apart can the places $x$ be that the walk visits?
+++ Another hint
A closed walk has as many steps up as down. So one may subtract the same number from all $x$, and $A$ remains the same.
+++ Ours
The walk is closed, so half of the $p$ steps go to the right. So all $x$ lie in an interval of length at most $\frac p2$. Let $m$ be the middle of this interval. As there are as many steps up as down, $A$ is also the sum of $\pm(x - m)$ over the $q$ steps up and down. Each of these numbers is at most $\frac p4$. So $|A| \le \frac{pq}4$. And $pq \le \left(\frac{p+q}2\right)^2 = \frac{n^2}4$.
:::

Queen Dido's problem, how much land one can enclose with a given fence, has become a question about how briefly one can write a power. This is how it often goes. One forgets most of a thing, in a way that fits, and what remains turns out to be something that one had known for a long time under another name.

:::found
- If the smallest closed walk may change places with everything, the end and the area remain
- A rule for putting areas together, with a term $xy'$
- $c^m$ can be written with about $4\sqrt m$ letters, and not with fewer than $4\sqrt m$
:::

# Worth the same
@ When may one put one game in the place of another?

Until now it was clear what is to be put together, and we chose what counts as nothing. Here is a case in which it is given what counts as nothing, and the group has to be found.

Two people play a game with things on a table. They move in turn, and the same moves are allowed to both. At each time there are only finitely many moves, and for each game there is a number of moves that no play of it exceeds. Who cannot move has lost. From here on, *game* always means a game of this kind. In one game there is a heap of stones, and one takes as many as one likes from it, at least one. In another one there are pins in a row, close together, and with a ball one knocks over one pin or two that stand side by side. (Pins with a gap between them do not stand side by side.)

In each such game one of the two can force a win. Let us call a game **won** if this is the one who moves first, and **lost** if it is the second. A game is won if some move leads to a lost one. It is lost if every move leads to a won one. An empty table is lost.

Two games can be played *together*: $G + H$ means that both stand on the table, and who is to move chooses one of them and makes a move there. So one can add games. Can one find out who wins in $G + H$ if one knows it for $G$ and for $H$?

:::piece games
:::

*Choose two games and ask who wins when they are played together.* Then fill in the whole table and arrange it. Colours appear in blocks.

:::try twins
Show that $G + G$ is always lost. Show that $G + L$ is won or lost as $G$ is, if $L$ is lost. And can one say anything about $G + H$ if both are won?
+++ A hint
In $G + G$ you are the second player. Do what a mirror does.
+++ Ours
In $G + G$ the second player makes each move of the first one in the other copy. So the second player has always a move left, and the first one is stuck at some time.

Let $L$ be lost, and $G$ too. Then the second player answers each move in the same game in which it was made, as they would do there alone. So they always have an answer, and $G + L$ is lost. If $G$ is won, the first player moves in $G$ to a lost game $G'$, and then $G' + L$ is lost, with the other player to move.

If both are won, everything is possible. Two heaps with one stone each are lost together. A heap with one stone and one with two are won: take one from the two.
:::

So the lost games are as good as nothing. One may put them on the table or take them away, and it is all the same. So let us do what we have always done, and *let the lost games count as nothing.* But one cannot undo a game, or so it seems. So we have to be careful. Say that $G$ and $H$ are **worth the same** if for *every* game $X$ the games $G + X$ and $H + X$ are both won or both lost. Then one may put one in the place of the other, whatever else is on the table.

:::try worth
Show that $G$ and $H$ are worth the same exactly if $G + H$ is lost. Then show that the lots of games of equal worth form a group. What undoes $G$?
+++ A hint
If $G + H$ is lost, compare $G + X$ with $G + H + H + X$.
+++ Ours
If they are worth the same, take $X = H$. As $H + H$ is lost, so is $G + H$.

Let $G + H$ be lost. Lost games may be added without any change. $H + H$ is lost, so $G + X$ is won exactly if $G + (H + H) + X$ is. This is $(G + H) + (H + X)$, and as $G + H$ is lost, it is won exactly if $H + X$ is.

If $G$ and $G'$ are worth the same, so are $G + H$ and $G' + H$: this is the definition, with $H + X$ in the place of $X$. So the lots can be added. The lot of the lost games changes nothing. And $G + G$ is lost, so *each game undoes itself*.
:::

Look at what has happened. Games cannot be undone. A game that lies on the table does not go away if one adds another one. But if one looks only at worth, everything can be undone, and we have a group. There was no group before we made the heaps.

What are the elements of this group? Take the heaps of stones. Two heaps with different numbers $m > k$ are not worth the same. The first player takes stones from the larger heap until both are equal, so the two together are won. So there are at least the lots of $0, 1, 2, 3, \dots$ stones. The surprise is that for our games there are no others.

:::try heap
A game $G$ allows only finitely many moves, and suppose that each of them leads to a game that is worth a heap. Let $m$ be the smallest of the numbers $0, 1, 2, \dots$ that does *not* occur as such a heap. Show that $G$ is worth a heap of $m$ stones. What follows for all our games?
+++ A hint
You have to show that $G$ together with a heap of $m$ is lost. So you are second. Answer every move.
+++ Ours
If the first player moves in $G$, they reach something that is worth a heap of $k \ne m$. Two different heaps together are won, and you are to move.

If the first player takes stones from the heap, so that $k < m$ remain, then $k$ occurs among the moves in $G$, because $m$ was the smallest number that does not. So you move in $G$ to something that is worth a heap of $k$. Now two games of equal worth lie on the table, and that is lost, for the one who has to move.

So $G$ with a heap of $m$ is lost, and they are worth the same. For all games it follows step by step: a game without moves is worth $0$, and each game leads by its moves to games that come to an end sooner.
:::

:::law Every game is a heap
Take games in which both players have the same moves, finitely many at each time, in which every play has at most a certain number of moves, and in which who cannot move has lost. Each of them is worth a heap of stones, and just one size of heap.
:::

That there are only finitely many moves at each time is needed. Take a game that begins like this: one names any number $n$, and then a heap of $n$ stones lies there. Every play comes to an end. But together with a heap of $m$ stones the first player wins, for they name $m$, and then two equal heaps lie there. So this game is not worth any heap of finitely many stones. There is no smallest missing number.

:::try pins
Which heaps are rows of $1, 2, 3, 4, 5, 6$ pins worth? First you need sums of small heaps. Find $1 + 2$ and $1 + 3$, and $1 + 4$, with the rule of the smallest missing number. Then find out who wins with rows of $3$, $4$ and $5$ pins together.
+++ A hint
From a heap of $1$ and a heap of $2$ the moves lead to $0 + 2$, to $1 + 1$ and to $1 + 0$.
+++ Ours
From $1 + 2$ one reaches $2$, $0$ and $1$. The smallest missing number is $3$. As each heap undoes itself, $1 + 3 = 2$ and $2 + 3 = 1$. From $1 + 4$ one reaches $4$, and $1 + k$ with $k = 0, 1, 2, 3$, that is $1, 0, 3, 2$. So $1 + 4 = 5$.

One pin: $1$. Two pins: one reaches $0$ and $1$, so $2$. Three pins: one reaches rows of $2$, of $1$, and two single pins, $1 + 1 = 0$. So $3$. Four pins: rows of $3$; $1$ and $2$, worth $3$; $2$; $1$ and $1$, worth $0$. The numbers $3, 2, 0$ occur, so it is $1$. Five pins: $4$, worth $1$; $1$ and $3$, worth $2$; $2$ and $2$, worth $0$; $3$, worth $3$; $1$ and $2$, worth $3$. So it is $4$. Six pins: $5$, worth $4$; $1$ and $4$, worth $0$; $2$ and $3$, worth $1$; $4$, worth $1$; $1$ and $3$, worth $2$; $2$ and $2$, worth $0$. So it is $3$.

Rows of $3$, $4$ and $5$ are worth $3 + 1 + 4 = 2 + 4$. As $2$ and $4$ are different heaps, this is won.
:::

In general one adds heaps by writing the numbers in binary and adding without carrying. Charles Bouton proved in 1901 that heaps of stones together are lost [exactly if this sum is $0$](A:comb.games.nim). Now let $s$ be the sum of $a$ and $b$ without carrying. Then the sum of $a$, $b$ and $s$ is $0$, so heaps of $a$, $b$ and $s$ stones together are lost. So the first two together are worth the third.

That not only heaps of stones but all our games can be calculated in this way was discovered by Roland Sprague and Patrick Grundy, one after the other and without knowing of each other, in the nineteen-thirties. Somebody who has a very complicated game before them need not remember it. They remember one number.

:::answer 2
**When can one calculate with heaps instead of things?** Newspapers, tables, floors, walks and games. In which of these was there a group before, and in which only afterwards? What had to be shown in each case, so that it was allowed?
:::

:::found
- Lost games count as nothing, and then each game undoes itself
- Every game of this kind is worth a heap of stones
- A group that is there only after one has made the heaps
:::

# Too much
@ Can one divide out so much that nothing can be seen any more?

We may decide what counts as nothing. But we do not decide what follows. Sometimes much more goes than one wanted.

## If the order shall not matter

Somebody finds it tiresome that $xy$ and $yx$ may be different, and decides that the order shall not matter. What is left of the group?

:::try orderless
Let $K$ be the set of all products of elements of the form $xyx^{-1}y^{-1}$. Show that the lots $xK$ form a group in which all things can change places. Show also that $K$ is the least that one must forget. What is left of the moves of three cards? And of the walks?
+++ A hint
What does $gxyx^{-1}y^{-1}g^{-1}$ look like, if one puts a $g^{-1}g$ between any two letters?
+++ Ours
An element $xyx^{-1}y^{-1}$ is undone by $yxy^{-1}x^{-1}$, which has the same form. A look of it by $g$ is $x'y'x'^{-1}y'^{-1}$ with $x' = gxg^{-1}$ and $y' = gyg^{-1}$. So $K$ has all that is needed. $xy = (xyx^{-1}y^{-1})\,yx$, so $xy$ and $yx$ lie in one lot. (A lot $Kg$ is the same as $gK$.)

If in some group of lots all things can change places, then the lot of $xyx^{-1}y^{-1}$ is that of $xx^{-1}yy^{-1} = 1$. So all these elements, and their products, must be in the lot of $1$.

With three cards the elements $xyx^{-1}y^{-1}$ are moves with an even number of exchanges, so only $1$ and the two rounds are possible. And a round really occurs. Let $x$ exchange the first two places and $y$ the last two. Then $x^{-1} = x$ and $y^{-1} = y$, so $xyx^{-1}y^{-1} = (xy)^2$. Here $xy$ is a round, and a round done twice is the other round. So $K$ consists of $1$ and both rounds. Two lots are left, and what remains of a move is whether it is even or odd. Of a walk only the end is left, as we have seen.
:::

## What comes back at some time

:::try comesback
In a group in which all things can change places, let $T$ be the set of the elements $t$ with $t^n = 1$ for some $n \ge 1$. Show that $T$ can be made to count as nothing, and that among the lots only $1$ comes back in this way. If the order matters, can $T$ always be the lot of $1$? Take the moves of the whole numbers $z \mapsto z + k$ and $z \mapsto k - z$.
+++ A hint
A reflection of the row of numbers, done twice, is nothing. What do two different reflections make, one after the other?
+++ Ours
If $s^m = 1$ and $t^n = 1$, then $(st)^{mn} = 1$, as they can change places. And $(s^{-1})^m = 1$. So $T$ has products and inverses, and looks are no question here, as $gtg^{-1} = t$. Let the lot of $x$ be such that $x^n$ is in $T$. Then $(x^n)^m = 1$ for some $m \geq 1$, so $x^{nm} = 1$, and $x$ was in $T$ already. So of the elements that come back only $1$ is left.

For the moves of the whole numbers it is different. Each reflection $z \mapsto k - z$ is nothing if done twice. So all of them would have to count as nothing. But two reflections, $z \mapsto -z$ and then $z \mapsto 1 - z$, make $z \mapsto z + 1$. This one never comes back. It must go too, and so everything goes. The set $T$ of those that come back is not a subgroup, and it cannot be the lot of $1$.
:::

If the order matters, one can still let everything count as nothing that $T$ makes necessary: all products of elements of $T$. (A look of an element that comes back comes back too.) Are at least then no elements left that come back? Not even this is true. New ones can appear.

:::try again
Take the points $(p, q, r)$ of space, and call a shift by $(u, v, w)$ *good* if $u, v, w$ are whole numbers that are all even or all odd. The group consists of all moves that change the signs of none or of two of the three coordinates, and then make a good shift. Find all elements that come back. Which lots remain if one lets all products of them count as nothing?
+++ A hint
A move that changes two signs leaves the direction of one coordinate. What does it do to this coordinate, if it is done twice?
+++ Another hint
Which shifts are products of two elements that come back?
+++ Ours
These moves form a group, because a good shift remains good if signs are changed. A shift comes back only if it is $1$. Now take a move that keeps the sign of one coordinate, say the first, and changes the other two. It takes $(p, q, r)$ to $(p + u, v - q, w - r)$. Twice, it is the shift by $(2u, 0, 0)$. So it comes back exactly if $u = 0$. As $u$ is even, $v$ and $w$ are even too.

So all products of elements that come back have even shifts. And all moves with even shifts occur. For $(p, q, r) \mapsto (p, -q, -r)$ and $(p, q, r) \mapsto (p, 2 - q, -r)$ come back, and one after the other they make the shift by $2$ in the second direction. In the same way one gets the other directions. All even shifts are made of these, and the changes of signs come back themselves.

So there are two lots, the moves with even shifts and those with odd shifts. The shift by $(1, 1, 1)$ never comes back. But its lot does: done twice, it is the shift by $(2, 2, 2)$, and this counts as nothing.
:::

## Dust

And now a division that is quite correct, and in which one can see nothing at all. Let two real numbers lie in one lot if their difference is a fraction. All fractions together are one lot. The numbers $\sqrt2 + q$, with all fractions $q$, are another one. It fits: sums of fractions are fractions. So the lots form a group.

:::piece dust
:::

*Look at two of the lots through a magnifying glass.* The upper row shows points of the one, the lower row points of the other, and only those whose fraction has a small denominator.

:::try between
Show that in every interval of positive length, however short, there are points of every lot. Then show: if a *continuous* function on the line has the same value at all points of a lot, for each lot, it is constant.
+++ A hint
Choose a denominator $n$ with $\frac1n$ smaller than the length of the interval.
+++ Ours
Let the lot be that of $x$, and let the interval have the length $\ell > 0$. If $\frac1n < \ell$, then one of the numbers $x + \frac kn$ with whole $k$ falls into it, because two neighbours are only $\frac1n$ apart.

Let $f$ be continuous and constant on each lot, and let $x$ and $y$ be any two numbers. In each interval round $y$ lies a point $x'$ of the lot of $x$, and $f(x') = f(x)$. So as near to $y$ as one likes, $f$ takes the value $f(x)$. As $f$ is continuous, $f(y) = f(x)$.
:::

So this group is there. One can calculate in it, and each question about whether two numbers lie in one lot has an answer. But no measuring instrument that reacts to small changes with small changes can say anything about a lot. If one divides by the *whole* numbers instead of the fractions, one gets the circle, the dial of a clock, and there one can see everything. The whole numbers lie in the line far apart from one another. The fractions lie everywhere. *That one can multiply lots does not say that one can see them.*

:::try hours
Now the other way round: take only the fractions, and divide by the whole numbers. The lots are the places on a dial that one reaches with fractions of a turn. Show that each one, done often enough, is nothing, that every one can be halved, divided by three, and so on, and that finitely many of them always lie together on a clock with finitely many hours. Is the whole group such a clock?
+++ Ours
The lot of $\frac pq$, $q$ times, is the lot of $p$, so of $0$. Half of the lot of $\frac pq$ is, for example, the lot of $\frac p{2q}$, and in the same way for other numbers.

If one has finitely many fractions, let $n$ be a common denominator. Then all of them, their sums and differences are lots of $\frac kn$, and there are $n$ of these. This is a clock with $n$ hours.

The group itself is no clock, because it is infinite. A clock with finitely many hours has room for few, and on a clock with infinitely many, the whole numbers with addition, nothing except $0$ ever comes back.
:::

:::found
- The least one must forget, so that the order does not matter
- Where the elements that come back can count as nothing, where this destroys all, and where new ones appear
- A group of lots that no continuous function can see
:::

# Your turn
@ What shall count as nothing?

In each problem there is something that you may treat as nothing, and then the question becomes small.

## Four problems

:::try bars
**Only if a side is right.** A rectangular floor with $p$ columns and $q$ rows is to be covered with bars of $n$ squares, along or across. Prove with a walk round the floor that this is possible only if $n$ divides $p$ or $q$.
+++ A hint
Let $n$ equal steps count as nothing. What is the word of the border of a bar, and what is that of the floor?
+++ Ours
Among the words in which $a^n$ and $b^n$ are nothing the border of a bar is $a^n\,b\,a^{-n}b^{-1}$ or $a\,b^n\,a^{-1}b^{-n}$, so $1$. As in the case $n = 3$, the border of a covered floor is $1$. For the rectangle it is $a^p\,b^q\,a^{-p}b^{-q}$. If neither $p$ nor $q$ is a multiple of $n$, then after striking out there remain four blocks, $a^r\,b^s\,a^{-r}b^{-s}$, with remainders $r$ and $s$ that are not $0$. We must show that this is not nothing.

For this one needs only two moves $A$ and $B$ for which $A^n$ and $B^n$ change nothing, and for which $A^r$ and $B^s$ cannot change places. Let $A$ be a round of $n$ points and $B$ a round of $n$ points, and let the two rounds have just one point $z$ in common. $A^r$ takes $z$ to another point of the first round, which $B^s$ leaves where it is. So first $A^r$ and then $B^s$ leads $z$ into the first round. First $B^s$ and then $A^r$ leads it into the second one. These are different.
:::

:::try cubes
**Three times is nothing.** If each element done twice is nothing, all things can change places: $xy = (xy)^{-1} = y^{-1}x^{-1} = yx$. Is it the same if each element done *three* times is nothing? Take ends and areas, but calculate with remainders on division by $3$.
+++ Ours
There are $27$ triples $(x, y, A)$ of remainders on division by $3$, with the rule $(x + x', y + y', A + A' + xy')$. They form a group, as before. Twice $(x, y, A)$ is $(2x, 2y, 2A + xy)$. Three times it is $(3x, 3y, 3A + xy + 2xy) = (0, 0, 0)$. So each element done three times is nothing.

But $(1,0,0)(0,1,0) = (1,1,1)$ and $(0,1,0)(1,0,0) = (1,1,0)$. The order matters.
:::

:::try atmost
**And no more than that.** Let a group consist of all words in two of its elements $a$ and $b$ and what undoes them, and let each of its elements done three times be nothing. Show that it has at most $27$ elements.
+++ A hint
Take the three looks $u = b$, $v = aba^{-1}$ and $w = a^2ba^{-2}$ of $b$. What is $uvw$?
+++ Another hint
Write out $(ba)^3$, and then $(b^{-1}a)^3$.
+++ Ours
Since $a^3 = 1$, we have $uvw = b \cdot aba^{-1} \cdot a^2ba^{-2} = bababa = (ba)^3 = 1$. In the same way $u^{-1}v^{-1}w^{-1} = (b^{-1}a)^3 = 1$. The first equation gives $w = (uv)^{-1} = v^{-1}u^{-1}$, and the second one gives $w = u^{-1}v^{-1}$. So $u^{-1}$ and $v^{-1}$ can change places, and so can $u$ and $v$.

Let $M$ be the set of all $u^iv^j$. As $u^3 = v^3 = 1$, it has at most $9$ elements. It contains products and inverses, and also $w$. A look by $a$ takes $u$ to $v$ and $v$ to $w$. So it takes $M$ into $M$, and the look by $a^{-1} = a^2$ does so too. So in each word one can bring all letters $a^{\pm1}$ to the end. Then an element of $M$ stands before a power of $a$. For this there are at most $9 \cdot 3 = 27$ possibilities.
:::

The $27$ triples are made of $(1,0,0)$ and $(0,1,0)$, for these give also $(0,0,1)$. So the largest group of this kind has exactly $27$ elements.

:::try only
**There is just one.** Let $G$ be a finite group and $K$ a subgroup that contains all looks of its elements. Let $K$ have $k$ elements, and let there be $m$ lots, where $k$ and $m$ have no common divisor except $1$. Show that $K$ consists exactly of the elements $x$ with $x^k = 1$. So $K$ is the only subgroup with $k$ elements.
+++ A hint
In a group with $N$ elements $x^N = 1$ holds for all $x$. Use this in $K$ and in the group of the lots.
+++ Ours
In $K$ we have $x^k = 1$ [for each $x$](A:grp.cosets.order-of-element-divides).

Let $x$ be any element of $G$ with $x^k = 1$. Look at its lot $u$ in the group of the $m$ lots. There $u^k = 1$ and $u^m = 1$. Let $d$ be the smallest positive number of the form $rk + sm$ with whole $r$ and $s$. If one divides $k$ by $d$, the remainder is again of this form and smaller than $d$, so it is $0$. So $d$ divides $k$, and in the same way it divides $m$. As $k$ and $m$ have no common divisor except $1$, we have $rk + sm = 1$ for some $r$ and $s$. So $u = (u^k)^r(u^m)^s = 1$, and $x$ lies in the lot of $1$, in $K$.

Another subgroup with $k$ elements would consist of elements with $x^k = 1$. So it would lie in $K$, and it has as many elements as $K$.
:::

:::try pair
**Two that count as one.** Somebody wants to forget as little as possible in a group: there shall be one element $k \neq 1$ such that only $1$ and $k$ are in the lot of $1$. When is this possible? Find such a $k$ for the moves by which a square fits its hole. Show that there is none for the moves of $n \geq 3$ cards.
+++ A hint
Which looks can $k$ have?
+++ Ours
The product $kk$ must be in the lot of $1$, and it is not $k$. So $kk = 1$. Each look $gkg^{-1}$ is $1$ or $k$, and it is not $1$. So $gk = kg$ for all $g$: *$k$ can change places with everything.* If both hold, $\{1, k\}$ has all the properties that are needed.

For the square this is the half turn. If one turns or flips the square, and then turns by half, it is the same as in the other order.

With $n \ge 3$ cards let $k$ take the card on the place $p$ to $q \neq p$. Take a third place $r$, and let $g$ be the exchange of $q$ and $r$. First $k$ and then $g$ takes the card from $p$ to $r$. First $g$ and then $k$ takes it from $p$ to $q$. So $k$ and $g$ cannot change places.
:::

## Still open

**Five times is nothing.** Take all words in two letters, and let every word that is written five times in succession count as nothing: $aaaaa$, but also $ababababab$, and so on. Which group is left? Is it finite? If one takes three times instead of five, [the group is finite](A:grp.geometric.exponent-three), and it has $27$ elements, as we have just seen. For four and for six times it is finite too, and for very large numbers it can be infinite. For five times [nobody knows](https://en.wikipedia.org/wiki/Burnside_problem). William Burnside asked this in 1902.

**Unequal parts.** In Patrick Grundy's own game there are heaps, and a move divides one heap into two of *different* sizes. A heap of $1$ or $2$ is stuck. By our law each heap is worth a number, and the numbers begin $0, 0, 1, 0, 2, 1, 0, 2, 1$ for heaps of $1$ to $9$. More than thirty thousand millions of them [have been calculated](https://en.wikipedia.org/wiki/Grundy%27s_game). Nobody knows whether from some point on they repeat.

:::answer 3
**When can one calculate with heaps instead of things?** Give your answer for the last time. Say what decides it if things can be undone, what one is free to choose, and what one is not.
:::

:::ours
**Our answer.** One can do it if the heap of a result depends only on the heaps of what is put together. In a group this is a hard condition, because every change at one place appears at all others. So the heaps are all moved copies of a single one, the heap of $1$. It must contain the products of its elements, their inverses, and all their looks. And if a set has all this and one takes as heaps exactly its moved copies, one can calculate with them.

So one is free to choose what shall count as nothing, and one must take what follows. With a bar it is three equal steps, and a floor becomes a short word. With a walk it is the difference between $cx$ and $xc$, and an area is left. If one chooses the lost games, a group appears where there was none.

If one chooses badly, too much follows, or so much that no one can see what is left. And if things cannot be undone, the heap of nothing need not decide the rest.
:::

:::found
- Rectangles and bars, by a walk round the floor
- A group with $27$ elements in which three times is nothing and the order matters, and why there is no larger one with two letters
- What a smallest choice looks like, and two questions that nobody can answer yet
:::
