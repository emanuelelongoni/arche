title: Back in order
question: Can one calculate with moves as with numbers?
design: characters
needs: matrices and linear maps, eigenvectors, scalar product, complex numbers, permutations, what a group is
colour: #5b2ca0
form: chapters

# Four cards
@ How many ways lead back?

Four cards lie in a row. You take two of them and let them change places. Then again two, the same or others, and again, and again. After four exchanges you look at the row. Is it in order?

:::piece deck
:::

*Press two cards, and they change places. Find ways to be back in order after exactly four exchanges.* You may begin with a dull one: the same exchange four times. There are others, and each one that you find is counted.

There are $6$ pairs of cards, so there are $6^4 = 1296$ ways to make four exchanges. How many of them lead back?

:::try guess
After four exchanges only $12$ of the $24$ orders are possible. (We shall see why.) So one might guess that about $\frac{1296}{12} = 108$ ways lead back. Count them for two and for three exchanges, where one can still do it in the head. Is the guess right there?
+++ A hint
If the last exchange brings the cards into order, what did the row look like just before it?
+++ Ours
After two exchanges the row is in order if the second undoes the first. This happens in $6$ ways out of $36$. The guess would say $\frac{36}{12} = 3$.

After three exchanges it never happens. Before the last one the row would have to be one exchange away from the right order. So two exchanges would have the effect of a single one. But two different exchanges that share a card move three cards, two that share none move four, and twice the same one moves nothing. None of this is one exchange.
:::

For four exchanges one needs a better account. Look at a row of cards and draw an arrow from each place to the place to which its card has to go. The arrows run in circles. There are five **kinds** of orders.

$$\begin{array}{lr} \text{all in place} & 1 \\ \text{one exchange} & 6 \\ \text{two exchanges side by side} & 3 \\ \text{a circle of three} & 8 \\ \text{a circle of four} & 6 \end{array}$$

One more exchange leads from each kind to certain others, always in the same numbers. From a circle of three, for instance, $3$ of the six exchanges lead to a single exchange, and $3$ lead to a circle of four.

:::piece kinds
:::

*Press the button for one more exchange.* In each circle stands the number of ways that lead to an order of this kind. The small number at the beginning of a line says how many of the six exchanges take this way.

:::try four
Check the lines that leave the circle of four. Then find out how many ways lead back after four exchanges.
+++ A hint
Let the cards $1 \to 2 \to 3 \to 4 \to 1$ stand in a circle. What happens if one exchanges two that are neighbours in the circle, or two that are opposite?
+++ Another hint
Back after four exchanges means: one exchange away after three.
+++ Ours
An exchange cuts the circle of four into two. If the two cards are neighbours in it, which is so for $4$ of the $6$ pairs, a circle of three and a single card remain. If they are opposite, two circles of two remain. So four lines go to the circles of three and two go to the pairs of exchanges.

After two exchanges $6$ ways lead to order, $6$ to two exchanges side by side and $24$ to a circle of three. Each order that is one exchange away is reached from order by one exchange, from a double exchange by two of its six exchanges, and from a circle of three by three. Together these are $6 \cdot 6 + 6 \cdot 2 + 24 \cdot 3 = 120$ ways after three exchanges. Each of them leads back by exactly one exchange. So the answer is $120$, and not $108$.
:::

For the numbers of ways back after $0, 1, 2, \dots$ exchanges we now find
$$1,\ 0,\ 6,\ 0,\ 120,\ 0,\ 3936,\ 0,\ 140\,160,\ \dots$$
They have no obvious pattern. But here is a formula that somebody has left on the table.
$$\tfrac1{24}\big(6^k + 9 \cdot 2^k + 4 \cdot 0^k + 9(-2)^k + (-6)^k\big)$$

:::try formula
Test it for $k = 0, 2, 4$. (Here $0^0 = 1$.) What is strange about it? Look at the numbers in front of the powers.
+++ Ours
For $k = 0$ it is $\frac{1 + 9 + 4 + 9 + 1}{24} = 1$. For $k = 2$ it is $\frac{36 + 36 + 0 + 36 + 36}{24} = 6$. For $k = 4$ it is $\frac{1296 + 144 + 0 + 144 + 1296}{24} = 120$. For odd $k$ the terms cancel in pairs.

It is strange that it exists at all. Cards are not numbers, and it matters in which order one exchanges them. Yet they seem to follow the powers of five numbers, $6, 2, 0, -2, -6$. And in front of them stand $1, 9, 4, 9, 1$, which are the squares of $1, 3, 2, 3, 1$. The squares add up to $24$, the number of orders.
:::

Where do five numbers come from, and who has squared what?

Let us give the things names. A **move** is a rearrangement of the four places. We write $ab$ for "first $b$, then $a$", and $1$ for the move that does nothing. The $24$ moves are a *group*: two of them, one after the other, are again one of them, and each can be undone. If one writes $a$ for a move, $bab^{-1}$ is the same move with other cards: undo $b$, do $a$, do $b$. We call it a **look** of $a$. The looks of one exchange are the six exchanges, and in general the looks of a move are all moves of its kind.

To calculate with moves as with numbers would mean to give each move $a$ a number $f(a)$, not always $0$, in such a way that $f(ab) = f(a)\,f(b)$.

:::try single
In how many ways can this be done for the $24$ moves of four cards? What do these numbers know about the ways back?
+++ A hint
Numbers can change places, moves cannot. What does this say about $f(bab^{-1})$?
+++ Another hint
Every move can be made of exchanges. For the second way, count the pairs of cards that stand in the wrong order. How does this count change with an exchange?
+++ Ours
If $f$ is not always $0$, then $f(1) = 1$, for $f(a) = f(a)\,f(1)$. So $f(b)\,f(b^{-1}) = 1$, and $f(bab^{-1}) = f(a)$. Hence all six exchanges have the same number $s$. As an exchange, done twice, is nothing, $s^2 = 1$. And because every move is made of exchanges, $s$ decides everything. So there are at most two ways.

For $s = 1$ every move has the number $1$. For $s = -1$ one must see that no move is made both of an even and of an odd number of exchanges. Count the pairs of cards that stand in the wrong order. If two neighbours change places, this count changes by one. An exchange of two cards with $m$ others between them can be made of $2m + 1$ exchanges of neighbours. So every exchange changes the count from even to odd or back. After an even number of exchanges it is even, after an odd number odd.

So the second way exists: $+1$ for the *even* moves and $-1$ for the *odd* ones. It says that one is never back after an odd number of steps. That is all. It does not know the difference between $108$ and $120$.
:::

:::answer 0
A first answer, however rough. **Can one calculate with moves as with numbers?**
:::

# The diagonal
@ Which number belongs to a move?

One number for each move is too little, if products are to become products. So let us be more generous and give each move a whole table of numbers.

Write a number on each card. Then a row of cards is a list $(x_1, x_2, x_3, x_4)$, a point in a space with four dimensions, and each move sends a list to a list. It adds nothing and mixes nothing, it only puts numbers in other places. In particular it is linear, and so it has a matrix, with a $1$ in each row and each column. If one move follows another, their matrices are multiplied.

:::piece diagonal
:::

*Choose a move by pressing two cards, as often as you like. Then look at the same move in other axes.* The new axes are four lists that are perpendicular to one another:
$$\begin{aligned}(1, 1, 1, 1),&\quad (1, 1, -1, -1),\\ (1, -1, 1, -1),&\quad (1, -1, -1, 1).\end{aligned}$$

In the new axes the matrix falls into two blocks. The list with four equal numbers stays what it is under every move. And the other three axes only have to do with one another: they span the lists with the sum $0$, and a move does not change a sum. But the entries of the matrix are quite different now. What is left of the move when one changes the axes?

:::try trace
Add the numbers on the diagonal. Show that this sum is the same in all axes. And show that all looks of a move have the same sum.
+++ A hint
In other axes the matrix $A$ becomes $BAB^{-1}$. Compare the sum of the diagonal of $AB$ with that of $BA$.
+++ Ours
The sum of the diagonal of $AB$ is $\sum_i\sum_j a_{ij}b_{ji}$. For $BA$ it is $\sum_j\sum_i b_{ji}a_{ij}$, the same numbers added in another order. Now write $BAB^{-1}$ as the product of $B$ and $AB^{-1}$. It has the same sum as $AB^{-1}B = A$. This is the first claim, and since the matrix of $bab^{-1}$ is also of this form, it is the second one too.
:::

This sum is called the **trace**. For the four cards we can see at once what it is. In the old axes a $1$ stands on the diagonal for each card that stays in its place. So the trace is the number of cards that a move leaves alone.

Now in general. Let a finite group **act** on a space $V$ of finite dimension with complex numbers as coordinates: every move $g$ is a linear map of $V$, the move $1$ does nothing, and products are products. (Such an action is also called a *representation* of the group.) We write $\chi_V(g)$ for the trace of $g$ on $V$. Because it depends only on the kind of the move, a short list is enough to write it down. For the four cards it is

$$\begin{array}{ccccc} 1 & \text{exch.} & \text{double} & \text{three} & \text{four} \\ \hline 4 & 2 & 0 & 1 & 0 \end{array}$$

The columns are the kinds, in the order in which we met them, with $1, 6, 3, 8, 6$ moves. The list of an action is called its *character*. On the line of the lists with four equal numbers every move has the trace $1$. So for the space of the lists with the sum $0$, which has three dimensions, there remains
$$3,\quad 1,\quad -1,\quad 0,\quad -1 .$$

A single trace says little. But a move has powers, and with their traces one can say very much.

:::try seven
A complex matrix $M$ has seven rows. One knows that $M^3 = 1$ and that its trace is $1$. Nothing else is told. Find its eigenvalues, and how often each of them occurs.
+++ A hint
If $Mv = \zeta v$ with $v \ne 0$, what is $\zeta^3$? You may assume for now that $V$ has a basis of eigenvectors.
+++ Another hint
With $\omega = e^{2\pi i/3}$ we have $a + b\,\omega + c\,\omega^2 = 1$ and $a + b + c = 7$. What is the imaginary part of the left side?
+++ Ours
The eigenvalues are $1$, $\omega$ and $\omega^2$, occurring $a$, $b$ and $c$ times. The imaginary part of $a + b\,\omega + c\,\omega^2$ is $(b - c)\frac{\sqrt3}2$, so $b = c$. The real part is $a - b = 1$. With $a + 2b = 7$ this gives $b = 2$ and $a = 3$. So $1$ occurs three times, and $\omega$ and $\omega^2$ occur twice each. One number has given away three.
:::

:::law What a trace is made of
Let $g$ be a move with $g^n = 1$. Then $V$ has a basis of eigenvectors of $g$, and the trace of $g$ is the sum of the eigenvalues, which are $n$-th roots of $1$. So $|\chi_V(g)| \le \dim V$, and $\chi_V(g) = \dim V$ only if $g$ does nothing on $V$. The trace of $g^{-1}$ is the complex conjugate of the trace of $g$.
:::

:::try roots
Prove it. For each $n$-th root of $1$, called $\zeta$, look at $P_\zeta = \frac1n\sum_{k=0}^{n-1}\zeta^{-k}g^k$.
+++ A hint
What is $g\,P_\zeta$? And what is the sum of all $P_\zeta$?
+++ Ours
We have $g\,P_\zeta = \frac1n\sum\zeta^{-k}g^{k+1} = \zeta P_\zeta$, because the terms only move up by one place and $g^n = \zeta^n = 1$. So each vector $P_\zeta v$ is $0$ or an eigenvector with the eigenvalue $\zeta$.

If one adds up the $P_\zeta$ for all $\zeta$, the numbers in front of $g^k$ are $\frac1n\sum_\zeta\zeta^{-k}$. This is $1$ for $k = 0$, and it is $0$ for the others, since the powers of the roots are spread evenly round the circle. So $\sum_\zeta P_\zeta = 1$, and each vector $v = \sum P_\zeta v$ is a sum of eigenvectors. So one can choose a basis among them.

In this basis the matrix of $g$ is diagonal, and the trace is the sum of the eigenvalues. A sum of $\dim V$ arrows of length $1$ is at most $\dim V$ long. It is equal to $\dim V$ only if every arrow is $1$, and then $g$ does nothing. For $g^{-1}$ the eigenvalues are $\zeta^{-1} = \bar\zeta$.
:::

:::read R:dev.lin.invariant.diagonal.twice-is-nothing | When is there a basis of eigenvectors?
What happens without the equation $g^n = 1$.
:::

# What nobody moves
@ What does the average of a list say?

Here is the list of the four cards once more: $4, 2, 0, 1, 0$. Add it up over all $24$ moves, so that each kind counts as often as it has moves:
$$4 + 6 \cdot 2 + 3 \cdot 0 + 8 \cdot 1 + 6 \cdot 0 = 24 .$$
On average a move leaves exactly one card in its place. Is this an accident?

:::law The average
Let a finite group act on $V$. The average of the traces of all its moves is the dimension of the space of those vectors that no move changes.
:::

:::try average
Prove it. Take the average of the moves themselves, $P = \frac1{|G|}\sum_g g$, as a linear map of $V$. ($|G|$ is the number of moves.)
+++ A hint
What does $P$ do with a vector that nobody changes? And what does a move $h$ do with $Pv$?
+++ Another hint
Choose a basis of the space $PV$ and complete it to a basis of $V$. What stands on the diagonal of $P$?
+++ Ours
If no move changes $v$, then $Pv = v$. And $hP = P$ for every move $h$, because the products $hg$ run through all moves once, as $g$ does. So no vector $Pv$ is changed by any move. So $P$ sends $V$ into the space $V_0$ of the vectors that nobody changes, and leaves these alone.

Take a basis of $V_0$ and complete it to a basis of $V$. In the matrix of $P$ the first $\dim V_0$ diagonal entries are $1$. The others are $0$, for the images lie in $V_0$. So the trace of $P$ is $\dim V_0$. And as the trace of a sum is the sum of the traces, the trace of $P$ is the average of the traces.
:::

A list of numbers on the cards that nobody changes has the same number four times. So $V_0$ is a line, and the average must be $1$. For $52$ cards it is the same: on average a shuffled pack has one card in its old place.

This little law can count things that seem to be out of reach.

:::try pairs
Take the *square* of the number of cards in place, and average over all moves of $n \ge 2$ cards. Show that it is $2$. And what is the average of the $k$-th power, if $k \le n$?
+++ A hint
Let the group act on lists that have a number for each *pair* of places, that is, on tables with $n$ rows and $n$ columns. What is the trace?
+++ Another hint
Two pairs of places must have equal numbers if a move can bring the one to the other. When can it?
+++ Ours
A move rearranges the $n^2$ pairs $(i, j)$. It leaves a pair alone exactly if it leaves $i$ and $j$ alone. So the trace on the tables is the square of the number of cards in place.

A table that nobody changes has equal numbers at all pairs that can be brought to one another. The pairs $(i, i)$ can all be brought to one another, and so can all pairs $(i, j)$ with $i \ne j$, but not the first to the second. So one may choose two numbers, and the dimension is $2$.

For the $k$-th power take lists with a number for each $(i_1, \dots, i_k)$. Such a choice can be brought to another one exactly if the same of its places are equal. So one has to say how $k$ things are sorted into heaps of equal ones, and with $n \ge k$ all ways to do so occur. For $k = 3$ there are $5$ ways, for $k = 4$ there are $15$. The averages of the powers of the number of cards in place are $1, 2, 5, 15, 52, \dots$, whatever the size of the pack, as long as $k \le n$.
:::

## Taking things apart

The lists with the sum $0$ are a part of the space of all lists, and it is *kept*: no move leads out of it. The line of the lists with equal numbers is kept too. Together they are the whole space. So we could study the one part and the other, each for itself.

Let us call a space **simple** if it is not $0$ and the group keeps no part of it, except $0$ and the whole. If a space is not simple, there is a kept part. One would like the rest to be a kept part too. With that one could go on dividing until everything is simple.

:::law Everything falls into simple parts
Let a finite group act on $V$. Each kept part $U$ has a partner: a kept part $W$, such that every vector is in exactly one way a sum of one in $U$ and one in $W$. So $V$ is a sum of simple parts, side by side.
:::

:::try split
Prove it.
+++ A hint
If all moves kept lengths and right angles, one would take the vectors perpendicular to $U$. But they need not do this. How can one get a scalar product that they respect?
+++ Another hint
Average.
+++ Ours
Take any scalar product $\langle v, w\rangle$ on $V$, for instance the usual one, and form the average
$$[v, w] = \frac1{|G|}\sum_g\langle gv, gw\rangle .$$
This is a scalar product too, since $[v, v]$ is a sum of positive numbers for $v \ne 0$. And every move respects it: $[hv, hw]$ is the same sum in another order.

Let $W$ consist of all vectors that are perpendicular to $U$ in the new sense. Then every vector is in one way a sum of one in $U$ and one in $W$. Let $w$ be in $W$, and $h$ a move. For $u$ in $U$ we have $[u, hw] = [h^{-1}u, w] = 0$, because $h^{-1}u$ lies in $U$. So $hw$ is in $W$, and $W$ is kept.

If $U$ or $W$ is not simple, divide it again. The dimensions become smaller, so this ends.
:::

The trace respects the division. If one takes a basis of $U$ and a basis of $W$, the matrix has two blocks, and the list of $V$ is the sum of the lists of $U$ and $W$. So behind each list there is a sum of lists of simple parts. For the cards it is
$$(4, 2, 0, 1, 0) = (1, 1, 1, 1, 1) + (3, 1, -1, 0, -1) .$$
Can one find such a sum from the list alone? And how many simple parts are there to choose from?

:::answer 1
**Can one calculate with moves as with numbers?** What does one gain with a table for each move, and what remains if one keeps only the trace?
:::

# Numbers on a cube
@ What can a rule do that does not know the faces apart?

Take a die, and write any number on each of its six faces. Now replace each number by the average of the four numbers on the neighbouring faces, all at the same time. And again, and again.

:::piece cube
:::

*Press a face to change its number, and let the rule work.* The die is unfolded, and the faces that are opposite each other have the same frame.

:::try cube
What happens after one step, and what after many? Try to find patterns that the rule only multiplies by a number.
+++ A hint
Two opposite faces have the same neighbours.
+++ Another hint
Begin with $1$ on one face and $-1$ on the opposite one. Then begin with $1, 1$ on one pair of opposite faces, $-1, -1$ on another, and $0, 0$ on the third.
+++ Ours
After one step opposite faces have the same number, because they have the same four neighbours. After that the numbers approach their common average, by jumping to the other side: what was above the average by $1$ is below it by $\frac12$ after the next step.

There are three sorts of patterns.
- All six numbers are equal. The rule multiplies by $1$.
- Opposite faces have opposite numbers, $x$ and $-x$. Then in the four neighbours of a face two such pairs stand, with the sum $0$. The rule multiplies by $0$. These patterns form a space of dimension $3$.
- Opposite faces have equal numbers, and all six have the sum $0$. If the three pairs carry $x, y, z$ with $x + y + z = 0$, the rule makes $\frac{2y + 2z}4 = -\frac x2$ from $x$. It multiplies by $-\frac12$. This is a space of dimension $2$.

As $1 + 3 + 2 = 6$, every pattern is a sum of three, one of each sort. So one can say what is there after $k$ steps without making a single one.
:::

We found the three sorts by trying. But they do not come from the rule. Take another one: replace each number by three times the opposite one, minus the sum of the four neighbours. The numbers $1, 0, -\frac12$ become others, namely $-1, -3, 5$, but the three sorts of patterns remain. They belong to the cube. What the two rules have in common is that they do not know the faces apart. If one turns the die first and then applies the rule, the result is the same as in the other order.

:::law A rule that is blind to the moves
Let a finite group act on $V$, and let $T$ be a linear map of $V$ that can change places with all moves, $Tg = gT$. If $V$ is simple, then $T$ multiplies all vectors by one and the same number.

Let the group act also on $W$, and let $T$ be a linear map from $V$ to $W$ with $Tg = gT$ for all moves. If $V$ and $W$ are simple, then $T$ is $0$, or it can be undone. If it can be undone, $V$ and $W$ are **alike**: they differ only by the names of the vectors, and have the same list.
:::

:::try schur
Prove it. For the first part use that a matrix with complex entries always has an eigenvalue.
+++ A hint
Let $Tv = cv$ for some $v \ne 0$. Consider *all* vectors with $Tv = cv$.
+++ Another hint
For the second part look at what $T$ sends to $0$, and at the images.
+++ Ours
*First part.* Let $c$ be an eigenvalue of $T$, and $U$ the space of all $v$ with $Tv = cv$. If $v$ is in $U$, so is $gv$, for $Tgv = gTv = c\,gv$. So $U$ is kept and not $0$. As $V$ is simple, $U = V$.

*Second part.* The vectors that $T$ sends to $0$ form a kept part of $V$: from $Tv = 0$ it follows that $Tgv = gTv = 0$. So this part is $0$ or $V$. The images $Tv$ form a kept part of $W$, because $gTv = Tgv$. So it is $0$ or $W$. If $T$ is not $0$, it sends only $0$ to $0$ and reaches everything. So it can be undone. And then $g = T^{-1}gT$ on $V$, where the $g$ on the right acts on $W$. So the traces agree.
:::

This is called Schur's lemma, after Issai Schur, and it is the hinge of everything that follows. It is where moves become numbers. A rule in a simple space may be as complicated as it likes: if it does not know the moves apart, it is only a number.

(One needs complex numbers. In the plane with real coordinates a quarter turn can change places with all turns by quarters, and it multiplies nothing by a real number. With complex coordinates this plane is not simple: it is the sum of the lines through $(1, i)$ and $(1, -i)$.)

## Cards in the cube

A cube can be turned in $24$ ways so that it fills the same space as before. There are also $24$ orders of four cards. This is no accident.

:::try diagonals
A cube has four long diagonals, each from a corner to the opposite one. Show that different turns rearrange them in different ways. So the turns of the cube *are* the moves of four cards. Which turn is an exchange?
+++ A hint
Suppose that a turn leaves every one of the four lines in its place (perhaps with its ends exchanged). Its axis is a line. What can a turn do with a line that is not its axis?
+++ Ours
A turn that does something keeps only its axis, and, if it is a half turn, the lines that are perpendicular to the axis. No two diagonals are perpendicular: for $(1, 1, 1)$ and $(1, 1, -1)$ the scalar product is $1$, and in the same way it is never $0$. If the turn kept all four, at most one could be the axis, and the other three would be perpendicular to the axis, and so in one plane. But any three of the diagonals point in directions that do not lie in one plane. So only the turn that does nothing leaves all four alone.

If two turns $g$ and $h$ rearranged the diagonals in the same way, $h^{-1}g$ would leave all four alone, and so $g = h$. So the $24$ turns give $24$ different rearrangements, and these are all.

An exchange is a half turn about an axis through the middles of two opposite edges. It exchanges the two diagonals that end in these edges, and turns each of the two others upside down. The quarter turns are the circles of four, the half turns about the axis through two faces are the double exchanges, and the turns by a third, about a diagonal, are the circles of three.
:::

So the cards act on everything that one can see in a cube. On the numbers on its faces the trace is the number of faces that stay in place. That is
$$6,\quad 0,\quad 2,\quad 0,\quad 2,$$
for doing nothing, an exchange, a double exchange, a circle of three and a circle of four.

:::try corners
Write numbers on the eight *corners*, and replace each by the average of the three corners that are joined to it by an edge. Find the numbers by which this rule multiplies. Does everything come to rest in the end?
+++ A hint
Let the corners be the points $(x, y, z)$ with coordinates $1$ and $-1$. The pattern "write $x$ on each corner" is a good beginning. How else can one make a pattern from $x, y, z$?
+++ Ours
To go along an edge changes the sign of one coordinate. For the pattern $x$ the three neighbours have $-x, x, x$, with the average $\frac x3$. For the pattern $xy$ they have $-xy, -xy, xy$, with the average $-\frac{xy}3$. For $xyz$ all three have $-xyz$. And the pattern $1$ remains. So the numbers are
$$\begin{array}{rl} 1 & \text{for } 1 \\ \tfrac13 & \text{for } x, y, z \\ -\tfrac13 & \text{for } xy, yz, zx \\ -1 & \text{for } xyz \end{array}$$
These eight patterns are perpendicular to one another, as lists of eight numbers: the product of two different ones is again one of the seven patterns other than $1$, and in each of these there are as many $1$ as $-1$. So they are a basis.

It does not come to rest. The pattern $xyz$, with $1$ and $-1$ alternating along the edges, changes its sign in each step, for ever.
:::

# Five rows
@ How many simple spaces are there?

Let the group act on two spaces, $V$ and $W$. Are there simple parts that occur in both? We know how such a thing would show itself: there would be a linear map $T$ from $V$ to $W$, other than $0$, that is blind to the moves, $gTg^{-1} = T$.

Now look at *all* linear maps from $V$ to $W$. They form a space of their own, with $\dim V \cdot \dim W$ dimensions. And the group acts on it: a move $g$ makes $gTg^{-1}$ from $T$. The maps that we want are those that nobody changes. How many there are is told by an average.

:::try maps
Show that the trace of $T \mapsto gTg^{-1}$ is $\overline{\chi_V(g)}\,\chi_W(g)$.
+++ A hint
Choose a basis of eigenvectors of $g$ in $V$ and one in $W$. As basis for the maps take those that send one vector of the first basis to one of the second and all others to $0$.
+++ Ours
Let $gv_i = \alpha_iv_i$ and $gw_j = \beta_jw_j$, and let $T_{ij}$ send $v_i$ to $w_j$ and the other $v$ to $0$. Then $gT_{ij}g^{-1}$ sends $v_i$ to $\alpha_i^{-1}\beta_jw_j$, and the other $v$ to $0$. So $T_{ij}$ is multiplied by $\alpha_i^{-1}\beta_j = \overline{\alpha_i}\,\beta_j$. The sum over all $i$ and $j$ is $\overline{\sum\alpha_i}\cdot\sum\beta_j$.
:::

For two lists $\chi$ and $\psi$ we write
$$(\chi, \psi) = \frac1{|G|}\sum_g\overline{\chi(g)}\,\psi(g) .$$
By the law of the average $(\chi_V, \chi_W)$ is the dimension of the space of the blind maps from $V$ to $W$. And by Schur's law we know this for simple spaces. If $V$ and $W$ are not alike, only $0$ is blind. If they are alike, identify them. Then the blind maps are the multiplications by a number, and these have dimension $1$.

:::law Perpendicular
The lists of two simple spaces satisfy $(\chi, \psi) = 1$ if the spaces are alike, and $(\chi, \psi) = 0$ if they are not.

So if $V$ is divided into simple parts, exactly $(\chi_S, \chi_V)$ of them are like the simple space $S$. In particular two actions with the same list are alike.
:::

The second half follows from the first, for the list of $V$ is the sum of the lists of its parts. This is how one takes a list apart without having seen a single vector. And a space is simple exactly if its list satisfies $(\chi, \chi) = 1$: if the simple spaces occur $n_1, n_2, \dots$ times, then $(\chi, \chi) = n_1^2 + n_2^2 + \cdots$

For the lists of numbers on four cards with the sum $0$ we get
$$\tfrac1{24}\big(9 + 6 \cdot 1 + 3 \cdot 1 + 8 \cdot 0 + 6 \cdot 1\big) = 1 .$$
So this space cannot be divided any further.

:::try faces
The list of the faces of the cube is $6, 0, 2, 0, 2$. How many simple parts does it have, and are any two of them alike? What does this say about the three sorts of patterns on the die?
+++ Ours
The average of the squares is $\frac1{24}(36 + 0 + 3 \cdot 4 + 0 + 6 \cdot 4) = 3$. The only way to write $3$ as a sum of squares of whole numbers is $1 + 1 + 1$. So there are three simple parts, no two of them alike. We have found three kept parts, with $1$, $3$ and $2$ dimensions. So these are the simple parts, and none of them can be divided.

A rule that does not know the faces apart sends each simple part into itself, because a blind map to a part that is not alike is $0$. So it multiplies each of the three sorts by a number, *whatever the rule is*.
:::

The group knows one more action, and it has it without any cards or cubes. It can act on itself. Write a number on each of the $24$ orders, and let $g$ carry the number at $h$ to $gh$. No $h$ stays in its place, unless $g = 1$. So the list is $24, 0, 0, 0, 0$.

:::try itself
Let $S$ be a simple space of dimension $d$. How often does it occur when the group acts on itself? What follows for the dimensions of all simple spaces?
+++ Ours
$(\chi_S, \chi) = \frac1{24}\,\overline{\chi_S(1)} \cdot 24 = d$. So each simple space occurs, and exactly as often as it has dimensions. If one adds up the dimensions of all these parts, one gets $\sum d \cdot d$. So the squares of the dimensions of all simple spaces add up to $24$, and for another group to the number of its moves.
:::

There are the squares, $1 + 9 + 4 + 9 + 1$. They count the dimensions of a space that is divided into simple parts, where a part with $d$ dimensions occurs $d$ times. And why are there five of them?

:::law As many rows as kinds
A finite group has exactly as many simple spaces (not counting alike ones twice) as it has kinds of moves. The squares of their dimensions add up to the number of moves.
:::

:::try enough
Prove that there are as many as kinds.
+++ A hint
A list has as many places as there are kinds. How many perpendicular lists can there be at most?
+++ Another hint
If there were fewer, there would be numbers $f(g)$, not all $0$ and the same for all moves of a kind, with $\sum_gf(g)\,\chi_S(g) = 0$ for every simple $S$. Consider the map $T = \sum_gf(g)\,g$.
+++ Ours
*Not more.* The lists of the simple spaces are perpendicular to one another and not $0$, so none is a combination of the others. The lists form a space whose dimension is the number of kinds.

*Not fewer.* Otherwise there are numbers $f(g)$ as in the hint, since fewer equations than unknown numbers have a solution other than $0$. The map $T = \sum f(g)\,g$ can change places with all moves: $hTh^{-1} = \sum f(g)\,hgh^{-1}$, and here $f(g) = f(hgh^{-1})$, so this is $T$. So on a simple space $S$ it is a number $c$, and its trace is $c\dim S$. But this trace is $\sum f(g)\,\chi_S(g) = 0$. So $T$ is $0$ on each simple space, and so on every sum of simple spaces. Now let the group act on itself, and apply $T$ to the pattern that has a $1$ at the order $1$ and $0$ elsewhere. The result has the number $f(g)$ at each $g$. So all $f(g)$ are $0$, against our choice.
:::

For the cards we want five rows. The first two we have had from the beginning: a row with $1$ everywhere, and the row with $1$ for even and $-1$ for odd moves. The third is $3, 1, -1, 0, -1$. If one multiplies each matrix by the second row, one gets a new action, and its list is $3, -1, -1, 0, 1$. It is simple too, for the average of the squares has not changed. And it is not alike to the third. The squares of the dimensions so far are $1 + 1 + 9 + 9 = 20$. So the last simple space has dimension $2$.

:::piece table
:::

*Find the last row.* Two rows are perpendicular if the sum beside them is $0$.

:::try last
Find the last row by thinking. Then say where in the cube, and where among the cards, this space can be seen.
+++ A hint
In the group's action on itself the list is $24, 0, 0, 0, 0$, and each row occurs as often as its first number says.
+++ Ours
In each column other than the first, the sum of the entries, each multiplied by the first number of its row, is $0$. For the exchanges this is $1 - 1 + 3 - 3 + 2x = 0$, so $x = 0$. For the double exchanges it is $1 + 1 - 3 - 3 + 2x$, so $x = 2$. For the circles of three it is $1 + 1 + 0 + 0 + 2x$, so $x = -1$. For the circles of four it is $1 - 1 - 3 + 3 + 2x$, so $x = 0$. The row is $2, 0, 2, -1, 0$.

In the cube it is the space of the patterns in which opposite faces have equal numbers with the sum $0$. So it consists of three numbers, one for each of the three axes. Among the cards there are three things too: the three ways to divide four cards into two pairs. The double exchanges leave all three divisions alone. This is why there is again a $2$ in their column, as if they did nothing.
:::

$$\begin{array}{r|rrrrr} & 1 & \text{exch.} & \text{double} & \text{three} & \text{four} \\ \text{moves} & 1 & 6 & 3 & 8 & 6 \\ \hline \text{I} & 1 & 1 & 1 & 1 & 1 \\ \text{II} & 1 & -1 & 1 & 1 & -1 \\ \text{III} & 2 & 0 & 2 & -1 & 0 \\ \text{IV} & 3 & 1 & -1 & 0 & -1 \\ \text{V} & 3 & -1 & -1 & 0 & 1 \end{array}$$

This is the **table** of the moves of four cards. The fifth row has a face too. The turns of the cube act on the space in which the cube stands. A turn by the angle $\theta$ has the trace $1 + 2\cos\theta$, which is $3$ for doing nothing, $-1$ for half turns, $0$ for a third and $1$ for a quarter. That is row V.

:::piece split
:::

*Choose something in the cube, and take away rows from its list until nothing is left.* If you take too much, a dimension becomes negative, and you have to put something back.

:::try corners8
The corners of the cube have the list $8, 0, 0, 2, 0$. Divide it. Compare with the four sorts of patterns on the corners, $1$; $x, y, z$; $xy, yz, zx$; $xyz$.
+++ Ours
With row I the average is $\frac{8 + 16}{24} = 1$, with row II also $1$. With row III it is $\frac{16 - 16}{24} = 0$, with IV and V it is $\frac{24}{24} = 1$. So the parts are I, II, IV and V.

The pattern $1$ is row I. The patterns $x, y, z$ are the coordinates, so they are moved like space itself, row V. The pattern $xyz$ is a line on which a move acts with $1$ or $-1$. It is not row I, for a quarter turn about the $z$-axis sends $(x, y)$ to $(-y, x)$ and changes the sign of $xyz$. So it is row II. And $xy, yz, zx$ remain for row IV.
:::

# All exchanges at once
@ Where do the powers come from?

One exchange of two cards cannot change places with all other moves. But take all six together. Let $T$ be the sum of the six exchanges, as a linear map in any space on which the group acts. A move $g$ makes from it $gTg^{-1}$, the sum of the six looks. These are the six exchanges again, in another order. So $T$ is blind to the moves. And on a simple space it is therefore a number.

:::try number
Which number is $T$ on each of the five simple spaces?
+++ A hint
Calculate the trace of $T$ in two ways.
+++ Ours
On a simple space of dimension $d$ the trace of $T$ is $cd$, if $T$ is the number $c$. On the other hand it is the sum of six traces, $6\chi(t)$, where $\chi(t)$ is the entry in the column of the exchanges. So $c = \frac{6\chi(t)}d$. For the rows I to V this gives
$$6,\quad -6,\quad 0,\quad \tfrac{6 \cdot 1}3 = 2,\quad -2 .$$
These are the five numbers in the formula.
:::

Now the ways back. A way to make $k$ exchanges, one after the other, is a product of $k$ of them. If one multiplies out $T^k$, each way occurs once. So $T^k$ is the sum of all moves $g$, each taken as often as there are ways that lead to it.

:::law The ways back
Let $K$ be a kind of moves in a finite group $G$, with $N$ members. The number of ways to choose $k$ moves of the kind $K$, one after the other, whose product is $1$, is
$$\frac1{|G|}\sum_Sd_S^2\left(\frac{N\,\chi_S(K)}{d_S}\right)^k .$$
The sum has one term for each row of the table, with the dimension $d_S$ and the entry $\chi_S(K)$.
:::

:::try back
Prove it, by letting the group act on itself. Then explain the five powers in the formula for four cards.
+++ A hint
What is the trace of $T^k$ in this action, if one writes $T^k$ as a sum of moves? And what is it if one divides the space into simple parts?
+++ Ours
Let $T$ be the sum of the moves of the kind $K$. As before it is blind to the moves, and on $S$ it is the number $c_S = \frac{N\chi_S(K)}{d_S}$.

Let the group act on itself. In $T^k$ every move $g$ occurs as often as there are ways that lead to it. Only the move $1$ has a trace other than $0$, namely $|G|$. So the trace of $T^k$ is $|G|$ times the number of ways back.

On the other hand the space consists of simple parts, where $S$ occurs $d_S$ times. On each of them $T^k$ is the number $c_S^k$, with the trace $d_S\,c_S^k$. Together this is $\sum d_S^2\,c_S^k$. The two are equal.

For the exchanges of four cards the numbers $c_S$ are $6, -6, 0, 2, -2$, and the $d_S^2$ are $1, 1, 4, 9, 9$.
:::

:::piece ways
:::

*Choose what one step is, and how many steps are made.* Below stand the five powers, each with its weight.

:::try threes
Now let each step be a circle of three, in one of the $8$ possible ways. How many ways lead back after $k$ steps? How large is the share of the ways that lead back, if $k$ is large?
+++ Ours
The entries in the column of the circles of three are $1, 1, -1, 0, 0$. So the numbers are $8, 8, \frac{8 \cdot (-1)}2 = -4$ and $0, 0$. For $k \ge 1$ the number of ways is
$$\frac{2 \cdot 8^k + 4 \cdot (-4)^k}{24} .$$
For $k = 1, 2, 3$ this is $0, 8, 32$. Divided by all $8^k$ ways it is $\frac1{12} + \frac16\left(-\frac12\right)^k$. This approaches $\frac1{12}$, since from circles of three one gets only even moves, and there are $12$ of them.
:::

The same calculation tells how well one shuffles in this way. Choose the exchanges at random, each time one of the six. The share of the ways back after $k$ steps is, for even $k > 0$,
$$\frac{2 \cdot 6^k + 18 \cdot 2^k}{24 \cdot 6^k} = \frac1{12} + \frac34 \cdot \frac1{3^k} .$$
Two things are in this formula. The number $-6$ is as large as $6$, and so the difference between even and odd is never forgotten. Everything else is forgotten, and each exchange leaves a third of it.

:::try ace
Take a whole pack of $n \ge 3$ cards, with an ace on top. In each step two different cards, chosen at random, change places. How large is the chance that the ace is on top after $k$ steps? For $52$ cards, how many steps are needed until this chance is no longer more than twice what it should be?
+++ A hint
Write a number on each place, and let the rule replace it by the average of what it becomes under all possible exchanges. The space of the numbers with the sum $0$ has dimension $n - 1$. Is it simple?
+++ Another hint
By the task about pairs the average of the squares of the number of cards in place is $2$. How many cards does one exchange leave in place?
+++ Ours
For the numbers on $n$ places $(\chi, \chi) = 2 = 1 + 1$, so there are two simple parts, the equal numbers and those with the sum $0$. The second has the dimension $n - 1$, and an exchange has the trace $n - 2$ on the whole space and so $n - 3$ on this part. The average over all exchanges is blind to the moves. So on this part it is the number $\frac{n-3}{n-1}$.

At the beginning the chance is $1$ on top and $0$ elsewhere. This is $\frac1n$ everywhere, plus a pattern with the sum $0$ that has $1 - \frac1n$ on top. After $k$ steps the chance on top is
$$\frac1n + \left(1 - \frac1n\right)\left(\frac{n-3}{n-1}\right)^k .$$
For $n = 52$ we ask when $51 \cdot \left(\frac{49}{51}\right)^k \le 1$. This is so from $k = 99$ on.
:::

One could have calculated the ace without a table of simple spaces. But now it stands in a row with the ways back, with the die and with the corners. In all of them a rule is blind to the moves, and becomes a number wherever a space cannot be divided.

:::answer 2
**Can one calculate with moves as with numbers?** Say what must be added together before a number comes out, and how many numbers one needs.
:::

# Four pitches
@ What can one hear without knowing the forces?

A molecule of methane consists of one atom of carbon and four atoms of hydrogen. The hydrogens sit at the corners of a regular tetrahedron, and the carbon in the middle. The atoms are held together by forces, and if one disturbs them a little, they swing about their places. How many different pitches can the molecule have?

It seems impossible to answer this without knowing the forces. But we do know something. The four hydrogens are alike, and the tetrahedron can be moved so that any order of its corners becomes any other, by turns and by reflections. So here they are again: four cards, $24$ moves.

:::piece methane
:::

*Choose how stiff the two sorts of springs are, and press a pitch to see how the atoms swing.* In the picture carbon and hydrogen are joined by springs, and so are any two hydrogens. This is a rough model of the true forces. The number beside a pitch says how many independent motions have it.

Each of the five atoms can be pushed in three directions. So a small disturbance is a list of $15$ numbers, a vector in a space of dimension $15$. As long as it is small, the forces depend linearly on it, and a pitch belongs to a direction in this space in which the molecule swings to and fro. The rule that makes the accelerations from the displacements is a linear map $R$. And it does not know the four hydrogens apart. If one moves the molecule first and then applies the rule, the result is the same as in the other order. The rule is blind to the moves.

:::try fifteen
Find the list of this space of dimension $15$.
+++ A hint
An atom that goes to the place of another one contributes nothing to the trace. What does an atom contribute that stays in place?
+++ Another hint
An exchange of two hydrogens is a reflection in a plane, with the trace $1$. A circle of four is a quarter turn, followed by the reflection in the plane perpendicular to its axis.
+++ Ours
The displacement of each atom is a vector in space. A move carries it to the place where the atom arrives. So the matrix has blocks with three rows, and on the diagonal stands a block other than $0$ only for the atoms that stay in place. Each of these contributes the trace of the move in space.

In space the traces are: $3$ for doing nothing, $1$ for an exchange (a reflection keeps two directions and turns one round), $-1$ for a double exchange (a half turn), $0$ for a circle of three (a third of a turn), and for a circle of four $0 + 0 - 1 = -1$. This is row IV of our table.

The carbon always stays, and of the hydrogens $4, 2, 0, 1, 0$ stay. So the number of atoms in place is $5, 3, 1, 2, 1$, and the list is
$$15,\quad 3,\quad -1,\quad 0,\quad -1 .$$
:::

Not everything among the fifteen is a swinging. If one shifts the whole molecule, or turns it a little, no spring is stretched. These are three dimensions and three more. A shift is a vector in space and has the list $3, 1, -1, 0, -1$, row IV. A small turn is given by its axis and its angle. Under turns the axis is moved like an arrow in space. Under a reflection the sense of the turn is reversed as well. So the traces of the moves that contain a reflection change their sign: $3, -1, -1, 0, 1$, row V.

:::try pitches
Find the list of the true vibrations and take it apart. How many different pitches can there be at most?
+++ Ours
From $15, 3, -1, 0, -1$ we take away $3, 1, -1, 0, -1$ and $3, -1, -1, 0, 1$. There remains
$$9,\quad 3,\quad 1,\quad 0,\quad -1 .$$
With row I the average is $\frac{9 + 18 + 3 - 6}{24} = 1$. With row II it is $\frac{9 - 18 + 3 + 6}{24} = 0$. With row III it is $\frac{18 + 6}{24} = 1$, with row IV $\frac{27 + 18 - 3 + 6}{24} = 2$, with row V $\frac{27 - 18 - 3 - 6}{24} = 0$. So there are the parts I, III, IV and IV, and $1 + 2 + 3 + 3 = 9$.

A pitch belongs to an eigenvalue of the rule $R$. The rule sends the part I to itself and multiplies it by a number, and so it does with the part III. Two parts are like IV, and between these the rule can mix. (The space of motions with one pitch is kept by all moves, so it is a sum of simple parts. For each of the two copies of IV there is one eigenvalue.) So there are at most four pitches: one with a single motion, one with two, and two with three.
:::

:::law Four pitches
In the approximation of small vibrations methane has at most four pitches, whatever the forces between the atoms are, as long as they do not know the four hydrogens apart.
:::

The measured ones are given in a table of the American institute of standards. In the unit that is usual there, waves per centimetre of the light that swings with the same pitch, they are
$$\begin{array}{rcl} 2917 & & \text{one motion} \\ 1534 & & \text{two motions} \\ 3019 & & \text{three motions} \\ 1306 & & \text{three motions} \end{array}$$

:::try light
Infrared light can shake a molecule, if the molecule while swinging moves its electric charge to one side. How far, and in which direction, is told by a linear map $p$ from the space of the displacements to the vectors in space. It does not know the hydrogens apart either. Which of the four pitches can be shaken in this way?
+++ A hint
What can a blind map do between two simple spaces that are not alike?
+++ Ours
The vectors in space are row IV. A blind map from the parts I and III to it is $0$. So only the two pitches with three motions can be shaken. In the table the first two are marked as inactive for infrared light, and for the other two the infrared measurement is given.
:::

There is also heavy hydrogen, with atoms of twice the mass and almost the same forces. If one replaces two of the four hydrogens by it, the rule can tell them from the others.

:::try heavy
How many pitches can the molecule have if *one* hydrogen is heavy, and how many if *two* are?
+++ A hint
Which of the $24$ moves are left? Take from the list $9, 3, 1, 0, -1$ only what belongs to these.
+++ Another hint
The moves of three cards have three kinds and the rows $1, 1, 1$ and $1, -1, 1$ and $2, 0, -1$, for doing nothing, for the three exchanges, and for the two circles.
+++ Ours
*One heavy atom.* The six moves of the three others are left. The vibrations have the list $9, 3, 0$. With the three rows the averages are $\frac{9 + 9}6 = 3$, $\frac{9 - 9}6 = 0$ and $\frac{18}6 = 3$. So there are $3$ parts of dimension $1$ and $3$ of dimension $2$, and at most $6$ pitches.

*Two heavy atoms.* Four moves are left: nothing, the exchange of the two heavy ones, that of the two light ones, and both. The traces are $9, 3, 3, 1$. Any two of these moves can change places, so every one of them is alone in its kind. So there are four rows, and as $1 + 1 + 1 + 1$ is the only way to write $4$ with four squares, all have dimension $1$. So nothing forces two pitches to be equal. There can be nine.
:::

For methane with two heavy atoms the same tables give nine different values, between $1033$ and $3013$. In the piece one can watch how the pitches part when an atom becomes heavy.

# What is forgotten
@ What do the numbers not say?

The table of a group knows much. The first column gives the dimensions, and the sum of their squares is the number of moves. The rows with a $1$ in front are the ways to replace moves by single numbers. And whether a move does nothing in some space can be seen too, for this is so exactly if the entry is as large as the first one. In row III of the cards this holds for the double exchanges.

But let two groups have the same table. Are they the same? Here are two groups with eight moves. The first consists of the turns and reflections of a square. The second consists of the eight quaternions
$$1, -1, i, -i, j, -j, k, -k,$$
with $i^2 = j^2 = k^2 = ijk = -1$.

:::try same
Show that both groups have five kinds, with $1, 1, 2, 2, 2$ members, and that they have the same table.
+++ A hint
In both groups there is an element $z \ne 1$ that can change places with all others: the half turn, and $-1$. How many rows with dimension $1$ can there be?
+++ Another hint
In the rows with dimension $1$ the element $z$ has the number $1$. If one does not distinguish $g$ from $zg$, only four elements are left, each its own inverse.
+++ Ours
*Kinds.* In both groups $1$ and $z$ are alone. For the square the looks of the quarter turn are the two quarter turns, to the left and to the right. The two reflections in the diagonals are looks of each other, and so are the two others. For the quaternions $jij^{-1} = -i$, and so on, which gives $\{i, -i\}$, $\{j, -j\}$, $\{k, -k\}$. So these kinds are always pairs $\{g, zg\}$, three of them.

*Rows.* Five kinds give five rows, and the squares of the dimensions add up to $8$. This is possible only as $1 + 1 + 1 + 1 + 4$. In both groups $z$ is of the form $g^2$, but also $z = aba^{-1}b^{-1}$ for suitable $a, b$, because $aba^{-1} = zb$. So in a row with dimension $1$ it has the number $1$. Let the three pairs be represented by $a$, $b$ and $ab$. Such a row is determined by the numbers of $a$ and $b$, and these are $1$ or $-1$, since $a^2$ and $b^2$ are $1$ or $z$. There are four choices, and four rows are needed, so all four occur. The last row follows from the action on itself: the entry $x$ under $z$ satisfies $1 + 1 + 1 + 1 + 2x = 0$, and in the three other columns the four numbers $1$ and $-1$ already have the sum $0$. So it is $2, -2, 0, 0, 0$. Nowhere did it matter which of the two groups it was.
:::

$$\begin{array}{rrrrr} 1 & z & \{a, za\} & \{b, zb\} & \{ab, zab\} \\ \hline 1 & 1 & 1 & 1 & 1 \\ 1 & 1 & 1 & -1 & -1 \\ 1 & 1 & -1 & 1 & -1 \\ 1 & 1 & -1 & -1 & 1 \\ 2 & -2 & 0 & 0 & 0 \end{array}$$

And yet the groups are different. In the first, six elements satisfy $g^2 = 1$: doing nothing, the half turn and the four reflections. In the second only $1$ and $-1$ do so. For any kinds, the number of ways to go back in $k$ steps is the same for both groups, for our formula reads it from the table. What the table does not say is *in which column the square of a move lies*.

:::piece squares
:::

*Press a kind, and see where the squares of its members lie.* In the last row, average the entries at the places of the squares.

:::try squares
Calculate the average of $\chi(g^2)$ over all $g$ for the last row in both groups.
+++ Ours
In the group of the square six elements have the square $1$, with the entry $2$, and the two quarter turns have the square $z$, with the entry $-2$. The average is $\frac{12 - 4}8 = 1$. For the quaternions only two elements have the square $1$, and six have the square $z$. The average is $\frac{4 - 12}8 = -1$.
:::

So two groups can have the same shadow. Within *one* group two actions with the same list are alike, and this is what we have proved. But between two groups the table gives only a correspondence of kinds, and not of the moves.

There is a second limit. In our proofs the average over all moves stood at every turn. It needs a finite group, and one must be able to divide by the number of moves.

:::try shear
Let the whole numbers act on the plane, where $n$ sends $(x, y)$ to $(x + ny, y)$. What is the trace of these moves? Which lines are kept? Which of our laws fail?
+++ Ours
The matrix has $1$ and $1$ on the diagonal, so the trace is always $2$, as if nothing happened. But $n \ne 0$ does something. So the trace no longer tells whether a move does nothing, and two actions with the same list need not be alike.

The line $y = 0$ is kept, and every point of it stays. No other line through $(0, 0)$ is kept, for $(x, y)$ with $y \ne 0$ is moved to $(x + y, y)$. So the kept line has no kept partner, and the plane does not fall into simple parts. There are infinitely many moves, and no average.

If one calculates with remainders modulo a prime $p$ instead of complex numbers, already the $p$ moves $n = 0, 1, \dots, p - 1$ behave in this way. There the group is finite, but one cannot divide by $p$, because $p = 0$.
:::

## Four problems

:::try sixty
**Sixty turns.** An icosahedron can be turned in $60$ ways. They fall into five kinds: doing nothing, $15$ half turns, $20$ turns by a third, $12$ turns by a fifth (to the left or to the right) and $12$ turns by two fifths. Find the dimensions of the five simple spaces. Then find out how the numbers on its twelve corners fall into simple parts.
+++ A hint
One of the simple spaces is the space in which the icosahedron stands. Its list is $1 + 2\cos\theta$.
+++ Another hint
$2\cos72° = \frac{\sqrt5 - 1}2$ and $2\cos144° = \frac{-\sqrt5 - 1}2$. For the corners calculate the average of the squares.
+++ Ours
Five squares have the sum $60$. One of them is $1$, for the row with $1$ everywhere. Space has the list $3, -1, 0, \varphi, 1 - \varphi$ with $\varphi = \frac{1 + \sqrt5}2$. As $\varphi^2 + (1 - \varphi)^2 = 3$, the average of its squares is $\frac{9 + 15 + 12 \cdot 3}{60} = 1$. So it is simple. Three more squares have the sum $50$. The possibilities are $1 + 49 + 0$, $25 + 25 + 0$ and $9 + 16 + 25$, and none may be $0$. So the dimensions are $1, 3, 3, 4, 5$.

A turn leaves a corner in its place only if its axis goes through it. So the list of the corners is $12, 0, 0, 2, 2$. The average of the squares is $\frac{144 + 48 + 48}{60} = 4$. This is $1 + 1 + 1 + 1$ or $2^2$. Row I occurs $\frac{12 + 24 + 24}{60} = 1$ time, so it is the first: four simple parts, no two alike. One has the dimension $1$, and the others have the sum $11$. Of $3, 3, 4, 5$ only $3 + 3 + 5$ gives $11$. So $12 = 1 + 3 + 3 + 5$.
:::

:::try football
**The football.** The molecule $C_{60}$ has sixty atoms of carbon at the corners of a football. They are arranged like this: cut off the twelve corners of an icosahedron, so that each leaves a small pentagon. How many vibrations does the molecule have, and how many different pitches at most?
+++ A hint
Which atoms does a turn of the icosahedron leave in place?
+++ Another hint
For each simple space count how often it occurs. If it occurs $m$ times, it can have at most $m$ pitches.
+++ Ours
The axes go through corners, middles of edges and middles of faces of the icosahedron, and no atom sits there. So each turn except $1$ moves all atoms, and the list of the $180$ displacements is $180, 0, 0, 0, 0$. This is three times the list of the group acting on itself. So a simple space of dimension $d$ occurs $3d$ times. The shifts have the list of space, and so have the small turns, for there are no reflections among our sixty moves. So this one space occurs twice less. There are $180 - 6 = 174$ vibrations, and at most
$$3\,(1 + 3 + 3 + 4 + 5) - 2 = 46$$
pitches. The football can also be reflected, and with $120$ moves one might expect fewer. But the reflections do not press the number any lower: $46$ is what physicists find with them too.
:::

:::try onerow
**All rows from one.** Multiply row IV of the cards by itself, entry by entry. This is the list $9, 1, 1, 0, 1$. Take it apart. Then show for every finite group: if in the row of a simple space only the move $1$ has the entry $d$, every simple space occurs in one of the powers of this row.
+++ A hint
Numbers for each pair of cards had the squares as traces. In the same way the product of two lists is always the list of an action.
+++ Another hint
Let $\psi$ be the row of a simple space that never occurs. Then $\sum_g\overline{\psi(g)}\,\chi(g)^k = 0$ for all $k$. Collect the moves with the same value of $\chi$.
+++ Ours
The averages of $9, 1, 1, 0, 1$ with the rows are: I $\frac{9 + 6 + 3 + 6}{24} = 1$, II $\frac{9 - 6 + 3 - 6}{24} = 0$, III $\frac{18 + 6}{24} = 1$, IV $\frac{27 + 6 - 3 - 6}{24} = 1$, V $\frac{27 - 6 - 3 + 6}{24} = 1$. So $9 = 1 + 2 + 3 + 3$.

*In general.* Let $S$ be the space with the row $\chi$. The products of lists belong to actions: the maps from $V$ to $W$ had the list $\overline{\chi_V}\,\chi_W$, and $\overline{\chi_V}$ is the list of the maps from $V$ to a line on which nothing happens. If one takes these maps instead of $V$, one gets $\chi_V\,\chi_W$. So $\chi^k$ is the list of an action, also for $k = 0$, where it is row I.

Let $\chi$ have the different values $x_1 = d, x_2, \dots, x_m$, and let $s_i$ be the sum of all $\overline{\psi(g)}$ with $\chi(g) = x_i$. If $\psi$ never occurs, then $\sum_is_ix_i^k = 0$ for $k = 0, 1, \dots, m - 1$. So $\sum_is_i\,q(x_i) = 0$ for each polynomial $q$ of degree at most $m - 1$. Take one that is $1$ at $x_1$ and $0$ at the others. Then $s_1 = 0$. But only the move $1$ has the value $d$, so $s_1 = \overline{\psi(1)}$, and this is the dimension of a space that is not $0$.
:::

:::try dedekind
**A large determinant.** Give each move $g$ of a finite group its own unknown number $x_g$. Make a table with a row and a column for each move, and write $x_{gh^{-1}}$ in the row $g$ and the column $h$. Show that its determinant is a product of as many different polynomials as the group has kinds, where the one that belongs to the simple space $S$ has the degree $d_S$ and occurs $d_S$ times. What are these for three cards?
+++ A hint
Which linear map has this table, if the group acts on itself?
+++ Another hint
For three cards take the simple space of the numbers $u, v, w$ with $u + v + w = 0$, and the basis $(1, -1, 0)$, $(0, 1, -1)$. Or stay content with the degrees.
+++ Ours
Let the group act on itself, and let $X = \sum_gx_g\,g$. The pattern with a $1$ at $h$ goes to the pattern with $x_g$ at $gh$. So in the column $h$ and the row $g$ stands $x_{gh^{-1}}$. The table is the matrix of $X$.

Divide the space into simple parts. In a basis that fits, the matrix of $X$ has blocks, and its determinant is the product of the determinants of $X$ on the parts. On $S$ this is a polynomial $D_S$ in the $x_g$, each term of which has the degree $d_S$. And $S$ occurs $d_S$ times. The $D_S$ are different: put $x_1 = y$ and one other $x_g = 1$ and the rest $0$. Then $D_S$ is $y^{d_S} + \chi_S(g)\,y^{d_S - 1} + \cdots$, so the dimensions and the rows can be read off from them.

For three cards there are three factors. Two have degree $1$: the sum of all six unknown numbers, and the sum of the three even ones minus the sum of the three odd ones. The third has degree $2$ and occurs twice. If $a, b, c$ are the numbers of the even moves and $p, q, r$ those of the odd ones, it is
$$a^2 + b^2 + c^2 - ab - bc - ca - (p^2 + q^2 + r^2 - pq - qr - rp) .$$
:::

This determinant is where the subject began. Richard Dedekind had found the factors for groups in which all moves can change places, and around 1886 he calculated the example with three cards. In a letter of 1896 he suggested to Georg Frobenius that he think about the general case. Frobenius solved it within a few months, and on the way he found the lists that we have used.

## Still open

- Which dimensions are possible? The squares must add up to the number of moves, but not every such sum belongs to a group. Richard Brauer asked for a description of the lists of dimensions that occur, as the first in a famous list of problems. No such description is known.
- Multiply two rows of the table of $n$ cards and take the product apart. How often a third row occurs is a whole number, and it is never negative, because it counts simple parts. Is there something that one can draw and count, for which it is the number? For many rows such pictures are known. In general nobody has one, and Igor Pak has conjectured that, in an exact sense, there is none.

:::answer 3
**Can one calculate with moves as with numbers?** Look at your first answer. What would you say about the four cards to somebody who has just counted the $120$ ways by hand?
:::

:::ours
**Our answer.** Not with a single move, and not with a single number. If products are to remain products, a move needs a table, and for four cards the only single numbers are $1$ for all moves, or $1$ and $-1$ for even and odd.

But take all moves of a kind together. Their sum does not know the moves apart, and in a space that cannot be divided it is nothing but a number. There are as many such spaces as kinds of moves. So everything that is asked about whole kinds can be calculated with a few numbers at a time, one for each of these spaces: the ways back, the forgetting of a shuffle, the fate of the numbers on a die, the pitches of a molecule.

What makes this possible is the trace. It is one number for each kind, and it forgets almost everything about a single matrix. But the average over all moves counts what nobody changes, and with this the list of the traces determines the whole action, up to the choice of the axes. What it does not determine is the group. The square and the quaternions have the same table.
:::
