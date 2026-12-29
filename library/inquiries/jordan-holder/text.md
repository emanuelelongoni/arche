title: Whichever way
question: When does the way not matter?
design: jordan-holder
needs: proofs by induction, remainders and prime numbers; from the fourth chapter on groups, normal subgroups and quotients
colour: #6b3a12
form: chapters

# Split the heap
@ Can one get more by choosing well?

Ten coins lie in a heap. Split the heap into two, in any way you like, and multiply the sizes of the two parts. So many points you get. Then take one of the heaps and split it again, and again you get the product of the two parts. The game is over when every coin lies alone.

:::piece heaps
:::

*Press a heap, and say how many coins go to the left.* You may begin with two halves, or take away one coin after the other. Try to get as many points as possible.

:::try game
How many points can one get with ten coins, and how few? Play two or three games, make a guess, and prove it.
+++ A hint
Follow two fixed coins, a red one and a blue one. When do they earn something?
+++ Ours
One always gets $45$ points.

Look at two coins. In the beginning they lie in the same heap, and in the end they do not. So there is exactly one split that separates them. A split into parts of sizes $a$ and $b$ separates exactly $ab$ pairs of coins, because each coin on the left is separated from each coin on the right. So the points count the pairs that are being separated, and each pair is counted once. Ten coins have $\frac{10 \cdot 9}2 = 45$ pairs, and $n$ coins have $\frac{n(n-1)}2$.
:::

There was nothing to choose, although one could choose at every step. The points had been lying in the heap from the beginning, as pairs. The game only picked them up in a different order each time.

Is that the case with every rule? Suppose that one gets the *sum* $a + b$ of the two parts and not the product.

:::try sums
Show that now the choice matters. Four coins are enough.
+++ Ours
If one splits $4$ into $2$ and $2$, one gets $4$ points, and then twice $2$ points for the two pairs. Together these are $8$. If one splits it into $1$ and $3$, one gets $4$, then $3$, then $2$, together $9$.
:::

:::try triples
Find a rule for the points, not a multiple of the product, for which the result again does not depend on the choices.
+++ A hint
Do not count pairs, but something else that lies in the heap.
+++ Another hint
Three coins lie in one heap in the beginning. At which split are they no longer all together?
+++ Ours
Count triples of coins. For each three coins there is exactly one split after which they no longer lie in one heap. A split into $a$ and $b$ breaks the triples that have two coins on the left and one on the right, or one on the left and two on the right. These are
$$\frac{a(a-1)}2\, b + a\, \frac{b(b-1)}2 = \frac{ab(a+b-2)}2 .$$
With this rule one always gets the number of all triples, $\frac{n(n-1)(n-2)}6$.
:::

:::try all
Which rules are there at all? A rule gives $f(a, b)$ points for a split into $a$ and $b$. Show: the result never depends on the choices exactly if there is a list of numbers $T(1), T(2), T(3), \dots$ with
$$f(a, b) = T(a + b) - T(a) - T(b) .$$
+++ A hint
If the result never depends on the choices, let $T(n)$ be the result for $n$ coins.
+++ Another hint
For the other direction: what is the sum of $T$ over all heaps on the table, before a split and after it?
+++ Ours
Let the result be independent of the choices, and let $T(n)$ be the result for $n$ coins. If one begins with $a + b$ coins and splits them into $a$ and $b$, one gets $f(a, b)$, then $T(a)$ from the one heap and $T(b)$ from the other. So $T(a + b) = f(a, b) + T(a) + T(b)$.

Now let there be such a list. Let $W$ be the sum of the numbers $T(m)$ over all heaps on the table, where $m$ is the size of the heap. A split into $a$ and $b$ makes $W$ smaller by exactly $T(a+b) - T(a) - T(b) = f(a, b)$. In the beginning $W = T(n)$, and in the end $W = nT(1)$. So one gets $T(n) - nT(1)$, whatever one does.
:::

So there is a first answer. The way does not matter if each step takes away a part of something that was fixed before. *But one has to know what that something is.* Who sees the pairs at once, when only the products are written down?

:::answer 0
You have seen a game in which every choice leads to the same result, and one in which this is not so. **When does the way not matter?**
:::

# Two first steps
@ What if one cannot see what stays the same?

Here is a row of signs. Two neighbours may be pressed together. Then one sign stands in their place, and a small table says which one. After five moves only one sign is left.

:::piece merge
:::

*Press on a gap between two signs.* There are three tables. For which of them does the last sign depend on the order in which you press? The row stays the same for all of them.

With the first table one can say what stays the same: the sum of all signs, up to multiples of $3$. With the second it is the largest sign in the row. But suppose that you get a table with a hundred signs, and nobody tells you a meaning. It would take too long to try all orders. What would you test?

:::try three
Let $xy$ be the sign that the table gives for the neighbours $x$ and $y$. Suppose that for every row of *three* signs the order does not matter. Show that it does not matter for any row.
+++ A hint
Compare two players who begin in different ways. Can they come to the same row again after their first moves?
+++ Another hint
There are two cases. The two first moves touch each other, or they do not. Use induction on the length of the row.
+++ Ours
For rows with one, two or three signs there is nothing to show. Let the row have $n \ge 4$ signs, and suppose that the claim holds for all shorter rows. After the first move one has a row with $n - 1$ signs, and from then on all choices lead to the same sign. So we only have to compare two different *first* moves.

If they press on different places that do not touch, then after the first move one can still do the other one. Both players come to the same row, with $n - 2$ signs.

If they touch, there are three neighbours $x, y, z$. One player has $(xy)z$ in this place, the other one $x(yz)$. With one move more each has a single sign there, and it is the same for both, by our assumption about three signs. Again both have the same row with $n - 2$ signs.

In each case the first player can end as from this common row, and so can the second. As for each of them all choices lead to the same sign, it is the same sign for both.
:::

(One says that the table is *associative* if $(xy)z = x(yz)$ for all $x, y, z$. The numbers with addition have this property, and so do motions that are done one after the other. This is why nobody writes brackets there.)

Look at what the proof did *not* need. It says nothing about what is kept from the beginning to the end. It looks only at one position and two different steps from it, and asks: *can the two meet again?*

Let us say this for any game. There are positions, and from some positions there are steps to others. A position without any step is an *end*.

:::law Two first steps
Suppose that no play goes on for ever. Suppose also: whenever two steps lead from a position $P$ to $A$ and to $B$, there is a position $Q$ that one can reach from $A$ and also from $B$, in any number of steps, perhaps none. Then all plays that begin in the same position have the same end.
:::

:::try diamond
Prove it.
+++ A hint
Call a position *bad* if two plays from it have different ends. Suppose that there is a bad position $P$. Can all the positions to which one step leads from $P$ be good?
+++ Another hint
Let $A$ and $B$ be good, and let $Q$ be the place where they can meet. Where does a play from $Q$ end?
+++ Ours
Suppose that $P$ is bad, and that every position that is one step away from $P$ is good. There are two plays from $P$ with different ends. Let their first steps lead to $A$ and to $B$. Let $Q$ be a position that can be reached from both. Play on from $Q$ until the end $E$. This is possible, since no play goes on for ever. Then there is a play from $A$ through $Q$ to $E$. As $A$ is good, all plays from $A$ end in $E$. In the same way all plays from $B$ end in $E$. So the two plays from $P$ have the same end, and that is a contradiction.

So from a bad position a step leads to another bad one, from this again to a bad one, and so on without end. But no play goes on for ever. So there is no bad position.
:::

The law was found by Max Newman in $1942$. It is known as *Newman's lemma*, or as the *diamond lemma*, because of the picture: from the top $P$ two ways go down, and below they meet again.

What it saves is enormous. The number of plays grows without measure, and one has to look only at pairs of first steps.

:::try forever
Is it really necessary that no play goes on for ever? Find a game with four positions in which any two first steps can meet again, and which nevertheless has two different ends.
+++ A hint
Let two positions lead to each other.
+++ Ours
Let the positions be $X, P, Q, Y$, with the steps $P \to X$, $P \to Q$, $Q \to P$, $Q \to Y$. From $P$ one can go to $X$ or to $Q$. From $Q$ one comes back to $P$, and so to $X$, so the two can meet in $X$. For the two steps from $Q$ it is the same with $Y$. But $X$ and $Y$ are two different ends.
:::

# Sand
@ How many steps does it take?

On each square of a board lie some grains of sand. A square with four grains or more is too high. It may *fall*: it loses four grains, and each of its four neighbours gets one. At the edge of the board grains fall down and are gone. After that perhaps a neighbour is too high.

:::piece sand
:::

*Press a square that is too high.* When no square is too high any more, the sand is at rest. Play the same heap twice in different orders, and look at the number of falls below the board.

:::try sandpair
Two squares are too high at the same time. One player lets the first fall, the other one the second. Can they meet again, and after how many steps?
+++ Ours
Yes, after one step each. When the first square falls, the second loses nothing. It may even get a grain. So it is still too high and may fall. In the end each square has lost and won the same, in whichever order the two fall. So both players come to the same position.
:::

If no play goes on for ever, the law tells us that the sand always comes to rest in the same way. But here we know more than the law wants: the two meet after *one* step each, and each does what the other one has already done. Let us use this.

Give a name to each step. For the sand it is the square that falls.

:::law The same steps in another order
Suppose that for any two different steps from a position $P$, one with the name $s$ to $A$ and one with the name $t$ to $B$, there is a position $Q$ such that a step with the name $t$ leads from $A$ to $Q$ and a step with the name $s$ from $B$ to $Q$. If *one* play from $P$ comes to an end after $n$ steps, then *every* play from $P$ comes to an end after $n$ steps. The end is always the same, and each name occurs equally often in all plays.
:::

Nothing is said here about plays that go on for ever. It is a result of the law that there are none, as soon as one play ends.

:::try strong
Prove it, by induction on $n$.
+++ A hint
Let the given play begin with the step to $A$. What do you know about all plays from $A$?
+++ Another hint
Some other play begins with the step to $B$. You want to use the induction for $B$. For this you need one play from $B$ that ends after $n - 1$ steps. Take one through $Q$.
+++ Ours
If $n = 0$, there is no step from $P$, and nothing to show. Let $n \ge 1$. Let the given play begin with the step to $A$ with the name $s$. From $A$ it ends after $n - 1$ steps. By induction every play from $A$ does so, always in the same end $E$ and with the same list of names $L$, up to order.

Now take any other play from $P$. If its first step is the same one, we are done. Otherwise its first step has a name $t$ and leads to some $B$. Take $Q$ as in the assumption. The step from $A$ to $Q$ with the name $t$ is the beginning of a play from $A$. So however one goes on from $Q$, one ends in $E$ after $n - 2$ further steps, and the names of these steps together with $t$ make the list $L$.

So there is a play from $B$ through $Q$ that ends in $E$ after $n - 1$ steps. Its names are $s$ and the list $L$ without one $t$. By induction this is so for every play from $B$. With the first step $t$ the other play therefore has $n$ steps, the end $E$, and the names $s$ and $L$. These are the names of the given play.
:::

So each square falls equally often, whoever plays. One may try to be clever, or lazy, or random: the number of falls is already decided when the sand lies there.

:::try sandstops
Show that the sand always comes to rest.
+++ A hint
How often can a square at the edge fall?
+++ Another hint
If a square falls only finitely often, what about its neighbours?
+++ Ours
There is a finite number of grains, and none is added. Whenever a square at the edge falls, at least one grain leaves the board. So the squares at the edge fall only finitely often.

Now let a square $u$ fall only finitely often, and let $v$ be a neighbour of $u$. Each time $v$ falls, $u$ gets a grain. If $v$ fell infinitely often, $u$ would get infinitely many grains and lose only finitely many, and that is impossible, since there are only finitely many. So $v$ falls finitely often, too. From the edge one comes to every square in this way.
:::

:::try sandadd
The sand is at rest. Anna puts a grain on the square $i$ and lets the sand come to rest, and then a grain on the square $j$ and lets it come to rest again. Ben does the same, but first $j$ and then $i$. Show that both end with the same sand.
+++ A hint
Put both grains on the board at once.
+++ Ours
Put both grains on the board at once and call this position $P$. Every square that may fall in Anna's play before the second grain comes may also fall if this grain is already there, for more sand does no harm. So Anna's play is, step by step, a play from $P$. The same is true for Ben's. All plays from $P$ have the same end.
:::

The physicist Deepak Dhar built the theory of this model on just this property ([his lectures](https://arxiv.org/abs/cond-mat/9909009)). It is called the *abelian* sandpile, because it does not matter which grain comes first.

:::try closed
Three people sit in a triangle. Whoever has two coins or more gives one to each of the two others. (a) How does it go on if one of them has three coins and the others none? (b) If they have two, one and none? (c) Can one lead the second case to an end by clever choices?
+++ Ours
(a) $(3, 0, 0)$ becomes $(1, 1, 1)$, and this is an end.

(b) $(2, 1, 0) \to (0, 2, 1) \to (1, 0, 2) \to (2, 1, 0)$. It goes round for ever.

(c) No. As with the sand, two different steps can always meet after one step each. So if one play from $(2, 1, 0)$ ended, every play would. But one goes on for ever. (Here one never even has a choice.)
:::

With the same three coins there is always peace from the one position and never from the other. This, too, no choice can change.

:::answer 1
In the heap of coins something was fixed from the beginning. With the signs and the sand we looked only at two first steps. **When does the way not matter?**
:::

# Taking a group apart
@ What is left over if one takes a group to pieces?

A group cannot be split like a heap of coins. But something can be *taken off*. If $N$ is a normal subgroup of $G$, the quotient $G/N$ is again a group. It is what one still sees of $G$ if one no longer distinguishes elements that differ only by an element of $N$. So one can go from $G$ down to $N$, and $G/N$ is the piece that has been taken off. Then one takes a piece off from $N$, and so on, until only the group $1$ with one element is left.

Let us never take off two pieces at once. A *step* leads from $G$ to a normal subgroup $N \ne G$ between which and $G$ there is no further normal subgroup of $G$.

:::try simple
What does this say about the piece $G/N$?
+++ A hint
Which subgroups of $G$ belong to the subgroups of $G/N$?
+++ Ours
The normal subgroups of $G/N$ are the groups $H/N$, where $H$ is a normal subgroup of $G$ that contains $N$. So $N$ is a step exactly if $G/N$ has more than one element and has no normal subgroups but itself and $1$. Such a group is called *simple*. Nothing can be taken off from it except the whole.
:::

Take the twelve motions of a regular hexagon: six turns and six reflections. There are several steps from it.

:::piece routes
:::

*Choose a way down.* Each line is a step, and beside it stands the number of elements of the piece. Find all the ways. What do they have in common?

The six turns are one of the three groups with six elements. The other two consist of the three turns by $0°$, $120°$ and $240°$ and of three reflections. They are the motions of the two triangles whose corners are every second corner of the hexagon.

It is like a game with positions and steps, and each step has a name, namely the piece that is taken off. Groups that are the same but for the names of their elements count as the same piece. So we ask the question of the law: *if two different steps lead from $G$ to $M$ and to $N$, can the two meet again after one step each, and with exchanged pieces?*

:::try meet
Let $M \ne N$ be two steps from $G$. Where could they meet? Prove that it works.
+++ A hint
What is the largest group that lies in both?
+++ Another hint
What can you say about $MN$, the set of all products $mn$? To which piece does $M$ lead, if one maps $m$ to its coset in $G/N$?
+++ Ours
They meet in $M \cap N$. The set $MN$ is a normal subgroup of $G$, since $M$ and $N$ are normal. It contains $N$, and it is larger than $N$. Otherwise $M \subseteq N$, and as nothing lies between $M$ and $G$, it would follow that $M = N$. As nothing lies between $N$ and $G$ either, $MN = G$.

Now map $M$ to $G/N$ by $m \mapsto mN$. Each element of $G$ is a product $mn$, and $mnN = mN$. So every coset is reached. The kernel is $M \cap N$. So
$$M/(M \cap N) \cong G/N .$$
This piece is simple, so from $M$ to $M \cap N$ is a step, and its piece is the one that led from $G$ to $N$. If one exchanges the letters, one gets $N/(M \cap N) \cong G/M$. That is the other step.
:::

That is all. The rest has been done with the sand.

:::law Jordan and Hölder
Suppose that a group can be taken apart down to $1$ in $n$ steps. Then every way of going on by steps comes to $1$ after exactly $n$ steps, and the pieces are always the same, up to their order.
:::

:::try jh
Check that the law on the same steps in another order really gives this. What is an end of the game? Why is it enough that *one* way comes to $1$?
+++ Ours
The positions are the groups that one can reach, and the name of a step is its piece, where isomorphic groups have the same name. Two different steps from a group $G$ lead to two different subgroups $M$ and $N$, and by the last task they meet in $M \cap N$ with exchanged names. That is the assumption of the law.

The way that comes to $1$ is a play that ends, since from $1$ there is no step. So every play ends after the same number of steps, in the same end, that is, in $1$, and with the same names. The group need not even be finite.
:::

[The theorem](A:grp.series.jordan-holder) bears the names of Camille Jordan and Otto Hölder. Hölder proved in 1889 that not only the numbers of elements but the pieces themselves agree. Every finite group has such a way down, because one can always go to a largest normal subgroup, and the number of elements falls.

:::try clock
The hours of a clock with $n$ hours form a group with addition, $\mathbb Z/n$. Find its steps. What does the law say about the number $n$?
+++ A hint
For each divisor $d$ of $n$ there is exactly one subgroup with $d$ elements. When is it a step?
+++ Ours
A subgroup with $d$ elements consists of the multiples of $\frac nd$, and it looks like $\mathbb Z/d$. The piece has $\frac nd$ elements. It is a step exactly if no other subgroup lies between, that is, if $\frac nd$ is a prime number. So a way down is a way to write $n$ as a product of prime numbers, in an order. For $12$ there are the ways $2 \cdot 2 \cdot 3$, $2 \cdot 3 \cdot 2$ and $3 \cdot 2 \cdot 2$.

The law says that two such products for the same $n$ have the same factors up to order. *Prime factors are unique.*
:::

:::read R:dev.grp.series.jordan-holder.two-routes-down | Do two complete dismantlings give the same pieces?
The same theorem with another proof. There the two ways are laid across each other in a table, and one sees at once which piece is which.
:::

# Which piece is which?
@ Can one follow a piece on its way?

The pieces on two ways are the same, up to their order. Then one would like to know which piece of the one way *is* which piece of the other.

The meeting of two first steps gives an idea. If one goes from $G$ over $M$ to $M \cap N$, and somebody else over $N$, then the upper piece of the one is the lower piece of the other. Let us call it a *change* if on a way down one group is replaced by another, and all the others stay.

:::try connect
Show that one can get from any way down to any other one by changes, one group at a time.
+++ A hint
Use induction on the number of steps. Let the first way begin with $M$ and the second with $N$.
+++ Another hint
Bring the first way to a form in which it goes over $M$ and then over $M \cap N$.
+++ Ours
Let the ways have $n$ steps. For $n \le 1$ there is only one way. If both begin with the same group $M$, then below $M$ they are two ways with $n - 1$ steps, and we can use induction there.

Let them begin with $M \ne N$. From $M \cap N$ there is a way down to $1$, because every play from $M$ ends. By induction the first way can be changed below $M$ until it goes over $M \cap N$ and then along this way. Now change $M$ to $N$. What we get begins with $N$, and by induction it can be changed below $N$ into the second way.
:::

With each change two neighbouring pieces exchange their places. So one can follow every piece, from any way to any other one.

:::try cards
Let $n$ be a product of $k$ *different* prime numbers. Then each way down in the clock with $n$ hours is an order of these $k$ numbers. How many changes does one need to get from one order to another one?
+++ A hint
A change exchanges two neighbours. How many pairs does it bring into another order?
+++ Ours
Count the pairs of primes that stand in a different order in the two ways. A change alters the order of exactly one pair, so one needs at least so many changes. And so many are enough: as long as the orders are different, there are two neighbours in the first that stand the other way round in the second. For if all neighbours stood right, all would stand right. Exchange these two. Then the number of wrong pairs falls by one.

With $k$ primes one never needs more than $\frac{k(k-1)}2$ changes. This is the number of pairs again, as with the coins.
:::

If the pieces are different groups, there is no question which is which. But what if the same piece occurs twice?

:::piece change
:::

*Here are the four motions of a rectangle that is not a square.* Between the whole group and $1$ stand three groups with two elements, for the turn and the two reflections. The two pieces have the same size, but we have painted them. Press another middle group, and look at where the colours go. *Then come back to the first way.*

:::try round
Go from the first group to the second, to the third, and back to the first. What has happened to the two pieces?
+++ A hint
Let $a$, $b$, $c$ be the three groups. Which isomorphism belongs to the change from $a$ to $b$?
+++ Ours
At each change the upper piece becomes the lower one and the lower one the upper one. Three changes exchange them three times. So one is back on the old way, and the two pieces have changed places.

If one goes from $a$ to $b$ and straight back, they stand as before.
:::

So the question of which piece is which has no answer. It has one for each *way of changing*, and two ways of changing can give different answers. *The list of the pieces belongs to the group. That a piece in the one list is a certain piece in the other does not.*

It is like two equal coins in a purse. One can count them, but after some time nobody can say which was the first.

:::found
If two first steps can always meet again after one step each, with exchanged names, then the end, the number of steps and the list of names are fixed. For groups this is so, because $M/(M \cap N)$ and $G/N$ are the same. Which piece is which is not fixed.
:::

# A table for two
@ What if there are no last pieces?

The whole numbers with addition are a group $\mathbb Z$, too. From $\mathbb Z$ one can go to the even numbers, from there to the multiples of $4$, then to the multiples of $8$. But the multiples of $8$ look just like $\mathbb Z$. *Nobody ever comes to the end.* The law of Jordan and Hölder says nothing here.

Two people take $\mathbb Z$ apart in larger steps. The first goes to the multiples of $4$ and then to $0$, and the second to the multiples of $6$ and then to $0$. Their pieces are $\mathbb Z/4$ and $\mathbb Z$, and $\mathbb Z/6$ and $\mathbb Z$. Can one compare them at all?

Let us first try with numbers. We have $12 \cdot 35 = 420$ and $20 \cdot 21 = 420$. None of the factors is a prime number, and none occurs twice.

:::piece table
:::

*Press a number to exchange it for another one.* The two rows should have the products $12$ and $35$, the two columns the products $20$ and $21$. If this works, both products consist of the same four numbers, only collected in another way.

:::try four
Let $ab = cd$ with whole numbers $a, b, c, d \ge 1$. Show that there is always such a table: four numbers with $a = xy$, $b = zw$, $c = xz$, $d = yw$.
+++ A hint
What must $x$ be, if it should be as large as possible?
+++ Another hint
Take the greatest common divisor $x$ of $a$ and $c$. If $a = xy$ and $c = xz$, then $y$ and $z$ have no common divisor except $1$.
+++ Ours
Let $x$ be the greatest common divisor of $a$ and $c$, and $a = xy$, $c = xz$. Then $y$ and $z$ have no common divisor greater than $1$. From $ab = cd$ it follows that $yb = zd$. So $z$ divides $yb$, and as it has no common divisor with $y$, it divides $b$. Let $b = zw$. Then $yzw = zd$, so $d = yw$.
:::

This table with four places contains more than one would think.

:::try prime
A prime number $p$ divides a product $cd$. Use the table to show that it divides one of the two factors.
+++ Ours
Let $pb = cd$. There is a table with $p = xy$, $c = xz$, $d = yw$. As $p$ is prime, $x = p$ or $y = p$. In the first case $p$ divides $c$, and in the second it divides $d$.
:::

From this the uniqueness of the prime factors follows once more, and one needs no group for it. But it is not a matter of course. Take only the numbers $1, 5, 9, 13, 17, \dots$, which leave the remainder $1$ when divided by $4$. The product of two of them is again one of them. Choose them in the piece.

:::try hilbert
In this world of numbers $9 \cdot 49 = 21 \cdot 21$. Show that there is no table for it. Which numbers are "prime" here? What becomes of the uniqueness?
+++ Ours
In this world $9$ can only be written as $1 \cdot 9$ or $9 \cdot 1$, since $3$ does not belong to it. So in the first row stand $1$ and $9$, and $9$ would have to divide $21$. It does not.

The numbers $9$, $21$ and $49$ cannot be split here, since $3$ and $7$ are missing. So all three are "prime", and $441$ has two quite different products of such numbers. *What is missing here are the numbers in which the two products could meet.*
:::

Now back to the groups. They have what is missing there, for two subgroups always have an intersection. Two ways down from the same group can be laid across each other:

:::law A table for two
Let $G = H_0 \ge H_1 \ge \dots \ge H_m = 1$ and $G = K_0 \ge K_1 \ge \dots \ge K_n = 1$ be two ways down, where every group is normal in the one before, and the steps may be as large as one likes. Then there is a table of groups $Q_{ij}$ with $m$ rows and $n$ columns. The step from $H_i$ to $H_{i+1}$ can be cut into smaller steps whose pieces are the groups in its row, and the step from $K_j$ to $K_{j+1}$ into smaller steps whose pieces are the groups in its column.
:::

The groups are
$$Q_{ij} = (H_i \cap K_j) \,/\, (H_{i+1} \cap K_j)(H_i \cap K_{j+1}) .$$
In this formula the letters $H$ and $K$ can be exchanged, and rows become columns. This is the reason why the two lists agree. [The theorem](A:grp.series.schreier-refinement) is named after Otto Schreier.

:::try zed
Find the table for the two people who took $\mathbb Z$ apart.
+++ A hint
$4\mathbb Z \cap 6\mathbb Z = 12\mathbb Z$, and all sums of a multiple of $4$ and a multiple of $6$ are $2\mathbb Z$.
+++ Ours
$$\begin{aligned} Q_{00} &= \mathbb Z/(4\mathbb Z + 6\mathbb Z) = \mathbb Z/2\mathbb Z , \\ Q_{01} &= 6\mathbb Z/12\mathbb Z \cong \mathbb Z/2 , \\ Q_{10} &= 4\mathbb Z/12\mathbb Z \cong \mathbb Z/3 , \\ Q_{11} &= 12\mathbb Z/0 \cong \mathbb Z . \end{aligned}$$
The first row makes the piece $\mathbb Z/4$ of $2$ and $2$. The first column makes the piece $\mathbb Z/6$ of $2$ and $3$. So both people can go on until each has the pieces $2, 2, 3$ and $\mathbb Z$.
:::

If the pieces are already simple, nothing can be cut any more. Then in each row all places but one hold the group $1$, and in each column as well. So the table shows an order of the pieces, and it is Jordan and Hölder's theorem again. But it holds also where no way comes to an end by smallest steps.

:::read R:dev.grp.series.schreier-refinement.four-and-six | What can be compared if the pieces are not the last ones?
The proof that the table does what it should, and a number that one can read off for infinite groups.
:::

:::answer 2
Steps can meet, or a table can show that two ways consist of the same parts. **When does the way not matter?** What must the steps have in common with each other?
:::

# What the list does not say
@ Is a group known if its pieces are known?

It was important that every subgroup is *normal* in the one before. What happens if one drops this and allows all subgroups?

:::try notnormal
The twelve turns of a regular tetrahedron form a group. It has subgroups with $3$ elements and one with $4$, but none with $6$. Find two ways down with a different number of steps, if every subgroup is allowed and nothing may lie between. Where does the proof of the meeting break?
+++ Ours
A subgroup $A$ with $3$ elements, the turns about one corner, lies in no larger one except the whole group. For the number of elements of such a group would be a multiple of $3$ and a divisor of $12$, so it would be $6$. So $12, 3, 1$ is a way with two steps. The subgroup $V$ with $4$ elements consists of the half turns and $1$. The way $12, 4, 2, 1$ has three steps.

The first steps lead to $A$ and to $V$, and $A \cap V = 1$. From $A$ to $1$ is one step. From $V$ to $1$ are two. In the proof we used that $M/(M \cap N)$ and $G/N$ are the same. But $A$ is not normal, and there is no group $G/A$ at all.
:::

So the rule that a piece must be a *group* is what makes the pieces the same.

And the list itself? Two things that consist of the same parts need not be the same thing. With numbers it is so: whoever knows the prime factors knows the number. With groups it is not, and one learned the reason at school.

Take the numbers from $00$ to $99$. There are two ways to add them. One can add as usual and forget the hundreds. Or one can add the units and the tens separately and forget every *carry*:

$$\begin{aligned} \text{with carry:} \quad & 27 + 35 = 62 , \\ \text{without:} \quad & 27 + 35 = 52 . \end{aligned}$$

:::try carry
Show that both are groups with a hundred elements, and that in both one can go down to $1$ with the same pieces. Are the two groups the same but for the names?
+++ A hint
In both groups look at the numbers $00, 10, 20, \dots, 90$. What does one see if one forgets the tens?
+++ Another hint
Add the number $01$ to itself again and again.
+++ Ours
With carry it is the clock $\mathbb Z/100$. Without carry each digit is a clock of its own, so it is $\mathbb Z/10 \times \mathbb Z/10$. In both the numbers $00, 10, \dots, 90$ are a subgroup that looks like $\mathbb Z/10$. If one forgets the tens, only the units are left, and they are added like the hours of $\mathbb Z/10$. So both have twice the piece $\mathbb Z/10$, and if one goes on, the pieces $2, 5, 2, 5$.

They are not the same. With carry one must add $01$ a hundred times until $00$ comes. Without carry every number gives $00$ after ten times.
:::

*The carry is the glue.* It does not occur in the list of the pieces. But can any rule be a carry? Suppose that somebody invents a table $c(a, b)$ that says for two units digits $a$ and $b$ how much must be added to the tens.

:::try glue
Which condition must the table $c$ satisfy, so that in a sum of three numbers the brackets do not matter? Check it for the usual carry.
+++ A hint
Add $a$, $b$, $d$ with tens $0$. Write $a \oplus b$ for the units digit of $a + b$, and collect the tens in both orders.
+++ Ours
If one adds $a$ and $b$ first, the tens get $c(a, b)$, and then $c(a \oplus b, d)$. If one adds $b$ and $d$ first, they get $c(b, d)$, and then $c(a, b \oplus d)$. So one needs
$$c(a, b) + c(a \oplus b, d) = c(b, d) + c(a, b \oplus d)$$
for all digits, where the tens are again counted modulo $10$. This is also enough, because tens that were there before are only added on both sides.

For the usual carry both sides are the number of tens in $a + b + d$.
:::

So there it is again, a condition for *three* things, and then the way does not matter for any number of them. Each table $c$ with this property glues the two pieces into a group. The table that is $0$ everywhere gives the group without carry. To find all groups with given pieces means to find all such glue, and that is far more difficult than to find the pieces.

:::read R:dev.grp.pieces.large-lower-piece.two-blocks | When do the pieces determine the group?
Two small pieces leave a choice. Two very large ones can leave none.
:::

# Your turn
@ What meets again here?

Each of the four problems has a choice in it, at every step. Find out why it does not matter, or use that it does not.

## Four problems

:::try board
On a board stand the numbers $1, 2, 3, \dots, 10$. Wipe out any two of them, $a$ and $b$, and write $ab + a + b$ in their place. After nine moves one number is left. Which one? There are two ways to see it. Find both.
+++ A hint
Add $1$ to each number on the board.
+++ Another hint
Or look at three numbers $a, b, c$ and two different first moves.
+++ Ours
$ab + a + b + 1 = (a + 1)(b + 1)$. So the product of all numbers on the board, each made larger by $1$, never changes. In the beginning it is $2 \cdot 3 \cdots 11 = 39\,916\,800$. So the last number is $39\,916\,799$.

Without this idea one can calculate that from $a, b, c$ one gets $abc + ab + ac + bc + a + b + c$ in every order. If two first moves have no number in common, the other one can still be made. So two first moves can always meet, and all plays end with the same number. Then one plays in the most convenient way. But only the first idea says at once how large the number is.
:::

:::try words
A row consists of letters $a$ and $b$. Wherever $ba$ stands, one may write $aab$ in its place. (a) Show that the last row and the number of steps do not depend on the choices, if one play comes to an end. (b) How does it end for $bbba$, and after how many steps? (c) And for $k$ letters $b$ followed by one $a$?
+++ A hint
Can two places where $ba$ stands overlap?
+++ Another hint
For (c) let one $b$ after the other wander to the right, first the one that stands next to the $a$.
+++ Ours
(a) Two different places with $ba$ have no letter in common, because $b$ is not $a$. So after one of the two steps the other can still be made, and then both rows are the same. If one gives all steps the same name, this is the assumption of the law on the same steps in another order.

(c) If one $b$ wanders over a letter $a$, two letters $a$ stand there and the $b$ behind them. That is one step for each $a$ over which it wanders, and their number doubles. The last $b$ makes $1$ step, and there are $2$ letters $a$. The next one makes $2$ steps, then there are $4$, and so on. So after $1 + 2 + 4 + \dots + 2^{k-1} = 2^k - 1$ steps the row ends as $2^k$ letters $a$ followed by $k$ letters $b$. By (a) every other play has the same length.

(b) $7$ steps, and the end is $aaaaaaaabbb$.
:::

:::try space
Let $V$ be a vector space. A step leads from $V$ to a subspace $U \ne V$ with no other subspace between. Show that two steps from the same space can meet again. What does the law say, and what is it usually called?
+++ A hint
What does the space $V/U$ look like, if nothing lies between $U$ and $V$?
+++ Ours
If nothing lies between, then $V/U$ is a line: it is not $0$, and each vector other than $0$ in it spans all of it. Let $U \ne U'$ be two steps. Then $U + U' = V$, since it is larger than $U$. The map from $U'$ to $V/U$ reaches everything, and its kernel is $U \cap U'$. So $U'/(U \cap U') \cong V/U$ is a line as well, and from $U'$ to $U \cap U'$ is a step. The same holds with the letters exchanged.

So if one way down to $0$ has $n$ steps, then all have. If $v_1, \dots, v_n$ is a basis, one can leave out one vector after the other, and this is a way with $n$ steps. So any two bases have the same number of vectors. The number of steps is the *dimension*. Here all pieces are the same, and nothing is left of the list but its length.
:::

:::piece line
:::

*Choose how many coins lie on the place $0$.* A step takes two coins from a place and gives one to each neighbour.

:::try line
On an endless row of places $n$ coins lie on the place $0$, and nothing anywhere else. If two coins or more lie on a place, one may push one of them to the left neighbour and one to the right neighbour. How do the coins lie in the end, and how many steps does it take?
+++ A hint
Try $n = 1, 2, 3, 4, 5$. Then put one coin after the other on the place $0$, and let everything come to rest each time.
+++ Another hint
Let one coin lie on each of the places $-k, \dots, k$, and put one more on the place $0$. Push at $0$, then at the two places that are too high, and so on towards the middle.
+++ A third hint
For the number of steps look at the sum of the squares of the places, one for each coin.
+++ Ours
It ends like this. If $n = 2k + 1$ is odd, one coin lies on each of the places $-k, \dots, k$. If $n = 2k$ is even, one lies on each of the places $-k, \dots, k$ except $0$.

Two pushes at different places can be done in any order. So by the law it is enough to find *one* play that ends, and we choose a convenient one. We put the coins on the place $0$ one after the other. This is allowed: the coins that still wait there do not prevent any push.

If the place $0$ is empty and the others are filled, one coin more fills it. That is the step from $2k$ to $2k + 1$.

Now let the places $-k, \dots, k$ be filled, and put one more coin on $0$. Push at $0$. Then $0$ is empty, and at $1$ and $-1$ lie two coins. We claim: if $0$ is empty, two coins lie at $j$ and at $-j$, and one lies on each other place from $-k$ to $k$, then one can reach the same with $j + 1$ in place of $j$. Push at $j$ and at $-j$. Now these are empty, and at $j + 1$ there is one coin more, and at $j - 1$, too. If $j > 1$, there are two at $j - 1$. Push there, then at $j - 2$, and so on down to $1$. Each push fills the place that was emptied just before. Do the same on the other side. In the end one coin comes to $0$ from each side, and there are two. Push at $0$. This fills $1$ and $-1$, and $0$ is empty again. (If $j = 1$, the two pushes at $1$ and $-1$ bring two coins to $0$ at once, and one pushes there.) So the claim holds. When $j = k$, the new coins come to $k + 1$ and $-k - 1$, where nothing was, and lie there alone. All is at rest, and it is the picture for $2k + 2$.

A push at the place $x$ replaces $x^2 + x^2$ by $(x-1)^2 + (x+1)^2 = 2x^2 + 2$. So the sum of the squares grows by $2$ each time. It begins with $0$ and ends with $2(1^2 + 2^2 + \dots + k^2)$. So there are
$$1^2 + 2^2 + \dots + k^2$$
steps, for $2k$ coins and for $2k + 1$. Nobody can do it faster, and nobody slower.
:::

## Still open

**One rule.** Take a single rule like $ba \to aab$: wherever a certain row of letters stands, another one may be written. Does every play come to an end? For each rule one can ask this, and it is not known whether there is a method that decides it for all rules. With several rules at once it is known that there is none. [A survey of 2026](https://arxiv.org/abs/2608.19397) calls it one of the cleanest open problems of the field.

**The shape of the sand.** Put $n$ grains on one square of an endless board, and let the sand come to rest. By our law the picture depends only on $n$. For large $n$ it shows a pattern of triangles and curves, always the same one if it is made smaller in the right way. That it comes closer and closer to one picture was proved by Wesley Pegden and Charles Smart ([2011](https://arxiv.org/abs/1105.0111)). When they wrote this, hardly anything else about the picture was proved, not even that its edge is not a circle.

:::answer 3
**When does the way not matter?** What would you look at first, in a game that you have never seen?
:::

:::ours
There are two ways to know it. Either one sees something that no step changes, or that every step only uses up: the pairs of coins, the product on the board. Then one also knows the result. Or one sees nothing of the kind, and looks at two first steps. If they can always meet again, and no play goes on for ever, all plays have the same end. If they meet after one step each, with exchanged names, all plays even consist of the same steps.

For groups the meeting place is the intersection, and the names are the pieces. For numbers it is the greatest common divisor. Where the meeting place is missing, one number has two products of primes.

What stays the same is the list. It is not the thing. How the pieces are put together, and which piece is which, the list does not say.
:::
