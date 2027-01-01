title: Whichever way
question: When does the way not matter?
design: jordan-holder
needs: proofs by induction, remainders and prime numbers; from the fourth chapter on groups, normal subgroups and quotients
colour: #6b3a12
form: chapters

# Split the heap
@ Can one get more by choosing well?

Ten coins lie in a heap. Split the heap into two, in any way you like, and multiply the sizes of the two parts. The product is what you earn. Then take one of the heaps and split it again, and again you earn the product of the two parts. The game is over when every coin lies alone.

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

Again and again you could choose, and no choice made any difference. The points had been lying in the heap from the beginning, as pairs. The game only picked them up in a different order each time.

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

Now let there be such a list. Let $W$ be the sum of the numbers $T(m)$ over all heaps on the table, where $m$ is the size of the heap. If one subtracts $W$ after a split into $a$ and $b$ from $W$ before it, one gets exactly $T(a+b) - T(a) - T(b) = f(a, b)$. In the beginning $W = T(n)$, and in the end $W = nT(1)$. So one gets $T(n) - nT(1)$, whatever one does.
:::

So there is a first answer. The way does not matter if one counts at each step how much some quantity changes, and if this quantity has a fixed value at the beginning and at the end. *But one has to know what that quantity is.* Who sees the pairs at once, when only the products are written down?

:::answer 0
You have seen a game in which every choice leads to the same result, and one in which this is not so. **When does the way not matter?**
:::

# Two first steps
@ What if one cannot see what stays the same?

Here is a row of signs. Two neighbours may be pressed together. Then one sign stands in their place, and a small table says which one. After five moves only one sign is left.

:::piece merge
:::

*Press on a gap between two signs.* There are three tables. For which of them does the last sign depend on the order in which you press? The row stays the same for all of them.

With the first table one can say what stays the same: the sum of all signs, up to multiples of $3$. With the second it is the largest sign in the row. But suppose that you get a table with a hundred signs, and nobody tells you a meaning. It would take too long to try all rows and all orders. What would you test?

:::try three
Let $xy$ be the sign that the table gives for the neighbours $x$ and $y$. Suppose that for every row of *three* signs the order does not matter. Show that it does not matter for any finite row with at least one sign.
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

For the table with a hundred signs one million little calculations are enough, one for each three signs. After that you know something about every row, however long.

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

The law was found by Max Newman in $1942$, and Gérard Huet later gave it a very short proof. It is known as *Newman's lemma*, or as the *diamond lemma*. Draw it: from the top $P$ two ways go down, and below they meet again.

At first sight this is the opposite of what happened with the coins. There one saw what stays the same. Here one sees nothing of the kind. *And yet it is there.* Give each position a mark: the end that all plays from it reach. No step changes this mark. So something was fixed from the beginning, as the pairs were, and the two first steps prove it without saying what it is.

:::try sorting
Some cards with different numbers lie in a row. If two *neighbours* stand in the wrong order, the larger one on the left, you may exchange them. From $3\,2\,1$ there are two first moves. Where can they meet again, and after how many more moves? Show that all plays end with the same row, and that they all have the same number of moves.
+++ A hint
For the number of moves count pairs again. Which pairs stand in the wrong order, and what does a move do with them?
+++ Ours
The two moves lead to $2\,3\,1$ and to $3\,1\,2$. From each only one move is possible, to $2\,1\,3$ and to $1\,3\,2$, and again only one, and now both are at $1\,2\,3$. So they meet, but only after two more moves each. If the two first moves have no card in common, they meet after one move each.

A move changes the order of one pair only, and this pair stood wrong. So the number of wrong pairs falls by exactly one each time. No play goes on for ever, and every play has as many moves as there were wrong pairs. In the end no two neighbours stand wrong, so the row is sorted, and there is only one sorted row.
:::

:::try forever
Is it really necessary that no play goes on for ever? Find a game with four positions in which any two first steps can meet again, and in which one can nevertheless come from one and the same position to two different ends.
+++ A hint
Let two positions lead to each other.
+++ Ours
Let the positions be $X, P, Q, Y$, with the steps $P \to X$, $P \to Q$, $Q \to P$, $Q \to Y$. From $P$ one can go to $X$ or to $Q$. From $Q$ one comes back to $P$, and so to $X$, so the two can meet in $X$. For the two steps from $Q$ it is the same with $Y$. But from $P$ one can come to the end $X$ directly, and to the end $Y$ over $Q$. One can also go to and fro between $P$ and $Q$ for ever.
:::

And the *number* of steps? The law is silent about it. From a heap of coins let one take away one coin or two at a time. If two first moves differ, the one who took a single coin can take another one, and the two have met. The end is always the empty table. But with four coins one play has four moves and another one only two.

What must one know about the first two steps, so that all plays are also equally long?

# Sand
@ How many steps does it take?

A board is a rectangle of finitely many squares, and on each square lie some grains of sand, finitely many. A square with four grains or more is too high. It may *fall*: it loses four grains, and each of its four neighbours gets one. At the edge of the board grains fall down and are gone. After that perhaps a neighbour is too high.

:::piece sand
:::

*Press a square that is too high.* When no square is too high any more, the sand is at rest. Play the same heap twice in different orders, and look at the number of falls below the board.

:::try sandpair
Two squares are too high at the same time. One player lets the first fall, the other one the second. Can they meet again, and after how many steps?
+++ Ours
Yes, after one step each. When the first square falls, the second loses nothing. It may even get a grain, so it is still too high and may fall. In the end each square has lost and won the same, in whichever order the two fall. So both players come to the same position.
:::

If no play goes on for ever, the law tells us that the sand always comes to rest in the same way. But here we know more than the law wants: the two meet after *one* step each, and each does what the other one has already done. Let us use this.

Give a name to each step. For the sand it is the square that falls.

:::law The same steps in another order
Suppose that the following is true at *every* position $P$. For any two different steps from $P$, one with the name $s$ to $A$ and one with the name $t$ to $B$, there is a position $Q$ such that a step with the name $t$ leads from $A$ to $Q$ and a step with the name $s$ from $B$ to $Q$. Now let $R$ be some position. If *one* play from $R$ comes to an end after $n$ steps, then *every* play from $R$ comes to an end after $n$ steps. The end is always the same, and each name occurs equally often in all plays.
:::

This time we did not have to suppose that every play ends. If one play from $R$ ends, the law tells us that none goes on for ever.

:::try strong
Prove it, by induction on $n$.
+++ A hint
Let the given play begin with the step to $A$. What do you know about all plays from $A$?
+++ Another hint
Some other play begins with the step to $B$. You want to use the induction for $B$. For this you need one play from $B$ that ends after $n - 1$ steps. Take one through $Q$.
+++ Ours
If $n = 0$, there is no step from the position $P$ in which we begin, and nothing to show. Let $n \ge 1$. Let the given play begin with the step to $A$ with the name $s$. From $A$ it ends after $n - 1$ steps. By induction every play from $A$ does so, always in the same end $E$ and with the same list of names $L$, up to order.

Now take any other play from $P$. If its first step is the same one, we are done. Otherwise its first step has a name $t$ and leads to some $B$. Take $Q$ as in the assumption. As there is a step from $A$ to $Q$, the position $A$ is not an end, so $n \ge 2$. The step from $A$ to $Q$ with the name $t$ is the beginning of a play from $A$. So however one goes on from $Q$, one ends in $E$ after $n - 2$ further steps, and the names of these steps together with $t$ make the list $L$.

So there is a play from $B$ through $Q$ that ends in $E$ after $n - 1$ steps. Its names are $s$ and the list $L$ without one $t$. By induction this is so for every play from $B$. With the first step $t$ the other play therefore has $n$ steps, the end $E$, and the names $s$ and $L$. These are the names of the given play.
:::

So if two people play the same heap until it is at rest, each square falls as often in the one play as in the other. (Two different squares may fall differently often.) One may try to be clever, or lazy, or random: the number of falls is already decided when the sand lies there.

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
[The normal subgroups of $G/N$ are the groups $H/N$](A:grp.homs.correspondence), where $H$ is a normal subgroup of $G$ that contains $N$, and different $H$ give different $H/N$. So $N$ is a step exactly if $G/N$ has more than one element and has no normal subgroups but itself and $1$. Such a group is called *simple*. Nothing can be taken off from it except the whole.
:::

Take the twelve motions of a regular hexagon: six turns and six reflections. There are several steps from it.

:::piece routes
:::

*Choose a way down.* Each line is a step, and beside it stands the number of elements of the piece. Find all the ways. What do they have in common?

The six turns are one of the three groups with six elements. The other two consist of the three turns by $0°$, $120°$ and $240°$ and of three reflections. One of them belongs to a triangle whose corners are every second corner of the hexagon. The other one belongs to a triangle whose corners are the midpoints of every second side.

:::try fourways
Show that the picture is complete: there are no other ways down.
+++ A hint
Let $G$ be the whole group and $N$ a step from it. What can the image of the six turns in the simple group $G/N$ be?
+++ Another hint
If $G/N$ has two elements, then $N$ contains the square of every motion.
+++ Ours
*Each first step from the twelve motions takes off a piece with two elements.* So it leads to a subgroup with six elements. Let $N$ be this subgroup. The six turns are normal in $G$, so their image is normal in $G/N$. As $G/N$ is simple, the image is $1$ or everything. If it is $1$, then $N$ contains the six turns, and $G/N$ has two elements. If it is everything, $G/N$ is commutative, as the turns are. But $G$ is generated by two reflections. For number the corners modulo $6$, and let $r$ be the turn $k \mapsto k + 1$. Then $s: k \mapsto -k$ is a reflection in a line through two corners, and $rs: k \mapsto 1 - k$ is one in a line through the midpoints of two sides. As $(rs)s = r$, these two make all $r^k$ and $r^ks$, and these are the twelve motions. So $G/N$ is generated by two elements whose square is $1$. As these two commute, every square in $G/N$ is $1$. A commutative group in which every square is $1$ and which is simple has two elements, because each element other than $1$ makes a normal subgroup with two elements.

*There are three such steps.* $N$ contains all squares, and so the turns by $120°$ and $240°$. These two and the turn by $0°$ form a normal subgroup $D$ with three elements. In $G/D$, which has four elements, every square is again $1$. So it has exactly three subgroups with two elements, one for each element other than $1$. They belong to three groups between $D$ and $G$, and these are the three in the picture.

*Further down.* The six turns are a clock with six hours. Its subgroups other than itself and $1$ have two and three elements, and both are steps. In the motions of a triangle a normal subgroup with one reflection contains all three, since the turns carry each reflection to each other one. And the reflections make everything. So a normal subgroup other than the whole consists of turns, and the only step leads to the three turns. From a group with two or three elements the only step leads to $1$. So there are $2 + 1 + 1 = 4$ ways.
:::

It is like a game with positions and steps, and each step has a name, namely the piece that is taken off. Groups that are the same but for the names of their elements count as the same piece. So we ask the question of the law: *if two different steps lead from $G$ to $M$ and to $N$, can the two meet again after one step each, and with exchanged pieces?*

Look at the hexagon first. Let one person go to the six turns and another one to the motions of the first triangle. Both took off a piece with two elements. Is there a group in the picture to which a step leads from both? Which motions does it contain? And if the first person goes to the six turns and on to the half turn, and the second person begins with the first triangle, they do not meet after one step each. But they *could* have met, and more is not needed.

For the proof we need one tool. If a homomorphism from a group $A$ reaches every element of a group $B$, then $A$ divided by the *kernel*, the elements that go to $1$, is the same group as $B$. This is [the theorem on homomorphisms](A:grp.homs.first-isomorphism).

:::try meet
Let $M \ne N$ be two steps from $G$. Where could they meet? Prove that it works.
+++ A hint
What is the largest group that lies in both?
+++ Another hint
What can you say about $MN$, the set of all products $mn$? To which piece does $M$ lead, if one maps $m$ to its coset in $G/N$?
+++ Ours
They meet in $M \cap N$. The set $MN$ is a normal subgroup of $G$, since $M$ and $N$ are normal. It contains $N$, and it is larger than $N$. Otherwise $M \subseteq N$. But no normal subgroup of $G$ lies strictly between $M$ and $G$, so it would follow that $M = N$. No normal subgroup of $G$ lies strictly between $N$ and $G$ either, so $MN = G$.

Now map $M$ to $G/N$ by $m \mapsto mN$. Each element of $G$ is a product $mn$, and $mnN = mN$. So every coset is reached. The kernel is $M \cap N$. So
$$M/(M \cap N) \cong G/N .$$
This piece is simple, so from $M$ to $M \cap N$ is a step, and its piece is the one that led from $G$ to $N$. If one exchanges the letters, one gets $N/(M \cap N) \cong G/M$. That is the other step.
:::

That is all. The rest has been done with the sand.

:::law Jordan and Hölder
Suppose that a group can be taken apart down to $1$ in $n$ steps. Then every way of going on by steps comes to $1$ after exactly $n$ steps, and the pieces are always the same, up to their order.
:::

:::try jh
Check that the law on the same steps in another order really gives this. What is an end of the game? Must it be the group $1$? Why is it enough that *one* way comes to $1$?
+++ Ours
The positions are the groups that one can reach, and the name of a step is its piece, where isomorphic groups have the same name. Two different steps from a group $G$ lead to two different subgroups $M$ and $N$, and by the last task they meet in $M \cap N$ with exchanged names. That is the assumption of the law.

An end is a group from which no step leads. The group $1$ is one, but there are others. Take all fractions with addition. Suppose that one could take a simple piece off them. The fractions are commutative, so the piece would be commutative too, and [a commutative simple group has a prime number $p$ of elements](A:grp.homs.simple-abelian). Then $p$ times any fraction would lie in the group that is left. But every fraction is $p$ times a fraction. So nothing would be taken off. The group of the fractions is an end, although it is very large.

The way that comes to $1$ is a play that ends, since from $1$ there is no step. So every play ends after the same number of steps, in the same end, that is, in $1$, and with the same names. The group need not even be finite. For example, take the rearrangements of the numbers $1, 2, 3, \dots$ that move only finitely many of them and can be made by an even number of exchanges. They form [an infinite simple group](A:grp.series.eg-infinite-simple-group), and from it a single step leads to $1$.
:::

[The theorem](A:grp.series.jordan-holder) bears the names of Camille Jordan and Otto Hölder. Hölder proved in 1889 that not only the numbers of elements but the pieces themselves agree. Every finite group has such a way down. As long as the group has more than one element, go to a normal subgroup that is not the whole group and has as many elements as possible. Then do the same with it. The number of elements falls each time.

:::try clock
The hours of a clock with $n$ hours form a group with addition, $\mathbb Z/n$. Find its steps. What does the law say about the number $n$?
+++ A hint
[For each divisor $d$ of $n$ there is exactly one subgroup with $d$ elements](A:grp.foundations.subgroups-of-cyclic), and there are no others. When is it a step?
+++ Ours
A subgroup with $d$ elements consists of the multiples of $\frac nd$, and it looks like $\mathbb Z/d$. It lies in the subgroup with $e$ elements exactly if $d$ divides $e$. The piece has $\frac nd$ elements. It is a step from the whole group exactly if $d < n$ and no other subgroup lies between, that is, if $\frac nd$ is a prime number. From a smaller subgroup it is the same with its number of elements in place of $n$. So a way down is a way to write $n$ as a product of prime numbers, in an order. For $n = 1$ there is no step, and the product has no factors. For $12$ there are the ways $2 \cdot 2 \cdot 3$, $2 \cdot 3 \cdot 2$ and $3 \cdot 2 \cdot 2$.

The law says that two such products for the same $n$ have the same factors up to order. *Prime factors are unique.*
:::

## Pieces that are no prime numbers

In our finite examples every piece had a prime number of elements so far. If it were always so, one would not need the theorem: the number of elements of the group would already tell what the pieces are. But take the $120$ ways to rearrange five things. Some of them are *even*, that is, one can make them by an even number of exchanges of two things. For $n \ge 2$ things [the even ones form a normal subgroup with half of all elements](A:grp.permutations.alternating-group). Here it has $60$ elements, and [this group is simple](A:grp.permutations.an-simple). So there are only two steps, with pieces of $2$ and of $60$ elements. The rearrangements of a hundred things are a group whose number of elements has $158$ digits, and it also has only two pieces.

:::try sixty
Somebody says: "The numbers of elements of the pieces have the product $|G|$, and prime factors are unique. So the theorem is clear." Where is the mistake?
+++ A hint
Factorise $60$.
+++ Ours
The numbers of the pieces need not be prime. From $60$ alone one cannot tell whether a group with $60$ elements is one piece or falls into pieces with $2$, $2$, $3$ and $5$ elements. Both occur, the first for the even rearrangements of five things, the second for the clock with $60$ hours. That it cannot happen in *one* group on two different ways is just what the theorem says.
:::

## All rules once more

With the heap of coins there were many rules for which the choice does not matter, and we found all of them. Now we can do the same with groups.

Give each finite group $G$ a number $F(G)$, the same number for groups that differ only in the names of their elements. We want that one can calculate it from the parts:
$$F(G) = F(N) + F(G/N)$$
for every normal subgroup $N$ of every finite group $G$. Two such rules are easy to find. One is the number of pieces, another one the logarithm of the number of elements.

:::try rules
Find *all* of them.
+++ A hint
What must $F(1)$ be? How does one get $F(G)$ if one knows $F$ for the simple groups?
+++ Another hint
You need that the pieces of $G$ are the pieces of $N$ together with those of $G/N$. Is there a way down from $G$ that goes over $N$?
+++ Ours
*Choose a number for each finite simple group, in any way you like, and let $F(G)$ be the sum of the numbers of the pieces of $G$.* These are all.

First, $F(G)$ is well defined, by the theorem of Jordan and Hölder. To see that it has the property, go down from $G$ over $N$. If $N \ne G$, take among the normal subgroups $H \ne G$ that contain $N$ one with as many elements as possible. That is a step, and from $H$ one goes on in the same way until one arrives at $N$. If one divides all groups on this way by $N$, one gets a way down for $G/N$. The pieces are the same, because for two groups $H > K$ that follow each other on the way down to $N$ [$(H/N)/(K/N)$ is the same as $H/K$](A:grp.homs.third-isomorphism). From $N$ one goes on to $1$. So the pieces of $G$ are those of $G/N$ and those of $N$ together, and the sums add up.

Now let $F$ be any rule with the property. With $N = G$ it follows that $F(G) = F(G) + F(1)$, so $F(1) = 0$. Along a way down $F(G) = F(G/G_1) + F(G_1)$, then $F(G_1) = F(G_1/G_2) + F(G_2)$, and so on. In the end $F(G)$ is the sum of the numbers that $F$ gives to the pieces.
:::

For the coins every such rule came from one list of numbers. Here it comes from one number for each simple group. *Whatever adds up like this sees only the pieces.*

:::try more
Can a part have more pieces than the whole? (a) Show that a normal subgroup $N$ of a finite group $G$ never has more pieces than $G$. (b) Find a finite group and a subgroup that has more pieces than the whole group.
+++ A hint
(a) We have a rule that adds up. (b) Look for a large group with very few pieces.
+++ Ours
(a) The number of pieces is a rule $F$ with $F(G) = F(N) + F(G/N)$, and $F(G/N)$ is not negative.

(b) The even rearrangements of five things are a single piece with $60$ elements. The rearrangements among them that leave the fifth thing alone are the even ones of four things. They form a subgroup with $\frac{24}2 = 12$ elements. Three pairs of exchanges, such as $1$ with $2$ and at the same time $3$ with $4$, form together with the rearrangement that changes nothing a subgroup $V$. It is normal, because under other names a double exchange is again a double exchange. So the pieces have $3$, $2$ and $2$ elements. *One piece contains three.* The word "piece" is right for what is taken off, but it does not mean something small.
:::

:::read R:dev.grp.series.length-additive.pieces-of-the-cube | How does one find the pieces, and what do they count?
There the pieces of Rubik's cube are found, twenty-one of them, without going down step by step.
:::

But two lists that agree raise a new question. If there are two pieces on my way and two on yours, which of mine is which of yours?

# Which piece is which?
@ Can one follow a piece on its way?

The pieces on two ways are the same, up to their order. Then one would like to know which piece of the one way *is* which piece of the other.

The meeting of two first steps gives an idea. If one goes from $G$ over $M$ to $M \cap N$, and somebody else over $N$, then the upper piece of the one is the lower piece of the other. Let us call it a *change* if on a way down one group is replaced by another, and all the others stay.

:::try connect
Take two ways from a group down to $1$. Show that one can get from the one to the other by changes, one group at a time.
+++ A hint
Use induction on the number of steps. Let the first way begin with $M$ and the second with $N$.
+++ Another hint
Bring the first way to a form in which it goes over $M$ and then over $M \cap N$.
+++ Ours
Let the ways have $n$ steps. For $n \le 1$ there is only one way. If both begin with the same group $M$, then below $M$ they are two ways with $n - 1$ steps, and we can use induction there.

Let them begin with $M \ne N$. From $M \cap N$ there is a way down to $1$, because every play from $M$ ends. By induction the first way can be changed below $M$ until it goes over $M \cap N$ and then along this way. Now change $M$ to $N$. What we get begins with $N$, and by induction it can be changed below $N$ into the second way.
:::

With each change two neighbouring pieces exchange their places. For let $M$ be replaced by $N$ between $G$ and $L$. Then $L$ lies in $M \cap N$, and $M \cap N$ is not all of $M$. As from $M$ to $L$ is a step, $L = M \cap N$, and this is the meeting of two first steps. So one can follow every piece, from any way to any other one.

:::try cards
Let $n$ be a product of $k$ *different* prime numbers. Then each way down in the clock with $n$ hours is an order of these $k$ numbers. How many changes does one need to get from one order to another one?
+++ A hint
A change exchanges two neighbours. How many pairs does it bring into another order?
+++ Ours
Count the pairs of primes that stand in a different order in the two ways. A change alters the order of exactly one pair, so one needs at least so many changes. And so many are enough: as long as the orders are different, there are two neighbours in the first that stand the other way round in the second. These are cards in the wrong order, and we have seen that without wrong neighbours the row is sorted. Exchange the two. Then the number of wrong pairs falls by one.

With $k$ primes one never needs more than $\frac{k(k-1)}2$ changes. This is the number of pairs again, as with the coins.
:::

If the pieces are different groups, there is no question which is which. But what if the same piece occurs twice?

:::piece change
:::

*Here are the four motions of a rectangle that is not a square.* Between the whole group and $1$ stand three groups with two elements, for the turn and the two reflections. The two pieces have the same size, but we have painted them. Press another middle group, and look at where the colours go. *Then come back to the first way.*

:::try round
Which walks from the first group back to itself exchange the two pieces, and which do not? Give the reason.
+++ A hint
Let $a$, $b$, $c$ be the three groups. Which isomorphism belongs to the change from $a$ to $b$?
+++ Ours
At the change from $a$ to $b$ the whole group $V$ stands above and $1$ below, and $V/a \cong b$ and $V/b \cong a$. So the upper piece becomes the lower one and the lower one the upper one, and this is so at every change. After an even number of changes the pieces stand as before, for example if one goes from $a$ to $b$ and straight back. After an odd number they have changed places, for example if one goes from $a$ to $b$, to $c$ and back to $a$.
:::

For two different ways $a$ and $b$ there is a clear rule: a change exchanges the pieces. But these rules do not fit together. From $a$ to $b$ directly the red piece goes down. Over $c$ it goes down and up again. *The group fixes which pieces occur and how often, up to isomorphism. Their order can vary. Names for the pieces that are valid on all ways at once do not exist*, as long as one names them by following the changes.

It is like two equal coins in a purse. One can count them, but after some time nobody can say which was the first.

:::found
Suppose that two first steps can always meet again after one step each, with exchanged names, and that one play comes to an end. Then for all plays from the same position the end, the number of steps and how often each name occurs are fixed. The order of the names can vary. For groups the meeting place is $M \cap N$, because $M/(M \cap N)$ and $G/N$ are the same.
:::

And if a way never comes to $1$, is there nothing left to compare?

# A table for two
@ What if there are no last pieces?

The whole numbers with addition are a group $\mathbb Z$, too. From $\mathbb Z$ one can go to the even numbers, from there to the multiples of $4$, then to the multiples of $8$. But the multiples of $8$ look just like $\mathbb Z$. Each of these is a step, since the piece has two elements, and *so one can go on for ever.* If any other play came to an end, then by our law this one would have to end too. So no play that begins with $\mathbb Z$ ever comes to $0$, and there are no two complete lists of pieces that one could compare.

Two people take $\mathbb Z$ apart in larger steps. The first goes to the multiples of $6$ and then to $0$, and the second to the multiples of $10$ and then to $0$. Their pieces are $\mathbb Z/6$ and $\mathbb Z$, and $\mathbb Z/10$ and $\mathbb Z$. Can one compare them at all?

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
Let $x$ be the greatest common divisor of $a$ and $c$, and $a = xy$, $c = xz$. Then $y$ and $z$ have no common divisor greater than $1$. From $ab = cd$ it follows that $yb = zd$.

The sums of a multiple of $y$ and a multiple of $z$ form a subgroup of $\mathbb Z$, so [they are the multiples of one number](A:grp.foundations.subgroups-of-cyclic-are-cyclic). It divides $y$ and $z$, so it is $1$. So there are whole numbers $u$ and $v$ with $1 = uy + vz$. Then $b = uyb + vzb = z(ud + vb)$. So $b = zw$ with $w = ud + vb$. Now $yzw = zd$ gives $d = yw$.
:::

This table with four places contains more than one would think.

:::try prime
A prime number $p$ divides a product $cd$. Use the table to show that it divides one of the two factors.
+++ Ours
Let $pb = cd$. There is a table with $p = xy$, $c = xz$, $d = yw$. As $p$ is prime, $x = p$ or $y = p$. In the first case $p$ divides $c$, and in the second it divides $d$.
:::

From this the uniqueness of the prime factors follows once more, and one needs no group for it. But it could be otherwise. Take only the numbers $1, 5, 9, 13, 17, \dots$, which leave the remainder $1$ when divided by $4$. The product of two of them is again one of them. Choose them in the piece.

:::try hilbert
In this world of numbers $9 \cdot 49 = 21 \cdot 21$. Show that there is no table for it. Call a number "prime" here if it is not $1$ and not a product of two numbers of this world that are greater than $1$. Which of $9$, $21$, $49$ are "prime"? What becomes of the uniqueness?
+++ Ours
In this world $9$ can only be written as $1 \cdot 9$ or $9 \cdot 1$, since $3$ does not belong to it. So in the first row stand $1$ and $9$, and $9$ would have to divide $21$. It does not.

The numbers $9$, $21$ and $49$ cannot be split here, since $3$ and $7$ are missing. So all three are "prime", and $441$ has two quite different products of such numbers. The word means less than before: $9$ divides $21 \cdot 21$ and does not divide $21$. *What is missing here is the number that the table needs in its first place.* It would be the greatest common divisor of $9$ and $21$, and $3$ does not belong to this world.
:::

Now back to the groups. They have what is missing there, for two subgroups always have an intersection. Two ways down from the same group can be laid across each other:

:::law A table for two
Let $G = H_0 \ge H_1 \ge \dots \ge H_m = 1$ and $G = K_0 \ge K_1 \ge \dots \ge K_n = 1$ be two ways down with $m, n \ge 1$, where every group is normal in the one before, and the steps may be as large as one likes. Then there is a table of groups $Q_{ij}$ with $m$ rows and $n$ columns. The step from $H_i$ to $H_{i+1}$ can be cut into smaller steps whose pieces are the groups in its row, and the step from $K_j$ to $K_{j+1}$ into smaller steps whose pieces are the groups in its column. (Here a group may be repeated on a way. Then the piece is $1$. And a step may also remain as it is.)
:::

What should stand in the table? Let us go one step of the first way, from $H_i$ to $H_{i+1}$, and look at the piece $S = H_i/H_{i+1}$ that is taken off. Meanwhile let the *whole* second way pass by. In the beginning it is all of $G$, and one sees all of $S$. In the end it is $1$, and one sees nothing. What disappears in between, step by step?

:::try passing
Let $B_j$ be the image of $H_i \cap K_j$ in $S$. Show that $B_{j+1}$ is normal in $B_j$. Which elements of $H_i \cap K_j$ go to $1$ in the quotient $B_j/B_{j+1}$?
+++ A hint
An element $x$ goes to $1$ if in $S$ it looks like an element $d$ of $H_i \cap K_{j+1}$. What do you know about $d^{-1}x$?
+++ Ours
$K_{j+1}$ is normal in $K_j$. So $H_i \cap K_{j+1}$ is normal in $H_i \cap K_j$. So its image $B_{j+1}$ is normal in $B_j$, the image of $H_i \cap K_j$: each element of $B_j$ comes from an element of $H_i \cap K_j$, and this carries $H_i \cap K_{j+1}$ to itself. In the same way $H_{i+1} \cap K_j$ is normal in $H_i \cap K_j$. We shall need this for the product below.

Let $x \in H_i \cap K_j$ go to $1$ in $B_j/B_{j+1}$. Then there is a $d \in H_i \cap K_{j+1}$ with the same image in $S$, so $g = d^{-1}x$ lies in $H_{i+1}$. As $d$ and $x$ lie in $K_j$, so does $g$. So $x = dg$ is a product of an element of $H_i \cap K_{j+1}$ and one of $H_{i+1} \cap K_j$. Conversely every such product goes to $1$. By the theorem on homomorphisms
$$B_j/B_{j+1} \cong (H_i \cap K_j) \,/\, (H_i \cap K_{j+1})(H_{i+1} \cap K_j) .$$
:::

We call the group on the right $Q_{ij}$. This is what disappears from the piece $S$ when the second way goes from $K_j$ to $K_{j+1}$.

:::try both
Finish the proof of the law. Why do the columns belong to the second way, although we have only spoken of the first?
+++ A hint
Exchange the letters $H$ and $K$, and the numbers $i$ and $j$, in the formula for $Q_{ij}$.
+++ Ours
The images $S = B_0 \ge B_1 \ge \dots \ge B_n = 1$ are a way down through $S$, with the pieces $Q_{i0}, Q_{i1}, \dots, Q_{i,n-1}$. The elements of $H_i$ whose image lies in $B_j$ form a group $P_j$. It is $H_i$ for $j = 0$ and $H_{i+1}$ for $j = n$. Map $P_j$ to $B_j/B_{j+1}$. Every element is reached, and the kernel is $P_{j+1}$. So $P_{j+1}$ is normal in $P_j$, and $P_j/P_{j+1} \cong B_j/B_{j+1} \cong Q_{ij}$. So the groups $P_j$ cut the step from $H_i$ to $H_{i+1}$ into smaller ones with the pieces $Q_{i0}, \dots, Q_{i,n-1}$. That is the row.

If one exchanges the letters $H$ and $K$ and the two numbers, $Q_{ij}$ stays the same, because the product of the two normal subgroups does not depend on their order. So the same calculation with exchanged roles says that the groups in the column $j$ are the pieces into which the step from $K_j$ to $K_{j+1}$ is cut.
:::

It is the formula that does the work: *it does not prefer one of the two ways.* If one puts all rows together, one gets the first way with more groups inserted, and from all columns the second. Both have the same pieces, up to order. [This theorem](A:grp.series.schreier-refinement) is named after Otto Schreier.

:::piece grid
:::

*Choose two ways down from the twelve motions of the hexagon.* In the table stands the number of elements of each $Q_{ij}$. What do you see in each row and in each column? What happens if both ways are the same?

:::try zed
Find the table for the two people who took $\mathbb Z$ apart.
+++ A hint
$6\mathbb Z \cap 10\mathbb Z = 30\mathbb Z$, and the sums of a multiple of $6$ and a multiple of $10$ are the even numbers.
+++ Ours
$$\begin{aligned} Q_{00} &= \mathbb Z/(6\mathbb Z + 10\mathbb Z) = \mathbb Z/2\mathbb Z , \\ Q_{01} &= 10\mathbb Z/30\mathbb Z \cong \mathbb Z/3 , \\ Q_{10} &= 6\mathbb Z/30\mathbb Z \cong \mathbb Z/5 , \\ Q_{11} &= 30\mathbb Z/0 \cong \mathbb Z . \end{aligned}$$
The first row cuts the piece $\mathbb Z/6$ into $2$ and $3$, and the first column cuts the piece $\mathbb Z/10$ into $2$ and $5$. So both people can go on until each has the pieces with $2$, $3$ and $5$ elements and the infinite piece $\mathbb Z$.
:::

Now let both ways have only simple pieces. Then no group is repeated on them, since the piece $1$ is not simple. If the group is $1$, such a way has no step, and there is nothing to compare. So let it have more than one element. A step with a simple piece can only be cut by repeating a group. So in each row all places but one hold the group $1$, and in each column as well. So two ways that come to $1$ in such steps have the same pieces. And the table says which piece belongs to which.

This is the theorem of Jordan and Hölder again, with a second proof, except for one point: we have only compared ways that come to $1$. But the table gives the rest, too. Let the first way come to $1$ in $n$ steps with simple pieces. Take the beginning of any other way, $r$ steps with simple pieces, and go from there to $1$ in one large step, if it is not there yet. In the table exactly $n$ places are not $1$, one in each row. Each of the $r$ steps has one of them in its column. So $r \le n$, and no way goes on for ever. And if the other way has not yet come to $1$, look at the last column. It cuts the rest into smaller steps. Leave out those in which nothing is taken off. At least one is left, and each piece that is left is the only one in its row that is not $1$, so it is simple. So one can go on.

:::try threetables
Take the ways over the six turns, over triangle $1$ and over triangle $2$, each with the three turns. Look at the tables for the first and the second, for the second and the third, and for the third and the first. Which piece belongs to which?
+++ Ours
In each of the three tables the *first* piece with two elements belongs to the *second* one. If one follows them round, the two have changed places after three tables. But the table of a way with itself says that each piece belongs to itself. So here, too, the rules do not fit together, although each table alone is clear.
:::

:::read R:dev.grp.series.schreier-refinement.four-and-six | What can be compared if the pieces are not the last ones?
Take a group and all its ways that come to $1$ after finitely many steps, each group normal in the one before, and with clocks $\mathbb Z/n$ or copies of $\mathbb Z$ as pieces. The number of the infinite pieces is the same for all these ways. It behaves like a dimension.
:::

:::answer 2
Steps can meet, and a table can show that two ways consist of the same parts. **When does the way not matter?** What must the steps have in common with each other?
:::

# What the list does not say
@ Is a group known if its pieces are known?

It was important that every subgroup is *normal* in the one before. What happens if one drops this and allows all subgroups?

:::try notnormal
The twelve turns of a regular tetrahedron form a group. They move its four corners [as the even rearrangements of four things](A:grp.zoo.a4-tetrahedron). The group has subgroups with $3$ elements and one with $4$, but none with $6$. Find two ways down with a different number of steps, if every subgroup is allowed and nothing may lie between. Where does the proof of the meeting break?
+++ Ours
A subgroup $A$ with $3$ elements, the turns about one corner, lies in no larger one except the whole group. For the number of elements of such a group would be a multiple of $3$ and a divisor of $12$, so it would be $6$. But there is no subgroup $U$ with $6$ elements. It would be half of the group, so it would be normal, with a quotient of two elements. A turn by $120°$ is $1$ after three times, so its image in this quotient is $1$, and the turn would lie in $U$. But there are eight such turns. So $12, 3, 1$ is a way with two steps. The subgroup $V$ with $4$ elements consists of the half turns and $1$. The way $12, 4, 2, 1$ has three steps.

The first steps lead to $A$ and to $V$, and $A \cap V = 1$. From $A$ to $1$ is one step. From $V$ to $1$ are two. In the proof we used that $M/(M \cap N)$ and $G/N$ are the same. But $A$ is not normal: a turn that moves the corner to another one carries the turns about it to the turns about the other. So there is no group $G/A$ at all.
:::

So what we demanded of a step is enough for the meeting: the smaller group is *normal* in the larger one, and no other normal subgroup lies between. Then the piece is a simple group, and the two first steps can exchange their pieces. Without *normal* the meeting can fail, as it does here.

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

There it is again, a condition for *three* things, and then the way does not matter for any number of them.

:::try forgetful
Somebody always forgets the carry in $5 + 5$, and otherwise calculates as usual. Which sum of three numbers shows the mistake?
+++ A hint
Let the first two numbers be $5$ and $5$. Then you can change the brackets.
+++ Ours
$(5 + 5) + 1$ becomes $00 + 01 = 01$. But $5 + (5 + 1) = 5 + 6 = 11$. So $c(5,5) = 0$ and all other carries as usual do not fit together. The same happens at every place $(a, b)$. Choose a digit $d$ that is neither $0$ nor $b$. Then $c(a, b)$ occurs only once in the condition for $a$, $b$, $d$, so it cannot be changed alone.
:::

Let us take fewer digits. A number has two digits from $0$ to $2$, and all is counted modulo $3$. In the table stands what must be added to the tens.

:::piece glue
:::

*Which tables fit?* The usual carry does, and the table of zeros. There are others.

:::try everyglue
Let the digits be counted modulo $m$, where $m$ is $3$ or $10$, and let $c$ be a table for these $m$ digits that satisfies the condition modulo $m$. Show that with it the $m^2$ numbers with two digits really form a group.
+++ A hint
Which element is neutral? It need not be $00$. Put $a = b = 0$ into the condition, and then $b = d = 0$.
+++ Ours
The brackets do not matter. With $a = b = 0$ the condition says $c(0,0) + c(0,d) = c(0,d) + c(0,d)$, so $c(0,d) = c(0,0)$ for all $d$. With $b = d = 0$ it says in the same way $c(a,0) = c(0,0)$ for all $a$. So the number with the units digit $0$ and the tens digit $-c(0,0)$ changes nothing, on whichever side it is added. And for each number there is one that leads to this neutral one: choose the units digit so that the sum of the units digits is $0$, and then the tens digit that fits. So for each $g$ there is an $h$ for which $g + h$ is neutral. This $h$ also works on the other side. For there is a $k$ for which $h + k$ is neutral, and $g = g + (h + k) = (g + h) + k = k$. So $h + g$ is neutral as well.

And where are the two pieces? If one looks only at the units digit, one gets a homomorphism onto the clock with $m$ hours. Its kernel consists of the numbers with the units digit $0$. There the tens digits $x$ and $y$ give $x + y + c(0,0)$. So if one writes $x + c(0,0)$ in place of $x$, one adds as on a clock with $m$ hours. This is the lower piece. Each of its elements commutes with every number, because $c(0,a) = c(a,0)$.
:::

So each such table glues the two pieces into a group. The table that is $0$ everywhere gives the group without carry.

:::try nine
Take digits from $0$ to $2$ again. (a) Give each units digit $a$ a number $t(a)$, and change the usual carry into $c(a, b) + t(a) + t(b) - t(a \oplus b)$. Show that the new table fits, and that the new group is the old one with other names. (b) For a table that fits, when does one come back after three steps if one adds $01$ again and again, and when only after nine?
+++ A hint
(a) Write the number with the units digit $a$ and the tens digit $x$ with the tens digit $x - t(a)$ from now on.
+++ Another hint
(b) The neutral element has the tens digit $-c(0, 0)$. Which one has $01 + 01 + 01$?
+++ Ours
(a) Under the new names $(a, x)$ and $(b, y)$ belong to the old tens digits $x + t(a)$ and $y + t(b)$. The sum has the old tens digit $x + t(a) + y + t(b) + c(a, b)$, so the new one is $x + y + c(a, b) + t(a) + t(b) - t(a \oplus b)$. That is addition with the new table. So nothing has changed but the names, and the brackets still do not matter.

(b) The units digit of $01 + 01 + 01$ is $0$, and the tens digit is $c(1, 1) + c(2, 1)$. So one is back after three steps exactly if
$$s = c(0, 0) + c(1, 1) + c(2, 1)$$
is $0$ modulo $3$. Otherwise one has reached another number with the units digit $0$. These numbers form a group with three elements, so one needs three times three steps.
:::

If one changes the names as in (a), $s$ changes by $t(0) + (2t(1) - t(2)) + (t(2) + t(1) - t(0)) = 3t(1)$, and this is $0$. So $s$ does not depend on these names. (If one counts the tens backwards, with $-x$ in place of $x$, the values $1$ and $2$ of $s$ are exchanged. But whether $s$ is $0$ or not belongs to the group, as we shall see at once.) Let $s$ be $0$. If one changes the tens digit of a number by $x$, three times the number changes by $3x$ in the tens, and this is $0$. So every number with the units digit $1$ comes back after three steps, as $01$ does. The same is true for the units digit $2$, since such a number differs from $01 + 01$ only in the tens, and for $0$. So no element needs nine steps. If $s$ is $1$ or $2$, the group is the clock with nine hours.

These two, the clock with nine hours and the group without carry, are [all the groups with nine elements](A:grp.pgroups.order-p-squared-classification). With other pieces something can happen that no carry shows. With a carry alone the elements of the lower piece commute with all others, and the proof of this is the same if the two clocks have different numbers of hours. But in the group of the six motions of a triangle the three turns lie below, and above stands a piece with two elements. A reflection does not commute with the turn $d$ by $120°$. It turns each of the turns round, for $ada^{-1} = d^{-1}$ if $a$ is a reflection and $d$ a turn. So the glue has to say two things: what is carried over, *and how the elements above move the lower group*. If the lower group is commutative, two elements with the same image above move it in the same way. If it is not, one has to choose one element $g$ for each element of the upper piece. If one takes $ng$ in place of $g$, with $n$ from the lower group, then after the movement by $g$ comes the one by $n$. So the movement stays the same exactly if $n$ commutes with the whole lower group.

The list of the pieces need not decide either. And the glue is where the variety is. There are two groups with two pieces of two elements each, the clock with four hours and the motions of a rectangle. With ten such pieces there are more than $49$ thousand million. For [so many groups with $2^{10} = 1024$ elements have been counted by computer](A:grp.classification.eg-census-of-small-groups), and each of them has ten pieces with two elements: the number of elements of a piece is a power of two. In such a group, if it is not $1$, [more than one element commutes with all](A:grp.pgroups.centre-nontrivial). These elements form a normal subgroup, so in a simple piece they are everything. So the piece is commutative and has a prime number of elements, that is, two.

:::read R:dev.grp.pieces.large-lower-piece.two-blocks | When do the pieces determine the group?
Two pieces with two elements leave a choice. Two pieces with $60$ elements, each of them the even rearrangements of five things, leave none.
:::

# Your turn
@ What meets again here?

In each of the four problems there are positions in which one can choose the next step. Find out why the choice does not matter, or use that it does not.

## Four problems

:::try board
On a board stand the numbers $1, 2, 3, \dots, 10$. Wipe out any two of them, $a$ and $b$, and write $ab + a + b$ in their place. After nine moves one number is left. Which one? There are two ways to see it. Find both.
+++ A hint
Add $1$ to each number on the board.
+++ Another hint
Or look at three numbers $a, b, c$ and two different first moves.
+++ Ours
$ab + a + b + 1 = (a + 1)(b + 1)$. So the product of all numbers on the board, each made larger by $1$, never changes. In the beginning it is $2 \cdot 3 \cdots 11 = 39\,916\,800$. So the last number is $39\,916\,799$.

Without this idea one can calculate that from $a, b, c$ one gets $abc + ab + ac + bc + a + b + c$ in every order. If two first moves have no number in common, the other one can still be made. So two first moves can always meet, and all plays end with the same number. Then one plays in the most convenient way. Begin with $1$ and take in $2, 3, \dots, 10$ one after the other. One gets $5$, $23$, $119$, $719$, $5039$, $40\,319$, $362\,879$, $3\,628\,799$ and $39\,916\,799$. But only the first idea says at once how large the number is.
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

So if one way down to $0$ has $n$ steps, then all have. If $v_1, \dots, v_n$ is a basis, one can leave out one vector after the other, and this is a way with $n$ steps. So any two finite bases have the same number of vectors. An infinite one cannot stand beside a finite one either, because with it one could make more than $n$ steps down. The number of steps is the *dimension*. Here all pieces are the same, and nothing is left of the list but its length.
:::

:::piece line
:::

*Choose how many coins lie on the place $0$.* A step takes two coins from a place and gives one to each neighbour.

:::try line
On an endless row of places $n$ coins lie on the place $0$, and nothing anywhere else. If two coins or more lie on a place, one may push one of them to the left neighbour and one to the right neighbour. How do the coins lie in the end, and how many steps does it take?
+++ A hint
Try $n = 1, 2, 3, 4, 5$. Then put one coin after the other on the place $0$, and let everything come to rest each time.
+++ Another hint
Let one coin lie on each of the places $-k, \dots, k$, and put one more on the place $0$. Push at $0$. If $k = 0$, all is at rest. Otherwise push at $1$ and $-1$, and then look for the pushes that bring coins back towards the middle.
+++ A third hint
For the number of steps look at the sum of the squares of the places, one for each coin.
+++ Ours
It ends like this. If $n = 2k + 1$ is odd, one coin lies on each of the places $-k, \dots, k$. If $n = 2k$ is even, one lies on each of the places $-k, \dots, k$ except $0$.

If each of two different places has at least two coins, one can push at both, in either order: a push at one place takes no coin away from the other. The coins lie in the same way afterwards. So by the law it is enough to find *one* play that ends, and we choose a convenient one. We put the coins on the place $0$ one after the other. This is allowed: the coins that still wait there do not prevent any push.

If the place $0$ is empty and the others are filled, one coin more fills it. That is the step from $2k$ to $2k + 1$.

Now let the places $-k, \dots, k$ be filled, and put one more coin on $0$. Push at $0$. Then $0$ is empty, and at $1$ and $-1$ there is one coin more. If $k = 0$, nothing lay there, and all is at rest. Otherwise two coins lie at each of the two places. We claim for $1 \le j < k$: if $0$ is empty, two coins lie at $j$ and at $-j$, and one lies on each other place from $-k$ to $k$, then one can reach the same with $j + 1$ in place of $j$. Push at $j$ and at $-j$. Now both are empty. The push at $j$ has sent one coin to $j + 1$ and one to $j - 1$, and the push at $-j$ one to $-j - 1$ and one to $-j + 1$. If $j > 1$, there are two at $j - 1$. Push there, then at $j - 2$, and so on down to $1$. Each push fills the place that was emptied just before. Do the same on the other side. In the end one coin comes to $0$ from each side, and there are two. Push at $0$. This fills $1$ and $-1$, and $0$ is empty again. (If $j = 1$, the two pushes at $1$ and $-1$ bring two coins to $0$ at once, and one pushes there.) So the claim holds. For $j = k$ one makes the same pushes. Only now the new coins come to $k + 1$ and $-k - 1$, where nothing was, and lie there alone. All is at rest, and it is the picture for $2k + 2$.

Count the pushes. From $j$ to $j + 1$ one needs $j$ pushes on each side and one in the middle, together $2j + 1$. With the first push the new pair of coins therefore costs $1 + 3 + 5 + \dots + (2k+1) = (k+1)^2$ pushes. So for $2k$ or $2k + 1$ coins there are
$$1^2 + 2^2 + \dots + k^2$$
pushes. Nobody can do it faster, and nobody slower.

One can also see this without any play. A push at the place $x$ replaces $x^2 + x^2$ by $(x-1)^2 + (x+1)^2 = 2x^2 + 2$. So the sum of the squares grows by $2$ each time. It begins with $0$ and ends with $2(1^2 + 2^2 + \dots + k^2)$.
:::

## Still open

**One rule.** Take a single rule like $ba \to aab$: wherever a certain row of letters stands, another one may be written. Does every play come to an end? For each rule one can ask this, and it is not known whether there is a method that decides it for all rules. If several rules are allowed, it is known that there is no such method. Assaf Kfoury calls the question for one rule "one of the cleanest and best-known open problems", in [notes of 2026](https://arxiv.org/abs/2608.19397).

**The shape of the sand.** Put $n$ grains on one square of an endless board, and let the sand come to rest. It does come to rest. For a column with sand in it never becomes empty again: a square that falls gives two of its grains to squares of its own column. So the columns with sand always lie side by side, and there are never more than $n$. The same is true of the rows. So the sand stays in a finite region. And with each fall the sum of the squares of the distances from the first square, one for each grain, grows by $4$. In a finite region this can happen only finitely often. By our law the picture depends only on $n$. For large $n$ it shows a pattern of triangles and curves. If one makes the pictures equally large, they look more and more alike. Wesley Pegden and Charles Smart proved that they do come closer and closer to one picture, in this sense: the average number of grains in a fixed region tends to a limit ([2011](https://arxiv.org/abs/1105.0111)). When they wrote this, hardly anything else about the picture was proved, not even that its edge is not a circle. They described the picture by an equation. Together with Lionel Levine they later proved that this equation has solutions with a fractal pattern, which helps to explain what one sees ([2012](https://arxiv.org/abs/1208.4839)).

:::answer 3
**When does the way not matter?** What would you look at first, in a game that you have never seen?
:::

:::ours
Sometimes one sees something that no step changes, like the product on the board, or something whose changes are just what one counts, like the pairs of coins. If one can read the result from it, one knows the result before the game begins.

Often one sees nothing of the kind. Then look at two first steps from the same position. If two such steps can always meet again, whatever the position is, and no play goes on for ever, then all plays from one position have the same end. If they meet after one step each, with exchanged names, and one play comes to an end, then all plays from one position have the same end and the same number of steps, and each name occurs equally often in all of them. And then there *was* something that no step changes, namely the end itself. The two first steps have proved that it exists, without showing it.

For groups the meeting place is the intersection, and the names are the pieces. For numbers it is the greatest common divisor. Among the numbers $1, 5, 9, 13, \dots$ it can be missing, and there $441$ has two different products of numbers that cannot be split.

What stays the same is the list of the pieces, up to order. It is not the group. How the pieces are put together, the list does not say.
:::
