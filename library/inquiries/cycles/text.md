title: Two rounds are enough
question: What does the shape of a shuffle decide?
design: cycles
needs: whole numbers and their divisors, counting arrangements
colour: #5b3a8e
form: chapters

# The ladder
@ Can two people win the same prize?

Five friends have five prizes to share out. They draw five upright lines and write a prize under each. Then everybody adds a few rungs between neighbouring lines, wherever they like. Now each friend starts at the top of a line and walks down. At every rung one has to cross over to the other line.

:::piece ladder
:::

*Press between two lines to put in a rung or to take it out.* Try to bring two friends to the same prize. Then try to bring A, B, C, D, E into the order E, D, C, B, A, with as few rungs as you can.

In Japan this lottery is called [Amidakuji](https://en.wikipedia.org/wiki/Ghost_leg). In China and in Korea it has names of its own.

:::answer 0
A first answer, however rough. A ladder shuffles the friends. **What does the shape of a shuffle decide?** What would you call its shape, and what might depend on it?
:::

:::try nobody
Why do two friends never come to the same prize, whatever rungs one draws?
+++ Ours
At each height between the rungs, stand all five friends on their lines. At the top there is one on each line. A rung exchanges the two that stand at its ends and leaves the others where they are. So after each rung there is again one on each line, and so at the bottom.

(One can also walk upwards. The way back is as clear as the way down. If two friends arrived at the same prize, there would be two ways up from there.)
:::

Every ladder gives a shuffle. Does every shuffle come from a ladder, and how many rungs does it need?

Call two friends *crossed*, if the one who started further left ends further right.

:::law Rungs and crossed pairs
Every arrangement of finitely many friends comes from a ladder. The least number of rungs is the number of crossed pairs.
:::

:::try fewest
Prove this.
+++ A hint
What does one rung do to the number of crossed pairs?
+++ Another hint
If there is still a crossed pair, there is one that stands side by side.
+++ Ours
A rung exchanges two neighbours. The order of these two changes, and the order of no other pair. So the number of crossed pairs goes up or down by exactly $1$. At the top there are none. So one needs at least as many rungs as there are crossed pairs at the bottom.

Now begin with the arrangement at the bottom and work upwards. As long as somebody is crossed with somebody, there are two *neighbours* in the wrong order. For if each neighbour to the right had also started further right, all would stand in their old order. A rung between these two neighbours takes one crossed pair away. After as many rungs as there were crossed pairs, nobody is crossed, and all stand as at the start.
:::

For five friends in the opposite order all $10$ pairs are crossed. So ten rungs are needed, and this is the most that five friends can ever need.

:::try unfair
A host lets exactly $100$ rungs be drawn on five lines, at places chosen by chance. Show that $60$ of the $120$ arrangements cannot occur, whatever the chance does.
+++ A hint
Each rung changes the number of crossed pairs by $1$.
+++ Ours
After $100$ rungs the number of crossed pairs is even, because it began with $0$ and changed $100$ times by $1$. So arrangements with an odd number of crossed pairs cannot occur. There are $60$ of them. For if one exchanges the friends on the first two lines, the number of crossed pairs changes by $1$. This makes pairs of arrangements, in each of which one is even and one is odd.
:::

So the ladder has a memory. It knows whether the number of rungs was even.

# Rings and swaps
@ How far is a shuffle from order?

Give up the lines. From now on any two things may be exchanged, not only neighbours.

Eight cards lie on eight places. An arrow goes from each place to the one where its card belongs. Follow the arrows. As each place has one arrow that leaves and one that arrives, one must come back to where one began. The picture falls apart into *rings*. A card in its right place is a ring of its own, of length $1$.

:::piece swaps
:::

*Press two places to exchange their cards.* Bring all cards home with as few swaps as possible. Watch the number of rings.

The lengths of the rings are what we call the *shape* of the shuffle. One counts them without their order: $4 + 3 + 1$, for example.

:::law Join or split
If one exchanges two cards that lie in the same ring, the ring splits into two. If they lie in different rings, the two become one. Nothing else changes.
:::

:::try join
Prove this.
+++ A hint
A swap of the cards on the places $x$ and $y$ exchanges the ends of two arrows.
+++ Ours
After the swap the arrow from $x$ leads to where the arrow from $y$ led, and the other way round.

Let $x$ and $y$ lie in one ring. Going round from $x$ one meets $x \to x_1 \to \dots \to y \to y_1 \to \dots \to x$. Now $x$ leads to $y_1$, and from there the old way goes back to $x$. This is one ring. And $y$ leads to $x_1$, from where the old way goes to $y$. This is the other. (If $y$ follows $x$ directly, then $x_1$ is $y$, and $y$ now leads to itself.)

If $x$ and $y$ lie in different rings, one leaves $x$ into the ring of $y$, goes round it to $y$, and from there into the ring of $x$. So both are one ring now.
:::

:::law The fewest swaps
A shuffle of $n$ things with $r$ rings can be undone with $n - r$ swaps of any two things, and not with fewer.
:::

*Proof.* In order there are $n$ rings. A swap makes at most one more. So at least $n - r$ are needed. And as long as something is out of place, there is a ring with two different places, and a swap can split it. $\square$

So how far a shuffle is from order depends only on its shape, and only on the *number* of its rings. This is not so for the ladder. There the distance depends on which things go where, and not only on the shape.

:::try twoways
Take the opposite order of $n$ things. How many swaps of neighbours does it need, how many swaps of any two? What is the largest number of swaps that $n$ things can need, and for which shape?
+++ Ours
With neighbours, all $\frac{n(n-1)}2$ pairs are crossed. With any two one exchanges the first with the last, the second with the last but one, and so on. That takes $\frac n2$ swaps if $n$ is even and $\frac{n-1}2$ if it is odd, and by the law not fewer.

The number $n - r$ is largest for $r = 1$. So the shuffles that are one single ring are the farthest from order. They need $n - 1$ swaps. The opposite order looks like the greatest disorder, but it is only about half as far.
:::

The two ways of counting are related. If one adds up, for all things, by how many places each has been moved, one gets a third number. Persi Diaconis and Ronald Graham showed in 1977 that it is at least the *sum* of the two others, crossed pairs plus least number of swaps. And it is at most twice the number of crossed pairs. You will find a proof of the second half among the problems at the end.

# How many shortest ways
@ In how many ways can one undo a ring?

A shuffle that is one single ring of $n$ things needs $n - 1$ swaps. How many ways are there to do it with that many?

For $n = 2$ there is one way. For $n = 3$ the first swap may be any of the three, and then the second is forced. So there are three. For four things it takes more patience. There are $16$. Then $125$, then $1296$. These numbers are $4^2$, $5^3$, $6^4$.

:::piece tree
:::

*Press two points to exchange them, and go on.* Each swap is drawn as a line with its number. When do four swaps make a single ring of all five points? Try the same lines in another order.

:::law Trees make rings
Make $n - 1$ swaps of $n$ things, one after the other, and draw each as a line between the two *places*. The result is a single ring if and only if the lines join all $n$ places. The order of the swaps does not matter for this.
:::

:::try anyorder
Prove it.
+++ A hint
Begin with $n$ rings of length $1$. When does a swap make one ring fewer?
+++ Ours
At the start there are $n$ rings. If at the end there is one, then each of the $n - 1$ swaps has joined two rings, none has split one. So all things of the final ring have been brought together by the lines: each ring always consists of places that are joined by lines drawn so far. So the lines join all places.

Now let $n - 1$ lines join all $n$ places. Draw them one after the other. At the start there are $n$ separate places, and at the end one connected piece. A line makes at most one piece fewer. So each line joins two different pieces. By the first part a ring lies within one piece. So each swap exchanges things in different rings, and joins them. After $n - 1$ swaps one ring is left.
:::

Lines that join $n$ points with as few lines as possible are called a *tree*. Arthur Cayley's formula says that there are [$n^{n-2}$ trees](A:comb.graphs.cayley) on $n$ given points. This is the number that we saw.

:::law Shortest ways
A shuffle that is a single ring of $n \ge 2$ things is made by exactly $n^{n-2}$ different rows of $n - 1$ swaps.
:::

:::try shortestways
Prove it with Cayley's formula.
+++ A hint
Count all rows of $n - 1$ swaps that give *any* single ring.
+++ Another hint
How many single rings of $n$ things are there? Is one of them preferred?
+++ Ours
A row of swaps that gives a single ring is a tree together with an order of its lines. So there are $n^{n-2} \cdot (n - 1)!$ such rows.

There are $(n - 1)!$ single rings: begin with the first thing, then there are $n - 1$ choices for the next one, then $n - 2$, and so on. No ring is preferred. If one renames the things, one ring becomes any other, and the rows for the one become the rows for the other. So each ring has the same number of rows, and this number is $n^{n-2}$.
:::

For a single tree and a single ring the number of orders is in general not always the same. Only taken together do the trees serve all rings alike. One tree is different.

:::try star
Take the tree in which one place, say the first, is joined to all others. Show that each ring comes from exactly one order of its lines.
+++ Ours
There are $(n - 1)!$ orders of the lines, and by the law on trees each gives a single ring. There are $(n - 1)!$ single rings. So it is enough that different orders give different rings.

Let the swaps join the first place to $a_1$, then to $a_2$, and so on. After the first swap the thing from the first place lies at $a_1$, and is not moved again. The thing from $a_1$ lies in the first place, and the second swap brings it to $a_2$. So it goes on: the thing from $a_i$ ends at $a_{i+1}$, and the last one ends in the first place. The ring is $1 \to a_1 \to a_2 \to \dots \to a_{n-1} \to 1$. One can read off the order from it.
:::

# Minds
@ What if no pair may swap twice?

In an [episode of Futurama](https://en.wikipedia.org/wiki/The_Prisoner_of_Benda) from August 2010 a machine exchanges the minds of two people. But it has a fault: the same two *bodies* cannot be exchanged a second time. After a merry evening nobody is in the right body. The writer Ken Keeler, who has a doctorate in mathematics, found and proved a way out for the script.

:::piece minds
:::

*Press two bodies to exchange their minds.* Each pair works only once. Two people have already used the machine together. X and Y have not used it at all. Bring everybody home. Then try it with a ring of three or of four.

:::try oneoutsider
Two people have exchanged their minds. Show that they cannot get home alone, and that *one* helper is not enough either.
+++ A hint
With one helper $X$ only two pairs are left. Try both orders.
+++ Ours
Alone they would have to use the same pair again. With one helper $X$ the pairs $1X$ and $2X$ are left, each once. If only one of them is used, the other of the two people is not touched and still has the wrong mind. If both are used, there are $3$ swaps in all, with the first one. An odd number of swaps never gives back the order at the start, because each swap changes the number of rings by one.
:::

:::law Two helpers
Whatever has happened among some people, two helpers $X$ and $Y$ who have not used the machine can bring everybody home, $X$ and $Y$ too, so that every swap is between a pair that has never been used.
:::

:::try helpers
Prove it. Begin with one ring: the bodies $1, 2, \dots, k$, where $k \ge 2$, body $j$ holds the mind $j - 1$, and body $1$ holds the mind $k$.
+++ A hint
Every swap shall contain exactly one of $X$ and $Y$, up to the last one. Let $X$ do most of the work.
+++ Another hint
Begin with $X1$ and $Y2$. Which mind does $X$ hold now, and where does it belong?
+++ Ours
Swap $X$ with $1$. Now body $X$ holds the mind $k$, and body $1$ holds the mind $X$. Swap $Y$ with $2$. Now body $Y$ holds the mind $1$, and body $2$ holds the mind $Y$.

Next swap $X$ with $k$. This brings the mind $k$ home, and $X$ gets $k - 1$. Then swap $X$ with $k - 1$, and so on, down to $X$ with $3$. (For $k = 2$ nothing is to be done in this step.) Now all from $3$ on are at home, and $X$ holds the mind $2$. Swap $X$ with $2$: mind $2$ is at home and $X$ holds the mind $Y$. At last swap $Y$ with $1$: mind $1$ is at home, and $Y$ holds the mind $X$.

All pairs were different: $X$ met $1, k, k - 1, \dots, 2$, and $Y$ met $2$ and $1$. These are $k + 2$ swaps. Everybody is home, only $X$ and $Y$ are exchanged with each other.

For several rings do this with each. The people are different each time, so no pair comes twice. That $X$ and $Y$ are exchanged at the beginning of a ring does no harm: call each of the two bodies by the name of the mind it holds. After an even number of rings $X$ and $Y$ are at home. After an odd number they are exchanged, and they swap once with each other, for the first time.
:::

So the shape decides again. For $n$ people out of place in $r$ rings this takes $n + 2r$ swaps, and one more if $r$ is odd. Ron Evans, Lihua Huang and Tuan Nguyen [found](https://arxiv.org/abs/1204.6086) a way that uses the smallest possible number.

:::answer 1
Now with more behind it. **What does the shape of a shuffle decide?** Name two things that depend on the shape alone, and one that does not.
:::

# Two rounds
@ How fast can everybody reach their place?

One swap after the other takes time. But swaps that do not touch each other can be done at the same moment. Call this a *round*: some of the things form pairs, each pair exchanges its places, and all do so at once.

A ring of a thousand things needs $999$ swaps. How many rounds?

:::piece rounds
:::

*Press two places to make a pair for the first round.* Each of the seven things wants to go one place on, round the ring. The piece says which shape is left after the first round. Find pairs such that one more round is enough.

:::law Two rounds are enough
Every shuffle of finitely many things can be done in two rounds.
:::

:::try polygon
Prove it.
+++ A hint
Different rings do not disturb each other. So it is enough to treat one ring.
+++ Another hint
Put the $n$ places of the ring at the corners of a regular polygon. The shuffle turns it by one corner. How can one make a turn from two mirrors?
+++ Ours
Give the places of the ring the numbers $0, 1, \dots, n - 1$, so that the thing at $i$ wants to go to $i + 1$. Calculate with remainders on division by $n$.

First round: the thing at $i$ goes to $-i$. This is a reflection of the polygon. If it is done twice, everything is back, so it exchanges places in pairs, and some stay where they are.

Second round: the thing at $j$ goes to $1 - j$. This too is a round, for $1 - (1 - j) = j$.

Together $i$ goes to $-i$ and then to $1 - (-i) = i + 1$. If one does this in all rings at the same time, everybody arrives after two rounds.
:::

So it does not matter whether seven things are to be moved or a million. If every computer of a network can exchange a message with one other in each round, then two rounds are enough for any plan in which each one sends one message and receives one.

One round is enough only if all rings have length $1$ or $2$. The second is needed as soon as somebody does not trade places with a partner.

:::try howmany
In how many ways can a single ring of $n \ge 3$ things be done in two rounds?
+++ A hint
Let $u$ be the first round and $c$ the ring. Then the second round is "$u$ backwards, then $c$". It must undo itself.
+++ Another hint
Show that $u$ carries the thing at $i + 1$ to the place before the one to which it carries the thing at $i$.
+++ Ours
In exactly $n$ ways. Let $u(i)$ be the place to which the first round brings the thing at $i$, and $v$ the second round. Then $v(u(i)) = i + 1$. As $v$ undoes itself, $u(i) = v(i + 1)$. As $u$ undoes itself, we also have $v(j) = u(j) + 1$ for every $j$: put $i = u(j)$. So $u(i) = v(i + 1) = u(i + 1) + 1$, that is, $u(i + 1) = u(i) - 1$.

So $u$ is known as soon as $u(0) = s$ is known: $u(i) = s - i$. For each of the $n$ values of $s$ this is a round, and $v(j) = s + 1 - j$ is one too. So there are $n$ ways, one for each mirror of the polygon.
:::

There is more in the two rounds. A shuffle has the same shape as the way back, because the arrows only turn round. The two rounds show how to change one into the other.

:::try backwards
Let a shuffle be done by the round $u$ and then the round $v$. Show: if one first does $u$, then the shuffle, then $u$ again, the result is the way back.
+++ Ours
The row is $u, u, v, u$. The first two cancel, as a round undoes itself. What is left is $v$, then $u$. And this is the way back: if one does $u, v$ and then $v, u$, all cancels.
:::

## Two rounds without rest

Let now everybody be busy in both rounds. So $n$ is even, and each round divides all $n$ things into pairs. The first round is chosen by chance, and then the second, without looking at the first.

:::law Only even rings
For even $n \ge 2$ there are as many shuffles of $n$ things with rings of even length only, as there are ways to choose first one division into pairs and then another one, equal or not.
:::

:::try evenrings
Prove it, and calculate the number for $n = 4$ and $n = 6$. How likely is it that a shuffle chosen by chance has only even rings?
+++ A hint
Draw the pairs of the first division as red lines and those of the second as blue lines. What do the lines form?
+++ Another hint
A ring of a shuffle has a direction, the closed walk of red and blue lines has none. Use the thing with the smallest number to agree on one.
+++ Ours
Give the things numbers. From each thing leads one red and one blue line. So the lines form closed walks, in which red and blue alternate, and each has an even number of things. (If a pair is both red and blue, the walk consists of two things.) Go along each walk from its smallest number, first over the red line. This makes the walk into a ring of even length.

Now let a shuffle with only even rings be given. Go round each ring from its smallest number, and colour the steps red, blue, red, blue. As the length is even, the last step back is blue, and each thing has one line of each colour. This gives two divisions into pairs. The two ways undo each other.

There are $(n - 1)(n - 3) \cdots 3 \cdot 1$ divisions into pairs: the first thing has $n - 1$ possible partners, the next free one $n - 3$, and so on. So there are $3^2 = 9$ shuffles for $n = 4$ and $15^2 = 225$ for $n = 6$. The share of all shuffles is
$$\frac{(n-1)^2(n-3)^2 \cdots 1^2}{n!} = \frac{(n - 1)(n - 3) \cdots 1}{n(n - 2) \cdots 2} = \tfrac12 \cdot \tfrac34 \cdots \tfrac{n - 1}n .$$
For $n = 4$ this is $\frac38$, for $n = 6$ it is $\frac5{16}$.
:::

These numbers have been met by everybody who throws coins. It is exactly the chance that among $n$ throws there are as many heads as tails. For $4$ throws there are $6$ good cases among $16$, and this is $\frac38$ too.

## Where two rounds fail

Where one may use only some of the shuffles, two rounds need not be enough. Take only the three turns of a triangle. None of them is a round, but the one that does nothing. So a turn cannot be made from rounds at all.

# Twice the same
@ Can one see the half of a shuffle?

A machine shuffles cards, always in the same way. You put in thirteen cards in the order A, 2, 3, …, 10, J, Q, K. You let the machine work *twice*, without looking in between. They come out in the order
$$10, \ 9, \ Q, \ 8, \ K, \ 3, \ 4, \ A, \ 5, \ J, \ 6, \ 2, \ 7 .$$
In which order were they after the first time?

It seems that this cannot be known. But look at what the doubling of a shuffle does to its rings.

:::piece double
:::

*Put together a shape* and compare it with the shape of the shuffle done twice. Which shapes occur on the right, and which never?

:::law The double of a ring
If a ring of odd length is done twice, it is again one ring of the same length. If a ring of even length $2m$ is done twice, it falls into two rings of length $m$. A shuffle of finitely many things is the double of another one if and only if each even length occurs an even number of times among its rings.
:::

:::try halves
Prove the law.
+++ A hint
In a ring with the numbers $0, \dots, n - 1$ the doubled shuffle goes on by $2$.
+++ Another hint
Two rings of the same length can be interlaced like the teeth of a zip.
+++ Ours
The doubled shuffle goes from $i$ to $i + 2$, modulo $n$. If $n$ is odd, one gets from $0$ to $2, 4, \dots, n - 1, 1, 3, \dots$ and meets all. If $n = 2m$, the even numbers form one ring and the odd ones another, each of length $m$.

So a ring of even length $l$ in a double comes from a ring of length $2l$, since an odd ring gives only an odd one, and it comes together with a second one of the same length. So even lengths occur in pairs.

Now let each even length occur an even number of times. For a ring of odd length $n = 2m - 1$ take the shuffle that goes on by $m$ places. Done twice it goes on by $2m = n + 1$, that is, by $1$. The rings of even length take in pairs: $a_1 \to a_2 \to \dots \to a_l \to a_1$ and $b_1 \to b_2 \to \dots \to b_l \to b_1$. Lace them into one ring $a_1 \to b_1 \to a_2 \to b_2 \to \dots \to b_l \to a_1$. Done twice it gives back both.
:::

:::try thirteen
Find the order after the first time.
+++ A hint
Follow the cards. The ace came from the first place to the eighth. Where did the card go that was in the eighth place?
+++ Another hint
You will find one ring of length $13$. A half of it must be a single ring too. How often must one do the double shuffle to get the single one?
+++ Ours
The first place gives its card to the eighth, the eighth to the fourth, and so on. One finds
$$1 \to 8 \to 4 \to 7 \to 13 \to 5 \to 9 \to 2 \to 12 \to 3 \to 6 \to 11 \to 10 \to 1 .$$
This is one ring of thirteen. So the single shuffle is also one ring, because a ring of even length would give two rings. It has the length $13$, and after $13$ times all is back. So doing the double shuffle $7$ times is the same as doing the single one $14$ times, and this is the same as doing it once.

So the single shuffle goes seven steps along the ring: from $1$ to $2$, from $2$ to $8$, from $8$ to $12$, and so on. After the first time the cards lay in the order
$$9, \ A, \ 4, \ Q, \ J, \ 7, \ 3, \ 2, \ 10, \ 5, \ K, \ 8, \ 6 .$$
:::

So here the half is not only possible but certain. In general it is not. If nothing at all has happened to four cards, this may be the double of nothing, of one of six swaps, or of one of three pairs of swaps. These are ten halves.

## The longest way back

How often must the machine do its shuffle until the cards are in order again? A ring of length $l$ is back after $l, 2l, 3l, \dots$ times. So [the number](A:grp.permutations.order-from-cycle-type) is the least common multiple of the lengths. Here the shape decides alone, and in a wild way.

With $52$ cards one could take a single ring. That gives $52$. One does much better with several rings without common divisors. The lengths $4, 5, 7, 9, 11, 13$ need only $49$ cards, and give
$$4 \cdot 5 \cdot 7 \cdot 9 \cdot 11 \cdot 13 = 180180 .$$
By calculation, no shuffle of $52$ cards needs more. Edmund Landau found [in 1902](https://en.wikipedia.org/wiki/Landau%27s_function) how this largest number grows with the number of cards.

:::try powers
Show that one can always reach the largest number of repetitions with rings whose lengths are powers of different primes, and rings of length $1$.
+++ A hint
Compare $ab$ with $a + b$.
+++ Ours
Let the lengths of the rings have the least common multiple $M > 1$, and let $M = q_1q_2 \cdots q_s$ be its division into powers of different primes. Each $q_i$ divides the length of at least one ring. Give each $q_i$ to one such ring. If a ring of the length $l$ gets several, then their product divides $l$. For numbers $a, b \ge 2$ one has $a + b \le ab$, as $(a - 1)(b - 1) \ge 1$. So the sum of the $q_i$ of this ring is at most $l$.

So $q_1 + \dots + q_s$ is at most the number of things. Take rings of these lengths, and leave the other things where they are. The least common multiple is again $M$.
:::

# Six
@ Does the shape belong to the shuffle, or to the things?

Shuffles can be combined. One follows another, and the result is a shuffle. Suppose somebody shows you only this: a list of names for the $n!$ shuffles, and for any two the name of the result. You do not see the things. Can you find out which names are swaps?

For almost every $n$ one can. The swaps can be recognised by the way they combine with all others. There is one exception, and it is a single number.

Six players hold a tournament. In each round there are three games, and after five rounds each has met each other once. How many schedules are there, if the order of the rounds does not matter?

:::piece six
:::

*Choose two players and let them trade their names.* There are six schedules. The piece shows which schedule each becomes. Look for a schedule that stays as it is.

:::try fifteen
In how many ways can six players be divided into three games? Let one such round be given. How many rounds have no game in common with it?
+++ Ours
The first player has $5$ possible partners. The next free player has $3$, and then the rest is fixed. So there are $15$ rounds.

A round has a game in common with the given one. If it has two, it has three, and it is the same round. If it has exactly one, there are $3$ choices for this game. The four other players can be divided in $3$ ways, one of which is the given one, so there remain $2$. This makes $6$ rounds with exactly one game in common. So $15 - 1 - 6 = 8$ have none.
:::

:::try schedules
Show that there are exactly six schedules, and that any two of them have exactly one round in common.
+++ A hint
Take two rounds without a common game and draw all six games as lines. Which figure do they form?
+++ Another hint
It is a hexagon. Which three rounds can be made from its nine diagonals?
+++ Ours
Take two rounds without a common game. In the picture each player has two lines, one from each round. So the lines form closed walks in which the rounds alternate. Their lengths are even and at least $4$, and add up to $6$. So there is one hexagon. Call its corners $1$ to $6$ in order.

The other three rounds must consist of the nine diagonals. Three are long: $14, 25, 36$. The six short ones form two triangles, $135$ and $246$, so a round cannot consist of short ones only. If it has two long ones, it has the third. But the six short diagonals must be used as well. They need three rounds, for none can take more than two. So each of the three rounds has one long and two short ones: $14, 26, 35$, then $25, 13, 46$, then $36, 15, 24$. This works, and there is no other way.

So any two rounds without a common game lie in exactly one schedule. There are $15 \cdot 8 = 120$ ordered pairs of this kind, and each schedule contains $5 \cdot 4 = 20$. So there are $6$ schedules.

Two schedules have at most one common round, since two rounds determine the schedule. A given round has $8$ others without a common game, and each schedule with this round uses $4$ of them. So each round lies in exactly two schedules. The $15$ rounds give $15$ different pairs of schedules, and there are only $15$ pairs. So each pair of schedules has exactly one round in common.
:::

:::law Six things and six schedules
Every shuffle of the six players shuffles the six schedules. Different shuffles do different things to the schedules. A swap of two players makes three swaps of schedules at once.
:::

:::try trade
Prove the law.
+++ A hint
Let $a$ and $b$ trade their names. Take a round in which they do not play each other.
+++ Another hint
For the second sentence: a shuffle that leaves all schedules as they are also leaves all rounds as they are.
+++ Ours
A schedule stays a schedule, if the players trade their names, so the schedules are shuffled.

*A swap.* Let $a$ and $b$ trade names, and take a schedule. In one of its rounds $a$ does not play $b$. The round is $ax, by, zw$. It becomes $bx, ay, zw$. This is another round, but it has the game $zw$ in common with the old one. So the two cannot both belong to the schedule. So the schedule has changed. This holds for each of the six. If one does the swap twice, all is back. So the six schedules trade places in three pairs.

*Different shuffles.* If two shuffles did the same to all schedules, one followed by the way back of the other would leave every schedule as it is. Then it also leaves every round as it is, for a round is what two schedules have in common. Let it carry the player $a$ to $b \neq a$. The rounds that contain the game $ab$ have the game of $b$ with somebody, and this game must again be $ab$, so $b$ is carried to $a$. Now take a round with the games $ac$ and $bd$. It must contain the game of $b$ with the new place of $c$, so $c$ goes to $d$. But there is also a round with $ac$ and $be$, and so $c$ goes to $e$. This is impossible.
:::

So with six things there are two ways to see the same $720$ shuffles: as shuffles of the players, or as shuffles of the schedules. The combinations are the same. But the shapes are not: what is one swap for the players is three swaps for the schedules. Whoever sees only the names cannot say which is right.

J. J. Sylvester found this figure in the nineteenth century, and gave names of his own to the rounds and the schedules.

:::try onlysix
Why can this not happen for another number $n$ of things? Show at least this: if $n \neq 6$, then for no $k \ge 2$ are there as many shuffles that consist of $k$ separate swaps as there are swaps.
+++ A hint
There are $\frac{n!}{2^k\,k!\,(n - 2k)!}$ shuffles that consist of $k$ swaps without common things.
+++ Another hint
Bring the equation into the form $(n - 2)(n - 3) \cdots (n - 2k + 1) = 2^{k-1}\,k!$ and compare sizes.
+++ Ours
There are $\frac{n(n-1)}2$ swaps. If this equals $\frac{n!}{2^k\,k!\,(n - 2k)!}$, one gets
$$(n - 2)(n - 3) \cdots (n - 2k + 1) = 2^{k-1}\,k! ,$$
with $2k - 2$ factors on the left, and $n \ge 2k$.

For $k = 2$ this says $(n - 2)(n - 3) = 4$, which is impossible, as the products of neighbours are $2, 6, 12, \dots$ For $k = 3$ it says $(n - 2)(n - 3)(n - 4)(n - 5) = 24$, so $n = 6$. For $k \ge 4$ the left side is at least $(2k - 2)!$. For $k = 4$ this is $720$, and the right side is $192$. From $k$ to $k + 1$ the left bound is multiplied by $2k(2k - 1)$ and the right side by $2(k + 1)$, which is less. So the left side is always larger.
:::

If one can see only the names, the swaps are recognised by two things: done twice they are nothing, and there are the right number of their kind. From this one can prove that for $n \neq 6$ [every exchange of names](A:grp.permutations.aut-of-sn) that respects all combinations comes from an exchange of the things.

# Without end
@ What happens to rings if there is no last thing?

Let there be infinitely many places, one for each whole number, positive and negative. Now there is a new kind of ring. The shuffle that moves everything from $i$ to $i + 1$ never comes back. It is a ring without end, open on both sides.

Some things remain as they were.

:::try stilltwo
Show that every shuffle of infinitely many things can also be done in two rounds, if a round may contain infinitely many swaps.
+++ Ours
Follow a thing forward and backward. Either one comes back, and the ring is finite, or the places are all different, and one can number them by all whole numbers $i$, positive and negative, such that $i$ goes to $i + 1$. The finite rings are done as before. For an endless one the same formulas work: first $i$ goes to $-i$, then $j$ goes to $1 - j$. Together $i$ goes to $i + 1$.
:::

:::try endlesshalf
Is a shuffle that consists of one endless ring the double of another one? And one that consists of two endless rings?
+++ A hint
What does the double of an endless ring look like?
+++ Ours
The double of an endless ring consists of two endless rings, the even and the odd places. The double of a finite ring consists of finite ones. So a shuffle with a single endless ring, and nothing else but finite rings, is not a double. Two endless rings can be laced into one, as before, and are a double.
:::

But one thing is lost. For finitely many things each shuffle is even or odd: it is made of an even or of an odd number of swaps, and never of both. The ladder kept this memory. Now a round may contain infinitely many swaps, and one asks whether there is still a sensible way to call each shuffle even or odd.

:::law No memory
Let there be infinitely many things. There is no way to give each of their shuffles one of the signs $+$ and $-$, such that signs multiply when shuffles follow each other, and such that a swap of two things gets the sign $-$.
:::

:::try nosign
Prove it.
+++ A hint
Two shuffles of the same shape have the same sign. Why?
+++ Another hint
Find a shuffle that keeps its shape if one adds one more swap.
+++ Ours
*Same shape, same sign.* Let $a$ and $b$ have the same shape: the same number of rings of each length, also of length $1$, and of endless ones. Then there is a shuffle $h$ that carries the rings of $a$ onto those of $b$. So $b$ is the row "$h$ backwards, then $a$, then $h$". The signs of $h$ and of its way back are the same, because their product is the sign of doing nothing, which is $+$. (Its product with itself is itself.) So $b$ has the sign of $a$.

*Adding one swap.* Choose infinitely many different things $x_0, y_0, x_1, y_1, x_2, y_2, \dots$, such that infinitely many others are left. Let $a$ exchange $x_i$ with $y_i$ for all $i \ge 1$, and let $b$ do this for all $i \ge 0$. Both have infinitely many rings of length $2$ and infinitely many of length $1$, and no others. To compare the shapes we must be able to match them one to one. For the pairs this is clear. Let us also match the things that stay: for $b$ these are the others, and for $a$ the others with two more. An infinite set can be matched with the same set and two more things. So $a$ and $b$ have the same sign.

But $b$ is $a$ followed by the swap of $x_0$ and $y_0$. So this swap has the sign $+$.
:::

It is the old trick of the hotel with infinitely many rooms. In a full house there is always room for one more, and so there is always room for one more swap.

:::answer 2
**What does the shape of a shuffle decide?** What have six things and infinitely many things taught you about it?
:::

# Your turn
@ What can you find out by following the arrows?

## Four problems

:::try insert
You have $n$ cards in a row, in some order. In one move you may take out one card and put it back anywhere. How many moves do you need to bring the cards into order?
+++ A hint
Some cards need never be touched. Which?
+++ Another hint
Look for the longest row of cards, not necessarily side by side, that already rise.
+++ Ours
Let $l$ be the largest number of cards that stand in rising order from left to right, with others between them perhaps. Then $n - l$ moves are enough: leave these $l$ cards alone, and put the others one by one where they belong among them.

It does not work with fewer. The cards that are never taken out keep their order among each other. At the end they rise, so they did at the beginning. So there are at most $l$ of them, and at least $n - l$ cards must be taken out, one in each move.
:::

:::try moved
For a row of $n$ friends on a ladder let $D$ be the sum of the distances, counted in lines, between the place where each starts and the place where they end. Let $I$ be the number of crossed pairs. Show that $D \le 2I$, and find for each $n$ an arrangement with $D = 2I$ in which at least two friends have moved.
+++ A hint
There is a ladder with $I$ rungs.
+++ Ours
Go down a ladder with exactly $I$ rungs. Each rung moves two friends by one line. So the distance of each of the two from their start changes by at most $1$, and $D$ grows by at most $2$ with each rung. At the top it is $0$. So $D \le 2I$ at the bottom.

A single rung gives $I = 1$ and $D = 2$. This works for each $n \ge 2$.
:::

:::try turnround
Let $a$ and $b$ be shuffles of the same finitely many things. In general "$a$, then $b$" is not the same as "$b$, then $a$". Show that both have the same shape.
+++ A hint
Follow one thing through the long row $a, b, a, b, a, b, \dots$
+++ Ours
Do $a, b, a, b, \dots$ without end. If one looks at the places before each $a$, one sees the shuffle "$a$, then $b$" at work. If one looks at the places before each $b$, one sees "$b$, then $a$". Let a thing be at $x$ before an $a$. Then it is at $a(x)$ before the next $b$. So $a$ carries each ring of the first shuffle, step by step, to a ring of the second: if "$a$, then $b$" leads from $x$ to $y$, then "$b$, then $a$" leads from $a(x)$ to $a(y)$. As $a$ is one to one and meets all places, the rings correspond to each other, with the same lengths.
:::

:::try pancakes
On a plate lies a pile of $n \ge 4$ pancakes, all of different size. In one move you put a slice under some pancake and turn over the whole pile above it. The aim is that they lie by size, the largest at the bottom. Show that $2n - 3$ moves are always enough. Show also that there is a pile that needs at least $n$ moves.
+++ A hint
For the first: bring the largest pancake to the bottom, in two moves.
+++ Another hint
For the second: call two neighbours *good* if no pancake has a size between theirs, and count the plate as an even larger pancake. How many good pairs can one move make?
+++ Ours
*Enough.* Turn so that the largest comes to the top, then turn the whole pile, and it is at the bottom. Then do the same with the rest. For each of the $n - 2$ largest this takes at most two moves. Two pancakes are left, and one move is enough. Together $2(n - 2) + 1 = 2n - 3$.

*Needed.* Number the pancakes by size from $1$ to $n$, and let the plate be $n + 1$. Two neighbours are good if their numbers differ by $1$. In the finished pile all $n$ pairs of neighbours are good, the lowest one with the plate too. A move separates only one pair of neighbours and makes one new pair. So it adds at most one good pair. If a pile has no good pair at all, it needs at least $n$ moves.

There is such a pile. For even $n$ take $2, 4, \dots, n, 1, 3, \dots, n - 1$ from top to bottom. For odd $n$ take $1, 3, \dots, n, 2, 4, \dots, n - 1$. The steps are $2$, or from $n$ to $1$ or $2$, and this is more than $1$ for $n \ge 4$. And $n - 1$ next to the plate is not good.
:::

## Still open

*Pancakes.* How many moves does the worst pile of $n$ pancakes need? Jacob Goodman asked this [in 1975](https://en.wikipedia.org/wiki/Pancake_sorting). William Gates and Christos Papadimitriou showed in 1979 that a little more than $\frac53n$ moves are enough. Since 2008 one knows that a little more than $\frac{18}{11}n$ are. The exact number is known only for small piles. We found it up to $n = 19$.

*Any few moves.* Suppose that some shuffles of $n$ things are allowed as moves, with their ways back, and that all shuffles can be made from them. How many moves does the worst shuffle need, if somebody chose the allowed ones as badly as possible? László Babai conjectured that the number is at most a fixed power of $n$. In December 2026 Matija Bucić, Fankang He and Filip Kučerák [announced a proof](https://hexagonmath.org/2612.04299v2). They write that most of it was found by a machine and that they have not yet checked all details. Which power is the right one is a further question.

:::answer 3
**What does the shape of a shuffle decide?** Give your answer for the last time. A good one names what depends on the shape alone, what needs more than the shape, and where the shape itself becomes doubtful.
:::

:::ours
**Our answer.** The shape of a shuffle is the list of the lengths of its rings. It decides everything that does not depend on the names or the places of the things: how many swaps one needs, how often one must repeat the shuffle until all is back, whether it is the double of another one. Two shuffles of the same shape are the same shuffle with other names.

It does not decide what depends on neighbours. The number of rungs of a ladder counts crossed pairs, and two single swaps can need one rung or many.

Some things do not even depend on the shape. Every shuffle, however large its rings, is done in two rounds, because a ring is a polygon that turns, and a turn is made of two mirrors. And two helpers who have never used the machine are always enough.

But the shape needs the things. If one sees only how shuffles combine, one can recognise the shape for every number of things but six. Six players and their six schedules are shuffled by the same group, and a swap of the ones is three swaps of the others. And if there are infinitely many things, shapes remain, but the difference between even and odd is gone.
:::

:::found
- The least number of rungs of a ladder is the number of crossed pairs
- A shuffle of $n$ things with $r$ rings needs exactly $n - r$ swaps, and a single ring of $n \ge 2$ things is made in $n^{n-2}$ ways by $n - 1$ swaps
- Two helpers can undo every exchange of minds, if no pair may swap twice
- Every shuffle can be done in two rounds of simultaneous swaps, for infinitely many things too
- For even $n$ there are $((n - 1)(n - 3) \cdots 1)^2$ shuffles with only even rings
- A shuffle of finitely many things is the double of another if and only if each even length occurs an even number of times among its rings
- Six players have six schedules, and a swap of two players makes three swaps of schedules
- For infinitely many things no sign can tell even shuffles from odd ones
:::
