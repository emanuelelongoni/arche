title: Nobody left over
question: When can everyone be matched?
design: matching-c
needs: finite sets, how to follow a proof; what a determinant and a group are, for two sections
colour: #a84300
form: chapters

# Dominoes
@ How does one show that something cannot be done?

A chessboard has $64$ squares, and a domino covers two neighbours. So $32$ dominoes cover the board, in very many ways. Now burn some of the squares. A domino must not lie on a burnt square, nor stick out over the edge. Can the rest still be covered?

:::piece board
:::

Take the first board, on which only two opposite corners are burnt. There are $62$ squares left, and $31$ dominoes should be enough. Try it for a while. You will find that the last two squares never lie side by side.

:::try corners
Is it bad luck, or is it impossible? A person who has failed a hundred times knows nothing yet. Find something that settles it.
+++ A hint
Every domino covers one white square and one black one.
+++ Ours
Opposite corners have the same colour. On this board they are both white. So $30$ white and $32$ black squares are left. Each domino takes one of each colour. After $30$ dominoes there is no white square any more, and two black ones are still bare.
:::

That was one look instead of a hundred attempts. The puzzle is in a book by the philosopher Max Black of 1946, and it has been a favourite ever since. A covering is easy to show to somebody. Here there is something just as easy to show when there is *no* covering.

Now the second board. Six squares are burnt, three of each colour, so $29$ white and $29$ black squares are left. Each square still has a neighbour to share a domino with.

:::try six
Can this board be covered? If not, what would you show to a friend who has no patience at all?
+++ A hint
Begin at the corner where it is tight. Which dominoes are possible at all there?
+++ Another hint
Look at the three white squares next to the upper left corner: the corner itself, the one diagonally below it, and the one two steps to the right of it. Which black squares do they touch?
+++ Ours
It cannot be covered. The three white squares have together only two black neighbours that are not burnt: the one to the right of the corner and the one below it. Each of the three needs a black square for itself alone. Three into two does not go.

This is what one shows: *three white squares, and all their neighbours*. The friend counts to three and to two.
:::

The two obstacles look different, but they are of one kind. On the first board, take all $32$ black squares together. They have only $30$ white neighbours. On the second, take three white squares, which have only two. In both cases there is a *group that has fewer candidates than members*.

## A good sign

Before looking for more obstacles, it is fair to ask how often one is lucky.

:::try gomory
Burn one white square and one black square, wherever you like, and nothing else. Can the rest be covered? Try a few, then find a reason that works for all of them at once.
+++ A hint
There is a round trip over the board that visits each square once and always goes from a square to a neighbour. Draw one: down the first column, and back in long bends.
+++ Another hint
Two burnt squares cut the round trip into two pieces, or into one if they are neighbours on it. What are the colours at the two ends of a piece?
+++ Ours
Yes, always. Go down the first column. Then come back up through the other seven, row by row, from left to right and from right to left. The last of the eight rows ends beside the first column again, and the trip closes. It visits all squares, and the colours alternate.

Burn a white square and a black one. The trip falls into two pieces (one of them may be empty, and then nothing is to be done there). A piece that is not empty begins next to one burnt square and ends next to the other. If the burnt square before it is white, it begins with black, and as the square after it is black, it ends with white. So it has as many white squares as black ones, and one covers it with dominoes from one end to the other.
:::

This proof is by Ralph Gomory. It hands you the covering. So we have met two kinds of things that end all discussion: a covering, and a group with too few candidates. One says "it can be done", the other "it cannot".

There is a third board. Eight squares are burnt, four of each colour, and no square of the rest has fewer than two neighbours. Try it. You will not get through, and you will not see why. Leave it for now, but do not forget it.

## Everything with two sides

Nothing here was about chessboards. There are white squares, and each has a list of black squares that it could go with. There are people, and each has a list of tasks that they can do. There are lectures and rooms, eggs and nests. On one side stand those who choose, on the other the candidates. We ask whether all can choose *at once, each a different one*. Such a choice is called a *matching* of those who choose.

:::try each
Two things are obviously necessary. Each person must know at least one candidate. And there must be at least as many candidates as people. Is that enough?
+++ Ours
No. Let three people know only the candidates $1$ and $2$, and let a fourth know $1$, $2$, $3$ and $4$. Each has a list, and there are four candidates for four people. But the first three have two candidates together.

So it is not enough to look at each person alone and at all together. The trouble can sit in any group in between.
:::

:::answer 0
**When can everyone be matched?** Write what you would answer today, even if it is only half of an answer.
:::

# Ask whoever is in the way
@ Is there always a reason?

For a set $S$ of people write $N(S)$ for all candidates whom at least one of them knows. A group $S$ with $|N(S)| < |S|$ prevents a matching. The third board has $28$ white squares, and nobody would like to test all groups of them. There are $2^{28}$, more than two hundred million.

And perhaps it would be of no use. Why should each failure have such a simple reason? It could be that no group is too large, and still the wishes are tangled in some other way so that it does not work out. Let us watch a failure from near.

:::piece ask
:::

Everybody here has chosen except one person. All candidates that this person knows are taken. The natural thing is to go to those who hold them and to ask: could you take another one? They may say yes, or they know only candidates who are taken as well. Then one asks the holders of those.

:::try chain
Suppose that the asking arrives at a candidate who is free. What does everybody do now? How many people have a candidate afterwards?
+++ Ours
Let the chain be: the person $a_0$ without a candidate names $b_1$, who is held by $a_1$, who names $b_2$, who is held by $a_2$, and so on, until $a_k$ names $b_{k+1}$, who is free. Then each moves on by one: $a_0$ takes $b_1$, $a_1$ takes $b_2$, and $a_k$ takes $b_{k+1}$. Nobody in the chain has lost a candidate, and $a_0$ has one now. So one more person is served.
:::

So a free candidate is good news, however far away. Now the bad case.

:::try deadend
Suppose that the asking ends without a free candidate. All who could be asked have been asked, and all whom they named are taken. Look at the crowd of those who were asked, with $a_0$. How many are they, and how many candidates do they know together?
+++ A hint
Each candidate who has been named has a holder. Was this holder asked?
+++ Another hint
Pair off the named candidates with their holders. Who in the crowd is left over?
+++ Ours
Let $S$ be the set of $a_0$ and all who were asked. Each candidate known to somebody in $S$ has been named. Each named candidate has a holder, and this holder was asked, so is in $S$. And each person in $S$ except $a_0$ was asked because they hold a named candidate. So the named candidates and the people of $S$ other than $a_0$ are paired off with each other. Hence
$$|N(S)| = |S| - 1 .$$
The crowd that was asked *is* the obstacle.
:::

This is the surprise. One was not looking for a reason. One was trying to help $a_0$ with all one's strength, and where this breaks down, the reason lies on the table.

:::law The theorem of Hall
Let finitely many people each have a list of candidates. All can choose at once, each a different candidate, exactly if no group has fewer candidates than members: $|N(S)| \ge |S|$ for each set $S$ of people.
:::

*Proof.* If all can choose, the members of $S$ have chosen $|S|$ different candidates from $N(S)$. For the other direction let no group be too large for its candidates. Take a choice for as many people as possible, and suppose that $a_0$ has nobody. Let $a_0$ ask. If the asking arrives at a free candidate, everybody on the way moves on by one, and one more person is served, which was impossible. (Nobody is asked twice. So each person who is asked remembers one person whose question led to them, and going back in this way one finds a chain in which nobody occurs twice.) The candidates who are held are finitely many. So if somebody with an endless list is asked, there is a free candidate at once. Otherwise there are finitely many people with finite lists, and the asking ends. So it ends in a group $S$ with $|N(S)| = |S| - 1$, and there is no such group. $\square$

Philip Hall published the theorem in 1935. Now go back to the third board.

:::piece hidden
:::

:::try work
One could test all groups, or one could let people ask. Estimate the work for $30$ people who know ten candidates each.
+++ Ours
There are $2^{30}$ groups, a little more than a thousand million.

The asking goes along the lines between people and candidates, and no line has to be used twice in one round, because a person who has been asked is not asked again. There are $300$ lines and $30$ people to be served. So one reads at most $9000$ entries in the lists, besides the little work of moving people on. This settles the matter, and at the end one holds either a matching or a group that prevents it.
:::

Notice what kind of theorem this is. To *find* the answer takes some work. To *check* it takes much less. Whoever says "it can be done" shows a matching, and one looks once at each pair. Whoever says "it cannot be done" shows a group, and one reads the lists of its members and counts. The theorem says that one of the two always has something to show.

:::try friends
Each of $n$ people has a list of candidates, and the lists are ordered by length: the first person knows at least one candidate, the second at least two, the $k$-th at least $k$. Can all choose?
+++ A hint
Do you need the theorem?
+++ Ours
Yes, and without the theorem. Let them choose in this order. When the $k$-th person comes, at most $k - 1$ candidates are taken, and they know at least $k$.

With the theorem: a group of $k$ people contains somebody whose number is at least $k$, and this person alone knows $k$ candidates.
:::

:::answer 1
**When can everyone be matched?** Has your answer changed?
:::

# Shuffled cards
@ When does one see at a glance that it works?

Shuffle a pack of $52$ cards and deal it into $13$ piles of four. Take one card from each pile, so that you hold an ace, a two, a three, and so on up to a king. The suits do not matter.

:::piece cards
:::

If one goes from pile to pile and takes what is still missing, one often gets stuck near the end. So does it depend on the shuffle?

:::try piles
Prove that it works for *every* shuffle.
+++ A hint
The piles choose, and the ranks are the candidates. What would a group of $k$ piles have to look like that prevents it?
+++ Another hint
How many cards lie in $k$ piles? How many cards of one rank are there in the whole pack?
+++ Ours
Take any $k$ piles. They hold $4k$ cards. Of each rank there are only four cards in the pack. So the $4k$ cards show at least $k$ different ranks. No group of piles has too few candidates, and by Hall's theorem all piles can choose at once.
:::

And then one can do it again. After one card has been taken from each pile, there are $13$ piles of three, and three cards of each rank. The same count works with $3$ in place of $4$. So *the whole pack falls into four hands from ace to king, with one card of each pile in each hand*. In the end the piles do not matter at all.

What was used is only this. The pack was cut into pieces of four in two ways, once by the piles and once by the ranks.

:::law Two cuttings
Let a finite set be cut into pieces of $m \ge 1$ elements, and then again, in another way, into pieces of $m$ elements. Then one can choose elements such that each piece of either kind contains exactly one of them. And the whole set falls into $m$ such choices.
:::

The proof is the one for the cards. Any $k$ pieces of the first kind contain $km$ elements, so they meet at least $k$ pieces of the second kind.

There is another way to say it, without pieces. *If each person knows at least $d$ candidates, and each candidate is known to at most $d$ people, with $d \ge 1$, then all people can choose at once.* From $k$ people come at least $dk$ lines, and at each candidate at most $d$ of them arrive. So there are at least $k$ candidates.

## The same count, elsewhere

:::try pins
Cut a sheet of paper into $n$ countries of the same area, in any shapes. Turn it over, and cut the back into $n$ countries of the same area too, quite different ones. Show that $n$ pins can be stuck through the sheet such that each country of the front and each country of the back is pierced exactly once.
+++ A hint
This time the countries of the front choose. When is a country of the back a candidate?
+++ Ours
A back country is a candidate for a front country if the two overlap in a part that has an area above $0$. Then a pin can go through both.

Take $k$ front countries. If the area of a country is $1$, they cover the area $k$. The back countries that overlap with them cover this area, except for parts of area $0$. So there are at least $k$ of them. By Hall's theorem each front country gets a back country of its own.
:::

:::try latin
In a *Latin square* of size $n$, each of $n$ symbols stands once in each row and once in each column. Somebody has filled the first two rows of a square of size five:
$$\begin{array}{ccccc} 1 & 2 & 3 & 4 & 5\\ 2 & 1 & 4 & 5 & 3 \end{array}$$
with no symbol twice in a row or a column. Can the third row always be written, for any such beginning? And the ones after it?
+++ A hint
The columns choose symbols. How many symbols are allowed in a column? In how many columns is a symbol allowed?
+++ Ours
Always. Suppose that $r < n$ rows are written. Each column has $n - r$ symbols that it does not contain. Each symbol stands in $r$ columns so far, once in each row, so it is missing in $n - r$ columns. So each column knows $n - r$ symbols, and each symbol is known to $n - r$ columns. All columns can choose at once, and this is the next row. So one never gets stuck between rows, whatever the first rows are.

Inside a row one can get stuck. Then the asking of the holders helps.
:::

Now to a place where nobody would expect cards. Let $G$ be a finite group and $H$ a subgroup. The *left cosets* $aH$ cut $G$ into pieces that have as many elements as $H$. The *right cosets* $Hb$ cut it as well, into pieces of the same size. In a group that is not commutative the two cuttings can be quite different.

:::try cosets
What does the law of the two cuttings say here? Look at the permutations of $\{1, 2, 3\}$, with the subgroup $H$ that consists of the identity and the exchange of $1$ and $2$.
+++ Ours
There is one list of elements $g_1, \dots, g_n$ that contains exactly one element of each left coset, and at the same time exactly one element of each right coset. So
$$G = g_1H \cup \dots \cup g_nH = Hg_1 \cup \dots \cup Hg_n .$$
In the example write $s$ for the exchange and $t$ for the rotation $1 \to 2 \to 3 \to 1$. The left cosets are $\{e, s\}$, $\{t, ts\}$, $\{t^2, t^2s\}$, and the right ones are $\{e, s\}$, $\{t, st\}$, $\{t^2, st^2\}$. As $st = t^2s$ and $st^2 = ts$, the two cuttings differ. But $e, t, t^2$ serves both.
:::

:::read R:dev.grp.cosets.transversals.coordinates | What does one gain by choosing a point in every coset?
What can be done with such a list, for one kind of cosets.
:::

## Hours in place of lines

Three people work at three machines. The table says how many hours each of them needs at each machine.
$$\begin{array}{c|ccc} & M_1 & M_2 & M_3\\ \hline \text{Ada} & 3 & 5 & 0\\ \text{Ben} & 4 & 1 & 3\\ \text{Cem} & 1 & 2 & 5 \end{array}$$
Each person has eight hours of work, and each machine is needed for eight hours. Nobody can work at two machines at once, and no machine can be used by two people at once. It is allowed to interrupt a job. *Can everything be done in eight hours?*

:::try hours
Find a timetable. Then prove that there is one for any number of people and machines, if all rows and all columns have the same sum.
+++ A hint
In eight hours nobody can have a break, and no machine either. So in the first hour all three must be at different machines, and with a job that is not $0$. Is that always possible?
+++ Another hint
Take $k$ rows. Their numbers have the sum $8k$. How many columns do they need, if no column has a sum above $8$?
+++ Another hint
Keep such a choice as long as you can. When does it have to be changed? What has become better then?
+++ Ours
A timetable, with the machines of Ada, Ben and Cem:
- one hour $M_1, M_2, M_3$
- two hours $M_1, M_3, M_2$
- four hours $M_2, M_1, M_3$
- one hour $M_2, M_3, M_1$

*In general.* Let all rows and columns have the sum $h$. If $h = 0$, there is nothing to do. So let $h > 0$. With $r$ rows and $c$ columns all hours together are $rh = ch$, so $r = c$, and as soon as every person is at a machine, every machine is in use. A person knows a machine if the number is not $0$. The numbers in $k$ rows have the sum $kh$, and they stand in the columns of the machines that these $k$ people know. Each column holds only $h$. So the people know at least $k$ machines, and all can be placed at once. Leave them there for $t$ hours, where $t$ is the smallest of the chosen numbers. Then all rows and columns have the sum $h - t$, no number is below $0$, and at least one more number has become $0$. With the new table one begins again. So after finitely many steps all numbers are $0$, and by then exactly $h$ hours have passed.
:::

The hours need not be whole. Divide the table by $8$. Then all rows and columns have the sum $1$, and the timetable says: *each table of numbers that are not negative, with the sum $1$ in each row and column, is a mixture of tables with a single $1$ in each row and column*. This is the theorem of Birkhoff. A question about work in a factory, a pack of cards, and cosets have turned out to be one count.

## Three cuttings

:::try three
Would it also work with three cuttings? Four points are to be cut into pairs in three ways. Can one choose two points such that each pair of each cutting contains exactly one of them?
+++ A hint
Four points can be cut into two pairs in exactly three ways.
+++ Ours
No. Cut $\{1, 2, 3, 4\}$ as $12 \mid 34$, as $13 \mid 24$ and as $14 \mid 23$. Any two points that you choose form a pair in one of the cuttings, and this pair then contains two of them.
:::

With two cuttings it always works, with three it can fail in the smallest example. Keep this in mind.

# The last rook
@ What if not everybody can have a place?

Often the honest answer is that not all can be served. Then one wants as many as possible, and one wants to know when to stop trying.

In chess a rook attacks along its row and its column. Put rooks on a board so that none attacks another, and none stands on a burnt square. Each rook uses up a row and a column. So this is a matching again. The rows choose columns, and the good squares say who knows whom.

:::piece rooks
:::

:::try stuck
On the first board you can put down rooks so that no further one can be added, although more would be possible. Find such a position. What does it teach?
+++ Ours
On the board of two rows and two columns with the lower right square burnt, put a rook into the upper left square. It attacks everything that is left. But two rooks can stand, upper right and lower left.

"I cannot add one" is a statement about my position. "Nobody can do better" is a statement about the board. It needs another kind of reason.
:::

Such a reason can be drawn. Take a few lines, rows or columns, *that together contain all good squares*. Each rook stands on one of these lines, and no line holds two. So there are never more rooks than such lines.

:::try hundred
On a board with $100$ rows and $100$ columns a block of $51$ rows and $50$ columns in one corner is burnt. How many rooks can stand? Then one burnt square is repaired, any one. How many now?
+++ A hint
Which lines contain all good squares?
+++ Ours
All good squares lie in the $49$ whole rows or in the $50$ whole columns. These are $99$ lines, so at most $99$ rooks can stand. And $99$ can: put $49$ rooks into the whole rows, in columns that are damaged, and $50$ into the whole columns, in rows that are damaged.

After the repair $100$ are possible. One rook goes on the repaired square. The other $50$ damaged rows get the $50$ whole columns. The $49$ whole rows get the $49$ damaged columns that are left. So a single square out of $2550$ decides.
:::

:::law The theorem of König
On a finite board with burnt squares, the largest number of rooks that do not attack each other is equal to the smallest number of lines that contain all good squares.
:::

Dénes König proved it in 1931. We have seen that there cannot be more rooks than lines. So we need, for a smallest set of lines, a rook for each of them.

:::try konig
Let a smallest set of lines consist of the rows in $R$ and the columns in $C$. Try to put a rook into each row of $R$ outside of $C$, and into each column of $C$ outside of $R$. Why is that enough? And why is it possible?
+++ A hint
Let the rows of $R$ choose among the columns outside of $C$. Suppose that $k$ of these rows know fewer than $k$ such columns.
+++ Another hint
Then exchange these $k$ rows for the columns that they know. Do the new lines still contain all good squares?
+++ Ours
*Enough:* the rooks of the first kind stand in rows of $R$ and columns outside of $C$. Those of the second kind stand in rows outside of $R$ and columns of $C$. So no rook of one kind attacks one of the other, and there are $|R| + |C|$ of them.

*Possible:* suppose that $k$ rows of $R$ have good squares in fewer than $k$ columns outside of $C$. Take these rows away from the lines, and take those columns instead. Each good square in one of the $k$ rows lies in a column of $C$ or in one of the new columns. So all good squares are still contained, with fewer lines. But the set was a smallest one. So there is no such group of rows, and by Hall's theorem all rows of $R$ can be served. For the columns of $C$ exchange the words "row" and "column".
:::

The obstacle has changed its part. Before, a group with too few candidates was the end of the matter. Here it is an *improvement*, and as one started from the best, there is none.

:::try block
When can $n$ rooks *not* stand on a board with $n$ rows and $n$ columns? Say it with one burnt block, that is, with $r$ rows and $s$ columns in which all $rs$ common squares are burnt. The rows and columns need not lie next to each other.
+++ Ours
Exactly if there is a burnt block with $r + s = n + 1$.

If $n$ rooks cannot stand, then $n - 1$ lines contain all good squares, say $p$ rows and $q$ columns with $p + q = n - 1$. (If fewer are enough, add some.) The other $n - p$ rows and $n - q$ columns meet only in burnt squares, and $(n - p) + (n - q) = n + 1$.

If there is such a block, its $r$ rows know at most the $n - s = r - 1$ other columns. That is a group with too few candidates.
:::

## A row of numbers that must be zero

Write numbers on the good squares and $0$ on the burnt ones. This gives a table with $n$ rows and $n$ columns, and it has a determinant. The determinant is a sum. Each term is a product of $n$ numbers, one from each row and one from each column, with a sign. If a term is not $0$, all its numbers stand on good squares. In other words, *each term that is not $0$ belongs to $n$ squares on which rooks can stand*.

:::try det
What do you know of the determinant of a table with a block of zeros of $r$ rows and $s$ columns, if $r + s > n$?
+++ Ours
It is $0$, whatever the other numbers are. In such a block $n$ rooks cannot avoid the zeros, so each term contains a factor $0$. For example, a table of five rows and columns with a block of $3 \times 3$ zeros has determinant $0$. One need not calculate anything.
:::

:::read R:dev.lin.det.unique.twenty-seven-terms | Why are all volumes multiples of one?
Where the sum over all these products comes from.
:::

This can be turned round, and then it becomes strange. Throw random numbers on the good squares and calculate the determinant. *If it is not $0$, then $n$ rooks can stand.* For at least one term is not $0$, and it stands on good squares. A determinant is calculated quickly, also for a thousand rows, by adding multiples of rows to others. So one learns that everybody can be matched, *and nobody has seen a single pair*. Try it with the rooks.

:::try blind
And if the determinant is $0$? Calculate with remainders modulo a prime $p$, and throw the number for each good square by chance, all $p$ remainders being equally likely, $0$ too, and each throw independent of the others. Show: if $n$ rooks can stand, the determinant is $0$ with a chance of at most $\frac np$.
+++ A hint
Put a variable $x_{ij}$ on each good square. Why is the determinant then not the polynomial $0$? What is its degree?
+++ Another hint
Show by induction on the number of variables: a polynomial of degree $d$, not the polynomial $0$, becomes $0$ with a chance of at most $\frac dp$. Write it as $x^k g + \dots$ with the highest power of one variable $x$.
+++ Ours
Let $n$ rooks stand somewhere. Put $1$ on their squares and $0$ on all others. The determinant is then $1$ or $-1$. So the polynomial is not $0$. All its terms have degree $n$.

Now let $f$ be any polynomial that is not $0$, of degree at most $d$. With no variable at all, $f$ is a number other than $0$. Otherwise write $f = x^k g + (\text{lower powers of } x)$, where $g \ne 0$ does not contain $x$. Its degree is at most $d - k$. Throw the other variables first. With a chance of at most $\frac{d-k}p$ the value of $g$ is $0$. If it is not, then $f$ has become a polynomial in $x$ of degree $k$, which has at most $k$ zeros among the $p$ remainders. (Each zero $a$ splits off a factor $x - a$, as with ordinary numbers, and in the remainders of a prime a product is $0$ only if one of its factors is.) So the last throw makes it $0$ with a chance of at most $\frac kp$. Together this is at most $\frac dp$.

With $n = 1000$ and a prime near a thousand million, a wrong $0$ comes less often than once in a hundred thousand times. And if $n$ rooks can stand, two independent throws both give $0$ less often than once in a hundred thousand million times.
:::

A throw can err only in one direction. A number other than $0$ is a proof. A $0$ proves nothing. It says only this: if $n$ rooks can stand after all, something has happened that is rare when $p$ is much larger than $n$. Then one throws again.

## Chains

Some things can be compared, and others cannot. A box fits into another one, or neither fits into the other. A task has to be done before another, or the two are independent. Let $P$ be a finite set with such an order: if $x < y$ and $y < z$, then $x < z$, and never $x < x$. A *chain* is a set in which any two elements are comparable. An *antichain* is one in which no two are.

Boxes that fit into each other can be stored as one. So one wants to cut $P$ into few chains. If there is an antichain with seven boxes, one needs at least seven chains, since no chain holds two of them.

:::try dilworth
Show that this is the only obstacle: if the largest antichain has $w$ elements, then $P$ can be cut into $w$ chains. Use rooks.
+++ A hint
Take a board with a row and a column for each element of $P$. The square in row $x$ and column $y$ is good if $x < y$. What do $k$ rooks mean for chains?
+++ Another hint
A rook on $(x, y)$ says: $y$ comes directly after $x$ in its chain. How many chains are there with $k$ rooks? And what do $k$ lines say about the elements on whose row and column no line lies?
+++ Ours
Let $P$ have $n$ elements. Take a largest set of rooks, $k$ of them. By König's theorem there are $k$ lines that contain all good squares.

*Chains.* A rook on $(x, y)$ joins $x$ to $y$. Each element has at most one successor and at most one predecessor, and as one always goes up, one never comes back. So $P$ falls into chains. Without rooks there are $n$ of them, and each rook joins two. So there are $n - k$ chains.

*An antichain.* The $k$ lines belong to at most $k$ elements. At least $n - k$ elements have a line neither on their row nor on their column. If two of them had $x < y$, the square $(x, y)$ would be good and on no line. So no two of them are comparable.

An antichain has at most one element in each chain. So this one has exactly $n - k$ elements, and it is a largest one. The numbers agree.
:::

:::law The theorem of Dilworth
In a finite ordered set, the smallest number of chains into which it can be cut is equal to the size of a largest antichain.
:::

:::try queue
Ten people of different heights stand in a row. Show that four of them, from left to right and perhaps with others in between, become taller and taller, or four become smaller and smaller.
+++ A hint
Say $x < y$ if $x$ stands further to the left *and* is smaller.
+++ Ours
With this order a chain is a set of people who grow from left to right. In an antichain they become smaller from left to right. If there is no chain of four, each chain has at most three people, so one needs at least four chains for ten people. By Dilworth's theorem there is an antichain of four.
:::

:::answer 2
**When can everyone be matched?** And if they cannot, what is the best that one can say?
:::

# A coin on the board
@ Somebody has made more pairs than I. Where can I do better?

Let us play. You put a coin on a square. Then we take turns, and I begin. A move takes the coin to a neighbouring square on which it has not been before. Whoever cannot move has lost.

:::piece coin
:::

:::try play
On the board with two rows and three columns I win, wherever you begin. How do I do it? On the board with three rows and three columns you can win. Where do you have to begin?
+++ A hint
Lay dominoes on the board with two rows.
+++ Ours
I lay three dominoes on the board of six squares, in my head. Wherever you put the coin, I move it to the other half of the domino. You must leave the domino, and you come to one that is still untouched. So I always have an answer, and it is you who gets stuck.

On nine squares four dominoes leave one square bare. Begin there. Wherever I go, I enter a domino, and you go to its other half. The bare square can be a corner or the middle. If you begin beside a corner, I win. Four dominoes can cover everything except one corner, I follow them, and each of your moves leads to a square that they cover.
:::

It looks as if the number of squares decides, even for me and odd for you. But a chessboard without two opposite corners has $62$ squares, and there you can win.

:::law The game with the coin
Let any finite set of points be given, at least one, and let some of them be joined by lines. You put the coin on a point, and I make the first move. I can always win if the points can be matched completely along the lines. If they cannot, you can win.
:::

The first half has been shown: I move to the partner. In the second half *you* need a plan, although no complete matching exists.

:::try second
Take a matching with as many pairs as possible. Some points are left over. Begin on one of them, and always answer with the partner. Can it happen that I move to a point that has no partner?
+++ A hint
Write down the way of the coin until then. Which of its lines belong to your matching?
+++ Another hint
It begins and ends with a line that does not. What if you exchange them along the way?
+++ Ours
No. Suppose that I reach another point without a partner. The way of the coin began at a point without a partner. My moves go along lines that are not in the matching, yours along lines that are. The way begins with a move of mine and ends with one, so it has one more line outside the matching than in it. Take the lines of my moves in place of yours. Then all points on the way are matched, also the two ends, and there is one more pair than before. But there were as many as possible.

So wherever I go, there is a partner. And it has not been visited, because apart from the beginning the coin has visited whole pairs only. You always have an answer.
:::

A way that leads from a point without a partner to *another* point without a partner, visits no point twice, and has lines that are by turns outside and inside of the matching, is called an *improving path*. It is the same thing as the chain of people who move on by one. But now nobody has asked whether there are two sides.

## Two answers on top of each other

When a matching has an improving path, it is not the largest. Is the opposite true? If there is a larger matching somewhere, perhaps a completely different one, must mine have an improving path? The larger one is unknown. But it exists, and one can lay it over mine.

:::piece overlay
:::

:::try pieces
Colour the lines of my matching black and those of the other one red. A line that both have is one line, and it is left alone, though you see it in both colours side by side. What can a connected piece of this picture look like?
+++ A hint
How many lines can meet in one point?
+++ Ours
At most one black and one red line meet in a point. So each piece is a path or a closed loop, on which the colours alternate. A loop has as many black lines as red ones, so it has an even number of points. A path has equally many of both, or one more of one colour.
:::

:::try berge
The red matching has more lines than the black one. Prove that there is an improving path for black.
+++ Ours
Count piece by piece. Common lines and loops are as many for black as for red. As red has more lines in total, red is ahead on some piece. This must be a path that begins and ends with red lines. Its two ends have no black line at all, since such a line would belong to the same piece. So it is an improving path for black.
:::

:::law The theorem of Berge
A matching in a finite set of points with lines is a largest one exactly if it has no improving path.
:::

A comparison of two whole things has given a step at one place. That is worth remembering: *if you want to know how to get from what you have to something better, lay the better one over it, even if you do not know it.*

:::try unique
Between two finite sides, with at least one person, all are matched. Each person knows at least two candidates. Show that there is a second way to match everybody.
+++ A hint
Start with a person and go to a candidate that is not their own. Go on to the holder. When does this end?
+++ Ours
From a person go to a candidate other than their own, then to the holder of this candidate, then again to a candidate other than the holder's own, and so on. Everybody knows two, so one never has to stop, and as there are finitely many, one comes to a person who has been there before. Stop at the first one. From this person round to the same person there is a loop that meets nobody else twice, on which every second line belongs to the matching. Exchange the lines along the loop. Everybody is still matched, and those on the loop differently.

So if there is *only one* way to match everybody, somebody had no choice at all.
:::

:::try treeonce
A net of finitely many points, joined by lines, is called a tree if it hangs together and contains no loop. Show that there is at most one way to match all points of a tree.
+++ Ours
Lay two such ways over each other. Each point has a black line and a red one, or a common line. So there are no paths with ends, only common lines and loops. A tree has no loops. So all lines are common, and the two ways are the same.
:::

# One crowd
@ What if there are no two sides?

People who choose tasks, white squares that choose black ones, rows that choose columns: always there were two sides. Now there is one crowd. Some of its members know each other, and all are to go home in pairs of acquaintances.

:::try triangles
Six people sit at two tables with three each, and only those at one table know each other. Test the condition of Hall: does any group know fewer people together than it has members? Can they form pairs?
+++ Ours
At one table, a group of one knows two people. Two people know all three, since each of them knows the other. Three know three. So no group at one table is too large, and for groups at both tables one adds. But no table with three people can be cut into pairs.
:::

So Hall's condition is not enough any more. It is instructive to see what it still gives.

:::try permutation
Let everybody in a crowd appear twice, once on the left as somebody who chooses and once on the right as a candidate. What does Hall's condition give? When can one make pairs out of it?
+++ A hint
If Ann chooses Bo, Bo may choose somebody else.
+++ Ours
It gives different choices for all. So each person chooses an acquaintance, and each is chosen once. That is a permutation of the crowd that moves everybody to an acquaintance. It falls into rounds: Ann chooses Bo, Bo chooses Cem, and so on back to Ann. A round of two is a pair. A round with an even number of people can be cut into pairs, first with second, third with fourth. Only a round with an odd number resists. That does not yet mean that the crowd cannot be paired, for another permutation may do better: two rounds of three can perhaps be replaced by three pairs. *A crowd can be paired exactly if some permutation of this kind has only even rounds*, since pairs are such rounds themselves. Between two sides all rounds are even.
:::

:::read R:dev.grp.permutations.cycle-decomposition.eight-shuffles | How is a permutation cut into cycles?
More on the rounds of a permutation.
:::

Here is a crowd in which everybody knows exactly three people. Between two sides this would be enough, by the count of the cards.

:::piece crowd
:::

:::try sixteen
Can these $16$ people form eight pairs? Find something that you could show to somebody.
+++ A hint
Send the person in the middle home.
+++ Ours
No. Without the person in the middle there are three separate groups with five people. Five is odd, so in each group somebody finds no partner inside. These three could only go with the person in the middle, who can take one. So at least two stay alone.
:::

Now you know the obstacle for one crowd. Send $s$ people home. The others fall into pieces that do not know each other. Each piece with an odd number of people needs one of the $s$ for itself. So if there are *more than $s$ odd pieces*, not all can be paired.

:::law The theorem of Tutte
A finite crowd can be cut into pairs of acquaintances exactly if for each set $S$ of people, also the empty one, the crowd without $S$ has at most $|S|$ odd pieces.
:::

So once more there is always something to show. William Tutte published this in 1947. The proof that we give is not his, and it is a lovely use of laying two answers over each other.

:::try add
Suppose that no set $S$ leaves too many odd pieces, and that still not all can be paired. Make people acquainted, one new pair after the other, as long as the crowd still cannot be cut into pairs. Why does the condition on odd pieces survive? Why does this come to an end?
+++ A hint
A new acquaintance can join two pieces. What happens to the number of odd ones?
+++ Ours
A new line between people who are not in $S$ joins at most two pieces. Even and even gives even, even and odd gives odd, odd and odd gives even. So the number of odd pieces never grows, and the condition survives.

With $S$ empty the condition says that the crowd has no odd piece. So the number of people is even. If everybody knew everybody, they could be paired. So one stops before.
:::

Now we have a crowd that cannot be paired, but *each* new acquaintance would make it possible. Let $S$ be the set of those who know everybody.

:::try cliques
Suppose that in each piece of the crowd without $S$ everybody knows everybody. Show that then the crowd can be paired after all.
+++ Ours
Make pairs inside each piece. In each odd piece one person is left. There are at most $|S|$ odd pieces, and the members of $S$ know everybody, so each of those left takes somebody from $S$. The rest of $S$ know each other. Their number is even, because the whole crowd is even and all others are paired. So they form pairs too.
:::

So in some piece there are two people who do not know each other. On a shortest way from one to the other inside the piece, take the first three people $x$, $y$, $z$. Then $x$ knows $y$ and $y$ knows $z$, but $x$ does not know $z$. And $y$ is not in $S$, so there is somebody, $w$, whom $y$ does not know. Now comes the overlay.

If $x$ and $z$ were acquainted, all could be paired. Call this pairing red. It uses the pair $xz$, or it would have been possible before. If $y$ and $w$ were acquainted, all could be paired too. Call this one black. It uses $yw$. Lay red over black. As both serve everybody, there are only common pairs and loops with an even number of points.

:::try overlaid
Find a pairing of everybody that uses neither $xz$ nor $yw$. There are two cases: the lines $xz$ and $yw$ lie on different loops, or on the same.
+++ A hint
If they lie on different loops, one can choose for each loop which colour one wants.
+++ Another hint
If they lie on the same loop, start at $y$, go first along $yw$, and go on until you come to $x$ or to $z$ for the first time. Then use that $y$ knows both.
+++ Ours
*Different loops.* On the loop with $xz$ take the black lines, and everywhere else the red ones. The line $xz$ is red, so it is not used. The line $yw$ is black and lies on another loop, so it is not used either. Everybody is served, and only by people whom they knew before $x$ met $z$ or $y$ met $w$.

*The same loop.* From $y$ go along $yw$, and on along the loop until you meet $x$ or $z$ for the first time. Say it is $x$. (For $z$ exchange the names.) The line on which you arrive is not $xz$, as you have not been at $z$. The only red line at $x$ is $xz$, so you arrive on a black line. The way from $y$ to $x$ therefore begins and ends with black. So the points strictly between $y$ and $x$ are paired by the red lines of the way. Join $y$ with $x$, who know each other. The rest of the loop, from $x$ over $z$ back to $y$, begins and ends with red. So its points other than $x$ and $y$ are paired by its black lines. Outside of this loop take red. Again neither $xz$ nor $yw$ is used.
:::

So the enlarged crowd, at which we stopped, can be paired with the acquaintances that it has. But we stopped at a crowd that cannot be paired. So this is impossible. This proves Tutte's theorem. $\square$

## Pairs of triangles

The condition of Tutte speaks about all sets $S$. With $n$ points there are $2^n$ of them, and soon nobody can test them all. But sometimes one count does it at a stroke, as with the cards. A *bridge* is a line without which its two ends can no longer reach each other. In the crowd of $16$ the three lines in the middle are bridges.

:::try petersen
Everybody in a crowd knows exactly three others, and there is no bridge. Show that all can be paired.
+++ A hint
Send $S$ home, and let $K$ be an odd piece of the rest. How many lines go from $K$ to $S$? Is the number odd or even?
+++ Another hint
Can it be $1$? How many lines can arrive in $S$ altogether?
+++ Ours
Add up the acquaintances of all in $K$. That is $3|K|$, an odd number. Lines inside $K$ are counted twice in it. So the number of lines from $K$ to $S$ is odd. If it were $1$, this line would be a bridge. So there are at least three. Each member of $S$ receives at most three lines. So the number of odd pieces is at most $\frac{3|S|}3 = |S|$, and Tutte's condition holds.
:::

This was found by Julius Petersen in 1891, long before Tutte. It has a consequence that one can take in the hand. The surface of an icosahedron consists of $20$ triangles. Can they be put into pairs of neighbours, so that ten pieces of paper with four sides cover the solid?

:::piece solid
:::

Each triangle has three neighbours. So one only has to know that there is no bridge. And this has nothing to do with the icosahedron.

:::try surface
A closed surface is made of finitely many triangles. Each triangle has three different corners, no two triangles have the same three corners, and each side belongs to exactly two triangles. Show that the triangles can be put into pairs of neighbours, however large and crooked the surface is.
+++ A hint
Suppose that a part $K$ of the triangles hangs together with the others only along one side $uv$. Go to the corner $u$ and count sides of triangles in $K$ there.
+++ Ours
Two triangles have at most one side in common, or they would have the same corners. So each triangle has three different neighbours. We have to show that there is no bridge.

Suppose that there is one, the side $uv$, and let $K$ be all triangles on one side of the bridge. Count the pairs of a triangle in $K$ with the corner $u$ and one of its two sides at $u$. The number is even, two for each triangle. Now count it by sides. The side $uv$ belongs to one triangle in $K$. Each other side at $u$ belongs to two triangles, and both are in $K$ or none is, since $uv$ is the only connection between $K$ and the rest. So the number is odd. Both cannot be. So there is no bridge, and Petersen's theorem gives the pairs.
:::

So on every such surface, one can take away one side in each pair and keep a net of faces with four corners.

# Where the reason ends
@ What if there are endlessly many, or three sides?

Always there was something to show. If not all could be matched, there was a group with too few candidates, or too few lines on a board, or people whose departure leaves too many odd pieces. It is time to look for the place where this stops.

## Endless lists

:::try endless
The people $0, 1, 2, 3, \dots$ want to choose. Person $0$ knows the candidates $1, 2, 3, \dots$ And each person $i \ge 1$ knows only the candidate $i$. Is there a group with too few candidates? Can all choose? What becomes of the asking?
+++ Ours
A finite group without person $0$ knows exactly as many candidates as it has members. With person $0$ it knows infinitely many. So no group is too large. But all people from $1$ on must take the only candidate they know, and nothing is left for person $0$.

Let person $0$ ask. The holder of $1$ knows nobody else, nor does the holder of $2$, and so on. The asking never meets a free candidate, and it never ends. In the proof of Hall's theorem somebody with an endless list always knew a free candidate, because only finitely many candidates were held. Here all candidates on the endless list of person $0$ are held. There it breaks.
:::

It is not the number of people that is to blame. It is the endless list of one of them.

:::try konigslemma
The people $0, 1, 2, \dots$ each have a *finite* list, and no finite group has fewer candidates than members. Show that all can choose at once.
+++ A hint
For each $n$ the people $0$ to $n$ can choose. Take such a choice for each $n$. These choices need not fit together. What does person $0$ do in them?
+++ Ours
For each $n$ let $f_n$ be a choice for the people $0$ to $n$. It exists by Hall's theorem. Person $0$ has finitely many candidates, so one of them, $c_0$, is taken by person $0$ in infinitely many of the $f_n$. Keep only these. Person $1$ has finitely many candidates too, so in infinitely many of those that are left person $1$ takes the same one, $c_1$. Go on in this way.

Let person $i$ take $c_i$. Two people $i$ and $j$ never get the same, because there is an $f_n$ in which both take exactly these, and there they are different.
:::

So for people $0, 1, 2, \dots$ with finite lists the reason is still there, and it is even a finite one. If they cannot all choose, some finite group shows it. But the asking need not find it, and it need not end. Let each person $i \ge 1$ know $i$ and $i + 1$ and hold $i$, and let person $0$ know only $1$. If person $0$ asks, then $1$ is asked, then $2$, and so on for ever, and no free candidate appears. Still all can choose: each takes $i + 1$.

:::try dancers
Two endless rows of dancers, $a_0, a_1, a_2, \dots$ and $b_0, b_1, b_2, \dots$ In the first dance $a_n$ dances with $b_{n+1}$, so $b_0$ sits. In the second $b_n$ dances with $a_{n+1}$, so $a_0$ sits. In the third only those may dance together who have done so before. Can everybody dance?

Then in general: $A$ and $B$ are any two sets. One matching serves all of $A$, another serves all of $B$. Is there one that serves everybody, out of the lines of these two?
+++ A hint
Lay the two over each other.
+++ Another hint
On a piece that begins with somebody in $A$ who sits in the second dance, which dance serves everybody?
+++ Ours
Let the third dance take $a_nb_{n+1}$ and $b_na_{n+1}$ for all even $n$. It serves everybody.

*In general,* lay the first matching (it serves all of $A$) over the second (it serves all of $B$), and look at one piece. If the second leaves out somebody of $A$ there, start with them. Go from $A$ along a line of the first to $B$, from there along a line of the second to $A$, and so on. This never stops, since nobody in $A$ is left out by the first and nobody in $B$ by the second. So this is the whole piece, and the first matching serves everybody in it. If the first leaves out somebody of $B$, the second serves everybody, for the same reason. If neither happens, both do. Choose for each piece a matching that serves it.
:::

Read the lines as maps. The first matching sends each element of $A$ to an element of $B$, different ones to different ones, and the second does the same from $B$ to $A$. The result is a pairing of all of $A$ with all of $B$. So *if each of two sets fits into the other, they have the same size*, however endless they are. This is the theorem of Cantor, Schröder and Bernstein, and it is again two matchings on top of each other.

## Three sides

Now let each group consist of a pilot, a plane and a route, and let a list say which triples are possible. Can all pilots, all planes and all routes be used, each exactly once?

One can write down necessary conditions as before. But the three ways to cut four points into pairs have already shown that even the most even distribution is no guarantee. *On trust:* Richard Karp showed in 1972 that this question belongs to a large family of problems of which none has a quick procedure, or all have. No quick one is known. Of course one can try all plans, but their number grows enormously with the length of the list. Sometimes a *no* is easy to show, for example if some pilot stands in no triple. But nobody knows a kind of obstacle that is there whenever it fails, that is not much longer than the list, and that can be checked quickly. ("Quickly" means that the work stays below a fixed power of the length of the list.) If a friend says "there is no such plan", they may be right, and still have nothing to show you that you could check in your lifetime.

The step from two to three looks small. Between two sides, and in one crowd, both answers have a witness that is quickly checked. For three sides we know this only of a *yes*.

## Four problems

The people who choose are not named in these problems, and neither are the candidates. To find them is the problem.

:::try tournament
$2n$ teams play a tournament for $2n - 1$ days. On each day everybody plays one game, and in the end each team has played against each other team once. No game is a draw. Can one always name for each day one team that won on this day, and never the same team twice?
+++ A hint
The days choose. The candidates of a day are its $n$ winners.
+++ Another hint
Suppose that a set of days has fewer winners than days. Then there is a team that has lost on all of them.
+++ Ours
Yes. Let $S$ be a set of days. If each of the $2n$ teams has won on at least one day of $S$, there are $2n$ candidates, more than there are days. Otherwise there is a team $t$ that has lost on each day of $S$. It lost to a different team each time, as it meets each team only once. All these have won on a day of $S$. So there are at least $|S|$ candidates. By Hall's theorem all days can choose.

It is the loser who counts the winners.
:::

:::try trick
A magic trick. A spectator chooses five cards out of a pack. The assistant looks at them, puts one of them away, and lays the other four in a row. The magician comes in, sees the row, and names the fifth card. The backs of the cards and the hands of the assistant give no sign. For how large a pack of different cards can this work?
+++ A hint
The sets of five cards choose. What does each of them choose?
+++ Another hint
In how many ways can the assistant answer a given set of five? To how many sets of five does a given row of four belong?
+++ Ours
Up to $124$ cards, and not with more.

The assistant assigns to each set of five a row of four of its cards. The magician can name the fifth exactly if different sets get different rows. Let the pack have $N$ cards. A set of five allows $5 \cdot 4 \cdot 3 \cdot 2 = 120$ rows. A row of four belongs to $N - 4$ sets of five. If $N - 4 \le 120$, each set knows at least as many rows as sets know a row, and by the count of the cards all sets can choose at once.

If $N - 4 > 120$, count the lines between sets and rows. There are $120$ for each set, and $N - 4$ for each row. So there are more sets than rows, and it cannot work.

With an ordinary pack of $52$ the assistant has much freedom, and one can agree on a rule that can be learned. For $124$ cards the theorem only says that there is an agreement. A good one has been found, too.
:::

:::try middle
From a set of $n$ elements choose as many subsets as you can, such that none of them contains another. Show that there are never more than there are subsets with $\lfloor \frac n2 \rfloor$ elements.
+++ A hint
All subsets of one size form such a family. By Dilworth it would be enough to cut all $2^n$ subsets into as many chains as there are subsets of the middle size.
+++ Another hint
Build the chains from size to size. Let each set with $k$ elements choose a set with $k + 1$ elements that contains it. For which $k$ can all choose at once?
+++ Ours
A set with $k$ elements lies in $n - k$ sets with $k + 1$ elements. A set with $k + 1$ elements contains $k + 1$ sets with $k$ elements. If $k + 1 \le n - k$, that is, if $2k + 1 \le n$, all sets with $k$ elements can choose different sets above them. If $2k + 1 \ge n$, the count works downwards: all sets with $k + 1$ elements can choose different sets with $k$ elements inside them.

Let $m = \lceil \frac n2 \rceil$. For $k < m$ we have $2k + 1 \le n$. So let each set with $k < m$ elements choose one with $k + 1$ elements above it, and join the two. For $k \ge m$ we have $2k + 1 \ge n$. So let each set with $k + 1 > m$ elements choose one with $k$ elements inside it, and join the two. Between any two neighbouring sizes only one of the two rules is used, and no two sets choose the same one. So all subsets fall into chains. In each chain one comes to the size $m$, from below going up and from above going down. There are as many chains as subsets of this size, and that is the same number as for $\lfloor \frac n2 \rfloor$. A family without containment has at most one set from each chain.
:::

:::try trees
A finite tree is given. Show that its points can be matched completely along its lines exactly if the removal of *each* single point leaves exactly one odd piece.
+++ A hint
In one direction: in which piece does the partner of the removed point lie?
+++ Another hint
In the other: let each point $v$ name its neighbour in the one odd piece. Whom does this neighbour name?
+++ Ours
Let all be matched, and remove $v$. The piece with its partner lacks a partner for one point, so it is odd. In all other pieces the points are matched among themselves, so they are even.

Now let each removal leave exactly one odd piece. Then the total number of points is even, the point itself together with one odd number and some even ones. Let $w$ be the neighbour of $v$ in the odd piece. Cut only the line $vw$. The tree falls into two sides. The side of $w$ is the odd piece, so the side of $v$ is odd too, as the total is even. If one removes $w$, the side of $v$ is one of the pieces, and it is odd. So $w$ names $v$. All points name each other in pairs, and that is the matching.

In Tutte's theorem one has to test all sets $S$. For a tree single points are enough, if one asks for *exactly* one odd piece. (A tree with a single point leaves none, and it cannot be matched.)
:::

## Still open

- In a Latin square the cells are cut in three ways, by rows, by columns and by symbols. Can one choose $n$ cells with one from each row, one from each column and one of each symbol? For $n = 2$ this is impossible. Herbert Ryser conjectured in 1967 that it is always possible if $n$ is odd. We know of no proof.
- Petersen's theorem gives one complete matching, if everybody knows three others and there is no bridge. Claude Berge and Ray Fulkerson conjectured that there are always six complete matchings that together use each line exactly twice, where the same matching may be taken more than once. We know of no proof and no counterexample.

:::found
- Hall's theorem, and the asking that finds a matching or the obstacle
- the count that settles it at a glance, for cards, countries, Latin squares, cosets and timetables
- König's theorem on rooks and lines, with determinants, and Dilworth's theorem on chains
- the game with the coin, improving paths, and two matchings laid over each other
- Tutte's theorem for one crowd, and pairs of triangles on every closed surface
- what fails with endless lists, and what nobody knows for three sides
:::

:::answer 3
**When can everyone be matched?** What would you say to somebody who only has a minute?
:::

:::ours
Between two sides, exactly when no group has fewer candidates than members. In one crowd, exactly when no set of $s$ people leaves more than $s$ odd pieces behind. So whenever it is impossible, there is a reason, and once it is found, anybody can check it quickly. This holds for finitely many people. If endlessly many people $0, 1, 2, \dots$ choose, and each has a finite list, a finite group with too few candidates is still the only thing that can prevent it.

Among finitely many people between two sides, one finds out by trying to help the one who is left over. Either everybody on the way moves on by one, or those who were asked are the obstacle. And if somebody else has done better, one lays their answer over one's own, and sees where to improve.

With endlessly many people the asking may never end, and an endless list can prevent everything without a reason of this kind. With three sides nobody knows a reason that is always there and quickly checked.
:::
