title: Half of yours
question: Does sharing make all equal?
design: chains
needs: matrices, eigenvalues of a symmetric matrix, a mean value of chances
colour: #7f1d4f
form: chapters

# Two glasses at a time
@ Can one make them all equal?

Some equal glasses stand on a table, and there is water in them. One move is allowed: *take two glasses and share.* Pour between them until both hold the same. Then take two glasses again.

:::piece glasses
:::

Try it with three glasses, and then with four.

With two glasses one move is enough. With more of them one makes some equal and spoils others.

:::answer 0
Whoever has more gives to whoever has less, again and again. **Does sharing make all equal?** Exactly equal, or only nearly? And if so, how soon?
:::

Begin with one full glass and the others empty.

:::try three
Four glasses can be made exactly equal. How many moves do you need? And can it be done with three glasses?
+++ A hint
For three glasses write the amounts as fractions of the full glass. Which fractions can occur?
+++ Another hint
What does a move do to the denominators?
+++ Ours
*Four glasses.* Share the full glass with an empty one. This gives two halves. Share each of them with one of the other empty glasses. Three moves, and each glass holds $\frac14$.

*Three glasses.* All amounts are $0$ or $1$ at the beginning. A move replaces $a$ and $b$ by $\frac{a + b}2$. So after any number of moves each amount is a whole number divided by a power of $2$. At the end each glass would have to hold $\frac13$. This is no such number, because no power of $2$ is a multiple of $3$. *It cannot be done, however long one shares.*
:::

The same proof works for five, six and seven glasses, and for every number that is not a power of two. For eight glasses it says nothing, and there one can always do it. *From every beginning, and not only from one full glass.*

:::try eight
Eight glasses hold any amounts, and you may not even look at them. Give a list of twelve moves after which all are equal. Then show that no list with fewer moves makes all beginnings equal.
+++ A hint
First make four pairs of equal glasses. What comes next?
+++ Another hint
For the second part follow one glass and the water that was in it at the beginning. What part of this water can it lose in one move?
+++ Ours
*Twelve moves.* Number the glasses from $0$ to $7$ and write the numbers with three binary digits. First share between any two glasses that differ only in the last digit. These are four moves. Then do it for the middle digit, and then for the first one. After the first round a glass holds the mean of two amounts, after the second one the mean of four, and after the third one the mean of all eight.

*Not with fewer.* The moves are fixed before we see the amounts. So what a glass holds in the end is a sum of the amounts of the beginning with certain weights, and all weights must be $\frac18$. Follow one glass and the weight of *its own* first amount in it. Before the first move this weight is $1$. In a move the glass keeps half of what it holds and gets something that is not negative. So the weight falls at most to the half, and after $r$ moves of this glass it is at least $\frac1{2^r}$. It must become $\frac18$, so each of the eight glasses must take part in at least three moves. This makes at least $8 \cdot 3 = 24$ places in moves, and each move has two places. So there are at least twelve.
:::

:::law The law of the glasses
All beginnings of $n$ glasses can be made exactly equal by finitely many moves if and only if $n$ is a power of two. For $n = 2^m$ glasses $\frac12mn$ moves are enough for all beginnings, and a list of fewer moves is not.
:::

(Networks of computers use the same trick. That no shorter list will do was a conjecture in 2012, and [in 2013 it was proved](https://arxiv.org/abs/1206.0992v3).)

If one looks at the glasses, one can sometimes be faster. From one full glass to eight equal ones seven moves are enough. The full glass shares with an empty one, then these two share with one new empty glass each, and then these four do the same. These are $1 + 2 + 4$ moves, and in each round all glasses with water hold the same. Six are not enough, because each of the seven empty glasses must get its water at some move, and a move brings water into at most one empty glass.

So with one full glass among three the answer is "nearly". But how near can one come?

:::try nearly
To measure how unequal the glasses are, we need one number. Let $m$ be the mean of the $n$ amounts, and let $S$ be the sum of the squares of the differences from $m$. How does $S$ change in a move with the amounts $a$ and $b$? Show: whoever always shares between the fullest and the emptiest glass comes as near to equal as they like.
+++ A hint
The mean does not change. Compare $a^2 + b^2$ with $2\left(\frac{a + b}2\right)^2$.
+++ Another hint
Let $r$ be the difference between the fullest and the emptiest glass. Each amount differs from $m$ by at most $r$.
+++ Ours
We may measure all amounts from $m$. Then $a^2 + b^2 - 2\left(\frac{a + b}2\right)^2 = \frac{(a - b)^2}2$. So a move makes $S$ smaller by *half of the square of the difference*.

Now share between the fullest and the emptiest glass, with the difference $r$. Each amount differs from the mean by at most $r$, so $S \le nr^2$. The move takes away $\frac{r^2}2$, and this is at least $\frac S{2n}$. So each such move multiplies $S$ by at most $1 - \frac1{2n}$, and the powers of this number tend to $0$.
:::

:::found
Exactly equal is a question of arithmetic. If it must work from *every* beginning, the number of glasses must be a power of two. (From some beginnings it works with other numbers, too: $0$, $1$, $2$ needs one move.) Nearly equal can always be done. And there is a quantity that never grows: each move takes away exactly half of the square of the difference.
:::

# What does not come back
@ What does each move cost?

Three glasses hold $6$, $0$ and $0$. After a move they hold $3$, $3$ and $0$. Can one go back? Not by sharing. But what is it that has been lost? The water is still there.

Let us allow more. From now on two glasses may also share *in part*: the water goes only as far as one likes. From $a$ and $b$ one comes to $ta + (1 - t)b$ and $(1 - t)a + tb$, with any $t$ between $0$ and $1$. For $t = \frac12$ this is the old move. For $t = 0$ the two glasses have changed their places, and this costs nothing.

:::try staircase
Put the glasses in order, the fullest one first. Let $T_1$ be the content of the fullest glass, $T_2$ of the two fullest together, and so on. Show that no $T_k$ ever grows, also if one shares in part.
+++ A hint
Take the $k$ glasses that are the fullest *after* the move. What did they hold before?
+++ Another hint
If only one of the two glasses of the move is among them, compare it with the fuller one of the two before the move.
+++ Ours
Take the $k$ fullest glasses after the move. If both glasses of the move are among them, or neither, they held the same together before. If just one of them is among them, it now holds $ta + (1 - t)b$ or $(1 - t)a + tb$, and both are at most the larger one of $a$ and $b$. Take the glass that held this larger amount instead of it. Then these $k$ glasses held at least as much before the move. So $T_k$ was at least as large as it is now.
:::

Draw the numbers $T_1, T_2, \ldots$ as a staircase. In each move it can only sink, and its last step stays where it is, because no water is lost.

The dashed line shows the staircase of a goal. In each move one unit flows from a fuller glass into another one. One of the three goals cannot be reached. Which one, and how do you see it?

:::piece stairs
:::

:::try reach
Four tables have three glasses each: $(4, 2, 0)$, $(3, 3, 0)$, $(4, 1, 1)$ and $(2, 2, 2)$. Which one can become which other one by sharing in part?
+++ A hint
Write down the staircases.
+++ Ours
The staircases are $4, 6, 6$ and $3, 6, 6$ and $4, 5, 6$ and $2, 4, 6$. A staircase can only sink. So $(3, 3, 0)$ cannot become $(4, 1, 1)$, because $3 < 4$. And $(4, 1, 1)$ cannot become $(3, 3, 0)$, because $5 < 6$. *Neither of these two is the more equal one.* Nobody comes back to $(4, 2, 0)$, and nothing but itself comes from $(2, 2, 2)$.

All the other ways are open. From $(4, 2, 0)$ one shares between the first two glasses and has $(3, 3, 0)$, or between the last two and has $(4, 1, 1)$. From $(4, 1, 1)$ to $(2, 2, 2)$ one lets $1$ flow from the first glass into the second one and has $(3, 2, 1)$, and then $1$ from the first into the third. From $(3, 3, 0)$ one lets $1$ flow from the first into the third, and then $1$ from the second into the third.
:::

In these examples the staircase was the only obstacle. This is always so.

:::law What sharing can do
From the amounts $y_1, \ldots, y_n$ one can come to $x_1, \ldots, x_n$ by sharing in part if and only if the staircase of $x$ is nowhere higher than that of $y$ and both end at the same height. Then $n - 1$ moves and a change of places are enough.
:::

One half we have shown. [The other half](A:lin.inequalities.majorisation) is due to Hardy, Littlewood and Pólya. The staircase knows everything about what can still be done. And the staircase of equal glasses is the lowest one of all. *So whoever may share in part can make any number of glasses exactly equal*, for instance $1, 0, 0$ in two moves: first $\frac13, \frac23, 0$ and then $\frac13, \frac13, \frac13$.

There is another way to write this down. After some moves each glass holds a certain share of the water from each other one. Put these shares into a table $D$, with a row for each glass now and a column for each glass of the beginning. For the first half move between glasses $1$ and $2$ of three it is
$$D = \begin{pmatrix}\frac12 & \frac12 & 0\\[6pt] \frac12 & \frac12 & 0\\[6pt] 0 & 0 & 1\end{pmatrix} .$$
Then the new amounts are $x = Dy$. The next move has its own table, and it stands on the left of the old one. So a long evening of sharing is a product of such tables.

:::try table
Show that in each such product all entries are at least $0$, each column has the sum $1$, and so has each row. What do the two sums say about the water?
+++ A hint
For the rows, ask what happens if all glasses hold $1$ at the beginning.
+++ Ours
The entries are sums of products of numbers that are at least $0$. The column of a glass says where its water has gone. No water is lost, so the sum is $1$. If all glasses hold $1$ at the beginning, nothing changes in any move. So $D$ sends the column of ones to itself, and this says that each row has the sum $1$. *Water that is equal stays equal, and water that is there stays there.*
:::

Such tables are called *doubly stochastic*. [Each of them is a weighted mean of tables that only change the places of the glasses](A:geo.convex.birkhoff). This is a second reason why the staircase never rises. For any $k$ glasses now hold a weighted mean of what certain groups of $k$ glasses held at the beginning, and none of these groups held more than $T_k$. A single glass may well hold more than before.

:::try undo
Suppose that a doubly stochastic table $D$ can be undone by another one: $ED = I$, and $E$ has no negative entries either. Show that $D$ has only exchanged glasses.
+++ A hint
Suppose that a row of $D$ has two entries that are not $0$. Look at a zero of $I$.
+++ Another hint
The entry of $ED$ in the row $k$ and the column $j$ is a sum of products $e_{ki}d_{ij}$, and none of them is negative.
+++ Ours
Suppose that in the row $i$ of $D$ two entries are positive, $d_{ia}$ and $d_{ib}$ with $a \ne b$. For $k \ne a$ the entry of $ED$ in the row $k$ and the column $a$ is $0$. It is a sum of numbers that are at least $0$, so $e_{ki}d_{ia} = 0$ and $e_{ki} = 0$. In the same way $e_{ki} = 0$ for $k \ne b$. As $a \ne b$, this holds for all $k$. So $E$ has a column of zeros and cannot have a product $I$ with $D$, because then $E$ would be invertible.

So each row of $D$ has only one entry that is not $0$, and it is $1$. As each column has the sum $1$ as well, each column has exactly one $1$, too. *As soon as one glass holds water from two glasses, no further sharing undoes this for all beginnings.*
:::

:::found
What is lost is the height of the stairs. It never comes back, and it is the only thing that is lost. Behind each row of moves stands a table without negative entries.
:::

# The cold one gets warmer
@ How far can one get by a clever order?

A litre of hot water has $100$ degrees and a litre of cold water has $0$. They must not be mixed, but they may stand side by side until they are equally warm. The hot litre shall become as cold as possible. At $50$ degrees it seems to be over: then both are equal, and warmth does not flow by itself from cold to warm.

But nobody said that the litres must stay whole. Two bodies of water with the same size share their warmth like two glasses share water.

:::try halves
Divide each litre into two halves. A half may touch any other half. Bring the hot litre below $40$ degrees on average.
+++ A hint
Do not let any half touch another one that is just as warm. And keep the coldest one for the last meetings.
+++ Another hint
Let the first cold half meet both hot ones, one after the other. Then put it aside.
+++ Ours
The first cold half meets the first hot one: both have $50$. Then it meets the second hot one: both have $75$. Put it aside. The hot halves now have $50$ and $75$. The second cold half meets the first of them: both have $25$. Then it meets the other one, which has $75$: both have $50$.

At the end the hot halves have $25$ and $50$ degrees, on average $37.5$. The cold ones have $75$ and $50$, on average $62.5$. *The water that was cold is now warmer than the water that was hot.*
:::

This does not contradict the last law. The staircase of the four halves has sunk in each step. But the law does not say *who* stands on which step. *Sharing makes all of them more equal together, and it can still exchange two groups.*

Do it here with halves, and then try to come even further with thirds.

:::piece heat
:::

How far does this go with more parts? Divide each litre into $N$ *equal* parts. The cold parts come one after the other, and each of them passes all hot parts, always in the same order. Let $t_{ij}$ be the common temperature after the cold part $i$ has met the hot part $j$, measured now with $1$ for $100$ degrees and $0$ for $0$ degrees. The hot part $j$ comes from its meeting with the cold part $i - 1$, and the cold part $i$ comes from the hot part $j - 1$. So
$$\begin{aligned}t_{ij} &= \tfrac12\bigl(t_{i-1,j} + t_{i,j-1}\bigr),\\ t_{0j} &= 1, \quad t_{i0} = 0 \qquad (i, j \ge 1) .\end{aligned}$$
For the halves this gives
$$\begin{array}{c|cc} & j = 1 & j = 2\\\hline i = 1 & \frac12 & \frac34\\[6pt] i = 2 & \frac14 & \frac12\end{array}$$
The first cold half has $50$ and then $75$ degrees, the second one $25$ and then $50$. The last line holds what the hot halves have at the end.

One can fill the table line by line. But there is something better: *read it backwards.* Where does the warmth of this meeting come from? With equal parts from the one before in this direction and from the one before in that. Toss a coin to decide, go there, and ask again.

:::try backwards
A walker begins at the place $(i, j)$, with $i$ and $j$ at least $1$. In each step they toss a coin. For heads they go to $(i - 1, j)$, for tails to $(i, j - 1)$, until one of the two numbers is $0$. Show that $t_{ij}$ is the chance that $i$ becomes $0$ first. What does this say about the final temperature of the hot part $j$?
+++ A hint
Look one step ahead, or rather one step back.
+++ Another hint
Let the walker go on tossing, $i + j - 1$ times in all. How many heads are there if $i$ was used up first?
+++ Ours
Let $w_{ij}$ be this chance. On the border it is $1$ for $i = 0$ and $0$ for $j = 0$, and the walker stops before both can be $0$. After one toss the walker is at $(i - 1, j)$ or at $(i, j - 1)$, each with the chance $\frac12$. So $w_{ij} = \frac12(w_{i-1,j} + w_{i,j-1})$. This is the same rule with the same border, so $w = t$.

At the end the hot part $j$ has met all $N$ cold ones, and its temperature is $t_{Nj}$. Toss $N + j - 1$ times in any case. If there are $N$ heads or more, then there are less than $j$ tails, so $i$ was used up first. If not, there are at least $j$ tails, and $j$ was first. *So the temperature is the chance of at least $N$ heads in $N + j - 1$ tosses.*
:::

So $t_{Nj}$ is small for the first hot parts and exactly $\frac12$ for the last one. The mean of all of them is what counts. A game finds it.

:::try coins
Two people play. Heads gives a point to Anna and tails gives one to Bruno. Whoever has $N$ points first wins, and gets from the other one as many coins as the other one is behind. Show that the mean temperature of the hot litre is $\frac1{2N}$ times the average number of coins that change hands.
+++ A hint
If Anna wins and Bruno has $L$ points, she gets $N - L$ coins. For how many $j$ is $L \le j - 1$?
+++ Ours
Use the same tosses for all $j$. The walk that begins at $(N, j)$ ends at hot if there are less than $j$ tails before the $N$-th head. This means that Anna wins and that Bruno has $L \le j - 1$ points then. Among the numbers $j = 1, \ldots, N$ there are $N - L$ with this property. So in each game Anna's coins are as many as the parts $j$ for which the walk ends at hot. On average this says: the sum of all $t_{Nj}$ is the average number of coins that Anna wins. Bruno wins as many on average. So the average number of coins is twice the sum of the $t_{Nj}$, and the mean temperature is this number divided by $2N$.
:::

:::try play_on
Now they do not stop at the victory. They always toss $2N$ times, and only then the one with fewer points pays the difference. Show that on average just as many coins change hands.
+++ A hint
If Anna wins with $N$ to $L$ points, how many tosses are left?
+++ Ours
After $N + L$ tosses there are $N - L$ left, and Anna's lead is $N - L$. So Bruno can at best draw level, but he cannot overtake her. So at the end she still gets her lead, whatever it is then. Fair tosses do not change a lead on average, and before them it was $N - L$. The same holds if Bruno wins.
:::

So we need the average distance between heads and tails after $2N$ tosses.

:::try distance
Let $c_k$ be the average distance after $k$ tosses. Show that $c_{k+1} - c_k$ is the chance of a tie after $k$ tosses. Conclude that $c_2 = 1$, $c_4 = \frac32$ and $c_6 = \frac{15}8$, and that in general $c_{2N} = 2N\binom{2N}N4^{-N}$.
+++ A hint
If there is no tie, the next toss makes the distance larger or smaller by $1$. And if there is one?
+++ Another hint
Check that the right side for $N + 1$ minus the one for $N$ is $\binom{2N}N4^{-N}$.
+++ Ours
After a tie the distance is surely $1$ larger. Otherwise it changes by $1$ or by $-1$ with equal chances, so not at all on average. This gives the first claim.

A tie is possible only after an even number of tosses. After $2k$ tosses its chance is $q_k = \binom{2k}k4^{-k}$. So $c_{2N} = q_0 + q_1 + \cdots + q_{N-1}$. With $q_0 = 1$, $q_1 = \frac12$ and $q_2 = \frac38$ these are the three numbers.

In general we claim $c_{2N} = 2Nq_N$. For $N = 1$ this is $1$. From $N$ to $N + 1$ the left side grows by $q_N$. On the right side $q_{N+1} = \frac{2N + 1}{2N + 2}q_N$, because
$$\binom{2N + 2}{N + 1} = \frac{(2N + 2)(2N + 1)}{(N + 1)^2}\binom{2N}N .$$
So $(2N + 2)q_{N+1} = (2N + 1)q_N$, and this is $2Nq_N + q_N$.
:::

Divide by $2N$, and the temperature is there.

:::law The exchange
If two equal amounts of water are divided into $N$ equal parts each, and each cold part passes all hot ones in the same order, the hot water ends with the mean temperature
$$\binom{2N}N\,\frac1{4^N} ,$$
where hot is $1$ and cold is $0$. This is about $\frac1{\sqrt{\pi N}}$, and it tends to $0$.
:::

For $N = 1, 2, 3$ this is $\frac12$, $\frac38$ and $\frac5{16}$, and for $N = 100$ it is $0.056$. *With many small parts the two litres exchange their temperatures nearly completely.* [Eugene Mishchenko and Paul Pshenichka](https://arxiv.org/abs/1702.08845) wrote about this in 2017. One of them had been the other's pupil, and the puzzle had come up at school almost thirty years before. Heat exchangers in factories work in this way: hot and cold water flow past each other in opposite directions.

Is there an even better order? A computer that tries all orders with at most nine meetings finds nothing below $\frac38$ for two and two parts, and nothing below $\frac5{16}$ for three and three. The law does not claim more than what this order does.

:::answer 1
A move can take away height, and this never comes back. But two groups can exchange their places while everything becomes more equal. **Does sharing make all equal?** It depends on the order. What happens if nobody chooses it?
:::

:::found
A line of sharing by halves, read backwards, is a walk by the toss of a coin. What a glass holds now is the average of what this walk finds at its end. If all glasses were full or empty at the beginning, it is the chance that the walk ends at a full one.
:::

# Whoever happens to meet
@ How fast does it go by itself?

Now nobody plans. There are $n$ people with different amounts of money. In each step two of them meet by chance and share equally. Each pair is equally likely, whatever has happened before.

:::try pairs
Let $S$ be the sum of the squares of the differences from the mean. Show that on average a meeting multiplies $S$ by exactly $1 - \frac1{n - 1}$, whatever the amounts are.
+++ A hint
A meeting of $a$ and $b$ takes away $\frac{(a - b)^2}2$. What is the sum of $(x_i - x_j)^2$ over all pairs?
+++ Another hint
Measure the amounts from the mean. Then their sum is $0$.
+++ Ours
Let the sum of the $x_i$ be $0$. The sum of $(x_i - x_j)^2$ over all $i$ and $j$, with each pair twice, is $2n\sum x_i^2 - 2\left(\sum x_i\right)^2 = 2nS$. So over the $\frac{n(n - 1)}2$ pairs it is $nS$, and the mean of $(x_i - x_j)^2$ for a pair is $\frac{2S}{n - 1}$. A meeting takes away the half of this on average, and this is $\frac S{n - 1}$.
:::

:::try four_meet
Four people have any amounts, and in each step a pair meets by chance, as before. Will they ever be *exactly* equal? And three people?
+++ A hint
There is a list of four moves that makes four glasses equal. How likely is it that chance just does this?
+++ Ours
*Four:* with certainty. There is a list of four moves that makes all beginnings equal. The next four meetings are just this list with the chance $\left(\frac16\right)^4 = \frac1{1296}$. If they are not, the four after them have the same chance again. So the chance that it has not happened after $4k$ meetings is at most $\left(1 - \frac1{1296}\right)^k$, and this tends to $0$. In the same way it goes for each power of two.

*Three:* only if one of the three amounts is the mean of all, and this is rare. For after the first meeting two of them have the same, say $a, a, b$. If $b \ne a$, a meeting of the two equal ones changes nothing, and after any other meeting there are again two equal ones and a different one. So they never become equal later. *Either the first meeting that changes something makes all equal, or none does.* It does so if the third one already had the mean of the other two, which is then the mean of all. From one who has everything they never become equal. And even from $0, 1, 2$ the right two must meet first, with the chance $\frac13$.
:::

*For the speed it does not matter who is rich.* For a hundred people $454$ meetings make $S$ on average a hundred times smaller.

But most people do not meet everybody. Let there be a network: some pairs are joined by a street, and one can get from everybody to everybody along the streets. In each step one of the $e$ streets is chosen by chance, and the two people at its ends share. Each street is equally likely, whatever has happened before.

For amounts $x$ let $Q(x)$ be the sum of $(x_i - x_j)^2$ over all *streets*. A meeting takes away on average $\frac{Q(x)}{2e}$. So everything depends on how small $Q$ can be if $S$ is given. Let $\lambda$ be the smallest value of $\frac{Q(x)}{S(x)}$ for amounts that are not all equal.

This is an eigenvalue. For $Q(x)$ is $x^{\mathsf T}Lx$ with the symmetric table $L$ that has the number of streets of each person on the diagonal and $-1$ for each street. The amounts that are all equal give $0$. Only they do: if $Q(x) = 0$, both ends of each street are equal, and so all are, because the network is connected. And [among those with the sum $0$ the smallest quotient is the next eigenvalue](A:lin.spectral.courant-fischer).

:::law The slowest difference
On a connected network with at least two people and $e$ streets let $\lambda$ be the smallest eigenvalue of $L$ apart from the single $0$. After $k$ meetings the average of $S$ is at most $\left(1 - \frac\lambda{2e}\right)^kS_0$. And if the amounts at the beginning, measured from their mean, are an eigenvector for $\lambda$, it is at least $\left(1 - \frac\lambda{2e}\right)^{2k}S_0$.
:::

:::try slowest
Prove the law. For the second part look at the average amount of each person.
+++ A hint
For given amounts, what is the average of the new amounts? Write it with $L$.
+++ Another hint
The average of a square is at least the square of the average.
+++ Ours
*From above.* If the amounts are $x$, the next $S$ is on average $S(x) - \frac{Q(x)}{2e} \le \left(1 - \frac\lambda{2e}\right)S(x)$. This holds for each course of the first steps, so also on average over all of them. Do it $k$ times.

*From below.* Measure from the mean, which stays the same. A meeting on the street between $i$ and $j$ changes $x_i$ by $-\frac12(x_i - x_j)$ and $x_j$ by the opposite. The sum of these changes over all streets is $-\frac12Lx$. So the average of the new amounts is $x - \frac1{2e}Lx$. As this is linear in $x$, the average amounts after $k$ steps are $\left(I - \frac1{2e}L\right)^kx$. For an eigenvector this is $\left(1 - \frac\lambda{2e}\right)^kx$. The average of $x_i^2$ is at least the square of the average of $x_i$. Add this up over all $i$.
:::

If everybody can meet everybody, then $\lambda = n$ and $e = \frac{n(n - 1)}2$, and we have $1 - \frac1{n - 1}$ again. The other extreme is a network with a narrow place.

:::try bridge
Two villages have $m$ people each. Within a village everybody knows everybody, and a single street joins the villages. Show that $\lambda \le \frac2m$. What does this mean for two villages with ten people each?
+++ A hint
Give all people in one village the same amount.
+++ Ours
Give $1$ to everybody in one village and $-1$ to everybody in the other. Then $S = 2m$. Only the street between the villages has two different ends, so $Q = 2^2 = 4$. So $\lambda \le \frac4{2m} = \frac2m$.

For $m = 10$ there are $e = 2 \cdot 45 + 1 = 91$ streets, and $\frac\lambda{2e} \le \frac{0.2}{182} \approx 0.0011$. After a hundred meetings the average difference that fades most slowly still has at least $\left(1 - 0.0011\right)^{100} \approx 0.9$ of its size, so nine tenths. If all twenty knew each other, then $\frac\lambda{2e} = \frac1{19}$. A hundred meetings would multiply each average difference by $\left(1 - \frac1{19}\right)^{100} \approx 0.0045$, and the average of $S$ by the same number. *Within a village the average amounts are soon nearly equal. Between the villages they remain different for a long time.*
:::

Here are two small villages, and the colours show the slowest difference. *Build a single new street so that the differences fade as fast as possible.* Between whom?

:::piece villages
:::

Here the amounts for the slowest eigenvector are positive on one side of the narrow place and negative on the other. So this vector finds the narrow place, even if nobody has drawn the network neatly. Where should a new street go? For the old vector $Q$ grows by the square of the difference between the two ends of the street. So a street between people with nearly the same number helps little. A large difference is a good first guess, but not always the best one.

:::read R:dev.prob.chains.slowest.last-memory | What does it forget last?
Our average amounts belong to a walk, too: its table is $I - \frac1{2e}L$, and in each step its walker stays where they are with at least the chance $\frac12$. In the reading the walker moves in every step. This is another table, and such a walker can even remember for ever whether they have made an even or an odd number of steps. But again an eigenvalue decides, and on a ring the slowest difference can be written down exactly.
:::

:::found
By chance alone the differences fade on a connected network, and each network has its own rate. At each meeting the slowest average difference loses the part $\frac\lambda{2e}$, where $\lambda$ is the smallest eigenvalue of $L$ apart from the single $0$. A narrow place can make it very small.
:::

# A sharp end
@ When is it really over?

Let us go back to people who can all meet. One of $n = 1000$ has everything, and the others have nothing. In each step two of them meet by chance. How long does it take until most of the wealth is where it should be?

Measure this by the *part in the wrong hands*: the part of the whole that would have to change hands to make all equal. At the beginning it is $99.9$ percent.

We already have a bound. After $k$ meetings the average of $S$ is about $e^{-k/n}$. So the inequality of Cauchy and Schwarz gives an answer.

:::try upper
Let the whole be $1$ and let $W$ be the part in the wrong hands, so $W = \frac12\sum\left|x_i - \frac1n\right|$. Show that $W \le \frac12\sqrt{nS}$. How many meetings are surely enough to make $W$ small on average?
+++ A hint
$\left(\sum|d_i|\right)^2 \le n\sum d_i^2$.
+++ Ours
With $d_i = x_i - \frac1n$ the inequality in the hint says $(2W)^2 \le nS$. At the beginning $S < 1$, and after $k$ meetings the average of $S$ is less than $\left(1 - \frac1{n-1}\right)^k \le e^{-k/n}$. So the average of $W^2$ is at most $\frac14n\,e^{-k/n}$. If $k$ is at least $n\ln n + cn$, this is at most $\frac14e^{-c}$, and so the average of $W$ is at most $\frac12e^{-c/2}$. *So $n\ln n$ meetings and some multiple of $n$ more are enough.* For a thousand people and $c = 4$ these are about $10\,900$ meetings, and then $W$ is at most $0.07$ on average.
:::

$S$, $W$ and the staircase belong together. $S$ is the sum of the values of a convex function at the amounts, and so is $W$. [If the staircase sinks, no such sum can grow](A:lin.inequalities.majorisation).

But is $n\ln n$ the truth? Look at it from the other side, from a single drop. Colour one coin of the rich person, chosen by chance, and follow it. When its owner meets somebody, the owner's wealth is shared, and the coin stays or goes, each with the chance $\frac12$.

:::try drop
In how many of the first $k$ meetings does the owner of the coin take part, on average? How much does the owner hold at least after $h$ such meetings? Conclude: if $k$ is at most $\theta \cdot \frac12n\log_2n$ with a fixed $\theta < 1$ and $n$ is large, then on average nearly everything is still in the hands of few people, and the average of $W$ is near $1$.
+++ A hint
In each meeting two of the $n$ people take part. The coin does not know who will be next.
+++ Another hint
In a meeting the wealth of the owner falls at most to the half. How many people can hold more than $\frac{16}n$ each?
+++ Ours
Whoever holds the coin takes part in the next meeting with the chance $\frac2n$, whatever has happened before. So among $k$ meetings there are $\frac{2k}n$ with the owner on average. After sharing each of the two holds at least half of what each of them held before. So after $h$ such meetings the owner of the coin holds at least $2^{-h}$.

Let $k$ be at most $\theta \cdot \frac12n\log_2n$ with $0 \le \theta < 1$. Then the average number of these meetings is at most $\theta\log_2n$. As each meeting has the chance $\frac2n$, independently of the others, the variance is at most $\theta\log_2n$, too. So the number is hardly ever more than a few times $\sqrt{\log_2n}$ away from its average, and for large $n$ it is at most $\log_2n - a$ with a chance near $1$, whichever $a$ we have chosen. Then the owner holds at least $\frac{2^a}n$. Call people who hold so much *rich*. There are at most $\frac n{2^a}$ of them.

Now suppose that we know all meetings, but not which coin was chosen. Then the chance that the coin is with somebody is this person's part of the whole. This is so at the beginning, and each meeting keeps it so. So the chance that the owner is rich is the average of the part that all rich people hold together. *So on average nearly the whole wealth is with at most $\frac n{2^a}$ people.* If all were equal, these would hold at most the part $\frac1{2^a}$. So the average of $W$ is at least nearly $1 - \frac1{2^a}$. For $a = 4$ this is more than nine tenths. We may choose $a$ as large as we like, so the average of $W$ tends to $1$. And as $W$ is never more than $1$, it is itself near $1$ with a chance that tends to $1$.
:::

So we have two scales for large $n$. After $\theta \cdot \frac12n\log_2n$ meetings with a fixed $\theta < 1$ nearly everything is still in the wrong hands. After $n\ln n$ meetings and a large multiple of $n$ more it is nearly nothing. In between we know nothing yet. For a thousand people the numbers $\frac12n\log_2n$ and $n\ln n$ are $4983$ and $6908$. They are no strict bounds: in a single evening one half can be reached well before.

Let them meet. The picture counts in rounds, with as many meetings as there are people. What changes if there are more people?

:::piece crowd
:::

A computer cannot easily decide which of the two is right. The four authors who solved the question tried $n = 10^7$ and could not see it from the numbers. The smaller number is the right one.

[Sourav Chatterjee, Persi Diaconis, Allan Sly and Lingfu Zhang](https://arxiv.org/abs/1911.02756) proved: for every fixed $\theta < 1$ nearly everything is still in the wrong hands after $\theta \cdot \frac12n\log_2n$ meetings, for every fixed $\theta > 1$ nearly nothing, and for $\theta = 1$ about one half. Each time this holds with a chance that tends to $1$ for large $n$. Jean Bourgain had asked the question around 1980. The first half you have just shown with the coin. The second half is the hard one. If one looks only at $S$, a few lucky people who meet nobody for a long time count too much, because their wealth is squared. They hold very little of the whole. *What one asks decides when it is over.*

In the picture nothing looks sudden. In rounds the fall even takes longer if there are more people. It is sharp only compared with the whole time that has passed, and it becomes so very slowly: the fall takes about $\sqrt{\log_2n}$ rounds, and all together there are about $\frac12\log_2n$.

:::try lucky
After $k = \frac12n\log_2n$ meetings, how large is $n$ times the average of $S$, roughly, for $n = 1000$? Why is this no contradiction to the theorem?
+++ A hint
$\frac12\log_2n = \frac{\ln n}{2\ln2} \approx 0.72\ln n$.
+++ Ours
The average of $S$ is about $e^{-k/n} = n^{-0.72}$. So $n$ times this number is about $n^{0.28}$, for a thousand people about $7$. If all were nearly equal, it would be nearly $0$. So here the bound $W \le \frac12\sqrt{nS}$ says nothing, because $W$ is never larger than $1$. But it is only a bound from above. A few people who hold much more than $\frac1n$ make $S$ large. Together they may still hold only a small part of the whole, and only this part counts for $W$.
:::

:::answer 2
By chance it becomes equal, too. How fast this goes depends on the network, on its narrowest place, and on what one calls equal. **Does sharing make all equal?** Up to now nothing was lost, and both gave the same. What if only one of them listens?
:::

:::found
A single coin, followed through all meetings, tells that it is not over yet. Its owner's wealth falls at most to the half at each of their meetings. So it cannot come down to $\frac1n$ in less than $\log_2n$ of them. That nearly all the wealth is where it should be soon after this is a theorem of its own, and a harder one.
:::

# Who is listened to
@ Equal, but to what?

Five people must agree on a number, perhaps on what a house is worth. Each has an own number at first. Every evening each of them asks some of the others and takes the mean of the numbers that they hear, perhaps with their own number among them. They all do this at the same time.

Now nothing is shared. Whoever is asked loses nothing. So the sum of all numbers need not stay the same, and neither need the mean. Do they agree in the end? And on which number?

Let some evenings go by. Then change the arrows until they never agree, and then until they all end with Emil's number.

:::piece listen
:::

Draw an arrow from each person to everybody whom they ask, to themselves too if they count their own number. Let $p_{ij}$ be the weight that $i$ gives to the number of $j$. The rows of the table $P$ have the sum $1$, and the columns need not. After one evening the numbers are $Px$, after $t$ evenings $P^tx$.

:::try echo
Read it backwards. Where does the number that Anna has after $t$ evenings come from? Tell this as a walk along the arrows. Then find two reasons why there may be beginnings from which five people never agree.
+++ A hint
The row of Anna in $P^t$ says how much she has got from each beginning.
+++ Another hint
Two people who only ask each other. And two people whom nobody can influence.
+++ Ours
Anna's number is a mean of the numbers of those whom she asked last. Choose one of them with the chance that is the weight, then one of those whom this person had asked, and so on. After $t$ steps along the arrows one arrives at $j$ with the chance $(P^t)_{Aj}$. *Anna's number is the average of the number that such a walker finds at the end.*

*First reason:* Bruno asks only Clara, and Clara only Bruno. Then they exchange their numbers every evening. Two walkers who begin at Bruno and at Clara are never at the same place at the same time.

*Second reason:* Bruno asks only himself, and so does Clara. Then both keep their numbers for ever, and they never agree if these are different. Again two walkers who begin there never meet.
:::

Both reasons are the same one: there are two walkers who can never be at one person at the same time. There is no other reason. If two walkers from any two people *can* be at one person at the same time, [the walk forgets where it began](A:prob.mixing.forgets). Then all rows of $P^t$ tend to the same row $\pi$. So all people end with the same number. The other direction is short. If all agree from every beginning, then after many evenings the rows of $P^t$ are nearly equal. Their sum is $1$, so there is a column in which all entries are positive. This is a person at whom walkers from all beginnings can be at the same time.

:::law Agreement
All agree in the end, from every beginning, if and only if from any two people two walkers along the arrows can be at one person at the same time. Then the number on which they agree is $\pi_1x_1 + \cdots + \pi_nx_n$, where $\pi$ is the only row of weights with the sum $1$ and $\pi P = \pi$.
:::

This way to agree is called the model of DeGroot. Why just this number? One need not follow the evenings at all.

:::try kept
Show that $\pi_1x_1 + \cdots + \pi_nx_n$ does not change from one evening to the next. What is this quantity for glasses that share?
+++ A hint
Write the sum as a product $\pi x$.
+++ Ours
After an evening it is $\pi(Px) = (\pi P)x = \pi x$. If in the end all have the same number $z$, then the sum is $z$, because the weights have the sum $1$. So $z = \pi x$.

For glasses the columns have the sum $1$ as well. This says that the row in which all $\pi_i$ are $\frac1n$ satisfies $\pi P = \pi$. What it keeps is the mean. *It is the water that is not lost.* Whoever only asks also keeps something, but each person's number counts with its own weight.
:::

So $\pi_i$ is the voice of the person $i$. It is [the share of time that a walker along the arrows spends with this person](R:dev.prob.chains.share.knight-in-the-corner) if everybody can be reached from everybody and the walk is very long. Written out, $\pi P = \pi$ says: your voice is the sum of the voices of all who ask you, each times the weight that they give you, and you are among them if you count your own number. *So it is not enough that many people ask you. It matters how loud the voices of these people are.*

:::try voices
(a) Dora asks only herself. From each of the others one can get to her along the arrows. Who decides? (b) Now asking is mutual: if $i$ asks $j$, then $j$ asks $i$, and each person also counts themselves. All who are asked by one person have equal weights, and the network is connected. Show that the voice of a person is proportional to the number of people whom they ask, themselves among them.
+++ A hint
For (b) compare $\pi_ip_{ij}$ with $\pi_jp_{ji}$.
+++ Ours
(a) A walker who comes to Dora stays there. From everywhere one can get to her, so in the end all walkers are with her, and any two can meet there. So $\pi$ is $1$ for Dora and $0$ for all others. *All end with Dora's number, although she never asked for theirs.*

(b) Let $i$ ask $f_i$ people, themselves among them. Then $p_{ij} = \frac1{f_i}$ if $i$ asks $j$. If we put $\pi_i = \frac{f_i}F$ with the sum $F$ of all $f_i$, then $\pi_ip_{ij} = \frac1F = \pi_jp_{ji}$ for all who ask each other. Add this up over $i$: $\sum_i\pi_ip_{ij} = \sum_i\pi_jp_{ji} = \pi_j$. So $\pi P = \pi$. Two walkers can meet, because one can wait with somebody until the other one arrives. So there is only one such row.
:::

There is a quite different way to agree. *Do not take the mean, but copy.* In each step one person, chosen by chance among $n$, takes over the number of another person, chosen by chance among the others. Nobody ever has a new number. But one after the other the old ones die out.

:::try copy
At the beginning each person writes their name on their number, and whoever copies a number copies the name, too. Show that in the end all have the same name on their number, and that each of the $n$ names wins with the chance $\frac1n$. How long does this take on average? Look at it backwards again.
+++ A hint
Ask for the ancestors: from whom does each number come, one step earlier? How many different ancestors are there?
+++ Another hint
If there are $k$ different ancestors, when does the number of ancestors fall in the next step back?
+++ Ours
As long as there are two different names, some name wins within the next $n$ steps with a chance that is never smaller than a fixed positive number. So with certainty only one name is left at some time. No person is different from another, so each name wins with the same chance. (If two people had the same number at the beginning, this number wins with the chance $\frac2n$. And all numbers can be equal before all names are.)

Now go back in time from a late evening. At first each of the $n$ numbers of this evening is its own ancestor. One step back the person who has copied is replaced by the one from whom they copied. The number of ancestors falls by one if both of them are among the $k$ ancestors. This has the chance $\frac kn \cdot \frac{k - 1}{n - 1}$. So one waits $\frac{n(n - 1)}{k(k - 1)}$ steps on average, and in all
$$n(n - 1)\sum_{k=2}^n\frac1{k(k - 1)} = n(n - 1)\Bigl(1 - \frac1n\Bigr) = (n - 1)^2 .$$
The steps are chosen independently and in the same way each time. So $t$ steps read backwards have the same chances as $t$ steps read forwards. The chance that all come from one person after $t$ steps is the same in both directions, and so is the average time.
:::

On average copying does the same as sharing: the average number of each person changes in a step in the same way as if two people chosen by chance had shared. *But the average of many evenings is not what happens on one evening.* Whoever shares ends with the mean. Whoever copies ends with one of the old numbers, and all others are forgotten.

:::found
If one asks without giving, there is still a quantity that is kept. It says how much each voice counts. And two walkers who go back along the arrows decide whether there will be agreement from every beginning.
:::

# Only with my own kind
@ Where does it stop?

So far the network was given. But people choose whom they listen to. Let everybody stand on a line, at the place of their opinion. *Everyone takes the mean of all opinions that differ from their own by at most $1$*, with their own among them. All do this at the same time, again and again.

This looks like the rule of the last evenings. Each step is a table with rows of the sum $1$. But now the table depends on the opinions, and in the next step it is another one.

Look at five people in a row first. Then invite a guest. Can a guest divide people who would agree among themselves?

:::piece near
:::

Five people stand at $0, 1, 2, 3, 4$. After six steps all are at $2$. Now a sixth person comes and stands at $5$. One would think that six people in a row do what five do. But they end in two groups, at $1.67$ and $3.33$, and nobody ever moves again. *One more person, who listens like all others, has destroyed the agreement.*

:::try mediator
Two people stand at $0$ and at $2$. Where must a third one stand so that all three agree? Then find a rule: what holds for two people who are neighbours on the line and more than $1$ apart?
+++ A hint
Who listens to both?
+++ Another hint
For the rule: can somebody on the left come to the right of the place of the last one on the left?
+++ Ours
A third person at $1$ listens to both, and both listen to them. After one step the three are at $\frac12, 1, \frac32$, and after two steps all are at $1$. If the third one stands at $c < 1$, the person at $2$ hears nobody else, and nobody else hears them. So this person stays at $2$ for ever, and the other two stay to the left of $1$. For $c > 1$ it is the same in the mirror. So it must be $1$ exactly.

*The rule: a gap of more than $1$ between neighbours stays for ever.* Nobody on the left of the gap listens to anybody on the right. So the new places on the left are means of places on the left, and none is further to the right than the last one before. The same holds on the other side. So the gap does not become smaller.
:::

:::try order
Show that nobody ever overtakes anybody: if $x \le y$ now, then the person from $x$ is not to the right of the person from $y$ after the step.
+++ A hint
Compare the people whom the two listen to. Who is heard only by the first one, and who only by the second?
+++ Ours
Let $A$ be the group whom the person at $x$ hears, and $B$ the group of the person at $y$. Whoever is only in $A$ is further to the left than everybody in $B$: they are at most $1$ away from $x$, but they are more than $1$ away from $y$, so they are to the left of $y - 1$. In the same way whoever is only in $B$ is to the right of $x + 1$ and so of everybody in $A$. Go from $A$ to $B$: if one leaves out some of the leftmost people, the mean does not become smaller, and if one adds people who are further to the right than all others, it does not either. (If $A$ and $B$ have nobody in common, everybody in $A$ is to the left of everybody in $B$.) So the mean of $A$ is at most the mean of $B$.
:::

So the groups on the line can only fall apart, and never grow together again over a gap. It is known that such a line always comes to rest after a finite number of steps. At the end each two people are at the same place or more than $1$ apart. *Within each group all are equal, and between the groups nothing flows.*

What has become of our tools? The staircase needed that nothing is lost, so that the columns of each table have the sum $1$, too. Here they need not. The slowest difference and the kept weights needed that the table, or the chance with which it is drawn, stays the same from step to step. Here the numbers choose the table. For any fixed row of tables one can still go backwards and ask whether two walkers can meet. But one learns the tables only by going forwards.

:::try moves
Is the mean of all opinions kept, at least? Try the places $0$, $1$, $1$ and $2$ first, and then $0$, $1$ and $1.5$.
+++ A hint
In the first case there is a mirror.
+++ Ours
$0, 1, 1, 2$ is the same from both ends, so the mean $1$ must stay. This does not prove anything.

For $0, 1, 1.5$ the first person hears $0$ and $1$ and goes to $\frac12$. The second one hears all three and goes to $\frac56$. The third one hears $1$ and $1.5$ and goes to $\frac54$. The sum was $2.5$, and now it is $\frac12 + \frac56 + \frac54 = \frac{31}{12} > 2.5$. *The mean moves.* Listening is mutual here, but whoever hears many gives each of them less weight. So their voices are not equal, and in the next step they may be different again.
:::

:::found
Sharing makes all equal only as long as the way between them stays open. If the numbers themselves decide who shares with whom, the differences can close it.
:::

# Which way back?
@ Can you use it without being told?

Each of these four can be solved with something that you have in hand. It is not said with what.

:::try triples
Now one may also make *three* glasses equal in one move, besides two. For which numbers of glasses can all beginnings be made exactly equal?
+++ A hint
Which denominators can occur now?
+++ Another hint
Put the glasses into a rectangle.
+++ Ours
From one full glass only fractions with denominators $2^a3^b$ arise. So $\frac1n$ must be such a fraction, and $n = 2^a3^b$.

For these numbers it can be done. For $n = 1, 2, 3$ this is clear. If it can be done for $k$ and for $l$ glasses, it can be done for $kl$: put them into a rectangle with $k$ rows and $l$ columns. Make all glasses in each row equal. Then each glass holds the mean of its row, and each column holds the same amounts. Now make all glasses in each column equal. *So it is possible exactly for the numbers without a prime factor greater than $3$.*
:::

:::try bath
Only the cold litre is divided, into $N$ equal parts, and the hot litre stays whole. The parts meet it one after the other. How cold does the hot litre become? What is the limit for large $N$, and why is it so much worse than dividing both?
+++ A hint
A whole litre at $T$ and a part of size $\frac1N$ at $0$: what is their common temperature?
+++ Ours
The common temperature is $\frac T{1 + 1/N}$. After $N$ parts it is $\left(1 + \frac1N\right)^{-N}$, and this tends to $\frac1e \approx 0.37$. So $37$ degrees are the limit, while two and two halves already give $37.5$.

The hot litre has one temperature only. So the last cold parts meet water that has already been cooled, and they take little warmth with them. If the hot water is divided, too, each cold part passes the hottest hot part last. *Then most meetings are between parts that are not very different, and less height of the staircase is lost.*
:::

:::try ring
Four people sit in a circle, and in each step everybody replaces their number by the mean of their *two neighbours'* numbers, all at once. Do they agree? What if everybody counts themselves, too, with the same weight? And with five people, without counting themselves?
+++ A hint
Send two walkers back along the arrows.
+++ Ours
*Four:* no. A walker goes to a neighbour in each step. Two walkers who begin at neighbours are never at the same place at the same time. With the numbers $1, 0, 1, 0$ everybody changes between $0$ and $1$ for ever.

*Four who count themselves:* yes. A walker can wait now, so two walkers can meet. All ask three people, so all voices are equal, and they end with the mean.

*Five:* yes. Along a circle with five places one can get from one place to its neighbour in one step or in four, the other way round. To the place after the next one can get in two steps or in three, and in four by going to and fro once more. To one's own place one can come back in four steps. So after four steps every place can be reached from every place, and two walkers can meet. Again all voices are equal. *One person more or less decides whether they agree.*
:::

:::try richest
In a country with $n$ people two of them meet in each step, and they share *in part*, as they like and differently each time. Somebody looks at the country only at the beginning and at the end. They claim: "At the beginning the richest tenth had half of the wealth. Now they have $60$ percent." Can this be? And what if it is said of the *same* people both times?
+++ A hint
There are two different claims here.
+++ Ours
*The richest tenth* is the step $T_k$ of the staircase with $k = \frac n{10}$. It never grows, so it cannot rise from $50$ to $60$ percent.

*The same people* cannot have $60$ percent either. At the end they are some $k$ people, so they have at most as much as the $k$ richest at the end. And these have at most $50$ percent. So both claims are false. But another group can overtake them, as the cold water has overtaken the hot. *A tenth that had nothing can have as much as half of everything at the end, if it changes places with the richest one.*
:::

## What is still open

For people who can all meet, the end is known very exactly. For other networks it is not. [Ramis Movassagh, Mario Szegedy and Guanyang Wang](https://arxiv.org/abs/2205.04535) asked in 2022 how many meetings it takes until the part in the wrong hands is small *on average*, from the worst beginning. In the worst beginning a certain person has everything. They showed that on no connected network much less than $\frac12n\log_2n$ meetings are enough for this. (On a single evening it can be faster. If eight people can all meet and one has everything, with luck all are equal after seven meetings.) When does it end as suddenly as among people who can all meet? In September 2026 [Dong Yao and Lingfu Zhang](https://arxiv.org/abs/2609.25729) announced a proof for connected networks that are drawn by chance, where each person has the same number $d \ge 3$ of streets, and $d$ stays fixed while $n$ grows. There it ends suddenly, too, with a chance that tends to $1$, but after more meetings than among people who can all meet. They call the general question still open.

And the smallest eigenvalue does not tell everything. Now let the amounts at the beginning be any numbers, also negative ones, whose squares have the sum $1$. Movassagh, Szegedy and Wang had supposed that from the worst of *these* beginnings the time is always about $\frac{e\log n}\lambda$, up to a fixed factor. (For the beginnings above they had supposed something else.) [Nikash Gupta](https://arxiv.org/abs/2609.21215) announced in the same month that this is false. The example is simple: everybody knows everybody, except one person who knows only one of them. There $\lambda = 1$, the slowest difference is by far the largest at this single person, and the time is about $\frac e\lambda$, without the logarithm.

For those who listen only to their own kind one asks how long $n$ people on a line need until they come to rest. [Never more than about $n^3$ steps](https://arxiv.org/abs/1211.1909), and [there are lines that need about $n^2$](https://arxiv.org/abs/1406.0769). We have found nothing that says which of the two is right.

:::answer 3
**Does sharing make all equal?** Write down your last answer before you read ours.
:::

:::ours
Sharing never makes anything more unequal: no step of the staircase ever rises, and what has been lost does not come back.

If two glasses always share by halves, all can be made *exactly* equal from every beginning only if the number of glasses is a power of two. Then a good order does it, and if any two can meet, chance finds such an order one day, too. With every other number a good order still makes them as *nearly* equal as one likes. Chance does this, too, if the network is connected. How fast it goes depends on the network and on what one calls equal. A narrow place can make it slow.

If one asks without giving, all agree from every beginning exactly if from any two people two walkers who go back along the arrows can meet. Then they agree on a mean in which each voice has its own weight, and this mean is the same from the first day on.

And if everybody only shares with those who are near to them, groups can remain that never hear of each other again. *It is not enough to be willing to share. What is different can become equal only where there is still a way between.*
:::
