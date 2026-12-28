title: Home again
question: Must a walk without a plan come home?
design: walks
needs: chances of independent events are multiplied, the mean of a random number, geometric series, induction, the sums of 1/n and of 1/sqrt(n) are infinite
colour: #00617f
form: chapters

# Level again
@ Must heads and tails be level again?

Toss a coin, and take a step to the right for heads and a step to the left for tails. The street is as long as you like in both directions. You begin at home, and you are home again whenever there have been as many heads as tails.

:::piece street
:::

*Toss a few times yourself, then a hundred times.* The curve shows how far to the right you are, and time runs across the page. Every return is marked.

Some walks come home at once and very often. Others wander off after a few steps, and after a thousand tosses they are still on the same side. Such a walk seems to have left for good. Has it?

:::answer 0
**Must a walk without a plan come home?** Write down what you believe now, before you calculate anything. Does it matter how long the walk has been away already? Would it be different with streets in two directions, or for a bird in the air?
:::

## One number, asked for twice

Of course one can throw heads for ever. No law of logic forbids it. But the chance of a hundred heads is $2^{-100}$, and the chance of heads for ever is $0$. In what follows, *surely* means: with the chance $1$. The question is whether you surely come home.

After the first toss you are one house away. So let us ask for something smaller. Let $x$ be the chance that a walker who starts at some house is, sooner or later, one house further to the *left*. The house does not matter, because the street looks the same everywhere.

:::try equation
Find $x$. Look at the first toss, and say in each of the two cases what is still missing.
+++ A hint
After tails the goal is reached. After heads the walker is two houses away from the goal. To get two houses to the left, one must first get one house to the left.
+++ Another hint
From there one must get one house to the left *once more*, with new tosses that know nothing of the old ones. What is the chance that both succeed?
+++ Ours
With the chance $\frac12$ the first toss is tails, and the goal is reached. With the chance $\frac12$ it is heads. Then the walker needs one house to the left, and after that one more. Each of the two has the chance $x$, and the second begins with new tosses. So both succeed with the chance $x^2$, and
$$x = \frac12 + \frac12\,x^2 .$$
This is $x^2 - 2x + 1 = 0$, or $(x - 1)^2 = 0$. So $x = 1$.
:::

An equation of three terms, and it has only one solution. *Whoever walks by tosses of a fair coin is surely, at some time, one house further to the left.* In the same way they are surely one house further to the right.

:::law The walk on the line
A walker who goes right or left by a fair coin surely comes home. They come home again and again without end, and they visit every house on the street infinitely often.
:::

:::try everywhere
Prove the three statements from $x = 1$.
+++ A hint
For the second one: what does the walker know, on coming home, of the steps before?
+++ Ours
*Home once.* After the first step the walker is one house to the right or one house to the left. From the right they surely get one house to the left, and from the left one house to the right.

*Again and again.* At home the walk begins afresh, with new tosses. So a second return has the chance $1 \cdot 1$, and $k$ returns have the chance $1$, for every $k$. If one of countably many things that each have the chance $0$ is to happen, the chance is still $0$. So surely there is no $k$ at which it stops.

*Every house.* To reach the seventh house on the left, one has to get one house to the left seven times. Each of them surely happens. From there the walker surely comes home, because that is the same task in the other direction, and then everything begins again.
:::

## A coin that is a little bent

Now bend the coin, so that it shows heads with the chance $p$ and tails with the chance $q = 1 - p$, and let $p$ be larger than $q$. The equation is then
$$x = q + p\,x^2 ,$$
and it has *two* solutions, $x = 1$ and $x = \frac qp$. Only one of them can be the chance. An equation says what a number has to satisfy, and not which number it is.

:::try bent
Which solution is it? Let $x_n$ be the chance to be one house further to the left within $n$ tosses. It grows with $n$, and it tends to $x$.
+++ A hint
Compare $x_{n+1}$ with $q + p\,x_n^2$. Begin with $x_0 = 0$.
+++ Ours
To succeed within $n + 1$ tosses one needs tails at once, or heads and then two successes that together take at most $n$ tosses. Then each of the two takes at most $n$. So $x_{n+1} \le q + p\,x_n^2$.

Now $x_0 = 0 \le \frac qp$. And if $x_n \le \frac qp$, then $x_{n+1} \le q + p \cdot \frac{q^2}{p^2} = q\left(1 + \frac qp\right) = \frac qp$, since $p + q = 1$. So all $x_n$ are at most $\frac qp$, and so is $x$. As $\frac qp < 1$, the chance is $x = \frac qp$.
:::

So of two solutions the chance is the *smaller* one. We shall need this again.

In the other direction, to the right, the letters $p$ and $q$ change places. The solutions are $1$ and $\frac pq$, and the second is larger than $1$. So one house to the right is reached surely. Together this gives the chance to come home:
$$p \cdot \frac qp + q \cdot 1 = 2q .$$
For a coin with $51\%$ heads that is $98\%$. The smallest bend turns "surely" into "probably", and after some last visit home the walker never comes back. In what follows the coin is fair.

# The long wait
@ How long does it take?

You surely come home. Then the time that it takes should be some number, on average. Let us look for it.

Toss twenty times. Heads and tails are level *at the end* in
$$\binom{20}{10} = 184\,756$$
of the $2^{20} = 1\,048\,576$ cases. That is $17.6\%$. And how likely is it that in twenty tosses they are level *not even once* after the start? One would have to count the walks that always stay on one side. There are $184\,756$ of them.

Is that an accident?

:::try four
Take four tosses. Write down the walks that are at home at the end, and those that never come home. Use $+$ for heads and $-$ for tails.
+++ Ours
At home at the end: $+{+}{-}{-}$, $+{-}{+}{-}$, $+{-}{-}{+}$, and the same three with the signs exchanged. That is six.

Never at home: $+{+}{+}{+}$, $+{+}{+}{-}$, $+{+}{-}{+}$, and the same three with the signs exchanged. Again six. The other four walks come home after two tosses and are away at the end.
:::

## Cut and move

Two sets with the same number of things should have a reason for it, a rule that makes one out of the other. Here is a rule that one can carry out with scissors.

:::piece cut
:::

*Take a walk that ends at home. Cut it where it is lowest for the first time. Turn the front part round, so that it is read from right to left, and join it to the end.* Try several walks. Then look at the result, and find the place of the cut in it.

:::try result
What do all results have in common? And how does one get the first walk back from the result?
+++ A hint
How deep does the first walk go? How high does the new one end?
+++ Another hint
Let the lowest height be $-m$. The front part went down from $0$ to $-m$. Turned round, it goes up by $m$. So the new walk ends at the height $2m$. At which height is the joint?
+++ Ours
*The new walk never goes below its start.* It begins at the lowest place of the old one. The back part never goes below this place, and it ends higher by $m$. The front part, turned round, runs from there up by another $m$, and it stays above its beginning: read forwards, it reached the height $-m$ only at its last moment.

*One can go back.* The new walk ends at the height $2m$, and the joint is at the height $m$. After the joint the walk is always higher than $m$. So the joint is the *last* place where the walk has half of its final height. Cut there, turn the back part round, and put it in front.

So each walk that ends at home belongs to exactly one walk that never goes below its start, and each of those is reached: cut it at that place, and one gets a walk that ends at home, with its first lowest place just there.
:::

So as many walks end at home as never go below their start. One small step is missing, for a walk that never goes below $0$ may still touch it.

:::try lift
Let the number of tosses be $2n$. Show that as many walks never come home as never go below their start.
+++ A hint
Among the walks that never come home take those that stay on the right. They begin with a step to the right. What is left if you take this step away?
+++ Another hint
What is left are $2n - 1$ steps that never go below their own start. Can they end at the height $0$?
+++ Ours
The walks that never come home are on the right or on the left all the time, equally many on both sides. Those on the right consist of a step to the right and $2n - 1$ steps that never go below their start.

A walk of $2n - 1$ steps that never goes below its start ends at an odd height, so at $1$ or higher. Therefore one more step may go up *or* down, and it still does not go below. So there are twice as many such walks with $2n$ steps as with $2n - 1$.

Twice as many on both counts. So the two numbers are equal.
:::

:::law Home, and never home
Toss a fair coin $2n$ times. The chance to be level at the end is the same as the chance never to be level after the start. Both are
$$a_n = \binom{2n}{n}\frac1{4^n} .$$
:::

## How slowly it falls

One can write $a_n$ as a product, $a_n = \frac12 \cdot \frac34 \cdot \frac56 \cdots \frac{2n-1}{2n}$, because from $a_{n-1}$ to $a_n$ one multiplies by $\frac{(2n-1)(2n)}{4n^2}$. This product tends to $0$. But how fast?

:::try size
Show that $\frac1{4n} \le a_n^2 \le \frac1{2n+1}$ for $n \ge 1$.
+++ A hint
Write $a_n^2$ as a product of squares. For the upper bound compare $(2k-1)(2k+1)$ with $(2k)^2$. For the lower bound compare $(2k-1)^2$ with $(2k-2)\,2k$.
+++ Ours
*Above.* We have $a_n^2\,(2n+1) = \frac{1 \cdot 3}{2 \cdot 2} \cdot \frac{3 \cdot 5}{4 \cdot 4} \cdots \frac{(2n-1)(2n+1)}{2n \cdot 2n}$, and each factor is less than $1$, because $(2k-1)(2k+1) = 4k^2 - 1$.

*Below.* Take the first factor $\frac14$ apart. For $k \ge 2$ we have $(2k-1)^2 > (2k-1)^2 - 1 = (2k-2)\,2k$, so $\frac{(2k-1)^2}{(2k)^2} \ge \frac{2k-2}{2k} = \frac{k-1}k$. The product of these from $2$ to $n$ is $\frac1n$. So $a_n^2 \ge \frac14 \cdot \frac1n$.
:::

So $a_n$ lies between $\frac1{2\sqrt n}$ and $\frac1{\sqrt{2n}}$. After a million tosses $n$ is $500\,000$, and $a_n$ is about $0.0008$. Of $1250$ people who toss, one has on average not come home even once.

:::read R:dev.ana.series.stirling.pack-of-cards | How is a sum compared with an integral?
More exactly $a_n$ is about $\frac1{\sqrt{\pi n}}$. Open it if you want to know what a circle has to do with coins.
:::

Now for the mean time. Here is a way to get it from the chances of waiting. The time $T$ is the number of moments $t = 0, 1, 2, \dots$ at which one is still waiting. So its mean is the sum of the chances to be still waiting at these moments.

:::try wait
What is the mean time until the first return?
+++ A hint
At an odd moment nobody can come home. So the chance to be waiting after $2n + 1$ tosses is the same as after $2n$.
+++ Ours
The chance to be still waiting after $2n$ tosses is $a_n$, and so it is after $2n + 1$. The mean is
$$2\,(a_0 + a_1 + a_2 + \cdots) \ge 2 + \frac1{\sqrt1} + \frac1{\sqrt2} + \frac1{\sqrt3} + \cdots ,$$
and this sum is infinite. *There is no mean time.* The wait surely ends, and on average it is longer than every number.
:::

If one stops at the latest after a hundred tosses, the mean time is $15.9$. If one stops after a thousand it is $50.5$, and after ten thousand $159.6$. The number does not settle. It grows because of the few who are away for a very long time.

## The last time

Two players of equal strength play one game each day, for $364$ days, and we note who leads. On which day are they level for the last time in the year?

One might think: as they are level again and again without end, the last time should be shortly before the end. Try it with four games. The last tie comes after $0$, $2$ or $4$ games in $6$, $4$ and $6$ of the $16$ cases. The middle is the *least* probable.

:::try last
Let there be $2n$ games. How likely is it that the last tie comes after exactly $2k$ of them? Then show: the chance that they are never level in the second half of the year is at least one half.
+++ A hint
Cut the year at the last tie. What has to happen before it, and what after it?
+++ Ours
They have to be level after $2k$ games, which has the chance $a_k$. From then on they must not be level in $2n - 2k$ further games, which has the chance $a_{n-k}$. The two parts know nothing of each other. So the chance is $a_k\,a_{n-k}$.

This does not change when $k$ and $n - k$ are exchanged. So the last tie is as likely to be in the first half as in the second. As it is in one of them, or exactly in the middle, the first half together with the middle has the chance of at least one half.
:::

For $364$ days the chance is $50.2\%$ that one of the two is in the lead in the whole second half of the year, although both play equally well. And in about one year out of ten the last tie falls within the first eight days. Whoever sees such a year will look for reasons, for a better coach or a broken spirit. There need not be any.

# Once, on average
@ What happens between two visits home?

The mean time is infinite. The calculation has shown it, but not why it must be so. Let us look at what the walker does while we wait.

First make the street finite, by bending it into a ring of houses. The walker goes from house to house as before. Call the way from one visit home to the next a *round*, and count how often each house is visited in a round.

:::piece ring
:::

*Let the walker make a few rounds step by step, then a thousand at once.* The bars show the visits per round, on average. Before you press: which houses will be visited most, those near home or those far from it?

:::try guess
What do you see? Then try to say why it is strange.
+++ Ours
All bars tend to the same height, $1$. The house on the opposite side is visited as often as the one next door.

It is strange because in at least half of all cases a round never sees the opposite half of the ring. The neighbours are reached far more often. So those rare rounds that reach the far house must visit it many times.
:::

## Read the way backwards

Let us prove it, and at once for many more things than rings. All we need is a net of places in which every place has the same number $r$ of streets, and every street can be walked in both directions. The walker chooses each time among the $r$ streets with equal chances. And we suppose that the walker surely comes from every place to every other.

Fix a place $z$ other than home. Let $p$ be the chance that a round visits $z$ at all. Let $q$ be the chance that a walker who starts at $z$ gets home *before* coming back to $z$.

:::try reverse
Why is $p = q$?
+++ A hint
Look at the ways from home to $z$ that touch home only at the beginning and $z$ only at the end. Read one of them backwards.
+++ Ours
$p$ is the sum of the chances of all ways from home to $z$ that touch home only at the beginning and $z$ only at the end. Read backwards, such a way leads from $z$ to home, and it touches $z$ only at the beginning and home only at the end. In this manner one gets all the ways that make up $q$, each once. A way with $n$ steps has the chance $\frac1{r^n}$ in both directions. So the sums are equal.
:::

:::try once
Show that a round visits $z$ exactly once on average.
+++ A hint
Suppose that the round has reached $z$. With what chance is this visit the last one in the round?
+++ Ours
The round reaches $z$ with the chance $p$. When the walker is at $z$, they get home before the next visit to $z$ with the chance $q = p$. So each visit is the last one with the chance $p$. Then the number of visits, once $z$ has been reached, is on average $1 + (1-p) + (1-p)^2 + \cdots = \frac1p$. Together this is $p \cdot \frac1p = 1$.
:::

The number $p$ has cancelled. Rare visitors stay long, and the two effects are in balance to the last digit.

:::law The mean time home
In a net with the same number of streets at every place, at least one, all to be walked in both directions, let the walker surely come from each place to each other. Then between two visits home every other place is visited once on average, and the mean time from one visit home to the next is *the number of places*.
:::

For each step of a round leads to some place. Count home once, for the end of the round, and each other place once on average.

So this is why the wait on the long street has no mean. *There are infinitely many houses, and on average each of them has its turn.* Also the house with the number one million is visited once on average before you are back. The first step leads to its side with the chance $\frac12$. From the first house the chance to reach it before home is one in a million: on the line this chance is, at each house, the mean of its values next door, so it grows evenly from house to house. So one round out of two millions gets there, and then the house is visited two million times on average.

## A cube with colours

Take a Rubik's cube in its solved state, and twist it blindly. In each step choose one of the six faces and turn it by a quarter to the right, by a quarter to the left, or by a half. That makes $18$ turns, all with the same chance. How long does it take, on average, until the cube is solved again by accident?

:::try cube
Answer the question. What are the places and the streets? Why does the walker surely come home? The cube has $43\,252\,003\,274\,489\,856\,000$ positions that can be reached by turning.
+++ A hint
Every turn can be undone by a turn. For the certain return: from each position there is some way home, and there are only finitely many positions.
+++ Ours
The places are the positions. From each of them $18$ streets lead to other positions, one for each turn, and each turn is undone by a turn of the same kind, so the streets go in both directions.

*The walker surely comes home.* There are finitely many positions, so there is a number $L$ such that from each of them some way of at most $L$ turns leads home. The chance to take just this way is at least $\varepsilon = 18^{-L}$. So in each lot of $L$ turns the walker fails with a chance of at most $1 - \varepsilon$, and $k$ lots in a row fail with a chance of at most $(1-\varepsilon)^k$, which tends to $0$. The same holds for every other position as the goal.

So the mean time is the number of positions, exactly $43\,252\,003\,274\,489\,856\,000$ turns.
:::

With one turn each second this is about a hundred times the age of the universe. We have not used anything about the cube except the number of its positions, and that a turn can be undone.

A finite net therefore holds no secret for our question. In it the walker surely comes home, and the mean time is a number. In an infinite net of this kind the mean time is infinite even if they surely come home. The question that remains is this "if".

:::answer 1
**Must a walk without a plan come home?** What do you say now about the line, about finite nets, about the time? Which of your proofs would still work in a town with streets in two directions?
:::

# Two coins and three
@ How often is one at home?

In a town with streets in two directions and four ways to go at every corner, the first argument breaks down. To get "one house to the left" has no meaning there, because there are many corners to the left. We need another number that tells whether a walker comes back, one that can be found by counting.

Let $F$ be the chance to come home at all after the start, in any net you like. At each return the walk begins afresh. So the chance of at least $k$ returns is $F^k$.

:::try count
Let $u_t$ be the chance to be at home after $t$ steps, with $u_0 = 1$. Find the mean number of visits home, the start included, in two ways. What do you learn for $F < 1$, and what for $F = 1$?
+++ A hint
A mean number of visits is a sum of chances. Sum over the moments $t$. Then sum over the first visit, the second, the third.
+++ Ours
*By moments:* at the moment $t$ there is a visit with the chance $u_t$. So the mean number is $u_0 + u_1 + u_2 + \cdots$.

*By visits:* a visit with the number $k + 1$ takes place with the chance $F^k$. So the mean number is $1 + F + F^2 + \cdots$.

For $F < 1$ this is $\frac1{1-F}$, a finite number. For $F = 1$ it is infinite.
:::

:::law The number of visits
Let $u_t$ be the chance to be at home after $t$ steps, and $F$ the chance to come home after the start. Then
$$u_0 + u_1 + u_2 + \cdots = 1 + F + F^2 + \cdots .$$
So the walker surely comes home if and only if the sum of the chances to be at home is infinite. If the sum is finite, it is $\frac1{1-F}$.
:::

For the line we know the chances: $u_{2n} = a_n \ge \frac1{2\sqrt n}$. Their sum is infinite. So here is a second proof that heads and tails are level again, and this one does not need a left and a right.

:::try fifty
Bend the coin again, to $51\%$ heads. How often are heads and tails level, on average, if one tosses for ever? And with $60\%$?
+++ Ours
The chance of a return was $F = 2q$. So the mean number is $\frac1{1 - 2q} = \frac1{p - q}$, because $1 = p + q$. For $51\%$ this is $\frac1{0.02} = 50$, with the start included, and for $60\%$ it is $5$. For the fair coin it is infinite.
:::

There is a trap here. One could think that the law says something quite general: if infinitely many things have chances with an infinite sum, then infinitely many of them happen.

:::try trap
That is false. Toss a fair coin until the first heads, and let $N$ be the number of tosses. Somebody pays you $2^N$ coins, one by one. Look at the things "I get at least one coin", "I get at least two coins", and so on. What is the sum of their chances, and how many of them happen?
+++ Ours
The number of coins is the number of these things that happen. So the sum of the chances is the mean number of coins, and that is $2 \cdot \frac12 + 4 \cdot \frac14 + 8 \cdot \frac18 + \cdots = 1 + 1 + 1 + \cdots$, which is infinite. But surely heads comes at some time, and then you get finitely many coins.

An infinite mean does not say that the number is ever infinite. For the walker it does, and the reason is the new beginning at each visit: the chances for the number of visits are $1, F, F^2, \dots$, and with $F < 1$ their sum cannot be infinite.
:::

## The town

Now to the town. At each corner one goes north, south, east or west, each with the chance $\frac14$. How likely is it to be at home after $2n$ steps? One could count all closed ways. But turn the map by half a right angle, and nothing has to be counted.

:::piece coins
:::

*Toss a few times and watch the walker on the turned map.* The first coin says whether they go up or down on the page, and the second coin says left or right. So each step goes along a street of the turned town. The two rows below mark the moments at which the first coin is level, and those at which the second one is. The gold marks are the moments at which both are.

:::try town
What is $u_{2n}$ in the town, and does the walker surely come home?
+++ A hint
Let the walker be at the corner $(x, y)$. How do $x + y$ and $x - y$ change in each of the four steps?
+++ Ours
A step changes $x + y$ by $1$ or $-1$, and $x - y$ too. The four steps give the four pairs of signs, each once. So $x + y$ and $x - y$ are the leads of two fair coins that know nothing of each other. The walker is at home when both are $0$. So
$$u_{2n} = a_n \cdot a_n \ge \frac1{4n} .$$
The sum of the numbers $\frac1n$ is infinite. So the walker surely comes home.
:::

It is a narrow escape. The sum of $\frac1n$ is infinite, but it grows extremely slowly. In a million steps the walker is at home $5.2$ times on average, with the start included. Somebody who only watches would hardly believe that it goes on for ever.

## A third coin

Now three people toss a coin each, all at the same moment, again and again. Each coin is level infinitely often. Any two of the coins are level *at the same moment* infinitely often, as we have just seen. And all three?

:::try three
Decide it. You will need that $\frac1{(2n+1)^{3/2}}$ is at most the area under the curve $y = \frac1{(2x+1)^{3/2}}$ between $n - \frac12$ and $n + \frac12$, because the curve bends upwards.
+++ A hint
Now $u_{2n} = a_n^3$. Use $a_n^2 \le \frac1{2n+1}$, and take $n = 1$ apart.
+++ Ours
The chance that all three are level after $2n$ tosses is $a_n^3 \le \frac1{(2n+1)^{3/2}}$. For $n = 1$ it is $\frac18$. The rest is at most the area from $\frac32$ to infinity, and this is $\frac1{\sqrt{2 \cdot \frac32 + 1}} = \frac12$. So the sum over all $n \ge 1$ is at most $\frac58$, and with the start it is at most $\frac{13}8$. It is finite. So $\frac1{1-F} \le \frac{13}8$, and $F \le \frac5{13}$.

*The three coins are never level together again with a chance of at least $\frac8{13}$.* Surely there is a last time.
:::

Each coin comes back without end. Each pair does. The three together do not. Nothing in the single rows of marks warns of it.

Three coins are a walker in space who moves along three directions at the same time, from the middle of a cube to one of its eight corners. A walker in a tower of streets, who goes north, south, east, west, up or down, is a different one. There the trick with the coins does not work, since six is not $2 \cdot 2 \cdot 2$. We must leave this walker waiting. We shall come back for them with a better tool.

:::read R:dev.ana.series.blocks.over-the-edge | How can one see whether an infinite sum has a value?
Why the sum of $\frac1n$ is infinite, and what it can do for a pile of books. Open it if the border between $\frac1n$ and $\frac1{n^{3/2}}$ is new to you.
:::

# A string round two nails
@ Is it only a matter of directions?

One direction, two directions, three. It looks as if the walker were lost as soon as there are enough directions to go. But look at a string.

There is a nail in the wall. Hold one end of a string still, and lead the other end round the nail and back to your hand. Do it again and again, and let a coin decide each time whether you go round clockwise or the other way. If you pull, the string comes loose when there were as many turns one way as the other. That is the walk on the line, so the string will surely come loose, again and again.

Now drive in a second nail. In each step choose one of the two nails and one of the two directions, all four with the same chance.

Write $a$ for a turn round the left nail, clockwise, and $a^{-1}$ for one in the other direction. Write $b$ and $b^{-1}$ for the right nail. Then the string is a word such as $a\,b\,b\,a^{-1}$. Neighbours that undo each other can be taken away, so $a\,b\,b^{-1}\,a^{-1}$ becomes $a\,a^{-1}$ and then nothing: the string is loose.

:::piece string
:::

*Wind it step by step.* On the left is a map that counts only the turns round each nail. On the right is a map that keeps the whole word. The same steps are drawn on both.

:::try commutator
Find four steps after which the number of turns is $0$ for both nails, and the string is not loose.
+++ Ours
For instance $a\,b\,a^{-1}\,b^{-1}$. Each nail has been gone round once in each direction. But no two neighbours undo each other. On the left map the walker is at home, on the right map not.
:::

Can such a string not come loose in some cleverer way, without two neighbours that undo each other? Stretch a line from each nail straight down to the floor. Follow the string and write down a letter whenever it crosses a line, $a$ or $b$ with the direction of the crossing. If one moves the string without lifting it over a nail, crossings appear and disappear only in pairs, when a loop is pushed over a line or pulled back. Such a pair stands side by side, and its two crossings undo each other. So whatever one does, the word changes only by pairs of neighbours that undo each other.

On the right map such a pair is a step along a street and straight back. It does not change the place at which one arrives. So the place on the right map depends on the string alone, and *the string is loose exactly when the walker is at home there*.

## The equation comes back

On the right map there are four streets at every place, just as in the town. But there are no round trips. Whoever wants to come home has to go back by the streets by which they came.

:::try tree
What is the chance that the string comes loose again after the start? How often is it loose, on average, if one winds for ever?
+++ A hint
Let $x$ be the chance that a word gets shorter by one letter sooner or later. From a place other than home one street leads towards home and three lead away.
+++ Another hint
$x = \frac14 + \frac34\,x^2$. You have seen such an equation, with a bent coin.
+++ Ours
With the chance $\frac14$ the next step undoes the last letter. With the chance $\frac34$ the word becomes longer, and then two letters have to go, one after the other. So $x = \frac14 + \frac34\,x^2$. This is the equation of the bent coin with $p = \frac34$ and $q = \frac14$. Of its solutions $1$ and $\frac qp = \frac13$ the smaller one is the chance, for the same reason as before. So $x = \frac13$.

The first step always makes a word of one letter. So the string comes loose again with the chance $F = \frac13$. It is loose $\frac1{1-F} = \frac32$ times on average, with the start included.
:::

:::law Two nails
Wind a string at random round two nails. The number of turns is $0$ for both nails at the same time infinitely often, surely. But the string is loose only finitely often, surely, and with the chance $\frac23$ it never comes loose again after the first step.
:::

:::try both
Why is the first part true?
+++ A hint
What kind of walk do the two numbers of turns make?
+++ Ours
Each step changes one of the two numbers by $1$ or $-1$, and the four possibilities have the same chance. So the pair of numbers is the walker in the town, and they surely come home, again and again.
:::

So it is not a matter of directions alone. Both walkers have the same four choices in each step, and even make the same choices. The left map is what remains of the right one when the order of the letters is forgotten. *Whoever forgets the order comes home. Whoever has to undo everything in the right order is lost.*

What is the difference between the maps? There is more room on the right. Within $n$ steps of home the town has $2n^2 + 2n + 1$ corners, and the right map has $2 \cdot 3^n - 1$ places. That may be a reason, but it is not a proof. What about a net that has no pattern at all? There we can calculate neither the sum of the $u_t$ nor an equation for $x$.

:::answer 2
Two walkers come home, the one on the line and the one in the town. Two do not, the one with three coins and the one with the string. **Must a walk without a plan come home?** What would you look at, in a net that you have never seen, in order to decide?
:::

# A rectangle of squares
@ What are the chances in a net without a pattern?

Here is a rectangle, $33$ wide and $32$ high, cut into nine squares of nine different sizes. Zbigniew Moroń published it in 1925. We shall use it as a town.

The horizontal lines are the places. There are six: the top, the bottom, and four inside. Each square is a street that joins the line on which it hangs with the line on which it stands. So three streets leave the line at the height $14$: the square $18$ leads up to the top, the square $14$ down to the bottom, and the small square $4$ to the line at the height $10$. The walker chooses at each line among the squares that touch it, all with the same chance.

:::piece squares
:::

*Leave the sliders alone for now. Send walkers off from one of the four inner lines, and see how many of them reach the top before the bottom.*

:::try observe
Compare the shares with the height of the line from which the walkers started. What do you guess?
+++ Ours
From the height $10$, about $31\%$ reach the top first, and $\frac{10}{32} = 0.3125$. From the height $17$ it is about $53\%$, and $\frac{17}{32} = 0.531$. It seems that *the chance is the height*, if the whole rectangle has the height $1$.
:::

This should be surprising. The walker knows nothing of sizes. The large square and the small one are chosen with the same chance. And yet they find their way by the heights, as if the rectangle had been drawn for this purpose.

## Why the chance is the height

:::try harmonic
Let $h(z)$ be the chance to reach the top before the bottom from the line $z$. What does the first step tell about $h(z)$, for an inner line? And why do the true heights in the drawing obey the same rule?
+++ A hint
For the second question take an inner line. The squares above it and the squares below it together have the same width, namely the length of the line. And what does the side of a square say about heights?
+++ Ours
*The chance.* After the first step the walker is at one of the neighbours, each with the same chance, and from there everything begins anew. So $h(z)$ is *the mean of its values at the neighbours*. At the top it is $1$ and at the bottom $0$.

*The height.* The squares that stand on the line have the same total width as those that hang from it. The side of a square is its width, and also the difference of the heights of its two lines. So the differences upwards have the same sum as the differences downwards. That means that the height of the line is the mean of the heights of its neighbours. For the line at $14$: $\frac{32 + 0 + 10}3 = 14$.
:::

Both functions are the mean over their neighbours at every inner line. At the top and at the bottom they agree, if the total height is counted as $1$. Must they be equal everywhere?

:::try unique
Show that they are. Look at the difference of the two functions, at a place where it is largest.
+++ Ours
The difference $d$ is also the mean over the neighbours at each inner line, and it is $0$ at the top and at the bottom. Let $m$ be its largest value, taken at some line. If this is an inner line, then all its neighbours have the value $m$ too, for a mean of numbers that are at most $m$ is $m$ only if all of them are $m$. Go on to their neighbours, and so on. At some time one arrives at the top or at the bottom, so $m = 0$. In the same way the smallest value is $0$. So $d$ is $0$ everywhere.
:::

So one can read off a chance with a ruler. Let us read off one more. A walker starts at the *top*. What is the chance $e$ that they reach the bottom before they are at the top again?

:::try escape
Find $e$ from the drawing.
+++ A hint
From the top two squares lead down, to the heights $14$ and $17$. What is the chance from there to reach the bottom first?
+++ Ours
From the height $14$ the bottom comes first with the chance $\frac{32 - 14}{32} = \frac{18}{32}$, and from the height $17$ with the chance $\frac{15}{32}$. The walker takes each with the chance $\frac12$. So $e = \frac12 \cdot \frac{18 + 15}{32} = \frac{33}{64}$.
:::

Look at the sum $18 + 15 = 33$. It is the width of the rectangle. So
$$\text{the number of streets at the top} \cdot e = \frac{\text{width}}{\text{height}} .$$
A narrow and high rectangle is hard to get through. A wide and low one is easy.

## The least area

The rectangle can do something else. Take its four inner lines and move them to wrong heights. *The four sliders do this.* Each square is then drawn with the difference of its two heights as its side. The squares do not fit any more. They overlap, and there are gaps. The sum of their areas is written below.

:::try settle
Move the lines, and try to make the sum of the areas as small as possible. Then press "Let them settle", which puts each line at the mean of its neighbours, again and again. What do you find?
+++ Ours
The smallest sum is $1056$, and it is reached when the squares fit. Then it is the area of the rectangle, $33 \cdot 32$. All other heights give more.
:::

We now prove this, for every finite net. Let the net be connected. Home is one of its places, and some other places form the *border*. In the rectangle the top was home and the bottom was the border. Let $h(z)$ be the chance to be home before the border when one starts at $z$. So $h$ is $1$ at home and $0$ on the border, and everywhere else it is the mean over the neighbours. Let $e$ be the chance that a walker who leaves home reaches the border before coming back.

For any heights $f$ on the places, let $A(f)$ be the sum of $(f(y) - f(z))^2$ over all streets $yz$. It is the total area of the squares.

:::law The least area
Among all heights $f$ that are $1$ at home and $0$ on the border, $A(f)$ is smallest for $f = h$, and
$$(\text{number of streets at home}) \cdot e = A(h) .$$
:::

:::try mixed
Prove it. Write $f = h + g$. Then $g$ is $0$ at home and on the border. Expand the square for each street.
+++ A hint
$A(f) = A(h) + A(g) + 2M$, where $M$ is the sum of $(h(y) - h(z))(g(y) - g(z))$ over all streets. Sort the terms of $M$ by places: with which factor does $g(z)$ occur?
+++ Another hint
$g(z)$ occurs once for each street at $z$, multiplied by the difference of $h$ along this street, seen from $z$. What is the sum of these differences, if $h(z)$ is the mean over the neighbours?
+++ Ours
*Sorting.* For any function $g$ the sum $M$ of $(h(y) - h(z))(g(y) - g(z))$ over all streets is the sum over all places $z$ of $g(z) \cdot s(z)$. Here $s(z)$ is the sum of $h(z) - h(y)$ over the neighbours $y$ of $z$. For a street $yz$ gives $g(z)(h(z) - h(y))$ and $g(y)(h(y) - h(z))$, and these two together are the product. At every inner place $s(z) = 0$, because $h(z)$ is the mean over the neighbours.

*The least value.* Let $f = h + g$ with $g = 0$ at home and on the border. Then $g(z) \cdot s(z)$ is $0$ everywhere, so $M = 0$. Therefore $A(f) = A(h) + A(g) \ge A(h)$.

*Its size.* Now take $g = h$. Then $M = A(h)$. Only home remains in the sum, for on the border $h = 0$. So $A(h) = s(\text{home})$, the sum of $1 - h(y)$ over the neighbours of home. From $y$ one reaches the border before home with the chance $1 - h(y)$, and the walker goes to each neighbour with the same chance. So the sum is the number of streets at home times $e$.
:::

In the rectangle the area is measured in units in which the height is $1$, so it is $\frac{33 \cdot 32}{32^2} = \frac{33}{32}$, and that is $2 \cdot \frac{33}{64}$. It fits.

Four students in Cambridge, Leonard Brooks, Cedric Smith, Arthur Stone and William Tutte, looked in the 1930s for a square that is cut into squares of different sizes. They noticed that the lines and squares obey the laws of an electric current: the lines are the joints of a circuit, the squares are wires, all with the same resistance, and the height is the voltage. So a current, a walker and a carpenter solve the same problem. The current heats the wires as little as it can. The carpenter wants the squares to fit. The walker wants nothing at all.

# The mayor
@ Can one lose a walker by closing streets?

An endless town has streets like squared paper. We know that a walker surely comes home. Now there is a mayor who wants to lose a walker, and the mayor may close streets, as many as they like, infinitely many too, and by any plan. There can be corridors a hundred miles long, spirals, mazes that open outwards. Only two rules hold. The streets are closed before the walker sets out, and at home at least one street stays open. The walker chooses at each corner among the open streets, with equal chances. If a corner has only one, they go back.

Can the mayor arrange it so that the walker perhaps never comes home?

:::piece mayor
:::

*Press a street to close it, and once more to open it.* Here the town ends at a border, four streets away from home. The piece calculates the chance $e$ to reach the border before coming home. As the mayor, you want it to be large.

:::try closing
Can you make $e$ larger than in the open town? Can you make it smaller?
+++ A hint
To make it larger, look at the streets at home. What does a walker do who goes into a blind alley?
+++ Ours
Both are possible. If you close streets that do not end at home, $e$ never becomes larger, and mostly it becomes smaller. If you close a street at home that leads into a poor region, $e$ can become larger again.

With a border two streets away one can calculate it by hand. In the open town $e = \frac34$. Close the three outer streets at the eastern neighbour of home, so that it is a blind alley, and $e = \frac9{16}$. Now close the street from home to it as well. Then the walker does not lose time there any more, and $e = \frac34$ again.
:::

So the chance itself obeys no simple rule. Each closed street changes all the choices around it, and thereby changes everything. But multiply $e$ by the number of open streets at home. In the example one gets $4 \cdot \frac34 = 3$, then $4 \cdot \frac9{16} = \frac94$, then $3 \cdot \frac34 = \frac94$. This product has not become larger. The piece shows it too. Try to raise *it*.

:::try monotone
Show that closing streets never makes the product larger.
+++ A hint
The product is a least area. Which heights are allowed in the town with closed streets, and what happens to the area of given heights when a street is closed?
+++ Ours
Let $f$ be any heights on all corners, $1$ at home and $0$ on the border. In the town with closed streets the same heights are allowed, and the area $A(f)$ is a sum over fewer streets, so it is at most as large. Take for $f$ the best heights of the open town. Then the least area of the closed town is at most $A(f)$, and this is the least area of the open town.

If no open way leads from home to the border, then $e = 0$, and there is nothing to show.
:::

Two chances could not be compared, because the walkers in the two towns do different things. Two least values can be compared at once, because *every plan that is allowed in the large town is allowed in the small one, and costs less there*. This thought goes back to Lord Rayleigh, who used it in a study of musical instruments.

## Move the border away

For the endless town let $e_N$ be the chance to reach the distance $N$ before coming home, where distance is counted in streets on the full squared paper. If a walker never comes home, they surely reach every distance, since among finitely many corners one is home or out sooner or later, as with the cube. So the chance never to come home is the limit of $e_N$.

:::law Closing streets
Let a net have finitely many streets at every place, and let a walker surely come home in it. If streets are closed, by any plan, but not all at home, the walker still surely comes home.
:::

*Proof.* In the full net $e_N \to 0$. So the product with the number of streets at home tends to $0$ too. In the net with closed streets the product is at most as large, for every $N$. There at least one street at home is open. So there, too, $e_N \to 0$. $\square$

*The mayor has lost.* No maze in the plane can hold a walker for ever away from home, and no corridor leads them away for good.

## The plane once more, without counting

If the least area decides, we do not even need the chances $a_n$ for the town. It is enough to find heights with a small area. *Any* heights will do, if they are $1$ at home and $0$ at the distance $N$ and beyond. The least area is smaller still.

:::try even
How many streets lead from the distance $n - 1$ to the distance $n$? Then let the heights fall evenly, by $\frac1N$ from each distance to the next. What is the area?
+++ A hint
At the distance $n$ there are $4n$ corners. Four of them lie straight north, south, east or west of home. How many streets lead inwards from each corner?
+++ Ours
From the four corners on the axes one street leads inwards, from the $4n - 4$ others two. Together these are $4 + 2(4n - 4) = 8n - 4$ streets. There are no streets between corners at the same distance.

With an even fall each street has a square of the area $\frac1{N^2}$. Up to the distance $N$ there are $4 + 12 + 20 + \cdots + (8N - 4) = 4N^2$ streets. So the area is $4$ for every $N$. We learn that $4 e_N \le 4$. We knew that before.
:::

The even fall wastes area. Far out there are many streets, and each of them has to pay for the fall. It is better to fall steeply near home, where there are few.

:::try slow
Let the heights fall by $d_n$ from the distance $n - 1$ to the distance $n$, with $d_1 + \cdots + d_N = 1$. Choose the $d_n$ so that the area tends to $0$ when $N$ grows.
+++ A hint
The area is the sum of $(8n - 4)\,d_n^2$. Try to make $(8n-4)\,d_n$ the same for all $n$.
+++ Ours
Let $S_N = \frac14 + \frac1{12} + \frac1{20} + \cdots + \frac1{8N-4}$, and $d_n = \frac1{(8n-4)\,S_N}$. These falls have the sum $1$. The area is the sum of $(8n-4) \cdot \frac1{(8n-4)^2 S_N^2}$, and that is $\frac{S_N}{S_N^2} = \frac1{S_N}$. The sum $S_N$ grows beyond all bounds, for $\frac1{8n-4} \ge \frac1{8n}$. So the area tends to $0$.
:::

So $4e_N \le \frac1{S_N} \to 0$. This proves again that a walker in the plane surely comes home, and now no single way has been counted. Together with the law it holds for every town that is cut out of squared paper.

The proof also shows how slow it is. With $\frac1{4 S_N}$ as the bound, one has to go to the distance $419$ until this bound promises that at least three of four walkers are home before they get there.

# Up and away
@ Is there room to get lost?

One walker is still waiting, the one in the tower of streets. In endless space, at each corner, they go north, south, east, west, up or down, each with the chance $\frac16$. Do they surely come home?

For the plane it was enough to find *one* plan of heights with a small area. Now we suspect that they may be lost. Then we have to show that *every* plan has a large area. That seems much harder. But there is a way to test all heights at once.

Let $f$ be any heights that are $1$ at home and $0$ far away. Walk from home outwards along any way that goes far enough, and add up the falls. *You always get $1$.* A plan with a small area must have small falls everywhere. So a single way would not show much. But suppose we have very many ways that hardly share a street. On each of them the falls have the sum $1$, and so there have to be many falls.

## A fan

Here are such ways. Stage $0$: throw a die to choose one of the three directions north, east and up, and go one street that way. Stage $1$: choose a direction again, and go two streets. Stage $2$: choose again, and go four streets, and so on, twice as far in each stage.

:::piece fan
:::

*Go from stage to stage, first in the plane, where only two directions can be chosen, and then in space.* The thicker a line, the more probable it is that the way uses it.

Let $w(s)$ be the chance that the way uses the street $s$.

:::try shares
Show that in space no two of the drawn rays share a street. How large is $w(s)$ on a ray of stage $j$, and how many streets have this value?
+++ A hint
After stage $j - 1$ each coordinate is a sum of some of the numbers $1, 2, 4, \dots, 2^{j-1}$, and each of these numbers is used in exactly one coordinate. What do you know about binary numbers?
+++ Another hint
A street tells its own direction, and the sum of the coordinates tells the stage and how far along the ray it lies. So where did the ray begin?
+++ Ours
In the stages before $j$ the walker has gone $1 + 2 + \cdots + 2^{j-1} = 2^j - 1$ streets, whatever the die said. Each step raises the sum of the three coordinates by one. So the sum at a corner tells the stage, and how far the corner lies along its ray. The street tells the direction. So one can go back along it to the corner where the ray began.

And this corner tells the whole way before it. For each of the numbers $1, 2, 4, \dots, 2^{j-1}$ was added to one coordinate, and one reads from the binary digits of the coordinates to which. So the rays of a stage begin at different corners or go in different directions, and no street lies on two rays.

In stage $j$ there are $3^{j+1}$ rays, all with the same chance. So $w(s) = \frac1{3^{j+1}}$, and this holds for $3^{j+1} \cdot 2^j$ streets.
:::

Two rays may *cross* at a corner. That does no harm, because we only count streets.

Now let $f$ be heights that are $1$ at home and $0$ at the distance $N$ and beyond. Write $f_s$ for the fall along the street $s$, in the direction of the fan. On each way the sum of the falls is $1$. So the mean over all ways is $1$ too. In this mean the street $s$ occurs with the weight $w(s)$:
$$\sum_s w(s)\,f_s = 1 .$$

:::try cauchy
What does this say about the area $\sum_s f_s^2$? Use that $\left(\sum w_s f_s\right)^2 \le \sum w_s^2 \cdot \sum f_s^2$, the inequality of Cauchy and Schwarz.
+++ A hint
Calculate the sum of all $w(s)^2$, stage by stage.
+++ Ours
In stage $j$ the squares have the sum $3^{j+1} \cdot 2^j \cdot \frac1{9^{j+1}} = \frac13\left(\frac23\right)^j$. Over all stages this is
$$\frac13\left(1 + \frac23 + \frac49 + \cdots\right) = \frac13 \cdot 3 = 1 .$$
So $1 \le 1 \cdot \sum f_s^2$. Every plan of heights has at least the area $1$, already on the streets of the fan, however far away the border is.
:::

:::law Lost in space
A walker who goes in each step to one of the six neighbouring corners in space does not surely come home. The chance never to come home is at least $\frac16$.
:::

*Proof.* The least area is at least $1$ for every $N$. It is $6 e_N$. So $e_N \ge \frac16$ for all $N$, and so is the limit, the chance never to come home. $\square$

:::read R:dev.lin.nearest.length.at-most-three | What does positivity add?
It proves the inequality of Cauchy and Schwarz in a few lines, and says when the two sides are equal.
:::

:::try mirror
Improve $\frac16$ to $\frac13$, with hardly any work.
+++ A hint
The fan uses only a small part of space. There is room for a second one.
+++ Ours
Take a second fan, with south, west and down. It shares no street with the first. Toss a coin at the beginning to choose one of the two. Then each $w(s)$ is half as large, and there are twice as many streets. So the sum of the squares is $2 \cdot \frac14 = \frac12$. The area is then at least $2$, and $6e_N \ge 2$.
:::

The true value is known: the walker comes home with the chance $0.3405\dots$, so about two out of three are lost. The theorem that a walker surely comes home on the line and in the plane, and not in space, was found by George Pólya in 1921. The fan is due to Peter Doyle and Laurie Snell, who thought of it as a circuit.

And in the plane? There the same fan has $2^{j+1}$ rays in stage $j$, and the sum of the squares is $\sum \frac{2^j}{2^{j+1}} = \frac12 + \frac12 + \cdots$. It is infinite, and the inequality says nothing. It has to be so, for we know that the walker comes home. The two methods fit together like two halves. *A plan of heights with a small area proves the return. A spread of ways with a small sum of squares proves that one can be lost.*

## How little is enough

The proof has used only the streets of the fan. So close all others. At home three streets are left, and the product is still at least $1$. So the chance to be lost is at least $\frac13$. Yet nearly nothing is left of space: up to a distance of about $2^J$ the fan has about $6^J$ streets, and space has about $8^J$, up to constant factors. *In a net in which nearly every street of space is closed, one can still be lost. And in the plane, with every street open, one cannot.*

## Where the thought ends

It has carried us far. It needs three things, and without any of them it breaks.

**Streets must go in both directions.** The bent coin is a walk on the line, the simplest endless net there is. Its streets are the same, but one direction is preferred, and the walker is lost. No area helps, because the proof began with a sum over streets in which both ends counted alike.

**The streets must be closed beforehand.** A mayor who may act while the walker is under way waits until the walker has left home, and then closes the streets at home.

**The walk must begin afresh.** We have used from the first page on that a walker who comes home has forgotten everything. Suppose that they remember, and that they like the streets they know: a street that has been walked before is chosen with twice the weight of a new one. Then all our proofs fail.

And one should not ask too much of a certain return. Take the comb, squared paper on which all streets from east to west are closed except those on one single avenue. By the law a walker on the comb surely comes home. Now let two walkers start together and walk independently. *On trust:* surely there is a last time at which they meet. Manjunath Krishnapur and Yuval Peres proved it in 2004. Each of them comes home infinitely often, but not at the same moment.

## Four problems

You have five tools. The equation for one step nearer. The count of the visits. The way read backwards. A plan of heights with a small area. A spread of many ways. In each of the following problems one of them is enough, sometimes with a small change.

:::try knight
**The knight.** A knight stands in a corner of an empty chessboard and moves at random, each time choosing among all its possible moves with the same chance. How many moves does it take on average until it is in this corner again?
+++ A hint
Here the places have different numbers of streets, from $2$ in the corner to $8$ in the middle. Read ways backwards once more. By what factor do the two chances differ now?
+++ Another hint
Let $r(z)$ be the number of streets at $z$. The chance of a way is the product of $\frac1{r}$ over the places that it leaves. Forwards it leaves home and not $z$, backwards it leaves $z$ and not home. So $r(\text{home})\,p = r(z)\,q$.
+++ Ours
A way from home to $z$ leaves home, and all places in between. Backwards it leaves $z$, and the same places in between. So $r(\text{home})\,p = r(z)\,q$. A round visits $z$ on average $p \cdot \frac1q = \frac{r(z)}{r(\text{home})}$ times. The sum over all places, with home counted once, is $\frac{\text{sum of all } r(z)}{r(\text{home})}$.

On the chessboard the numbers of moves are $2$ on $4$ squares, $3$ on $8$, $4$ on $20$, $6$ on $16$ and $8$ on $16$. The sum is $8 + 24 + 80 + 96 + 128 = 336$. From the corner there are $2$ moves. So the mean is $\frac{336}2 = 168$ moves. That a knight can reach every square is well known, and the certain return follows as for the cube.
:::

:::try meet
**Two walkers.** Two people start at the same corner of the open town. In each step both go to a neighbouring corner, independently of each other. Will they surely meet again? And two walkers in space?
+++ A hint
Forget where they are. Look only at the difference of their places.
+++ Ours
Let $D$ be the place of the first walker as seen from the second. In each step $D$ changes by a step of the first, and then by the opposite of a step of the second. This opposite is again one of the four directions, with equal chances. So after $n$ steps of both, $D$ is distributed like one walker after $2n$ steps. They meet when $D = 0$, and this has the chance $u_{2n} = a_n^2$. When they meet, everything begins afresh, so the law on the number of visits holds for the meetings. The sum of $a_n^2$ is infinite. So they surely meet again, without end.

In space the same argument gives $u_{2n}$ for one walker in space. There the sum is finite, because it is $\frac1{1 - F}$ with $F < 1$. So there surely is a last meeting. On the comb the argument fails, because the comb does not look the same from each of its places, and a difference of places means nothing.
:::

:::try floors
**A thousand floors.** A town has a thousand floors. On each floor there is an endless net of streets like squared paper, and at every corner stairs lead to the same corner of the floor above and of the floor below, where there is one. A walker chooses at each corner among all streets and stairs with equal chances. Do they surely come home?
+++ A hint
Is it more like the plane or more like space? Choose heights that do not notice the floors.
+++ Ours
Give each corner the height that the corner has in the plane, with the slow fall, the same on all floors. Along the stairs nothing falls. So the area is a thousand times the area in the plane, $\frac{1000}{S_N}$. This tends to $0$ as well. The heights are $1$ at home and $0$ at the plane distance $N$ and beyond, and only finitely many corners lie before this border. So the walker surely comes home.

The number of floors does not matter, as long as it is finite. But they may have to wait. This bound says something only when $S_N$ has grown to some hundreds, and $S_N$ grows as slowly as a logarithm.
:::

:::try all
**Everywhere.** In some connected net a walker surely comes home. Show that they surely visit every other place too, and infinitely often.
+++ A hint
Fix a place $z$. Why is the chance $p$ that a round visits $z$ larger than $0$? And what do different rounds know of each other?
+++ Ours
The net is connected, so some way leads from home to $z$. Take a shortest one. It does not come home in between, and it has a positive chance. So a round visits $z$ with a chance $p > 0$. There surely are infinitely many rounds, and each begins afresh. The chance that $k$ rounds in a row miss $z$ is $(1-p)^k$, and this tends to $0$. So after each round $z$ surely is visited again at some time. This gives infinitely many visits.

So in a net where one surely comes home, one surely comes to every place. And in a connected net the choice of the home does not matter. If the walker surely comes back to one place, they visit every other place infinitely often, and so surely come back to that one too.
:::

## Still open

**A walker who remembers.** Let a street that has been walked before have the weight $1 + \delta$, and a new one the weight $1$. In the plane one expects that such a walker surely comes home, for every $\delta > 0$. The walk was introduced by Burgess Davis in 1990, and as far as we know nobody has a proof. In space it is expected that a walker with a small $\delta$ can be lost, and one with a large $\delta$ surely comes home. In January 2026 Dor Elboim and Gady Kozma proved the first half for spaces with at least six dimensions. It sounds as if a liking for known streets could only help to come home. But the least area knows only streets whose weights are fixed in advance.

:::answer 3
**Must a walk without a plan come home?** Give your answer for the last time. A good one says when they do, when they do not, how one can prove the one and the other, and what "surely" does not promise.
:::

:::ours
**Our answer.** At home the walk begins afresh. So either the walker surely comes home, and then without end, or there surely is a last visit. Which of the two it is can be seen from one sum, the chances to be at home at the single moments. On the line and in the plane it is infinite, and the walker comes home. In space, and for the string round two nails, it is finite.

If streets go in both directions and are all alike, one can decide it without knowing a single chance. The number of streets at home times the chance to be lost is a least area. If there are heights that fall from home to far away and cost as little area as one likes, the walker surely comes home. If there are ways to infinity that share their streets rarely enough, they can be lost. Closing streets only makes the area smaller, so nobody who surely comes home can be lost by it.

"Surely" says nothing about the time. If the walker surely comes home, and every place has the same number of streets, each other place is visited once on average before one is home again. If there are infinitely many places, the wait has no mean.
:::

:::found
- A fair coin is surely level again, and a bent one is level $\frac1{p-q}$ times on average
- As many walks end at home as never come home, with a proof by scissors
- Why the last tie of a long contest is seldom in the middle
- The mean time home is the number of places, for a ring, for a cube with colours, and with a small change for a knight
- The sum that decides whether a walker comes home; two coins, and three coins
- A string round two nails comes loose only finitely often
- Chances as heights in a rectangle of squares, and the least area
- In no town cut out of squared paper can a walker be lost
- In space one can be lost, and even on a small part of its streets
:::
