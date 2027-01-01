---
id: dev.prob.chance.tail-sum.double-until-you-win
title: Can infinitely many fair bets make an unfair game?
status: draft
commission: the reading "can-fair-bets-be-unfair" of the inquiry "chance-means" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.chance.tail-sum.double-until-you-win/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.no-equal-weights.mine-or-yours, dev.prob.chance.functional.two-buses, dev.ana.exchange.double-sum.coins-and-debts]
---

A fair coin is tossed again and again, and all tosses are independent of each other. You bet one coin on heads. If heads comes, you win one coin, and you go home.

If tails comes, you have lost one coin. Now bet two. If you win, you are one coin ahead, and you go home. If you lose, bet four, then eight, and so on. Always double, until you win.

Each of these bets is fair. The chance that you are still waiting after $n$ tosses is $\frac1{2^n}$, and this shrinks to zero. And when heads comes at last, you get back all that you lost, and one coin more.

So you have found a way to earn one coin with the chance $1$, out of nothing but fair bets. Tomorrow you do it again.

:::write guess line | Your guess
Is there a mistake? If so, in which sentence?
:::

## Give the plan an end

Something endless is hard to judge. So let the plan end, and see what happens when the end moves away. You make at most $k$ bets, and then you go home in any case. If tails comes $k$ times, you have lost $1 + 2 + \dots + 2^{k-1} = 2^k - 1$ coins.

:::pause
Calculate the average for this game. What would you say about it to a friend who wants to play with $k = 10$?
+++
You win $1$ with the chance $1 - \frac1{2^k}$, and you lose $2^k - 1$ with the chance $\frac1{2^k}$. The average is
$$\left(1 - \tfrac1{2^k}\right) \cdot 1 - \tfrac1{2^k} \cdot \left(2^k - 1\right) = 0 .$$
With $k = 10$ your friend wins one coin in $1023$ of $1024$ evenings on average, and loses $1023$ coins in the one that is left. All the wins of almost three years are gone in one night.
:::

With at most $k$ bets, then, the game is fair. Now move the last bet away, and watch [the one bad evening][^debt].

[^debt]: ![debt]
  The plans with at most $1, 2, 3, 4$ bets. Width is chance, height is win, depth is loss. In each picture the two areas are equal. The debt gets thinner and deeper, and no smaller.

| at most $k$ bets | $1$ | $2$ | $5$ | $10$ |
|---|---|---|---|---|
| chance of the bad evening | $\frac12$ | $\frac14$ | $\frac1{32}$ | $\frac1{1024}$ |
| loss | $1$ | $3$ | $31$ | $1023$ |
| chance times loss | $\frac12$ | $\frac34$ | $\frac{31}{32}$ | $\frac{1023}{1024}$ |

The chance goes to zero. What the evening takes away from the average does not. It comes closer and closer to one whole coin. And now cross out the words "at most $k$ bets". Then in every outcome in which heads comes at last you end with one coin more, and "tails for ever" has the chance $0$ and adds nothing to the average. *For each $k$ the debt is there, in the outcomes in which heads comes after toss $k$. But no single outcome keeps it for ever.* The averages tend to $0$, and the average of the endless game is $1$.

There is your coin.

## A table with two kinds of sums

One can watch the debt leave. The outcome is the number $j$ of the toss with the first heads. It [has the weight $\frac1{2^j}$](/read/dev.prob.chance.no-equal-weights.mine-or-yours), and these weights have the sum $1$. Let $X_n$ be your win in the bet number $n$, negative if you lose. The stake is $2^{n-1}$.

:::pause
What is $X_n$ if the first heads comes at toss $j$? Look at $j = n$, at $j > n$ and at $j < n$. What is its average $E(X_n)$?
+++
If $j = n$, you win $2^{n-1}$. If $j > n$, you lose $2^{n-1}$. If $j < n$, you have gone home and $X_n = 0$.

The outcomes $j > n$ have the weight $\frac1{2^{n+1}} + \frac1{2^{n+2}} + \dots = \frac1{2^n}$ together, as much as the outcome $j = n$ alone. So $E(X_n) = 2^{n-1} \cdot \frac1{2^n} - 2^{n-1} \cdot \frac1{2^n} = 0$. Each bet is fair.
:::

Put $X_n(j)$ times the weight $\frac1{2^j}$ into a table, with a row for each bet $n$ and a column for each outcome $j$.

| | $j = 1$ | $2$ | $3$ | $4$ | $\cdots$ | sum |
|---|---|---|---|---|---|---|
| $n = 1$ | $\frac12$ | $-\frac14$ | $-\frac18$ | $-\frac1{16}$ | $\cdots$ | $0$ |
| $2$ | $0$ | $\frac12$ | $-\frac14$ | $-\frac18$ | $\cdots$ | $0$ |
| $3$ | $0$ | $0$ | $\frac12$ | $-\frac14$ | $\cdots$ | $0$ |
| $4$ | $0$ | $0$ | $0$ | $\frac12$ | $\cdots$ | $0$ |
| sum | $\frac12$ | $\frac14$ | $\frac18$ | $\frac1{16}$ | $\cdots$ | |

Every row has the sum $0$, for the bets are fair. The column $j$ has the sum $\frac1{2^j}$, for the total win is $1$, whatever $j$ is. So by rows the table gives $0 + 0 + 0 + \cdots = 0$, and by columns it gives $\frac12 + \frac14 + \frac18 + \cdots = 1$. Both calculations are correct. [An endless table can have two different totals.](/read/dev.ana.exchange.double-sum.coins-and-debts)

:::pause
Add only the first $k$ rows. What stands in the first $k$ columns, and what stands to the right of them?
+++
In the first $k$ columns the sums are complete, for below row $k$ these columns hold only zeros. They give $\frac12 + \dots + \frac1{2^k} = 1 - \frac1{2^k}$. All $k$ rows together give $0$. So to the right stands $-\left(1 - \frac1{2^k}\right)$.
:::

To the right stands the debt. Each new row pushes it one column further. Whoever adds by rows always has it. Whoever adds by columns walks after it and never meets it.

:::atom prob.chance.false-infinite-sum | Infinitely many fair bets need not be fair
*It is false* that $E(X_1 + X_2 + \cdots) = E(X_1) + E(X_2) + \cdots$ whenever all these averages exist and only finitely many bets are played in each outcome. For the player who doubles, the left side is $1$ and the right side is $0$.
:::

So no sentence of the opening is false. You do win one coin with the chance $1$. What is false is the thought with which one refuses to believe it: *fair bets, however many, make a fair game.*

Look at it from the other side of the table. The bank's bets are as fair as yours, one by one, and it loses a coin every evening. The single bets do not prefer you. *But you decide when it is time to go home.*

If the number of bets has a limit that is fixed beforehand, this helps nobody. Say there are at most $k$ tosses, and each stake depends only on the tosses before it. Then there are only finitely many words of heads and tails, each bet has a finite average, namely $0$, and for a fixed *finite* number of such bets the average of the sum is the sum of the averages. So every plan of this kind is fair.

Try it. You can bear a loss of $7$ coins, say. How often can you go home with a win?

::live prob-chance/own-stakes

*You cannot change the average. You can only change the shape of what lies around it:* many small wins and a rare great loss, or, if you bet on the last toss only and only after a row of tails, two rare results and mostly nothing at all.

## An average that is infinite

Why, then, is nobody rich? If heads comes at toss $j$, you have put $1 + 2 + \dots + 2^{j-1} = 2^j - 1$ coins on the table. So you need a lender who asks no questions. How much do you need on average?

$$\sum_{j \ge 1} (2^j - 1) \cdot \frac1{2^j} = \left(1 - \tfrac12\right) + \left(1 - \tfrac14\right) + \left(1 - \tfrac18\right) + \cdots = \infty .$$

The terms come close to $1$, so the sum passes every bound. *The sure win of one coin is paid for with a loan whose average is infinite.*

This number is finite in every single outcome and has no finite average. Add one coin to it, and you have a famous riddle. A bank tosses a fair coin until the first heads. If it comes at toss $n$, you get $2^n$ coins. How much would you pay to play once?

:::pause
Calculate the average win. How often do you get more than $16$ coins?
+++
$2 \cdot \frac12 + 4 \cdot \frac14 + 8 \cdot \frac18 + \dots = 1 + 1 + 1 + \dots = \infty$. But you get more than $16$ coins only if the first four tosses are tails, and this has the chance $\frac1{16}$.
:::

This is the [Petersburg game][^petersburg]. If averages were all that matters, every price would be worth paying to play it once, however high. Hardly anybody thinks so. Suppose that the bank owns $2^k$ coins and pays no more than it has. Then the average is

[^petersburg]: Nicolas Bernoulli asked the question in a letter in 1713. Daniel Bernoulli's answer appeared in the journal of the Academy of Saint Petersburg, and so the game got its name.

$$1 + 1 + \dots + 1 + 2^k\left(\frac1{2^{k+1}} + \frac1{2^{k+2}} + \cdots\right) = k + 1 .$$

A bank with about a million coins, $k = 20$, makes the game worth $21$ coins. For a bank that is a million times richer it is worth about $41$. *Every single payment is finite. But no bank can promise all of them, and if the payments have any limit, the average is finite.*

::drills bets

## When may one exchange the sums?

When can no debt slip away like this? There are two safe cases, the same as for [tables in general](/read/dev.ana.exchange.double-sum.coins-and-debts).

- *No entry is negative.* Where nobody owes anything, both orders give the same, a number or $\infty$.
- *The entries without their signs have a finite sum.* For bets this means that $E(|X_1|) + E(|X_2|) + \cdots$ is finite. Then, at every outcome with a weight above zero, the bets have a finite sum even without their signs. If one calls the total $0$ where the bets have no sum, which can happen only at outcomes of weight zero, the average of the total is the sum of the averages.

:::pause
Which of the two conditions does the player who doubles break, and how badly?
+++
Both. There are losses. And without the signs each row has the sum $E(|X_n|) = 2^{n-1} \cdot \frac1{2^n} + 2^{n-1} \cdot \frac1{2^n} = 1$. So the sum of all is $1 + 1 + 1 + \cdots = \infty$. The stakes grow just as fast as the chance to need them shrinks.
:::

The first case asks for nothing but signs, and it gives a formula that one uses again and again. How long does one wait for something, on average?

Let $N$ be a number of the kind $0, 1, 2, \dots$ that depends on chance, a waiting time for instance. Often it is easier to say how likely it is that one has to wait *at least* $n$ times than how likely $N = n$ is. [Draw a column of height $N$ for each outcome][^stairs], as wide as its weight. The area of the staircase is the average.

[^stairs]: ![stairs]
  The number of tosses until the first heads. The columns have the widths $\frac12, \frac14, \frac18, \dots$ and the heights $1, 2, 3, \dots$ The rows have the lengths $1, \frac12, \frac14, \dots$

:::pause
Read the area by rows instead of columns. How long is the row at the height between $n - 1$ and $n$?
+++
It runs through all columns that have at least the height $n$. So its length is the chance $P(N \ge n)$. The area is the sum of all rows.
:::

:::atom prob.chance.tail-sum | The mean of a waiting time
Let $N$ take only the values $0, 1, 2, \dots$ on a countable probability space. Then
$$E(N) = P(N \ge 1) + P(N \ge 2) + P(N \ge 3) + \cdots ,$$
where both sides may be $\infty$.
:::

The picture is a proof, once one has said why area by rows is area by columns. *Write each number as a sum of ones.* The number $N(\omega)$ is the sum of the numbers $c_n(\omega)$ for $n = 1, 2, 3, \dots$, where $c_n(\omega)$ is $1$ if $N(\omega) \ge n$ and $0$ otherwise. In the double sum of all $c_n(\omega)\,P(\omega)$ no term is negative. So one may add first over $\omega$, and this gives $P(N \ge n)$.

:::pause
You throw a fair die, each time independently of the others, until a six comes. How often do you throw on average?
+++
You throw at least $n$ times if the first $n - 1$ throws are not a six, and this has the chance $\left(\frac56\right)^{n-1}$. So the average is $1 + \frac56 + \left(\frac56\right)^2 + \cdots = \frac1{1 - \frac56} = 6$.
:::

In the same way one waits $\frac1p$ times on average for something that happens each time with the chance $p > 0$, however the times before came out. For heads this is $2$. So the player who doubles waits only two tosses on average. It isn't the time that ruins the plan. It is the stakes.

::drills waiting

:::write whole-proof proof | The mean of a waiting time
Let $\Omega$ be a set that can be listed, with weights $P(\omega) \ge 0$ of the sum $1$, and let $N$ be a function on $\Omega$ with values in $\{0, 1, 2, \dots\}$. Show without looking back that $E(N) = \sum_{n \ge 1} P(N \ge n)$. Say where you exchange two sums, and why you may.
+++ hint
How many of the numbers $1, 2, 3, \dots$ are at most $N(\omega)$?
+++
Let $c_n(\omega) = 1$ if $N(\omega) \ge n$, and $0$ otherwise. For a fixed $\omega$ exactly the numbers $n = 1, \dots, N(\omega)$ give $1$. So $N(\omega) = \sum_{n \ge 1} c_n(\omega)$. Hence
$$\begin{aligned} E(N) = \sum_\omega \sum_{n \ge 1} c_n(\omega)P(\omega) &= \sum_{n \ge 1} \sum_\omega c_n(\omega)P(\omega) \\ &= \sum_{n \ge 1} P(N \ge n) . \end{aligned}$$
The second step exchanges the sums. This is allowed because no term is negative, and then both sides are equal also if they are $\infty$. In the last step the inner sum contains the weights of all $\omega$ with $N(\omega) \ge n$.
:::

:::recall guess
Every sentence is true. If you were sure that one must be false, you trusted a rule about finitely many bets where there are infinitely many. What is missing is a sentence about the loan. You wrote:
:::

The sums over the bets and over the outcomes are [two limits, and their order matters](/read/dev.ana.exchange.limits.syrup-and-water). What belongs to chance alone is the question that remains: [when may a gambler stop, so that a fair game stays fair?](/read/dev.prob.independence.stopped-sum.first-girl)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For a fixed finite number of bets with finite averages, the average of the sum is the sum of the averages. For infinitely many this needs a reason.
- There are two good reasons: no term is negative, or the terms without signs have a finite sum.
- If a plan wins almost always, multiply the rare loss by its chance. A chance that goes to zero can carry a loss that does not.
- The mean of a waiting time is the sum of the chances that it lasts at least one, two, three times, and so on.
- An average can be infinite although every single outcome is finite.
:::

## Problems

::problem x.prob.chance.bad-luck

:::write best-chance proof | The best chance with a limited loan
You play with a fair coin. Before each toss you choose a stake, a number $\ge 0$. It may depend on all tosses before. There are at most $k$ tosses. If heads comes, you win the stake, and otherwise you lose it. Let $G$ be your total win at the end.

(a) Show that $E(G) = 0$, for every plan.

(b) Your loan has a limit: the plan never lets you fall below $-C$ coins, where $C > 0$. Show that the chance to end with at least one coin ahead is at most $\frac C{C+1}$.

(c) Let $C = 2^k - 1$. Which plan reaches this bound?

(d) You have $1000$ coins and play as often as you like, but with a last toss fixed in advance. How sure can you be to go home with one coin more?
+++ hint
(a) All $2^k$ words of heads and tails are equally likely. Compare two words that differ in only one toss, and in what comes after it.
+++ hint
(b) If $G \ge 1$ with the chance $q$, what is the smallest that $E(G)$ can be?
+++
(a) Let $X_n$ be the win in toss $n$, with $X_n = 0$ if you no longer play. The stake is known from the first $n - 1$ tosses. For each word of $n - 1$ tosses the two ways to go on, heads and tails, are equally likely, and the wins are $s$ and $-s$ with the same stake $s$. So their contributions to $E(X_n)$ cancel, and $E(X_n) = 0$. And $E(G) = E(X_1) + \dots + E(X_k) = 0$, because there are finitely many terms.

(b) Let $q$ be the chance of $G \ge 1$. In all other cases $G \ge -C$. So $0 = E(G) \ge q \cdot 1 - (1 - q)\,C$. This gives $q\,(1 + C) \le C$.

(c) Doubling, beginning with one coin, for at most $k$ tosses. The largest loss is $2^k - 1 = C$, and the chance to win one coin is $1 - \frac1{2^k} = \frac C{C+1}$.

(d) At most with the chance $\frac{1000}{1001}$, whatever your plan is. You never reach it exactly, for with at most $k$ tosses each chance is a whole number divided by $2^k$, and $1001$ is odd. But one can come as close to this as one likes: bet one coin each time until you have $1001$ coins or none, and let the last toss be far away. [A gambler of this kind reaches $1001$ before $0$ with the chance $\frac{1000}{1001}$.](/read/dev.prob.chains.first.last-hour) *With a loan that has a limit there is no sure win. And whoever wants to win a coin with the chance $q < 1$ must risk a loss of at least $\frac q{1-q}$ coins, which grows beyond every bound as $q$ comes close to $1$.*
:::
