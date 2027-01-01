---
id: dev.lin.positive.pace.four-minutes
title: What is the pace of a timetable?
status: draft
commission: the reading "what-becomes-this-when-plus" of the inquiry "positive-matrices" in docs/proposals/levels (issue 3234)
mathematics: dev.lin.positive.pace.four-minutes/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.lin.positive.zeros.three-year-beetles, dev.lin.positive.bounds.ten-numbers]
---

At the station A there is a circle line, and one round takes $2$ minutes. At the station B there is another one with $3$ minutes. Between the stations runs a line: from A to B it takes $3$ minutes, and from B to A $5$ minutes.

[On each of these four trips there is one train.][^stations] At every departure all trains at a station wait for each other, so that everybody can change. Then both of them leave at the same time.

*How often can trains leave? And which of the four trips would you make faster?*

[^stations]: ![stations]
  Two stations and four trips. The numbers are minutes.

:::write guess line | Write your guess
Give a number of minutes, and the trip that you would make faster.
:::

## Waiting

Let $x_A$ and $x_B$ be the times of one departure at A and B. The next departure at A must wait for the train of the circle line, which comes at $x_A + 2$, and for the one from B, which comes at $x_B + 5$. Trains leave as soon as the last one has come. So the next times are
$$x_A' = \max(x_A + 2,\; x_B + 5) ,$$
$$x_B' = \max(x_A + 3,\; x_B + 3) .$$

:::pause
Let both stations begin at the time $0$. Calculate the next four departures.
+++
$(0, 0)$, $(5, 3)$, $(8, 8)$, $(13, 11)$, $(16, 16)$. At A the trains leave after $5$, $3$, $5$, $3$ minutes, and at B after $3$, $5$, $3$, $5$ minutes. *So on average a train leaves every $4$ minutes.*
:::

Can one do it evenly? Let A begin one minute after B, with the times $(1, 0)$. Then the next departures are $(5, 4)$, $(9, 8)$, and so on. *Every four minutes, at both stations.*

:::figure days
Time runs to the right. Above: both stations begin at the time 0. Below: A begins one minute later. The lines are the trains between the stations, and each station has to wait for them. The circle lines are left out, because here they never come later.
:::

::live lin-positive/own-timetable

The number $4$ occurs nowhere among the four trips. Where does it come from?

::drills waiting

## Another way to calculate

Look at the rule once more. A matrix with a column would give $x_A' = 2 \cdot x_A + 5 \cdot x_B$. Here we have a maximum in place of the sum, and a sum in place of the product. Let us write
$$a \oplus b = \max(a, b), \qquad a \otimes b = a + b .$$
Then the rule is $x' = B \otimes x$ with the matrix
$$B = \begin{pmatrix}2 & 5\\ 3 & 3\end{pmatrix} ,$$
where the column says from where and the row says to where.

:::pause
Check that $a \otimes (b \oplus c) = (a \otimes b) \oplus (a \otimes c)$. Which rule of ordinary numbers has no partner here?
+++
$a + \max(b, c) = \max(a + b, a + c)$ is true. But *there is no minus for $\oplus$*: from $\max(5, b) = 5$ one cannot get $b$ back. Whoever comes early leaves no trace.
:::

The [usual name for such a calculation is *tropical*](/atom/geo.tropical.semiring). In our library it is written with the minimum in place of the maximum. One gets from one to the other by changing all signs.

The even timetable $(1, 0)$ satisfies $B \otimes x = 4 \otimes x$. *It is an eigenvector, and the pace $4$ is its eigenvalue.*

In [the readings on positive matrices](/read/dev.lin.positive.direction.any-fraction) all proofs worked without a minus sign between entries of the matrix: averages, inequalities, paths of arrows. So there is hope that Perron's theorem has a partner here.

## A round trip as a proof

Suppose somebody offers a timetable with one departure every $P$ minutes at each station, at the times $x_i, x_i + P, x_i + 2P, \ldots$ Now a train may also be held back, so that it leaves later than it must. No connection is missed exactly if for each trip from $j$ to $i$
$$x_i + P \;\ge\; x_j + b_{ij} .$$

:::pause
Add up these inequalities along the round trip from A to B and back to A. What is left?
+++
From A to B: $x_B + P \ge x_A + 3$. From B to A: $x_A + P \ge x_B + 5$. In the sum $x_A$ and $x_B$ cancel, and $2P \ge 8$ is left. *So $P \ge 4$, whatever the times $x_i$ are.*
:::

This works for every round trip: *$P$ is at least the mean time of its trips.* So one round trip proves that a faster timetable is impossible, and one timetable proves that its pace is possible. For our stations both proofs meet at $4$.

Do they always meet? Here and below there are finitely many stations, at least one. From each station there is a way of at least one trip to each station, also back to itself. If there is no trip from $j$ to $i$, it is left out of every maximum.

:::atom geo.tropical.eigenvalue | The slowest round trip sets the pace
Let there be finitely many stations, at least one, and a way of at least one trip from every station to every station, also to itself. Let $\mu$ be the greatest mean time of a round trip. Then there are departures $x_i$ with
$$\max_j(b_{ij} + x_j) = \mu + x_i \quad\text{for all } i ,$$
and no other number in place of $\mu$ has such $x_i$.
:::

So no average over all trips counts, only the slowest round. It is enough to look at the *simple* round trips, which visit no station twice before they come back. Every other one can be cut into simple ones. If these have $k_1, k_2, \ldots$ trips and the means $m_1, m_2, \ldots$, the mean of the whole is $\frac{k_1m_1 + k_2m_2 + \cdots}{k_1 + k_2 + \cdots}$, and this is at most the greatest $m_r$. The simple ones here have the means $2$ and $3$ for the circle lines, and $\frac{3 + 5}2 = 4$ for the way there and back.

::drills rounds

## Building the timetable

Why is there a timetable with the pace $\mu$? Subtract $\mu$ from the time of each trip. *Now every round trip has a sum of at most $0$*, and the slowest one has exactly $0$. Choose a station $s$ on the slowest round.

:::pause
Let $x_i$ be the greatest sum of a way from $s$ to $i$, where the way without any trip from $s$ to $s$ is allowed, too. Why is there a greatest one? And why is $\max_j(b_{ij} - \mu + x_j) = x_i$?
+++
One can cut round trips out of a way, and this never makes the sum smaller. So only the finitely many ways that visit no station twice need to be compared.

The number $b_{ij} - \mu + x_j$ is the greatest sum of a way to $i$ whose last trip comes from $j$. So the maximum over $j$ is the greatest sum of all ways with at least one trip. The way without a trip is only missing for $i = s$. There the slowest round trip replaces it, because its sum is $0$ as well.
:::

*So one gets the departures by asking for the longest way.* For our stations, begin at B. After subtracting $4$, the trip from B to A has $1$. So $x_B = 0$ and $x_A = 1$. This is the timetable from above.

## What remains, and what is lost

Compare with a primitive matrix without negative entries, for beginnings that are not $0$ and have no negative entry.

| | plus and times | maximum and plus |
|---|---|---|
| one number of growth | yes | yes |
| bounds from every guess | least and greatest ratio, if all entries of the guess are positive | least and greatest difference |
| one kept direction | yes | not always |
| the direction forgets the beginning | yes | not always |
| a larger entry makes the growth larger | always | only if a round with this trip then has a mean above the old pace |

The first line says more than the theorem. If trains leave as soon as the last one has come, [the pace $\mu$ is what every beginning has in the long run][^pace], on average.

[^pace]: Let $T(x)$ be the column with the entries $\max_j(b_{ij} + x_j)$, the next departures after $x$ if nobody is held back, and let $v$ be an even timetable, $T(v) = v + \mu$. Choose numbers $a$ and $b$ with $v + a \le x \le v + b$ at every station. The rule $T$ keeps inequalities, and a common shift stays a common shift. So $v + a + k\mu \le T^k(x) \le v + b + k\mu$. Divide by $k$. At every station the average time of a step tends to $\mu$. As a statement on numbers this holds for all real $x_i$. For real trains the departures must also follow one another in time. If $T(x) > x$ at every station, this stays so, because then every term in every maximum becomes larger from step to step.

Our stations show how the beginning can stay alive. All four trips exist, so nothing corresponds to a zero. But whoever begins with $(0, 0)$ will have the steps $5, 3, 5, 3, \ldots$ for ever. The start is never forgotten.

:::pause
Why? What do the trains between the stations have in common with [the beetles](/read/dev.lin.positive.zeros.three-year-beetles)?
+++
Only the slowest round trip sets the pace, and it has two trips. So its trains have a clock with two hours. The circle lines could mix the hours. But for this beginning their trains never come later than the others, and they have no influence. For other beginnings a circle train can be the last one now and then, but it does not change the pace. *Here only the slowest round counts, for the pace and also for the clock.*
:::

And the last line answers the second question of the beginning. To make a circle line faster is of no use. Make one of the two trips between A and B faster. If the trip from B to A takes $3$ minutes in place of $5$, their mean is $3$. Now the round at B is as slow as they are, and any more money on this line would be wasted.

::drills lost

## A bridge

There is a reason why the two worlds are so alike. Let $h > 0$ and $m = \max(a, b)$. The sum $e^{ha} + e^{hb}$ is at least its greatest term $e^{hm}$ and at most twice this term, also for $a = b$. Take the logarithm and divide by $h$:
$$0 \;\le\; \tfrac1h\ln\left(e^{ha} + e^{hb}\right) - \max(a, b) \;\le\; \tfrac{\ln2}h .$$
And products become sums in the exponent. So take the ordinary matrix with the entries $e^{hb_{ij}}$, and $0$ for a missing trip, and its ordinary Perron number $\rho_h$.

:::atom lin.positive.log-limit | From sums of products to the greatest sum
Let there be $n \ge 1$ stations and a way of at least one trip from each to each, also to itself, and let $\mu$ be the greatest mean time of a round trip. Then $\mu \le \frac1h\ln\rho_h \le \mu + \frac{\ln n}h$ for every $h > 0$. So $\frac1h\ln\rho_h$ tends to $\mu$.
:::

For our stations $\frac1h\ln\rho_h$ is $4.23$ for $h = 1$, $4.04$ for $h = 2$ and $4.0007$ for $h = 5$. *The timetable is what a positive matrix looks like from very far away.*

:::write whole-proof proof | One round and one timetable
Let $b_{ij}$ be the time of the trip from $j$ to $i$, let $P$ be a number, and let the departures $x_i$ satisfy $x_i + P \ge x_j + b_{ij}$ for all trips. Prove without looking back that $P$ is at least the mean time of every round trip. When is it equal to it?
+++ hint
Write the inequalities for all trips of the round, one below the other.
+++
Let the round trip visit the stations $i_0, i_1, \ldots, i_k = i_0$. For each of its trips $x_{i_l} + P \ge x_{i_{l-1}} + b_{i_li_{l-1}}$. Add these $k$ inequalities. Each station of the round occurs on both sides equally often, so all $x$ cancel. This gives $kP \ge$ the total time of the round. So $P$ is at least the mean.

Equality holds exactly if it holds in each of the $k$ inequalities. *Then no train on this round waits at any station.*
:::

:::recall guess
Trains can leave every $4$ minutes, at A one minute after B. The slowest round trip decides, and this is the way from A to B and back, with $8$ minutes for two trips. So one of these two trips should become faster, and it does not matter which one. All the money that is spent on the circle lines is lost, as long as the line between the stations is slower. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If everybody waits for the last one, plus becomes maximum, and a product becomes a sum.
- If all wait for each other and leave as soon as the last one has come, the system has in the long run the pace of its slowest round. With longer waiting it can only be slower.
- A round shows what is impossible, and a timetable shows what is possible.
- A proof without a minus sign can often be carried over to a world without a minus sign.
:::

The book *Max Plus at Work* by Heidergott, Olsder and van der Woude treats the timetables of whole railway nets in this way.

## Problems

:::write bounds proof | The two bounds
Let there be finitely many stations, at least one, and a way of at least one trip from every station to every station, also to itself. Let $\mu$ be the greatest mean time of a round trip. For any real numbers $x_i$ let $d_i = \max_j(b_{ij} + x_j) - x_i$. (If the $x_i$ are departures, this is the time until the last train comes to $i$. It is negative if this train comes before $x_i$.) Show that
$$\min_i d_i \le \mu \le \max_i d_i .$$
+++ hint
For the right side use one round trip. For the left side start at any station $i$ and always go back to a station $j$ for which $b_{ij} + x_j$ is greatest, even if this is less than $x_i$.
+++
*Right side.* Let $P = \max_id_i$. Then $x_i + P \ge b_{ij} + x_j$ for all trips. As in the proof above, $P$ is at least the mean of every round trip, so $P \ge \mu$.

*Left side.* Let $m = \min_id_i$. For each $i$ choose a station $j$ with $b_{ij} + x_j = x_i + d_i \ge x_i + m$. So from each station $i$ we go back to a station $j$ that gives the maximum. As there are finitely many stations, we come to one that we have seen before, and this gives a round trip. Add up the inequalities $b_{ij} + x_j \ge x_i + m$ along it. The $x$ cancel, and its mean is at least $m$. So $\mu \ge m$.
:::

:::write more-trains proof | More trains
On the trip from $j$ to $i$ there are now $n_{ij} \ge 1$ trains, one behind the other. The trains have been running for a long time already. So the departures have the numbers $k = \ldots, -1, 0, 1, \ldots$, all whole numbers, and the departure number $k$ at $i$ waits for the train that left $j$ with the departure number $k - n_{ij}$.

(a) Let a timetable have one departure every $P$ minutes, at $i$ at the times $x_i + kP$ for all whole numbers $k$. Show that for every round trip
$$P \ge \frac{\text{total time of the round}}{\text{sum of the } n_{ij} \text{ over its trips}} .$$
If a round uses a trip several times, its time and its $n_{ij}$ are counted each time.

(b) In our example put a second train on the trip from B to A. Find a timetable with the best pace.
+++ hint
In (a) the inequality for a trip is now $x_i + n_{ij}P \ge x_j + b_{ij}$.
+++
(a) The train that is awaited left $j$ at the time $x_j + (k - n_{ij})P$. It arrives $b_{ij}$ minutes later, and this must not be after $x_i + kP$. This is the inequality of the hint. Add it up along the round. The $x$ cancel, and $P$ times the sum of the $n_{ij}$ is at least the total time.

(b) The way between the stations now has $8$ minutes for three trains, that is $\frac83$. The round at B has $3$ minutes for one train. So $P \ge 3$. Take $P = 3$. We need $x_B + 3 \ge x_A + 3$ and $x_A + 6 \ge x_B + 5$, and the circle lines need $2 \le 3$ and $3 \le 3$. So $x_A = x_B = 0$ is possible. *Every three minutes both stations have a departure at the same time.* At A the trains are then held back for one minute. With $x_A = 0$ and $x_B = 1$ all of them leave as soon as the last one has come.
:::

:::write two-slowest proof | Two slowest rounds
Two stations have a circle line with $10$ minutes each. Between them a trip takes $5$ minutes in each direction.

(a) What is the pace?

(b) Show that for every $t$ with $-5 \le t \le 5$ the timetable $x = (0, t)$ is kept. So there are many directions.

(c) What happens with the start $(0, 20)$?
+++ hint
Write down $\max(10, 5 + t)$ and $\max(5, 10 + t)$.
+++
(a) The simple round trips have the means $10$, $10$ and $5$. So the pace is $10$.

(b) The next departures are $\max(10, 5 + t) = 10$, because $t \le 5$, and $\max(5, 10 + t) = 10 + t$, because $t \ge -5$. So both have moved by exactly $10$.

(c) The next departures are $\max(10, 25) = 25$ and $\max(5, 30) = 30$. The difference is now $5$, and this stays so. *The two stations hold each other only if they are too far apart.* Of the beginning a part is forgotten, and a part is kept for ever.
:::
