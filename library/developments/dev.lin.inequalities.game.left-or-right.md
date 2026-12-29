---
id: dev.lin.inequalities.game.left-or-right
title: What is a game worth?
status: draft
commission: the reading "what-game-worth" of the inquiry "inequalities" in docs/proposals/levels (issue 1651)
checks: dev.lin.inequalities.game.left-or-right/checks/
mathematics: dev.lin.inequalities.game.left-or-right/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

You hide a coin in one of your hands, and I guess in which. If it is in the left hand and I guess left, you pay me $2$. If it is in the right hand and I guess right, you pay me $1$. If my guess is wrong, nobody pays.

This is not fair to you, so I should pay something for each round. How much would you ask for? And in which hand do you hide the coin?

:::write guess line | Write your guess
What would you ask for a round? How often would you take the left hand?
:::

## Without chance

Suppose first that you always do the same, and that I know it.

:::pause
You always hide the coin on the left, or always on the right. What do I win in each round, if I guess as well as I can? And the other way round: what do I win if I always guess the same and you know it?
+++
If it is always on the left, I guess left and win $2$. If it is always on the right, I win $1$. So your best fixed choice is the right hand, and I am sure to win $1$.

If I always guess left, you hide it on the right. If I always guess right, you hide it on the left. Then I win $0$.
:::

There is a gap. If you have to commit yourself first, I win $1$. If I have to, I win $0$. *In this game whoever comes second has the advantage.* So the question what the game is worth has no answer yet.

## Choosing by chance

Now roll a die before each round, where I cannot see it, and let it decide. You take the left hand with the probability $q$. I may even know the number $q$. What I do not know is what the die has shown.

:::pause
What do I win on average if I guess left, and what if I guess right? Which $q$ is the best for you?
+++
If I guess left, I win $2$ with the probability $q$, on average $2q$. If I guess right, it is $1 - q$ on average. I take the larger one of the two numbers. As $q$ grows, the first one rises and the second one falls. So the larger one is smallest where they are equal, $2q = 1 - q$, that is, $q = \frac13$. Then both are $\frac23$.
:::

With $q = \frac13$ you pay at most $\frac23$ on average, whatever I do. That is less than the $1$ from before. *Chance takes away my advantage of knowing what you do.*

And I? I guess left with the probability $p$. If the coin is on the left, I win $2p$ on average, and if it is on the right, $1 - p$. With $p = \frac13$ both are $\frac23$. So I win at least $\frac23$ on average, whatever you do.

You can keep me from winning more than $\frac23$ on average, and I can secure $\frac23$. *So the game is worth $\frac23$ to me*, and this is a fair price for a round.

::live lin-inequalities/game

Look at my number once more. Left pays twice as much, and yet I guess left only once in three rounds. A hit on the left brings twice as much, so half as many guesses there are enough to make both hands equally expensive for you. If I guessed left more often, you would take the right hand, and I would get less.

:::recall guess
This was your guess about the coin:
:::

::drills coins

## Rows against columns

In general the first player chooses among $m \ge 1$ rows and the second among $n \ge 1$ columns of a real matrix $A$. If the choices are the row $i$ and the column $j$, the first one receives $a_{ij}$ from the second. A negative number means that the first one pays. For the coin I am the first player. The rows are my guesses, left and right, and the columns are your hands:

$$A = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix} .$$

Choosing by chance is now a list of probabilities: a column $p$ of length $m$ for the first player and a column $q$ of length $n$ for the second. We write $p \ge 0$ if no entry is negative. So let $P$ be the set of the columns $p \ge 0$ of length $m$ with the sum $1$, and $Q$ the same for the length $n$. My $\frac13$ from before has become the column with the entries $\frac13$ and $\frac23$. If both choose independently of each other, the first one receives on average

$$\sum_{i, j} p_ia_{ij}q_j = p^{\mathsf T}Aq .$$

Here $A^{\mathsf T}$ is the matrix $A$ with rows and columns exchanged. The entries of $A^{\mathsf T}p$ are what the choice $p$ brings against each single column. Every $q$ gives an average of them. So with $p$ the first player is sure of the least entry of $A^{\mathsf T}p$, and with $q$ the second one pays at most the largest entry of $Aq$.

:::pause
Why is what the first player can be sure of, with any $p$, never larger than the limit that the second one can keep, with any $q$?
+++
Let both play. Then the average $p^{\mathsf T}Aq$ is at least the first number and at most the second one.
:::

So again there are numbers from below and numbers from above, and if one from below is equal to one from above, both choices are the best possible. For the coin they met. The theorem says that they always do:

:::atom geo.convex.minimax | The theorem of von Neumann
Let $A$ be a real matrix with $m \ge 1$ rows and $n \ge 1$ columns, and let $P$ and $Q$ be as above. There are $p \in P$, $q \in Q$ and a number $v$ with

$$\begin{aligned} p^{\mathsf T}Aq' &\ge v \quad \text{for all } q' \in Q, \\ p'^{\mathsf T}Aq &\le v \quad \text{for all } p' \in P . \end{aligned}$$

In other words,

$$\max_{p \in P}\,\min_{q \in Q}\, p^{\mathsf T}Aq = \min_{q \in Q}\,\max_{p \in P}\, p^{\mathsf T}Aq .$$

This number $v$ is called the *value* of the game.
:::

John von Neumann proved it in 1928. *It is no disadvantage to have to announce one's probabilities first, if one chooses them well.*

## A plan and its prices

The numbers from below and from above resemble [the plans and the prices of a linear program](/read/dev.lin.inequalities.best.two-offers). There a plan $x \ge 0$ with $Ax \le b$ is to earn as much as possible, and prices $y \ge 0$ with $A^{\mathsf T}y \ge c$ are to cost as little as possible. If there is a plan and the earnings are bounded, the best plan and the best prices give the same number. Can one turn the game into such a pair? The second player looks for a $q \in Q$ with

$$Aq \le v \quad \text{in every row}$$

and with the smallest possible $v$. But $v$ is unknown too, and the sum of $q$ must be exactly $1$. This does not have the right form yet.

First we make all entries of $A$ positive, by adding one large number $s$ to all of them. Then every average rises by $s$, and nothing else changes in the game. Now $v$ must be positive.

:::pause
Put $x = \frac1vq$. What do the conditions on $q$ and $v$ say about $x$? What does it mean for $x$ that $v$ is as small as possible? Do the same for the first player, with $y = \frac1vp$.
+++
$Aq \le v$ in every row becomes $Ax \le 1$ in every row. The sum of the entries of $x$ is $\frac1v$. So the second player looks for an $x \ge 0$ with $Ax \le 1$ in every row for which $x_1 + \dots + x_n$ is as *large* as possible.

For the first player $A^{\mathsf T}p \ge v$ in every row, so $A^{\mathsf T}y \ge 1$ in every row, and $y_1 + \dots + y_m = \frac1v$ is to be as *small* as possible.
:::

These are the two problems of a linear program, in which all entries of $b$ and $c$ are $1$. *The second player makes a plan, and the first one names the prices.* There is a plan, $x = 0$. And the sums are bounded, because the entries of $A$ are positive: because $x \ge 0$ too, $Ax \le 1$ gives $x_j \le \frac1{a_{1j}}$. So by the theorem on duality there are a best $x$ and a best $y$ with the same sum $w$. This sum is positive, since a small positive $x$ is allowed as well. Now go back with $q = \frac1wx$ and $p = \frac1wy$. In the game with the added $s$ they secure $\frac1w$ for the first player and limit the second one's payment to $\frac1w$. So in the old game they do this with $v = \frac1w - s$, and the theorem is proved.

This says more than that the best choices exist. One can calculate them from a best plan, and if all $a_{ij}$ are rational, [there are rational ones](/read/dev.lin.inequalities.none.zero-below-minus-two).

When George Dantzig told von Neumann about linear programs in the autumn of 1947, von Neumann saw this connection at once, for he knew the theorem on games.

## A wall for the hider

One can also see the probabilities in a picture. Each hand of yours is a column of $A$: a list of what I win with each of my guesses. Left is the point $(2, 0)$, right is $(0, 1)$. By chance you reach [every point of the segment between them][^wall].

[^wall]: ![wall]
  The points $(2, 0)$ and $(0, 1)$ and the segment between them. A corner comes from the lower left along the diagonal until it touches the segment.

:::pause
You want both coordinates to be at most $v$. For which $v$ does the segment contain such a point? What have the coefficients of the line through $(2, 0)$ and $(0, 1)$ to do with me?
+++
The points of the segment are $(2q, 1 - q)$. Both coordinates are at most $v$ for some $q$ exactly if $v \ge \frac23$.

The line has the equation $z_1 + 2z_2 = 2$, or, with coefficients whose sum is $1$, $\frac13z_1 + \frac23z_2 = \frac23$. These coefficients are my probabilities. For each hand of yours the average of my two gains with these weights is $\frac23$.
:::

The same idea gives a second proof, for all sizes. Let $v'$ be a number that the second player cannot keep to. So no point $Aq$ has all coordinates at most $v'$. The set $K$ of all points that have in every coordinate at least as much as some $Aq$ is convex, and it is closed because $Q$ is closed and bounded. The point $(v', \dots, v')$ is not in it. So [there is a wall between them, a hyperplane with the point on one side and $K$ on the other](/read/dev.geo.between.wall.sea-and-garden): a vector $u$ with $u \cdot z > v'(u_1 + \dots + u_m)$ for all $z \in K$.

:::pause
In $K$ every coordinate may grow as much as one likes. What does this say about the entries of $u$? How does one get a $p \in P$ from $u$, and what does it secure?
+++
If $u_i$ were negative, $u \cdot z$ would fall below every number when $z_i$ grows. So $u \ge 0$, and $u \ne 0$ because the inequality is strict. Divide $u$ by the sum of its entries. This gives $p \in P$ with $p^{\mathsf T}Aq > v'$ for all $q \in Q$.
:::

So whatever limit the second player cannot keep, the first one can secure. Let $v$ be the least limit that the second one can keep; there is one, because $Q$ is closed and bounded. The first player can secure every $v' < v$, and since $P$ is closed and bounded too, also $v$ itself. Together with a $q$ that keeps the limit $v$, this is the theorem.

::proofs plan-or-wall

::drills games

## What the number does not say

The value is an average. In a single round of the coin I win $2$, $1$ or $0$, and never $\frac23$.

It also rests on the rule that the one wins exactly what the other loses. If both can lose together, as two drivers can who meet in a narrow street, it may matter very much who commits themselves first.

And the best choice is careful, not greedy. With $p = \frac13$ I secure $\frac23$ on average against everybody, and in this game I get exactly that on average, however badly you play.

:::pause
Suppose you hide the coin on the left half of the time, out of habit, and I know it. What should I do, and what do I win on average? What do I risk?
+++
If I always guess left, I win $2 \cdot \frac12 = 1$ on average, more than $\frac23$. But if you notice it and always take the right hand, I win nothing.
:::

:::write pair proof | Why two choices prove the value
Let $A$ be a real matrix with $m \ge 1$ rows and $n \ge 1$ columns. Let $p \in P$, $q \in Q$ and a number $v$ be given. Suppose that every entry of $A^{\mathsf T}p$ is at least $v$ and every entry of $Aq$ is at most $v$.

(a) Show that $p^{\mathsf T}Aq' \ge v$ for all $q' \in Q$ and $p'^{\mathsf T}Aq \le v$ for all $p' \in P$.

(b) Conclude that no choice of the first player secures more than $v$, and that no choice of the second one keeps the average below $v$.
+++ hint
What is $p^{\mathsf T}Aq'$, seen as an average of the entries of $A^{\mathsf T}p$?
+++
(a) $p^{\mathsf T}Aq' = \sum_j (A^{\mathsf T}p)_jq'_j$ is an average of the entries of $A^{\mathsf T}p$ with the weights $q'_j \ge 0$, whose sum is $1$. All these entries are at least $v$, and so the average is too. In the same way $p'^{\mathsf T}Aq = \sum_i p'_i(Aq)_i \le v$.

(b) Against $q$ every $p' \in P$ gets at most $v$ on average, by (a). So no $p'$ is sure of more. Against $p$ every $q' \in Q$ pays at least $v$ on average. So no $q'$ keeps the average below $v$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a game with finitely many choices on each side, in which one side wins what the other loses, there is a number $v$: the first side can secure at least $v$ on average, and the second can prevent more.
- For this both may have to choose by chance, with suitable probabilities. Without chance there can be a gap.
- A choice that secures $v$ and a choice of the other side that limits the average to $v$ prove together that $v$ is the value.
- After one number is added to all entries, so that they are positive, a linear program gives the best choices: its best plan and its best prices, each divided by the sum of its entries.
:::

## Problems

:::write hands proof | More than two hands
You hide the coin in one of $n \ge 1$ boxes, and I guess the box. If I find it in the box $i$, you pay me $a_i > 0$, otherwise nothing.

(a) Find probabilities for me with which I win the same on average, wherever the coin is.

(b) What is the game worth? Prove it.

(c) There are ten boxes, and $a_i = 1$ for all of them. Now $a_1$ is raised to $1000$. What becomes of the value?
+++ hint
(a) What do I win on average if the coin is in the box $i$? (b) Try the same probabilities for you.
+++
(a) If I guess $i$ with the probability $p_i$ and the coin is there, I win $a_ip_i$ on average. This is the same number $v$ for all $i$ if $p_i = \frac v{a_i}$. The sum must be $1$, so

$$\frac1v = \frac1{a_1} + \dots + \frac1{a_n} .$$

(b) With these $p$ I win exactly $v$ on average, wherever the coin is. If you hide it in the box $i$ with the same probabilities, $q_i = \frac v{a_i}$, I win $a_iq_i = v$ on average with every guess $i$. So $p$ secures $v$ and $q$ limits me to $v$, and $v$ is the value.

(c) At first $\frac1v = 10$ and $v = \frac1{10}$. Then $\frac1v = 9 + \frac1{1000}$, and $v$ is a little less than $\frac19$. *For me a thousandfold prize in one box is worth no more than one box less to search.*
:::

:::write scissors proof | Rock, paper, scissors
A game is called symmetric if $m = n$ and $a_{ij} = -a_{ji}$ for all $i$ and $j$.

(a) Show that $p^{\mathsf T}Ap = 0$ for every $p \in P$, and conclude that the value of a symmetric game is $0$.

(b) Rock beats scissors, scissors beat paper, and paper beats rock. The loser pays $1$ to the winner, but $2$ if the winner has played paper. If both choose the same, nobody pays. With which probabilities should one play? Which move is the most frequent one?
+++ hint
(a) Let $p$, $q$ and $v$ be as in the theorem. Play $p$ against $p$, and $q$ against $q$. (b) Look for probabilities with which every move of the other side brings $0$ on average.
+++
(a) The number $p^{\mathsf T}Ap$ does not change if one transposes it, so $p^{\mathsf T}Ap = p^{\mathsf T}A^{\mathsf T}p = -p^{\mathsf T}Ap$, and it is $0$. Let $p$, $q$ and $v$ be as in the theorem. From $p^{\mathsf T}Aq' \ge v$ for $q' = p$ we get $0 \ge v$. From $p'^{\mathsf T}Aq \le v$ for $p' = q$ we get $0 \le v$. So $v = 0$.

(b) With the order rock, paper, scissors

$$A = \begin{pmatrix} 0 & -2 & 1 \\ 2 & 0 & -1 \\ -1 & 1 & 0 \end{pmatrix} .$$

We look for $p$ with $A^{\mathsf T}p = 0$: $2p_2 = p_3$, $2p_1 = p_3$ and $p_1 = p_2$. So $p = (\frac14, \frac14, \frac12)$. It secures $0$, and by (a) nothing better is possible. No other $p$ secures $0$: for this we need $2p_2 \ge p_3$, $p_3 \ge 2p_1$ and $p_1 \ge p_2$, so $2p_2 \ge p_3 \ge 2p_1 \ge 2p_2$, and all of these are equal. *Paper has become more valuable, and so one plays scissors most often.*
:::
