---
id: prob.chains.kac
status: draft
reading:
  - id: dev.prob.chains.share.knight-in-the-corner
    says: A knight who comes back to the corner after 168 moves on average, with a proof.
  - id: dev.prob.chains.backwards.two-dogs
    says: How one finds the shares by looking for balance.
says: |-
  *Whoever is somewhere for one part in $m$ of the time comes back after $m$ steps on average.* This holds for each place of a walk on finitely many places if one can get from everywhere to everywhere.
needs: 'What a stationary distribution is. The last section uses eigenvalues and the trace.'
techniques:
  - name: Shift the time by one
    says: 'Look at the same walk one step later. What stays the same in the middle cancels, and only the two ends count.'
  - name: Show that a function is an average of its values
    says: 'Let it be possible to get from everywhere to everywhere. If the value at each place is the average of the values one step later, the function is constant. For at a place where it is largest all the next values must be as large.'
neighbours:
  same:
    items:
      - atom: lin.positive.stationary.proof-by-return-times
        name: The proof by round trips
        says: 'The average numbers of visits during one round trip form a row that stays.'
  stronger:
    items:
      - atom: prob.chains.share
        name: The share of time
        says: 'The average share of time spent at a place tends to $\pi_x$, with an error of at most a constant divided by the time.'
      - atom: ana.recurrence.mean-wait
        name: Without chances
        says: 'The time of return to a set of the size $m$ is $\frac1m$ on average, if nearly every point comes to the set.'
  weaker:
    items:
      - atom: lin.positive.graph-walk
        name: A network of streets
        says: 'There $\pi_x$ is the number of streets at $x$ divided by twice the number of all streets.'
  elsewhere:
    items:
      - atom: prob.chains.commute
        name: There and back
        how: another average time
        says: 'The way from $a$ to $b$ and back is measured by an electric resistance.'
  confused:
    items:
      - atom: prob.processes.false-inspection
        name: Who comes at any time
        says: 'Whoever comes to a bus stop at a time chosen by chance may wait much longer than half of the average distance between two buses. It is only half if all distances are equal.'
---

## Average times of return

| Walk | Place | Share $\pi_x$ | Average time until the return |
|---|---|---|---|
| A fair die, thrown again and again | six | $\frac16$ | $6$ throws |
| A walk on a ring with $n$ places | any place | $\frac1n$ | $n$ steps |
| A knight on an empty chessboard | a corner | $\frac2{336}$ | $168$ moves |
| A hundred fleas on two dogs | all on the first dog | $\frac1{2^{100}}$ | more than $10^{30}$ jumps |
| A deck of $52$ cards, shuffled in small steps | the order of the beginning | $\frac1{52!}$ | about $8 \cdot 10^{67}$ moves |

The table shows how little one has to know. For the ring it does not matter that the walker often comes back after two steps and sometimes only after a very long time. For the cards it does not matter which moves are used, as long as they are chosen in the same way each time and lead to all orders in the end.

::drills return

## A proof without round trips

The reading cuts the walk at each return. Here is a second proof. It uses only that nothing changes when the clock is moved by one, and it gives more: the place can be a whole set of places.

:::claim sets | The return to a set
Let $\pi$ be the stationary distribution of an irreducible walk, and let $A$ be a set of places that is not empty. Begin in $A$, at $x$ with the chance $\frac{\pi_x}{\pi(A)}$. Then the walk comes back to $A$ after $\frac1{\pi(A)}$ steps on average.
+++
First let the walk begin with the distribution $\pi$. Let $q_k$ be the chance that it is outside of $A$ at $k$ given times in a row. As $\pi$ stays, it does not matter which times these are. So $q_0 = 1$, and
- $q_k$ is the chance to be outside at the times $1, \ldots, k$,
- $q_{k+1}$ is the chance to be outside at the times $0, 1, \ldots, k$.

The difference $q_k - q_{k+1}$ is the chance to be in $A$ at the time $0$ and outside at the times $1, \ldots, k$. If $T$ is the time of the first return, this is $\pi(A)$ times the chance of $T > k$ for a walk that begins in $A$ as in the claim.

Add this up for all $k \ge 0$. The sum of the chances of $T > k$ is the average of $T$. On the left side nearly everything cancels, and what remains is $q_0 - \lim q_k$. This limit is $0$, because [a set that can be reached from everywhere is reached](/atom/prob.chains.hitting-finite). So $1 = \pi(A)$ times the average of $T$.
:::

For a set with one element this is the formula of Kac. *The chance to have waited in vain for $k$ steps loses in each further step what begins in $A$.*

A knight who begins on a corner chosen by chance comes back to some corner after $\frac{336}8 = 42$ moves on average.

## A goal drawn by chance

:::note
![a-goal-by-chance]
*Two streets.* Below the squares stand the shares, above the arrows the average times from the left square. $\frac12 \cdot 1 + \frac14 \cdot 4 = \frac32$.
:::

Return times say nothing about the way *from one place to another*. This one can depend strongly on both. But draw the goal by chance, each place $y$ with the chance $\pi_y$. How long is the way to it on average? One would think that a walker in the middle has an advantage over one in the corner.

Take two streets in a row, with the squares $a$, $c$ and $b$. The shares are $\frac14, \frac12, \frac14$. From $a$ the way to $c$ takes $1$ step and the way to $b$ takes $4$. The average is $\frac12 \cdot 1 + \frac14 \cdot 4 = \frac32$. From the middle the ways to $a$ and to $b$ take $3$ steps each. The average is $\frac14 \cdot 3 + \frac14 \cdot 3 = \frac32$.

:::claim constant | Kemeny's constant
Let an irreducible walk on $n \ge 2$ places have the matrix $P$ and the stationary distribution $\pi$. Let $m(x, y)$ be the average time until the walk from $x$ is at $y$ for the first time, with $m(y, y) = 0$. Then
$$K = \sum_y\pi_y\,m(x, y)$$
is the same for every start $x$. If $1, \lambda_2, \ldots, \lambda_n$ are the eigenvalues of $P$ with multiplicity, then
$$K = \sum_{j=2}^n\frac1{1 - \lambda_j} .$$
+++
*It is the same number.* Look one step ahead. For $x \ne y$ we have $m(x, y) = 1 + \sum_zp_{xz}m(z, y)$. For $x = y$ the right side is the average time of return to $y$, and this is $\frac1{\pi_y}$ by the formula of Kac. So in all cases
$$m(x, y) = 1 + \sum_zp_{xz}m(z, y) - \frac{[x = y]}{\pi_y} ,$$
where $[x = y]$ is $1$ for $x = y$ and $0$ otherwise. Multiply by $\pi_y$ and add over all $y$. Let $h(x)$ be the sum in the claim. Then $h(x) = 1 + \sum_zp_{xz}h(z) - 1$. So $h(x)$ is the average of the values one step later, and therefore $h$ is constant.

*Which number is it?* Let $N$ be the matrix with the entries $\pi_ym(x, y)$, and $\Pi$ the matrix with the row $\pi$ in each line. The equation above says $(I - P)N = \Pi - I$. All rows of $N$ have the sum $K$, and its diagonal is $0$.

Let $W = I - P + \Pi$. On the rows with the sum $0$ the matrix $\Pi$ is $0$, so there $W$ has the eigenvalues $1 - \lambda_j$ with $j \ge 2$. They are not $0$, because [$1$ is a simple eigenvalue](/atom/lin.positive.frobenius) of $P$. And $\pi W = \pi$. So $W$ has the eigenvalues $1, 1 - \lambda_2, \ldots, 1 - \lambda_n$, and it has an inverse. For columns, $W$ keeps the column of ones, so $W^{-1}$ keeps it, too. All columns of $\Pi$ and of $\Pi N$ are multiples of the column of ones, so $W^{-1}\Pi = \Pi$ and $W^{-1}\Pi N = \Pi N$. From $WN = \Pi - I + \Pi N$ we get
$$N = \Pi - W^{-1} + \Pi N .$$
Take the trace. On the left it is $0$. The trace of $\Pi$ is $1$. Every row of $\Pi N$ is the row $\pi N$, so the trace of $\Pi N$ is the sum of the entries of $\pi N$, and this is $K$. So $0 = 1 - \operatorname{tr}W^{-1} + K$, and $K = \operatorname{tr}W^{-1} - 1$ is the sum in the claim.
:::

For the two streets the eigenvalues are $1$, $0$ and $-1$, and $\frac11 + \frac12 = \frac32$.

The number is named after John Kemeny, who found with Laurie Snell that it does not depend on the start. For the knight a computer finds about $77.6$ moves, for the king about $103.4$. *So for a goal drawn with its own shares the knight needs exactly as long from the corner as from the middle, and it is faster than the king.* Whoever jumps to a square chosen by chance in each step, all $64$ with the same chance, needs $63$ jumps. Then all other eigenvalues are $0$.

::drills goal

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write bus proof | Who comes at any time
Let $x$ be a place of an irreducible walk with the stationary distribution $\pi$, and let $T$ be the time of the return to $x$. Now begin with the distribution $\pi$, and let $S \ge 0$ be the first time at which the walk is at $x$. Show that the chance of $S = k$ is $\pi_x$ times the chance of $T > k$. Then suppose that $T$ is $1$ or $19$, each with the chance $\frac12$. How long does one wait on average?
+++ hint
Use the numbers $q_k$ from the first claim, for $A = \{x\}$.
+++
$S = k$ means: outside at the times $0, \ldots, k - 1$ and at $x$ at the time $k$. This chance is $q_k - q_{k+1}$, because $q_k$ is the chance to be outside at the times $0, \ldots, k - 1$. In the proof of the claim we saw $q_k - q_{k+1} = \pi_x \cdot P_x(T > k)$.

So the average of $S$ is $\pi_x\sum_kk\,P_x(T > k)$. For a fixed value of $T$ the sum of all $k$ with $0 \le k < T$ is $\frac{T(T - 1)}2$. So the average of $S$ is $\pi_x$ times the average of $\frac{T(T - 1)}2$.

In the example the average of $T$ is $10$, so $\pi_x = \frac1{10}$. The average of $\frac{T(T - 1)}2$ is $\frac12 \cdot 0 + \frac12 \cdot 171 = 85.5$. So one waits $8.55$ steps on average. With a return after exactly $10$ steps each time it would be $4.5$. *Whoever comes at any time mostly comes during a long gap.*
:::

:::write all-equal proof | Any way to shuffle
In each step one of finitely many given moves is applied to a deck of $n$ cards, chosen with fixed positive chances, independently of the past. Suppose that every order can be reached from every other one. Show that the average time until the deck is in its first order again is $n!$, *whatever the moves and their chances are*.
+++ hint
Into each order there leads exactly one arrow for each move.
+++
A move exchanges places in the deck. It can be undone, so for each move and each order $y$ there is exactly one order that the move leads to $y$. So the chances of all arrows that lead to $y$ have the sum $1$, as the chances of the moves do. So the distribution that gives each order the chance $\frac1{n!}$ stays: one step later the chance of $y$ is $\frac1{n!}$ times this sum.

As one can get from everywhere to everywhere, this is the only stationary distribution, and by the formula of Kac the average time of return is $n!$. *A good way to shuffle and a bad one do not differ in this number. They differ in the way they forget.*
:::

:::write least proof | No walk is faster
Let an irreducible walk on $n \ge 2$ places be in balance with $\pi$. Then its eigenvalues are real. Suppose that nobody ever stays: $p_{xx} = 0$ for all $x$. Show that $K \ge \frac{(n - 1)^2}n$, and that equality holds if in each step one goes to one of the other places, each with the same chance.
+++ hint
What is the sum of all eigenvalues? Compare the average of the numbers $\frac1{1 - \lambda_j}$ with one divided by the average of the numbers $1 - \lambda_j$.
+++
The trace of $P$ is $0$, so $\lambda_2 + \cdots + \lambda_n = -1$. The $n - 1$ positive numbers $1 - \lambda_j$ have the sum $n$. For positive numbers $u_1, \ldots, u_k$ the inequality of Cauchy and Schwarz gives $\sum u_j\sum\frac1{u_j} \ge k^2$. So $K \ge \frac{(n - 1)^2}n$.

In the example one is at a given other place after each step with the chance $\frac1{n-1}$. So $m(x, y) = n - 1$ for $x \ne y$. With $\pi_y = \frac1n$ we get $K = \frac{n-1}n(n - 1)$. *Among the walks in balance that never rest, nobody finds a goal drawn by chance sooner than the one who can jump everywhere.*
:::
