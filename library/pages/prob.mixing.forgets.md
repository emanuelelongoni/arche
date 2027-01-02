---
id: prob.mixing.forgets
status: draft
reading:
  - id: dev.prob.chains.forget.six-starts
    says: Six walkers on one row of dice, and why two walkers decide the question.
  - id: dev.prob.chains.slowest.last-memory
    says: How long it takes, and what is remembered longest.
  - id: dev.prob.chains.shuffle.lowest-card
    says: A deck of cards, where forgetting comes late and suddenly.
says: |-
  *A walk on finitely many places forgets its start exactly if any two walkers can be at one place at the same time.* If it forgets, then the difference between two starts falls at least like $c\,\theta^t$ with some $\theta < 1$, and one distribution remains.
needs: 'The entry of $P^t$ in the row $x$ and the column $y$ is the chance to go from $x$ to $y$ in $t$ steps. For the second part eigenvalues are needed.'
techniques:
  - name: Look at pairs
    says: 'A question about two starts is a question about one walk of pairs. Its goal is the set of the pairs with two equal places.'
  - name: Take the difference of two rows
    says: 'The sum of its entries is zero, and it stays zero in every step. So the question is about a smaller space.'
neighbours:
  same:
    items:
      - atom: prob.chains.aperiodic
        name: No common divisor
        says: 'If one can get from everywhere to everywhere, the condition says that the lengths of the round trips have no common divisor greater than one.'
  stronger:
    items:
      - atom: prob.mixing.spectral
        name: How long it takes
        says: 'If the chain is in balance, the greatest absolute value of the other eigenvalues gives the time from both sides.'
      - atom: prob.mixing.path-coupling
        name: Neighbours are enough
        says: 'If two neighbouring states come closer on average, all pairs do, and one gets a time that can be used.'
  weaker:
    items:
      - atom: lin.positive.convergence
        name: All entries positive
        says: 'If each place can be reached from each place in one step, two walkers can meet at once.'
  elsewhere:
    items:
      - atom: lin.positive.growth
        name: Powers of a positive matrix
        how: the same without chances
        says: 'Divided by the right power of a number, the powers of any matrix with positive entries tend to a matrix of rank one.'
  confused:
    items:
      - atom: prob.mixing.false-periodic
        name: One can get everywhere
        says: 'This is neither enough nor necessary. Two walkers must be able to be at one place at the same time.'
  next:
    items:
      - atom: prob.mixing.from-the-past
        name: Exactly, not nearly
        says: 'With the same instructions for all starts one can stop at a moment when nothing of the start is left at all.'
---

## One question in three languages

Let $P$ be the matrix of a walk on finitely many places. Each language has its own way of asking whether the start is forgotten.

| Language | The start is forgotten exactly if |
|---|---|
| Two walkers | from any two places they can come to one place at the same time |
| The powers $P^t$ | one of them has a column in which all entries are positive |
| Eigenvalues | $1$ occurs only once, and all others have an absolute value below $1$ |

The first line is the theorem. The second is a problem below. The third is shown in the last claim, and it also gives the exact rate.

The first language is good for deciding with a drawing of arrows. The second is good for a bound: if all entries of a column of $P^m$ are at least $\varepsilon$, then after $jm$ steps the difference between two starts is at most $(1 - \varepsilon)^j$. The third is good for a computer.

## How long must one look?

:::note
![pairs-of-three]
*Three places, three pairs.* The arrows of the walk are $1 \to 2$, $2 \to 3$, $3 \to 1$ and $3 \to 2$. From the pair $12$ one needs three steps to a common place.
:::

If two walkers have not met after a thousand steps, perhaps they meet later. When may one stop looking? Draw the pairs of different places, and an arrow wherever a pair can go to a pair. Then the question is whether one can leave this drawing.

:::claim pairs | The first possible meeting comes early
Let a walk have $n$ places. If two walkers from $x \ne y$ can ever be at one place at the same time, this is possible after at most $\frac{n(n - 1)}2$ steps.
+++
Take two ways that lead to a common place at the same time, as short as possible. Before the end the two walkers are at different places at each time, so they form a pair of two places.

Suppose that the same pair occurs at two times $s < t$. Then cut out the steps between them. If the two walkers have exchanged their places in the meantime, exchange the rest of their ways, too. The new ways are shorter and also lead to a common place. This is a contradiction.

So the pairs at the times before the end are all different. There are only $\frac{n(n - 1)}2$ pairs, so there are at most as many steps.
:::

For three places this means at most three steps, and the walk in the margin needs all three of them. (For four places the claim says six. If one tries all drawings, five are always enough.) *So the arrows alone decide, and one can stop after a time that is known before.* The sizes of the chances play no role.

::drills pairs

## What the eigenvalues say

Let $x$ and $y$ be two starts, and let $\delta_x$ be the row with $1$ at $x$ and $0$ elsewhere. The difference between the chances after $t$ steps is the row $(\delta_x - \delta_y)P^t$. Its entries have the sum $0$. Let $V$ be the space of all rows with the sum $0$. As every row of $P$ has the sum $1$, one step leads from $V$ to $V$.

*So forgetting means that the powers of $P$ tend to $0$ on $V$.* This is a question with a known answer.

:::claim eigen | The exact rate
Let $P$ be a stochastic matrix with $n \ge 2$ rows. Write its $n$ complex eigenvalues with multiplicity, leave out one $1$, and let $r$ be the greatest absolute value of the others. The start is forgotten exactly if $r < 1$. In this case let $D_t$ be the largest difference between the chances of an event at the time $t$ for two starts. Then $\sqrt[t]{D_t}$ tends to $r$.
+++
*The eigenvalues on $V$.* One step does not change the sum of a row. So in a basis of $V$ and one more row, the matrix of the step has the blocks of $V$ and one entry $1$. So the eigenvalues of $P$ on $V$ are those of $P$ without one $1$.

*When is the start forgotten?* The rows $\delta_x - \delta_y$ span $V$. So the start is forgotten exactly if $vP^t$ tends to $0$ for all $v$ in $V$. For a square matrix [this holds exactly if all eigenvalues have an absolute value below $1$](/atom/lin.positive.powers-vanish).

*The rate from above.* Let $r < s < 1$. The powers of $\frac1sP$ on $V$ tend to $0$, so they are bounded. So there is $c$ with $D_t \le c\,s^t$ for all $t$.

*The rate from below.* Write $|v|$ for the sum of the absolute values of the entries. A real row $v$ in $V$ with $|v| = 2$ is a difference of two distributions: its positive part and its negative part both have the sum $1$. So $vP^t$ is an average of differences between two starts, and $|vP^t| \le 2D_t$. So $|vP^t| \le |v|D_t$ for all real $v$ in $V$. For complex $v$ look at the real and at the imaginary part. This gives $|vP^t| \le 2|v|D_t$. Now let $vP = \lambda v$ with $v \ne 0$ and $|\lambda| = r$. Then $r^t|v| \le 2|v|D_t$, so $D_t \ge \frac12r^t$.

Both together: $\frac12r^t \le D_t \le c\,s^t$ for every $s$ between $r$ and $1$. The $t$-th roots of $\frac12$ and of $c$ tend to $1$. So $\sqrt[t]{D_t}$ tends to $r$.
:::

For the walk in the margin let both arrows from $3$ have the chance $\frac12$. The eigenvalues are $1$ and $-\frac12 \pm \frac12i$. So $r = \frac1{\sqrt2}$, and in the long run the start fades by about $30$ percent in each step. The two complex numbers mean that the difference also turns round while it fades.

Between the claims lies a small surprise. *Whether* the start is forgotten depends only on the arrows. *How fast* depends on the chances. If the arrow $3 \to 2$ in the example gets a very small chance, the walk is nearly a walk in a circle, and $r$ is as near to $1$ as one likes.

::drills eigen

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write column proof | A column without a zero
Show that a walk on finitely many places forgets its start exactly if some power $P^m$ has a column in which all entries are positive.
+++ hint
For one direction use the distribution that remains. At least one of its entries is positive.
+++
*Let the column of $z$ in $P^m$ be positive.* Then two walkers from any two starts can both be at $z$ at the time $m$. So the start is forgotten.

*Let the start be forgotten.* Then there is a stationary distribution $\pi$ with $(P^t)_{xz} \to \pi_z$ for all $x$ and $z$. Its sum is $1$, so $\pi_z > 0$ for some $z$. For each of the finitely many $x$ the number $(P^t)_{xz}$ is positive as soon as $t$ is large enough. So for some $m$ all of them are positive.

*It need not be possible to get from everywhere to everywhere. A single place that all can reach at the same time is enough.*
:::

:::write all-gone proof | Everything is gone at once
The last two tosses of a coin are a walk with the four states $hh, ht, th, tt$. Show that after two steps nothing is left of the start, not even a little. Then show for any walk with $n \ge 2$ states: if for some $t$ all rows of $P^t$ are equal, all eigenvalues except one $1$ are $0$, and already the rows of $P^{n-1}$ are equal.
+++ hint
What does the matrix do with the rows whose sum is $0$?
+++
After two steps both tosses are new. So each state has the chance $\frac14$, whatever the start was.

In general let $V$ be the space of the rows with the sum $0$. It has the dimension $n - 1$. All rows of $P^t$ are equal exactly if $(\delta_x - \delta_y)P^t = 0$ for all $x$ and $y$, that is, if $P^t$ is $0$ on $V$. Then every eigenvalue on $V$ is $0$, because its $t$-th power is $0$. These are the eigenvalues of $P$ without one $1$.

If all eigenvalues on $V$ are $0$, the characteristic polynomial there is $X^{n-1}$. By the theorem of Cayley and Hamilton $P^{n-1}$ is $0$ on $V$. So its rows are equal. *A walk that ever forgets completely has done it after $n - 1$ steps.*
:::

:::write both proof | Two walks side by side
One walk has the matrix $P$ and another one the matrix $Q$, both on finitely many places. In each step both make a step, independently of each other. Show that the walk of the two together forgets its start exactly if each of the two does. Is this also true for "one can get from everywhere to everywhere"?
+++ hint
If two walkers can be at one place at the time $t$, what about the time $t + 1$?
+++
A state is now a pair $(a, b)$. *Suppose that both walks forget.* Take two starts $(a, b)$ and $(a', b')$. In the first walk $a$ and $a'$ can lead to one place at a time $s$, and in the second one $b$ and $b'$ at a time $t$. Once two walkers can be at one place, they can go on together, so this is possible at every later time as well. At the larger of the two times both meetings are possible at once, because the two walks are independent. So the pair forgets.

*Suppose that the pair forgets.* From $(a, b)$ and $(a', b)$ one can come to one state at the same time. So this holds for $a$ and $a'$ in the first walk. In the same way one sees it for the second one.

For "from everywhere to everywhere" it is false. A walker who changes between two places in each step can get everywhere. Two such walkers side by side are always at equal places or always at different ones. *Forgetting can be combined, and reaching everything cannot.*
:::
