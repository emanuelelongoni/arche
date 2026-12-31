ENTRY x.grp.permutations.order-and-cycle-type.04.solution
Kind: solution

It solves the exercise x.grp.permutations.order-and-cycle-type.04:

For each $d$, how many elements of order $d$ does $S_6$ have?

TEXT OF THE ENTRY 
**Answer.** Order $1$: $1$; order $2$: $75$; order $3$: $80$; order $4$: $180$; order $5$: $144$; order $6$: $240$. There are no elements of any other order.

List the eleven partitions of $6$, count each type by [[grp.permutations.count-by-cycle-type]] and find its order by [[grp.permutations.order-from-cycle-type]]:

| Type | Number | Order |
|---|---|---|
| $1^6$ | $1$ | $1$ |
| $1^4 2^1$ | $720/(24 \cdot 2) = 15$ | $2$ |
| $1^2 2^2$ | $720/(2 \cdot 8) = 45$ | $2$ |
| $2^3$ | $720/48 = 15$ | $2$ |
| $1^3 3^1$ | $720/(6 \cdot 3) = 40$ | $3$ |
| $3^2$ | $720/18 = 40$ | $3$ |
| $1^2 4^1$ | $720/(2 \cdot 4) = 90$ | $4$ |
| $2^1 4^1$ | $720/8 = 90$ | $4$ |
| $1^1 5^1$ | $720/5 = 144$ | $5$ |
| $1^1 2^1 3^1$ | $720/6 = 120$ | $6$ |
| $6^1$ | $720/6 = 120$ | $6$ |

Adding by order: $15 + 45 + 15 = 75$, $40 + 40 = 80$, $90 + 90 = 180$, $144$, $120 + 120 = 240$. The total $1 + 75 + 80 + 180 + 144 + 240 = 720$ is a check.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.permutations.count-by-cycle-type] : **Theorem (the number of permutations of a given cycle type).** Let $m_1, \dots, m_n$ be non-negative integers with $\sum_i i\, m_i = n$. The number of permutations in $S_n$ with exactly $m_i$ cycles of length $i$ for each $i$, fixed points counted as cycles of length $1$, is

$$\frac{n!}{\prod_{i=1}^{n} i^{m_i}\, m_i!} .$$

In particular, for $2 \le k \le n$ the number of $k$-cycles in $S_n$ (type $1^{n-k} k^1$) is $\dfrac{n!}{k\,(n-k)!} = \dbinom{n}{k}(k-1)!$, and the number of $n$-cycles is $(n-1)!$.

[grp.permutations.order-from-cycle-type] : **Theorem (the order is the lcm of the cycle lengths).** Let $\sigma \in S_n$ be a product of disjoint cycles of lengths $k_1, \dots, k_r$ (fixed points may be included as cycles of length $1$ or left out; it makes no difference). For an integer $m$, $\sigma^m = e$ exactly when every $k_i$ divides $m$. Consequently

$$|\sigma| = \operatorname{lcm}(k_1, \dots, k_r),$$

with the convention that the lcm of no numbers is $1$, the order of the identity.

The hypothesis that the cycles are disjoint is needed: [[grp.permutations.false-lcm-for-overlapping-cycles]].
