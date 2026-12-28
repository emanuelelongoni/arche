---
id: dev.lin.canonical.squares.a-few-zeros
title: Which operators have square roots?
status: draft
commission: the reading "which-operators-have-square-roots" of the inquiry "canonical" in docs/proposals/levels (issue 1651)
checks: dev.lin.canonical.squares.a-few-zeros/checks/
mathematics: dev.lin.canonical.squares.a-few-zeros/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The matrix

$$N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$$

has no square root. No matrix $S$ satisfies $S^2 = N$, not even one with complex entries. Now add a row and a column of zeros:

$$N^\prime = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$$

This matrix has a square root.

:::write guess line | Write your guess
What did the zeros contribute? Try to find a square root of $N^\prime$.
:::

## Steps of length two

First, why has $N$ no root? If $S^2 = N$, then $S^4 = N^2 = 0$. So $S$ is nilpotent, and [in dimension two][^two] $S^2 = 0$. But $N \ne 0$.

[^two]: The images $V, S(V), S^2(V), \dots$ become smaller in each step until they are $\{0\}$. So in dimension $n$ a nilpotent operator satisfies $S^n = 0$.

We need more room. The operator $N^\prime$ sends $e_2$ to $e_1$, and it sends $e_1$ and $e_3$ to $0$. A root should go from $e_2$ to $e_1$ in two steps. *The new vector can be the place in between.*

:::pause
Write down $S$ with $S^2 = N^\prime$ as a chain.
+++
$e_2 \to e_3 \to e_1 \to 0$. Two steps lead from $e_2$ to $e_1$, and from $e_3$ or $e_1$ they lead to $0$. So $S^2 = N^\prime$.
:::

What happens in general if one squares an operator that pushes [a chain][^chain]? [Look at five dots.][^halves]

[^chain]: A list $v, Nv, \dots, N^{m-1}v$ of vectors that are not $0$, with $N^mv = 0$. Every nilpotent operator in finite dimension has a basis made of chains: [What are the chains of a nilpotent operator?](/read/dev.lin.canonical.chains.impossible-ranks)

[^halves]: ![steps]
  Steps of length two. From the first dot one reaches the third and the fifth, and from the second one reaches the fourth. The chain of five falls into a chain of three and a chain of two.

:::pause
Into which chains does a chain of length $m$ fall, if one squares the operator?
+++
Into the dots with odd numbers and those with even numbers. For even $m$ there are two chains of length $\frac m2$. For odd $m$ the lengths are $\frac{m+1}2$ and $\frac{m-1}2$. (For $m = 1$ the second is empty.)
:::

*So squaring cuts a chain into two halves that are equal or differ by one.* To find a root of a nilpotent operator, one has to put its chains together again, in pairs of this kind. A chain of length one may stay alone.

The matrix $N$ has one chain of length two and no partner for it. For $N^\prime$ the partner is a chain of length one.

:::pause
A nilpotent operator has chains of the lengths $3, 3, 3, 2, 1$. Has it a root? And with $3, 3, 3, 1$?
+++
Yes: $3$ with $3$, then $3$ with $2$, and $1$ alone. The root has chains of the lengths $6, 5, 1$.

In the second case one of the chains of length three has no partner, because it would need a $2$, a $3$ or a $4$. So there is no root.
:::

But is it allowed to argue like this? If $S^2 = T$, then the chains of $S$ fall into chains of $T$. [The lengths do not depend on the choice of the chains](/read/dev.lin.canonical.chains.impossible-ranks). So the lengths for $T$ must be a list that can be paired. And if they can be paired, one makes $S$ by jumping to and fro between the two chains of a pair. One starts at the first vector of the longer chain (of either one, if they are equally long) and goes along both chains in their order. The last vector goes to $0$, and so does a chain of length one that stays alone.

There are many ways to form pairs. Must one try them all? No: write the lengths in order, the largest first, with a $0$ at the end if their number is odd, and pair neighbours. The $0$ stands for no partner, so it fits only to a $1$.

:::pause
Suppose that one of these pairs does not fit. Why does no other choice of pairs help? Try it with $5, 4, 4, 2$.
+++
The two lengths of this pair differ by at least two. So no chain above the gap can be joined with one below it. Above the gap there is an odd number of chains, because the pairs before this one are complete and one more chain follows. All of them have at least the length two, so none can stay alone. An odd number of chains cannot be divided into pairs. *So if the neighbours do not fit, there is no root.*

For $5, 4, 4, 2$ the gap is between $4$ and $2$. Whichever way one joins $5, 4, 4$, one of them is left.
:::

::drills pairs

Join some chains of your own. How far does the trick with the zeros go?

::live lin-canonical/own-halves show=pairs

## A test without chains

To use this test, one needs the lengths of the chains. Can one also see directly from the ranks whether there is a root? Let $T$ be an operator on a space of finite dimension, and let

$$c_j = \operatorname{rank}T^{j-1} - \operatorname{rank}T^j .$$

These are the falls of the ranks. For a nilpotent operator $c_j$ is the number of chains of length at least $j$, and we know that the falls never grow.

If $T = S^2$, then $T^j = S^{2j}$. *So the ranks of $1, T, T^2, \dots$ are every second one of the ranks of $1, S, S^2, \dots$* Let $a_1 \ge a_2 \ge a_3 \ge \cdots$ be the falls of $S$.

:::pause
Write $c_1$ and $c_2$ with the numbers $a_j$. What follows if $c_1 = c_2$?
+++
$c_1 = a_1 + a_2$ and $c_2 = a_3 + a_4$. As $a_1 \ge a_2 \ge a_3 \ge a_4$, the sums can be equal only if all four numbers are equal. Then $c_1 = 2a_1$ is even.
:::

So an odd number cannot occur twice in a row among the falls of a square. For $N$ the ranks are $2, 1, 0, 0$, and the falls are $1, 1, 0$. For $N^\prime$ the ranks are $3, 1, 0, 0$, and the falls are $2, 1, 0$.

Now the other direction, for a nilpotent $T$. Let its falls be $c_1 \ge c_2 \ge \cdots$, and suppose that among them no odd number occurs twice in a row. Cut each into two halves, the larger one first: $5 = 3 + 2$ and $4 = 2 + 2$. Then all halves in a row are again numbers that do not grow. For if $c_j$ is greater than $c_{j+1}$, its smaller half is at least as large as [the larger half of $c_{j+1}$][^half]. If they are equal, the number is even, and all four halves are equal.

[^half]: For example $5 > 4$ gives $3, 2, 2, 2$, and $4 > 3$ gives $2, 2, 2, 1$. In general let $c \ge d + 1$. The smaller half of $c$ is at least the smaller half of $d + 1$, and this is the larger half of $d$.

A list of falls that do not grow and end in $0$ belongs to a nilpotent operator $R$: for each $j$ take $a_j - a_{j+1}$ chains of length exactly $j$. Then there are $a_j$ chains of length at least $j$, and the dimension is the sum of all $a_j$, which is the sum of all $c_j$. This is also the dimension of the space of $T$, because the ranks of the powers of $T$ end at $0$. The falls of $R^2$ are the $c_j$. So for nilpotent $T$ the operators $R^2$ and $T$ have chains of the same lengths. Then $T = PR^2P^{-1} = (PRP^{-1})^2$ is a square.

::drills falls

Look at the same chains once more, now only through their ranks.

::live lin-canonical/own-halves show=falls

## Where one may divide

What about eigenvalues that are not $0$? Here we work over $\mathbb{C}$. Let $T = \lambda + B$ with $B$ nilpotent, for example one Jordan block. If $\lambda \ne 0$, one may divide by it: $T = \lambda(1 + M)$ with the nilpotent $M = \frac1\lambda B$. For a small number $x$ one knows the series

$$\sqrt{1 + x} = 1 + \tfrac12x - \tfrac18x^2 + \tfrac1{16}x^3 - \cdots$$

If one squares the series and collects equal powers of $x$, then only $1 + x$ is left. This is an equation between coefficients. So it stays true if one puts $M$ in place of $x$. And here the series ends, because a power of $M$ is $0$.

:::pause
Let $M^2 = 0$. Find a root of $\lambda(1 + M)$ for $\lambda \ne 0$. Why does the same recipe say nothing about $\lambda + B$ for $\lambda = 0$?
+++
Let $\kappa^2 = \lambda$. Then $\kappa(1 + \frac12M)$ is a root, because $(1 + \frac12M)^2 = 1 + M + \frac14M^2 = 1 + M$.

For $\lambda = 0$ the operator is $B$ itself. The step $M = \frac1\lambda B$ is not possible, since one cannot divide by $0$. And $0 \cdot (1 + M)$ is always $0$, so no $M$ gives a block $B \ne 0$.
:::

So over $\mathbb{C}$ every block with $\lambda \ne 0$ has a root. [Another proof uses ranks.][^ranks]

[^ranks]: See the problem "The square of a block" in [Which numbers decide whether two matrices are similar?](/read/dev.lin.canonical.jordan.one-tiny-entry)

:::atom lin.operator.square-root | Invertible complex operators have square roots
Let $T$ be an invertible operator on a complex vector space of finite dimension. There is an operator $S$ with $S^2 = T$.
:::

Now put both together. [The space is a direct sum of two pieces][^two-pieces]: on the one $T$ is nilpotent, and on the other it is invertible. The invertible piece adds the same number to all ranks, so it does not change the falls.

[^two-pieces]: Write the characteristic polynomial as $t^mg$ with $g(0) \ne 0$. The factors $t^m$ and $g$ are coprime: [How do the factors of a polynomial split a space?](/read/dev.lin.canonical.primary.four-derivatives)

:::atom lin.canonical.square-root | Which operators are squares
Let $T$ be an operator on a vector space $V$ of finite dimension over a field $K$. For $j \ge 1$ let

$$c_j = \operatorname{rank}T^{j-1} - \operatorname{rank}T^j .$$

Consider the condition

(C) if $c_j = c_{j+1}$ for some $j \ge 1$, then this number is even.

(a) If $T = S^2$ for an operator $S$ on $V$, then (C) holds.

(b) If (C) holds and $T$ is nilpotent, then $T = S^2$ for an operator $S$ on $V$.

(c) If (C) holds and $K = \mathbb{C}$, then $T = S^2$ for an operator $S$ on $V$.
:::

[G. W. Cross and P. Lancaster](https://doi.org/10.1080/03081087408817029) gave a condition of this kind for complex matrices in 1974, with the dimensions of the kernels of the powers.

*The condition looks only at what happens at $0$.* An operator that has lost nothing can always be halved over $\mathbb{C}$. One that loses something can be halved only if the losses fit together.

:::write whole-proof proof | An odd number twice
Let $S$ be an operator on a space of finite dimension over a field, let $T = S^2$, and let $c_j = \operatorname{rank}T^{j-1} - \operatorname{rank}T^j$. Prove without looking back: if $c_j = c_{j+1}$ for some $j \ge 1$, then $c_j$ is even.
+++ hint
Let $a_i = \operatorname{rank}S^{i-1} - \operatorname{rank}S^i$. Why is $a_i \ge a_{i+1}$?
+++
Let $a_i = \operatorname{rank}S^{i-1} - \operatorname{rank}S^i$ for $i \ge 1$. This is what $S$ loses on the image of $S^{i-1}$, so it is the dimension of $\operatorname{im}S^{i-1} \cap \ker S$. The images become smaller, so $a_1 \ge a_2 \ge a_3 \ge \cdots$

Since $T^j = S^{2j}$, we have $c_j = \operatorname{rank}S^{2j-2} - \operatorname{rank}S^{2j} = a_{2j-1} + a_{2j}$ and $c_{j+1} = a_{2j+1} + a_{2j+2}$. If the two sums are equal, then $a_{2j-1} \ge a_{2j} \ge a_{2j+1} \ge a_{2j+2}$ forces all four numbers to be equal. So $c_j = 2a_{2j}$.
:::

:::recall guess
This was your guess about the zeros:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Squaring a push cuts each chain into two halves, which are equal or differ by one.
- A nilpotent operator in finite dimension is a square exactly if its chains can be put together in such pairs, where chains of length one may stay alone.
- In ranks, for a nilpotent operator $T$: it is a square exactly if, among the falls of the ranks of $1, T, T^2, \dots$, every number that occurs twice in a row is even. The zeros at the end are allowed, since $0$ is even.
- Over $\mathbb{C}$ every invertible operator in finite dimension is a square. So for a complex operator only its nilpotent piece matters.
- Zeros can help. They are room for the steps in between.
:::

## Problems

::problem x.lin.canonical.late-roots

:::write shuffles proof | Which shuffles are done twice?
A permutation $\tau$ of a finite set is a *square* if $\tau = \sigma^2$ for a permutation $\sigma$ of the same set.

(a) Into which cycles does $\sigma^2$ cut a cycle of $\sigma$ of length $m$?

(b) Show: $\tau$ is a square if and only if for every even number $m$ it has an even number of cycles of length $m$.

(c) The permutation that exchanges two points and moves nothing else is not a square. But its matrix is the square of a complex matrix. Why is this no contradiction?
+++ hint
(b) How can one put two circles of equal length together, so that steps of length two run through each of them?
+++
(a) Steps of length two on a circle with $m$ places. If $m$ is odd, they reach all places, and one cycle of length $m$ is left. If $m$ is even, the odd and the even places separate, and there are two cycles of length $\frac m2$.

(b) Let $\tau = \sigma^2$. By (a) a cycle of $\tau$ of even length $m$ can only come from a cycle of $\sigma$ of length $2m$, and this gives two at once. So there is an even number of them.

Conversely, let $(x_1, \dots, x_m)$ be a cycle of $\tau$ with odd $m$. On these points $\tau^{m+1} = \tau$. So $\tau^{(m+1)/2}$ is a root there. The cycles of even length come in pairs. For $(x_1, \dots, x_m)$ and $(y_1, \dots, y_m)$ take the cycle $(x_1, y_1, x_2, y_2, \dots, x_m, y_m)$. Its square is the two cycles.

(c) The matrix of a permutation is invertible, and over $\mathbb{C}$ every invertible matrix is a square. But the root need not be the matrix of a permutation. *A straight chain falls into halves that may differ by one, and a circle falls into equal halves or stays whole. The two questions are alike, and the answers are not.*
:::
