---
id: dev.ring.crt.family.many-ideals
title: What do many coprime ideals give?
status: draft
commission: many-ideals in docs/proposals/levels/designs/split-ring.yaml
mathematics: dev.ring.crt.family.many-ideals/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
purpose: >-
  For a reader who knows which pairs of remainders occur for two ideals: when the remainders for several ideals can be
  chosen freely, how to write down an element that has them, and what changes when the ideals are not coprime in pairs,
  when multiplication does not commute, or when there are infinitely many of them.
assumes:
  - {atom: ring.crt.image, capability: apply}
  - {atom: ring.crt.preimage, capability: apply}
  - {atom: ring.quotient.ring, capability: apply}
  - {atom: ring.residues.classes, capability: apply}
---

The numbers $6$, $10$ and $15$ have no common factor besides $1$. Yet [any two of them have one][^triangle].

[^triangle]: ![triangle]
  On each side stands the greatest common divisor of the two numbers at its ends.

Divide an integer $x$ by each of the three. Can the three remainders be anything we like?

They cannot. If $x$ leaves $0$ when divided by $6$, it is even. If it leaves $1$ when divided by $10$, it is odd.

:::pause
There are $6 \cdot 10 \cdot 15 = 900$ triples of remainders that one could write down. How many of them occur?
+++
Two integers have the same three remainders exactly when their difference is divisible by $6$, by $10$ and by $15$. This means that it is divisible by $30$. So $30$ triples occur, one in thirty.
:::

And still one can get $1$ from the three together, for $6 + 10 - 15 = 1$. With two numbers such an equation was enough to prescribe both remainders. With three it is not.

:::write guess short | A guess
Which condition on three numbers could make sure that all triples of remainders occur?
:::

::live ring-crt/three

::drills how-many-lists

## A number for each place

A puzzle in an old Chinese book, the *Sunzi suanjing*, asks for a number that leaves $2$ when divided by $3$, then $3$ when divided by $5$, and $2$ when divided by $7$. The book solves it with three numbers.

$$\begin{array}{c|ccc} & \text{by } 3 & \text{by } 5 & \text{by } 7 \\ \hline 70 & 1 & 0 & 0 \\ 21 & 0 & 1 & 0 \\ 15 & 0 & 0 & 1 \end{array}$$

Each of them is [$1$ in one place and $0$ in the others][^places]. So $2 \cdot 70 + 3 \cdot 21 + 2 \cdot 15 = 233$ leaves $2$, $3$ and $2$. We may take away $105 = 3 \cdot 5 \cdot 7$ as often as we like, and $23$ is the smallest positive answer.

[^places]: ![places]
  A row for each of the three numbers, and a column for each division. Dark dots stand for $1$, hollow ones for $0$.

Once the three numbers are found, every other triple costs only one line. So the whole question is where such numbers come from.

Let us ask it for ideals. A ring here has a $1$, but its multiplication need not commute, and ideals are two-sided. An element $x$ has the remainder $r$ modulo an ideal $I$ if $x - r \in I$. Take ideals $I_1, \dots, I_n$, with $n \ge 1$, and send $x$ to the list of its $n$ remainders, that is, to $(x + I_1, \dots, x + I_n)$. The question is whether every list occurs.

:::pause
Suppose that every list occurs. What does this say about $I_1$ and the intersection of the others?
+++
In particular the list $(1, 0, \dots, 0)$ occurs. So there is an element $e$ that lies in all of $I_2, \dots, I_n$, and $1 - e$ lies in $I_1$. Since $1 = (1 - e) + e$, the sum of $I_1$ and the intersection of the others is the whole ring.
:::

Nothing more is needed than one such element for each place.

:::atom ring.crt.onto | One element for each place
Let $I_1, \dots, I_n$ be ideals of a ring $R$, and let $J_k$ be the intersection of all of them except $I_k$. For $n = 1$ put $J_1 = R$. Every list of remainders occurs exactly when $I_k + J_k = R$ for every $k$.

If $e_k \in J_k$ and $1 - e_k \in I_k$ for every $k$, then $a_1 e_1 + \dots + a_n e_n$ has the remainder $a_k$ modulo $I_k$, for every $k$.
:::

For $e_k$ is $1$ modulo $I_k$ and $0$ modulo all the other ideals. So modulo $I_k$ the sum has only one term left, and this is $a_k$.

::drills one-for-one-place

## Two at a time are enough

The condition $I_k + J_k = R$ asks for one element that lies in many ideals at once. Compare it with a condition that only looks at two ideals at a time. We call $I$ and $J$ *coprime* if $I + J = R$. Write $(m)$ for the ideal of the multiples of $m$. For $(m)$ and $(n)$ in $\mathbb{Z}$ this says that $m$ and $n$ have no common factor besides $1$.

If $I_1$ is coprime to $J_1$, then it is coprime to each ideal that contains $J_1$, and so to each of the others. So pairwise coprimeness is necessary. Is it enough?

Look at $70$ again. Among the multiples of $5$, the number $10$ leaves $1$ when divided by $3$. Among the multiples of $7$, the number $7$ does. And $10 \cdot 7 = 70$.

:::pause
Why does the product of $10$ and $7$ have all three remainders right?
+++
It is a multiple of $5$ because $10$ is, and a multiple of $7$ because $7$ is. Modulo $3$ both factors are $1$, and $1 \cdot 1 = 1$.
:::

Now take ideals. Fix $k$. For each other index $j$ the ideals $I_k$ and $I_j$ are coprime, so $1 = b_j + y_j$ with $b_j \in I_k$ and $y_j \in I_j$. The element $y_j$ is $1$ modulo $I_k$ and $0$ modulo $I_j$. Let $e_k$ be the product of all these $y_j$, in any order, or $1$ if there is no other index. Modulo $I_k$ every factor is $1$, and so is the product. And it lies in each $I_j$, because one of its factors does, and ideals absorb products from both sides. So $e_k$ is the element we want.

:::atom ring.crt.family | The theorem on remainders
Let $I_1, \dots, I_n$ be ideals of $R$ with $I_i + I_j = R$ whenever $i \ne j$, and let $D$ be their intersection. Then every list of remainders occurs, and

$$\begin{aligned} R/D &\to R/I_1 \times \dots \times R/I_n , \\ x + D &\mapsto (x + I_1, \dots, x + I_n) \end{aligned}$$

is an isomorphism of rings.
:::

The map respects sums and products, because this is how classes are added and multiplied. Two elements have the same list exactly when their difference lies in all the ideals. So classes modulo the intersection correspond to lists, one to one.

We saw before that this condition is necessary. So here is the full answer: every list occurs *exactly when* any two of the ideals are coprime. What went wrong with $6$, $10$ and $15$ can be seen in two of them already.

::drills which-families

## Or one after the other

One can also take the ideals one at a time. Let any two of $I$, $J$ and $K$ be coprime. First join the conditions modulo $I$ and $J$ into one condition modulo $I \cap J$. Then join this with $K$. The second step needs that $I \cap J$ is coprime to $K$.

:::atom ring.crt.combine | Coprime to both, coprime to the product
Let $I$, $J$ and $K$ be ideals of a commutative ring $R$ with $I + K = R$ and $J + K = R$. Then $IJ + K = R$.
:::

:::aloud
$IJ + K = R$ | I J plus K is R
:::

Here $IJ$ is the ideal of all sums of products $ij$ with $i \in I$ and $j \in J$. It is contained in $I \cap J$, so if $IJ$ is coprime to $K$, then $I \cap J$ is too. For the proof write $1 = i + c$ and $1 = j + d$ with $i \in I$, $j \in J$ and $c, d \in K$, and multiply:

$$1 = (i + c)(j + d) = ij + (id + cj + cd) .$$

The bracket lies in $K$, so $1$ is in $IJ + K$. No two factors were exchanged, so the same proof works in every ring.

:::pause
Both proofs rest on $1 \cdot 1 = 1$. Which of the two would you follow if you have solved three congruences, and then a fourth is added? And which if the moduli stay, and the remainders change every day?
+++
The second proof keeps what is done: the three old conditions are one condition now, and the fourth is joined to it.

The first proof puts all the work into the elements $e_k$, and they do not depend on the remainders. So if only the remainders change, one forms $a_1 e_1 + \dots + a_n e_n$ anew, and nothing else.
:::

Powers of coprime ideals are coprime too. For put $J = I$ in the statement: if $I + K = R$, then $I^2 + K = R$. So one can go on to every power of $I$, and then to every power of $K$. So $8$ and $27$ are coprime [because $2$ and $3$ are][^powers].

[^powers]: From $1 = 3 - 2$ one gets $1 = (3 - 2)^4$. When this is multiplied out, each term contains $2^2$ or $3^3$. So $1$ is a multiple of $4$ plus a multiple of $27$. With a higher power one gets $8$ and $27$.

## The formula for integers

For integers one can find the elements $e_k$ with Euclid's algorithm, once for each modulus.

:::atom ring.crt.bezout-formula | Several congruences at once
Let $m_1, \dots, m_n$ be positive integers, any two of them coprime, let $m$ be their product, and let $M_k = m / m_k$. Choose integers $u_k$ such that $u_k M_k$ leaves the remainder $1$ on division by $m_k$, or $0$ if $m_k = 1$. The integers $x$ that are congruent to $a_k$ modulo $m_k$ for every $k$ are

$$a_1 u_1 M_1 + \dots + a_n u_n M_n$$

and all the integers that differ from it by a multiple of $m$.
:::

Here $M_k$ is the product of the other moduli, so it is $0$ modulo each of them. It is coprime to $m_k$, and so some multiple of it is $1$ modulo $m_k$. Two solutions differ by a number that every $m_k$ divides, and then the product $m$ divides it as well. For $3$, $5$, $7$ the numbers $M_k$ are $35$, $21$, $15$. Of these $21$ and $15$ are right at once. But $35$ leaves $2$ when divided by $3$, and its double $70$ leaves $1$.

::live ring-crt/three show=weights

::drills work-it-out

## The intersection and the product

For $3$, $5$ and $7$ we took away multiples of the product $105$. In the theorem there stands an intersection. For moduli that are coprime in pairs it is the same, since a number that all of them divide is divisible by the product. Is it the same for ideals?

Let $I + J = R$, and write $1 = a + b$ with $a \in I$ and $b \in J$. Let $x$ lie in both ideals. Then

$$x = ax + bx .$$

The first term is an element of $I$ times an element of $J$. In the second the element of $J$ comes first. In a commutative ring this does not matter, and $x$ lies in $IJ$.

:::atom ring.crt.family-product | In a commutative ring the product will do
Let $I_1, \dots, I_n$ be ideals of a commutative ring $R$ with $I_i + I_j = R$ whenever $i \ne j$. Then

$$I_1 \cap \dots \cap I_n = I_1 I_2 \cdots I_n .$$
:::

For more than two ideals join them one after the other: $I_1 I_2$ is coprime to $I_3$, and so on.

:::atom ring.crt.false-product-any-ring.witness | Where the order matters
In the ring of the upper triangular $2 \times 2$ matrices over a field, let $I$ consist of the matrices whose upper left entry is $0$, and $J$ of those whose lower right entry is $0$. Then $I + J = R$, and $IJ = \lbrace 0 \rbrace$. But the matrix with a single $1$ in the upper right corner lies in $I \cap J$.
:::

The two ideals look like this:

$$I : \begin{pmatrix} 0 & u \\ 0 & v \end{pmatrix}, \qquad J : \begin{pmatrix} s & t \\ 0 & 0 \end{pmatrix} .$$

A row of a matrix in $I$ is $(0, u)$ or $(0, v)$. Multiplied by a column of a matrix in $J$, whose lower entry is $0$, it gives $0$. In the other order the products need not vanish, and here they fill the whole intersection. So the theorem with the intersection holds in every ring, and with the product $IJ$ it may fail.

::drills product-or-intersection

## Infinitely many

Send an integer to its remainders modulo *all* primes. Any two of the ideals $(2), (3), (5), \dots$ are coprime. Different integers have different lists, because a number that every prime divides is $0$. Does every list occur?

:::pause no
Is there an integer that leaves $1$ when divided by $2$, and $0$ when divided by every other prime?
+++
Such a number would be divisible by infinitely many primes, so it would be $0$. But $0$ leaves $0$ when divided by $2$.
:::

For the primes up to any bound [there is such a number][^stairs], for example their product without $2$. So the conditions can be met as far as we like, but not all together. In the proof $e_k$ was a product with one factor for each other ideal, and this has no meaning when there are infinitely many.

[^stairs]: ![stairs]
  The remainders of $3$, $15$, $105$ and $1155$ modulo the first six primes. Dark dots mark the places where the remainder is the one we want, $1$ for the prime $2$ and $0$ for the others. In the other places stands the remainder itself. The band shows how far a number is right. Each goes one step further than the one before, and each fails at some later prime.

::live ring-crt/every-prime

And the missing list is no exception. It is known that the lists cannot be counted off one by one, while the integers can. So all lists are missing except those in a sequence.

Infinitely many ideals can behave better. In the ring of all sequences of integers let $I_k$ consist of the sequences whose $k$-th entry is $0$. The remainder modulo $I_k$ is the $k$-th entry, and here every list occurs. Any two of these ideals are coprime as well: the sequence with a single $1$ in place $k$ lies in $I_j$ for $j \ne k$, and $1$ minus this sequence lies in $I_k$. So for infinitely many ideals coprimeness in pairs does not decide the question.

:::recall guess
Your guess was about three numbers. Does it say that any two of them are coprime? If it says less, try it on $6$, $10$ and $15$, and on $2$, $3$ and $4$.
:::

::drills all-primes

## What to take with you

- To meet several conditions at once, look for elements that are $1$ in one place and $0$ in all the others. Combinations of these give a solution for every list, and two solutions differ by an element of the intersection.
- For finitely many ideals, any two of them coprime, such an element can be found as a product, with one factor for each place where it has to be $0$.
- For finitely many ideals every list of remainders occurs exactly when any two of the ideals are coprime. That the sum of all of them is the ring is not enough.
- The theorem speaks of the intersection. In a commutative ring this is the product of the ideals, if any two of them are coprime.

:::write whole-proof proof | The theorem, with nothing in front of you
Let $I_1, \dots, I_n$ be two-sided ideals of a ring $R$ with $1$, and let $I_i + I_j = R$ whenever $i \ne j$. Prove that for all $a_1, \dots, a_n$ in $R$ there is an $x$ in $R$ with $x - a_k \in I_k$ for every $k$. Let $x$ be one such element. Which $x'$ are solutions too?
+++ hint
It is enough to find $e_k$ with $1 - e_k \in I_k$ and $e_k \in I_j$ for all $j \ne k$. Find first an element that does this for a single $j$.
+++
Fix $k$. For each $j \ne k$ write $1 = b_j + y_j$ with $b_j \in I_k$ and $y_j \in I_j$. Let $e_k$ be the product of the $y_j$ in some order, and $e_k = 1$ if there is no $j \ne k$. In $R/I_k$ each $y_j$ is $1$, so $e_k$ is $1$ there, and $1 - e_k \in I_k$. For $j \ne k$ the factor $y_j$ lies in $I_j$, which absorbs products from both sides. So $e_k \in I_j$.

Put $x = a_1 e_1 + \dots + a_n e_n$. Modulo $I_k$ the terms with $j \ne k$ vanish, because $e_j \in I_k$. The term $a_k e_k$ is $a_k$ modulo $I_k$. So $x - a_k \in I_k$.

The element $x'$ is a solution too exactly when $x - x'$ lies in every $I_k$, that is, in $I_1 \cap \dots \cap I_n$.
:::

## Problems

The first problem compares moduli that are coprime in pairs with others. In the second a single number tells whether a list is coprime in pairs.

::problem x.grp.products.crt.04

::problem x.grp.products.crt.05
