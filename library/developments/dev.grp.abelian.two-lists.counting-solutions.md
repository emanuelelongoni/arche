---
id: dev.grp.abelian.two-lists.counting-solutions
title: When are two lists of cyclic groups the same group?
status: draft
commission: the reading "when-two-lists-cyclic-groups" of the inquiry "fg-abelian" in docs/proposals/levels/designs/fg-abelian.yaml
mathematics: dev.grp.abelian.two-lists.counting-solutions/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Write $C_n$ for the cyclic group with $n$ elements. Here are three products of cyclic groups:

$$\begin{gathered} C_6 \times C_{20} \times C_{45}, \\ C_{10} \times C_{60} \times C_9, \\ C_{15} \times C_{30} \times C_{12} . \end{gathered}$$

Each has $5400$ elements. No number stands in two of the lists. Yet two of the three are the same group, in the sense that some isomorphism leads from one to the other.

:::write guess short
Which two are the same? And what would you count in the third one, to be sure that it is different?
:::

## Something to count

An isomorphism does not respect the names of the elements, nor the way in which somebody has built the group. But it does respect equations. If $x^3 = e$, then the image of $x$ satisfies the same equation. So in isomorphic groups the equation $x^3 = e$ has the same number of solutions.

How many are there in $C_6 \times C_{20} \times C_{45}$? A triple $(x, y, z)$ is a solution if $x$, $y$ and $z$ are. So we may count in each factor and multiply.

:::pause
How many solutions has $x^3 = e$ in $C_6$, in $C_{20}$ and in $C_{45}$? What would you say about $x^n = e$ in $C_N$?
+++
In $C_6$ there are three, in $C_{20}$ one, in $C_{45}$ three. In general let $g$ generate $C_N$. Then $(g^a)^n = e$ means that $N$ divides $an$. With $d = \gcd(n, N)$ this says that $a$ is a multiple of $\frac Nd$. From $0$ to $N - 1$ there are $d$ such multiples.
:::

:::atom grp.abelian.size-of-killed-subgroup | How many solutions
Let $G$ be the direct product of cyclic groups with $n_1, \dots, n_s$ elements, and let $n \ge 1$. In $G$ the equation $x^n = e$ has
$$\gcd(n, n_1) \cdots \gcd(n, n_s)$$
solutions.
:::

For $n = 3$ the first group has $3 \cdot 1 \cdot 3 = 9$ solutions, the second one $1 \cdot 3 \cdot 3 = 9$. The third one has $3 \cdot 3 \cdot 3 = 27$. So the third group is not like the other two.

That the first two are the same is another matter. For this we need an isomorphism, and one gets it by cutting. If $m$ and $n$ have no common divisor except $1$, then [$C_{mn}$ is isomorphic to $C_m \times C_n$][^crt]. So every cyclic group is a product of cyclic groups whose orders are powers of primes. For $C_{20}$ these are $C_4$ and $C_5$. So the first two products become

$$\begin{gathered} C_2 \times C_3 \times C_4 \times C_5 \times C_9 \times C_5, \\ C_2 \times C_5 \times C_4 \times C_3 \times C_5 \times C_9 . \end{gathered}$$

[^crt]: The pair of a generator of $C_m$ and one of $C_n$ has the order $mn$ if $m$ and $n$ have no common divisor except $1$. [More about this](/read/dev.grp.products.crt.two-wheels).

These are the same factors in another order. So the first two groups are isomorphic. The third one gives $C_3 \times C_5 \times C_2 \times C_3 \times C_5 \times C_4 \times C_3$, where $C_9$ is missing.

:::recall guess
The first two are the same, and the third one differs in the number of solutions of $x^3 = e$. It would also do to look for an element of order $9$.
:::

::drills count

## Is it enough to count?

Now we know two ways to compare. If the lists of prime powers agree, the groups are isomorphic. If some equation $x^n = e$ has different numbers of solutions, they are not. But what if two lists of prime powers are different? Could the groups still be isomorphic, by some isomorphism that does not respect the factors?

Let us look at one prime. $C_8 \times C_4$ has the list $8, 4$. We [draw a row of boxes][^boxes] for each factor, three boxes for $8 = 2^3$ and two for $4 = 2^2$. Then we count solutions.

[^boxes]: ![boxes]
  The rows are the factors $8$ and $4$. The columns can be read off from the group alone. The first two columns contain $4$ boxes, and $x^4 = e$ has $2^4$ solutions.

$$\begin{array}{c|ccc} n & 2 & 4 & 8 \\ \hline \text{solutions of } x^n = e & 4 & 16 & 32 \end{array}$$

From one equation to the next the number grows by the factors $4$, $4$ and $2$. These are $2^2$, $2^2$ and $2^1$, and $2, 2, 1$ are the heights of the columns.

:::pause
Why must this be so? What does a factor $C_{p^f}$ contribute when one goes from $x^{p^{k-1}} = e$ to $x^{p^k} = e$?
+++
In $C_{p^f}$ the first equation has $p^{k-1}$ solutions and the second one $p^k$, as long as $k \le f$. So the factor contributes a $p$ if its row reaches the $k$th column. If $k > f$, both equations have $p^f$ solutions. So the quotient of the two numbers is $p$ to the height of the $k$th column.
:::

We have used the factors to count. But the number of solutions depends only on the group, however one writes it as a product. So the heights of the columns belong to the group itself. And the columns determine the rows: the number of rows with exactly $k$ boxes is the difference between the heights of the $k$th column and the next one.

:::atom grp.abelian.isomorphism-criterion | Counting decides
Let $G$ and $H$ be finite abelian groups. The following statements are equivalent.

(a) $G$ and $H$ are isomorphic.

(b) If one writes $G$ and $H$ as products of cyclic groups whose orders are powers of primes, all greater than $1$, one gets the same list of orders, up to the arrangement.

(c) For each $n \ge 1$ the equation $x^n = e$ has as many solutions in $G$ as in $H$.
:::

:::atom grp.abelian.isomorphism-criterion.proof-cycle-of-implications | Once round
From (a) to (c): an isomorphism carries solutions to solutions, and so does its inverse.

From (c) to (b): [both groups are products of cyclic groups][^exists], and these can be cut into cyclic groups whose orders are powers of primes. For a prime $p$ and $k \ge 1$ let $c_k$ be the number of factors whose order is divisible by $p^k$. The factors that belong to other primes have only one solution of $x^{p^k} = e$. So the number of solutions of $x^{p^k} = e$ is $p^{c_k}$ times the number of solutions of $x^{p^{k-1}} = e$. So $c_k$ is the same for $G$ and $H$, and with it $c_k - c_{k+1}$, the number of factors of order $p^k$.

From (b) to (a): factors with the same order are isomorphic, and one maps one after the other.
:::

[^exists]: Every finite abelian group is a direct product of cyclic groups. [More about this](/read/dev.grp.abelian.splitting.a-bad-partner).

The orders in (b) are called the *elementary divisors* of the group.

::live grp-abelian/two-lists

## How little is too little?

Counting the solutions of all equations looks like much work. Would two or three numbers do, for example the number of elements and the exponent, that is, the largest order? Up to $15$ elements this works. With $16$ elements it fails: $C_4 \times C_4$ and $C_4 \times C_2 \times C_2$ both have the exponent $4$. But $x^2 = e$ has $4$ solutions in the first group and $8$ in the second.

So let us add a third number, how many generators are needed at least. This is $2$ and $3$ for the two groups. In terms of boxes for one prime we now know the number of boxes, the length of the longest row, and [the number of rows][^rows]. For a long time this is enough. It fails for the first time at $128$ elements.

[^rows]: In a group with $p^a$ elements the $p$th powers form a subgroup, and the quotient is a vector space over the field with $p$ elements. Its dimension is the number $r$ of cyclic factors. So fewer than $r$ elements cannot generate the group, and $r$ can.

:::pause
Find two different diagrams with seven boxes, three rows, and a longest row with three boxes. Which equation tells the two groups apart?
+++
The rows $3, 3, 1$ and $3, 2, 2$. The groups are $C_8 \times C_8 \times C_2$ and $C_8 \times C_4 \times C_4$. The equations $x^2 = e$ and $x^8 = e$ have $8$ and $128$ solutions in both. But $x^4 = e$ has $4 \cdot 4 \cdot 2 = 32$ solutions in the first group and $64$ in the second.
:::

Counting all solutions says the same as knowing how many elements of each order there are. For groups that are not commutative [even this is not enough](/read/dev.grp.classification.order-statistics.counting-orders). There is a group with $16$ elements that is not commutative and has as many elements of each order as $C_4 \times C_4$. Where does our proof use that the groups are commutative? In its first words after "from (c) to (b)", when it calls both groups products of cyclic groups.

## The two forms

The list of prime powers has one disadvantage. One has to cut everything, even a cyclic group. There is a second list that puts the pieces together again, as far as possible.

For $5400$ elements and the first group the prime powers are $4, 2$ and $9, 3$ and $5, 5$. Take the largest one for each prime. As they have no common divisors, $C_4 \times C_9 \times C_5$ is $C_{180}$. The next ones give $C_2 \times C_3 \times C_5 \cong C_{30}$. So the first group is $C_{30} \times C_{180}$, and $30$ divides $180$.

:::atom grp.abelian.invariant-factors | Each divides the next
Every finite abelian group is isomorphic to $C_{d_1} \times \cdots \times C_{d_r}$ for exactly one list of numbers $1 < d_1$, $d_1 \mid d_2 \mid \cdots \mid d_r$. The trivial group has the empty list.
:::

:::pause
Why is there only one such list? The elementary divisors are known already.
+++
Cut each $C_{d_i}$ into prime powers. As $d_i$ divides $d_{i+1}$, the power of $p$ in $d_i$ is at most as large as that in $d_{i+1}$. So the last number $d_r$ has the largest elementary divisor for each prime, $d_{r-1}$ has the next ones, and so on. So the elementary divisors determine $d_r$, then $d_{r-1}$, down to $d_1$.
:::

The numbers $d_1, \dots, d_r$ are the *invariant factors*. The last one is the exponent, and [their number][^number] is the smallest number of generators. The third of our groups is $C_3 \times C_{30} \times C_{60}$.

[^number]: All $d_i$ are divisible by some prime $p$ that divides $d_1$. So $x^p = e$ has $p^r$ solutions in the group, and its quotient by the $p$th powers has $p^r$ elements as well. Fewer than $r$ elements cannot generate this quotient.

## All of them

Now we can list all abelian groups with $n$ elements. For a power $p^a$ of a prime they are the diagrams with $a$ boxes, that is, the ways to write $a$ as a sum of positive whole numbers when the order of the terms does not matter. Such a way is called a *partition* of $a$. For $a = 4$ we have

$$4 = 3 + 1 = 2 + 2 = 2 + 1 + 1 = 1 + 1 + 1 + 1 ,$$

so there are [five abelian groups with $16$ elements][^five]. It does not matter which prime $p$ is. There are also five abelian groups with $81$ elements.

[^five]: ![five]
  $C_{16}$, $C_8 \times C_2$, $C_4 \times C_4$, $C_4 \times C_2 \times C_2$ and $C_2 \times C_2 \times C_2 \times C_2$.

:::atom grp.abelian.number-of-abelian-groups | How many abelian groups
Let $P(a)$ be the number of partitions of $a$. If $n = p_1^{a_1} \cdots p_k^{a_k}$ with different primes $p_i$ and all $a_i \ge 1$, then up to isomorphism there are exactly
$$P(a_1) \cdots P(a_k)$$
abelian groups with $n$ elements.
:::

For each prime one chooses a diagram, and the choices are independent of each other. The first values are

$$\begin{array}{c|cccccc} a & 1 & 2 & 3 & 4 & 5 & 6 \\ \hline P(a) & 1 & 2 & 3 & 5 & 7 & 11 \end{array}$$

So there are exactly $11 \cdot 11 = 121$ abelian groups with a million elements, since $10^6 = 2^6 \cdot 5^6$.

::drills forms

:::write whole-proof proof | The heart of the proof, from memory
Let $p$ be a prime number, and let $G$ be isomorphic to $C_{p^{e_1}} \times \cdots \times C_{p^{e_s}}$ with all $e_i \ge 1$. Prove that the numbers $e_1, \dots, e_s$ are determined by $G$, up to their arrangement.
+++ hint
Count the solutions of $x^{p^k} = e$ for $k = 0, 1, 2, \dots$
+++
Let $a_k$ be the number of solutions of $x^{p^k} = e$ in $G$. It depends only on $G$. In $C_{p^{e}}$ this equation has $\gcd(p^k, p^e) = p^{\min(k, e)}$ solutions, and a tuple is a solution if each of its entries is. So $a_k = p^{\min(k, e_1) + \cdots + \min(k, e_s)}$. From $k - 1$ to $k$ the number $\min(k, e_i)$ grows by $1$ if $e_i \ge k$, and otherwise it stays. So $\frac{a_k}{a_{k-1}} = p^{c_k}$, where $c_k$ is the number of $i$ with $e_i \ge k$. The number of $i$ with $e_i = k$ is $c_k - c_{k+1}$. So $G$ determines how often each $k \ge 1$ stands in the list.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To tell two finite abelian groups apart, count the solutions of $x^n = e$. In a product of cyclic groups their number is the product of the $\gcd(n, n_i)$.
- To see that they are isomorphic, cut all cyclic factors into prime powers and compare the lists.
- For one prime, rows of boxes are factors and columns are counts. The columns know nothing of the factors, so the rows are determined.
- There are as many abelian groups with $p^a$ elements as partitions of $a$, whatever the prime $p$ is.
:::

## Problems

:::write only-cyclic proof | When there is only one
For which numbers $n \ge 1$ is every abelian group with $n$ elements cyclic?
+++
Exactly for those that no square $p^2$ of a prime divides. The number of abelian groups with $n = p_1^{a_1} \cdots p_k^{a_k}$ elements is $P(a_1) \cdots P(a_k)$. We have $P(1) = 1$, and $P(a) \ge 2$ for $a \ge 2$, because $a = (a - 1) + 1$ is a second way. So there is exactly one group if and only if all $a_i$ are $1$. For $n = 1$ there is one as well. One of the groups is always the cyclic one, so if there is only one, it is cyclic.
:::

:::write seventy-two short | All with seventy-two elements
List all abelian groups with $72$ elements, first by prime powers and then by numbers each of which divides the next.
+++
As $72 = 2^3 \cdot 3^2$, there are $3 \cdot 2 = 6$.
$$\begin{array}{l|l} \text{prime powers} & \text{each divides the next} \\ \hline 8, 9 & 72 \\ 4, 2, 9 & 2, 36 \\ 2, 2, 2, 9 & 2, 2, 18 \\ 8, 3, 3 & 3, 24 \\ 4, 2, 3, 3 & 6, 12 \\ 2, 2, 2, 3, 3 & 2, 6, 6 \end{array}$$
:::

:::write cancel proof | Cancelling a factor
Let $G$, $H$ and $K$ be finite abelian groups, and suppose that $G \times K$ is isomorphic to $H \times K$. Show that $G$ is isomorphic to $H$. Find an infinite abelian group $K$ for which this fails.
+++ hint
Count solutions. In a product their numbers multiply.
+++
Let $g_n$, $h_n$ and $k_n$ be the numbers of solutions of $x^n = e$ in $G$, $H$ and $K$. Then $g_nk_n = h_nk_n$ for each $n \ge 1$. As $e$ is always a solution, $k_n \ge 1$, and $k_n$ is finite. So $g_n = h_n$ for all $n$, and the theorem says that $G$ and $H$ are isomorphic.

Let $K$ be the group of all infinite sequences $(x_1, x_2, \dots)$ with entries in $C_2$. Then $C_2 \times K$ is isomorphic to $K$, for one can put the new entry in front of the sequence. So with $G = C_2$ and $H$ trivial we have $G \times K \cong H \times K$, but not $G \cong H$.
:::
