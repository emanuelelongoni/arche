---
id: dev.grp.abelian.random.coin-table
title: Which abelian group does a random matrix give?
status: draft
commission: the reading "what-does-a-random-matrix-give" of the inquiry "fg-abelian" in docs/proposals/levels/designs/fg-abelian.yaml
mathematics: dev.grp.abelian.random.coin-table/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Fill a square table with whole numbers. Each of them is found by throwing a coin twenty times, so it is one of the numbers from $0$ to $2^{20} - 1$, written with twenty binary digits.

[Such a table describes an abelian group][^relations]. Divide $\mathbb{Z}^k$ by the subgroup that the $k$ columns generate. Unless the determinant is $0$, and [this almost never happens][^zero], the group is finite. Then it is a product of cyclic groups whose numbers of elements are powers of primes. We keep only the factors whose number of elements is a power of $2$. Their product is the *$2$-part* of the group.

[^relations]: Here each row stands for a generator, and each column is a relation. [More about this](/read/dev.grp.abelian.matrix.four-friends).

[^zero]: Its probability is at most $2^{-19}$, however large the table is.

Three groups with eight elements can come out: $C_8$, $C_4 \times C_2$ and $C_2 \times C_2 \times C_2$.

:::write guess short
Which of $C_8$ and $C_2 \times C_2 \times C_2$ will you meet more often if you fill many large tables? How much more often?
:::

Here the coins are thrown for you.

::live grp-abelian/throw

The cyclic group comes again and again, and the other one hardly ever. The trivial group and $C_2$ seem to be equally frequent. But no group was mentioned when the coins were thrown. How do they know?

## How often a group is a quotient

A table with $k$ columns gives a group $M$ in two steps. The columns generate a subgroup $N$ of $\mathbb{Z}^k$, and the quotient $\mathbb{Z}^k / N$ is $M$. So we ask first how many subgroups $N$ have a quotient isomorphic to $M$. After that we ask how likely it is that the columns generate a given $N$.

If $\mathbb{Z}^k / N$ is isomorphic to $M$, then [$N$ is the kernel of a homomorphism][^first] from $\mathbb{Z}^k$ onto $M$. Such a homomorphism is known as soon as we know the images of the $k$ unit vectors, and these may be any $k$ elements that generate $M$. So let us count the lists of $k$ elements that generate $M$.

[^first]: Conversely, if $f$ maps $\mathbb{Z}^k$ onto $M$ and has the kernel $N$, then $\mathbb{Z}^k / N \cong M$. [More about this](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel).

For $C_8$ this is easy. We write the group as the numbers modulo $8$ with addition. A list generates it exactly if one of its members is odd.

:::pause
How many lists of $k$ elements generate $C_8$?
+++
There are $8^k$ lists, and $4^k$ of them have only even members. So there are $8^k - 4^k = 8^k(1 - 2^{-k})$.
:::

Whether a number is odd can be seen modulo $2$. In every group whose number of elements is a power of a prime $p$ it is like this. Let $M$ be such an abelian group, written with addition, and let $pM$ be the set of all $px$ with $x \in M$. Then $M / pM$ is a vector space over the field $\mathbb{F}_p$ with $p$ elements, and *a list generates $M$ as soon as it generates $M / pM$*.

:::atom grp.sums.surjections | How often a group is a quotient
Let $M$ be a finite abelian group whose order is a power of the prime $p$, and let $r$ be the dimension of $M / pM$ over $\mathbb{F}_p$. Let $k \ge 0$.

(a) The elements $x_1, \dots, x_k$ generate $M$ exactly if their classes generate $M / pM$.

(b) The number of homomorphisms from $\mathbb{Z}^k$ onto $M$ is
$$|M|^k \prod_{i=0}^{r-1} \big(1 - p^{\,i-k}\big) .$$

(c) The number of subgroups $N$ of $\mathbb{Z}^k$ with $\mathbb{Z}^k / N \cong M$ is the number in (b) divided by $|\operatorname{Aut} M|$.
:::

:::atom grp.sums.surjections.proof | Look modulo p, and forget the names
*(a)* Let the classes generate $M / pM$, and let $K$ be the subgroup that the $x_i$ generate. Then $M = K + pM$. If we put this into itself, we get $M = K + p(K + pM) = K + p^2M$, then $M = K + p^3M$, and so on. But for large $j$ there is only $0$ in $p^jM$. So $M = K$. The other direction is clear.

*(b)* We count the lists of $k$ vectors that generate $\mathbb{F}_p^r$. Write them as the columns of a matrix with $r$ rows. They generate the space exactly if the $r$ rows have no relation. The first row can be chosen in $p^k - 1$ ways, the next one in $p^k - p$ ways, since it must not be a multiple of the first one, and so on. This gives $\prod_{i=0}^{r-1}(p^k - p^i)$ lists. Among all $p^{rk}$ lists this is the part $\prod_{i=0}^{r-1}(1 - p^{i-k})$. Each class in $M / pM$ has equally many elements. So among the $|M|^k$ lists of elements of $M$ the same part generates $M$.

*(c)* Two homomorphisms $f$ and $g$ onto $M$ have the same kernel exactly if $g = \alpha \circ f$ for an isomorphism $\alpha$ from $M$ to $M$. This $\alpha$ is determined, because $f$ takes every value. So each kernel belongs to exactly $|\operatorname{Aut} M|$ homomorphisms.
:::

An isomorphism from $M$ to $M$ is called an *automorphism*, and $\operatorname{Aut} M$ is the group of all of them. They are the symmetries of $M$. In (c) they do the decisive thing. For large $k$ the number in (b) is close to $|M|^k$, whatever the group is. So $C_8$ and $C_2 \times C_2 \times C_2$ can be written as images of $\mathbb{Z}^k$ in nearly the same number of ways. But the more symmetries a group has, the more of these ways differ only by the names of the elements, and have the same kernel.

:::pause
How many automorphisms does $C_8$ have, and how many does $C_2 \times C_2 \times C_2$ have?
+++
An automorphism of $C_8$ sends a generator to a generator, and there are $4$ of them. The other group is the space $\mathbb{F}_2^3$, and its automorphisms send a basis to a basis. For the first vector there are $7$ choices, then $6$, then $4$. In all there are $168$.
:::

And $168 = 42 \cdot 4$. But this is only the first of the two steps.

::drills symmetries

## The columns have to hit

Let $N$ be a subgroup of $\mathbb{Z}^k$ with a quotient of $8$ elements. How likely is it that $k$ columns of random numbers generate $N$?

First, all columns must lie in $N$. One vector in eight lies in $N$. The same is true for a random column, because $N$ contains all vectors whose entries are divisible by $2^{20}$, and the random entries run once through all remainders modulo $2^{20}$. So all $k$ columns lie in $N$ with the probability $8^{-k}$.

Second, they must generate $N$. We only ask for the $2$-part of the quotient. So it is enough that they generate $N$ [up to vectors divisible by $2^{20}$][^part], and by the theorem this can be seen in $N / 2N$. But $N$ [has a basis with $k$ elements][^basis], as $\mathbb{Z}^k$ itself has. So $N / 2N$ is $\mathbb{F}_2^k$. The columns are $k$ random vectors in this space, and they generate it with the probability

$$\big(1 - \tfrac12\big)\big(1 - \tfrac14\big) \cdots \big(1 - \tfrac1{2^k}\big) .$$

[^part]: Here one uses that $2^{19}$ times each element of $M$ is $0$. For groups with more than $2^{19}$ elements this can fail, and then the entries would have to be larger.

[^basis]: A subgroup of $\mathbb{Z}^k$ with a finite index has a basis with $k$ elements. [More about this](/read/dev.grp.abelian.lattices.one-point-in-three).

*Nothing in the second step depends on the group.* And in the first step only the number of elements plays a role. The factor $|M|^{-k}$ is small, but there are about $|M|^k$ homomorphisms, and the two cancel.

:::atom grp.sums.random | The group of a random table
Let $p$ be a prime number and $e \ge 1$. Choose the entries of a table with $k$ rows and $k$ columns independently, each of the numbers $0, 1, \dots, p^e - 1$ with the same probability. Let $R = \mathbb{Z} / p^e$, and let $Q$ be the group $R^k$ divided by the subgroup that the columns generate.

Let $M$ be a finite abelian group with $p^{e-1}M = 0$, and let $r$ be the dimension of $M / pM$ over $\mathbb{F}_p$. Then $Q \cong M$ has the probability
$$\frac{1}{|\operatorname{Aut} M|} \prod_{i=1}^{k} (1 - p^{-i}) \prod_{i=k-r+1}^{k} (1 - p^{-i}) .$$
For $k \to \infty$ this tends to $\displaystyle \frac{1}{|\operatorname{Aut} M|} \prod_{i \ge 1} (1 - p^{-i})$.
:::

:::atom grp.sums.random.proof | Hit a subgroup, and add
Let $N$ be a subgroup of $R^k$ whose quotient is isomorphic to $M$. All columns lie in $N$ with the probability $|M|^{-k}$.

*They generate $N$.* As $p^{e-1}M = 0$, all elements of $p^{e-1}R^k$ lie in $N$, and these are the $p^k$ solutions of $px = 0$ in $R^k$. So the homomorphism $x \mapsto px$ from $N$ to $N$ has a kernel with $p^k$ elements, and its image $pN$ has the index $p^k$ in $N$. So $N / pN$ has the dimension $k$. By the count of lists, now for $N$ in place of $M$ and with $r = k$, the part $\prod_{i=1}^{k}(1 - p^{-i})$ of all lists of $k$ elements of $N$ generates $N$.

*Add over all $N$.* The subgroups of $R^k$ with quotient $M$ correspond to those of $\mathbb{Z}^k$, because $p^eM = 0$. Their number is $\frac{|M|^k}{|\operatorname{Aut} M|} \prod_{i=0}^{r-1}(1 - p^{i-k})$. No table generates two of them. So we multiply this number by $|M|^{-k} \prod_{i=1}^{k}(1 - p^{-i})$, and $|M|^k$ cancels.

*Large tables.* The number $r$ is fixed. So for $k \to \infty$ the last $r$ factors tend to $1$.
:::

So for large tables one meets $C_8$ about $42$ times as often as $C_2 \times C_2 \times C_2$. For ten rows the exact quotient is [a little larger][^ten]. The first product is $0.2887\dots$ for large $k$ and $p = 2$. This gives the following table of [probabilities in percent][^bars].

$$\begin{array}{c|ccccccc} & 1 & C_2 & C_4 & C_2^2 & C_8 & C_4 \!\times\! C_2 & C_2^3 \\ \hline |\!\operatorname{Aut}\!| & 1 & 1 & 2 & 6 & 4 & 8 & 168 \\ \% & 28.9 & 28.9 & 14.4 & 4.8 & 7.2 & 3.6 & 0.2 \end{array}$$

[^ten]: It is $42 \cdot \frac{512}{511} \cdot \frac{256}{255} = 42.2\dots$ In a table with few rows there is less room for a group that needs three generators.

[^bars]: ![bars]
  One over the number of automorphisms, for the groups with $1$, $2$, $4$ and $8$ elements.

:::recall guess
For large tables $C_8$ is $42$ times as frequent as $C_2 \times C_2 \times C_2$, because it has $4$ automorphisms and the other one has $168$.
:::

Why should one be content with such a law, where the number of symmetries stands in the denominator? It is what happens when one chooses at random among all tables with names.

:::pause
Give the names $1, 2, 3, 4$ to the four elements of a group, in all possible ways, and write down its table. How many different tables come from $C_4$, and how many from $C_2 \times C_2$?
+++
There are $24$ ways to give the names. Two of them lead to the same table exactly if an automorphism carries the one to the other. So $C_4$ has $\frac{24}{2} = 12$ tables, and $C_2 \times C_2$ has $\frac{24}{6} = 4$.
:::

In general a group $M$ with $n$ elements has $\frac{n!}{|\operatorname{Aut} M|}$ tables with the names $1, \dots, n$. The permutations of the names move the tables of $M$ around, and the automorphisms are [those that keep a given table][^orbit]. So whoever chooses one of the tables at random meets a group with the weight one over the number of its symmetries. In a similar way a homomorphism from $\mathbb{Z}^k$ onto $M$ gives names to the elements of $M$. For large $k$ all groups of one size have nearly the same number of such homomorphisms, and again the symmetries make the difference.

[^orbit]: A group that moves things has as many elements as the number of places that one thing can reach, times the number of elements that keep it where it is. [More about this](/read/dev.grp.actions.burnside.counting-orbits).

::drills chances

## All the weights together

The limits in the theorem should be the probabilities of all possible results. Then their sum over all groups $M$ is $1$. For this the sum of all $\frac{1}{|\operatorname{Aut} M|}$ has to be one over the product in the theorem. But could a part of the probability not get lost, because for larger and larger tables larger and larger groups come out?

To find the sum, count the subgroups of $\mathbb{Z}^k$ with the index $p^n$ in two ways. The first way is to sort them by their quotient, as we have done. If one divides by $p^{nk}$ and lets $k$ grow, what is left is

$$\sum_{|M| = p^n} \frac{1}{|\operatorname{Aut} M|} .$$

The second way is to write down their [triangular bases][^triangular]. A subgroup of index $p^n$ has $k$ numbers on the diagonal, with the product $p^n$. If the exponent $n$ is distributed over the $k$ places as $n = m_0 + m_1 + \cdots + m_{k-1}$, there are $p^{0 \cdot m_0 + 1 \cdot m_1 + \cdots + (k-1)m_{k-1}}$ bases. We divide by $p^{nk}$ here too. Then the place $i$ contributes $p^{-(k-i)}$ for each of the $m_i$ units that it has received. With $j = k - i$ this is $p^{-j}$, where $j$ is one of the numbers $1, \dots, k$. So we get the sum of

$$p^{-(j_1 + j_2 + \cdots + j_n)}$$

over all lists $j_1 \ge j_2 \ge \cdots \ge j_n$ of $n$ numbers between $1$ and $k$. When $k$ grows, all lists of $n$ positive whole numbers occur in the end.

[^triangular]: In the plane they have the form $(e, 0)$, $(a, d)$ with $0 \le a < e$. We number the places from the last vector to the first, so $d = p^{m_0}$ and $e = p^{m_1}$, and $a$ has $p^{m_1}$ values. In general the number on the diagonal at the place $i$ bounds one entry in each of $i$ other vectors. This gives $p^{i \cdot m_i}$ choices. [The count in full](/atom/grp.sums.count-lattices).

Such lists are well known to us. The list $j_1 \ge j_2 \ge \cdots \ge j_n$ is [the type of the group][^type] $C_{p^{j_1}} \times \cdots \times C_{p^{j_n}}$, and $p^{-(j_1 + \cdots + j_n)}$ is one over the number of its elements. Now let $M$ run over the abelian groups whose order is a power of $p$, one from each class, and count the cyclic factors with more than one element. For each $n$

$$\sum_{|M| = p^n} \frac{1}{|\operatorname{Aut} M|} = \sum_{M \text{ with } n \text{ factors}} \frac{1}{|M|} .$$

[^type]: For each prime power the abelian groups correspond to the lists of exponents. [More about this](/read/dev.grp.abelian.two-lists.counting-solutions).

:::pause
Check this for $p = 2$ and $n = 1$.
+++
On the left there is only $C_2$, with one automorphism. So the sum is $1$. On the right there are $C_2, C_4, C_8, \dots$, and $\frac12 + \frac14 + \frac18 + \cdots = 1$.
:::

If we now add over all $n$, then on both sides every group occurs once.

:::atom grp.sums.sizes-and-symmetries | Sizes and symmetries
Let $p$ be a prime number. In the sums $M$ runs over the finite abelian groups whose order is a power of $p$, one from each class of isomorphic groups.

(a) For each $n \ge 0$
$$\sum_{|M| = p^n} \frac{1}{|\operatorname{Aut} M|} = \prod_{i=1}^{n} \frac{p^{\,i-1}}{p^i - 1} .$$

(b) (P. Hall, 1938)
$$\sum_M \frac{1}{|\operatorname{Aut} M|} = \prod_{i \ge 1} \frac{1}{1 - p^{-i}} = \sum_M \frac{1}{|M|} .$$
:::

:::atom grp.sums.sizes-and-symmetries.proof | Sort the lists in two ways
*(b)* We have seen that the sum on the left is the sum of $p^{-(j_1 + \cdots + j_n)}$ over all finite lists of positive whole numbers in decreasing order, and so is the sum on the right. All terms are positive. So the order in which one adds them does not matter. A list is known if one knows how often each number $j$ occurs in it. So the sum is the product over all $j \ge 1$ of
$$1 + p^{-j} + p^{-2j} + \cdots = \frac{1}{1 - p^{-j}} .$$

*(a)* Let $c(n)$ be the sum over the lists with $n$ members. If we subtract $1$ from each member and leave out the zeros, we get a list with at most $n$ members, and every such list arises once. Its sum is smaller by $n$. So $c(n) = p^{-n}\big(c(0) + c(1) + \cdots + c(n)\big)$. The same for $n - 1$ gives $c(0) + \cdots + c(n-1) = p^{n-1}c(n-1)$. So $c(n) = p^{-n}\big(p^{n-1}c(n-1) + c(n)\big)$, that is $c(n) = \frac{p^{n-1}}{p^n - 1} \, c(n-1)$. And $c(0) = 1$.
:::

For $p = 2$ both sums in (b) are $3.4627\dots$, and one over this number is the $0.2887\dots$ from above. So nothing gets lost. The two sums have the same total, but not order by order. For $1, 2, 4, 8$ elements the symmetries give $1, 1, \frac23, \frac{8}{21}$, and the sizes give $1, \frac12, \frac24, \frac38$.

There is a place in mathematics where [no coin is thrown, and still the same law seems to hold][^class].

[^class]: To each number $\sqrt{-d}$ with a whole number $d \ge 1$ belongs a finite abelian group, the class group, that measures how far factorisation into primes fails among the numbers built from it. In 1984 H. Cohen and H. W. Lenstra conjectured that for odd primes $p$ the $p$-parts of these groups are distributed with the weights $\frac{1}{|\operatorname{Aut} M|}$. For $p = 3$ the average number of solutions of $x^3 = e$ is known to be the one that they predict (H. Davenport and H. Heilbronn, 1971). In December 2026 Google DeepMind and C. Pagano announced a proof of the same for $5$, and no published review of it is known. Most of the conjecture is open.

::drills lists

:::write whole-proof proof | The law, from memory
Let $p$ be a prime number, $M$ a finite abelian group with $p^{e-1}M = 0$ and $R = \mathbb{Z} / p^e$. Choose $k$ elements of $R^k$ at random. Show that the probability that they generate a subgroup whose quotient is isomorphic to $M$ is $\frac{1}{|\operatorname{Aut} M|}$ times $s$ times a number that does not depend on $M$, where $s$ is the probability that $k$ random elements of $M$ generate $M$. You may use that $k$ elements of a finite abelian group $X$ whose order is a power of $p$ generate $X$ exactly if their classes generate $X / pX$.
+++
There are $|M|^k s$ lists of $k$ elements that generate $M$. As $p^eM = 0$, they are the lists of images of the unit vectors for the homomorphisms from $R^k$ onto $M$. Two of these homomorphisms have the same kernel exactly if they differ by an automorphism of $M$, and this automorphism is determined. So there are $\frac{|M|^k s}{|\operatorname{Aut} M|}$ subgroups $N$ of $R^k$ with $R^k / N \cong M$.

Let $N$ be one of them. It has the index $|M|$. So all $k$ random elements lie in $N$ with the probability $|M|^{-k}$. If they do, every list of elements of $N$ is equally likely. As $p^{e-1}M = 0$, the group $N$ contains $p^{e-1}R^k$, that is, all $p^k$ solutions of $px = 0$ in $R^k$. So multiplication by $p$ on $N$ has a kernel with $p^k$ elements, and $N / pN$ has $p^k$ elements. So $N / pN$ is a vector space with the dimension $k$, and $k$ random elements of $N$ generate $N$ with the probability $c$ that $k$ random vectors generate $\mathbb{F}_p^k$. This number depends only on $p$ and $k$.

The events for different $N$ exclude each other. So the probability is $\frac{|M|^k s}{|\operatorname{Aut} M|} \cdot |M|^{-k} \cdot c = \frac{s \, c}{|\operatorname{Aut} M|}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a finite abelian group whose order is a power of $p$, elements generate everything if they do so modulo $p$.
- Kernels are homomorphisms onto $M$ without the names: divide by the number of automorphisms.
- A large random table gives $M$ with a probability proportional to $\frac{1}{|\operatorname{Aut} M|}$. The size of $M$ cancels.
- The sum of all $\frac{1}{|\operatorname{Aut} M|}$ is the sum of all $\frac{1}{|M|}$. Both are one sum over lists of numbers.
:::

## Problems

:::write modulo-four proof | A small table
Take tables with two rows and two columns, whose entries are $0, 1, 2, 3$, each with the same probability. Divide $(\mathbb{Z} / 4)^2$ by the subgroup that the columns generate. What does the formula of the theorem give for the trivial group, for $C_2$ and for $C_4$? A list of all $256$ tables gives $96$, $72$ and $72$ tables. For which group is the formula not allowed, and where does its proof fail?
+++ hint
For which of the three groups is $p^{e-1}M = 0$ with $p = 2$ and $e = 2$?
+++
Here $k = 2$, and $(1 - \frac12)(1 - \frac14) = \frac38$. The trivial group has $r = 0$ and gets $\frac38 = \frac{96}{256}$. For $C_2$ we have $r = 1$ and one automorphism, so it gets $\frac38 \cdot \frac34 = \frac{72}{256}$. Both agree with the list.

For $C_4$ the formula would give half of this, $\frac{36}{256}$. But it is not allowed. The hypothesis $2M = 0$ is false for $M = C_4$. A subgroup $N$ of $(\mathbb{Z} / 4)^2$ with the quotient $C_4$ is itself cyclic with four elements. So $N / 2N$ has the dimension $1$ and not $2$, and two random elements of $N$ generate it with the probability $\frac34$ in place of $\frac38$. This is the factor $2$.

One can also say it in this way. A table that would give $C_8$ or $C_{16}$ with larger entries gives $C_4$ modulo $4$. All these groups are counted here as one.
:::

:::write average proof | On average two
Let $Q$ be the group in the theorem, for a table with $k \ge 1$ rows and columns. Show that the number of homomorphisms from $Q$ to $C_p$ has the average $2 - p^{-k}$.
+++ hint
A homomorphism from $Q$ to $C_p$ is a homomorphism from $R^k$ to $C_p$ that sends every column to $0$. For a fixed one, what is the probability of this?
+++
There are $p^k$ homomorphisms $f$ from $R^k$ to $C_p$, since the images of the $k$ unit vectors can be chosen freely. The homomorphisms from $Q$ to $C_p$ are those $f$ that send all columns to $0$. If $f$ is not trivial, it takes each value equally often. So it sends all $k$ columns to $0$ with the probability $p^{-k}$. The trivial one always does so.

The average of the number of those that do is the sum of these probabilities, that is $1 + (p^k - 1)p^{-k} = 2 - p^{-k}$.
:::

:::write one-factor short | Mostly one factor
Add the limits in the theorem over all cyclic groups whose order is a power of $p$, the trivial group included. What do you get for $p = 2$, where the product is $0.2887\dots$, and what for $p = 3$, where it is $0.5601\dots$?
+++ hint
For $n \ge 1$ the group $C_{p^n}$ has $p^{n-1}(p - 1)$ generators.
+++
An automorphism of $C_{p^n}$ sends a fixed generator to an arbitrary generator. So there are $p^{n-1}(p - 1)$ automorphisms for $n \ge 1$, and one for $n = 0$. The sum of all $\frac{1}{|\operatorname{Aut} M|}$ is
$$1 + \frac{1}{p - 1}\Big(1 + \frac1p + \frac1{p^2} + \cdots\Big) = 1 + \frac{p}{(p - 1)^2} .$$
For $p = 2$ this is $3$, and the probability is about $0.866$. For $p = 3$ it is $\frac74$, and the probability is about $0.980$.
:::
