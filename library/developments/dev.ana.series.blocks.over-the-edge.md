---
id: dev.ana.series.blocks.over-the-edge
title: How can one see whether an infinite sum has a value?
status: draft
commission: the reading "which-tests-decide" of the inquiry "series" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.series.blocks.over-the-edge/checks/
mathematics: dev.ana.series.blocks.over-the-edge/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Lay a book on a table and push it over the edge until it is just about to fall. Half of it hangs in the air. Now put a second book under the first, and push both. Then a third under these two, and so on, always one book on another. Can the top book lie *wholly* beyond the edge, so that no part of it is above the table?

Try it with four books of the same kind. [It works.][^pile]

[^pile]: ![pile]
  Four books. The line shows the edge of the table. Nothing is glued.

:::write guess line
How far out can the top book be, if you may use as many books as you like? One length beyond the edge? Two? Is there a bound? Guess in one line.
:::

## What one more book gives

Let all books have the length $1$ and the same weight. We need only one thing from physics: in such a pile the books above any book do not tip over as long as their common centre of gravity is not beyond its edge. The same holds for the whole pile and the table.

Suppose that a pile of $n - 1$ books is pushed out as far as it can go. Its centre lies exactly above the edge. Now lift it and slide the $n$th book under it, so that the centre lies exactly above the edge of this book. How far can all $n$ books be pushed now?

The centre of the new book is $\tfrac12$ behind its own edge. The centre of the $n - 1$ others is at the edge. So the common centre is behind the edge by the $n$th part of $\tfrac12$. That is how far we can push.

$$\text{The } n\text{th book gives } \frac1{2n} .$$

With one book we get $\tfrac12$, with two $\tfrac34$, with three $\tfrac{11}{12}$, and with four $\tfrac{25}{24}$. This is more than $1$. With $n$ books in such a [pile][^side] it is

$$\frac12\left(1 + \frac12 + \frac13 + \cdots + \frac1n\right) .$$

[^side]: Always one book on another. If two books may lie side by side on one, they can hold each other in balance, and fewer are enough: three books for one length instead of four.

:::note
*The same sum somewhere else.* The bracket is also [the average number of cycles](/read/dev.grp.permutations.average-number-of-cycles.hundred-boxes) of a permutation of $n$ things.
:::

::live ana-series/pile

So the question is about a sum without end. Every new book gives less than the last one, and what it gives goes to $0$. Is there a bound then?

There can be one. The sum $\frac12 + \frac14 + \frac18 + \cdots$ never passes $1$, because every new term is only half of what is still missing. After $n$ terms $\frac1{2^n}$ is missing. So we cannot answer by looking at single terms. We must look at the sums.

What do we mean by a sum without end? Nobody can add infinitely many numbers. But one can add the first $n$ of them, for every $n$. This gives the *partial sums* $S_n = a_1 + a_2 + \cdots + a_n$. If they converge to a number, this number is called the *value* of the sum without end (one also says: of the *series*), and we write

$$a_1 + a_2 + a_3 + \cdots = \lim_{n \to \infty} S_n .$$

:::aloud
$\lim_{n \to \infty} S_n$ | the limit of S n, for n to infinity
:::

If no term is negative, the partial sums never fall. Then there are only two cases. Either they stay below some bound, and then [they have a limit][^rise]. Or they pass every bound. *Below a bound or past every bound:* that is the whole question.

[^rise]: [A rising sequence under a ceiling settles.](/read/dev.ana.line.supremum.the-missing-border) This is one way to say that the line has no gaps.

## Blocks

:::pause
Look at the four terms $\frac15 + \frac16 + \frac17 + \frac18$. Do not calculate the sum. Which number does it reach at least, if you look only at its smallest term? What are the next terms that you would put together?
+++
Each of the four terms is at least $\frac18$. So together they are at least $\frac48 = \frac12$. The next eight terms, $\frac19$ to $\frac1{16}$, are each at least $\frac1{16}$. Together they are at least $\frac8{16} = \frac12$ again.
:::

So [we cut the sum into blocks][^blocks]:

$$1 \;\Big|\; \tfrac12 \;\Big|\; \tfrac13 + \tfrac14 \;\Big|\; \tfrac15 + \tfrac16 + \tfrac17 + \tfrac18 \;\Big|\; \cdots$$

From $\frac12$ on, each block ends with some $\frac1{2^k}$ and is worth at least a half, although the blocks get longer and longer. And there are infinitely many blocks.

[^blocks]: ![blocks]
  The terms $1, \frac12, \frac13, \dots, \frac1{16}$ as columns. The four green rectangles, one in each block after the first, have the area $\frac12$ each, if a column of height $1$ has the area $1$.

:::atom ana.series.harmonic | No bound
The sum $1 + \frac12 + \frac13 + \frac14 + \cdots$ passes every bound. After $2^k$ terms it is at least $1 + \frac k2$.
:::

So the top book can be as far out as you like. A length of ten books? A hundred? It only costs books. And how many! In our pile it takes $4$ of them to pass one length, $31$ to pass two, and $227$ to pass three. For ten lengths it takes more than $260$ million. If each of them is $3$ centimetres thick, this pile is more than $7000$ kilometres high.

This is no accident. Blocks also show how *slowly* the sum grows. Cut a little earlier, so that each block *begins* with some $\frac1{2^k}$: first $1$, then $\frac12 + \frac13$, then $\frac14 + \frac15 + \frac16 + \frac17$, and so on. From $\frac1{2^k}$ to $\frac1{2^{k + 1} - 1}$ there are $2^k$ terms, and none of them is larger than $\frac1{2^k}$. So the block is worth at most $1$. [To gain a few units][^slow], one has to double the number of terms again and again.

[^slow]: Nicole Oresme found the blocks in the fourteenth century. If you add on a computer that keeps sixteen digits, the sum stops for ever at some point, because the new terms are too small to change it. The computer would tell you that there is a value.

::drills blocks

## Only the numbers 1, 2, 4, 8

To compare a block with its first or its last term we used only that the terms do not rise. So the same can be done with every sum $a_1 + a_2 + a_3 + \cdots$ in which $a_1 \ge a_2 \ge a_3 \ge \cdots \ge 0$. Cut it into the blocks

$$a_1, \qquad a_2 + a_3, \qquad a_4 + a_5 + a_6 + a_7, \qquad \dots$$

:::pause
The block that begins with $a_4$ has four terms. Which bound from above does $a_4$ give for it? And which bound from below does $a_8$ give for the block that ends with it, $a_5 + a_6 + a_7 + a_8$?
+++
From above: $a_4 + a_5 + a_6 + a_7 \le 4a_4$. From below: $a_5 + a_6 + a_7 + a_8 \ge 4a_8$, and this is half of $8a_8$.
:::

So the numbers $a_1, 2a_2, 4a_4, 8a_8, \dots$ bound the sum on both sides. If *their* sum stays below a bound $B$, so does the sum of the $a_n$. And if the sum of the $a_n$ stays below $B$, then theirs stays below $2B$, because each of them is at most twice the block that ends with it (and $a_1$ is at most $2a_1$).

:::atom ana.series.condensation | The test with doubled blocks
Let $a_1 \ge a_2 \ge a_3 \ge \cdots \ge 0$. The sum $a_1 + a_2 + a_3 + \cdots$ has a value if and only if $a_1 + 2a_2 + 4a_4 + 8a_8 + \cdots$ has one.
:::

A whole crowd of terms is replaced by one. Let us see what this does to $\frac1{n^2}$. The term number $2^k$ is $\frac1{4^k}$, and it is counted $2^k$ times. That gives $\frac1{2^k}$. So we have to look at $1 + \frac12 + \frac14 + \cdots$, and this has the value $2$, because $\frac12 + \frac14 + \cdots$ has the value $1$. Hence $1 + \frac14 + \frac19 + \frac1{16} + \cdots$ [has a value][^basel], and it is at most $2$.

[^basel]: Which one? The question was open for more than eighty years. It is named after Basel, where Jakob Bernoulli made it known. Euler found $\frac{\pi^2}6$. [Several proofs are known.](/atom/ana.series.basel)

In the same way take $\frac1{n^s}$ with any number $s > 0$. The block that begins with the term number $2^k$ gives

$$2^k \cdot \frac1{2^{ks}} = \left(2^{1 - s}\right)^k .$$

These are the powers of *one* number $q = 2^{1 - s}$. For the powers of a number $q$ between $0$ and $1$ everything is known: $1 + q + \cdots + q^n = \frac{1 - q^{n + 1}}{1 - q}$, and $q^{n + 1}$ goes to $0$, so the value is $\frac1{1 - q}$. If $q \ge 1$, the sum passes every bound. And $2^{1 - s} < 1$ means $s > 1$. The border lies at $s = 1$, and there the sum of the books has no value.

:::atom ana.series.eg-powers | Where the border lies
The sum of all $\frac1{n^s}$ has a value for $s > 1$, and passes every bound for $0 < s \le 1$.
:::

There is a second proof that the sum of all $\frac1n$ has no value. It needs no blocks and no calculation.

:::pause
Suppose that $1 + \frac12 + \frac13 + \frac14 + \cdots$ had the value $S$. What would $\frac12 + \frac14 + \frac16 + \cdots$ have as value? What is left for the others, $1 + \frac13 + \frac15 + \cdots$? Compare the two sums term by term.
+++
The terms $\frac12, \frac14, \frac16, \dots$ are the halves of all the terms, so their sum is $\frac S2$. Among the first $2n$ terms there are $n$ of each kind, so the others have what is left, and this goes to $S - \frac S2 = \frac S2$ as well. But $1$ is larger than $\frac12$, $\frac13$ is larger than $\frac14$, $\frac15$ is larger than $\frac16$, and so on. So the second sum is larger than the first, by $\frac12$ at least. Two equal numbers would be different.
:::

::proofs two-ways-out

The second proof is shorter, but it says less. It does not tell how fast the sum grows, and it does not help with $\frac1{n^2}$. The blocks decide both questions at once.

::drills doubling

::live ana-series/blocks

## Under a sum that is known

Often it is enough to compare. If $0 \le a_n \le b_n$ for all $n$, and the sum of the $b_n$ stays below a bound, so does the sum of the $a_n$. A few terms at the beginning do not matter. They can change the value, but not whether there is one.

:::aloud
$a_n \le b_n$ | a n is at most b n
$|a_n| \le b_n$ | the size of a n is at most b n
:::

And if the $a_n$ may have either sign? Then the partial sums can go up and down. But suppose that the *sizes* are bounded: $|a_n| \le b_n$. Split the sum into two, the sum of the positive terms, and the sum of the sizes of the negative ones (with $0$ for the terms that are missing). Each of the two lies under the sum of the $b_n$, so each has a value. The difference of the two values is the value of our sum.

:::atom ana.series.comparison-test | Comparison
Let $|a_n| \le b_n$ for all $n$ from some place on, and let $b_1 + b_2 + b_3 + \cdots$ have a value. Then $a_1 + a_2 + a_3 + \cdots$ has a value too, and so has $|a_1| + |a_2| + |a_3| + \cdots$
:::

(This also holds [for complex numbers and for vectors][^steps].)

[^steps]: In the plane and in space, too, [short steps arrive](/read/dev.ana.near.nested.nowhere-to-meet): if the lengths of all steps have a finite sum, the way ends at some point. This holds in every space that is *complete*.

The best known sums to compare with are those of the powers $1, q, q^2, \dots$ Suppose that from some place on the size of every term is at most $q$ times the size of the one before, with a fixed $q < 1$. Then after $k$ more steps the size is at most $q^k$ times what it was, and the sizes lie under a multiple of $1 + q + q^2 + \cdots$ So it has a value.

:::pause
In the sum of the books every term is smaller than the one before: $\frac1{n + 1} = \frac n{n + 1} \cdot \frac1n$, and $\frac n{n + 1} < 1$. Why does this *not* show that the sum has a value?
+++
Because we need one *fixed* $q < 1$, and there is none. The factors $\frac12, \frac23, \frac34, \dots$ come as close to $1$ as one likes. Whatever $q < 1$ you name, from some place on the factor is larger. So this comparison says nothing here. It says nothing about the sum of all $\frac1{n^2}$ either, and that one has a value. The blocks decided both.
:::

:::atom ana.series.ratio-root | A fixed factor
Let $0 \le q < 1$. If $|a_{n + 1}| \le q\,|a_n|$ for all $n$ from some place on, then $a_1 + a_2 + a_3 + \cdots$ has a value. The same holds if $\sqrt[n]{|a_n|} \le q$ for all $n$ from some place on, because then $|a_n| \le q^n$.
:::

A last kind of sum tells its value at once. In

$$\begin{aligned}&\frac1{1 \cdot 2} + \frac1{2 \cdot 3} + \frac1{3 \cdot 4} + \cdots \\ &\quad = \left(1 - \frac12\right) + \left(\frac12 - \frac13\right) + \left(\frac13 - \frac14\right) + \cdots\end{aligned}$$

nearly everything cancels. After $n$ terms only the beginning and the end are left, $1 - \frac1{n + 1}$. So the value is $1$.

:::atom ana.series.telescoping | Sums that collapse
If $b_1, b_2, b_3, \dots$ converges to $b$, then $(b_1 - b_2) + (b_2 - b_3) + (b_3 - b_4) + \cdots = b_1 - b$.
:::

::drills compare

## Is there a last one?

The sum of all $\frac1n$ passes every bound, but so slowly that nobody would notice. Is it perhaps the slowest of all? Or is there always one whose terms are smaller, by a factor that goes to $0$, and which still passes every bound?

:::write slower proof | Slower still
Let $a_1, a_2, a_3, \dots$ be positive numbers whose partial sums $S_n = a_1 + \cdots + a_n$ pass every bound. Divide every term by the sum that has been reached: take the numbers $\dfrac{a_n}{S_n}$.

1. Begin with $1 + 1 + 1 + \cdots$ Which sum do you get? And what do you get if you do it once more with the new sum?
2. Show that for $m < k$
$$\frac{a_{m + 1}}{S_{m + 1}} + \cdots + \frac{a_k}{S_k} \ge 1 - \frac{S_m}{S_k} .$$
3. Conclude that the sum of all $\frac{a_n}{S_n}$ passes every bound too.
4. Now divide by $S_n^2$. Show that the sum of all $\frac{a_n}{S_n^2}$ has a value.
+++ hint
In the second part no denominator is larger than $S_k$. In the fourth part compare $\frac{a_n}{S_n^2}$ with $\frac1{S_{n - 1}} - \frac1{S_n}$.
+++
1. Here $S_n = n$, and we get $1 + \frac12 + \frac13 + \cdots$, the sum of the books. If we write $H_n = 1 + \frac12 + \cdots + \frac1n$, the next step gives the sum of all $\frac1{n H_n}$.
2. All denominators are at most $S_k$. So the left side is at least $\frac{a_{m + 1} + \cdots + a_k}{S_k} = \frac{S_k - S_m}{S_k}$.
3. Let $m$ be fixed. The $S_k$ pass every bound, so there is a $k$ with $S_k \ge 2S_m$. For it the block from $m + 1$ to $k$ is worth at least $\frac12$. After it begins the next block that is worth at least $\frac12$, and so on. These are the blocks of the books again.
4. For $n \ge 2$ we have $S_{n - 1} < S_n$, so $\frac{a_n}{S_n^2} \le \frac{S_n - S_{n - 1}}{S_{n - 1}S_n} = \frac1{S_{n - 1}} - \frac1{S_n}$. These sums collapse, and they stay below $\frac1{S_1}$. Comparison does the rest.
:::

:::atom ana.series.no-slowest | None is the slowest
Let $a_n > 0$, and let the sums $S_n = a_1 + \cdots + a_n$ pass every bound. Then the sum of all $\frac{a_n}{S_n}$ passes every bound, although $\frac{a_n}{S_n}$ becomes as small as you like compared with $a_n$. The sum of all $\frac{a_n}{S_n^2}$ has a value.
:::

So no sum is the slowest of those that pass every bound. Whoever compares with one of them, whichever it is, does not find them all.

:::recall guess
There is no bound. The top book can be as far beyond the edge as you like, because $\frac12\left(1 + \frac12 + \frac13 + \cdots\right)$ passes every bound. But in such a pile the number of books grows enormously.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The value of a sum without end is the limit of its partial sums.
- If no term is negative, there are two cases: below a bound, or past every bound.
- That the terms go to $0$ is not enough. Blocks of terms can still be worth a half each.
- If the terms do not rise, the terms number $1, 2, 4, 8, \dots$ decide, each counted as often as its block is long.
- If the sizes lie under a sum that has a value, then there is a value, whatever the signs are.
- There is no slowest sum that passes every bound.
:::

## Problems

:::write ant proof | The ant on the rope
An ant sits at one end of a rubber rope that is $1$ kilometre long. In the first minute it crawls $1$ centimetre. Then the rope is stretched evenly, by $1$ kilometre, to $2$ kilometres, and the ant is carried along. In the second minute it crawls $1$ centimetre again, then the rope is stretched to $3$ kilometres, and so on for ever.

1. Does the ant ever reach the other end?
2. If it does: about how many minutes does it need? Give a bound from below and one from above.
+++ hint
Do not count centimetres. Which *part* of the rope does the ant crawl in minute $n$? What does the stretching do to the part that lies behind it?
+++
1. Yes. In minute $n$ the rope is $n$ kilometres long, that is $100\,000\,n$ centimetres. The ant crawls the part $\frac1{100\,000\,n}$ of it. Stretching evenly does not change which part lies behind the ant. So after $n$ minutes this part is $\frac1{100\,000}\left(1 + \frac12 + \cdots + \frac1n\right)$. The sum passes every bound, so at some time it passes $100\,000$, and the ant has arrived.
2. It needs more than $2^{99\,999}$ minutes, but not more than $2^{200\,000}$. For we need $1 + \frac12 + \cdots + \frac1n \ge 100\,000$. After $2^k$ terms the sum is at least $1 + \frac k2$, so $k = 199\,998$ is enough. On the other side, the first $2^k - 1$ terms form $k$ blocks that are worth at most $1$ each. So with fewer than $2^{99\,999}$ terms the sum is at most $99\,999$, and with one more term it is still below $100\,000$.
:::

:::write nine proof | Without the nine
From $1 + \frac12 + \frac13 + \cdots$ strike out every term whose denominator has a $9$ somewhere among its digits: $\frac19, \frac1{19}, \frac1{29}, \dots, \frac1{90}, \frac1{91}, \dots$ What is left?

1. How many numbers with $d$ digits have no $9$?
2. Show that what is left has a value, and that it is at most $80$.
3. So the terms that were struck out pass every bound. How can this be, if only one digit in ten is a $9$?
+++ hint
Take one block for every number of digits.
+++
1. The first digit is one of $1, \dots, 8$, each other digit one of $0, \dots, 8$. This gives $8 \cdot 9^{d - 1}$.
2. Each of these numbers is at least $10^{d - 1}$. So their block is worth at most $8\left(\frac9{10}\right)^{d - 1}$. The sum of these bounds is $8 \cdot \frac1{1 - \frac9{10}} = 80$.
3. If what is struck out had a value as well, the whole sum would have one. Among the long numbers nearly all have a $9$ somewhere: with $d$ digits, only the part $\frac89\left(\frac9{10}\right)^{d - 1}$ has none, and this goes to $0$. With a hundred digits it is less than one in thirty thousand.

([The problem on its own](/atom/x.ana.series.missing-digit).)
:::
