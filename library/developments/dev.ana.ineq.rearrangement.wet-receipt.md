---
id: dev.ana.ineq.rearrangement.wet-receipt
title: How is a product of sums bounded?
status: draft
commission: the reading "how-product-sums-bounded" of the inquiry "inequalities-ana" in docs/proposals/levels
checks: dev.ana.ineq.rearrangement.wet-receipt/checks/
mathematics: dev.ana.ineq.rearrangement.wet-receipt/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A receipt has been in the rain. One can still read the four prices, $2$, $3$, $5$ and $9$, and the four quantities, $1$, $2$, $4$ and $6$. But the paper is torn down the middle, and nobody knows which quantity belongs to which price. The total is a blue stain.

How much can the bill have been at most, and how much at least? There are $24$ ways to put the two halves together, and one could simply calculate [all of them][^all].

[^all]: For a receipt with ten lines there are $3\,628\,800$ ways.

:::write guess line
Guess: how many of the $24$ bills does one have to calculate, to find the highest and the lowest? Which ones?
:::

## Swapping two partners

Look at two lines only. Let the prices be $a < a'$, and suppose that the dearer thing has been bought in the smaller quantity: the price $a$ stands with $b$, and $a'$ with $b'$, where $b > b'$. Now swap $b$ and $b'$. [By how much does the bill change?][^swap]

$$(ab' + a'b) - (ab + a'b') = (a' - a)(b - b') > 0 .$$

[^swap]: ![swap]
  The left column has the width $a$ and the height $b + b'$, before and after the swap. Only the strip on its right changes its height, from $b'$ to $b$. The gain is the pale rectangle.

It becomes higher. So a pairing with such a pair of lines is not the most expensive one. Whoever looks for the highest bill can swap again and again until no pair stands like that. Then the larger price always has the quantity that is at least as large. For the receipt this means $2\cdot1 + 3\cdot2 + 5\cdot4 + 9\cdot6 = 82$. The lowest bill comes from the opposite order, and it is $2\cdot6 + 3\cdot4 + 5\cdot2 + 9\cdot1 = 43$.

:::atom ana.inequalities-two.rearrangement | The same order and the opposite order
Let $a_1 \le \cdots \le a_n$ and $b_1 \le \cdots \le b_n$ be real numbers with $n \ge 1$. For each order $\sigma$ in which the second list can be written
$$\sum_i a_ib_{n + 1 - i} \;\le\; \sum_i a_ib_{\sigma(i)} \;\le\; \sum_i a_ib_i .$$
On the right there is equality exactly if there are no two places with $a_i < a_j$ and $b_{\sigma(i)} > b_{\sigma(j)}$.
:::

*Swaps come to an end.* If the largest price does not stand with the largest quantity, swap so that it does. By the calculation above, with $\ge$ in place of $>$ if there are equal numbers, the sum does not become smaller. From then on leave this line alone and do the same with the other lines. After at most $n - 1$ swaps both lists stand in the same order, and the sum has nowhere gone down. For the lower bound apply this to the numbers $-b_i$, whose order is the opposite one. And equality? If there are two places as described, one swap makes the sum strictly larger, so it was not yet the largest. If there are none, the partners rise with the $a_i$, except that among places with the same $a_i$ they may stand in any order, and that does not change the sum. $\blacksquare$

Here is the receipt. Choose two of the lines, and their quantities change places.

::live ana-inequalities/own-receipt

:::pause yes
All prices are different and stand in increasing order. You notice that swapping the quantities of two *neighbouring* lines would make the bill lower, whichever neighbours you take. Have you found the highest bill?
+++
Yes. If the swap of two neighbours makes the bill lower, the dearer one of the two has the larger quantity. This holds for each pair of neighbours, so the quantities increase from line to line, as the prices do.

With equal prices more care is needed. For the prices $1, 2, 2, 3$ and the quantities $3, 4, 1, 2$ no swap of neighbours makes the bill of $19$ higher. But the highest is $23$.
:::

::drills partners

## The bill on average

Between $43$ and $82$ lie the $22$ other bills. What is the average of all $24$? In the $24$ pairings each price meets each quantity equally often, six times. So all the bills together are $6\cdot(2 + 3 + 5 + 9)\cdot(1 + 2 + 4 + 6)$, and the average is

$$\frac{19\cdot13}4 = 61.75 .$$

The highest number is at least the average. So for *any* two lists in the same order, the sum of the products is at least the product of the sums divided by $n$.

:::atom ana.ineq.chebyshev-sum | Two lists that rise together
If $n \ge 1$ and both $a_1 \le \cdots \le a_n$ and $b_1 \le \cdots \le b_n$, then
$$\Bigl(\frac1n\sum_i a_i\Bigr)\Bigl(\frac1n\sum_i b_i\Bigr) \le \frac1n\sum_i a_ib_i .$$
:::

One does not even need all the pairings. [Four of them are enough for the receipt][^turn].

[^turn]: Write the quantities around a circle and turn it. The four positions give the bills $82$, $55$, $49$ and $61$. Together they contain each price times each quantity exactly once, so they add up to $19\cdot13 = 247$.

:::pause
In a shop the dearer things are bought in smaller quantities. Somebody multiplies the average price by the average quantity and by the number of kinds of things. Is the result too large or too small for the bill?
+++
It is at least as large as the bill. The two lists stand in opposite order, so the inequality is turned round: replace $b_i$ by $-b_i$. It is right only if all prices or all quantities are equal. Otherwise the dearest and the cheapest thing have different prices and different quantities. If these two exchange their quantities, the bill rises. So it was not equal to the average of all pairings, but below it.
:::

## Only two numbers are left

The next receipt has suffered more. Neither prices nor quantities can be read, and even the number of lines is unknown. But somebody has, for reasons of their own, noted the sum of the squares of the prices, $119$, and the sum of the squares of the quantities, $57$. Can one say anything about the bill?

One product is easy to bound by squares: $xy \le \frac12x^2 + \frac12y^2$, because $(x - y)^2 \ge 0$. Add this up over all lines, and the bill is at most $\frac{119 + 57}2 = 88$. That is already something. But prices could be written in cents, and then the first number would be $10\,000$ times as large. A good bound should not depend on this. So choose the units first, such that both sums of squares are $1$.

:::atom ana.ineq.cauchy-schwarz | Cauchy and Schwarz
For real numbers $a_1, \dots, a_n$ and $b_1, \dots, b_n$
$$\Bigl(\sum_i a_ib_i\Bigr)^2 \le \Bigl(\sum_i a_i^2\Bigr)\Bigl(\sum_i b_i^2\Bigr) .$$
There is equality exactly if the lists are proportional, that is $a_ib_j = a_jb_i$ for all $i$ and $j$.
:::

Write $\|a\| = \sqrt{\sum a_i^2}$ for the *size* of a list. If one of the two sizes is $0$, the list has only zeros, and both sides are $0$. Otherwise let $x_i = \frac{|a_i|}{\|a\|}$ and $y_i = \frac{|b_i|}{\|b\|}$. These lists have the size $1$, so

$$\sum_i x_iy_i \;\le\; \tfrac12\sum_i x_i^2 + \tfrac12\sum_i y_i^2 = 1 .$$

Multiply by the two sizes, and $\bigl|\sum a_ib_i\bigr| \le \sum|a_ib_i| \le \|a\|\,\|b\|$. Now square. For equality one needs $x_i = y_i$ everywhere, and that all products $a_ib_i$ have the same sign, apart from those that are $0$. This makes the lists proportional. Conversely, if they are proportional and $a$ is not only zeros, then $b_i = \lambda a_i$ with one number $\lambda$ for all $i$, and both sides are $\lambda^2\|a\|^4$. $\blacksquare$

The unreadable bill is at most $\sqrt{119\cdot57} = \sqrt{6783}$, which is a little more than $82.3$. It belongs, by the way, to the first receipt. There the highest bill was $82$. [Two numbers have told nearly as much as the two lists.][^near]

[^near]: Nearly, because the quantities $1, 2, 4, 6$ are nearly proportional to the prices $2, 3, 5, 9$. For lists that are far from proportional the bound is far too high.

:::pause
The prices are $2, 3, 5, 9$. The quantities may be any real numbers at all, but the sum of their squares is to be $1$. Which quantities make the bill as high as possible, and how high is it?
+++
The bill is at most $\|a\|\cdot1 = \sqrt{119}$. It is reached if the quantities are proportional to the prices, with a positive factor. The size must be $1$, so they are the prices divided by $\sqrt{119}$. No other quantities reach it.
:::

So every list has a best partner of size $1$, and the sum of the products with this partner is the size of the list itself.

::drills sizes

## Other ways to measure

A sum of squares is one way to measure a list. One may prefer cubes, or the power $\frac32$. For $p \ge 1$ let

$$\|a\|_p = \Bigl(\sum_i|a_i|^p\Bigr)^{1/p} .$$

What bounds the bill if the prices are measured with $p$ and the quantities with another exponent $q$? The proof above used $xy \le \frac12x^2 + \frac12y^2$. For other exponents there is [Young's inequality](/read/dev.ana.ineq.jensen.same-money-every-month): $xy \le \frac{x^p}p + \frac{y^q}q$ for $x, y \ge 0$, if $p, q > 1$ and $\frac1p + \frac1q = 1$. If both lists have the size $1$, the sum over all lines is again at most $\frac1p + \frac1q = 1$.

:::atom ana.ineq.holder | Hölder's inequality
Let $p, q > 1$ with $\frac1p + \frac1q = 1$, and let $a_1, \dots, a_n$ and $b_1, \dots, b_n$ be real numbers at least $0$. Then
$$\sum_i a_ib_i \le \|a\|_p\,\|b\|_q .$$
:::

Must the exponents fit together so exactly? Take two lists of $n$ ones. The sum of the products is $n$, and the sizes are $n^{1/p}$ and $n^{1/q}$. So the bound says $n \le n^{1/p + 1/q}$. If $\frac1p + \frac1q < 1$, this is false for every $n \ge 2$. If $\frac1p + \frac1q > 1$, it is true, but for $n \ge 2$ the bound is [larger than it need be][^waste].

[^waste]: Not only for lists of ones. The last problem shows: if both sides are positive, the bound is reached only if each list has a single entry different from $0$.

With the right $q$ the bound is reached, and again each list has a best partner. For numbers $a_i \ge 0$ that are not all $0$, take

$$b_i = \frac{a_i^{p - 1}}{\|a\|_p^{p - 1}} .$$

From $\frac1p + \frac1q = 1$ one gets $(p - 1)q = p$. So $\sum b_i^q = \frac{\sum a_i^p}{\|a\|_p^p} = 1$, and

$$\sum_i a_ib_i = \frac{\sum_i a_i^p}{\|a\|_p^{p - 1}} = \|a\|_p .$$

For a list with two entries one can see this. The partners of size $1$ [form a curve][^touching]. The sum $a_1b_1 + a_2b_2$ has the same value along a whole straight line, and for larger values this line moves outwards, always in the same direction. As long as it cuts through the curve, there is something better further out. At the last moment it only touches.

[^touching]: ![touching]
  The partners $b$ of size $1$ for three exponents $q$. On each dotted line the sum $a_1b_1 + a_2b_2$ has one value. The last line that still meets the middle curve touches it, and there is the best partner of that size.

::live ana-inequalities/best-partner

:::pause
For a large $p$ the size $\|a\|_p$ hardly differs from the largest entry. What does the best partner do then?
+++
It puts nearly everything on the largest entry. In $a_i^{p - 1}$ the smaller entries are left far behind. (If several entries are equally large, they share.) The exponent $q$ is then close to $1$, and with $q = 1$ one would have a fixed amount to distribute. Then one gives all of it to the dearest thing.
:::

## The size of a sum

Two shopping lists are put together, entry by entry. Is the size of the sum at most the sum of the sizes? For $p = 2$ and two or three entries this says that a side of a triangle is not longer than the other two together. For other exponents one can take the powers apart with some effort. But with the best partner there is nothing left to do.

:::atom ana.ineq.minkowski | Minkowski's inequality
Let $p \ge 1$, and let $a_1, \dots, a_n$ and $b_1, \dots, b_n$ be real numbers at least $0$. Then
$$\|a + b\|_p \le \|a\|_p + \|b\|_p .$$
:::

For $p = 1$ both sides are equal, and if $a + b$ has only zeros nothing is to be shown. For $p > 1$ let $c$ be the best partner of the list $a + b$. Then

$$\begin{aligned}
\|a + b\|_p &= \sum_i(a_i + b_i)c_i \\
&= \sum_i a_ic_i + \sum_i b_ic_i \;\le\; \|a\|_p + \|b\|_p ,
\end{aligned}$$

because $c$ has the size $1$ and Hölder's inequality holds for both sums. $\blacksquare$

One partner has served both lists. It is the best for the sum, and for the two parts it may be less than the best. That is the whole inequality.

::proofs three-ways-to-a-sum

If some entries are negative, one uses $|a_i + b_i| \le |a_i| + |b_i|$ first. So for each $p \ge 1$ the size $\|a - b\|_p$ can serve as a distance between two lists. The lists of size at most $1$ then form [a body without dents](/read/dev.ana.near.unit-ball.no-dents), and for two or more entries it is another one for each $p$. For $p = 2$ the size comes from a product, and one can speak of [angles and shadows](/read/dev.lin.nearest.length.at-most-three) as well.

There is more in the inequality of Cauchy and Schwarz than its two lists show. One can choose the second list oneself. With $1, 1, 1, \dots$ as a partner it bounds a plain sum, and in this way [a function by its slope](/read/dev.ana.inequalities-two.hardy-series.one-day-of-rain).

:::recall guess
This was your guess about the number of bills.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sum of products is largest if both lists stand in the same order, and smallest if they stand in opposite order. One swap proves it.
- The average over all pairings is the product of the sums divided by $n$, so it lies between the two.
- If only the sizes are known: first make both sizes $1$, then bound each product by a sum of two parts.
- For other exponents: if $\frac1p + \frac1q < 1$, the bound is false, and if the sum is larger than $1$, the bound is wasteful. If it is $1$, every list has a partner that reaches the bound, and the size of a list is the largest sum of products with a partner of size $1$.
- Because one partner serves a sum of two lists, the size of a sum is at most the sum of the sizes.
:::

## Problems

:::write tap short | One tap and four buckets
Four people come at the same time to a tap. To fill their buckets takes $2$, $3$, $5$ and $9$ minutes. Each of them goes when the own bucket is full. In which order should they fill the buckets, so that the times they spend there have the smallest sum?
+++ hint
The first one makes four people wait.
+++
If the filling times are $t_1, t_2, t_3, t_4$ in the order of the turns, the first time counts for all four people, the second for three, and so on. The sum is

$$4t_1 + 3t_2 + 2t_3 + 1t_4 .$$

The factors $4, 3, 2, 1$ go down. So the sum is smallest if the times go up: shortest first. It is then $8 + 9 + 10 + 9 = 36$ minutes. As all times are different and all factors too, no other order does as well.
:::

:::write three-fractions proof | Three fractions
Show for all $a, b, c > 0$ that $\frac a{b + c} + \frac b{c + a} + \frac c{a + b} \ge \frac32$. When is there equality?
+++ hint
Let $a \le b \le c$. In which order do the three numbers $\frac1{b + c}$, $\frac1{c + a}$, $\frac1{a + b}$ stand?
+++
The sum does not change if $a$, $b$ and $c$ are exchanged. So let $a \le b \le c$. Then $b + c \ge c + a \ge a + b$, and so $\frac1{b + c} \le \frac1{c + a} \le \frac1{a + b}$. The sum $N$ on the left multiplies two lists in the same order. Every other pairing gives at most $N$. Take the two that arise by turning:

$$N \ge \frac b{b + c} + \frac c{c + a} + \frac a{a + b}, \qquad N \ge \frac c{b + c} + \frac a{c + a} + \frac b{a + b} .$$

Add the two. On the right the fractions with the same denominator make $1$ each. So $2N \ge 3$.

For $a = b = c$ there is equality. In all other cases $a < c$, and so $a < b$ or $b < c$. If $a < b$, consider the second pairing: there $a$ stands with $\frac1{c + a}$ and $c$ with the smaller number $\frac1{b + c}$, so its sum is strictly less than $N$. If $b < c$, consider the first: there $a$ stands with $\frac1{a + b}$ and $c$ with the smaller number $\frac1{c + a}$. So $2N > 3$.
:::

:::write currents proof | How a current divides itself
A current $I > 0$ divides itself among wires with the resistances $r_1, \dots, r_n > 0$, so that $i_1 + \cdots + i_n = I$. The wires give off the heat $\sum r_ki_k^2$ in each second. For which currents is it least, and how large is it then?
+++ hint
$i_k = \sqrt{r_k}\,i_k\cdot\frac1{\sqrt{r_k}}$.
+++
By the inequality of Cauchy and Schwarz

$$I^2 = \Bigl(\sum_k\sqrt{r_k}\,i_k\cdot\frac1{\sqrt{r_k}}\Bigr)^2 \le \Bigl(\sum_k r_ki_k^2\Bigr)\Bigl(\sum_k\frac1{r_k}\Bigr) .$$

So the heat is at least $\frac{I^2}{\sum1/r_k}$. There is equality exactly if the numbers $\sqrt{r_k}\,i_k$ are proportional to the $\frac1{\sqrt{r_k}}$, so if all products $r_ki_k$ have the same value $U$. Then $i_k = \frac U{r_k}$, and since the currents have the sum $I$, this is $U = \frac I{\sum1/r_k}$.

This is what a real current does. The product $r_ki_k$ is the voltage at the wire, and it is the same for all wires that join the same two points.
:::

:::write too-much proof | If the exponents do not fit
Let $p, q > 1$ with $\frac1p + \frac1q > 1$. Show that $\sum a_ib_i \le \|a\|_p\,\|b\|_q$ still holds for all lists of numbers at least $0$. Show also that there is no equality if both sides are positive and one of the two lists has at least two entries different from $0$.
+++ hint
Let $q'$ be the exponent that fits to $p$. Compare $\|b\|_{q'}$ with $\|b\|_q$, first for $\|b\|_q = 1$.
+++
Let $\frac1{q'} = 1 - \frac1p$. Then $\frac1{q'} < \frac1q$, so $q' > q$. If $b$ has only zeros, both sides are $0$. Otherwise divide $b$ by its size, so that $\|b\|_q = 1$. Then all $b_i$ lie between $0$ and $1$, and so $b_i^{q'} \le b_i^q$. Adding up gives $\|b\|_{q'} \le 1 = \|b\|_q$. With Hölder's inequality for $p$ and $q'$

$$\sum_i a_ib_i \le \|a\|_p\,\|b\|_{q'} \le \|a\|_p\,\|b\|_q .$$

Suppose that both sides are positive and equal, and let also $\|a\|_p = 1$. The second step is an equation, so $b_i^{q'} = b_i^q$ for all $i$, and each $b_i$ is $0$ or $1$. As $\sum b_i^q = 1$, exactly one of them is $1$, say $b_1$. Then $\sum a_ib_i = a_1$, and this must be $1$. But $\sum a_i^p = 1$, so all other $a_i$ are $0$. Both lists have a single entry different from $0$.
:::
