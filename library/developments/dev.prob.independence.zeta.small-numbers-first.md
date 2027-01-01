---
id: dev.prob.independence.zeta.small-numbers-first
title: Can all primes ignore each other?
status: draft
commission: the reading "can-primes-ignore-each-other" of the inquiry "independence" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.independence.zeta.small-numbers-first/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.no-equal-weights.mine-or-yours, dev.prob.independence.room.the-lamp, dev.nt.division.exponents.one-factorisation, dev.ana.series.blocks.over-the-edge]
---

Draw one of the numbers from $1$ to $30$, all with the same chance. Is it divisible by $2$? By $3$? By $5$? These are three independent questions. Whoever hears that the number is even learns nothing about the other two.

Now draw from $1$ to $4$. An even number comes with the chance $\frac12$, and a multiple of $3$ with the chance $\frac14$. But if the number is even, it is not a multiple of $3$. Here the two primes do know of each other.

We want the perfect draw, from *all* positive whole numbers. Every number can come, and some may be preferred. But whether one prime divides the number should never say anything about the other primes, for all of the infinitely many primes together. This means that any finitely many of them are independent.

:::write guess line | Your guess
Is there such a draw? If so, how likely may an even number be?
:::

## From $1$ to $N$

:::pause
From $1$ to $8$, all with the same chance: are "divisible by $2$" and "divisible by $3$" independent? And from $1$ to $9$?
+++
From $1$ to $8$ there are four even numbers and two multiples of $3$, and only $6$ is both. $\frac48 \cdot \frac28 = \frac18$, so they are independent, although $6$ does not divide $8$.

From $1$ to $9$ there are four even numbers, three multiples of $3$, and again only $6$ is both. $\frac49 \cdot \frac39 = \frac4{27}$, and this is not $\frac19$. They are not independent.
:::

If $N$ is a multiple of $pq$, all is well, since exactly $\frac N{pq}$ of the numbers are multiples of both. And for the $30$ all three questions together are independent: for any of the primes $2$, $3$, $5$ their product $d$ divides $30$, so exactly $\frac{30}d$ of the numbers are multiples of all of them. For all three this is only the number $30$ itself. But from $N = 3$ on, no list is long enough for all its primes.

:::atom prob.independence.false-primes | Not every list treats the primes as strangers
*It is false* that for a uniform draw from $1, \dots, N$ and two different primes $p$ and $q$ the events "$p$ divides the number" and "$q$ divides the number" are always independent.
:::

Even more is true. For $N \ge 3$ there is always [a prime $q > 2$ in the upper half of the list][^bertrand]. Its only multiple in the list is $q$ itself. So "divisible by $q$" and "even" exclude each other, and [that is the opposite of independence](/read/dev.prob.independence.product.sum-seven). The largest primes have no room, however long the list is.

[^bertrand]: For $N \ge 4$ this is a theorem of Bertrand and Chebyshev: for each whole number $m \ge 2$ there is a prime $q$ with $m < q < 2m$. Take for $m$ the whole part of $\frac N2$. For $N = 3$ take $q = 3$.

So let the draw have no end. We know that then [the numbers cannot all have the same chance](/read/dev.prob.chance.no-equal-weights.mine-or-yours). Some must be preferred.

## Greedy primes

In the lists, $p$ divides the number with the chance $\frac1p$, at least if $N$ is a multiple of $p$. Let us wish for the same: an even number with the chance $\frac12$, a multiple of $3$ with the chance $\frac13$, and so on, all independent.

:::pause
How likely would the number $1$ be in this draw? No prime divides it.
+++
Not more likely than that none of the primes up to $x$ divides the number. By independence this is the product of all $1 - \frac1p$ with $p \le x$:
$$\tfrac12 \cdot \tfrac23 \cdot \tfrac45 \cdot \tfrac67 \cdots$$
What happens to this product if $x$ grows?
:::

It tends to zero. To see this, turn it over and open the brackets. Each factor $\frac1{1 - \frac1p}$ is the geometric series $1 + \frac1p + \frac1{p^2} + \cdots$. If one multiplies these series for all primes up to $m$, one gets $\frac1n$ for each number $n$ that has only such prime factors, among them $1, 2, \dots, m$. So
$$\prod_{p \le m} \frac1{1 - \frac1p} \;\ge\; 1 + \frac12 + \frac13 + \dots + \frac1m ,$$
and [the right side passes every bound](/read/dev.ana.series.blocks.over-the-edge). So the number $1$ would have the chance zero. Any other number $n$ gets the chance zero, too. No prime above $n$ divides it, and if one leaves out the finitely many primes up to $n$, the product changes only by a fixed factor and still tends to zero. *All numbers together would have the chance $0$, and not $1$.*

The primes have asked for too much. How much may they have?

:::atom prob.independence.prime-chances | Which chances can the primes have?
Let $P$ be a probability on the positive whole numbers, and for each prime $p$ let $c_p$ be the chance that $p$ divides the number.

(a) If these events, for all primes $p$, are independent, then $\sum_p c_p$ is finite.

(b) If they are independent, then it is impossible that $c_p = \frac1p$ for all primes $p$.

(c) Conversely let numbers $c_p$ with $0 \le c_p < 1$ be given, with $\sum_p c_p$ finite. Then there is a probability on the positive whole numbers for which the exponents $v_p$ of all primes are independent, with $P(v_p = k) = (1 - c_p)\,c_p^{\,k}$ for $k \ge 0$, where $0^0 = 1$. In particular $p$ divides the number with the chance $c_p$.
:::

Part (b) we have seen. For part (a), remember that every number has only finitely many prime factors. So for some $x$ the chance that no prime above $x$ divides the number is larger than $\frac12$. Hence $(1 - c_{p_1}) \cdots (1 - c_{p_r}) > \frac12$ for any different primes $p_1, \dots, p_r$ above $x$. Since $1 - c \le e^{-c}$, this gives $c_{p_1} + \dots + c_{p_r} < \ln 2$, however many of them one takes.

So perfect draws exist, and there are very many of them: any chances $c_p$ strictly between $0$ and $1$ will do, if only their sum is finite. Part (c) builds the number: [each prime tosses a coin of its own][^build] to say how often it wants to be in it.

[^build]: The prime $p$ tosses a coin that shows heads with the chance $c_p$, until the first tails. The number of heads is its exponent. That $\sum_p c_p$ is finite makes sure that with the chance $1$ only finitely many primes want to be in the number at all.

## The draw with one rule

A chance to choose for each prime is too much freedom. Let us make two wishes that do not even speak of primes.

*Dividing teaches nothing.* If you learn that the number is divisible by $d$, and you divide it by $d$, the quotient should look as if nothing had happened. It should be a number drawn by the same rule.

:::pause
Let $P(n) > 0$ be the weight of $n$, and $f(d)$ the chance that $d$ divides the number. What does this wish say about $P(dm)$? And what does it say about $f(6)$?
+++
If $d$ divides the number, the chance of $dm$ becomes $\frac{P(dm)}{f(d)}$, and this should be $P(m)$. So $P(dm) = f(d)\,P(m)$. With $m = 1$ we get $P(d) = f(d)\,P(1)$ for every $d$. Put this into the first equation, and divide by $P(1)$:
$$f(dm) = f(d)\,f(m) .$$
In particular $f(6) = f(2)\,f(3)$.
:::

So the wish says that $f(dm) = f(d)\,f(m)$. *The $2$ and the $3$ ignore each other, and we had not asked for it.* The same holds for all primes together. And every draw in which the primes toss their own coins, with all $c_p > 0$, fulfils this wish. For if a coin has shown heads $k$ times, it goes on as if it began anew.

*Small numbers come first.* No number should be more likely than a smaller one. Since $P(n) = f(n)\,P(1)$, this is a wish for $f$ as well.

This sounds harmless. Suppose that the number is even with the chance $f(2) = \frac14$. Then $f(4) = \frac1{16}$, $f(8) = \frac1{64}$, $f(16) = \frac1{256}$. And what about $3$? It lies between $2$ and $4$, so $f(3)$ must lie between $\frac1{16}$ and $\frac14$. Choose a place there, and then look further.

::live prob-independence/own-primes

The $9$ lies between $8$ and $16$, so $f(3)^2$ lies between $\frac1{256}$ and $\frac1{64}$. *The powers of $2$ are [a fence][^fence], and every power of $3$ has to fit into it.* A gap in the fence is always a factor of $4$. But for $3^b$ this is shared among $b$ equal factors $f(3)$. The larger $b$ is, the less room is left for each.

[^fence]: ![fence]
  The room that the powers of $3$ leave for $f(3)$, if $f(2) = \frac14$. Each bar holds the number $\frac19$.

:::pause
Write $f(2) = 2^{-s}$. Show that nothing is left for $f(3)$ except $3^{-s}$.
+++
For each $b \ge 1$ there is an $a$ with $2^a \le 3^b < 2^{a+1}$. Small numbers come first, so $f(3)^b$ lies between $2^{-s(a+1)}$ and $2^{-sa}$. The number $3^{-sb}$ lies there, too. So the quotient of the two is between $2^{-s}$ and $2^s$, and the quotient of $f(3)$ and $3^{-s}$ is between $2^{-s/b}$ and $2^{s/b}$. This is true for every $b$, and for $b \to \infty$ both ends tend to $1$.
:::

Nothing in this is special for the $3$. So $f(n) = \frac1{n^s}$ for every $n$, and $P(n) = \frac{P(1)}{n^s}$. *Whoever says how likely an even number is has said everything.*

The weights must have the sum $1$, and the sum of all $\frac1{n^s}$ is finite [only for $s > 1$][^groups]. It is called $\zeta(s)$, the *Riemann zeta function*, so $\zeta(s) = 1 + \frac1{2^s} + \frac1{3^s} + \cdots$, and $P(1) = \frac1{\zeta(s)}$. Two wishes have left us one free number.

[^groups]: For $s > 1$ group the terms from $2^k$ to $2^{k+1} - 1$. Each group has at most the sum $2^k \cdot 2^{-ks}$, and these bounds form a geometric series with the ratio $2^{1-s} < 1$. For $s \le 1$ the terms are at least $\frac1n$.

:::atom prob.independence.zeta | A random number whose prime factors know nothing of each other
Let $s > 1$ be a real number, and give each positive whole number $n$ the weight $P(n) = \frac{n^{-s}}{\zeta(s)}$. For a prime $p$ let $v_p(n)$ be the exponent of $p$ in $n$.

(a) For every whole number $d \ge 1$ the number $d$ divides $n$ with the chance $d^{-s}$. If one learns that $d$ divides $n$, then $\frac nd$ has the same law that $n$ had before.

(b) The random variables $v_p$, for all primes $p$, are independent, and $P(v_p = k) = (1 - p^{-s})\,p^{-ks}$ for $k \ge 0$.

(c) (Euler) If $p_1 < p_2 < \cdots$ are all primes, then $\displaystyle\prod_{i=1}^r \bigl(1 - p_i^{-s}\bigr) \to \frac1{\zeta(s)}$ for $r \to \infty$.
:::

The first part says that these weights do fulfil our wish. We have $P(dm) = d^{-s}P(m)$. Add this over all $m$. On the left is the chance that $d$ divides the number, and on the right is $d^{-s}$.

:::pause
Prove (b). Let $p_1, \dots, p_r$ be different primes, and let $c$ be the chance that none of them divides the number. How likely is it that their exponents are $k_1, \dots, k_r$?
+++
Let $D = p_1^{k_1} \cdots p_r^{k_r}$. [Each number has only one factorisation.](/read/dev.nt.division.exponents.one-factorisation) So the numbers with these exponents are the products $Dm$ in which none of the $p_i$ divides $m$. Their chance is $D^{-s} \cdot c$, which is
$$c \cdot p_1^{-k_1s} \cdots p_r^{-k_rs} .$$
So it is a product with one factor for each prime. The sum over all exponents must be $1$. The series $1 + p^{-s} + p^{-2s} + \cdots$ has the sum $\frac1{1 - p^{-s}}$, and therefore $c = \prod_i (1 - p_i^{-s})$. With $r = 1$ we get the law of a single exponent, and with this the formula says that the exponents are independent.
:::

Lay the sand [on a rectangle][^grid], with a column for each power of $2$ and a row for each odd number. Every positive whole number has exactly one place in it. *Each number is a power of $2$ times an odd number in only one way, so each has exactly one cell. And its weight is a number for the column times a number for the row, so all columns are divided alike.*

[^grid]: ![grid]
  The draw for $s = \frac32$. Columns: no factor $2$, one, two, and more. Rows: the odd part is $1$, $3$, $5$, and larger. The lines run straight through.

::drills draws

## What the number $1$ knows

There remains part (c). The weight of the number $1$ is $\frac1{\zeta(s)}$. And $1$ is the only number that no prime divides.

:::pause
Let $c_r = \prod_{i=1}^r(1 - p_i^{-s})$ be the chance that none of the first $r$ primes divides the number. Which numbers except $1$ have this property? What does this say about $c_r$?
+++
Those of which every prime factor is larger than $p_r$. So they are larger than $p_r$ themselves. Hence $c_r$ lies between $P(1)$ and $P(1) + P(n > p_r)$. Since $p_r$ grows beyond all bounds, the last chance tends to zero. So $c_r \to P(1) = \frac1{\zeta(s)}$.
:::

Written without chance, this is *Euler's product* of 1737:
$$1 + \frac1{2^s} + \frac1{3^s} + \frac1{4^s} + \cdots \;=\; \frac1{1 - 2^{-s}} \cdot \frac1{1 - 3^{-s}} \cdot \frac1{1 - 5^{-s}} \cdots$$

On the left there are all numbers, and on the right only primes. Much of what is known about how the primes are spread begins with this line. For us it says: *the chance of drawing $1$ is the chance that all primes stay away, and they decide independently.*

We used that there are infinitely many primes. [The product can even prove it.][^endless]

[^endless]: With finitely many primes the formula is clear at once, since $c_r = P(1)$ for the last $r$. If $s$ comes down to $1$, the right side then tends to the finite product of all $\frac1{1 - \frac1p}$. But the left side grows beyond every bound, for its first $m$ terms alone come as close as we like to $1 + \frac12 + \dots + \frac1m$. This is a contradiction.

If $s$ comes close to $1$, the chance of every single number tends to zero, and the chance that $p$ divides the number tends to $\frac1p$. *There is no draw with equal chances for all numbers. But these draws come as near as we like to what we wished of it*, and for each of them the primes ignore each other.

:::recall guess
There is such a draw, and there are many. An even number may have any chance strictly between $0$ and $1$. What is not possible is $\frac1p$ for all primes $p$ at once. And if every number can come, dividing should teach nothing and small numbers should come first, the chance is $2^{-s}$ with $s > 1$. So it is less than $\frac12$, and it decides everything else. You wrote:
:::

:::write whole-proof proof | Two primes
Let $s > 1$, and let $n$ be drawn with the weights $\frac{n^{-s}}{\zeta(s)}$. Show without looking back that $d$ divides $n$ with the chance $d^{-s}$, for every whole number $d \ge 1$. Conclude that for two different primes $p$ and $q$ the events "$p$ divides $n$" and "$q$ divides $n$" are independent.
+++ hint
The multiples of $d$ are the numbers $dm$ with $m = 1, 2, 3, \dots$
+++
We have $P(dm) = \frac{(dm)^{-s}}{\zeta(s)} = d^{-s}P(m)$. Add over all $m \ge 1$. On the left is the chance of all multiples of $d$, and on the right $d^{-s} \cdot 1$.

A number is divisible by both $p$ and $q$ exactly if it is divisible by $pq$, because $p$ and $q$ are different primes. So this has the chance $(pq)^{-s} = p^{-s} \cdot q^{-s}$, which is the product of the two single chances.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For a uniform draw from $1$ to $N \ge 3$ the primes up to $N$ never all ignore each other.
- For a draw from all positive whole numbers they can. But their chances $c_p$ must have a finite sum, and so they cannot all be $\frac1p$.
- With the weights $\frac{n^{-s}}{\zeta(s)}$, $s > 1$, the number $d$ divides $n$ with the chance $d^{-s}$, and learning this changes nothing for $\frac nd$. No other draw in which every number can come does this and lets small numbers come first.
- The number $1$ is drawn exactly if no prime divides the number. Since the primes are independent, its chance $\frac1{\zeta(s)}$ is the product of all $1 - p^{-s}$. This is Euler's product.
:::

## Problems

::problem x.prob.independence.coprime

:::write squares proof | Squares, and numbers without a square in them
Draw $n$ with the weights $\frac{n^{-s}}{\zeta(s)}$ for some $s > 1$. A number is called *square-free* if no square larger than $1$ divides it.

(a) Calculate the chance that $n$ is a square, by adding the weights of $1, 4, 9, 16, \dots$

(b) Calculate it again by asking the primes. What must all the exponents be?

(c) How likely is it that $n$ is square-free?

(d) Every number is in exactly one way a square times a square-free number. How can one see this from the exponents? Are the square and the square-free part of $n$ independent?
+++ hint
(b) For one prime, add $P(v_p = 0) + P(v_p = 2) + P(v_p = 4) + \cdots$
+++ hint
(c) All exponents are $0$ or $1$.
+++
(a) The weight of $k^2$ is $\frac{k^{-2s}}{\zeta(s)}$. The sum over all $k$ is $\frac{\zeta(2s)}{\zeta(s)}$.

(b) All exponents must be even. With $x = p^{-s}$ this has for one prime the chance $(1 - x)(1 + x^2 + x^4 + \cdots) = \frac{1 - x}{1 - x^2} = \frac1{1 + x}$. The exponents are independent, so for the first $r$ primes one gets the product of the numbers $\frac1{1 + p^{-s}}$. If the exponents of the first $r$ primes are even and the number is still no square, it has a prime factor above $p_r$, so it is larger than $p_r$, and the chance of this tends to zero. So
$$\prod_p \frac1{1 + p^{-s}} = \frac{\zeta(2s)}{\zeta(s)} ,$$
as a limit of finite products.

(c) For one prime $P(v_p \le 1) = 1 - p^{-2s}$, since $p^2$ divides $n$ with the chance $p^{-2s}$. As in (b) the chance is the limit of the products, and by Euler's product for $2s$ it is $\frac1{\zeta(2s)}$.

(d) Write each exponent as $v_p = 2a_p + b_p$ with $b_p \in \{0, 1\}$, in the only possible way. The square is the product of all $p^{2a_p}$, and the square-free part is the product of all $p^{b_p}$.

They are independent. Let $k^2$ be a square and $b$ a square-free number. Then $P(n = k^2b) = \frac{k^{-2s}\,b^{-s}}{\zeta(s)}$. This depends on $k$ times something that depends on $b$, so all columns of the table are divided alike. *Add up the table by columns, and you find $\zeta(s) = \zeta(2s) \cdot \sum_b b^{-s}$, where $b$ runs through the square-free numbers.*
:::
