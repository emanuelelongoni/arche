title: Paid in primes
question: Who decides how many primes there are?
design: primes-first
needs: primes and factoring; natural logarithms; sums like 1 + 1/2 + ... + 1/n; a little chance and averages; from the fifth chapter on an integral or two
colour: #3b4a9c
form: chapters

# Four bricks
@ How far do four primes go?

You may choose four primes, and then build numbers from them, by multiplying. Each may be used as often as you like. With $2$ and $3$ you get $2, 3, 4, 6, 8, 9, 12$ and so on, and $1$ is free, for it needs no brick at all. How many of the numbers up to $100$ can you reach?

:::piece bricks
:::

:::try four
Which four primes reach the most numbers up to $100$? Find a reason that does not depend on trying all choices.
+++ A hint
Suppose somebody else has chosen four other primes. Make from each number that they build one that you can build.
+++ Ours
The four smallest, $2, 3, 5, 7$. They reach $46$ numbers.

Let somebody choose $p < q < r < s$. Then $2 \le p$, $3 \le q$, $5 \le r$ and $7 \le s$. In each number that they build replace $p$ by $2$, $q$ by $3$, $r$ by $5$ and $s$ by $7$. The number does not become larger, so it still lies below $100$. And different numbers stay different, because a number can be split into primes in one way only. So you reach at least as many as they do. The reason holds for every bound, not only for $100$.
:::

Four bricks reach nearly half of the numbers up to $100$. That sounds like a good beginning. But up to $1000$ they reach $141$ numbers, and up to a million only $1273$. What is going on?

:::try lattice
With $2$ and $3$ alone, how many numbers up to $1\,000\,000$ can one reach at most? And with $k$ primes, up to $N$? Do not count exactly. A simple bound is enough.
+++ A hint
How often can you use the $2$ before you pass a million?
+++ Ours
$2^{20}$ is more than a million, so the $2$ is used between $0$ and $19$ times. And $3^{13}$ is more than a million, so the $3$ is used between $0$ and $12$ times. That makes at most $20 \cdot 13 = 260$ numbers. (In fact there are $142$, for many of these products are too large.)

In general a prime is at least $2$, so it can be used at most $\log_2 N$ times. For each of the $k$ primes there are at most $1 + \log_2 N$ choices. So one reaches at most $(1 + \log_2 N)^k$ numbers.
:::

For fixed $k$ this is a power of a logarithm, and every such power falls far behind $N$ in the end. So however many bricks you have, if you have finitely many, then nearly all numbers are out of reach. There are infinitely many primes.

Euclid proved that by *finding* a prime. Multiply the primes that you have, and add $1$. The result has a prime factor, and it is a new one. We have not found any prime. We have only looked at the numbers, and seen that they need more.

This is a strange way to learn something about primes, and it can do more than Euclid's. It can say *how many* are needed.

:::try squares
Each number is a square times a product of different primes. For instance $360 = 6^2 \cdot 2 \cdot 5$. Use this to show: if there are $k$ primes up to $N$, then $N \le 2^k \sqrt N$. How many primes does that promise up to a million?
+++ A hint
How many squares are there up to $N$? And how many products of different primes can one make from $k$ primes?
+++ Ours
Take out of a number $n \le N$ the largest square that divides it. What is left contains no prime twice, so it is a product of different primes up to $N$. For the square there are at most $\sqrt N$ possibilities. For the product there are $2^k$, because each of the $k$ primes is either in it or not. All $N$ numbers can be described in this way, so $N \le 2^k \sqrt N$.

So $2^k \ge \sqrt N$, or $k \ge \frac12 \log_2 N$. For a million this is $9.96\dots$, and there must be at least ten primes.
:::

Ten primes up to a million, and nobody has looked for one. It is a proof, and a poor one: in truth there are $78\,498$. Ten bricks, even the ten smallest, reach only $14\,697$ of the million numbers. The estimate has treated all numbers as if they could be reached cheaply.

But the thought is worth keeping. The numbers are there first. One knows how many there are. Each of them has to be built.

:::answer 0
Between $1$ and $1000$ there are $168$ primes, up to a million there are $78\,498$. They stand in no visible order, and no simple formula gives the next one. **Who decides how many primes there are?** A first answer, however rough.
:::

:::read R:dev.nt.division.exponents.one-factorisation | Why can a number not be factored in two ways?
Different bricks gave different numbers. This is a theorem and not a matter of course, and there are worlds in which it is false.
:::

# The bill
@ What does each prime pay?

Multiply all numbers from $1$ to $100$. The result, written $100!$, has $158$ digits, and it ends in a row of zeros.

:::try zeros
How many zeros are there at the end of $100!$?
+++ A hint
A zero at the end is a factor $10 = 2 \cdot 5$. Which of the two is scarce?
+++ Another hint
$25$, $50$, $75$ and $100$ contain the $5$ twice.
+++ Ours
Among the hundred factors there are $20$ multiples of $5$. Each gives one $5$. Four of them are multiples of $25$ and give one more. So $5$ occurs $24$ times. There are more than enough twos, since already $50$ of the factors are even. So there are $24$ zeros.
:::

The same count works for every prime. Among the numbers $1, \dots, n$ there are $\frac np$ multiples of $p$, rounded down. Each gives one factor $p$. The multiples of $p^2$ give one more, those of $p^3$ another one, and so on. Write $\lfloor x \rfloor$ for $x$ rounded down. Then $p$ occurs in $n!$ exactly
$$e_p = \Bigl\lfloor \frac np \Bigr\rfloor + \Bigl\lfloor \frac n{p^2} \Bigr\rfloor + \Bigl\lfloor \frac n{p^3} \Bigr\rfloor + \cdots$$
times. The sum breaks off, because from some power on all terms are $0$.

Now let us make a bill of it. When one multiplies numbers, their logarithms are added. So let the number $m$ cost $\ln m$. Then $12$ costs $\ln 12 = \ln 2 + \ln 2 + \ln 3$, and this is paid by its bricks: twice by the $2$, once by the $3$. All numbers from $1$ to $n$ together cost $\ln n!$. The prime $p$ pays $\ln p$ each time it is used, and it is used $e_p$ times:
$$\ln n! = \sum_{p \le n} e_p \ln p .$$

:::piece bill
:::

*Move $n$ and watch who pays.* For $n = 100$ the $2$ pays $18.5$ percent of the whole, the $3$ pays $14.5$ percent and the $5$ pays $10.6$ percent. The $53$ occurs only once, and it pays one percent.

On the left side of the bill there is nothing about primes. It is only a large number, and we can say how large.

:::try size
Show that $\ln n! > n \ln n - n$ for every $n \ge 1$.
+++ A hint
For every $x > 0$ one has $e^x = 1 + x + \frac{x^2}{2!} + \frac{x^3}{3!} + \cdots$. Choose $x$, and keep a single term.
+++ Ours
Take $x = n$. All terms are positive, so $e^n$ is larger than the single term $\frac{n^n}{n!}$. That is $n! > \frac{n^n}{e^n}$, and the logarithm of the right side is $n \ln n - n$.
:::

For $n = 100$ this says $\ln 100! > 360.5$, and in truth it is $363.7$. So the cost is known. On average each of the numbers $1, \dots, n$ costs nearly $\ln n$, and a little less than that is certainly due: more than $\ln n - 1$.

:::try most
How much can a prime $p$ pay at most, per number? Conclude that for every $n \ge 1$
$$\sum_{p \le n} \frac{\ln p}{p - 1} \ > \ \ln n - 1 .$$
+++ A hint
Leave out the rounding in $e_p$, and let the sum go on for ever.
+++ Ours
Without rounding, and with all powers, one gets $e_p \le \frac np + \frac n{p^2} + \cdots = \frac n{p-1}$. So $p$ pays at most $\frac n{p-1} \ln p$ in all, and at most $\frac{\ln p}{p-1}$ per number. The primes up to $n$ together must pay $\ln n!$, which is more than $n \ln n - n$. Divide by $n$. (For $n = 1$ there is no prime, and the statement is $0 > -1$.)
:::

:::law The bill must be paid
For every $n \ge 1$ the numbers $\frac{\ln p}{p-1}$ of all primes $p$ up to $n$ add up to more than $\ln n - 1$.
:::

Look at what this says. A prime $p$ is a poor payer, and a large prime is poorer than a small one. The $2$ can never pay more than $\ln 2 = 0.69$ per number, the $101$ never more than $0.046$. But the demand $\ln n - 1$ grows beyond every bound. So new payers have to come, again and again. And as they are poorer and poorer, they must come in large numbers.

:::try sparse
Could the primes be as rare as the squares? Show: it is impossible that from some place on the $k$-th prime is always larger than $k^2$.
+++ A hint
$\frac{\ln x}{x - 1}$ falls when $x > 1$ grows. What would the primes then pay at most?
+++ Another hint
Compare $\frac{2 \ln k}{k^2 - 1}$ with $\frac1{k^{3/2}}$. The logarithm grows more slowly than every power of $k$.
+++ Ours
Let $p_k > k^2$ for all $k \ge K$, with $K \geq 2$. Then the prime $p_k$ pays per number at most $\frac{2 \ln k}{k^2 - 1}$. For large $k$ one has $2 \ln k < \frac12 \sqrt k$ and $k^2 - 1 \geq \frac12 k^2$, so this is less than $\frac1{k^{3/2}}$. The sum of these numbers over all $k$ is finite. So all primes together would pay at most a fixed amount per number, however large $n$ is. But the demand $\ln n - 1$ passes every amount.
:::

The same proof works for $k^{1.1}$ in place of $k^2$. So the primes are more numerous than the values of any such power. That is already much better than ten up to a million. And it has cost no more than the remark that every number is built from primes, and that we know how many numbers there are.

# Two bills
@ Could there be far more primes than needed?

The bill says that the primes must be many. Does it also forbid that they are too many? One would think so. Nobody pays more than the bill.

In fact each prime pays *at least* something. It occurs in $n!$ at least $\lfloor \frac np \rfloor$ times, and that is more than $\frac np - 1$. So
$$\sum_{p \le n} \Bigl( \frac np - 1 \Bigr) \ln p \ \le \ \ln n! \ \le \ n \ln n .$$
If one could forget the $-1$, one could divide by $n$ and be content. But for the primes near $n$ the rounding is as large as the thing itself. What has been lost by rounding is $\sum_{p \le n} \ln p$, and this is just what we do not know: it would be large if there were many primes. Let us give it a name,
$$T(n) = \sum_{p \le n} \ln p .$$
We should like to know that $T(n)$ is at most a fixed multiple of $n$.

## The difference

Here is an idea that goes back to Pafnuty Chebyshev: take *two* bills, and subtract. Write down the bill for $(2n)!$, and take away the bill for $n!$ twice. Nearly everything cancels.

:::try middle
$\frac{(2n)!}{n!\,n!}$ is the binomial number $\binom{2n}n$, the one in the middle of the row $2n$ of Pascal's triangle. Show that
$$\frac{4^n}{2n} \le \binom{2n}n < 4^n \qquad (n \ge 1).$$
+++ A hint
The numbers in the row $2n$ add up to $2^{2n}$. How many are there, and which is the largest?
+++ Ours
The row has $2n + 1$ numbers, and their sum is $2^{2n} = 4^n$. The middle one is one of several, so it is less than $4^n$. It is also the largest. Put the two ones at the ends together as a single $2$. Then there are $2n$ summands, none larger than the middle one, which is at least $2$. So $4^n \le 2n \binom{2n}n$.
:::

So the difference of the bills is about $2n \ln 2$. No $\ln n$ is left. And what does a single prime contribute to it?

:::try odd
Let $x = \frac{2n}p$. Then $p$ occurs $\lfloor x \rfloor$ times in $(2n)!$ because of its multiples, and $\lfloor \frac x2 \rfloor$ times in $n!$. What can $\lfloor x \rfloor - 2 \lfloor \frac x2 \rfloor$ be? Which primes between $n$ and $2n$ divide $\binom{2n}n$?
+++ Ours
If $\lfloor x \rfloor$ is even, the difference is $0$, and if it is odd, it is $1$. For $\frac x2$, rounded down, is half of $\lfloor x \rfloor$, rounded down.

If $n < p \le 2n$, then $x$ lies between $1$ and $2$, or is $1$. So $\lfloor x \rfloor = 1$. All these primes divide $\binom{2n}n$, and each just once.
:::

The powers $p^2, p^3, \dots$ can be treated in the same way, each adding $0$ or $1$. But a prime above $\sqrt{2n}$ has no such power below $2n$. So for the larger primes only one thing counts: whether $\frac{2n}p$, rounded down, is odd. That gives stripes.

:::piece stripes
:::

*Each bar is a prime up to $2n$. A dark one divides $\binom{2n}n$. Let $n$ grow, and watch the stripes.* On the right all are dark, those between $n$ and $2n$. Then comes a stripe where all are missing, from $\frac{2n}3$ to $n$, then a dark one again.

:::try upper
Look at the last stripe only. Show that $T(2n) - T(n) < 2n \ln 2$. Then conclude that $T(n) < 3n$ for every $n \ge 1$.
+++ A hint
The product of all primes between $n$ and $2n$ divides $\binom{2n}n$.
+++ Another hint
Begin with $n = 1, 2, 4, 8, \dots$ and add up. A number that is no power of $2$ has one that is less than twice as large.
+++ Ours
Different primes that divide a number divide it together. So the product of all $p$ with $n < p \le 2n$ divides $\binom{2n}n$ and is less than $4^n$. The logarithm of this is the first claim.

As $T(1) = 0$, we get $T(2^k) < (2^k + 2^{k-1} + \cdots + 2) \ln 2 < 2^{k+1} \ln 2$ for $k \ge 1$. Now let $n \ge 2$, and let $2^k$ be the first power of $2$ with $2^k \ge n$. Then $2^k < 2n$, and
$$T(n) \le T(2^k) < 4n \ln 2 < 2.8\,n .$$
:::

With this the bill closes from both sides.

:::try account
Show that for every whole $n \ge 1$ the sum of $\frac{\ln p}p$ over all primes $p \le n$ differs from $\ln n$ by less than $3$. (You may use that the numbers $\frac{\ln m}{m(m-1)}$ for $m = 2, 3, 4, \dots$ add up to $1.257\dots$)
+++ A hint
For the upper bound use what each prime pays at least. For the lower bound compare $\frac{\ln p}{p-1}$ with $\frac{\ln p}p$.
+++ Ours
*At most.* We had $\sum (\frac np - 1) \ln p \le n \ln n$. So $n \sum \frac{\ln p}p \le n \ln n + T(n) < n \ln n + 3n$. Divide by $n$.

*At least.* We had $\sum \frac{\ln p}{p-1} > \ln n - 1$. And $\frac{\ln p}{p-1} - \frac{\ln p}p = \frac{\ln p}{p(p-1)}$. Over all primes this adds up to less than $1.26$. So $\sum \frac{\ln p}p > \ln n - 2.26$.
:::

:::law The account of the primes
For every $x \ge 1$
$$\Bigl| \sum_{p \le x} \frac{\ln p}p - \ln x \Bigr| < 3 .$$
:::

(If $x$ is not whole, let $n$ be $x$ rounded down. The sum is the same, and $\ln n$ is smaller than $\ln x$ by less than $\ln 2 = 0.69\dots$ So the sum is still larger than $\ln x - 2.96$ and smaller than $\ln x + 3$.)

Franz Mertens published this in 1874, with a sharper constant. For a million the sum is $12.48$, and $\ln 1\,000\,000 = 13.82$. For a hundred million it is $17.09$, against $18.42$. The difference hardly moves.

## How many

And the number of primes itself? Call it $\pi(x)$, the number of primes up to $x$. It has nothing to do with the circle.

:::try count
Show that $\pi(2n) \ge \frac{2n \ln 2}{\ln 2n} - 1$ for $n \ge 1$. You may use what the stripes tell: for each $j$ the power $p^j$ contributes $0$ or $1$, and nothing if $p^j > 2n$.
+++ A hint
How large can the whole power of $p$ be that divides $\binom{2n}n$?
+++ Ours
If $p$ divides $\binom{2n}n$ exactly $r$ times, then at least $r$ of the powers $p, p^2, p^3, \dots$ have contributed. So one of them with $j \ge r$ is at most $2n$, and $p^r \le 2n$. So each prime up to $2n$ brings a factor of at most $2n$, and
$$\frac{4^n}{2n} \le \binom{2n}n \le (2n)^{\pi(2n)} .$$
Take logarithms: $2n \ln 2 - \ln 2n \le \pi(2n) \ln 2n$. Divide by $\ln 2n$.
:::

For the other direction use $T(x) < 3x$. A prime above $\sqrt x$ has a logarithm of more than $\frac12 \ln x$. So there are fewer than $\frac{6x}{\ln x}$ such primes, and at most $\sqrt x$ others. Since $\ln x \le \sqrt x$, this makes fewer than $\frac{7x}{\ln x}$ together.

:::law How many primes there are
For every $x \ge 2$
$$\frac13 \cdot \frac x{\ln x} \ \le \ \pi(x) \ \le \ 7 \cdot \frac x{\ln x} .$$
:::

(For $x \ge 11$ the lower bound follows from the task, if one takes for $2n$ the largest even number up to $x$. For smaller $x$ one compares by hand.) The constants are poor. Up to a million they allow between $24\,000$ and $507\,000$ primes, and there are $78\,498$. But the form is right. *The share of the primes among the numbers up to $x$ is $\frac1{\ln x}$, up to a constant factor.* With one bill one sees that the primes are many. With the difference of two bills one sees that they are not more than needed.

:::answer 1
Up to $x$ there are about $\frac x{\ln x}$ primes, up to a constant factor. No prime has been looked for. **Who decides how many primes there are?** And who has ordered the logarithm?
:::

# Without carrying
@ Is there a world where the bill comes out even?

Rounding has made all the trouble. $\frac np$ is hardly ever a whole number, and we have paid for this with factors like $7$ and $\frac13$. Is there a world with numbers and primes in which nothing has to be rounded?

Take the numbers in the binary system, and calculate with them as in school, with one difference: *nobody carries*. So $1 + 1 = 0$, and the neighbour hears nothing of it. For adding this means: equal digits give $0$, different digits give $1$. Write $a \oplus b$ for this sum, and $a \circ b$ for the product, which one gets by writing the shifted copies under each other and adding them without carrying. For example $3 \circ 3 = 5$, for $11 \circ 11 = 11 \oplus 110 = 101$.

:::piece carry
:::

Here $a \circ b = b \circ a$, one may put brackets as one likes, and $a \circ (b \oplus c) = (a \circ b) \oplus (a \circ c)$. All this follows as in school, for columns that are added without carrying do not disturb each other.

The size of such a number is best measured by its *length*: the number of its binary digits, less one. So $1$ has the length $0$, $2$ and $3$ have the length $1$, and $4, 5, 6, 7$ have the length $2$. There are $2^n$ numbers of length $n$. When one multiplies, the leading digits are never disturbed, so *the lengths are added*. The length is the logarithm of this world, and it is a whole number.

A number other than $0$ and $1$ is a *prime* of this world if it is not a product of two shorter ones.

:::try sieve
Which numbers up to $15$ are primes without carrying? Which old primes are lost, and is there a new one?
+++ A hint
$2$ and $3$ are the only numbers of length $1$. Find all products of two of them, then the products with length $3$.
+++ Ours
$2 \circ 2 = 4$, $2 \circ 3 = 6$ and $3 \circ 3 = 5$. So $7$ is the only prime of length $2$. The products of length $3$ are those of $2$ or $3$ with $4, 5, 6, 7$. For $2$ they are $8, 10, 12, 14$. For $3$ they are $3 \circ 4 = 12$, $3 \circ 5 = 15$, $3 \circ 6 = 10$ and $3 \circ 7 = 9$. Only $11$ and $13$ are left.

So the primes up to $15$ are $2, 3, 7, 11, 13$. The $5$ is lost. A new one comes at $25$.
:::

:::piece worlds
:::

*Each row holds the numbers of one length, and each is twice as long as the one before. Compare the two worlds.* The places have nothing to do with each other. The numbers of primes in the rows are alike, but not equal: $2, 1, 2, 3, 6, 9, 18, 30$ without carrying, and $2, 2, 2, 5, 7, 13, 23, 43$ with it.

## In one way only

Before one writes a bill, one has to know that it is clear who pays. Is there only one way to split a number into primes here? In our own world this rests on division with remainder. So let us divide.

:::try division
Let $b \ne 0$. Show that for each $a$ there are numbers $q$ and $r$ with $a = (q \circ b) \oplus r$, where $r = 0$ or $r$ is shorter than $b$.
+++ A hint
If $a$ is not shorter than $b$, shift $b$ until its first digit stands under the first digit of $a$. Then add.
+++ Ours
If $a$ is $0$ or shorter than $b$, take $q = 0$ and $r = a$. Otherwise shift $b$ by some places, that is, multiply it by a power of $2$, so that it has the length of $a$. Adding it to $a$ removes the first digit, and what remains is shorter than $a$, or $0$. Go on with it. After finitely many steps the rest is shorter than $b$, or $0$. The shifts that were used add up to $q$. And adding the same thing once more takes it away again, so $a = (q \circ b) \oplus r$.
:::

:::try unique
Let $P$ be a prime of this world that divides $a \circ b$, but does not divide $a$. Show that $P$ divides $b$. Why can a number then be split into primes in one way only?
+++ A hint
Look at all numbers $(u \circ a) \oplus (v \circ P)$ that are not $0$, and take a shortest one, $g$. What remains if one divides $a$ by $g$?
+++ Another hint
$g$ divides $P$ and $a$. So what is $g$?
+++ Ours
If one divides $a$ by $g$, the remainder is again of the form $(u \circ a) \oplus (v \circ P)$, and it is shorter than $g$ or $0$. As $g$ is a shortest one, it is $0$. So $g$ divides $a$, and in the same way it divides $P$. As $P$ is prime, $g$ is $P$ or $1$. It is not $P$, since $P$ does not divide $a$. So $1 = (u \circ a) \oplus (v \circ P)$ for some $u$ and $v$. Multiply by $b$. Then $b = (u \circ a \circ b) \oplus (v \circ P \circ b)$, and $P$ divides both parts.

If a number is split in two ways, then a prime $P$ from the first way divides the product of the second way. So it divides one of the primes there, and is equal to it, for $1$ is the only number of length $0$. Take it away on both sides, and go on.
:::

## The exact bill

Let $P$ be any number of length $d \geq 1$, and let $n \ge d$. The multiples of $P$ that have the length $n$ are the products $P \circ q$ with $q$ of length $n - d$. They are all different, because $P \circ q = P \circ q'$ means $P \circ (q \oplus q') = 0$. So there are $2^{n-d}$ of them, among $2^n$ numbers. *Exactly the share $\frac1{2^d}$ of all numbers of length $n$ are multiples of $P$.* Nothing is rounded.

:::try exact
Write the bill for all numbers of length $n$ together. Each costs $n$, its length, and each prime of length $d$ pays $d$ whenever it is used. Show that
$$n = \sum \frac d{2^{kd}} ,$$
where one adds over all primes $P$ and all $k \ge 1$ with $kd \le n$, and $d$ is the length of $P$. Then write down the same for $n - 1$, and subtract.
+++ A hint
How many numbers of length $n$ are divisible by $P$, how many by $P \circ P$, and so on?
+++ Ours
The $k$-th power of $P$ has the length $kd$. If $kd \le n$, then exactly the share $\frac1{2^{kd}}$ of the numbers of length $n$ is divisible by it, and otherwise none. As in the bill for $n!$, a number that contains $P$ exactly $r$ times is counted for $k = 1, \dots, r$. So per number $P$ pays $\sum_k \frac d{2^{kd}}$, and all primes together pay $n$.

For $n - 1$ the sum has the same terms, without those for which $kd = n$. The difference of the left sides is $1$. So
$$1 = \sum_{kd = n} \frac d{2^n} .$$
If $N_d$ is the number of primes of length $d$, then each $d$ that divides $n$ occurs here for $N_d$ primes, with $k = \frac nd$.
:::

:::law The law without rounding
Let $N_d$ be the number of primes of length $d$ in the world without carrying. Then for every $n \ge 1$ the sum of $d \cdot N_d$ over all divisors $d$ of $n$ is $2^n$.
:::

For $n = 6$ the divisors are $1, 2, 3, 6$, and indeed $1 \cdot 2 + 2 \cdot 1 + 3 \cdot 2 + 6 \cdot 9 = 64$. From this one formula all the $N_n$ can be calculated, one after the other. Nobody has to look for a prime.

:::try share
Calculate $N_{12}$ from $N_1 = 2$, $N_2 = 1$, $N_3 = 2$, $N_4 = 3$ and $N_6 = 9$. Then show in general that $n N_n$ lies between $2^n - 2 \cdot 2^{n/2}$ and $2^n$. Is there a prime of every length?
+++ A hint
A divisor of $n$ that is not $n$ is at most $\frac n2$. And $d N_d \le 2^d$.
+++ Ours
$2 + 2 + 6 + 12 + 54 + 12 N_{12} = 4096$. So $12 N_{12} = 4020$ and $N_{12} = 335$.

All terms of the sum are at least $0$, so $n N_n \le 2^n$. The terms with $d < n$ together are at most the sum of $2^d$ for all whole $d$ from $1$ to $\frac n2$, and this is less than $2 \cdot 2^{n/2}$. So $n N_n > 2^n - 2 \cdot 2^{n/2}$. For $n \ge 2$ this is at least $0$, so $N_n > 0$. And $N_1 = 2$. So there is a prime of every length $n \ge 1$.
:::

*Among the numbers of length $n$ about every $n$-th is a prime.* That is the logarithm that nobody ordered, and here one sees where it comes from. When the length grows by one, each number costs $1$ more. The old primes pay the same share as before. So the new ones, those of length $n$, have to bring in the missing $1$ alone. Each of them pays $n$, but only once, for itself. So they must be the $n$-th part of all numbers. *A large prime pays a large sum, but only for itself.* So of the large ones there must be few, and not too few.

In our own world the same thought says: near $x$ about one number in $\ln x$ should be prime. This is the *prime number theorem*, that $\pi(x)$ divided by $\frac x{\ln x}$ tends to $1$. Here the bill cannot be subtracted so neatly, and the rounding hides the last step. Jacques Hadamard and Charles-Jean de la Vallée Poussin proved it in 1896, independently of each other, with complex numbers. The bill alone gives something weaker, but it can at least say what the limit must be.

:::try limit
Let $a > 1$. Show that it is impossible that $T(m) \ge a m$ for all $m$ from some place on. In the same way $T(m) \le b m$ is impossible for $b < 1$.
+++ A hint
$\ln p$ occurs in $T(m)$ for all $m \ge p$. And $\frac1p = \frac1n + \bigl( \frac1p - \frac1{p+1} \bigr) + \cdots + \bigl( \frac1{n-1} - \frac1n \bigr)$.
+++ Another hint
Show that $\sum_{p \le n} \frac{\ln p}p = \frac{T(n)}n + \sum_{m < n} \frac{T(m)}{m(m+1)}$.
+++ Ours
Multiply the sum in the hint by $\ln p$ and add over all primes $p \le n$. The bracket $\frac1m - \frac1{m+1} = \frac1{m(m+1)}$ gets the factor $T(m)$. That is the formula.

If $T(m) \ge am$ for $m \ge m_0$, then the right side is at least
$$a \Bigl( \frac1{m_0 + 1} + \cdots + \frac1n \Bigr) \ge a \ln \frac{n+1}{m_0 + 1} .$$
For large $n$ this is larger than $\ln n + 3$, because $a > 1$. But the account says that the left side is smaller.

If $T(m) \le bm$ for $m \ge m_0$, then the terms with $m < m_0$ give a fixed number, $\frac{T(n)}n$ is at most $3$, and the rest is at most $b\,(1 + \ln n)$. For large $n$ this is less than $\ln n - 3$, and that is impossible too.
:::

So if $\frac{T(m)}m$ has a limit, it is $1$. And $\frac{\pi(x) \ln x}x$ has the same limit, for most primes up to $x$ have nearly the logarithm $\ln x$. Chebyshev knew this half a century before it was proved that there is a limit.

# Shuffles
@ What else is built from parts?

Take ten cards with the numbers $1$ to $10$, and put them in any order. Look at the card in the first place. If it is the $4$, go to the fourth place, see which card lies there, and go on. At some time you come back to the first place. You have gone round a *cycle*. If places are left, begin again at one of them. So every shuffle falls into cycles, in one way only.

:::piece cycles
:::

*Every number is a product of primes, and every shuffle is made of cycles.* Is this more than a play on words? Let us write the bill. There are $n!$ shuffles of $n$ cards. Let each cost $n$, the number of its cards, and let a cycle of length $k$ pay $k$. How often does a cycle of length $k$ occur?

:::try ring
Show that a shuffle of $n$ cards has on average exactly $\frac1k$ cycles of length $k$, for each $k$ from $1$ to $n$.
+++ A hint
In how many ways can one choose $k$ cards and put them into a round? And what may the other cards do?
+++ Ours
There are $\binom nk$ choices for the $k$ cards. A given card of these has a next one, which has a next one, and so on: $(k-1)!$ ways to go round. The other $n - k$ cards may lie as they like, in $(n-k)!$ ways. So all shuffles together have
$$\binom nk (k-1)!\,(n-k)! = \frac{n!}k$$
cycles of length $k$. Divide by the number of shuffles, $n!$.
:::

So the cycles of length $k$ pay $k \cdot \frac1k = 1$ per shuffle. *Every length pays the same.* The bill of $n$ is paid by the $n$ lengths, each giving $1$, and the length $k$ does not care how many cards there are, if there are enough.

That is just what we have found for the primes without carrying: when the length grows by one, the new ones pay $1$. And for our own primes the account says it roughly. The primes from $x$ to $e \cdot x$ pay $1$ together, on the average over many such steps. So there should be a dictionary.

- A shuffle of $n$ cards is like a number near $N$.
- The number $n$ of its cards is like the logarithm $\ln N$.
- A cycle of length $k$ is like a prime $p$ whose logarithm is near $k$.

A dictionary is worth something if it translates sentences. Let us try one. A shuffle can have at most one cycle that is longer than half of the cards.

:::try halfcards
What is the chance that a shuffle of $n$ cards has a cycle of more than $\frac n2$ cards? Where does it go when $n$ grows?
+++ A hint
If something can happen at most once, its average number is its chance.
+++ Ours
Two such cycles would need more than $n$ cards. So the chance is the average number of such cycles, and this is the sum of $\frac1k$ over all $k$ with $\frac n2 < k \le n$. For ten cards it is $\frac16 + \frac17 + \frac18 + \frac19 + \frac1{10} = 0.645\dots$ For large $n$ the sum tends to the area under $\frac1t$ from $\frac n2$ to $n$, which is $\ln 2 = 0.693\dots$
:::

Now translate. More than half of the cards means more than half of the logarithm, and this is a prime above $\sqrt N$. So *about $69$ percent of all numbers up to $N$ should have a prime factor above $\sqrt N$.* That is a daring claim about numbers, made from a pack of cards. Up to $100$ it is $54$ percent, up to $10\,000$ it is $63$, up to a million $65.6$, and up to a hundred million $66.7$ percent. It is slow, but it goes the right way.

## The dictionary is right

We need to know what the numbers $\frac1p$ add up to. The account knows it for $\frac{\ln p}p$, and one only has to take the logarithm away.

:::try between
Let $2 \le y < x$, and let $S(t)$ be the sum of $\frac{\ln p}p$ over the primes with $y < p \le t$. Show that
$$\sum_{y < p \le x} \frac1p = \frac{S(x)}{\ln x} + \int_y^x \frac{S(t)}{t (\ln t)^2} \, dt .$$
+++ A hint
The function $\frac1{\ln t}$ has the derivative $-\frac1{t (\ln t)^2}$. So write $\frac1{\ln p}$ as $\frac1{\ln x}$ and an integral from $p$ to $x$.
+++ Ours
We have
$$\frac1{\ln p} = \frac1{\ln x} + \int_p^x \frac{dt}{t (\ln t)^2} .$$
Multiply by $\frac{\ln p}p$ and add over all primes with $y < p \le x$. On the left stands the sum of $\frac1p$. On the right the first term gives $\frac{S(x)}{\ln x}$. In the integral, the prime $p$ takes part for all $t \ge p$, so at the place $t$ exactly the primes with $y < p \le t$ are there, and their sum is $S(t)$.
:::

:::try loglog
By the account, $S(t) = \ln t - \ln y + F(t)$ with $|F(t)| < 6$. Put this in, and show that $\sum_{y < p \le x} \frac1p$ differs from $\ln \frac{\ln x}{\ln y}$ by at most $\frac6{\ln y}$.
+++ A hint
Treat the part $\ln t - \ln y$ and the part $F(t)$ apart. The function $\ln \ln t$ has the derivative $\frac1{t \ln t}$.
+++ Ours
*The part with $\ln t - \ln y$.* It gives
$$1 - \frac{\ln y}{\ln x} + \int_y^x \frac{dt}{t \ln t} - \ln y \int_y^x \frac{dt}{t (\ln t)^2} .$$
The first integral is $\ln \ln x - \ln \ln y$. The second is $\frac1{\ln y} - \frac1{\ln x}$, and with the factor $\ln y$ it is $1 - \frac{\ln y}{\ln x}$. This cancels what stands in front. So $\ln \ln x - \ln \ln y$ remains.

*The part with $F$.* It is at most
$$\frac6{\ln x} + 6 \int_y^x \frac{dt}{t (\ln t)^2} = \frac6{\ln x} + \frac6{\ln y} - \frac6{\ln x} = \frac6{\ln y} .$$
:::

:::law The reciprocals of the primes
For $2 \le y < x$ the sum of $\frac1p$ over the primes $p$ with $y < p \le x$ differs from $\ln \frac{\ln x}{\ln y}$ by at most $\frac6{\ln y}$.
:::

For $y = 2$ this shows that $\frac12 + \frac13 + \frac15 + \frac17 + \cdots$ passes every bound, though it takes its time: like the logarithm of the logarithm. Up to a million the sum is $2.89$.

:::try bigprime
Show that the share of the numbers up to $N$ that have a prime factor above $\sqrt N$ tends to $\ln 2$.
+++ A hint
Can a number up to $N$ have two such factors? Then count multiples.
+++ Ours
Two different primes above $\sqrt N$, or the same one twice, have a product above $N$. So each number up to $N$ has at most one prime factor above $\sqrt N$, and there are $\sum \lfloor \frac Np \rfloor$ numbers that have one, where $p$ runs from $\sqrt N$ to $N$. Rounding changes this by at most $\pi(N) \le \frac{7N}{\ln N}$. So up to $\frac7{\ln N}$ the share is the sum of $\frac1p$ over these primes. By the law, with $y = \sqrt N$ and $x = N$, this differs from $\ln \frac{\ln N}{\ln \sqrt N} = \ln 2$ by at most $\frac{12}{\ln N}$. Both errors tend to $0$.
:::

So the sentence has been translated correctly. The numbers and the shuffles have the same law, and it is the bill that they share. The likeness goes far beyond this one sentence, and whoever studies one of the two looks at the other.

:::read R:dev.grp.permutations.average-number-of-cycles.hundred-boxes | How many cycles has a permutation on average?
A hundred people can win a game that seems hopeless, if no cycle is longer than fifty. How likely is that? You know the answer already.
:::

:::answer 2
Primes among the numbers, primes without carrying, cycles in shuffles: three times the same count. **Who decides how many primes there are?** What must one know of a world in order to know how many primes it has?
:::

# The multiplication table
@ How many different numbers stand in it?

Everybody has learned the table with ten rows and ten columns. It has $100$ fields. How many *different* numbers stand in it?

:::piece table
:::

There are $42$. Some reasons are plain. The table is symmetric, so one may expect about half. And $12$ stands there four times. For $20$ rows and columns there are $152$ different numbers in $400$ fields, for $100$ there are $2906$ in $10\,000$. The shares are $42$, $38$ and $29$ percent. For $1000$ it is $24.8$ percent, and for $10\,000$ it is $22.5$.

*Does the share sink to $0$, or does it stop somewhere?* Paul Erdős asked this in 1955. There is no prime in the question.

The key is a property that nearly all numbers share. Let us translate another sentence from the cards. A shuffle has on average $1 + \frac12 + \cdots + \frac1n$ cycles, about $\ln n$. So a number near $N$ should have about $\ln \ln N$ prime factors. Call $\omega(m)$ the number of *different* primes that divide $m$, and let $A = \sum_{p \le N} \frac1p$. By the law this is $\ln \ln N$, up to a bounded error.

:::try mean
Show that the average of $\omega(m)$ over $m = 1, \dots, N$ lies between $A - 1$ and $A$.
+++ Ours
Count the pairs of a number $m \le N$ and a prime $p$ that divides it. For each $p$ there are $\lfloor \frac Np \rfloor$, so altogether there are at most $N A$. And rounding takes away less than $1$ for each prime, so altogether less than $\pi(N) \le N$. So there are at least $NA - N$. Divide by $N$.
:::

But an average may be made by a few. What does a *typical* number look like? Here is a proof that Pál Turán found in 1934 for a theorem of Hardy and Ramanujan. It needs hardly a line more.

:::try spread
Show that
$$\sum_{m \le N} \bigl( \omega(m) - A \bigr)^2 \le 3 A N .$$
+++ A hint
Multiply out. The sum of $\omega(m)^2$ counts pairs of primes $p, q$ that both divide $m$. Treat $p = q$ apart.
+++ Another hint
If $p \ne q$, then $m$ is divisible by both exactly if it is divisible by $pq$. How large is $\sum \frac1{pq}$ at most?
+++ Ours
$\omega(m)^2$ is the number of pairs $(p, q)$ of primes that both divide $m$. For $p \ne q$ there are at most $\frac N{pq}$ such numbers $m$, and all $\frac1{pq}$ together are at most $A^2$. For $p = q$ we get at most $NA$, as before. So
$$\sum \omega(m)^2 \le N A^2 + N A .$$
By the last task, $\sum \omega(m) \ge NA - N$. Now multiply out:
$$\sum \omega(m)^2 - 2A \sum \omega(m) + N A^2$$
is at most $(N A^2 + NA) - (2NA^2 - 2NA) + NA^2 = 3AN$, and this is the sum of the $(\omega(m) - A)^2$.
:::

:::try typical
Conclude that at most the share $\frac{48}A$ of the numbers up to $N$ have an $\omega(m)$ that differs from $A$ by a quarter of $A$ or more. What happens when $N$ grows?
+++ Ours
Each of these numbers contributes at least $\bigl( \frac A4 \bigr)^2$ to the sum. If there are $M$ of them, then $M \cdot \frac{A^2}{16} \le 3AN$, so $M \le \frac{48}A N$. When $N$ grows, $A$ passes every bound, so the share tends to $0$.
:::

:::law The typical number
Let $A$ be the sum of $\frac1p$ over all primes up to $N$. The share of the numbers $m \le N$ for which $\omega(m)$ lies between $\frac34 A$ and $\frac54 A$ tends to $1$ as $N$ grows.
:::

(With a smaller fraction in place of $\frac14$ the proof is the same.) So nearly all numbers of the same size have nearly the same number of prime factors. The primes themselves, with one factor, are the great exception.

## Back to the table

Two typical numbers up to $N$ have about $A$ prime factors each. So their product has about $2A$. But the product is a number up to $N^2$, and such a number typically has only a little more than $A$, for $\ln \ln N^2$ is $\ln \ln N + \ln 2$. *So nearly everything that stands in the table is atypical.* And of atypical numbers there are few.

:::piece drift
:::

*Compare the numbers up to $N^2$ with the fields of the table.* The two hills drift apart, very slowly.

There is one gap in this. If $a$ and $b$ have a common prime, then $\omega(ab)$ is less than $\omega(a) + \omega(b)$. So count the prime factors with repetition, and call their number $\Omega(m)$. For $12 = 2 \cdot 2 \cdot 3$ we have $\omega = 2$ and $\Omega = 3$. Then always $\Omega(ab) = \Omega(a) + \Omega(b)$.

:::try repeat
Show that the average of $\Omega(m) - \omega(m)$ over $m = 1, \dots, M$ is less than $1$, for every $M$.
+++ A hint
Each of the powers $p^2, p^3, \dots$ that divides $m$ counts once in the difference.
+++ Ours
There are at most $\frac M{p^2} + \frac M{p^3} + \cdots = \frac M{p(p-1)}$ cases for each $p$. And the sum of $\frac1{p(p-1)}$ over all primes is less than the sum over all whole numbers $m \ge 2$, which is $\bigl(1 - \frac12\bigr) + \bigl(\frac12 - \frac13\bigr) + \cdots = 1$.
:::

:::try fewer
Now prove that the share of different numbers in the table tends to $0$.
+++ A hint
Divide the numbers in the table into two sorts: those with $\Omega(m) \ge \frac32 A$, and the others. Show that there are few of each sort, compared with $N^2$.
+++ Another hint
For the first sort look at all numbers up to $N^2$. Their sum of the $\frac1p$ is $A'$, and $A' \le A + 1$ if $N$ is large. For the second sort: one of the two factors was atypical.
+++ Ours
*First sort: $\Omega(m) \ge \frac32 A$.* By the law on the reciprocals, $A'$, the sum of $\frac1p$ up to $N^2$, is at most $A + \ln 2 + \frac6{\ln N}$, and for large $N$ this is less than $A + 1$. Among the numbers up to $N^2$ at most the share $\frac{48}{A'}$ has $\omega(m) \ge \frac54 A'$. At most the share $\frac8A$ has $\Omega(m) - \omega(m) \ge \frac A8$, because the average is less than $1$. All others have
$$\Omega(m) < \frac54 (A + 1) + \frac A8 = \frac{11}8 A + \frac54 ,$$
and this is less than $\frac32 A$ as soon as $A > 10$. So the first sort has at most $\bigl( \frac{48}{A'} + \frac8A \bigr) N^2$ numbers.

*Second sort: $m = ab$ with $\Omega(m) < \frac32 A$.* Then $\Omega(a)$ or $\Omega(b)$ is less than $\frac34 A$, and so is $\omega(a)$ or $\omega(b)$. For $a$ there are at most $\frac{48}A N$ such numbers, and for $b$ as well. So at most $2 \cdot \frac{48}A N \cdot N$ fields hold such a number.

Together there are at most $\frac{152}A N^2$ different numbers, and $A$ passes every bound.
:::

:::law The table is nearly empty
The number of different products $a \cdot b$ with $1 \le a, b \le N$, divided by $N^2$, tends to $0$ as $N$ grows.
:::

How slowly it sinks, one can guess from the double logarithm. Kevin Ford found the rate, up to a constant factor. The main part of it is a power of the logarithm with the exponent $1 - \frac{1 + \ln \ln 2}{\ln 2} = 0.086\dots$ In a table with a million rows and columns there are still about a fifth as many numbers as fields.

The question was about multiplying whole numbers, and the answer is in the bill. It says not only how many primes there are. It says how the numbers are made of them.

# Where they are
@ What does the bill not say?

The bill has been generous. It is time to look for its limits.

The first is easy to see. It is a sum, and a sum does not tell which summand did what. If near some place a hundred primes were missing, the others would hardly notice.

:::try desert
Show that there are a thousand numbers in a row, none of them a prime. Then show that every length is possible.
+++ A hint
Begin with a number that is divisible by $2, 3, 5, 7, \dots$, all at once.
+++ Ours
Let $P$ be the product of all primes up to $1001$. Each of the numbers $2, 3, \dots, 1001$ has a prime factor $p \le 1001$, and it also divides $P$. So $P + 2, P + 3, \dots, P + 1001$ are divisible by such primes, and are larger than them. These are a thousand numbers in a row, and none is prime. With $k + 1$ in place of $1001$ one gets $k$ numbers in a row.
:::

There the bill is content, though for a long stretch nobody new pays. On average the distance between primes near $x$ is about $\ln x$, but the average does not bind the single one.

Is there then no certainty at all about a given place? There is. The account is never wrong by more than $3$, and that is worth something.

:::try next
Show with the account that for every $n \ge 1$ there is a prime $p$ with $n < p \le 404\,n$.
+++ A hint
What would the account say for $n$ and for $404\,n$ if there were none? And $e^6 = 403.4\dots$
+++ Ours
If there were none, the sum of $\frac{\ln p}p$ would be the same for $n$ and for $404n$. But for $n$ it is less than $\ln n + 3$, and for $404n$ it is more than $\ln 404n - 3 = \ln n + \ln 404 - 3$. So $\ln 404 < 6$, and that is false.
:::

Instead of $404$ one may write $2$. [For every $n \ge 1$ there is a prime $p$ with $n < p \le 2n$](A:nt.primes.bertrand). Joseph Bertrand conjectured it in 1845, and Chebyshev proved it in 1852, with the difference of bills that we have used, and with better constants. The stripes show how it might go. If the last stripe were empty, only the primes below $\frac{2n}3$ could pay for $\binom{2n}n$, and they are not enough.

## Bills of another kind

What have we used, really? Let us change the world a little, and see what breaks.

Imagine people who know only the numbers $1, 2, 4, 6, 8, 10, \dots$, that is, $1$ and the even ones. They can multiply. For them $6$ is a brick, for $6 = 2 \cdot 3$, and they have never heard of $3$.

:::try even
Which numbers are bricks in this world, that is, not $1$ and not a product of two smaller ones? What is their share? Split $60$ into bricks.
+++ Ours
A product of two even numbers is divisible by $4$. And if an even number is divisible by $4$, it is $2$ times an even number. So the bricks are the even numbers that are not divisible by $4$: $2, 6, 10, 14, 18, \dots$ These are half of all numbers of this world, and they do not become rarer at all.

$60 = 2 \cdot 30$ and $60 = 6 \cdot 10$.
:::

So the numbers here are as many as in our world, up to a factor of $2$, and yet there are far more bricks than $\frac x{\ln x}$. Where does our proof fail?

:::try fails
The bill had two halves: there are enough primes, and there are not too many. Which half still holds for the even numbers? What was needed for the other?
+++ A hint
Four bricks divide $60$ in this world. What do they pay together, and what does $60$ cost?
+++ Ours
*Enough* still holds. Each number is a product of bricks. So for each number choose one way to build it, and let the bricks in it pay. A brick $s$ pays at most for the multiples of $s$, of $s^2$ and so on, and the sum must cover the cost.

*Not too many* fails. For that we have said that each prime pays *at least* for all its multiples, all primes at the same time. That is right if different primes that divide a number divide it together. But $60$ is divisible by the bricks $2$, $6$, $10$ and $30$, and their product is $3600$. If all four paid, they would pay twice the cost of $60$. Here each brick can say that another one should pay.
:::

This tells us what we have used. *That each number is built from primes makes the primes many. That it is built in one way only makes them few.* Two properties of multiplication, and between them the number of the primes is held.

And there is a third limit. If one knew every bill to the last decimal, one could read off each prime. But we know only how large the bills are, up to a small error. That would allow the primes to come thicker in some regions and thinner in others, again and again, as long as the thick and the thin balance.

:::try sway
Suppose that near $t$ one number in $\ln t$ were prime for some stretch, then twice as many, then none, and so on. What must the lengths of the stretches be like, in order that the account stays within a bounded distance of $\ln x$? Take the stretches from $e^{k}$ to $e^{k+1}$, and let the density in them be $1, 2, 1, 0$ times $\frac1{\ln t}$ in turn, for ever.
+++ A hint
If the density is $\frac c{\ln t}$, how much does the stretch from $e^k$ to $e^{k+1}$ add to the sum of $\frac{\ln p}p$?
+++ Ours
With the density $\frac c{\ln t}$ the stretch adds about
$$\int_{e^k}^{e^{k+1}} \frac{\ln t}t \cdot \frac c{\ln t} \, dt = c .$$
So four stretches in turn add $1 + 2 + 1 + 0 = 4$, and that is what $\ln x$ grows by. The account would never be wrong by more than about $1$. But the share of the primes would sway for ever, and $\frac{\pi(x) \ln x}x$ would have no limit.
:::

That this does *not* happen is the prime number theorem, and it needs more than the size of a bill. The size says how much the primes pay. That they pay so evenly, it does not say.

# Your turn
@ What has to be counted?

In each of these problems something is built from parts, or a prime stands at the right place. Which it is, you have to find out yourself. You may use that there is always a prime $p$ with $n < p \le 2n$.

## Four problems

:::try pairs
**Prime pairs.** The numbers $1$ to $8$ can be put into four pairs so that the sum in each pair is a prime: $1 + 2$, $3 + 8$, $4 + 7$, $5 + 6$. Show that it can be done with the numbers from $1$ to $2n$, for every $n \ge 1$.
+++ A hint
Deal with the largest numbers first. Which prime lies between $2n$ and $4n$?
+++ Another hint
If the sum is always the same prime $p$, which numbers can be paired? What is left?
+++ Ours
We go from small $n$ to large ones. There is a prime $p$ with $2n < p \le 4n$, and $p$ is odd, so $p < 4n$. Put $j$ together with $p - j$, for all $j$ from $p - 2n$ to $2n$. This is possible, because $j \mapsto p - j$ turns this row of numbers round, and $j \ne p - j$ as $p$ is odd. What is left are the numbers from $1$ to $p - 2n - 1$. Their number is even, because $p$ is odd, and it is less than $2n$. If it is $0$, we are done. Otherwise we know already how to pair them.
:::

:::try whole
**Never whole.** Show that $1 + \frac12 + \frac13 + \cdots + \frac1n$ is not a whole number for any $n \ge 2$. And that $n!$ is not a square for any $n \ge 2$.
+++ A hint
Look for a prime that occurs only once among the factors $1, 2, \dots, n$.
+++ Ours
Let $m = \lfloor \frac n2 \rfloor$, so $m \ge 1$. There is a prime $p$ with $m < p \le 2m \le n$. Then $2p \ge 2m + 2 > n$. So among $1, \dots, n$ only $p$ itself is divisible by $p$.

So $p$ divides $n!$ exactly once, and $n!$ is not a square.

Multiply the sum by $\frac{n!}p$. For $k \ne p$ the term $\frac{n!}{p\,k}$ is a whole number, as $k$ and $p$ are two different factors of $n!$. But $\frac{n!}{p \cdot p}$ is not whole. So the product is not whole, and the sum is not either.
:::

:::try beads
**Rings of beads.** Put $n$ beads, black or white, on a ring. Two rings are the same if one can be turned into the other. We want only rings that look different after every turn, except the full one. Let $M_n$ be their number. For $n = 3$ there are two: one black bead, or two. Show that the sum of $d \cdot M_d$ over all divisors $d$ of $n$ is $2^n$. What do you conclude about $M_n$? And what do you conclude for $2^n$ if $n$ is a prime?
+++ A hint
Cut the ring open, and look at all $2^n$ rows of $n$ beads. Some of them are a shorter row, repeated.
+++ Another hint
Each row is the repetition of a shortest block, whose length $d$ divides $n$. How many blocks of length $d$ belong to one ring?
+++ Ours
Take a row of $n$ beads, and turn it step by step, putting the first bead at the end. Let $d$ be the smallest number of steps after which it looks the same. After $n$ steps it looks the same too, so $d$ divides $n$. (Otherwise the remainder of $n$ on division by $d$ would be a smaller number of steps.) So the row consists of a block of $d$ beads, repeated $\frac nd$ times, and this block, closed to a ring, looks different after every turn but the full one. Such a ring can be cut open at $d$ places, and gives $d$ different blocks. So there are $d \cdot M_d$ rows that belong to $d$, and all rows together are $2^n$.

This is the law without rounding, with $M$ in place of $N$. As it determines the numbers one after the other, *there are as many such rings with $n$ beads as primes of length $n$ without carrying.* With eight beads there are $30$.

If $n$ is a prime, then $2^n = 1 \cdot M_1 + n \cdot M_n = 2 + n M_n$. So $n$ divides $2^n - 2$.
:::

:::try rich
**Rich and poor.** Show that the numbers from $1$ to $N$ have on average about $\ln N$ divisors, with an error of at most $1$. Then show that the share of the numbers $m \le N$ that have fewer than $(\ln N)^{0.96}$ divisors tends to $1$. So nearly all are below the average. How can that be?
+++ A hint
For the average count the pairs of a number and a divisor of it, as we did for primes.
+++ Another hint
A number has at most $2^{\Omega(m)}$ divisors. And how large is $\Omega(m)$ for nearly all numbers?
+++ Ours
*The average.* The number $k$ divides $\lfloor \frac Nk \rfloor$ of them. So the average lies between $H - 1$ and $H$, where $H = 1 + \frac12 + \cdots + \frac1N$. And $H$ lies between $\ln N$ and $\ln N + 1$. So the average lies between $\ln N - 1$ and $\ln N + 1$.

*The typical number.* A divisor of $m$ is made of some of its prime factors, so there are at most $2^{\Omega(m)}$ divisors. As in the proof about the table, all $m \le N$ except the share $\frac{48}A + \frac8A$ have
$$\Omega(m) < \frac54 A + \frac18 A = \frac{11}8 A .$$
And $A$ is at most $\ln \ln N + c$ with a fixed number $c$. So the number of divisors is less than
$$2^{\frac{11}8 (\ln \ln N + c)} = C \cdot (\ln N)^{\frac{11}8 \ln 2}$$
with a fixed number $C$, and $\frac{11}8 \ln 2 = 0.953\dots$ For large $N$ this is less than $(\ln N)^{0.96}$.

A few numbers with unusually many prime factors are so rich in divisors that they raise the average for all. An average may be made by a few.
:::

## Still open

**Neighbours.** Are there infinitely many primes $p$ for which $p + 2$ is a prime too? Nobody knows. In 2013 Yitang Zhang proved that some fixed distance occurs infinitely often between neighbouring primes. It was soon shown that there is such a distance of at most $246$, and in 2026 smaller numbers were announced.

**Between squares.** Is there always a prime between $n^2$ and $(n+1)^2$? As far as one has counted, there are plenty. A proof is missing.

**How evenly.** $\frac{T(n)}n$ tends to $1$. How far can $T(n)$ be from $n$? If the Riemann hypothesis is true, the distance is not much larger than $\sqrt n$. In November and December 2026 two proofs of this hypothesis were announced, both found with the help of computer systems. According to the announcements a computer has checked every step of each, down to a formal statement of the hypothesis. Mathematicians are now working to understand them. In the world without carrying one sees something like this at once: there the error in $2^n$ is at most $2 \cdot 2^{n/2}$, twice the square root.

:::answer 3
**Who decides how many primes there are?** Answer for the last time. Say what is given, what follows from it, and what does not.
:::

:::ours
The numbers do.

One knows how many numbers there are and how large they are, and each of them must be built from primes. That is a bill. A small prime helps with many numbers and can pay for each only little. A large prime pays much, but only for itself. When the numbers grow by a factor $e$, each costs $1$ more, and new primes have to bring it in. So the number of primes up to $x$ always stays between two fixed multiples of $\frac x{\ln x}$, and if it comes closer and closer to one multiple, it is $\frac x{\ln x}$ itself. If there were far fewer, some numbers could not be built. If there were far more, some number could be built in two ways.

The same bill is written wherever things are built from parts in one way only. Without carrying it comes out exactly, and about every $n$-th number of length $n$ is prime. For shuffles every length pays the same. So a pack of cards knows how often a number has a large prime factor, and the multiplication table has fewer numbers in it than one thinks.

But a bill is a sum. It fixes how much the primes pay in the long run, and not when. There are gaps as long as one likes, and neither the next prime nor the pairs of neighbours stand in it.
:::

:::found
- That finitely many primes, or primes as rare as the squares, cannot build the numbers
- The bill of $n!$, and what each prime pays
- The difference of two bills, and the stripes in $\binom{2n}n$
- That $\pi(x)$ lies between two multiples of $\frac x{\ln x}$, and that a limit could only be $1$
- The exact number of primes in the world without carrying
- The dictionary between numbers and shuffles, and the share $\ln 2$
- How many prime factors a typical number has, and why the multiplication table is nearly empty
- What a bill does not say, and what goes wrong if there are two ways to build
:::
