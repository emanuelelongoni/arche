title: 142857
question: What does the order of one element know?
design: order-of-element
needs: remainders, long division, square roots; tables of two rows and two columns in three chapters
colour: #943a63
form: chapters

# Six digits
@ Why do the digits go round?

Take the number $142857$ and multiply it.
$$\begin{aligned} 1 \cdot 142857 &= 142857 \\ 3 \cdot 142857 &= 428571 \\ 2 \cdot 142857 &= 285714 \\ 6 \cdot 142857 &= 857142 \\ 4 \cdot 142857 &= 571428 \\ 5 \cdot 142857 &= 714285 \end{aligned}$$
Always the same six digits in the same order, only begun at another place. And seven times it? That is $999999$.

One meets the number when one divides $1$ by $7$: $\frac17 = 0.142857\,142857\dots$ Division by hand is a walk among remainders. One has a remainder, writes a zero behind it, divides by $7$, notes the digit and goes on with the new remainder.

:::piece ring
:::

*Choose another number to divide by.* The remainders lie on a circle, and an arrow leads from each to the next. For $7$ one ring takes in all remainders from $1$ to $6$. For $13$ there are two rings.

:::answer 0
A first answer, however rough. An element of a group comes back to $1$ if one takes its powers, at least in a finite group. The number of steps is called its *order*. **What does the order of one element know?** What does it tell about the element, and what about the group?
:::

## Ten times, again and again

To write a zero behind a remainder and divide by $n$ means to multiply by $10$ and to keep the remainder. So the walk begins at $1$ and goes on to the remainders of $10, 100, 1000, \dots$

:::law The period is an order
Let $n > 1$ have no common divisor with $10$ except $1$, and let $m$ have none with $n$. Then the digits of $\frac mn$ after the point repeat from the beginning, and the shortest period has $k$ digits, where $k$ is the smallest positive number for which $10^k$ leaves the remainder $1$ on division by $n$.
:::

:::try period
Prove it. Why do the digits repeat *from the beginning*, and not only from some later place, as in $\frac16 = 0.1666\dots$?
+++ A hint
The remainder after $j$ steps is that of $10^jm$. When do two of these agree?
+++ Another hint
If two remainders are the same, the digits that follow are the same. And what if the digits that follow are the same?
+++ Ours
There are only finitely many remainders, so $10^im$ and $10^jm$ leave the same one for some $i < j$. Then $n$ divides $10^im\,(10^{j-i} - 1)$. It has no divisor in common with $10^i$ or with $m$, so it divides $10^{j-i} - 1$. So there is a $k$ with $10^k$ leaving $1$. Take the smallest. After $k$ steps the remainder is that of $10^km$, which is the one at the beginning. So all digits repeat with the period $k$.

Could the digits have a shorter period $l$? The digits from a place on determine the remainder $r$ at this place, because $\frac rn$ is the number $0.\!\dots$ with just these digits. So after $l$ steps the remainder would be the first one again, and $n$ would divide $(10^l - 1)m$, and so $10^l - 1$. But $k$ was the smallest.

For $\frac16$ the argument fails, since $6$ and $10$ have the divisor $2$ in common. Multiplying by $10$ cannot be undone there.
:::

:::try rotate
For which $m$ does $\frac m{13}$ have the same ring of digits as $\frac1{13} = 0.076923\,076923\dots$? What must a prime $p$ satisfy so that *all* $\frac mp$ with $0 < m < p$ have the same ring, as for $7$?
+++ A hint
Which remainders does the walk from $1$ meet?
+++ Ours
The walk from $1$ meets the remainders $1, 10, 9, 12, 3, 4$ of the powers of $10$ on division by $13$. For these $m$ the digits of $\frac m{13}$ are those of $\frac1{13}$ from another place on. For the six others, $2, 7, 5, 11, 6, 8$, one gets the ring of $\frac2{13} = 0.153846\dots$

All $\frac mp$ have the same ring if and only if the powers of $10$ meet all remainders $1, \dots, p - 1$. So the period must have $p - 1$ digits. For $17$, $19$ and $23$ it is so. The digits of $\frac1{17}$ are $0588235294117647$. This number, with the zero in front, can be multiplied by anything from $1$ to $16$ and only goes round.
:::

:::try sizes
Let $p$ be a prime other than $2$ and $5$. Show that the length of the period of $\frac1p$ divides $p - 1$. Then find all primes for which it is $1, 2, 3, 4, 5$ or $6$.
+++ A hint
How long are the other rings?
+++ Another hint
If the period is $k$, then $p$ divides $10^k - 1 = 99\dots9$.
+++ Ours
A walk that begins at $m$ meets the remainders of $m$ times the powers of $10$. So all rings have the same length $k$. Together they contain each of the $p - 1$ remainders once. So $k$ divides $p - 1$.

The numbers $9$, $99$, $999$, $9999$, $99999$, $999999$ have the prime factors
$$\begin{gathered} 3; \quad 3, 11; \quad 3, 37; \\ 3, 11, 101; \quad 3, 41, 271; \\ 3, 7, 11, 13, 37 . \end{gathered}$$
In each list the new ones have the period in question: $3$ has the period $1$, $11$ has $2$, $37$ has $3$, $101$ has $4$, $41$ and $271$ have $5$, and $7$ and $13$ have $6$. There are no others, for only finitely many primes divide $10^k - 1$.
:::

What happened here with $10$ happens with each element $x$ of a finite group. Its powers come back to $1$ after $k$ steps, and before that they are all different. And $k$ divides the number of all elements.

:::read R:dev.grp.foundations.order-divides-group-order.circles | Why does the order of an element divide the order of a finite group?
The rings of the remainders, for every finite group.
:::

# Halfway
@ What does an element know after half its time?

Cut $142857$ in the middle and add: $142 + 857 = 999$. The same with $\frac1{13}$: $076 + 923 = 999$. With $\frac1{17}$: $05882352 + 94117647 = 99999999$. In 1836 E. Midy, in Nantes, [wrote about it](https://en.wikipedia.org/wiki/Midy%27s_theorem).

:::law Two halves
Let $p$ be a prime other than $2$ and $5$, let $0 < m < p$, and let the period of $\frac mp$ have an even number $2k$ of digits. Then the first half and the second half of the period, read as numbers with $k$ digits, add up to $99\dots9$ with $k$ nines.
:::

:::try halves
Prove it. First find out what remainder $10^k$ leaves on division by $p$.
+++ A hint
Its square leaves $1$, but it does not leave $1$ itself.
+++ Another hint
So $10^k$ leaves $-1$, and $\frac{(10^k + 1)m}p$ is a whole number. Write $\frac mp = \frac{A \cdot 10^k + B}{10^{2k} - 1}$, where $A$ and $B$ are the two halves.
+++ Ours
Let $x = 10^k$. Then $p$ divides $x^2 - 1 = (x - 1)(x + 1)$, but not $x - 1$, as the period is not $k$. Since $p$ is a prime, it divides $x + 1$.

The number with the period $AB$ is $\frac mp = \frac{Ax + B}{x^2 - 1}$. Multiply by $x + 1$:
$$\frac{(x + 1)m}p = \frac{Ax + B}{x - 1} = A + \frac{A + B}{x - 1} .$$
The left side is a whole number. So $A + B$ is a multiple of $x - 1$, the number with $k$ nines. It is not $0$, and it is smaller than $2(x - 1)$, because $A$ and $B$ do not both consist of nines, as $\frac mp$ is less than $1$. So $A + B = x - 1$.
:::

So the nines come from an element with $x^2 = 1$ that is not $1$. *Modulo a prime there is only one such element, and it is $-1$.*

:::try twentyone
$\frac1{21} = 0.047619\,047619\dots$ has a period of six digits, but $047 + 619 = 666$. What went wrong, and why six hundred and sixty-six?
+++ A hint
What does $10^3$ leave on division by $21$? And its square?
+++ Ours
$1000 = 47 \cdot 21 + 13$. And $13^2 = 169 = 8 \cdot 21 + 1$. So $13$ is an element whose square is $1$, and it is neither $1$ nor $-1$. That can happen because $21$ is not a prime: $21$ divides $(13 - 1)(13 + 1) = 12 \cdot 14$ without dividing one of the factors.

As in the proof, $\frac{A + B}{999} = \frac{1001}{21} - A = \frac{143}3 - 47 = \frac23$. So $A + B$ is two thirds of $999$.
:::

:::try thirds
Cut $142857$ into three pieces: $14 + 28 + 57 = 99$. For $\frac37 = 0.428571\dots$ one gets $42 + 85 + 71 = 198$. Is there a law?
+++ A hint
Now $x = 10^k$ satisfies $x^3 = 1$, but not $x = 1$.
+++ Ours
Let the period of $\frac mp$ have $3k$ digits, $p$ a prime, and let $A$, $B$, $C$ be the thirds. With $x = 10^k$ the prime $p$ divides $x^3 - 1 = (x - 1)(x^2 + x + 1)$ and not $x - 1$. So it divides $x^2 + x + 1$, and
$$\frac{(x^2 + x + 1)m}p = \frac{Ax^2 + Bx + C}{x - 1} = A(x + 1) + B + \frac{A + B + C}{x - 1}$$
is a whole number. So the sum of the thirds is a multiple of $99\dots9$, more than $0$ times and less than $3$ times. It is $99\dots9$ or twice this. Both happen, as $\frac17$ and $\frac37$ show.
:::

# How large must a divisor be?
@ Can one find a factor by knowing an order?

Is $2^{11} - 1 = 2047$ a prime? One would try $3, 5, 7, 11, 13, \dots$ up to $45$. But most of these trials are a waste.

Suppose a prime $q$ divides $2^{11} - 1$. Then $2^{11}$ leaves $1$ on division by $q$. So the order of $2$ modulo $q$ divides $11$. It is not $1$. So it is $11$. And the order divides $q - 1$.

:::law Factors come in steps
Let $p$ be a prime. Every prime $q$ that divides $2^p - 1$ leaves the remainder $1$ on division by $p$.
:::

So for $p = 11$ one tries only $23, 67, 89, \dots$, the primes of the form $22k + 1$ (they are odd as well). The first trial succeeds: $2047 = 23 \cdot 89$.

:::piece factor
:::

*Choose an exponent and go on to the next candidate.* For $2^{13} - 1$ two trials are enough to know that it is a prime.

:::try thirteen
Check this by hand: which two? And how many divisions does one need for $2^{17} - 1 = 131071$?
+++ A hint
If a number is not a prime, it has a prime factor that is not larger than its square root.
+++ Ours
$2^{13} - 1 = 8191$, and its square root is a little more than $90$. The numbers $26k + 1$ up to $90$ are $27, 53$ and $79$, and $27$ is not a prime. Neither $53$ nor $79$ divides $8191$. So it is a prime.

The square root of $131071$ is a little more than $362$. The primes $34k + 1$ up to there are $103, 137, 239$ and $307$. None of them divides it. So four divisions show that $131071$ is a prime.
:::

:::try sixhundred
Pierre de Fermat believed that all numbers $2^{2^n} + 1$ are primes. The first five are: $3, 5, 17, 257, 65537$. Show that a prime factor of $2^{32} + 1$ has the form $64k + 1$. Which is the first that divides it?
+++ A hint
What is the order of $2$ modulo such a prime?
+++ Another hint
$2^{32}$ leaves $-1$, so $2^{64}$ leaves $1$. The order divides $64$ but not $32$.
+++ Ours
The order of $2$ divides $64$. If it were smaller than $64$, it would divide $32$, and $2^{32}$ would leave $1$ and not $-1$. (The two are different, as the prime is odd.) So the order is $64$, and $64$ divides $q - 1$.

The primes of the form $64k + 1$ are $193, 257, 449, 577, 641, \dots$ The fifth of them divides:
$$2^{32} + 1 = 4294967297 = 641 \cdot 6700417 .$$
Leonhard Euler found this factor in 1732. Whoever knows the order $64$ needs five trials.
:::

*The order knows something about the modulus, before one knows the modulus.* A number that is hidden in $2^p - 1$ has to have room for a ring of the length $p$.

## Does every length occur?

Among the decimals we met periods of $1, 2, 3, 4, 5$ and $6$ digits, each with its own primes. Does it go on like this? Is there a prime for which the period has exactly $12$ digits, or $1000$?

One would have to find a prime that divides $10^{1000} - 1$ and none of the smaller numbers $10^d - 1$. But perhaps all prime factors were used up before. With $2$ in place of $10$ this does happen: $2^6 - 1 = 63 = 3 \cdot 3 \cdot 7$, and $3$ divides $2^2 - 1$, and $7$ divides $2^3 - 1$. So there is no odd prime for which the order of $2$ is $6$.

:::law Every length
For every $k \ge 1$ there is a prime $q$ such that the period of $\frac1q$ has exactly $k$ digits.
:::

The idea is to divide out all that was there before. What is left must be large, and the old primes can account for only a small part of it.

:::try oldprimes
Let $q$ be a prime other than $2$ and $5$, and let $d$ be the order of $10$ modulo $q$. Let $q$ divide $10^d - 1$ exactly $v$ times. How often does it divide $10^{dm} - 1$?
+++ A hint
Put $x = 10^d$, so $x$ leaves $1$. Split off $x - 1$ from $x^m - 1$. What does the other factor leave on division by $q$?
+++ Another hint
If $q$ does not divide $m$, the other factor is not divisible by $q$. So it is enough to understand $m = q$. Write $x = 1 + qt$.
+++ Ours
If $q$ divides $m$ exactly $w$ times, the answer is $v + w$.

Put $x = 10^d$. Then $x^m - 1 = (x - 1)(1 + x + \dots + x^{m-1})$. As $x$ leaves $1$, the second factor leaves the same remainder as $m$. So if $q$ does not divide $m$, nothing is added.

Let $m = q$ and $x = 1 + qt$. Up to multiples of $q^2$ one has $x^i = 1 + iqt$. So the second factor is
$$q + qt\,(0 + 1 + \dots + (q - 1)) = q + q^2t \cdot \tfrac{q - 1}2$$
up to multiples of $q^2$. As $q$ is odd, this is $q$ up to multiples of $q^2$. So exactly one factor $q$ is added. For general $m$ one takes these steps one after the other, once for each factor $q$ of $m$, and at the end one step with a number that $q$ does not divide.
:::

:::try everylength
Prove the law. For $k = 6$ look at
$$P = \frac{(10^6 - 1)(10^1 - 1)}{(10^3 - 1)(10^2 - 1)} = 91 = 7 \cdot 13 .$$
+++ A hint
For general $k$ take the numbers $10^{k/s} - 1$, where $s$ is a product of different primes that divide $k$. They stand above the line if $s$ has an even number of prime factors, and below if it has an odd number. How often does an old prime divide the fraction $P$?
+++ Another hint
Let the order of $10$ modulo $q$ be $d = \frac ke$ with $e > 1$. Choose a prime $r$ that divides $e$, and put the numbers for $s$ and for $rs$ together in pairs.
+++ Ours
For $k = 1$ take $q = 3$. Let $k \ge 2$, and let $P$ be the fraction of the hint. For a prime $q$ that does not divide $10^k - 1$ nothing happens in $P$. Suppose that $q$ divides it, but that the order of $10$ modulo $q$ is $d = \frac ke$ with $e > 1$.

*An old prime divides $P$ at most once.* Only the numbers with $s$ a divisor of $e$ are divisible by $q$, and there $\frac ks = d \cdot \frac es$. Choose a prime $r$ that divides $e$, different from $q$ if that is possible. Pair $s$ with $rs$, where $s$ is not divisible by $r$. One of the two numbers is above the line and one below. If $r \neq q$, both contain $q$ equally often, by what we found before. So $q$ cancels completely. If only $r = q$ is possible, then $e$ is a power of $q$. There is only the pair $s = 1$ and $s = q$, and $q$ remains exactly once.

*And only one old prime can remain.* In that case $k = d\,q^j$ with $j \ge 1$. As $d$ divides $q - 1$, all prime factors of $d$ are smaller than $q$. So $q$ is the largest prime factor of $k$.

*But $P$ is large.* Put $10^{k/s} - 1 = 10^{k/s}\,(1 - 10^{-k/s})$. The powers of ten in $P$ give $10^f$, where
$$f = k\left(1 - \tfrac1{r_1}\right)\left(1 - \tfrac1{r_2}\right) \cdots$$
with the different prime factors $r_1, r_2, \dots$ of $k$. If $q$ is one of them, then $f \ge q - 1$: for $\frac k{r_1r_2 \cdots} \ge 1$, and $f$ is this number times all the $r_i - 1$. The brackets below the line make $P$ only larger. Those above are different numbers $1 - 10^{-m}$, and their product is at least
$$1 - \tfrac1{10} - \tfrac1{100} - \dots = \tfrac89 .$$
So $P \ge \frac89 \cdot 10^f$. As $f \ge 1$, this is more than $1$. And if an old prime $q$ remains, it is at least $\frac89 \cdot 10^{q-1}$, which is more than $q$.

So $P$ is a number larger than $1$ and different from its possible old factor. It is a whole number, for no prime is left below the line: old primes occur $0$ times or once, and new ones divide only $10^k - 1$ itself, which is above. So $P$ has a new prime factor $q$. For it the order of $10$ is $k$.
:::

For most lengths several primes share the work. For $19$ there is just one. The number $1111111111111111111$ with nineteen ones is itself a prime, and no other prime has the period $19$.

With $2$ in place of $10$ the same proof fails only where $P$ is small. Every length occurs for the powers of $2$, except $1$ and $6$. [A. S. Bang](https://en.wikipedia.org/wiki/Zsigmondy%27s_theorem) showed this in 1886, and in 1892 Karl Zsigmondy proved the like for the differences $a^n - b^n$.

# Too long for a small group
@ Can one element prove that a number is prime?

Turn the thought round. If an element has a very large order, its group must be large.

Let $n$ be a number of which we want to know whether it is a prime. The remainders that have no divisor in common with $n$ form a group under multiplication. If $n$ is a prime, there are $n - 1$ of them. If not, there are fewer, since a proper divisor of $n$ is missing.

:::law One long element
Let $n \ge 2$. If there is a remainder modulo $n$ whose order is $n - 1$, then $n$ is a prime.
:::

*Proof.* The powers of the element are $n - 1$ different remainders, and all have an inverse. So every remainder other than $0$ has one, and $n$ has no divisor between $1$ and $n$. $\square$

One need not write down all powers to see that an order is $n - 1$. Let $a^{n-1}$ leave $1$. Then the order divides $n - 1$. If it is smaller, it divides one of the numbers $\frac{n-1}r$, where $r$ is a prime factor of $n - 1$. So one checks these few powers.

:::try twofiveseven
Show with the element $3$ that $257$ is a prime. How many multiplications do you need?
+++ A hint
$256 = 2^8$ has only the prime factor $2$. So what has to be checked?
+++ Another hint
Square again and again: $3, 9, 81, \dots$
+++ Ours
One has to show that $3^{256}$ leaves $1$ and $3^{128}$ does not. Squaring gives, modulo $257$,
$$3, \ 9, \ 81, \ 136, \ 249, \ 64, \ 241, \ 256 .$$
These are $3^1, 3^2, 3^4, \dots, 3^{128}$. The last is $-1$. So $3^{128}$ is not $1$, and $3^{256}$ is. The order is $256$, and $257$ is a prime. Seven squarings are enough, and one that needs no calculation.
:::

For $65537$ it takes sixteen squarings. One can write such a proof on a small sheet, and whoever reads it can check it quickly: the number $a$, the prime factors of $n - 1$, and for each of these again a sheet. Vaughan Pratt pointed out in 1975 that in this way *every* prime has a short proof.

## Lucas and Lehmer

For $n = 2^p - 1$ it is not $n - 1$ but $n + 1$ that has a simple form. It is $2^p$. So one needs another group, with room for an element of the order $n + 1$. Édouard Lucas and Derrick Henry Lehmer found it.

Calculate a list of numbers: begin with $s_1 = 4$, and let $s_{k+1} = s_k^2 - 2$. So $4, 14, 194, 37634, \dots$

:::law Lucas and Lehmer
Let $p$ be an odd prime and $M = 2^p - 1$. Then $M$ is a prime if and only if $M$ divides $s_{p-1}$.
:::

:::piece lehmer
:::

*Choose $p$ and calculate.* One keeps only remainders modulo $M$. If the list arrives at $0$ in the step $p - 1$, then $M$ is a prime. For $p = 11$ it misses.

Where does the $4$ come from, and why the $2$? Calculate with numbers $a + b\sqrt3$, where $a$ and $b$ are whole. Let $w = 2 + \sqrt3$ and $w' = 2 - \sqrt3$. Then $ww' = 4 - 3 = 1$ and $w + w' = 4$. Squaring gives $w^2 + w'^2 = 4^2 - 2$, and so on:
$$s_k = w^{2^{k-1}} + w'^{2^{k-1}} .$$

:::try large
Let $M$ divide $s_{p-1}$. Show that $M$ is a prime. Suppose it is not, let $q$ be its smallest prime factor, and calculate with $a$ and $b$ modulo $q$.
+++ A hint
How many numbers $a + b\sqrt3$ are there modulo $q$? What is the order of $w$ among them?
+++ Another hint
From $s_{p-1} = 0$ follows $w^{2^{p-2}} = -w'^{2^{p-2}}$. Multiply by $w^{2^{p-2}}$.
+++ Ours
We calculate with pairs $a + b\sqrt3$, where $a$ and $b$ are remainders modulo $q$ and $\sqrt3 \cdot \sqrt3 = 3$. There are $q^2$ of them.

As $q$ divides $M$, it divides $s_{p-1}$. So $w^{2^{p-2}} = -w'^{2^{p-2}}$, and after multiplying by $w^{2^{p-2}}$ we have $w^{2^{p-1}} = -1$. So $w^{2^p} = 1$, and the order of $w$ divides $2^p$, but not $2^{p-1}$, because $q$ is odd and so $-1 \neq 1$. So the order is exactly $2^p$.

The powers of $w$ are therefore $2^p$ different pairs, and $0$ is not among them. So $2^p \le q^2 - 1$. But $q$ is the smallest prime factor of $M$ and $M$ is not a prime, so $q^2 \le M = 2^p - 1$. That does not fit. *The element is too long for so small a world.*
:::

:::try converse
Now let $M = 2^p - 1$ be a prime, $p$ odd. Show that $M$ divides $s_{p-1}$. You may use that for a prime $M$ an element $c \ne 0$ is a square modulo $M$ if and only if $c^{(M-1)/2} = 1$, and that otherwise this power is $-1$.
+++ A hint
Show first that $2$ is a square modulo $M$ and $3$ is not. For $3$ look at $-1$ and $-3$.
+++ Another hint
Calculate $(1 + \sqrt3)^{M+1}$ in two ways. Notice that $(1 + \sqrt3)^2 = 2w$.
+++ Ours
*Two.* $2^{p+1} = 2 \cdot 2^p$ leaves $2$, and $p + 1$ is even. So $2$ is a square.

*Three.* $M$ leaves $3$ on division by $4$, so $(-1)^{(M-1)/2} = -1$, and $-1$ is not a square. $M$ leaves $1$ on division by $3$, because $p$ is odd. So there is an element $x \ne 1$ with $x^3 = 1$. (Not every element $c \neq 0$ satisfies $c^{(M-1)/3} = 1$, for an equation of this degree has at most that many solutions. Take $x = c^{(M-1)/3}$ for another $c$.) Then $x^2 + x + 1 = 0$ and $(2x + 1)^2 = 4x^2 + 4x + 1 = -3$. So $-3$ is a square. If $3$ were one too, so would be $-1$. So $3$ is not a square, and $3^{(M-1)/2} = -1$.

*The calculation*, modulo $M$. Raising a sum to the power $M$ may be done term by term, since $M$ is a prime and divides all the binomial numbers in between. So
$$(1 + \sqrt3)^M = 1 + 3^{(M-1)/2}\sqrt3 = 1 - \sqrt3, \qquad (1 + \sqrt3)^{M+1} = (1 - \sqrt3)(1 + \sqrt3) = -2 .$$
On the other side this is $(2w)^{(M+1)/2} = 2 \cdot 2^{(M-1)/2}\,w^{(M+1)/2} = 2\,w^{2^{p-1}}$. So $w^{2^{p-1}} = -1$. Multiply by $w'^{2^{p-2}}$: this gives $w^{2^{p-2}} = -w'^{2^{p-2}}$, and so $s_{p-1} = 0$.
:::

So for a number with millions of digits one calculates one list and looks whether it ends at $0$. The largest known primes were found by looking for this. The record that we found named in December 2026 is $2^{136279841} - 1$, a number with $41\,024\,320$ digits, [announced in October 2024](https://www.mersenne.org/primes/?press=M136279841).

:::answer 1
**What does the order of one element know?** Has your answer changed? You have used an order to find factors, and to exclude that there are any.
:::

# A picture comes back
@ How long does a shuffled picture take to return?

A square picture is made of $N$ times $N$ points. Every point with the coordinates $x, y$ is carried to
$$(2x + y, \ x + y),$$
where one takes the remainders on division by $N$. This stretches the picture, and what sticks out is pushed in again from the other side. Vladimir Arnold drew it with the head of a cat.

:::piece cat
:::

*Do one step, and another.* Soon the picture is dust. Go on.

:::try undo
Why must the picture come back? And why does it come back *itself*, at the beginning, and not only some later state?
+++ A hint
How many pictures can be made from these points? And can the step be undone?
+++ Ours
There are only finitely many ways to arrange $N^2$ points. So two of the states are the same, say after $i$ and after $j$ steps, with $i < j$. The step can be undone: from $u = 2x + y$ and $v = x + y$ one gets $x = u - v$ and $y = 2v - u$. Undo $i$ steps in both states. So after $j - i$ steps the picture is what it was at the beginning.
:::

Not one of the points has to wait longer than the whole picture. Each has its own ring. The picture is back when all rings have closed, so after the least common multiple of their lengths.

The same holds for every puzzle that one can turn back. Take a solved cube of the kind that Ernő Rubik invented, choose any row of turns, and repeat it. Sooner or later the cube is solved again, without a thought. How long can it take? The cube has more than $4 \cdot 10^{19}$ states. But the largest order of an element of its group is [only $1260$](https://en.wikipedia.org/wiki/Rubik%27s_Cube_group). So no row of turns, however cunning, leads through more than $1260$ states between its repetitions before it comes home.

:::try fibonacci
Write the numbers $0, 1, 1, 2, 3, 5, 8, 13, \dots$, each the sum of the two before, and keep only their last digits. After how many steps do they repeat? Show that this is twice the time of the cat with $N = 10$.
+++ A hint
A pair of neighbours $(a, b)$ becomes $(b, a + b)$. Do this twice.
+++ Another hint
Write the step for the pair in the order $(b, a)$: it goes to $(a + b, b)$. When is the number of steps after which everything is back an even number? Look at $ad - bc$ for the table of the step.
+++ Ours
In the order (later, earlier) the pair $(x, y)$ goes to $(x + y, x)$. Twice this gives $(2x + y, x + y)$. *Two Fibonacci steps are one step of the cat.*

Let $\pi$ be the number of steps after which the Fibonacci step has brought *all* pairs back. The pair $(1, 0)$ alone decides it. For if it is back, so is the pair $(1, 1)$ that follows it, and all other pairs are made from these two by multiples and sums. The table of the step has the rows $1, 1$ and $1, 0$, and its $ad - bc$ is $-1$. After $\pi$ steps it is $(-1)^\pi$, and it must be $1$ modulo $N$. For $N > 2$ this means that $\pi$ is even. So the cat needs exactly $\frac\pi2$ steps.

For $N = 10$ the last digits repeat after $60$ steps: modulo $2$ after $3$, modulo $5$ after $20$. So the cat needs $30$.
:::

Freeman Dyson and Harold Falk showed in 1992 that it never takes more than $3N$ steps. With $150$ times $150$ points it is $300$. With $74$ times $74$ it is $114$. And after $57$ steps, exactly in the middle, [something odd happens](https://en.wikipedia.org/wiki/Arnold%27s_cat_map): the picture appears upside down.

:::try upside
Explain this for a prime $N$: if the picture is back after $2k$ steps and not earlier, then after $k$ steps each point $(x, y)$ is at $(-x, -y)$.
+++ A hint
Remember the two halves of $142857$. Let $B$ be the table for $k$ steps. Then $B^2 = 1$, but $B \neq 1$.
+++ Another hint
Every table $B$ with the rows $a, b$ and $c, d$ satisfies $B^2 - (a + d)B + (ad - bc) = 0$. What is $ad - bc$ here?
+++ Ours
For one step $ad - bc = 2 \cdot 1 - 1 \cdot 1 = 1$, and this number is multiplied when steps follow each other. So for $B$ it is $1$ too. With $s = a + d$ we have $B^2 - sB + 1 = 0$, so $sB = 2$, where $2$ stands for the table that doubles everything.

For $N = 2$ the picture is back after $3$ steps, an odd number. So $N$ is an odd prime. Then $s \neq 0$, and $B$ multiplies everything by the same number $t = \frac2s$. From $ad - bc = 1$ follows $t^2 = 1$. So $t = 1$ or $t = -1$, as $N$ is a prime. The first is excluded. So $B$ sends $(x, y)$ to $(-x, -y)$.
:::

It is the same reason that made the nines. Halfway stands an element whose square is $1$, and in a world without strange roots of $1$ it is $-1$. ($74 = 2 \cdot 37$ is not a prime. But there the two parts happen to agree: modulo $2$ there is no difference between $1$ and $-1$.)

# Rules that return
@ Which rules bring every row of numbers back?

Choose two whole numbers and go on by the rule: *the next number is the last one minus the one before.* From $2, 5$ one gets
$$2, \ 5, \ 3, \ -2, \ -5, \ -3, \ 2, \ 5, \ \dots$$
After six steps the row is back. Try other numbers. It is always six.

:::piece rules
:::

*Choose another rule, and other numbers to begin with.* Some rules bring every row back. Others drive the numbers away for ever. Nothing in the rules seems to say which is which.

Here there are infinitely many states, all pairs of whole numbers. So nothing forces the row to return. If it does, that is something to be explained.

:::try whichk
Let $k$ be a whole number and take the rule $x_{n+1} = kx_n - x_{n-1}$. For which $k$ does every row come back? After how many steps?
+++ A hint
Try $k = 0, 1, -1$ by hand. Then look at the row that begins with $0, 1$ for larger $k$.
+++ Another hint
If $|k| \ge 2$ and the sizes of the numbers grow once, do they go on growing?
+++ Ours
For $k = 0$: $x, y, -x, -y, x, y$. That is four steps. For $k = 1$: $x, y, y - x, -x, -y, x - y, x, y$. Six steps. For $k = -1$: $x, y, -x - y, x, y$. Three steps.

Let $|k| \ge 2$. If $|x_n| > |x_{n-1}|$, then
$$|x_{n+1}| \ge |k|\,|x_n| - |x_{n-1}| \ge 2|x_n| - |x_{n-1}| > |x_n| .$$
So a row that has begun to grow grows for ever. The row $0, 1$ begins like this. So exactly for $k = -1, 0, 1$ do all rows return, after $3$, $4$ and $6$ steps.
:::

One sees no five. It is not only that we have not found it.

:::law Three, four, six
Let a step carry pairs of whole numbers $(x, y)$ to $(ax + by, cx + dy)$ with whole numbers $a, b, c, d$, and suppose that it can be repeated until every pair is back. Then this happens after $1$, $2$, $3$, $4$ or $6$ steps for the first time.
:::

:::try nofive
Prove it. Use $B^2 = sB - D$, where $B$ is the step, $s = a + d$ and $D = ad - bc$.
+++ A hint
$D$ is multiplied when steps follow each other. Which whole numbers $D$ can come back to $1$?
+++ Another hint
For $D = 1$ the powers of $B$ are calculated by the rule $x_{n+1} = sx_n - x_{n-1}$: one has $B^n = f_nB - f_{n-1}$ with $f_0 = 0$ and $f_1 = 1$.
+++ Ours
Some power of $D$ is $1$, so $D = 1$ or $D = -1$.

*Let $D = 1$.* From $B^2 = sB - 1$ follows $B^n = f_nB - f_{n-1}$ with $f_{n+1} = sf_n - f_{n-1}$, step by step. If $|s| \ge 2$, the numbers $f_n$ grow in size for ever, as we have seen. If $B^n = 1$ for some $n \ge 1$, then $f_nB$ only multiplies everything by a number. As $f_n \neq 0$, so does $B$, and it multiplies by a whole number $t$ with $t^2 = D = 1$. So $B = 1$ or $B = -1$, and the time is $1$ or $2$. If $s$ is $-1$, $0$ or $1$, then the $f_n$ come back, so $B$ does, and the time divides $3$, $4$ or $6$.

*Let $D = -1$.* Then $B^2$ also comes back. Its $D$ is $1$, and as $B^2 = sB + 1$, its sum on the diagonal is $s \cdot s + 2$. This is at least $2$. By the first part $B^2$ is then $1$ or $-1$, and $-1$ has the sum $-2$. So $B^2 = 1$.
:::

For a five one needs more room. The rule "the next number is minus the sum of the last four" brings every row back after five steps, for the sum of five neighbours is always $0$. But here a state consists of *four* numbers.

## Bent rules

The law speaks of steps that only multiply and add. Other rules are not bound by it.

:::try lyness
Begin with two positive numbers, and take the rule $x_{n+1} = \dfrac{1 + x_n}{x_{n-1}}$. What happens?
+++ Ours
Let the row begin with $x, y$. The next numbers are
$$\frac{1 + y}x, \ \ \frac{1 + x + y}{xy}, \ \ \frac{1 + x}y, \ \ x, \ \ y .$$
For the second of these: $1 + \frac{1 + y}x = \frac{1 + x + y}x$, divided by $y$. For the third: $1 + \frac{1 + x + y}{xy} = \frac{(1 + x)(1 + y)}{xy}$, divided by $\frac{1 + y}x$. And then $\frac{1 + x + y}y$ divided by $\frac{1 + x + y}{xy}$ is $x$. After *five* steps the row is back.
:::

:::try nine
Take the rule $x_{n+1} = |x_n| - x_{n-1}$, where $|x|$ is the size of $x$ without its sign. Show that every row is back after nine steps.
+++ A hint
Try some rows first. Then begin at a place where two neighbours $x, y$ satisfy $0 \le x \le y$, and distinguish whether $2x \ge y$.
+++ Another hint
Why are there two neighbours that are not negative? Look at $x_{n+1} + x_{n-1} = |x_n|$. And notice that the rule reads the same from right to left.
+++ Ours
*Two neighbours that are not negative.* The rule can be run backwards too, so the row goes on in both directions. As $x_{n+1} + x_{n-1} = |x_n| \ge 0$, each number has at least one neighbour that is not negative. So take a number that is not negative, and a neighbour of this kind. By reading from right to left, if need be, we may call them $x, y$ with $0 \le x \le y$.

*If $2x \ge y$*, the row goes on
$$x, \ y, \ y - x, \ -x, \ 2x - y, \ 3x - y, \ x, \ y - 2x, \ x - y, \ x, \ y .$$

*If $2x < y$*, it goes on
$$x, \ y, \ y - x, \ -x, \ 2x - y, \ y - x, \ 2y - 3x, \ y - 2x, \ x - y, \ x, \ y .$$
In both cases the tenth and the eleventh number are $x$ and $y$ again. So all is back after nine steps.
:::

Such a rule is a shuffle of infinitely many states in which all rings are short. The order of this one element is $9$. Its state consists of two numbers, and it steps over the law because it folds the plane along a line.

# Two elements
@ Do the orders of $a$ and $b$ say anything about $ab$?

If $a$ and $b$ commute, the order of $ab$ is not entirely free. It divides the least common multiple of the two orders. What if they do not commute?

Here is a warning. Two mirrors stand at an angle. Each reflection, done twice, is nothing. But one after the other they turn the plane by twice the angle between them. So two elements of order $2$ can have a product of any order, or one that never comes back.

But if *both* have the order $2$, the third order settles everything.

:::try mirrors
Let $a$ and $b$ have the order $2$, and let $ab$ have the order $n \ge 2$. How many elements has the group that they generate?
+++ A hint
Put $r = ab$. What is $ara$?
+++ Ours
Put $r = ab$. Then $b = ar$, so $a$ and $r$ generate the group. And $ara = a\,ab\,a = ba = r^{-1}$, because $(ab)(ba) = 1$. So $ra = ar^{-1}$, and in every product one can bring all $a$ to the left. So every element is $r^i$ or $ar^i$, with $n$ possibilities for each.

They are all different. If $ar^i = r^j$, then $a$ would be a power of $r$, and would commute with $r$. Then $r = ara = r^{-1}$, so $r^2 = 1$ and $n = 2$, and $a$ would be $r$, as it is not $1$. But then $b = ar = 1$, which is not so. So the group has exactly $2n$ elements. It is the group of the movements of a polygon with $n$ corners (for $n = 2$ of a rectangle).
:::

As soon as one of the orders is larger, this is over.

:::law Three orders, as you like
For any three whole numbers $k, m, n \ge 2$ there is a finite group with elements $a$ and $b$ so that $a$ has the order $k$, $b$ the order $m$ and $ab$ the order $n$.
:::

:::piece triple
:::

*Choose the three orders.* The piece finds two tables modulo a prime, and tests their powers.

Here is how it is done. Take tables with two rows $a, b$ and $c, d$ of remainders modulo a prime $p$ with $ad - bc = 1$. They form a group. And let us regard a table and its negative as the same thing. That still gives a finite group.

:::try trace
Let $u$ be a remainder modulo $p$ of the order $2m$, with $m \ge 2$. Show that every table with $ad - bc = 1$ and $a + d = u + u^{-1}$ has the order $m$ in this group.
+++ A hint
Its square is $B^2 = sB - 1$, with $s = u + u^{-1}$. What do $B - u$ and $B - u^{-1}$ do, one after the other?
+++ Another hint
One gets $B^j = \frac{u^j - u^{-j}}{u - u^{-1}}B - \frac{u^{j-1} - u^{-(j-1)}}{u - u^{-1}}$. For which $j$ is this $1$ or $-1$?
+++ Ours
As $m \ge 2$, the order of $u$ is at least $4$, so $u^2 \neq 1$ and $u \neq u^{-1}$. Put $f_j = \frac{u^j - u^{-j}}{u - u^{-1}}$. Then $f_0 = 0$, $f_1 = 1$ and $f_{j+1} = sf_j - f_{j-1}$, as one checks by multiplying out. From $B^2 = sB - 1$ one gets step by step $B^j = f_jB - f_{j-1}$: indeed $B(f_jB - f_{j-1}) = f_j(sB - 1) - f_{j-1}B = f_{j+1}B - f_j$.

If $f_j = 0$, then $u^{2j} = 1$, so $m$ divides $j$. For $j = m$ we have $u^m = -1$, because its square is $1$ and it is not $1$. So $f_m = 0$, and $f_{m-1} = \frac{-u^{-1} + u}{u - u^{-1}} = 1$. So $B^m = -1$, which counts as $1$.

If $f_j \neq 0$ and $B^j$ were $1$ or $-1$, then $B$ would only multiply everything by one number $t$. Then $t^2 = 1$ and $2t = u + u^{-1}$, so $u + u^{-1} = \pm2$ and $(u \mp 1)^2 = 0$. But $u$ is neither $1$ nor $-1$. So $m$ is the order.
:::

:::try choose
Now find $a$, $b$ and $ab$ with the orders $k$, $m$ and $n$. You may use that [there are primes](A:nt.primes.one-mod-n) that leave the remainder $1$ on division by a given number, and that for a prime $p$ there is an element of the order $d$ for each divisor $d$ of $p - 1$.
+++ A hint
Let $u$, $v$, $w$ have the orders $2k$, $2m$, $2n$ modulo $p$. Try
$$a = \begin{pmatrix} u & 1 \\ 0 & u^{-1} \end{pmatrix}, \qquad b = \begin{pmatrix} v & 0 \\ t & v^{-1} \end{pmatrix} .$$
+++ Ours
Take a prime $p$ that leaves $1$ on division by $2kmn$. Then there are $u$, $v$, $w$ of the orders $2k$, $2m$, $2n$. The tables of the hint have $ad - bc = 1$ and the sums $u + u^{-1}$ and $v + v^{-1}$ on the diagonal. So they have the orders $k$ and $m$, whatever $t$ is. The product
$$ab = \begin{pmatrix} uv + t & v^{-1} \\ tu^{-1} & u^{-1}v^{-1} \end{pmatrix}$$
has the sum $uv + u^{-1}v^{-1} + t$ on the diagonal. Choose $t$ so that this is $w + w^{-1}$. Then $ab$ has the order $n$.
:::

So an order is a property of one element alone. Whoever knows the orders of $a$ and $b$ and nothing about how they stand to each other knows nothing about $ab$.

:::read R:dev.grp.foundations.order-of-commuting-product.two-orders | What is the order of a product of commuting elements?
Commuting elements are not free. But they are freer than one thinks.
:::

:::answer 2
**What does the order of one element know?** You have now seen something that it does not know. Say what it needs in addition.
:::

# Everything comes back
@ If every element returns, must the group be finite?

In a finite group every element has a finite order. Now the other way round. Let a group be generated by two elements, and let every element come back after a fixed number of steps, say $x^3 = 1$ for all $x$. Is the group finite?

William Burnside asked such questions in 1902. For $x^2 = 1$ the answer is quick. All elements commute, since $ab = (ab)^{-1} = b^{-1}a^{-1} = ba$. So there are only the four elements $1, a, b, ab$.

:::try cubes
Let $x^3 = 1$ for all elements $x$ of a group. Show that $x$ commutes with $yxy^{-1}$ for all $x$ and $y$.
+++ A hint
From $(xy)^3 = 1$ follows $xyx = y^{-1}x^{-1}y^{-1}$. The same holds with $y^{-1}$ instead of $y$.
+++ Another hint
Calculate $x \cdot yxy^{-1}$ and $yxy^{-1} \cdot x$ separately. Remember that $y^{-2} = y$.
+++ Ours
$$x \cdot yxy^{-1} = (xyx)y^{-1} = y^{-1}x^{-1}y^{-1}y^{-1} = y^{-1}x^{-1}y .$$
And $xy^{-1}x = yx^{-1}y$, so
$$yxy^{-1} \cdot x = y(xy^{-1}x) = y\,yx^{-1}y = y^{-1}x^{-1}y .$$
Both are the same.
:::

:::law Cubes
A group that is generated by two elements and in which $x^3 = 1$ for all $x$ has at most $27$ elements.
:::

:::try twentyseven
Prove it. Look at the three elements $a_0 = a$, $a_1 = bab^{-1}$ and $a_2 = b^2ab^{-2}$.
+++ A hint
They commute with each other. What do $a$ and $b$ do to them?
+++ Another hint
Use $(ab)^3 = 1$ to express one of the three by the other two.
+++ Ours
By the last task $a_0$ commutes with $a_1$ and with $a_2$ (take $y = b$ and $y = b^2$). And $a_1$ commutes with $a_2 = ba_1b^{-1}$. So the products $a_0^ia_1^ja_2^k$ form a subgroup $N$.

Moving by $b$, that is $x \mapsto bxb^{-1}$, sends $a_0$ to $a_1$, $a_1$ to $a_2$, and $a_2$ to $b^3ab^{-3} = a$. So $bN = Nb$. Hence the elements $nb^j$ with $n$ in $N$ are closed under products and contain $a$ and $b$. So every element has this form.

Now $1 = (ab)^3 = a \cdot bab^{-1} \cdot b^2ab^{-2} \cdot b^3 = a_0a_1a_2$. So $a_2$ is made from $a_0$ and $a_1$. The subgroup $N$ has at most $9$ elements, and the group at most $9 \cdot 3 = 27$.
:::

There is such a group with exactly $27$ elements. It consists of the tables with three rows
$$\begin{pmatrix} 1 & x & z \\ 0 & 1 & y \\ 0 & 0 & 1 \end{pmatrix}$$
of remainders modulo $3$. So $27$ is the exact bound.

It goes on like this for $x^4 = 1$ and $x^6 = 1$: the groups are finite, as long as they have finitely many generators. This took until 1940 and 1957. For $x^5 = 1$ nobody knows it, even with two generators. And for large odd exponents it is *false*. Pyotr Novikov and Sergei Adian proved in 1968 that there are infinite groups with finitely many generators in which $x^n = 1$ holds for all $x$, [for each odd $n$ from a certain bound on](https://en.wikipedia.org/wiki/Burnside_problem).

:::try roots
Without the word "finitely many generators" the question is easy. Find an infinite group in which all elements commute and each of them comes back. Then show: if all elements commute, each comes back, and finitely many generate the group, then it is finite.
+++ A hint
For the first, look at fractions on a clock of one hour.
+++ Ours
Take all fractions $\frac mn$ from $0$ on and below $1$, and add them on a clock on which $1$ is again $0$. There are infinitely many, and $\frac mn$ is back after at most $n$ steps.

If $g_1, \dots, g_k$ generate the group, have the orders $n_1, \dots, n_k$ and commute, then every element can be written as $g_1^{i_1} \cdots g_k^{i_k}$ with $0 \le i_j < n_j$. So there are at most $n_1n_2 \cdots n_k$ elements.
:::

## A machine with four switches

If one allows that the elements come back after *different* times, there is an infinite group that one can describe in a few lines. Rostislav Grigorchuk found it in 1980. Its elements work on rows of zeros and ones.

*Switch $a$* flips the first digit.

*The switches $b$, $c$ and $d$* go along the row to the first $0$ and count the ones before it. Then they flip the digit *after* this $0$. But each of them sometimes does nothing: $d$ if the number of ones is divisible by $3$, $c$ if it leaves $1$, and $b$ if it leaves $2$.

:::piece switches
:::

*Write a word.* The piece repeats it until all rows of ten digits are back where they were.

:::try klein
Show that each of the four switches undoes itself, and that $b$ after $c$ is the same as $d$.
+++ A hint
The switches $b$, $c$, $d$ change only the digit after the first $0$. Does this change the number of ones before it?
+++ Ours
For $a$ it is clear. The other three do not touch the first $0$ nor the ones before it. So if one applies them again, they find the same number and flip the same digit back, or do nothing again.

Let the number of ones be given. If it is divisible by $3$, both $b$ and $c$ flip the digit, together they do nothing, and so does $d$. If it leaves $1$, only $b$ flips, and $d$ too. If it leaves $2$, only $c$ flips, and $d$ too. If there is no $0$ or no digit after it, all three do nothing.
:::

[Every word comes back](A:grp.amenable.grigorchuk) after a number of steps that is a power of $2$, on rows of any length, even infinite ones. And yet the four switches generate infinitely many different movements. No single element shows that the group is infinite.

# Your turn
@ How far does one element reach?

## Four problems

:::try tower
**A tower.** What are the last two digits of $7^{7^7}$? (The exponent is $7^7 = 823543$.)
+++ A hint
How long does it take until the powers of $7$ repeat their last two digits?
+++ Ours
$7^2 = 49$, $7^3 = 343$, $7^4 = 2401$. So modulo $100$ the order of $7$ is $4$, and only the remainder of the exponent modulo $4$ counts. As $7$ leaves $-1$, an odd power of $7$ leaves $-1$ too, that is $3$. So the last two digits are those of $7^3$: $43$.

The answer is the same for every higher tower of sevens.
:::

:::try ones
**Only ones.** Show that each whole number that has no divisor in common with $10$ but $1$ divides one of the numbers $1, 11, 111, 1111, \dots$ How many ones does one need for $7$, and how many for $9$?
+++ A hint
A number with $k$ ones is $\frac{10^k - 1}9$.
+++ Ours
Let $n$ be such a number. Then $9n$ has no divisor in common with $10$ either. So $10$ has some order $k$ modulo $9n$, and $9n$ divides $10^k - 1$. So $n$ divides $\frac{10^k - 1}9$.

For $7$ one needs $6$ ones: $111111 = 7 \cdot 15873$. For $9$ one needs the order of $10$ modulo $81$, which is $9$: a number is divisible by $9$ if its digits add up to a multiple of $9$.
:::

:::try sevenones
**Seven ones.** Factor $1111111$ by hand.
+++ A hint
Let $q$ be a prime factor. What is the order of $10$ modulo $q$?
+++ Another hint
The candidates are the primes of the form $14k + 1$.
+++ Ours
$q$ divides $10^7 - 1$, so the order of $10$ is $1$ or $7$. If it were $1$, then $q$ would divide $9$, so $q = 3$. But the seven ones have the digit sum $7$. So the order is $7$, and $7$ divides $q - 1$. As $q$ is odd, $q = 14k + 1$.

The primes of this form are $29, 43, 71, 113, 127, 197, 211, 239, \dots$ The eighth fits: $1111111 = 239 \cdot 4649$. And $4649$ is a prime: its square root is a little above $68$, and of the candidates only $29$ and $43$ lie below. Neither divides it.
:::

:::try sametime
**Nobody waits longest alone.** In a finite group in which all elements commute, let $m$ be the largest order that occurs. Show that $x^m = 1$ for *every* $x$. Find a group for which this is false.
+++ A hint
Suppose the order of $x$ does not divide $m$. Then some prime $r$ occurs in it with a higher power than in $m$.
+++ Another hint
From an element of order $m$ and from $x$ make two elements whose orders have no common divisor. What is the order of their product?
+++ Ours
Let $y$ have the order $m$ and let $x$ have an order that does not divide $m$. Then there is a prime $r$ so that $m = r^im'$, and the order of $x$ is $r^jn'$ with $j > i$, where $r$ divides neither $m'$ nor $n'$. The element $y^{r^i}$ has the order $m'$, and $x^{n'}$ has the order $r^j$. These have no common divisor.

Let $g$ and $h$ commute and have orders $s$ and $t$ without a common divisor. If $(gh)^l = 1$, then $g^l = h^{-l}$. The order of this element divides $s$ and $t$, so it is $1$. So $s$ and $t$ divide $l$, and hence $st$ does. So $gh$ has the order $st$.

So our product has the order $m'r^j > m$. That contradicts the choice of $m$.

Among the six shuffles of three cards the largest order is $3$. But an exchange of two cards, done three times, is not nothing.
:::

## Still open

*Primes.* Lucas and Lehmer decide for each $p$ whether $2^p - 1$ is a prime. By 2024 there were $52$ known cases. Nobody knows whether there are infinitely many. Nobody even knows whether infinitely many primes $p$ give a number that is *not* prime.

*Five.* Two elements generate a group in which $x^5 = 1$ for all $x$. Is it finite? If it is, one knows a good deal about it: the largest finite group of this kind has $5^{34}$ elements. But perhaps there is an infinite one. We found no answer in December 2026. In the same autumn a [manuscript](https://github.com/openai/math/blob/main/CONTENTS.md) (number 247 of a list published by OpenAI) announced an infinite group, given by finitely many generators and *finitely many rules*, in which every element has an order that is a power of $2$.

:::answer 3
**What does the order of one element know?** Give your answer for the last time. A good one says what one learns from it about the element, about the group, about a number, and what one does not learn.
:::

:::ours
**Our answer.** The order says after how many steps an element is back at $1$. So it says which powers are the same, and nothing else about the element taken alone. The digits of a fraction, the last digits of a row of numbers, a picture that is torn and mended: whenever a step can be undone and there are finitely many states, there is an order behind it. With infinitely many states it is a surprise if a step returns, and then the order is often small, because there is no room for a large one.

It knows something about the group, because the ring of the powers needs room. In a finite group the order divides the number of elements. So the order of $2$ tells how a hidden prime factor must look, and an order that is too large for a small world proves that there is no small factor.

Halfway it knows something more. There stands an element with $x^2 = 1$. If $1$ and $-1$ are the only ones of this kind, then halves add up to nines and pictures stand on their heads. If there are others, the modulus is not a prime.

It knows nothing about others. The orders of $a$ and $b$ leave the order of $ab$ entirely free, if one is not told how the two stand to each other. And even if one knows that all elements come back, one cannot conclude that there are only finitely many.
:::

:::found
- The period of the decimals of $\frac mn$ is the order of $10$ modulo $n$, if $n$ and $10$ have no common divisor but $1$
- For primes the two halves of an even period add up to nines, and three thirds to nines or twice nines
- The prime factors of $2^p - 1$ leave $1$ on division by $p$, and $641$ is the fifth candidate for $2^{32} + 1$
- For every $k$ there is a prime whose period has exactly $k$ digits
- One element of the order $n - 1$ proves that $n$ is a prime, and the list $4, 14, 194, \dots$ decides it for $2^p - 1$ with an odd prime $p$
- A picture under the step $(2x + y, x + y)$ returns, and for a prime number of points in each direction it stands upside down halfway, if the time is even
- A step on pairs of whole numbers that multiplies and adds can only return after $1$, $2$, $3$, $4$ or $6$ steps, but bent rules can take five or nine
- For any three numbers from $2$ on there are $a$ and $b$ in a finite group so that $a$, $b$ and $ab$ have these orders
- Two generators and $x^3 = 1$ for all elements give at most $27$ elements
:::
