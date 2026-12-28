title: A seam in the number
question: Does it come apart?
design: polynomials
needs: calculating with polynomials and remainders, primes, determinants of small matrices
colour: #a1440b
form: chapters

# Seams
@ Why does a million and one come apart?

Is $1001$ a prime number? Is $1000001$? One can try small divisors, and after a while one finds
$$1001 = 7 \cdot 11 \cdot 13, \qquad 1000001 = 101 \cdot 9901 .$$

For the first number that is quick, for the second one needs patience. But neither needs any trying. Both numbers have a seam along which they come apart, and one can see it if one does not look at the number, but at the way in which it is written.

:::try thousand
Factor the polynomial $X^3 + 1$. What does this say about $1001$ and about $1000001$?
+++ A hint
It has the zero $-1$. For the second number put in something other than $10$.
+++ Ours
It is $X^3 + 1 = (X + 1)(X^2 - X + 1)$. With $X = 10$ one gets $1001 = 11 \cdot 91$, and $91 = 7 \cdot 13$. With $X = 100$ one gets $1000001 = 101 \cdot 9901$.
:::

So the polynomial has come apart, and the number had no choice. Each factor of the polynomial gives a factor of the number.

:::piece seams
:::

*Move the exponent.* On each line stands a factor of the polynomial, then its value, and then the primes in this value. When is there only one line?

:::try odd
Let $n \ge 2$ have an odd divisor $m > 1$. Show that $X^n + 1$ is a product of two polynomials of smaller degree with whole coefficients.
+++ Ours
Let $n = mk$ and $Y = X^k$. Since $m$ is odd, $-1$ is a zero of $Y^m + 1$, and
$$Y^m + 1 = (Y + 1)(Y^{m - 1} - Y^{m - 2} + \dots - Y + 1) .$$
Put $X^k$ for $Y$ again.
:::

There remain the exponents without an odd divisor greater than $1$: $1, 2, 4, 8, 16, \dots$. There the polynomial really [does not come apart](A:ring.roots.cyclotomic-prime-power). But for the numbers that means nothing. $X^4 + 1$ has no factors, and $10^4 + 1 = 73 \cdot 137$ has two. A polynomial that comes apart takes its numbers with it. A polynomial that holds together leaves them free.

:::try fermat
For which $n \ge 1$ can $2^n + 1$ be a prime number? For which $n \ge 2$ can $2^n - 1$ be one?
+++ Ours
If $n$ has an odd divisor $m > 1$ and $n = mk$, then $2^k + 1$ divides $2^n + 1$, and it is neither $1$ nor the whole number. So $n$ must be a power of $2$, where $1$ counts as one. For $n = 1, 2, 4, 8, 16$ one gets the primes $3, 5, 17, 257, 65537$. For $n = 32$ Euler found in 1732 that $641$ divides the number.

If $n = mk$ with $m, k > 1$, then $2^k - 1$ divides $2^n - 1$, for $Y - 1$ divides $Y^m - 1$. So $n$ must be a prime number. This is not sufficient, for $2^{11} - 1 = 23 \cdot 89$.
:::

:::try repunit
Into how many factors with whole coefficients can you split $X^6 - 1$? Use this to factor $111111$ without trying.
+++ Ours
First $X^6 - 1 = (X^3 - 1)(X^3 + 1)$, and then each of the two splits again:
$$(X - 1)(X^2 + X + 1)(X + 1)(X^2 - X + 1) .$$
With $X = 10$ this is $999999 = 9 \cdot 111 \cdot 11 \cdot 91$. Divide by $9$: $111111 = 111 \cdot 11 \cdot 91$, and with $111 = 3 \cdot 37$ and $91 = 7 \cdot 13$ all primes are found.
:::

:::try ones
Is $110001$ a prime number? For which exponents $a > b \ge 1$ is $X^a + X^b + 1$ divisible by $X^2 + X + 1$?
+++ A hint
If $X^2 + X + 1$ is $0$, then $X^3 = 1$. So on which clock do the exponents run?
+++ Ours
If one calculates with $X^2 + X + 1 = 0$, then $X^3 - 1 = (X - 1)(X^2 + X + 1) = 0$. So one may replace the exponents by their remainders modulo $3$. If these are $1$ and $2$, in some order, one gets $X^2 + X + 1 = 0$, and the polynomial is divisible. If they are not, one gets $X^2 + 2$, $X + 2$, $2X + 1$, $2X^2 + 1$ or $3$. Since $X^2 = -X - 1$, none of these is $0$.

For $110001$ the exponents are $5$ and $4$, with the remainders $2$ and $1$. So $111$ divides the number: $110001 = 111 \cdot 991$.
:::

How far does this go? For each divisor $d$ of $n$ there is one factor $\Phi_d$ of $X^n - 1$. It belongs to those complex zeros that return to $1$ after $d$ steps and not before. So
$$X^n - 1 = \prod_{d \mid n} \Phi_d ,$$
and [none of these pieces comes apart any further](A:fld.galois.cyclotomic). So $X^n - 1$ has exactly as many factors as $n$ has divisors.

If one writes down the first pieces, all coefficients are $0$, $1$ or $-1$. This continues for the first hundred numbers and a little beyond. In $\Phi_{105}$ the number $-2$ appears for the first time. Since $105 = 3 \cdot 5 \cdot 7$ is the smallest product of three different odd primes, that is no accident, but one could look at a hundred examples and believe in a law.

:::try common
What is the greatest common divisor of the numbers $111111$ and $1111$? Guess a rule for two numbers of $m$ and of $n$ ones, and prove it.
+++ A hint
The greatest common divisor does not change if one subtracts a multiple of the smaller number from the larger one. Try $111111 - 1111 \cdot 100$.
+++ Ours
By the hint $111111$ and $1111$ have the same common divisors as $1111$ and $11$, and $11$ divides $1111$. So the answer is $11$.

In general let $R_n$ be the number of $n$ ones, and $m > n$. Then $R_m - 10^{m - n}R_n = R_{m - n}$. So the common divisors of $R_m$ and $R_n$ are those of $R_n$ and $R_{m - n}$. With the lengths one does exactly what Euclid does with whole numbers. At the end there are two equal numbers of $g$ ones, where $g$ is the greatest common divisor of $m$ and $n$.
:::

:::answer 0
A first answer. You have a polynomial with whole coefficients. **Does it come apart?** What would you try first?
:::

# A seam for some numbers only
@ Can a polynomial hold together and its values come apart?

In 1869 Fortuné Landry finished a long calculation. He had split the number $2^{58} + 1$ into primes, by hand:
$$2^{58} + 1 = 5 \cdot 107367629 \cdot 536903681 .$$
It had cost him enormous labour. Two years later Aurifeuille looked at the result and saw that the number comes apart in one line.

What did he see? The exponent $58$ is $2 \cdot 29$, so $2^{58} + 1$ is a value of $X^{29} + 1$ at $X = 4$. That gives only the factor $5$. The rest does not come from any factor of $X^{58} + 1$ or of $X^{29} + 1$.

:::try landry
Find the line. Write $2^{58} + 1$ as a square minus another square.
+++ A hint
$(2^{29} + 1)^2$ is almost right. What is too much?
+++ Ours
It is $(2^{29} + 1)^2 = 2^{58} + 2 \cdot 2^{29} + 1$. So $2^{58} + 1 = (2^{29} + 1)^2 - 2^{30}$, and $2^{30} = (2^{15})^2$ is a square. So
$$2^{58} + 1 = (2^{29} - 2^{15} + 1)(2^{29} + 2^{15} + 1) .$$
The two factors are $536838145$ and $536903681$, and the first one is $5 \cdot 107367629$.
:::

The polynomial behind this is $X^2 + 1 = (X + 1)^2 - 2X$. It does not come apart, as $2X$ is not the square of a polynomial. But for *some numbers* $X$ the number $2X$ is a square. For these the seam opens.

:::piece plusone
:::

*Each field is a number $X$ from $1$ to $100$.* Where the value is a prime, the field is dark. Where the seam is open, it is gold. Many pale fields are neither. There the value is composite too, but we see no reason. And look closely at the first gold field in each case. The seam is open, and still the value is a prime, for one of the two factors is $1$.

:::try kinds
At which $X$ is the seam of $X^2 - X + 1$ open? And that of $X^2 + X + 1$? Use this to factor $3^9 + 1$ and $10101$.
+++ A hint
Compare both with $(X + 1)^2$.
+++ Ours
It is $X^2 - X + 1 = (X + 1)^2 - 3X$, so the seam is open if $3X$ is a square, for $X = 3, 12, 27, 48$ and so on. For $X = 27$ one gets $28^2 - 9^2 = 19 \cdot 37$. So $3^9 + 1 = (27 + 1)(27^2 - 27 + 1) = 28 \cdot 19 \cdot 37$.

And $X^2 + X + 1 = (X + 1)^2 - X$ is open for square numbers $X$. For $X = 100$ it is $10101 = 101^2 - 10^2 = 91 \cdot 111$.
:::

If one puts $kY^2$ for $X$ at once, the seam can be seen in a polynomial: $X^2 + 1$ holds together, but with $X = 2Y^2$ it becomes
$$4Y^4 + 1 = (2Y^2 - 2Y + 1)(2Y^2 + 2Y + 1) .$$

:::try sophie
For which whole numbers $n \ge 1$ is $n^4 + 4^n$ a prime number?
+++ A hint
For even $n$ it is easy. For odd $n$ write $4^n = 4 \cdot b^4$.
+++ Ours
For even $n$ the number is even and greater than $2$. For $n = 1$ it is $5$, a prime. Let $n \ge 3$ be odd, $n = 2k + 1$, and $b = 2^k$. Then $4^n = 4 \cdot 4^{2k} = 4b^4$, and
$$n^4 + 4b^4 = (n^2 + 2b^2)^2 - 4n^2b^2 = (n^2 - 2nb + 2b^2)(n^2 + 2nb + 2b^2) .$$
The first factor is $(n - b)^2 + b^2$, and this is greater than $1$, since $b \ge 2$. So the number is composite. Only $n = 1$ remains.
:::

## Every composite number has a seam

One can also turn the matter round. If a number is composite, is there always a polynomial that explains it?

:::try difference
Let $n$ be an odd composite number. Show that $n$ is a value of $X^2 - k^2$ for some whole number $k \ge 0$, at an $X > k + 1$. Use this to factor $8051$ and $9991$.
+++ A hint
If $n = ab$, which number lies in the middle between $a$ and $b$? For $8051$ begin with the first square above it.
+++ Ours
Let $n = ab$ with $a \ge b > 1$. Both are odd. Put $X = \frac{a + b}2$ and $k = \frac{a - b}2$, two whole numbers. Then $X^2 - k^2 = (X + k)(X - k) = ab$, and $X - k = b > 1$.

The first square above $8051$ is $90^2 = 8100$, and $8100 - 8051 = 49 = 7^2$. So $8051 = 97 \cdot 83$. And $9991 = 100^2 - 3^2 = 103 \cdot 97$.
:::

This is an old method to factor numbers. One tries the squares above $n$ in their order and looks whether the difference is a square. It is fast if the two factors are nearly equal. If they are not, it is slower than plain division.

:::try slow
How many squares does one have to try for $n = 3p$, where $p > 3$ is a prime?
+++ Ours
The only way to write $3p$ as a product without the factor $1$ is $3 \cdot p$. So one finds it only at $X = \frac{p + 3}2$. The first square to be tried is that of the first number above $\sqrt{3p}$. So there are about $\frac p2 - \sqrt{3p}$ attempts, for a prime $p$ near a million almost half a million. Division would have found the $3$ at the second attempt.
:::

So the seam is always there, but nobody tells us where. To know that something comes apart and to know where are two things. Modern methods for large numbers still look for a difference of two squares, but one that is only a *multiple* of $n$, and they build it from many small pieces.

:::read R:dev.ring.factoring.quartic.which-pairs | Which roots belong together?
A fourth power plus a number comes apart in exactly two cases. One sees this if one asks which of its four complex roots could form a pair.
:::

:::try which
For which whole numbers $k \ge 1$ does $X^2 + 1$ come apart if one puts $kY^2$ for $X$? The factors shall have rational coefficients.
+++ A hint
Divide $k^2Y^4 + 1$ by $k^2$, and use what we know about [a fourth power plus a number](A:ring.factoring.quartic): $Y^4 + c$ comes apart over the rational numbers exactly if $-c$ is a square or $c = 4b^4$.
+++ Ours
Here $c = \frac1{k^2}$. It is positive, so $-c$ is not a square. And $\frac1{k^2} = 4b^4$ means $\frac1k = 2b^2$ for a rational $b$, so $2k = \frac1{b^2}$ is the square of a rational number, and then of a whole number. So it happens exactly if $2k$ is a square: for $k = 2, 8, 18, 32, \dots$.
:::

# When does it break?
@ How rare are the accidents?

$X^2 - t$ is a polynomial with a screw. For $t = 2$ it holds together, for $t = 9$ it breaks into $(X - 3)(X + 3)$. Turning the screw, one passes through all square numbers, and at each of them there is an accident. How is it with other polynomials in which a coefficient can be changed?

:::piece breaks
:::

*Each field is a value of $t$ from $-50$ to $50$.* At the gold ones the polynomial comes apart. Before you look at a family, guess how many there are.

:::try cubic
Find all whole numbers $t$ for which $X^3 - tX + 1$ comes apart over the rational numbers.
+++ A hint
If a polynomial of degree $3$ comes apart, one of the factors has the degree $1$. Which rational zeros are possible?
+++ Ours
Then [there is a rational zero](A:ring.reduction.cubic). As the leading coefficient is $1$, a polynomial with whole coefficients comes apart [also with whole coefficients](R:dev.ring.content.descend.hidden-six), and the zero $r$ is a whole number. Then $r$ divides the constant term, for $1 = r(t - r^2)$. So it is $1$ or $-1$. For $1$ one gets $2 - t = 0$, so $t = 2$. For $-1$ one gets $t = 0$. So in the whole infinite family there are two accidents: $X^3 + 1$ and $X^3 - 2X + 1 = (X - 1)(X^2 + X - 1)$.
:::

:::try curve
For which whole numbers $t$ does $X^2 - (t^3 + 1)$ come apart? What does the question have to do with a curve?
+++ Ours
Exactly if $t^3 + 1$ is a square, $y^2 = t^3 + 1$. So the accidents are the points with whole coordinates on a curve in the plane. For $t = -1, 0, 2$ one gets the squares $0, 1, 9$. That there are [no further ones](A:nt.diophantine.eight-nine) was proved by Euler. It is not easy.
:::

So such a small question can be as hard as one likes. But in one direction there is a simple tool. If a polynomial with leading coefficient $1$ comes apart, it also comes apart on each clock, that is, if one looks only at the remainders of the coefficients modulo a prime $p$.

:::try row
Show that $X^3 - tX + 1$ holds together for every odd $t$, by looking only at even and odd. Then find a clock that shows that $X^2 - t$ holds together for a third of all $t$.
+++ Ours
For odd $t$ the polynomial becomes $X^3 + X + 1$ on the clock with two hours. Its values at $0$ and at $1$ are both $1$. So it has no zero there, and a polynomial of degree $3$ without a zero in a field does not come apart. If $X^3 - tX + 1$ came apart over the rational numbers, then also with whole coefficients, and with leading coefficients $1$. The factors would remain factors on the clock.

On the clock with three hours the squares are $0$ and $1$. So for $t = 2, 5, 8, \dots$ and also $-1, -4, \dots$ there is no zero, and $X^2 - t$ holds together.
:::

One success on one clock settles a whole row of values of $t$, one in every $p$. If one uses several clocks, only few $t$ are left. This is the beginning of a proof of a famous theorem of David Hilbert. If a polynomial in $X$ and $t$ does not come apart as a polynomial in $X$ whose coefficients are fractions in $t$, then [it holds together for almost all positive whole numbers $t$](A:fld.parameter.hilbert) that one puts in. The accidents from $1$ to $N$ are, up to a constant factor, at most $N^{1 - \delta}$ for some $\delta > 0$.

:::try everywhere
Does this mean that a polynomial that breaks for each whole $t$ from $1$ to $1000$ must break as a polynomial in $X$ and $t$?
+++ A hint
The product $(t - 1)(t - 2) \cdots (t - 1000)$ is $0$ for all these $t$.
+++ Ours
No. Let $g$ be the product in the hint, and take $X^2 - 1 - g(t)$. For each of these $t$ it is $X^2 - 1 = (X - 1)(X + 1)$. But as a polynomial in $X$ and $t$ it does not come apart. For that $1 + g(t)$ would have to be the square of a polynomial $h$, so $g = (h - 1)(h + 1)$ with $h$ of degree $500$. At each of the $1000$ places $h$ is $1$ or $-1$, and by the degree each of the two values occurs exactly $500$ times. And $h$ has whole coefficients, since $h^2$ has them and has the leading coefficient $1$.

That cannot be. If $h$ is $1$ at $a, b, c, d$ and $-1$ at $x$, then $(x - a)(x - b)(x - c)(x - d)$ divides $-2$. But four different whole numbers that divide $2$ have the product $4$.
:::

:::answer 1
Seams for all numbers, seams for some, accidents. **Does it come apart?** What would you now say about a polynomial that somebody gives you?
:::

# Most of them hold
@ How many polynomials come apart at all?

At school almost every polynomial can be factored. The exercises have been chosen in this way. What if chance chooses?

Take $X^2 + bX + c$ with whole numbers $b$ and $c$ between $-N$ and $N$. Each pair $(b, c)$ is a point in a square. We colour the points whose polynomial comes apart.

:::piece grid
:::

*Enlarge the square, and then move the zero.* The coloured points are not scattered. How are they arranged?

:::try lines
Explain the lines. Which points belong to the polynomials with the zero $r$?
+++ Ours
The number $r$ is a zero if $r^2 + br + c = 0$, so $c = -rb - r^2$. For a fixed $r$ this is the equation of a line with the slope $-r$. So the coloured points are the points on these lines, one line for each whole number $r$. Every coloured point lies on two of them, one for each zero, except if both zeros are equal. The lines wrap around the curve $c = \frac{b^2}4$, on which both zeros are equal.
:::

:::try share
Show that the share of the coloured points tends to $0$ if $N$ grows.
+++ A hint
If $c \neq 0$, the zero $r$ is a divisor of $c$. How many numbers from $1$ to $N$ are multiples of $r$?
+++ Ours
For $c = 0$ all $2N + 1$ points are coloured. Let $c \neq 0$. A whole zero $r$ divides $c$, and $r$ and $c$ determine $b$. So there are at most as many coloured points as pairs $(r, c)$ in which $r$ divides $c$. With both signs there are at most $4\left(\frac N1 + \frac N2 + \dots + \frac NN\right)$ such pairs. The sum of the first $N$ reciprocals is at most $1 + \log N$. So there are at most $2N + 1 + 4N(1 + \log N)$ coloured points among more than $4N^2$. The share is smaller than a constant times $\frac{\log N}N$.
:::

For higher degrees there are no such lines, and still the same is true. The proof is one of those in which clocks help each other. We need one fact. On the clock with $p$ hours, $p$ a prime, there are $p^n$ polynomials of degree $n$ with the leading coefficient $1$. [How many of them do not come apart is known exactly](A:nt.functions.irreducible-count), and it is about one in $n$. This is the prime number theorem for polynomials, and it is much easier than that for numbers. In any case it is at least $\frac{p^n}{2n}$.

:::law Most of them hold
Let $n \ge 1$. Among the $N^n$ polynomials $X^n + a_{n - 1}X^{n - 1} + \dots + a_0$ whose coefficients are whole numbers from $0$ to $N - 1$, let $s(N)$ be the share of those that are products of two polynomials of smaller degree with rational coefficients. Then $s(N) \to 0$ for $N \to \infty$.
:::

:::try clocks
Prove it. Take $k$ different primes, and let first $N$ be a multiple of their product $M$.
+++ A hint
If the coefficients are chosen by chance, what is the chance that the polynomial holds together on the first clock? Are the clocks independent?
+++ Another hint
Look at the chance that it comes apart on all $k$ clocks.
+++ Ours
If $N$ is a multiple of $M$, each coefficient takes each combination of remainders modulo the $k$ primes equally often. That is [the theorem on remainders](R:dev.ring.crt.pair.which-remainders-occur). So the $k$ polynomials on the clocks are independent of each other, and each is equally likely to be any of the $p^n$. On one clock the polynomial comes apart with a chance of at most $1 - \frac1{2n}$, on all of them with a chance of at most $\left(1 - \frac1{2n}\right)^k$.

If the polynomial comes apart over the rational numbers, it comes apart on each clock. So $s(N) \le \left(1 - \frac1{2n}\right)^k$. If $N$ is not a multiple of $M$, one enlarges the square to the next multiple. The number of polynomials grows at most by the factor $\left(1 + \frac MN\right)^n$, which tends to $1$. So for large $N$ the share is at most $2\left(1 - \frac1{2n}\right)^k$. As $k$ can be chosen as large as one likes, the share tends to $0$.
:::

:::try average
On the clock with $p$ hours, $p$ a prime, take all $p^n$ polynomials of degree $n \ge 1$ with the leading coefficient $1$. How many different zeros does such a polynomial have on average?
+++ A hint
Do not ask how many zeros a polynomial has, but how many polynomials have a given zero.
+++ Ours
If $a$ is a zero, the polynomial is $(X - a)g$, and for $g$ there are $p^{n - 1}$ possibilities. So each of the $p$ places $a$ is a zero of $p^{n - 1}$ polynomials. Altogether there are $p^n$ pairs of a polynomial and a zero. So the average is exactly $1$, for each prime and each degree.
:::

Here the degree was fixed and the coefficients grew. One can also do it the other way round. Let all coefficients be $0$ or $1$, the first and the last $1$, and let the degree grow. For the degree $10$ there are $512$ such polynomials, and $331$ of them hold together. Andrew Odlyzko and Bjorn Poonen conjectured that the share of those that come apart tends to $0$ here too. Emmanuel Breuillard and Péter Varjú proved this [in 2018 under the assumption of a generalised Riemann hypothesis](https://arxiv.org/abs/1810.13360). In September 2026 Constantin Kogler published [a manuscript that does without it](https://arxiv.org/abs/2609.26771).

:::try half
Among the polynomials with coefficients $0$ and $1$, the first and the last $1$, consider those of odd degree $n$. Which of them have the zero $-1$? Show that for large $n$ their share is small.
+++ A hint
At $-1$ one adds the coefficients with alternating signs. Turn $0$ and $1$ round at every second place.
+++ Ours
The value at $-1$ is the number of ones at the even places minus the number of ones at the odd places. It must be $0$. Let $n = 2m + 1$. Among the $2m$ coefficients that are free, $m$ are at even places and $m$ at odd places. At the ends stand a one at the even place $0$ and a one at the odd place $n$. So the free ones must be equally many at both kinds of places. Now exchange $0$ and $1$ at the odd places. Then the condition says that exactly $m$ of the $2m$ places carry a one. There are $\binom{2m}m$ choices of $4^m$, and this share is less than $\frac1{\sqrt{m}}$.
:::

# Outlines
@ Can one see from its shape that a polynomial holds together?

Now let there be two letters. The polynomial $X^3 + 5XY + 2Y^2 + 7$ consists of four terms. Draw a point for each term, $(3, 0)$ for $X^3$, $(1, 1)$ for $XY$, $(0, 2)$ for $Y^2$ and $(0, 0)$ for $7$. Put a rubber band around these points. The band is the *outline* of the polynomial.

The coefficients do not matter for it. Nevertheless this drawing alone shows that the polynomial does not come apart, whatever the coefficients $5$, $2$ and $7$ are replaced by, except by $0$ at the corners.

What happens to outlines when polynomials are multiplied? For each term of $f$ and each of $g$ the points are added. So the points of $fg$ lie in the set of all sums $u + v$, where $u$ is in the outline of $f$ and $v$ in that of $g$.

:::law Outlines are added
Let $f$ and $g$ be polynomials in $X$ and $Y$ over a field, neither of them $0$. The outline of $fg$ consists of exactly the sums $u + v$ of a point $u$ in the outline of $f$ and a point $v$ in that of $g$. (The inside belongs to the outline.)
:::

:::try corners
What is there to prove? In a product terms can cancel. Why not at the corners?
+++ A hint
Choose a direction in which the corner lies further out than all other points.
+++ Ours
One has to show that each corner of the set of sums really occurs in $fg$. Let $w$ be such a corner. There is a direction in which $w$ lies further out than every other point of the set. Let $w = u + v$. Then in this direction $u$ is the outermost point of the outline of $f$ and $v$ that of $g$, and both are the only outermost ones. Otherwise there would be another sum equally far out. So $w$ arises in only one way as a sum, from the term at $u$ and the term at $v$. The coefficient at $w$ is the product of two numbers that are not $0$. Nothing can cancel.
:::

:::try example
Draw the outlines of $X + Y + 1$ and of $X^2Y + 3$. What is the outline of the product? Check it by multiplying.
+++ Ours
The first is the triangle with the corners $(0, 0), (1, 0), (0, 1)$, the second is the segment from $(0, 0)$ to $(2, 1)$. If one moves the triangle along the segment, it sweeps over a figure with the corners $(0, 0)$, $(1, 0)$, $(3, 1)$, $(2, 2)$ and $(0, 1)$. The product is
$$X^3Y + X^2Y^2 + X^2Y + 3X + 3Y + 3 .$$
Its terms are at $(3, 1), (2, 2), (2, 1), (1, 0), (0, 1), (0, 0)$. The point $(2, 1)$ lies inside, the others are the corners.
:::

This theorem goes back to Alexander Ostrowski. It turns factoring into a puzzle with arrows. Walk round an outline, so that the inside is on the left. Each side is an arrow, or several equal arrows one behind the other, if there are points with whole coordinates on the side. If one adds two outlines, the sides of both are sorted by direction and put together. So if a polynomial comes apart, *one can divide the arrows of its outline into two heaps, and in each heap the arrows lead back to the beginning.*

:::piece arrows
:::

*For each direction choose how many arrows go into the first heap.* When both ways close, you have found two outlines whose sum is the whole. In two of the shapes this is impossible.

:::try coprime
Let $a, b \ge 1$ have no common divisor greater than $1$. Let $f$ contain the terms $X^a$, $Y^b$ and a constant with coefficients other than $0$, and otherwise only terms in the triangle with the corners $(a, 0)$, $(0, b)$, $(0, 0)$. Show that $f$ does not come apart, over any field.
+++ A hint
How many arrows does the long side have?
+++ Ours
There is no point with whole coordinates between $(a, 0)$ and $(0, b)$, since $a$ and $b$ have no common divisor. So the long side is a single arrow. It lies in one of the two heaps. In the other heap there are only arrows to the right and downwards. They lead back to the beginning only if there are none. So one of the factors has only one point in its outline. It is a constant times a product of powers of $X$ and $Y$. As $f$ has a constant term, no power of $X$ or $Y$ divides it. So this factor is a constant.
:::

Our example has $a = 3$ and $b = 2$. So $X^3 + 5XY + 2Y^2 + 7$ holds together, over the rational numbers, over the complex numbers, and on every clock with a prime number of hours other than $2$ and $7$.

:::try circle
The outline of $X^2 + Y^2 - 1$ is a triangle that can be divided. Does the polynomial come apart over the real numbers, over the complex numbers, over the field with two elements?
+++ A hint
Both factors would have the outline of $aX + bY + c$. The terms on each side of the triangle form a polynomial for themselves, and it must come apart too.
+++ Ours
A factor would be $aX + bY + c$ with $a, b, c \neq 0$. On the long side one reads that $X^2 + Y^2$ is the product of the two long sides. Over the real numbers that is impossible. Over the complex numbers it is $(X + iY)(X - iY)$. So up to constants the factors are $X + iY + c$ and $X - iY + d$. The coefficient at $X$ is $c + d = 0$ and that at $Y$ is $i(d - c) = 0$, so $c = d = 0$. But $cd = -1$. So the circle holds together over the complex numbers as well.

Over the field with two elements $-1 = 1$, and $X^2 + Y^2 + 1 = (X + Y + 1)^2$.
:::

So an outline can say "no". It cannot say "yes". If the arrows can be divided, it depends on the coefficients. By the way, the puzzle with the arrows is itself hard. If the sides are long, [deciding whether an outline can be divided belongs to the hardest problems of a large class](https://arxiv.org/abs/math/0012099), the class called NP. For small drawings one simply tries.

:::try choose
A square of side $1$ belongs to $a + bX + cY + dXY$ with $a, b, c, d \neq 0$. When does this polynomial come apart?
+++ Ours
The arrows can be divided only into right and left, up and down. So the factors are $p + qX$ and $r + sY$. The product is $pr + qrX + psY + qsXY$. So $a = pr$, $b = qr$, $c = ps$, $d = qs$, and $ad = bc$. If conversely $ad = bc$, then $(a + bX)\left(1 + \frac ca Y\right)$ is the polynomial, since $\frac{bc}a = d$. So it comes apart exactly if $ad - bc = 0$. Here the coefficients decide by a determinant.
:::

:::answer 2
Clocks and outlines can prove that something holds together. **Does it come apart?** Which kind of proof do you find the most convincing, and why does none of them always work?
:::

# Formulas with many letters
@ What do determinants have to do with seams?

The largest polynomials that one meets early are determinants. The determinant of a table with $n$ rows is a sum of $n!$ products. For $n = 3$ there are six terms, for $n = 10$ more than three million. If the entries are not all independent, wonderful things happen.

:::piece tables
:::

*Choose a kind of table and look at several examples.* For four of the five kinds the determinant always comes apart. For the general table there seems to be no rule.

:::try cubes
In the kind "moved round", each row is the row above it, moved by one place. For three letters the determinant is $a^3 + b^3 + c^3 - 3abc$. Show that it is divisible by $a + b + c$, without calculating the quotient.
+++ A hint
Add all columns to the first one.
+++ Ours
After this all entries of the first column are $a + b + c$, for in each row all three letters occur. The determinant has not changed. One can take the factor $a + b + c$ out of the first column. What remains is a determinant with whole numbers and letters.

The quotient is $a^2 + b^2 + c^2 - ab - bc - ca$. If one allows complex numbers, it [comes apart further](A:ana.finfourier.circulant) into $(a + b\omega + c\omega^2)(a + b\omega^2 + c\omega)$, where $\omega$ is a third root of $1$.
:::

:::try cubesum
Somebody claims: if the whole numbers $a, b, c$ differ from each other by at least $2$, then $a^3 + b^3 + c^3 - 3abc$ is never a prime number, since it has the factor $a + b + c$. Is that right?
+++ A hint
Write the quotient as half of a sum of squares. How small can it be? How small can the other factor be?
+++ Ours
It is $a^2 + b^2 + c^2 - ab - bc - ca = \frac12\left((a - b)^2 + (b - c)^2 + (c - a)^2\right)$. If two of the differences are at least $2$ and the third is their sum or more, so at least $4$, this is at least $\frac12(4 + 4 + 16) = 12$. So one factor is at least $12$. If the product is a prime number, the other factor must be $1$. And that can happen: $a = 4$, $b = 0$, $c = -3$ gives $64 - 27 = 37$. So the claim is false. It becomes true if one demands in addition that $a + b + c \neq 1$.
:::

This happens in mathematics more often than in books. A seam gives two factors, but one of them can be $1$. Whoever wants to show that a number is composite has to look at both.

:::try closed
Call a number *round* if it has the form $a^3 + b^3 + c^3 - 3abc$ with whole numbers $a, b, c$. Show that the product of two round numbers is round.
+++ A hint
What happens if one multiplies two tables of the kind "moved round"?
+++ Ours
Let $P$ be the table that moves everything by one place. The table for $a, b, c$ is $a + bP + cP^2$, and $P^3$ is the table that changes nothing. So the product of two such tables is again of this kind, one only has to multiply out and to replace $P^3$ by $1$. And the determinant of a product is the product of the determinants.
:::

:::try roundnumbers
Which whole numbers are round?
+++ A hint
Try three numbers that lie close together, such as $k, k, k + 1$. Then find out what happens if the number is divisible by $3$.
+++ Ours
Let $s = a + b + c$, and use $\frac12\left((a - b)^2 + (b - c)^2 + (c - a)^2\right)$ for the other factor. For $k, k, k + 1$ this factor is $1$ and $s = 3k + 1$. For $k, k + 1, k + 1$ it is $1$ too and $s = 3k + 2$. For $k - 1, k, k + 1$ it is $3$ and $s = 3k$, so one gets $9k$. So all numbers are round that are not divisible by $3$, and all that are divisible by $9$.

The others are not. The second factor is also $s^2 - 3(ab + bc + ca)$. If the product is divisible by $3$, one of the factors is. If $s$ is divisible by $3$, so is $s^2 - 3(ab + bc + ca)$, and conversely. So both are, and the product is divisible by $9$.
:::

:::try two
The table $\begin{pmatrix}a & b\\-b & a\end{pmatrix}$ has the determinant $a^2 + b^2$. What do you get from the product of two such tables? Does $a^2 + b^2$ come apart?
+++ Ours
The product of the tables for $a, b$ and for $c, d$ is again of this kind, with $ac - bd$ and $ad + bc$. So
$$(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2 ,$$
and products of sums of two squares are sums of two squares. Over the complex numbers $a^2 + b^2 = (a + ib)(a - ib)$ comes apart. Over the real numbers it does not, for a factor of degree $1$ would be $0$ on a whole line, and $a^2 + b^2$ is $0$ only at one point.
:::

:::try skew
In the kind "mirrored with a minus" the entries on the diagonal are $0$, and the entry in the row $j$ and the column $i$ is minus the entry in the row $i$ and the column $j$. Show that for three rows the determinant is always $0$. For four rows find its square root.
+++ A hint
What happens to a determinant if one changes all signs, and what if one exchanges rows and columns? For four rows look at the numbers in the piece.
+++ Ours
Exchanging rows and columns does not change a determinant. Here it has the same effect as changing all signs. That multiplies the determinant by $(-1)^3$. So it is equal to minus itself, and as a polynomial with whole coefficients it is $0$.

For four rows let $a, b, c$ be the entries behind the $0$ in the first row, $d, e$ those in the second and $f$ the last one in the third. The determinant is $(af - be + cd)^2$. The three products belong to the three ways in which four things can be divided into pairs. In general the determinant of such a table with an even number of rows [is a square](A:comb.matchings.pfaffian), and its root is a sum over all divisions into pairs.
:::

In the kind "powers" the rows are $1, x, x^2, \dots$ for different numbers $x$. There one finds the factors without calculating. If two of the letters become equal, two rows become equal, and the determinant is $0$. So it is divisible by each difference of two letters. That these are all factors [follows by counting degrees](A:lin.exterior.vandermonde).

And the general table? There every entry is a letter of its own. One can calculate many examples and find prime numbers among the values, for example $\det\begin{pmatrix}2 & 1\\1 & 3\end{pmatrix} = 5$. So it would be strange if the polynomial came apart. The proof uses hardly any calculation.

:::law The determinant holds together
Let $n \ge 1$, and let the $n^2$ entries $x_{ij}$ of a table be independent letters over a field. The determinant is not a product of two polynomials of positive degree.
:::

:::try whole
Prove it. Let $\det = FG$. The determinant contains each letter only to the first power, and no term contains two letters from the same row or from the same column.
+++ A hint
A letter that occurs in $\det$ can occur in only one of the two factors. Suppose that $x_{11}$ occurs in $F$ and $x_{12}$ in $G$.
+++ Another hint
What is then the part of $FG$ that contains both letters?
+++ Ours
Seen as polynomials in one letter, degrees are added. In $x_{ij}$ the determinant has the degree $1$. So each letter occurs in exactly one of the factors.

Let $x_{11}$ occur in $F$, and suppose that another letter $y$ of the first row occurs in $G$. Then $F = Ax_{11} + B$ and $G = Cy + D$ with $A, C \neq 0$, where $A, B$ contain neither $x_{11}$ nor $y$, and nor do $C, D$. In $FG$ stands $AC \cdot x_{11}y$, and nothing can cancel it. But no term of the determinant contains two letters of one row. So all letters of the first row occur in $F$.

The same argument for columns shows that with $x_{1j}$ all letters of the column $j$ occur in $F$. These are all letters. So $G$ contains no letter and is a constant.
:::

:::try independent
Why does this proof not contradict the seams in the other four kinds of tables? At which point does it fail for the kind "moved round"?
+++ Ours
There the entries are not independent. In the kind "moved round" the letter $a$ stands in every row, and the determinant contains $a^3$. So a letter can occur in both factors, and already the first step fails. A polynomial that holds together can come apart if one puts in special things for the letters. That is what happened to $X^2 + 1$ for $X = 2Y^2$.
:::

# Curves that fall into lines
@ What does it help if something comes apart?

So far we have asked whether something comes apart. Now we want it to, for it helps. Four points are hidden, and we shall find them because a curve falls into two lines.

The points are the solutions of an equation of degree four, for example
$$x^4 - 7x^2 - 6x = 0 .$$
Put $y = x^2$. Then the equation says $y^2 - 7y - 6x = 0$. So the solutions are the points in which two curves meet, the parabola $y = x^2$ and the curve $y^2 - 7y - 6x = 0$, which is a parabola too, but a lying one.

Now take any number $m$ and look at the curve
$$y^2 - 7y - 6x + m(x^2 - y) = 0 .$$
It goes through the same four points, for there both parts are $0$. Turning $m$ like a screw, one gets a whole family of curves through four fixed points.

:::piece pencil
:::

*Turn the screw slowly.* Among the ellipses, parabolas and hyperbolas there are three values of $m$ at which the curve falls into two straight lines. Why just three?

:::try pairs
Through four points, no three on a line, one can draw pairs of lines that contain all four points. How many such pairs are there?
+++ Ours
One line of the pair contains two of the points, the other one the other two. So one has to divide four points into two pairs, and there are three ways: the first point has three possible partners.
:::

When does a curve $ax^2 + bxy + cy^2 + dx + ey + f = 0$ fall into two lines? The polynomial has to be a product of two of degree $1$. Here again a determinant decides.

:::law Two lines
Let $f = ax^2 + bxy + cy^2 + dx + ey + g$ be a polynomial with complex coefficients, of degree $2$. It is a product of two polynomials of degree $1$ if and only if
$$\det\begin{pmatrix}2a & b & d\\b & 2c & e\\d & e & 2g\end{pmatrix} = 0 .$$
:::

:::try twolines
Prove one direction: if $f$ is a product of $px + qy + r$ and $sx + ty + u$, then the determinant is $0$.
+++ A hint
Write down the table. Compare it with the products of the two lists $(p, q, r)$ and $(s, t, u)$.
+++ Ours
Let $v$ be the column with the entries $p, q, r$ and $w$ that with $s, t, u$. The coefficients of the product are $a = ps$, $b = pt + qs$, $d = pu + rs$ and so on. So the table is $vw^{T} + wv^{T}$, where $v^T$ is $v$ written as a row. Every column of it is a sum of multiples of $v$ and $w$. So the three columns lie in a space of dimension at most two, and the determinant is $0$.

For the other direction one uses that over the complex numbers [each quadratic form can be written as a sum of squares](A:lin.forms.diagonal). If the determinant is $0$, there are at most two of them, and $u^2 + v^2 = (u + iv)(u - iv)$. If one of the two factors were a constant, the degree of $f$ would not be $2$.
:::

For our family the determinant is a polynomial of degree three in $m$. Its zeros are the three values.

:::try values
Calculate the three values of $m$ for the family above. Then find the two lines for $m = -1$, and with them the four solutions of $x^4 - 7x^2 - 6x = 0$.
+++ A hint
The coefficients are $a = m$, $b = 0$, $c = 1$, $d = -6$, $e = -7 - m$, $g = 0$.
+++ Ours
The determinant is $-2m(7 + m)^2 - 72$. So $-m(m + 7)^2 = 36$. This holds for $m = -1$, for $m = -4$ and for $m = -9$.

For $m = -1$ the curve is $y^2 - 6y - 6x - x^2 = (y - 3)^2 - (x + 3)^2 = (y - x - 6)(y + x)$. With $y = x^2$ the two lines give $x^2 - x - 6 = 0$ and $x^2 + x = 0$. So the solutions are $3, -2, 0, -1$.
:::

In this example one could have guessed the solutions. But the way always works. One equation of degree four becomes one of degree three, and then two of degree two.

:::try ferrari
Solve $x^4 - 2x^2 + 8x - 3 = 0$ in this way.
+++ A hint
The curves are $y^2 - 2y + 8x - 3 + m(x^2 - y) = 0$. One value of $m$ is $-4$.
+++ Ours
For $m = -4$ the curve is
$$y^2 + 2y - 4x^2 + 8x - 3 = (y + 1)^2 - (2x - 2)^2 = (y - 2x + 3)(y + 2x - 1) .$$
With $y = x^2$ one gets $x^2 - 2x + 3 = 0$ and $x^2 + 2x - 1 = 0$. So the solutions are $1 \pm i\sqrt2$ and $-1 \pm \sqrt2$. And the polynomial of degree four has come apart: it is $(x^2 - 2x + 3)(x^2 + 2x - 1)$.
:::

Lodovico Ferrari found the solution of the equation of degree four [in 1540, and Cardano printed it in 1545](https://en.wikipedia.org/wiki/Quartic_function). He did not draw curves, but completed squares. The three values of $m$ are the three ways to divide four solutions into pairs. That four things can be divided into pairs in just three ways, fewer than four, is an accident of the number four. For five solutions there is no such accident.

:::try slopes
In the example the values of $m$ were $-1, -4, -9$, all of them minus a square. Explain this. Let the four solutions be $x_1, x_2, x_3, x_4$. What is their sum?
+++ A hint
Two points $(x_1, x_1^2)$ and $(x_2, x_2^2)$ of the parabola are joined by a line. Which slope does it have?
+++ Ours
There is no term with $x^3$, so the sum is $0$. The slope of the line is $\frac{x_1^2 - x_2^2}{x_1 - x_2} = x_1 + x_2$, let it be $s$. The other line has the slope $x_3 + x_4 = -s$. So the two lines have the equations $y = sx + \dots$ and $y = -sx + \dots$, and in the product $(y - sx - \dots)(y + sx - \dots)$ the coefficient of $x^2$ is $-s^2$. That is $m$. For the solutions $3, -2, 0, -1$ the sums of pairs are $1$, $3$ and $2$, up to signs.
:::

# Your turn
@ What would hold?

## Four problems

:::try schur
**One less than a product.** Let $a_1, \dots, a_n$ be different whole numbers, $n \ge 1$. Show that $(X - a_1)(X - a_2) \cdots (X - a_n) - 1$ is not a product of two polynomials of positive degree with whole coefficients.
+++ A hint
Let it be $gh$. What are $g(a_i)$ and $h(a_i)$?
+++ Ours
At each $a_i$ the product $g(a_i)h(a_i)$ is $-1$. So one of the values is $1$ and the other $-1$, and $g(a_i) + h(a_i) = 0$. So $g + h$ has $n$ zeros. But both have a degree less than $n$. So $g + h = 0$, and the polynomial is $-g^2$. For large numbers this is negative, or $0$, and the polynomial is positive there. That is a contradiction.
:::

:::try three
**Powers of three.** Let $n \ge 1$, and let $4^n + 2^n + 1$ be a prime number. Show that $n$ is a power of $3$, where $1$ counts as one.
+++ A hint
When is $X^{2m} + X^m + 1$ divisible by $X^2 + X + 1$? Use $X^3 = 1$.
+++ Ours
Let $n = 3^km$, where $3$ does not divide $m$. If one calculates with $X^2 + X + 1 = 0$, then $X^3 = 1$. So the exponents matter only modulo $3$. Since $3$ does not divide $m$, the remainders of $2m$ and $m$ are $1$ and $2$ in some order, and $X^{2m} + X^m + 1 = X^2 + X + 1 = 0$. So $X^2 + X + 1$ divides $X^{2m} + X^m + 1$. Put $2^{3^k}$ for $X$. Then $4^{3^k} + 2^{3^k} + 1$ divides our number. It is greater than $1$, and for $m > 1$ it is smaller than our number. So $m = 1$.

For $n = 1, 3, 9$ one gets the primes $7$, $73$ and $262657$.
:::

:::try sums
**Two letters apart.** Let $f(X)$ and $g(Y)$ be polynomials over a field whose degrees $a, b \ge 1$ have no common divisor greater than $1$. Show that $f(X) + g(Y)$ does not come apart.
+++ A hint
Give the letter $X$ the weight $b$ and the letter $Y$ the weight $a$. Which terms are the heaviest?
+++ Ours
The terms are at points on the two axes, and $(a, 0)$ and $(0, b)$ are among them. Let $f + g = FG$, and take the weights from the hint. The terms of highest weight in $f + g$ are the two at $(a, 0)$ and $(0, b)$, with the weight $ab$. They form the product of the parts of highest weight in $F$ and in $G$.

The outline of $cX^a + dY^b$ with $c, d \neq 0$ is a segment without a whole point between its ends. So one of the two parts, say that of $G$, is a single term $eX^iY^j$. It divides $cX^a + dY^b$, so $i = j = 0$. So the highest weight in $G$ is $0$, and $G$ is a constant.
:::

:::try nine
**Nine faces.** Somebody throws a die with nine faces three times and gets the coefficients of $aX^2 + bX + c$, whole numbers from $1$ to $9$. Without a computer, find out whether more than half of the $729$ polynomials hold together over the rational numbers. You may first look only at those with odd $a$, $b$ and $c$.
+++ A hint
If $a$, $b$ and $c$ are odd, look at the clock with two hours.
+++ Another hint
If the polynomial comes apart, then $b^2 - 4ac$ is a square, and $b \le 9$. How many pairs $(a, c)$ are possible for each $b$?
+++ Ours
With odd $a, b, c$ the polynomial is $X^2 + X + 1$ on the clock with two hours, and it has no zero there. If it came apart, there would be factors of degree $1$ with whole coefficients, and since $a$ is odd, they would still have the degree $1$ on the clock. So all $5^3 = 125$ of these hold together. That is not yet half.

For the others use the second hint. We need $4ac = b^2 - s^2$ with $0 \le s < b$, where $s$ and $b$ are both even or both odd. So $ac = uv$ with $u = \frac{b - s}2$, $v = \frac{b + s}2$ and $u + v = b$, $u, v \ge 1$. For each $b$ there are at most $\frac b2$ values of the product $uv$. Each product $ac$ with factors up to $9$ arises from at most $4$ pairs $(a, c)$. So for $b = 1, \dots, 9$ there are at most $4 \cdot (0 + 1 + 1 + 2 + 2 + 3 + 3 + 4 + 4) = 80$ polynomials that come apart. More than $\frac89$ of all hold together.
:::

:::answer 3
**Does it come apart?** Answer for the last time.
:::

:::ours
**Our answer.** Most polynomials do not. If one chooses the coefficients by chance from a large range, one will hardly ever find one that does. The ones that we meet are special, and if they come apart there is a reason: two things can become equal, a square can be subtracted from a square, a zero can be seen.

A factor shows itself wherever one looks. It is there on each clock, it divides each value, it has its part in the outline. So it is easy to say "no". One clock on which the polynomial holds together is enough, or one arrow that cannot be divided. But a "no" needs luck, since a polynomial can come apart on every clock and still hold together.

With a "yes" one gets more than one asked for. If a polynomial comes apart, all its values do. That is how one sees at once that a million and one is not a prime number. In the other direction nothing follows. The numbers have reasons of their own.
:::

## Still open

$X^{2^k} + 1$ holds together for every $k$, so nothing prevents $2^{2^k} + 1$ from being prime. But only [five such primes are known](https://en.wikipedia.org/wiki/Fermat_number), for $k = 0, 1, 2, 3, 4$. Nobody knows whether there is a sixth, and nobody knows whether infinitely many of these numbers are composite.

There are fast methods to split a polynomial on a clock with a prime number of hours, but they throw dice. For decades one has looked for a method that is just as surely fast without chance. A manuscript of October 2026 [claims to have one](https://github.com/openai/math). As far as we know it has not yet been examined by others.
