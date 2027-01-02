---
id: dev.nt.squares.which.three-comes-twice
title: When does one prime factor spoil everything?
status: draft
commission: the reading "which-numbers-two-squares" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.which.three-comes-twice/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Which multiples of $3$ are sums of two squares? We allow $0$ as a square. The numbers

$$3,\ 6,\ 12,\ 15,\ 21,\ 24,\ 30,\ 33$$

are not. But $9 = 3^2 + 0^2$, $18 = 3^2 + 3^2$, $36 = 6^2 + 0^2$ and $45 = 6^2 + 3^2$ are. With $27$ it fails again, and with $81 = 9^2 + 0^2$ it works again.

So one factor $3$ spoils something, and a second one repairs it. But $63 = 9 \cdot 7$ fails, although it has two factors $3$. So $7$ is a culprit too. And $5$ is not: $5$, $10$, $15 = 3 \cdot 5$, $20$, $25$ fail only once, at $15$.

:::write guess line
Which primes behave like $3$, and which like $5$? Write down a rule by which one could decide for *each* positive integer whether it is a sum of two squares.
:::

::live nt-squares/hundred

## What three does to two squares

Take any two squares whose sum is divisible by $3$. Modulo $3$ a square is $0$ or $1$. So the sum is $0$ only as $0 + 0$: *both* numbers are divisible by $3$. Then both squares are divisible by $9$, and so is the sum. This is why $3$ cannot come alone.

For $5$ this fails, since $1 + 4 = 5$. For which primes $q$ does it hold?

:::pause
Let a prime $q$ divide $x^2 + y^2$, but not $y$. Divide by $y$ modulo $q$. What do you learn about $-1$?
+++
There is a number $z$ with $yz \equiv 1$ modulo $q$. Multiply $x^2 + y^2 \equiv 0$ by $z^2$: $(xz)^2 + 1 \equiv 0$. So $-1$ is a square modulo $q$.
:::

So if $-1$ is *not* a square modulo $q$, then $q$ divides $y$, and then also $x$. [For odd primes this is so exactly if $q$ is $3$ modulo $4$][^minus]. These are the primes $3, 7, 11, 19, 23, 31, \dots$ Let us call them the *bad* primes.

[^minus]: Let $q = 4k + 3$ and $a^2 \equiv -1$. Then $a^{q-1} = (a^2)^{2k+1} \equiv -1$. But [Fermat's theorem says that $a^{q-1} \equiv 1$](/read/dev.grp.cosets.fermat-euler.what-powers-do). For $q = 4k + 1$ [there is such an $a$](/read/dev.nt.whole.gaussian-table.when-i-is-admitted).

:::pause
Let $q$ be a bad prime, and let $n = x^2 + y^2$ be positive and divisible by $q$. Show that $n = q^2n'$, where $n'$ is a sum of two squares again. What follows for the number of factors $q$ in $n$?
+++
$q$ divides $x$ and $y$, so $x = qx'$ and $y = qy'$, and $n = q^2(x'^2 + y'^2)$. If $n'$ is divisible by $q$ too, one can do the same again. Each time two factors $q$ are taken away, and at the end none is left. So $q$ occurs an even number of times.
:::

*A bad prime can come only in pairs.* So for each bad prime one has to look, one by one, whether it occurs an even number of times.

## Nothing else can go wrong

Now let $n$ be a positive integer in which each bad prime occurs an even number of times. Is $n$ then a sum of two squares? We put it together from its factors. [The product of two sums of two squares is one again](/read/dev.nt.squares.descent.times-one-hundred-and-thirty). So we begin with $1 = 1^2 + 0^2$ and multiply by one piece after the other. For $n = 1$ there is no piece, and we are done. These are the pieces:

- $2 = 1^2 + 1^2$.
- A prime that is $1$ modulo $4$ [is a sum of two squares](/read/dev.nt.squares.descent.times-one-hundred-and-thirty).
- For a bad prime $q$ take two at a time: $q^2 = q^2 + 0^2$.

:::atom nt.squares.which | The numbers that are sums of two squares
A positive integer is a sum of two squares of integers exactly if each prime that is $3$ modulo $4$ occurs in its factorisation an even number of times.
:::

:::recall guess
This was your rule:
:::

Like $3$ behave the primes that are $3$ modulo $4$, and like $5$ all others. If your rule said "no prime like $3$ may occur", it was too strict, as $9$ and $45$ show. If it accepted every number that is $1$ modulo $4$, it was not strict enough: it accepted $21$, in which $3$ and $7$ occur once each.

:::pause
Write $90 = 2 \cdot 3^2 \cdot 5$ as a sum of two squares, by building it from its factors.
+++
$2 \cdot 5 = (1^2 + 1^2)(2^2 + 1^2) = 3^2 + 1^2$. Multiply by $3^2$: $90 = 9^2 + 3^2$.
:::

Two mistakes lie near. *Two different bad primes do not repair each other.* In $21 = 3 \cdot 7$ each occurs once, and $21$ is not a sum of two squares, although it is $1$ modulo $4$. And *a factor of a sum of two squares need not be one*: $9 = 3^2 + 0^2$ has the factor $3$.

::drills which

## Five years

The numbers of the years from $2023$ to $2027$ are

$$7 \cdot 17^2,\ \ 2^3 \cdot 11 \cdot 23,\ \ 3^4 \cdot 5^2,\ \ 2 \cdot 1013,\ \ 2027 .$$

:::pause
Which of them are sums of two squares? The last one is a prime.
+++
$2023$ has one factor $7$, and $2024$ has $11$ and $23$ once each. $2027$ is itself $3$ modulo $4$. So these three are not.

In $2025$ the prime $3$ occurs four times. So it is one: $2025 = 45^2 + 0^2 = 27^2 + 36^2$. And $2026 = 45^2 + 1^2$ is one, too. (This had to be so. $1013$ is a prime, since no prime up to $31$ divides it, and it is $1$ modulo $4$.)
:::

How many numbers are good? [Up to $100$ there are $43$][^square]. Up to $1000$ about $33$ of a hundred are good, up to a million [about $22$][^count]. Edmund Landau proved in $1908$ that the share goes to $0$, but very slowly. The larger a number is, the more room it has for a bad prime that comes once.

[^square]: ![square]
  The numbers from $1$ to $100$. Those that are sums of two squares are filled. The multiples of $3$ have a ring: only $9, 18, 36, 45, 72, 81, 90$ among them are filled.

[^count]: There are $330$ up to $1000$, and $216\,341$ up to a million. A computer counts them like this: list all $a^2 + b^2 \le N$ with $a \ge 1$ and $0 \le b \le a$, and count each value once.

::drills build

## With fractions it is no easier

$3$ is not a sum of two squares of integers. Could it be a sum of two squares of *fractions*? Among the numbers from $0$ to $3$ there are only two squares of integers, $0$ and $1$, but infinitely many squares of fractions.

:::pause
Suppose $3 = \left(\frac xz\right)^2 + \left(\frac yz\right)^2$ with integers $x, y, z$ and $z \ne 0$. How often does the prime $3$ occur in $x^2 + y^2 = 3z^2$?
+++
In $z^2$ each prime occurs an even number of times. So in $3z^2$ the prime $3$ occurs an odd number of times. But $3z^2$ is a sum of two squares of integers. This cannot be.
:::

The same argument works for each positive integer $n$: a bad prime that occurs an odd number of times in $n$ does so in $nz^2$ too. And $0 = 0^2 + 0^2$, while a negative number is no sum of squares. So with fractions one gets no new integers. One prime was enough to see that the equation has no solution. But [whenever such an equation fails at one place, it fails at a second one too](/read/dev.nt.quadratic.product.never-alone).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a prime $q \equiv 3$ modulo $4$ divides $x^2 + y^2$, it divides $x$ and $y$. For otherwise $\frac xy$ would be a square root of $-1$ modulo $q$.
- So in a positive sum of two squares such a prime comes in pairs. All other primes do no harm.
- A positive integer is a sum of two squares exactly if each prime $3$ modulo $4$ occurs in it an even number of times.
- Each bad prime has to come in pairs *by itself*.
- Sums of two squares of fractions give no further integers.
:::

*What comes next?* None of the $14$ integers from $1494$ to $1507$ is a sum of two squares. [How long can one have to wait for the next one?](/read/dev.nt.squares.next.fifteen-steps) And if there is a way, [how many are there?](/read/dev.nt.squares.ways.twenty-four-points)

## Problems

:::write repair proof | Repair 2024
$2024 = 2^3 \cdot 11 \cdot 23$ is not a sum of two squares. Find the smallest positive integer $k$ for which $2024k$ is one, and write $2024k$ as such a sum.
+++ hint
What has to happen to $11$, and what to $23$?
+++
$k = 11 \cdot 23 = 253$. In $2024k$ the primes $11$ and $23$ must occur an even number of times. They occur once each in $2024$, so each of them has to occur in $k$ an odd number of times, and $k$ is at least $253$.

With $k = 253$ we have $2024k = 2^3 \cdot 253^2 = 2 \cdot 506^2 = 506^2 + 506^2$.
:::

:::write quick-answers proof | Two quick answers
Somebody looks only at the remainders modulo $4$ and says: "$1\,000\,000\,007$ is not a sum of two squares, and $1\,000\,000\,005$ is one." Which of the two answers has been justified? Are both true?
+++ hint
In which direction does the remainder decide?
+++
The first one is justified. $1\,000\,000\,007$ is $3$ modulo $4$, and squares are $0$ or $1$ there, so a sum of two squares is never $3$.

The second one is not. The remainder $1$ forbids nothing, but it promises nothing either, as $21$ shows. And the answer is false: the digits of $1\,000\,000\,005$ add up to $6$, so $3$ divides it. The quotient $333\,333\,335$ has the sum of digits $26$, so $3$ does not divide it again. The bad prime $3$ occurs exactly once.
:::

:::write coprime-divisors proof | Divisors of numbers without a common factor
Let $x$ and $y$ be integers without a common prime factor. Show that every positive divisor of $x^2 + y^2$ is a sum of two squares.
+++ hint
Which primes can divide $x^2 + y^2$?
+++
If a bad prime divided $x^2 + y^2$, it would divide $x$ and $y$. They have no common prime factor. So $x^2 + y^2$ is a product of factors $2$ and of primes that are $1$ modulo $4$, and so is each of its divisors. By the theorem each of them is a sum of two squares.
:::

::problem x.nt.squares.hypotenuses

:::write primes-one proof | Do they run out?
Are there infinitely many primes that are $1$ modulo $4$?
+++ hint
How does Euclid show that there are infinitely many primes? What could go wrong if you do the same here?
+++
Yes. Euclid makes a number that none of the known primes divides. Here this is not enough, because its prime factors could all be $3$ modulo $4$. If one tries $4p_1 \cdots p_k + 1$, just this can happen: $4 \cdot 5 + 1 = 21 = 3 \cdot 7$. So one wants a number in which bad primes *cannot* occur. We know such numbers: sums $x^2 + 1^2$, because a bad prime that divides the sum would divide $1$.

*A proof.* Let $p_1, \dots, p_k$ be primes that are $1$ modulo $4$. (For the beginning take $5$.) Put $x = 2p_1 \cdots p_k$ and $n = x^2 + 1$. Then $n > 1$ is odd. Let $q$ be a prime factor of $n$. It is not $2$. It is not $3$ modulo $4$, for otherwise it would divide $x$ and $1$. So $q$ is $1$ modulo $4$. And it is none of the $p_j$, since these divide $x$ and not $n$. So for each finite list there is one more such prime.
:::
