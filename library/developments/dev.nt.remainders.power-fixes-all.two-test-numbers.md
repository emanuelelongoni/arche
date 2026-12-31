---
id: dev.nt.remainders.power-fixes-all.two-test-numbers
title: For which moduli does the $n$-th power give every number back?
status: draft
commission: the reading "what-powers-modulo-n" of the inquiry "remainders" in docs/proposals/levels/designs/remainders.yaml
mathematics: dev.nt.remainders.power-fixes-all.two-test-numbers/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the thirteenth power of a number and subtract the number again.

$$\begin{aligned}2^{13} - 2 &= 8190, \\ 3^{13} - 3 &= 1594320, \\ 10^{13} - 10 &= 9999999999990\end{aligned}$$

All three are divisible by $2730$. The quotients are $3$, $584$ and $3663003663$. It would be the same with every other integer $a$: modulo $2730$ the thirteenth power [gives every number back][^aloud].

With the fourteenth power nothing like this happens. All numbers $a^{14} - a$ are even, and no number larger than $2$ divides all of them.

[^aloud]: *An equation turned round.* Usually an equation is given, and one asks which $x$ satisfy it. Here the equation $x^{13} = x$ is given, and we ask on which clocks *every* $x$ satisfies it.

:::write guess line
Where does $2730$ come from? It is $2 \cdot 3 \cdot 5 \cdot 7 \cdot 13$.
:::

## Euler asks for too much

We know a theorem about powers that come back. By [Euler's theorem](/read/dev.grp.cosets.fermat-euler.what-powers-do) $a^{\varphi(m)} \equiv 1 \pmod m$ if $a$ and $m$ are coprime. For such $a$ we have $a^n \equiv a$ if $n - 1$ is a multiple of $\varphi(m)$. That would explain at least the numbers $a$ that are coprime to $2730$, if $12$ were a multiple of $\varphi(2730)$. But

$$\varphi(2730) = 1 \cdot 2 \cdot 4 \cdot 6 \cdot 12 = 576 .$$

For the coprime $a$ Euler's exponent $576$ works, but it is far from the smallest. Where do we lose so much? A number is divisible by $2730$ exactly if it is divisible by $2$, by $3$, by $5$, by $7$ and by $13$. We may ask one prime after the other.

- $5$ divides $a^{13} - a$. For if $5$ does not divide $a$, then $a^4 \equiv 1$ by Fermat's theorem, and $a^{12} = (a^4)^3 \equiv 1$. And if $5$ divides $a$, it divides both $a^{13}$ and $a$.
- $7$ does. If $7$ does not divide $a$, then $a^6 \equiv 1$, and $a^{12} = (a^6)^2 \equiv 1$. If $7$ divides $a$, it divides both $a^{13}$ and $a$.

:::pause
What does the prime $p$ ask of the number $12$? And why is it so much less than $576$ if all five primes ask at once?
+++
The prime $p$ asks only that $p - 1$ divides $12$. The five numbers $1, 2, 4, 6, 12$ all divide $12$. Euler takes their product. But [one number can be a multiple of all of them][^rows] without being a multiple of the product.
:::

[^rows]: ![rows]
  For each prime $p$ the dots stand at the multiples of $p - 1$. Only at $0$ and at $12$ do all rows have one.

Now we know where to look for more primes. The divisors of $12$ are $1, 2, 3, 4, 6, 12$. The numbers one larger are $2, 3, 4, 5, 7, 13$. All except $4$ are prime, and [their product is $2730$][^plus].

[^plus]: ![plus]
  Above each divisor of $12$ the number one larger. Strike out what is not prime, and multiply the rest.

:::recall guess
Did you see the numbers $1, 2, 4, 6, 12$ in it?
:::

::live nt-remainders/own-exponent

## Two test numbers

Is $2730$ the largest number of this kind? Another modulus might work for a reason that we have not thought of. We have to exclude all others, and for this we choose the number $a$ well.

Let $n \ge 2$, and call $m$ *good* if $a^n \equiv a \pmod m$ for every integer $a$. A divisor of a good number is good.

**No square of a prime is good.** Test $a = p$. The number $p^n$ is divisible by $p^2$, and $p$ is not. So $p^n \not\equiv p \pmod{p^2}$.

**If a prime $p$ is good, then $p - 1$ divides $n - 1$.** Now we need a number whose powers come back as late as possible. [There is a class $g$][^prim] that is not $0$ and whose powers $1, g, \dots, g^{p-2}$ are all different, while $g^{p-1} = 1$. So $g^j = 1$ for a $j \ge 0$ exactly if $j$ is a multiple of $p - 1$. If $g^n = g$, then $g^{n-1} = 1$, so $n - 1$ is a multiple of $p - 1$.

[^prim]: [Modulo every prime there is such a class.](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime) Modulo $13$ the class of $2$ is one.

So each prime factor $p$ of a modulus has two test numbers of its own. The number $p$ notices if $p^2$ divides the modulus, and a primitive root modulo $p$ notices if $p - 1$ does not divide $n - 1$.

:::pause
Put it together. Which moduli are good for the exponent $n$?
+++
By the first test a good $m$ is a product of different primes. Each of them is good, so by the second test $p - 1$ divides $n - 1$. Conversely, for each such prime $p$ and each $a$ we have $a^n \equiv a \pmod p$, as for $5$ and $13$. If different primes divide $a^n - a$, so does their product.
:::

:::atom nt.remainders.power-fixes-all | For which moduli the $n$-th power gives every number back
Let $n \ge 2$, and let $G_n$ be the product of all primes $p$ for which $p - 1$ divides $n - 1$.

(a) Let $m \ge 1$. Then $a^n \equiv a \pmod m$ holds for every integer $a$ if and only if $m$ divides $G_n$.

(b) $G_n$ is the greatest common divisor of all numbers $a^n - a$ with $a$ in $\mathbb{Z}$.
:::

| $n$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $13$ | $14$ |
|---|---|---|---|---|---|---|---|---|
| $G_n$ | $2$ | $6$ | $2$ | $30$ | $2$ | $42$ | $2730$ | $2$ |

:::pause
Why is $G_n = 2$ for every even $n$? And why do $a^5$ and $a$ always have the same last digit?
+++
If $n$ is even, $n - 1$ is odd. So $p - 1$ is odd, and $p = 2$. For $n = 5$ we have $G_5 = 30$, so $10$ divides $a^5 - a$ for every integer $a$. For $a \ge 0$ this means that the last digits agree. For $a < 0$ apply this to $|a|$, since $|a^5| = |a|^5$ is written with the same digits as $a^5$.
:::

::drills exponents

It is worth looking back at what each modulus did. If the modulus is divisible by the square of a prime, no exponent $n \ge 2$ gives every number back. [The size of $n$ does not matter either][^bern]: what matters is which divisors $n - 1$ has. A divisor counts if the number one larger is a prime.

[^bern]: *The same product elsewhere.* In the formulas for the sums $1^k + 2^k + \cdots + N^k$ the Bernoulli numbers appear, and $B_{12} = -\frac{691}{2730}$. That this denominator is $G_{13}$ is [no accident](/atom/nt.padic-analysis.von-staudt). Karl von Staudt and Thomas Clausen found this in 1840, independently of each other.

## Numbers that pass for primes

If $n$ is a prime, then $a^n \equiv a \pmod n$ for every $a$. This is Fermat's theorem. Is there a number $n$ that is not a prime and works as a modulus for *its own* exponent? For $n = 1$ there is nothing to test, since modulo $1$ all integers are equal. For $n \ge 2$ we can answer at once: it works exactly if $n$ divides $G_n$.

:::atom nt.modular.korselt | When the $n$-th power fixes every class modulo $n$
Let $n \ge 1$. Then $a^n \equiv a \pmod n$ for every integer $a$ if and only if $n$ is a product of different primes $p$ and $p - 1$ divides $n - 1$ for each of them.
:::

(The number $1$ is the product of no primes.) So we look for different primes with a product $n$ such that each $p - 1$ divides $n - 1$. Two primes will not do, and one of the problems below says why. With three it is possible:

$$\begin{gathered}561 = 3 \cdot 11 \cdot 17, \\ 560 = 2 \cdot 280 = 10 \cdot 56 = 16 \cdot 35 .\end{gathered}$$

So $a^{561} \equiv a \pmod{561}$ for every integer $a$, and $561$ is composite. A composite number $n$ with $a^n \equiv a \pmod n$ for every integer $a$ is called a *Carmichael number*. [Whoever tests a number for being prime][^test] by looking whether $a^n \equiv a$ is deceived by them, whichever $a$ they take.

[^test]: *One direction only.* If $a^n \not\equiv a \pmod n$ for some $a$, then $n$ is not a prime, and one knows it without a single factor. If the congruence holds for all $a$, one knows only what the theorem says.

:::pause
$1729 = 7 \cdot 13 \cdot 19$ is another one. The three primes are $6 + 1$, $12 + 1$ and $18 + 1$. Can one make more of this pattern?
+++
Let $k \ge 1$ be an integer for which $6k + 1$, $12k + 1$ and $18k + 1$ are all prime, and $n$ their product. Multiplied out, $n - 1 = 36k(36k^2 + 11k + 1)$. This is divisible by $6k$, by $12k$ and by $18k$. So $n$ is a Carmichael number. For $k = 1$ it is $1729$, and [the next one is $294409$](/atom/nt.modular.eg-chernick) for $k = 6$, the product of $37$, $73$ and $109$. For $k = 2, 3, 4, 5$ one of the three is $25$, $55$, $25$ and $91$, and none of these is prime.
:::

In 1994 W. R. Alford, Andrew Granville and Carl Pomerance proved that there are infinitely many Carmichael numbers. Whether the pattern with $k$ gives infinitely many, nobody knows.

::drills pass

:::write whole-proof proof | The largest modulus, with nothing in front of you
Let $n \ge 2$ and $m \ge 1$. Prove that $a^n \equiv a \pmod m$ holds for every integer $a$ if and only if $m$ is a product of different primes $p$ for which $p - 1$ divides $n - 1$. You may use Fermat's theorem, and that modulo each prime $p$ there is a class $g \ne 0$ for which $g^j = 1$ with $j \ge 0$ holds exactly if $p - 1$ divides $j$.
+++ hint
For one direction choose two values of $a$ for each prime factor of $m$. For the other one take one prime factor at a time.
+++
Let the congruence hold for every $a$. If $p^2$ divides $m$, then $p^n \equiv p \pmod{p^2}$. As $n \ge 2$, $p^2$ divides $p^n$, so it divides $p$, which is false. So $m$ is a product of different primes. Let $p$ be one of them, and let $g \ne 0$ be a class modulo $p$ for which $g^j = 1$ only if $p - 1$ divides $j$. From $g^n = g$ follows $g^{n-1} = 1$, since $g$ has an inverse. So $p - 1$ divides $n - 1$.

Conversely let $m$ be such a product, $p$ one of the primes and $a$ an integer. If $p$ divides $a$, it divides $a^n - a$. If not, then $a^{p-1} \equiv 1 \pmod p$, so $a^{n-1} \equiv 1$ and $a^n \equiv a$. So each of the different primes divides $a^n - a$, and so does their product $m$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To be divisible by a product of different primes means to be divisible by each of them. So ask each prime by itself what it wants.
- The prime $p$ wants only that $p - 1$ divides $n - 1$. Several such wishes are fulfilled by one common multiple, which may be much smaller than the product.
- To show that a list of moduli is complete, look for test numbers that notice every failure. Here each prime factor $p$ of the modulus has two of them: $p$ itself, and a primitive root modulo $p$.
- If the square of a prime divides the modulus, then no exponent $n \ge 2$ gives every number back.
- Fermat's congruence does not characterise the primes, not even if it holds for all $a$.
:::

## Problems

::problem x.nt.modular.three-primes

:::write squares-return proof | The squares come back
Find the greatest integer that divides $a^6 - a^2$ for every integer $a$. Why may it have a square factor?
+++ hint
Compute the number for $a = 2$, and test each prime power in it.
+++
It is $60 = 4 \cdot 3 \cdot 5$. For $a = 2$ the number is $64 - 4 = 60$, so no larger number will do. We have $a^6 - a^2 = a^2(a^4 - 1)$. If $a$ is even, $4$ divides $a^2$. If $a$ is odd, $a^2 \equiv 1 \pmod 4$, and $4$ divides $a^4 - 1$. If $3$ does not divide $a$, then $a^2 \equiv 1 \pmod 3$, so $3$ divides $a^4 - 1$. If $5$ does not divide $a$, then $5$ divides $a^4 - 1$. And if $3$ or $5$ divides $a$, it divides $a^2$. So $4$, $3$ and $5$ always divide it.

The first test fails here: the difference $p^6 - p^2$ is divisible by $p^2$. In $a^n - a$ the second term has only one factor $a$.
:::

:::write smallest-exponent proof | The smallest exponent
Show that $12$ is the smallest $k \ge 1$ with $a^k \equiv 1 \pmod{2730}$ for all integers $a$ that are coprime to $2730$. How large is the smallest one for a product $m$ of different primes $p_1, \dots, p_s$ with $s \ge 1$?
+++ hint
Find one $a$ that asks for all of $12$. The Chinese remainder theorem lets you prescribe its remainders.
+++
In general it is the least common multiple $L$ of the numbers $p_i - 1$. If $a$ is coprime to $m$, then $a^{p_i - 1} \equiv 1 \pmod{p_i}$, so $a^L \equiv 1$ modulo each $p_i$, and so modulo $m$. Conversely let $a^k \equiv 1$ for all such $a$. Choose $a$ so that for each $i$ it is a primitive root modulo $p_i$. By the Chinese remainder theorem there is such an $a$, and it is coprime to $m$. Then each $p_i - 1$ divides $k$, so $L$ divides $k$. For $2730$ the least common multiple of $1, 2, 4, 6, 12$ is $12$.
:::
