---
id: dev.nt.remainders.power-classes.eleven-hours
title: Which modulus shows that an equation has no solution?
status: draft
commission: the reading "when-one-clock-forbids" of the inquiry "remainders" in docs/proposals/levels/designs/remainders.yaml
mathematics: dev.nt.remainders.power-classes.eleven-hours/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Is $33$ a sum of three cubes of integers, if negative ones are allowed? For a long time nobody knew. In 2019 Andrew Booker let computers search for weeks, and they found

$$\begin{aligned}33 = {} & 8866128975287528^3 \\ & {} + (-8778405442862239)^3 \\ & {} + (-2736111468807040)^3 .\end{aligned}$$

And $32$? No computer will ever find three cubes for it. Every integer is $3k + r$ with $r = 0$, $1$ or $-1$, and

$$\begin{aligned}(3k + r)^3 &= 27k^3 + 27k^2r + 9kr^2 + r^3 \\ &\equiv r^3 = r \pmod 9 .\end{aligned}$$

So a cube is $0$, $1$ or $-1$ modulo $9$, and three cubes add up to one of the numbers from $-3$ to $3$. But $32 = 36 - 4$.

:::atom nt.remainders.three-cubes | Numbers that are not a sum of three cubes
If $n \equiv 4$ or $n \equiv 5 \pmod 9$, there are no integers $x, y, z$ with $x^3 + y^3 + z^3 = n$.
:::

This took two lines, once somebody had said "[take the modulus $9$][^nine]". An equation between integers [holds modulo every number](/read/dev.nt.division.linear-congruence.what-remainders-keep), so a single modulus without a solution is enough. But there are infinitely many moduli.

[^nine]: ![nine]
  Nine classes. The dark ones are cubes. Sums of three cubes reach also the light ones, but never $4$ and $5$.

:::pause
Modulo $7$ the cubes are $0$, $1$ and $-1$ too. Would $7$ have done as well for the number $32$?
+++
No. $32 \equiv 4 \equiv -3 \pmod 7$, and $-3 = (-1) + (-1) + (-1)$. The numbers from $-3$ to $3$ are seven consecutive numbers, so three cubes reach *every* class modulo $7$.
:::

## Try some moduli

Does the equation

$$y^5 = x^2 + 4$$

have a solution in integers? We try one modulus after the other.

| modulus | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ |
|---|---|---|---|---|---|---|---|---|---|
| $x$ | $1$ | $0$ | $1$ | $0$ | $1$ | $0$ | $1$ | $0$ | $3$ |
| $y$ | $1$ | $1$ | $1$ | $4$ | $5$ | $2$ | $5$ | $7$ | $3$ |

There is always a solution, for example $2^5 = 32 \equiv 4 \pmod 7$. Perhaps these numbers are too small. A large modulus keeps more of a number, so it should know more. Take $1000$, which keeps the last three digits of a number that is not negative. But $761^2 + 4 = 579125$, and $125^5$ also ends in $125$. So $1000$ does not forbid the equation. (It only restricts $x$ and $y$.)

:::write guess line
Which modulus would you try next, and why?
:::

Now we ask the other way round. What was good about $9$? Modulo $9$ there are nine classes, and only three of them are cubes. The classes $1$, $4$ and $7$ have the same cube, and so do $2$, $5$ and $8$, and also $0$, $3$ and $6$. *A modulus can forbid something if the powers in the equation take few values.* So we have to count powers.

## Where powers are few

Let $p$ be a prime number. We want to know how many of the classes $1, 2, \dots, p - 1$ are $n$-th powers. There is a wonderful help: [all these classes are the powers of a single one][^root], $1, g, g^2, \dots, g^{p-2}$. If $x = g^s$, then $x^n = g^{ns}$. Multiplying has become adding, and to take the $n$-th power means to multiply the exponent by $n$, modulo $p - 1$.

[^root]: *A primitive root.* [Why there is always such a $g$](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime) is another story. We have $g^i = g^j$ exactly if $i \equiv j \pmod{p - 1}$.

Take $p = 11$ and $n = 5$. The exponents live on a clock with ten hours. Five times an exponent [is $0$ or $5$][^ten], for the multiples of $5$ on this clock are only these two. So there are only two fifth powers besides $0$: they are $g^0 = 1$ and $g^5$, whose square is $1$, so $g^5 = -1$.

[^ten]: ![ten]
  The exponents modulo $10$. To multiply by $5$ sends every even one to $0$ and every odd one to $5$.

For $n = 3$ it is different. We have $\gcd(3, 10) = 1$, so multiplying by $3$ only rearranges the ten hours. Modulo $11$ every class is a cube.

In general let $c = g^t$. That $x^n = c$ means

$$ns \equiv t \pmod{p - 1} ,$$

and we know [how many solutions such a congruence has](/read/dev.nt.division.linear-congruence.what-remainders-keep). With $d = \gcd(n, p - 1)$ there are $d$ of them if $d$ divides $t$, and none otherwise.

:::atom nt.remainders.power-classes | Which classes are $n$-th powers
Let $p$ be a prime, let $n \ge 1$, and let $d = \gcd(n, p - 1)$. Let $c$ be a class modulo $p$ other than $0$.

(a) The class $c$ is an $n$-th power if and only if $c^{(p-1)/d} = 1$.

(b) Exactly $\frac{p-1}d$ classes other than $0$ are $n$-th powers.

(c) If $c$ is an $n$-th power, it is the $n$-th power of [exactly $d$][^fibres] classes.
:::

[^fibres]: *Each value equally often.* On the classes other than $0$ the map $x \mapsto x^n$ is a homomorphism $f$ of groups. We have $f(x) = f(a)$ exactly if $f(a^{-1}x) = 1$. So the elements with the value $f(a)$ form [a coset of the kernel](/atom/grp.homs.fibres-of-homomorphism), and there are as many of them as elements in the kernel.

:::pause
We have shown that $c = g^t$ is an $n$-th power exactly if $d$ divides $t$. But in general $t$ depends on which $g$ we choose. How does (a) test whether $d$ divides $t$ without choosing a $g$?
+++
$c^{(p-1)/d} = g^{t(p-1)/d}$. This is $1$ exactly if $p - 1$ divides $t \cdot \frac{p-1}d$, and that means that $\frac td$ is an integer. So one power of $c$ tells whether $d$ divides $t$, and $g$ is no longer needed. For squares modulo an odd prime we have $d = 2$, and one takes the power $\frac{p-1}2$. Modulo $2$ the only class other than $0$ is $1$, and it is a square.
:::

::drills count

So among the classes other than $0$ the share of the $n$-th powers is $\frac1d$. It does not depend on the size of $p$, only on what $n$ and $p - 1$ have in common. If $\gcd(n, p - 1) = 1$, every class is an $n$-th power, and $x^n$ takes all values. A small share makes a modulus worth trying. In our equation $y$ stands only on the left and $x$ only on the right. So the modulus forbids the equation exactly if the two sides have no value in common. (If the same unknown stands on both sides, a common value is not enough: modulo $3$ both sides of $x^2 = x^2 + 1$ take the value $1$, but never for the same $x$.) For fifth powers the first prime with $5 \mid p - 1$ is $11$.

Modulo $11$ the fifth powers are $0, 1, -1$. If $y^5 = x^2 + 4$, then $x^2 = y^5 - 4$ is one of $7, 8, 6$. [But the squares are][^meet] $0, 1, 3, 4, 5, 9$. So the equation has no solution modulo $11$, and none in integers.

[^meet]: ![meet]
  The clock with eleven hours. The dark points are the squares, the rings are the numbers $y^5 - 4$. No ring lies on a dark point.

:::pause
Why does each modulus from $2$ to $10$ allow at least one solution? Use that $\gcd(5, \varphi(m)) = 1$ for each of them. (The number $\varphi(m)$ counts the classes modulo $m$ that have an inverse, and [for such a class](/read/dev.grp.cosets.fermat-euler.what-powers-do) $c^{\varphi(m)} = 1$.)
+++
There is a $u \ge 1$ with $5u \equiv 1 \pmod{\varphi(m)}$. If $c$ has an inverse, then $(c^u)^5 = c$. So every such class is a fifth power. It is enough to find an $x$ for which $x^2 + 4$ has an inverse modulo $m$, and the table shows one each time.
:::

There is a second kind of good moduli, and $9$ belongs to it. Modulo $3$ every class is a cube, because $\gcd(3, 2) = 1$. Modulo $9$ there are $\varphi(9) = 6$ classes with an inverse, and $6$ is a multiple of $3$. So *for $n$-th powers try the primes $p$ for which $p - 1$ is a small multiple of $n$, and powers of the primes that divide $n$*: for cubes $7$, $13$ and $9$, for fourth powers $5$, $13$ and $16$, for fifth powers $11$, $31$ and $25$.[^units]

[^units]: *The powers of primes need a look of their own,* since the count above is for primes. Among the classes with an inverse the cubes modulo $9$ are only $\pm1$. Modulo $16$ the fourth power of an odd number is $1$, and that of an even number is $0$. Modulo $25$ the fifth power of a multiple of $5$ is $0$. Write every other $x$ as $r + 5t$ with $r = \pm1$ or $r = \pm2$. Then $x^5 \equiv r^5$, and this is $\pm1$ or $\pm7$.

In the next picture you can write an equation yourself.

::live nt-remainders/own-equation

:::recall guess
Look back at your guess.
:::

::drills choose

## One prime at a time

The modulus $33$ forbids the equation $y^5 = x^2 + 4$ as well, and so do $22$ and $110$. Of course: a solution modulo $33$ would be one modulo $11$. Could it also happen that $33$ forbids an equation which neither $3$ nor $11$ forbids?

Suppose that $(x, y)$ is a solution modulo $3$ and $(x', y')$ is one modulo $11$. By the [Chinese remainder theorem](/read/dev.nt.division.linear-congruence.what-remainders-keep) there is a number $X$ with $X \equiv x \pmod 3$ and $X \equiv x' \pmod{11}$, and a number $Y$ in the same way. Then $3$ and $11$ both divide the difference of the two sides, and so does $33$. Every pair of solutions is pasted together to one solution, and each solution comes from one pair.

:::atom nt.remainders.one-prime-power | Solutions modulo coprime numbers multiply
For polynomials with integer coefficients in $k \ge 1$ variables let $N(m)$ be the number of their common zeros modulo $m$.

(a) If $m$ and $m'$ are coprime, then $N(mm') = N(m) N(m')$.

(b) If $N(m) = 0$, then $N(p^e) = 0$ for one of the prime powers $p^e$ into which $m$ is factored.
:::

So one never has to try $33$ or $1000$. [Prime powers are enough][^powers].

[^powers]: *But not primes.* Modulo $3$ every class is a sum of three cubes, and $9$ sees that $32$ is not, but $3$ does not. Modulo $2$ every number is a sum of two squares, and $4$ sees that $3$ is not, but $2$ does not. And no other prime helps: $x^2 + y^2 = 3$ has a solution modulo every prime. For an odd prime $p$ the squares fill $\frac{p+1}2$ classes, and so do the numbers $3 - y^2$. Together that is more than $p$, so the two sets meet.

::drills pieces

## A modulus that forbids nothing

Now a famous equation, $x^n + y^n = z^n$. Here no modulus can forbid anything, since $0, 0, 0$ is a solution. Is a modulus useless then?

Take $n = 2$ and the modulus $5$. The squares are $0, 1, -1$. Suppose that $5$ divides none of the three numbers $x, y, z$. Then $x^2 + y^2 - z^2$ is a sum of three terms, and each of them is $1$ or $-1$ modulo $5$. Such a sum is one of $3, 1, -1, -3$. It cannot be $0$ modulo $5$. So *in every right triangle with integer sides at least one side is a multiple of $5$*: $3, 4, 5$ and $8, 15, 17$ and $20, 21, 29$.

:::pause
What did we use about $5$? For which prime modulus larger than $3$ is every cube $0$, $1$ or $-1$?
+++
That a square of a class other than $0$ is $1$ or $-1$, and that the modulus is larger than $3$. The square $x^2$ has the square $x^4 = 1$, since $4 = 5 - 1$. For cubes we want $x^3 = \pm1$, so $x^6 = 1$, for every $x \ne 0$. Take a primitive root $g$ modulo $p$ for $x$: from $g^6 = 1$ follows that $p - 1$ divides $6$, and as $p > 3$, we have $p = 7$. Modulo $7$ it is true by Fermat's theorem. (Among the moduli that are not prime $9$ does it too.)
:::

:::atom nt.remainders.one-is-divisible | One of the three is a multiple of $q$
Let $n \ge 2$, and let $q = 2n + 1$ be a prime. If $x, y, z$ are integers with $x^n + y^n = z^n$, then $q$ divides at least one of them.
:::

This does not decide whether there are solutions with $x, y, z \ne 0$. It says something about every solution, before one is known. [A modulus can know something without forbidding anything.][^fermat]

[^fermat]: *It cannot go on for ever.* One would like infinitely many primes $p$ whose remainders alone show that $p$ divides one of the three numbers. Then some number would be $0$. But for each exponent there are [only finitely many such primes](/atom/comb.ramsey.fermat). For $n = 5$ the ones below $500$ are $2, 11, 41, 71$ and $101$. A computer finds them quickly: if $p$ divides none of $x, y, z$, one can divide by $z^5$. So for each $p$ one lists the fifth powers other than $0$ and looks for two of them with the sum $1$. The same one may be taken twice, as in $2 + 2 \equiv 1$ modulo $3$.

::drills signs

:::write whole-proof proof | Counting powers, with nothing in front of you
Let $p$ be a prime, $n \ge 1$, and $d = \gcd(n, p - 1)$. Prove that exactly $\frac{p-1}d$ of the classes $1, \dots, p - 1$ are $n$-th powers modulo $p$, and that each of them is the $n$-th power of exactly $d$ classes. You may use that there is a class $g$ for which $1, g, \dots, g^{p-2}$ are all these classes, each once, and that $g^{p-1} = 1$.
+++ hint
Write $x = g^s$ and $c = g^t$. What does $x^n = c$ say about $s$ and $t$?
+++
Let $x = g^s$ and $c = g^t$. Two powers $g^i$ and $g^j$ are equal exactly if $i \equiv j \pmod{p-1}$. So $x^n = c$ holds exactly if $ns \equiv t \pmod{p - 1}$. The class $0$ is no solution, since $c \ne 0$.

This congruence has a solution $s$ exactly if $d$ divides $t$, and then its solutions form $d$ classes modulo $p - 1$. Different classes of $s$ give different $x$. So each $n$-th power other than $0$ comes from exactly $d$ classes.

The $n$-th powers other than $0$ are the $g^t$ with $0 \le t \le p - 2$ and $d \mid t$. As $d$ divides $p - 1$, there are $\frac{p-1}d$ such numbers $t$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One modulus without a solution is a proof that there is no solution. That one modulus has a solution does not in general show that there is one in integers.
- A modulus is worth trying if the powers in the equation take only a small share of its classes. If the two sides have no value in common, it forbids the equation. If they have one and share no unknown, there is a solution for this modulus. For $n$-th powers try primes $p$ for which $p - 1$ is a small multiple of $n$, and powers of the primes that divide $n$.
- Modulo a prime, treat the class $0$ by itself, and write the others as powers of one class $g$. Then taking a power multiplies the exponent, and $x^n = c$ with $c \ne 0$ becomes a linear congruence.
- Prime powers are enough. What $m$ and $m'$ allow, $mm'$ allows, if they are coprime.
- A modulus that forbids nothing may still say something about every solution.
:::

## Problems

:::write two-cubes proof | Two cubes
(a) Which remainders modulo $7$, and which modulo $9$, can a sum of two cubes of integers have?

(b) Show that among any $63$ consecutive integers at most $25$ are sums of two cubes of integers.
+++ hint
For (b) paste together: how many classes modulo $63$ are left?
+++
(a) A cube is $0, 1$ or $-1$ modulo $7$ and modulo $9$. So two cubes add up to one of $-2, -1, 0, 1, 2$, and all five values occur. These are five classes modulo $7$, all but $3$ and $4$, and five classes modulo $9$, all but $3, 4, 5, 6$.

(b) If $n$ is a sum of two cubes, its remainder modulo $7$ is one of five and its remainder modulo $9$ is one of five. A class modulo $63$ is determined by the two remainders. So at most $25$ classes modulo $63$ contain sums of two cubes, and $63$ consecutive integers contain one member of each class.
:::

:::write higher-powers proof | Why the primes that divide $n$ are special
Let $p$ be a prime that does not divide $n \ge 1$, and let $c$ be an integer that $p$ does not divide. Prove: if $x^n \equiv c \pmod p$ has a solution, then $x^n \equiv c \pmod{p^e}$ has one for every $e \ge 1$.

So if $p$ divides neither $n$ nor $c$, one sees modulo $p$ whether $c$ is an $n$-th power modulo $p^e$. The root itself may have to be changed on the way. If $p$ divides $n$, as $3$ does for cubes, $p^e$ may know more.
+++ hint
Let $x^n \equiv c \pmod{p^k}$. Try $x + tp^k$, and choose $t$.
+++ hint
$(x + tp^k)^n \equiv x^n + n x^{n-1} t p^k \pmod{p^{k+1}}$.
+++
We go from $p^k$ to $p^{k+1}$. Let $x^n = c + ap^k$ with an integer $a$. By the binomial theorem

$$\begin{aligned}(x + tp^k)^n &= x^n + nx^{n-1}tp^k + (\text{a multiple of } p^{2k}) \\ &\equiv c + (a + nx^{n-1}t)\,p^k \pmod{p^{k+1}} ,\end{aligned}$$

since $2k \ge k + 1$. So we need $nx^{n-1}t \equiv -a \pmod p$. The prime $p$ does not divide $n$. It does not divide $x$ either, because it does not divide $c$. So $nx^{n-1}$ has an inverse modulo $p$, and there is such a $t$. Starting from $k = 1$ we reach every $e$.
:::

::problem x.nt.remainders.fourth-powers
