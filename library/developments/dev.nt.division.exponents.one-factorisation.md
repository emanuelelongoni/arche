---
id: dev.nt.division.exponents.one-factorisation
title: Why can a number not be factored in two ways?
status: draft
commission: the reading "why-one-factorisation" of the inquiry "division" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.division.exponents.one-factorisation/checks/
mathematics: dev.nt.division.exponents.one-factorisation/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Imagine a world with fewer numbers. There are only $1, 5, 9, 13, 17, 21, \dots$, the positive integers that leave the remainder $1$ on division by $4$. One can still multiply there, for the product of two such numbers is again such a number.

In this world $45 = 5 \cdot 9$ can be split, and then it is over. The number $9$ cannot be split any further, because there is no $3$ in this world. Nor can $5$.

:::pause
Split $441$ in this world, until nothing can be split any more. Is there only one way?
+++
There are two: $441 = 9 \cdot 49$, and $441 = 21 \cdot 21$. None of $9$, $21$ and $49$ can be split, because $3$ and $7$ are missing.
:::

In our world everybody believes that this cannot happen. Whoever finds $441 = 3 \cdot 3 \cdot 7 \cdot 7$ is sure that nobody else will find other primes. But the smaller world shows that this is not a matter of course. [It must have a reason][^hidden], and the reason must be something that the smaller world lacks.

[^hidden]: ![hidden]
  Two ways to join $3, 3, 7, 7$ in pairs. The numbers in rings do not exist in the small world, so nobody there can see why the two products agree.

:::write guess line
What do the ordinary numbers have that the numbers $1, 5, 9, 13, \dots$ do not have, and that could protect them? Guess in one line.
:::

::drills worlds

::live nt-division/small-world

## Splitting comes to an end

A *prime number* is an integer greater than $1$ whose only positive divisors are $1$ and itself. Two things have to be shown: that every number is a product of primes, and that there is only one such product. The first is the easy half.

:::atom nt.primes.prime-divisor | The least divisor is prime
Let $n \ge 2$ be an integer. The least divisor of $n$ that is greater than $1$ is a prime number.
:::

For call it $d$. If $d$ had a positive divisor other than $1$ and $d$, this would be a smaller divisor of $n$, and greater than $1$.

So from every $n \ge 2$ we can split off a prime, then another one from what is left, and so on. What is left becomes smaller each time, so it comes to an end, and $n$ is a product of primes. A prime alone counts as a product with one factor, and $1$ as the product with none.

The small world has its splittings too, and for the same reason: the parts are smaller than the whole. What it does not have is the other half.

## First reason: a prime cannot be shared out

Suppose that a number has been written as a product of primes twice,

$$p_1 p_2 \cdots p_k = q_1 q_2 \cdots q_l .$$

Take $p_1$. It divides the left side, so it divides the right side. If we knew that it divides *one of the factors* there, say $q_j$, we would be done. For $q_j$ is prime and $p_1 \ne 1$, so $p_1 = q_j$. We could cancel both, and go on with $p_2$, until nothing is left on one side. Then nothing is left on the other side either, because no product of one or more primes is $1$.

In the small world this is where it goes wrong. There $9$ divides $21 \cdot 21$, with the quotient $49$, but it does not divide $21$. One $3$ of it comes from the first factor, and the other from the second.

We have met what we need. [A number that divides $ab$ and is coprime to $a$ divides $b$][^euclid]. Let $p$ be a prime that divides $ab$ and does not divide $a$. The only positive divisors of $p$ are $1$ and $p$, and $p$ does not divide $a$. So $p$ and $a$ are coprime, and $p$ divides $b$. If there are more than two factors, split off one at a time.

[^euclid]: [Euclid's lemma](/read/dev.nt.division.linear-equation.reached-from-two), and its proof was one line. For coprime $p$ and $a$ there are integers with $px + ay = 1$. Multiply by $b$: both terms in $b = p(xb) + (ab)y$ are multiples of $p$.

:::atom nt.division.coprime-divisor | A prime divides one of the factors
If a prime number divides a product of integers, it divides at least one of the factors.
:::

:::atom grp.series.arithmetic-from-jordan-holder | Unique factorisation
Every integer $n \ge 1$ is a product of primes, and in only one way, up to the order of the factors.
:::

:::pause
We have used the lemma to prove the theorem. Now go back. Suppose that somebody has proved the theorem in some other way. Can they prove from it, without anything else about divisors, that a prime $p$ which divides $ab$ divides $a$ or $b$? Let $a$ and $b$ be positive.
+++
Let $ab = pc$. Write $a$ and $b$ as products of primes. Together these primes give one factorisation of $ab$. The prime $p$ and the primes of $c$ give another. There is only one, so $p$ is among the primes of $a$ or among those of $b$.

So the lemma is not merely a tool for the theorem. The two say the same, and this is so [in every world of positive numbers][^same] in which one can multiply.
:::

[^same]: *A tool, or the thing itself?* Take any set of positive integers that contains $1$ and all products of its members. Say that one member *divides* another if the quotient is a member too. Then splittings are unique if and only if a member that cannot be split, and divides a product of two members, always divides one of the two.

## Second reason: subtract

The theorem speaks only of multiplying. The proof went through $px + ay = 1$, where one also adds. Is there no shorter way? There is one that needs no word about common divisors.

Suppose that some number has two factorisations. Then there is a *least* one. No prime can stand on both sides, for if we cancelled it, a smaller number would be left with two factorisations.

Let us look at such a number. Say that somebody claims

$$5 \cdot p_2 \cdots p_k = 11 \cdot 13 \cdot 17 ,$$

that this is the least number with two factorisations, and that they have hidden the other primes. [Take away $5 \cdot 13 \cdot 17$ on both sides][^strip]. On the right this leaves $6 \cdot 13 \cdot 17$. On the left it leaves a multiple of $5$. So there is a smaller number which is

$$2 \cdot 3 \cdot 13 \cdot 17 \qquad\text{and also}\qquad 5 \cdot (\dots) .$$

[^strip]: ![strip]
  The whole rectangle has $11 \cdot 221$ squares, and that should be a multiple of $5$. The shaded strip has $5 \cdot 221$. So the light part, $6 \cdot 221$, should be a multiple of $5$ too.

But the smaller number has only one factorisation. It is $2 \cdot 3 \cdot 13 \cdot 17$, and there is no $5$ in it. The claim was false.

Does this always work? Let the least number with two factorisations be $n = p_1 \cdots p_k = q_1 \cdots q_l$. It is not $1$, so there are primes on both sides. Let $p_1 < q_1$. If it is the other way round, exchange the two sides. Take away $p_1 q_2 \cdots q_l$:

$$m = (q_1 - p_1)\, q_2 \cdots q_l .$$

This is positive, smaller than $n$, and a multiple of $p_1$. So it has only one factorisation, and $p_1$ occurs in it. But it consists of the primes of $q_1 - p_1$ and of $q_2, \dots, q_l$, and $p_1$ is none of the latter. So $p_1$ divides $q_1 - p_1$, and therefore $q_1$. A prime does not divide another prime. There is no such number $n$.

## What each of them uses

A proof of a true theorem should break in a world where the theorem is false. If it does not, it has a hole. So let us run both proofs in the world of $1, 5, 9, 13, \dots$

:::pause
Find for each proof the first thing that the small world cannot provide.
+++
The first proof needs $px + ay = 1$. For $9$ and $21$ there are no such integers, even if one allows all integers for $x$ and $y$, because $3$ divides both numbers. That $9$ and $21$ have no common divisor *in their world* except $1$ does not help.

The second proof subtracts. The difference of two numbers with the remainder $1$ is a multiple of $4$, and this world has none.
:::

That a proof stops does not yet mean that the theorem is false. In the world of all odd positive integers one cannot subtract either, for the difference of two odd numbers is even. But factorisation is unique there, because it is the ordinary one. A proof that stops shows only what it needs.

::live nt-division/small-world show=many

::proofs two-reasons

The [two reasons][^descent] go different ways. The first finds a statement about *one* prime and *one* product, and it can be taken to other systems of numbers in which one can divide with a small remainder. There are many, and the polynomials in one variable with rational coefficients are one of them. The second is shorter, but it needs the order of the positive integers: for a least number, and for $p_1 < q_1$.

[^descent]: *The same ground.* A list of positive integers in which each is smaller than the one before must end. In the first proof these are the remainders in Euclid's algorithm, in the second the numbers with two factorisations.

There is even [a third proof](/atom/grp.series.arithmetic-from-jordan-holder.comparison), for readers who know groups. It reads a number as the size of a group and its primes as the sizes of the pieces.

One should not think that only worlds with holes are in danger. Admit a new number $\sqrt{-5}$, whose square is $-5$, beside the integers, and add, subtract and multiply as usual. Then [$21 = 3 \cdot 7 = (1 + 2\sqrt{-5})(1 - 2\sqrt{-5})$](/atom/nt.ideals.eg-twenty-one), and none of the four factors can be split, except by taking out a factor $-1$. We do not prove this here. What this world lacks is division with a small remainder.

::drills proofs

:::recall guess
This was your guess. Is it one of the two reasons, or a third?
:::

## A number is a list

Now that the primes of a number are fixed, we may count them.

:::atom nt.division.exponent | The exponent of a prime
Let $p$ be a prime and $n \ne 0$ an integer. The *exponent* of $p$ in $n$, written $v_p(n)$, is the largest $e \ge 0$ for which $p^e$ divides $n$.
:::

For positive $n$ this is the number of times that $p$ occurs among the primes of $n$. It occurs at least $e$ times if $p^e$ divides $n$, because $p^e$ times the primes of the quotient is the only factorisation.

:::aloud
$v_p(n)$ | v p of n, or: the exponent of p in n
:::

So $360 = 2^3 \cdot 3^2 \cdot 5$ has $v_2 = 3$, $v_3 = 2$, $v_5 = 1$, and all other exponents are $0$. The list of its exponents says everything about a positive number, and questions about multiplying become questions about adding and comparing.

:::atom nt.division.exponents | Calculating with exponents
Let $m$ and $n$ be positive integers.

- $v_p(mn) = v_p(m) + v_p(n)$ for every prime $p$.
- $m$ divides $n$ if and only if $v_p(m) \le v_p(n)$ for every prime $p$.
- In $\gcd(m, n)$ each prime has the smaller of its two exponents, and in the least common multiple the larger one.
:::

The first line holds because the primes of $mn$ are those of $m$ and those of $n$ together. So if $n = mk$, no exponent of $m$ is larger than that of $n$. If this is so, the missing factors $p^{v_p(n) - v_p(m)}$ make up $\frac nm$, and that is the second line. For the third, a common divisor has at each prime at most the smaller exponent, and a common multiple at least the larger one. Both bounds are reached.

:::pause
Put the divisors of $360$ into space, with the exponent of $2$ as the first coordinate, that of $3$ as the second and that of $5$ as the third. How many positive divisors are there, and what do they look like?
+++
The first coordinate can be $0, 1, 2, 3$, the second $0, 1, 2$ and the third $0, 1$. So there are $4 \cdot 3 \cdot 2 = 24$ divisors, and [they fill a box][^box]. One divisor divides another if none of its coordinates is larger.
:::

[^box]: ![box]
  The $24$ divisors of $360$. The numbers $18$ and $20$ are two corners of a smaller box. Its innermost corner is $\gcd(18, 20) = 2$, and its outermost corner the least common multiple $180$.

Whoever has seen [what a product knows of its factors](/read/dev.cat.products.comparison.known-by-arrows) has met the greatest common divisor in another role, as a *product*. Here one sees how it is made: prime by prime, the smaller of two numbers.

### Sums are harder

Exponents like products. About a sum they know less. Let $m$ and $n$ be integers other than $0$. If $m$ ends in two zeros and $n$ in five, then $m + n$ ends in exactly two. If both end in two zeros, the sum can end in more: $300 + 700 = 1000$. It is the same for a prime $p$. *If $v_p(m) < v_p(n)$, then $v_p(m + n) = v_p(m)$.* For $p^{v_p(m)}$ divides both, and the next power of $p$ divides $n$ and not $m$. If the two exponents are equal, one knows in general only that $v_p(m + n)$ is at least as large, or that $m + n = 0$.

::drills exponents

## Roots

Is $\sqrt{12}$ *rational*, that is, a fraction of two integers? Let $r$ be a positive fraction. Write it as $\frac ab$ and put $v_p(r) = v_p(a) - v_p(b)$. This does not change if the fraction is reduced. Exponents may now be negative, and $v_p(r^2) = 2\,v_p(r)$. So *all exponents of the square of a positive fraction are even*. But $12 = 2^2 \cdot 3$ has the exponent $1$ at $3$. So $\sqrt{12}$ is not rational.

:::atom nt.approx.root-n | Which integers have a rational square root?
Let $n \ge 0$ be an integer. If $\sqrt n$ is rational, then it is an integer.
:::

For $n = 0$ the root is $0$. Let $n > 0$ and $n = r^2$ with a positive fraction $r$. Then $2\,v_p(r) = v_p(n) \ge 0$ for every prime $p$. So no exponent of $r$ is negative, and $r$ is an integer.

::drills roots

:::write whole-proof proof | The theorem, with nothing in front of you
Show that no positive integer has two different factorisations into primes, where the order does not count. Choose one of the two proofs. If it is the first, you may use that for coprime integers $p$ and $a$ there are integers $x$ and $y$ with $px + ay = 1$.
+++ hint
First proof: show that a prime which divides $ab$ and not $a$ divides $b$.
+++ hint
Second proof: take the least number with two factorisations $p_1 \cdots p_k = q_1 \cdots q_l$ and $p_1 < q_1$. What can you subtract, so that both sides stay visible as products?
+++
*First proof.* Let a prime $p$ divide $ab$ and not $a$. The positive divisors of $p$ are $1$ and $p$, so $p$ and $a$ are coprime, and $px + ay = 1$ for some integers $x$ and $y$. Then $b = p(xb) + (ab)y$ is a multiple of $p$. If there are more factors, split off one at a time. So a prime that divides a product divides one of the factors.

Let $p_1 \cdots p_k = q_1 \cdots q_l$, where all $p_i$ and $q_j$ are prime. If $k = 0$, the product is $1$, and no prime divides $1$, so $l = 0$. If $k \ge 1$, then $l \ge 1$ for the same reason, $p_1$ divides some $q_j$, and since $q_j$ is prime, $p_1 = q_j$. Cancel both. The shorter products are equal, and by induction on $k$ they have the same factors.

*Second proof.* Suppose that there are such numbers, and let $n = p_1 \cdots p_k = q_1 \cdots q_l$ be the least. Then $n > 1$. No $p_i$ equals a $q_j$, since cancelling it would give a smaller number with two factorisations. Let $p_1 < q_1$, and put $m = n - p_1 q_2 \cdots q_l = (q_1 - p_1)\,q_2 \cdots q_l$. Then $1 \le m < n$, so $m$ has only one factorisation. Since $p_1$ divides $m$, it occurs in it. It is none of $q_2, \dots, q_l$, so it is a prime factor of $q_1 - p_1$. Then $p_1$ divides $q_1$, and $p_1 = q_1$, a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something seems to be a matter of course, look for a world in which it is false.
- Run a proof in that world. The line where it stops shows what the proof needs.
- "Cannot be split" and "divides one of the factors whenever it divides a product" are two properties. That they agree for integers greater than $1$ is a theorem.
- Whoever has found the least counterexample should try to make a smaller one.
- For questions about products, write down the exponents and forget the number.
:::

## Problems

::problem x.nt.division.square-cube

:::note
![spiral]
Once round is an octave. One line further out is an octave higher. The points are $0$ to $12$ pure fifths above the first note. The last one comes near the direction of the first and misses it.
:::

:::write never-in-tune proof | Why a piano is never in tune
Two notes go well together if their frequencies are in a simple ratio. An octave is the ratio $2$, and a pure fifth the ratio $\frac32$. Going up by fifths on a piano, one comes back to the name of the first note after twelve steps, seven octaves higher. Show that with *pure* fifths one never comes back: for integers $m \ge 1$ and $n$ it is impossible that $\bigl(\frac32\bigr)^m = 2^n$. And what is the ratio of the twelfth fifth to the seventh octave?
+++ hint
Which exponent has the prime $3$ on the two sides?
+++
The exponent of $3$ in $\bigl(\frac32\bigr)^m$ is $m \ge 1$, and in $2^n$ it is $0$. So the two are different.

Twelve fifths give $\frac{3^{12}}{2^{12}}$, and seven octaves $2^7$. The quotient is $\frac{3^{12}}{2^{19}} = \frac{531441}{524288}$, which is about $1.0136$. So the twelfth fifth is too high by a little more than one part in a hundred, and one can hear that. Pianos today are usually tuned with twelve equal fifths, each a little smaller than a pure one.
:::

:::write world-again proof | What cannot be split in the small world
Go back to the numbers $1, 5, 9, 13, \dots$ Show that a member greater than $1$ cannot be split there if and only if it is a prime number or a product of two primes, equal or not, each with the remainder $3$ on division by $4$.
+++ hint
All primes that divide a member are odd. What remainder has a product of two primes with the remainder $3$?
+++ hint
Can a member have an odd number of prime factors with the remainder $3$?
+++
Let $n > 1$ be a member and factor it into ordinary primes. All of them are odd, so each has the remainder $1$ or $3$. A product of two numbers with the remainder $3$ has the remainder $1$, because $(4s + 3)(4t + 3) = 4(4st + 3s + 3t + 2) + 1$. So the number of prime factors with the remainder $3$ is even, for otherwise $n$ would have the remainder $3$. Put them into pairs. Then $n$ is a product of members that are either primes with the remainder $1$ or products of two primes with the remainder $3$. If there is more than one of these, $n$ can be split.

Now let there be only one. If $n$ is prime, it cannot be split. If $n = pq$ with two primes of the remainder $3$, then its positive divisors are $1, p, q, pq$, by unique factorisation in our world. Neither $p$ nor $q$ is a member, so $n$ cannot be split in the small world.
:::
